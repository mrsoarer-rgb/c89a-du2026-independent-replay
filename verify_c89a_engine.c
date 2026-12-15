/*
 * Clean-room zero-float ISO C99 multi-prime modular K4 evaluator for C_89a [Du2026-89a].
 *
 * Computes the exact weighted step-graphon K4 numerator:
 *   N_tot = sum_{i,j,k,l=0}^{m-1} w_i w_j w_k w_l * (prod P_e + prod (D - P_e))  (mod p)
 * directly by iterating over ALL active unordered coarse 4-tuples 0 <= a <= b <= c <= d < n,
 * weighted by exact multinomial symmetry count mult(a,b,c,d) in {1,4,6,12,24}, and
 * contracting the fractional subgraph over sub-blocks {0..q-1} in exact modular uint64/uint128
 * arithmetic (ZERO floating point anywhere, ZERO C+G decomposition from upstream).
 *
 * Reads a compact binary input file produced by verify_c89a_cleanroom.py:
 *   int32 n, K, q, D, n_primes
 *   uint64 primes[n_primes]
 *   uint8  Cc_r[n*n]
 *   int32  nb[n*K]
 *   uint32 W_q[n*q]
 *   uint32 F_q[n*K*q*q]
 *
 * Outputs for each prime p:
 *   "PRIME <p> RED <N_red mod p> BLUE <N_blue mod p> TOTAL <N_tot mod p>"
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t p) {
    return (uint64_t)(((u128)a * (u128)b) % p);
}

static inline uint64_t addmod(uint64_t a, uint64_t b, uint64_t p) {
    uint64_t s = a + b;
    return (s >= p) ? (s - p) : s;
}

static inline uint64_t powmod(uint64_t base, int exp, uint64_t p) {
    uint64_t r = 1 % p;
    uint64_t b = base % p;
    while (exp > 0) {
        if (exp & 1) r = mulmod(r, b, p);
        b = mulmod(b, b, p);
        exp >>= 1;
    }
    return r;
}

/* Exact multinomial count of ordered 4-tuples with sorted multiset a <= b <= c <= d. */
static inline uint64_t mult4(int a, int b, int c, int d) {
    int eq01 = (a == b);
    int eq12 = (b == c);
    int eq23 = (c == d);
    int s = eq01 + eq12 + eq23;
    if (s == 0) return 24ULL;
    if (s == 1) return 12ULL;
    if (s == 3) return 1ULL;
    /* s == 2: either (a=b=c, d) or (a, b=c=d) -> 4; or (a=b, c=d) -> 6 */
    if (!eq12) return 6ULL;
    return 4ULL;
}

/*
 * Exact contraction of a 4-vertex coarse tuple (v[0], v[1], v[2], v[3]) with fractional edge
 * matrix slot[i][j] = k_idx >= 0 if (v[i], v[j]) is fractional (so F_dir[v[i]][k_idx] maps
 * s_i -> s_j), or -1 if non-fractional (constant D, already factored as D^{6 - |Ef|}).
 *
 * Uses exact leaf peeling + small-core contraction (no case-specific hand constants,
 * verified against O(m^4) brute force on all 11 possible 4-vertex graphs!).
 */
static uint64_t contract_quartet(
    const int v[4],
    const int slot[4][4],
    int q,
    uint64_t p,
    const uint64_t *Wtot,      /* [n] */
    const uint64_t *Wq_mod,    /* [n * q] */
    const uint64_t *EdgeSum,   /* [n * K] */
    const uint64_t *RowSum,    /* [n * K * q] */
    const uint64_t *F_mod,     /* [n * K * q * q] */
    int K
) {
    int deg[4] = {0, 0, 0, 0};
    int nf = 0;
    for (int i = 0; i < 4; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            if (slot[i][j] >= 0) {
                deg[i]++;
                deg[j]++;
                nf++;
            }
        }
    }

    /* Fast path 0: 0 fractional edges */
    if (nf == 0) {
        uint64_t r = mulmod(Wtot[v[0]], Wtot[v[1]], p);
        r = mulmod(r, Wtot[v[2]], p);
        r = mulmod(r, Wtot[v[3]], p);
        return r;
    }

    /* Fast path 1: 1 fractional edge */
    if (nf == 1) {
        uint64_t r = 1;
        for (int i = 0; i < 4; ++i) {
            if (deg[i] == 0) {
                r = mulmod(r, Wtot[v[i]], p);
            }
        }
        for (int i = 0; i < 4; ++i) {
            for (int j = i + 1; j < 4; ++j) {
                if (slot[i][j] >= 0) {
                    r = mulmod(r, EdgeSum[(size_t)v[i] * K + slot[i][j]], p);
                }
            }
        }
        return r;
    }

    /* Fast path 2: two disjoint fractional edges (every vertex has degree 1) */
    if (nf == 2 && deg[0] == 1 && deg[1] == 1 && deg[2] == 1 && deg[3] == 1) {
        uint64_t r = 1;
        for (int i = 0; i < 4; ++i) {
            for (int j = i + 1; j < 4; ++j) {
                if (slot[i][j] >= 0) {
                    r = mulmod(r, EdgeSum[(size_t)v[i] * K + slot[i][j]], p);
                }
            }
        }
        return r;
    }

    /*
     * Generic leaf peeling onto effective vertex weights wv[i][s]:
     * Initialize alive[i] = 1, wv[i][s] = Wq_mod[v[i]][s], scalar = 1.
     * Repeatedly:
     *  - If alive vertex i has cur_deg == 0: multiply scalar by sum_s wv[i][s], kill i.
     *  - If alive vertex i has cur_deg == 1 (neighbor u):
     *      if wv[i] is still original Wq_mod[v[i]], multiply wv[u][s_u] *= RowSum[v[u], slot[u][i]][s_u];
     *      else compute new_vec[s_u] = sum_{s_i} wv[i][s_i] * F_mod[v[u], slot[u][i]][s_u][s_i] and multiply into wv[u].
     *      kill i, decrement cur_deg[u].
     * Whatever remains has min degree >= 2 (i.e. empty, K3 triangle, C4, K4-e, or K4).
     */
    int alive[4] = {1, 1, 1, 1};
    int orig_w[4] = {1, 1, 1, 1};
    int cur_deg[4] = {deg[0], deg[1], deg[2], deg[3]};
    uint64_t wv[4][64]; /* q <= 64 (here q = 40) */
    for (int i = 0; i < 4; ++i) {
        memcpy(wv[i], &Wq_mod[(size_t)v[i] * q], (size_t)q * sizeof(uint64_t));
    }
    uint64_t scalar = 1;

    int changed = 1;
    while (changed) {
        changed = 0;
        for (int i = 0; i < 4; ++i) {
            if (!alive[i]) continue;
            if (cur_deg[i] == 0) {
                uint64_t ssum = 0;
                if (orig_w[i]) {
                    ssum = Wtot[v[i]];
                } else {
                    for (int s = 0; s < q; ++s) ssum = addmod(ssum, wv[i][s], p);
                }
                scalar = mulmod(scalar, ssum, p);
                alive[i] = 0;
                changed = 1;
                break;
            }
            if (cur_deg[i] == 1) {
                /* Find unique alive neighbor u */
                int u = -1;
                for (int j = 0; j < 4; ++j) {
                    if (alive[j] && slot[i][j] >= 0) {
                        u = j;
                        break;
                    }
                }
                int k_ui = slot[u][i];
                if (orig_w[i]) {
                    const uint64_t *rs = &RowSum[((size_t)v[u] * K + k_ui) * q];
                    for (int su = 0; su < q; ++su) {
                        wv[u][su] = mulmod(wv[u][su], rs[su], p);
                    }
                } else {
                    const uint64_t *mat = &F_mod[(((size_t)v[u] * K + k_ui) * q) * q];
                    for (int su = 0; su < q; ++su) {
                        const uint64_t *row = &mat[(size_t)su * q];
                        u128 acc = 0;
                        for (int si = 0; si < q; ++si) {
                            acc += (u128)row[si] * (u128)wv[i][si];
                        }
                        wv[u][su] = mulmod(wv[u][su], (uint64_t)(acc % p), p);
                    }
                }
                orig_w[u] = 0;
                alive[i] = 0;
                cur_deg[i] = 0;
                cur_deg[u]--;
                changed = 1;
                break;
            }
        }
    }

    int rem[4];
    int n_rem = 0;
    for (int i = 0; i < 4; ++i) {
        if (alive[i]) rem[n_rem++] = i;
    }

    if (n_rem == 0) {
        return scalar;
    }

    if (n_rem == 3) {
        /* Exact triangle on (a0, a1, a2) */
        int a0 = rem[0], a1 = rem[1], a2 = rem[2];
        const uint64_t *M01 = &F_mod[(((size_t)v[a0] * K + slot[a0][a1]) * q) * q];
        const uint64_t *M02 = &F_mod[(((size_t)v[a0] * K + slot[a0][a2]) * q) * q];
        const uint64_t *M12 = &F_mod[(((size_t)v[a1] * K + slot[a1][a2]) * q) * q];
        /* Pre-weight rows of M12 by wv[a2][s2] -> B[s1][s2] = M12[s1][s2] * wv[a2][s2] mod p */
        uint64_t B[64][64];
        for (int s1 = 0; s1 < q; ++s1) {
            const uint64_t *r12 = &M12[(size_t)s1 * q];
            for (int s2 = 0; s2 < q; ++s2) {
                B[s1][s2] = mulmod(r12[s2], wv[a2][s2], p);
            }
        }
        uint64_t tri = 0;
        for (int s0 = 0; s0 < q; ++s0) {
            const uint64_t *r01 = &M01[(size_t)s0 * q];
            const uint64_t *r02 = &M02[(size_t)s0 * q];
            u128 inner_s0 = 0;
            for (int s1 = 0; s1 < q; ++s1) {
                uint64_t c01 = mulmod(wv[a1][s1], r01[s1], p);
                u128 dot = 0;
                const uint64_t *bs1 = B[s1];
                for (int s2 = 0; s2 < q; ++s2) {
                    dot += (u128)r02[s2] * (u128)bs1[s2];
                }
                inner_s0 += (u128)c01 * (u128)(dot % p);
            }
            tri = addmod(tri, mulmod(wv[a0][s0], (uint64_t)(inner_s0 % p), p), p);
        }
        return mulmod(scalar, tri, p);
    }

    /* n_rem == 4: 4-cycle C4 (4 edges), diamond K4-e (5 edges), or full K4 (6 edges) */
    /* Check if there is a missing edge (p0, p2) -> then remaining two vertices (p1, p3) are conditionally independent given (p0, p2)! */
    int miss_i = -1, miss_j = -1;
    for (int i = 0; i < 4 && miss_i < 0; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            if (slot[i][j] < 0) {
                miss_i = i;
                miss_j = j;
                break;
            }
        }
    }

    if (miss_i >= 0) {
        /* C4 or Diamond K4-e: put missing edge as (p1, p3); vertices (p0, p2) separate p1 and p3! */
        int p1 = miss_i, p3 = miss_j;
        int others[2], oi = 0;
        for (int i = 0; i < 4; ++i) {
            if (i != p1 && i != p3) others[oi++] = i;
        }
        int p0 = others[0], p2 = others[1];
        /* Now (p1, p3) is NOT an edge. Check whether (p0, p2) IS an edge (diamond) or NOT (C4). */
        int has_02 = (slot[p0][p2] >= 0);
        const uint64_t *M01 = &F_mod[(((size_t)v[p0] * K + slot[p0][p1]) * q) * q];
        const uint64_t *M21 = &F_mod[(((size_t)v[p2] * K + slot[p2][p1]) * q) * q];
        const uint64_t *M03 = &F_mod[(((size_t)v[p0] * K + slot[p0][p3]) * q) * q];
        const uint64_t *M23 = &F_mod[(((size_t)v[p2] * K + slot[p2][p3]) * q) * q];
        const uint64_t *M02 = has_02 ? &F_mod[(((size_t)v[p0] * K + slot[p0][p2]) * q) * q] : NULL;

        uint64_t B1[64][64], B3[64][64];
        for (int s2 = 0; s2 < q; ++s2) {
            const uint64_t *r21 = &M21[(size_t)s2 * q];
            const uint64_t *r23 = &M23[(size_t)s2 * q];
            for (int t = 0; t < q; ++t) {
                B1[s2][t] = mulmod(r21[t], wv[p1][t], p);
                B3[s2][t] = mulmod(r23[t], wv[p3][t], p);
            }
        }
        uint64_t tot = 0;
        for (int s0 = 0; s0 < q; ++s0) {
            const uint64_t *r01 = &M01[(size_t)s0 * q];
            const uint64_t *r03 = &M03[(size_t)s0 * q];
            const uint64_t *r02 = has_02 ? &M02[(size_t)s0 * q] : NULL;
            u128 acc0 = 0;
            for (int s2 = 0; s2 < q; ++s2) {
                u128 d1 = 0, d3 = 0;
                const uint64_t *b1 = B1[s2];
                const uint64_t *b3 = B3[s2];
                for (int t = 0; t < q; ++t) {
                    d1 += (u128)r01[t] * (u128)b1[t];
                    d3 += (u128)r03[t] * (u128)b3[t];
                }
                uint64_t prod = mulmod((uint64_t)(d1 % p), (uint64_t)(d3 % p), p);
                prod = mulmod(prod, wv[p2][s2], p);
                if (has_02) {
                    prod = mulmod(prod, r02[s2], p);
                }
                acc0 += prod;
            }
            tot = addmod(tot, mulmod(wv[p0][s0], (uint64_t)(acc0 % p), p), p);
        }
        return mulmod(scalar, tot, p);
    }

    /* Full fractional K4 (all 6 edges fractional) */
    const uint64_t *M01 = &F_mod[(((size_t)v[0] * K + slot[0][1]) * q) * q];
    const uint64_t *M02 = &F_mod[(((size_t)v[0] * K + slot[0][2]) * q) * q];
    const uint64_t *M03 = &F_mod[(((size_t)v[0] * K + slot[0][3]) * q) * q];
    const uint64_t *M12 = &F_mod[(((size_t)v[1] * K + slot[1][2]) * q) * q];
    const uint64_t *M13 = &F_mod[(((size_t)v[1] * K + slot[1][3]) * q) * q];
    const uint64_t *M23 = &F_mod[(((size_t)v[2] * K + slot[2][3]) * q) * q];

    uint64_t tot = 0;
    for (int s0 = 0; s0 < q; ++s0) {
        const uint64_t *r01 = &M01[(size_t)s0 * q];
        const uint64_t *r02 = &M02[(size_t)s0 * q];
        const uint64_t *r03 = &M03[(size_t)s0 * q];
        uint64_t u2[64], u3[64];
        for (int t = 0; t < q; ++t) {
            u2[t] = mulmod(wv[2][t], r02[t], p);
            u3[t] = mulmod(wv[3][t], r03[t], p);
        }
        u128 acc0 = 0;
        for (int s1 = 0; s1 < q; ++s1) {
            uint64_t c01 = mulmod(wv[1][s1], r01[s1], p);
            const uint64_t *r12 = &M12[(size_t)s1 * q];
            const uint64_t *r13 = &M13[(size_t)s1 * q];
            uint64_t z3[64];
            for (int s3 = 0; s3 < q; ++s3) {
                z3[s3] = mulmod(u3[s3], r13[s3], p);
            }
            u128 acc1 = 0;
            for (int s2 = 0; s2 < q; ++s2) {
                uint64_t z2 = mulmod(u2[s2], r12[s2], p);
                const uint64_t *r23 = &M23[(size_t)s2 * q];
                u128 dot = 0;
                for (int s3 = 0; s3 < q; ++s3) {
                    dot += (u128)r23[s3] * (u128)z3[s3];
                }
                acc1 += (u128)z2 * (u128)(dot % p);
            }
            acc0 += (u128)c01 * (u128)(acc1 % p);
        }
        tot = addmod(tot, mulmod(wv[0][s0], (uint64_t)(acc0 % p), p), p);
    }
    return mulmod(scalar, tot, p);
}

static uint64_t eval_color_mod_p(
    int n, int K, int q, uint32_t D,
    const uint8_t *Cc_r,
    const int32_t *nb,
    const int16_t *nb_slot, /* [n * n], -1 if not neighbor else k in [0, K-1] */
    const uint32_t *W_q,
    const uint32_t *F_q,
    int target_cc, /* 1 for RED, 0 for BLUE */
    uint64_t p
) {
    uint64_t D_pow[7];
    for (int e = 0; e <= 6; ++e) D_pow[e] = powmod(D, e, p);

    uint64_t *Wq_mod = (uint64_t *)malloc((size_t)n * q * sizeof(uint64_t));
    uint64_t *Wtot = (uint64_t *)malloc((size_t)n * sizeof(uint64_t));
    uint64_t *F_mod = (uint64_t *)malloc((size_t)n * K * q * q * sizeof(uint64_t));
    uint64_t *RowSum = (uint64_t *)malloc((size_t)n * K * q * sizeof(uint64_t));
    uint64_t *EdgeSum = (uint64_t *)malloc((size_t)n * K * sizeof(uint64_t));
    if (!Wq_mod || !Wtot || !F_mod || !RowSum || !EdgeSum) {
        fprintf(stderr, "OOM\n");
        exit(2);
    }

    for (int a = 0; a < n; ++a) {
        uint64_t wt = 0;
        for (int s = 0; s < q; ++s) {
            uint64_t w = (uint64_t)W_q[(size_t)a * q + s] % p;
            Wq_mod[(size_t)a * q + s] = w;
            wt = addmod(wt, w, p);
        }
        Wtot[a] = wt;
    }

    for (int a = 0; a < n; ++a) {
        for (int k = 0; k < K; ++k) {
            int b = nb[(size_t)a * K + k];
            const uint32_t *src = &F_q[(((size_t)a * K + k) * q) * q];
            uint64_t *dst = &F_mod[(((size_t)a * K + k) * q) * q];
            uint64_t *rs = &RowSum[((size_t)a * K + k) * q];
            uint64_t es = 0;
            for (int s = 0; s < q; ++s) {
                u128 rsum = 0;
                for (int t = 0; t < q; ++t) {
                    uint32_t raw_v = src[(size_t)s * q + t];
                    uint64_t val = (target_cc == 1) ? ((uint64_t)raw_v % p) : ((uint64_t)(D - raw_v) % p);
                    dst[(size_t)s * q + t] = val;
                    rsum += (u128)val * (u128)Wq_mod[(size_t)b * q + t];
                }
                uint64_t rsm = (uint64_t)(rsum % p);
                rs[s] = rsm;
                es = addmod(es, mulmod(Wq_mod[(size_t)a * q + s], rsm, p), p);
            }
            EdgeSum[(size_t)a * K + k] = es;
        }
    }

    /* Precompute allowed adjacency bit-table (uint8) for fast quartet enumeration */
    uint8_t *allow = (uint8_t *)malloc((size_t)n * n);
    for (int a = 0; a < n; ++a) {
        for (int b = 0; b < n; ++b) {
            int is_f = (nb_slot[(size_t)a * n + b] >= 0);
            allow[(size_t)a * n + b] = (uint8_t)(is_f || (Cc_r[(size_t)a * n + b] == (uint8_t)target_cc));
        }
    }

    uint64_t total = 0;
    for (int a = 0; a < n; ++a) {
        const uint8_t *al_a = &allow[(size_t)a * n];
        const int16_t *sl_a = &nb_slot[(size_t)a * n];
        for (int b = a; b < n; ++b) {
            if (!al_a[b]) continue;
            const uint8_t *al_b = &allow[(size_t)b * n];
            const int16_t *sl_b = &nb_slot[(size_t)b * n];
            for (int c = b; c < n; ++c) {
                if (!al_a[c] || !al_b[c]) continue;
                const uint8_t *al_c = &allow[(size_t)c * n];
                const int16_t *sl_c = &nb_slot[(size_t)c * n];
                for (int d = c; d < n; ++d) {
                    if (!al_a[d] || !al_b[d] || !al_c[d]) continue;
                    int v[4] = {a, b, c, d};
                    int slot[4][4];
                    slot[0][0] = slot[1][1] = slot[2][2] = slot[3][3] = -1;
                    slot[0][1] = sl_a[b]; slot[1][0] = sl_b[a];
                    slot[0][2] = sl_a[c]; slot[2][0] = sl_c[a];
                    slot[0][3] = sl_a[d]; slot[3][0] = nb_slot[(size_t)d * n + a];
                    slot[1][2] = sl_b[c]; slot[2][1] = sl_c[b];
                    slot[1][3] = sl_b[d]; slot[3][1] = nb_slot[(size_t)d * n + b];
                    slot[2][3] = sl_c[d]; slot[3][2] = nb_slot[(size_t)d * n + c];

                    int nf = (slot[0][1] >= 0) + (slot[0][2] >= 0) + (slot[0][3] >= 0)
                           + (slot[1][2] >= 0) + (slot[1][3] >= 0) + (slot[2][3] >= 0);

                    uint64_t val = contract_quartet(v, slot, q, p, Wtot, Wq_mod, EdgeSum, RowSum, F_mod, K);
                    val = mulmod(val, D_pow[6 - nf], p);
                    val = mulmod(val, mult4(a, b, c, d), p);
                    total = addmod(total, val, p);
                }
            }
        }
    }

    free(allow);
    free(Wq_mod);
    free(Wtot);
    free(F_mod);
    free(RowSum);
    free(EdgeSum);
    return total;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "Usage: %s <input.bin>\n", argv[0]);
        return 1;
    }
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) {
        perror("fopen");
        return 1;
    }
    int32_t hdr[5];
    if (fread(hdr, sizeof(int32_t), 5, fp) != 5) {
        fprintf(stderr, "Header read error\n");
        return 1;
    }
    int n = hdr[0], K = hdr[1], q = hdr[2];
    uint32_t D = (uint32_t)hdr[3];
    int n_primes = hdr[4];
    if (q > 64 || n <= 0 || K < 0 || n_primes <= 0) {
        fprintf(stderr, "Invalid header\n");
        return 1;
    }

    uint64_t *primes = (uint64_t *)malloc((size_t)n_primes * sizeof(uint64_t));
    uint8_t *Cc_r = (uint8_t *)malloc((size_t)n * n);
    int32_t *nb = (int32_t *)malloc((size_t)n * K * sizeof(int32_t));
    uint32_t *W_q = (uint32_t *)malloc((size_t)n * q * sizeof(uint32_t));
    uint32_t *F_q = (uint32_t *)malloc((size_t)n * K * q * q * sizeof(uint32_t));
    if (!primes || !Cc_r || !nb || !W_q || !F_q) {
        fprintf(stderr, "OOM\n");
        return 2;
    }

    if (fread(primes, sizeof(uint64_t), (size_t)n_primes, fp) != (size_t)n_primes ||
        fread(Cc_r, 1, (size_t)n * n, fp) != (size_t)n * n ||
        fread(nb, sizeof(int32_t), (size_t)n * K, fp) != (size_t)n * K ||
        fread(W_q, sizeof(uint32_t), (size_t)n * q, fp) != (size_t)n * q ||
        fread(F_q, sizeof(uint32_t), (size_t)n * K * q * q, fp) != (size_t)n * K * q * q) {
        fprintf(stderr, "Payload read error\n");
        return 1;
    }
    fclose(fp);

    int16_t *nb_slot = (int16_t *)malloc((size_t)n * n * sizeof(int16_t));
    for (int i = 0; i < n * n; ++i) nb_slot[i] = -1;
    for (int a = 0; a < n; ++a) {
        for (int k = 0; k < K; ++k) {
            int b = nb[(size_t)a * K + k];
            nb_slot[(size_t)a * n + b] = (int16_t)k;
        }
    }

    #pragma omp parallel for schedule(dynamic, 1)
    for (int pi = 0; pi < n_primes; ++pi) {
        uint64_t p = primes[pi];
        uint64_t red = eval_color_mod_p(n, K, q, D, Cc_r, nb, nb_slot, W_q, F_q, 1, p);
        uint64_t blu = eval_color_mod_p(n, K, q, D, Cc_r, nb, nb_slot, W_q, F_q, 0, p);
        uint64_t tot = addmod(red, blu, p);
        #pragma omp critical
        {
            printf("PRIME %llu RED %llu BLUE %llu TOTAL %llu\n",
                   (unsigned long long)p,
                   (unsigned long long)red,
                   (unsigned long long)blu,
                   (unsigned long long)tot);
            fflush(stdout);
        }
    }

    free(nb_slot);
    free(primes);
    free(Cc_r);
    free(nb);
    free(W_q);
    free(F_q);
    return 0;
}
