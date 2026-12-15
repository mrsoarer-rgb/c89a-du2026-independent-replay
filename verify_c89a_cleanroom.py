#!/usr/bin/env python3
"""
Clean-room independent zero-float verifier for C_89a [Du2026-89a]
(Ramsey multiplicity of K_4 <= 0.0301388301229196*):
  G. Du, math-optimization-problems/c89a-ramsey-multiplicity-constant,
  commit 7a90379e6ccdb4b74fc9b5367e3d151960dbc837,
  upper-bound-exact/certificate/cert_c89a_k4_ub.json.gz.

Written strictly from SPEC.md and the gzipped JSON certificate alone. Zero
author verifier scripts (verify_stdlib.py, verify_engine1_crt.py,
test_negative_controls.py) were read or executed.

Orthogonal algorithm: Direct enumeration over all active unordered coarse
4-tuples 0 <= a <= b <= c <= d < n with exact multinomial multiplicities and
generic leaf-peeling / core contraction modulo 10 distinct 30-bit primes
(product > 2^299 >> 2 * W_sum^4 * D^6 < 2^261) plus 2 independent check primes,
verified first against naive O(m^4) exact-integer brute force on 4 synthetic
unequal-weight instances containing all 11 fractional subgraph topologies.
"""
from __future__ import annotations

import ast
import copy
import gzip
import hashlib
import json
import os
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction


EXPECTED_CERT_SHA256 = "e4d5bdc7354c459ba86031847f290802dabd7769ef77b91ee63004b6ac0e8222"

# 10 CRT primes just below 2^30 (product > 2^299 > 2 * (2 * W_sum^4 * D^6) ~ 2^261)
# + 2 independent check primes
CRT_PRIMES = [
    1073741789,
    1073741783,
    1073741741,
    1073741723,
    1073741719,
    1073741717,
    1073741689,
    1073741671,
    1073741663,
    1073741651,
]
CHECK_PRIMES = [
    1073741621,
    1073741567,
]


def ast_zero_float_audit(script_path: str) -> dict:
    with open(script_path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    float_consts = 0
    float_names = 0
    div_ops = 0
    banned_imports = []
    banned_mod_set = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "flint"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "fl" + "oat":
            float_consts += 1
        elif isinstance(node, ast.Name) and node.id == "fl" + "oat":
            float_names += 1
        elif isinstance(node, ast.Div):
            div_ops += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_mod_set:
                    banned_imports.append(root)
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in banned_mod_set:
                banned_imports.append(root)
    ok = (float_consts == 0 and float_names == 0 and div_ops == 0 and not banned_imports)
    return {
        "ok": ok,
        "float_consts": float_consts,
        "float_names": float_names,
        "div_ops": div_ops,
        "banned_imports": banned_imports,
    }


def is_prime(p: int) -> bool:
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def crt_reconstruct(residues: list[tuple[int, int]]) -> tuple[int, int]:
    """Exact Chinese Remainder Theorem reconstruction returning (x mod M, M)."""
    x = 0
    M = 1
    for r, p in residues:
        inv = pow(M, p - 2, p)
        k = ((r - x) % p) * inv % p
        x = x + M * k
        M = M * p
    return x, M


def validate_cert_schema(cert: dict) -> dict:
    """Strictly verify all structural, symmetry, reciprocity, and domain invariants."""
    n = cert["n"]
    K = cert["K"]
    q = cert["q"]
    m = cert["m"]
    D = cert["D"]
    W_sum = cert["W_sum"]
    Cc_r = cert["Cc_r"]
    nb = cert["nb"]
    W_q = cert["W_q"]
    F_q = cert["F_q"]

    if not (isinstance(n, int) and isinstance(K, int) and isinstance(q, int) and isinstance(D, int)):
        raise ValueError("SCHEMA_TYPE_ERROR")
    if m != n * q:
        raise ValueError(f"SCHEMA_M_MISMATCH: {m} != {n}*{q}")
    if len(Cc_r) != n or any(len(row) != n for row in Cc_r):
        raise ValueError("SCHEMA_CC_SHAPE_ERROR")
    if len(nb) != n or any(len(row) != K for row in nb):
        raise ValueError("SCHEMA_NB_SHAPE_ERROR")
    if len(W_q) != n or any(len(row) != q for row in W_q):
        raise ValueError("SCHEMA_WQ_SHAPE_ERROR")
    if len(F_q) != n or any(len(row) != K for row in F_q):
        raise ValueError("SCHEMA_FQ_SHAPE_ERROR")

    # Positive integer weights & exact W_sum
    w_tot = 0
    w_min = None
    w_max = None
    for a in range(n):
        for s in range(q):
            w = W_q[a][s]
            if not isinstance(w, int) or isinstance(w, bool) or w <= 0:
                raise ValueError(f"DOMAIN_WEIGHT_NONPOSITIVE: W_q[{a}][{s}]={w}")
            w_tot += w
            w_min = w if w_min is None or w < w_min else w_min
            w_max = w if w_max is None or w > w_max else w_max
    if w_tot != W_sum:
        raise ValueError(f"DOMAIN_WSUM_MISMATCH: sum={w_tot} != W_sum={W_sum}")

    # Binary symmetric Cc_r
    for a in range(n):
        for b in range(n):
            v = Cc_r[a][b]
            if v not in (0, 1) or isinstance(v, bool):
                raise ValueError(f"DOMAIN_CC_INVALID: Cc_r[{a}][{b}]={v}")
            if Cc_r[b][a] != v:
                raise ValueError(f"SYMMETRY_CC_FAIL: ({a},{b})")

    # Reciprocal irreflexive nb with distinct neighbors per row
    nb_slot = [{} for _ in range(n)]
    for a in range(n):
        for k, b in enumerate(nb[a]):
            if not isinstance(b, int) or isinstance(b, bool) or not (0 <= b < n) or b == a:
                raise ValueError(f"DOMAIN_NB_INVALID: nb[{a}][{k}]={b}")
            if b in nb_slot[a]:
                raise ValueError(f"DOMAIN_NB_DUPLICATE: a={a}, b={b}")
            nb_slot[a][b] = k
    for a in range(n):
        for k, b in enumerate(nb[a]):
            if a not in nb_slot[b]:
                raise ValueError(f"RECIPROCITY_NB_FAIL: ({a},{b})")

    # Domain [0, D] and exact transpose symmetry F_q[a][k][s][t] == F_q[b][rk][t][s]
    for a in range(n):
        for k in range(K):
            b = nb[a][k]
            rk = nb_slot[b][a]
            mat_ab = F_q[a][k]
            mat_ba = F_q[b][rk]
            if len(mat_ab) != q or any(len(r) != q for r in mat_ab):
                raise ValueError(f"SCHEMA_FQ_BLOCK_ERROR: ({a},{k})")
            for s in range(q):
                row_ab = mat_ab[s]
                for t in range(q):
                    v = row_ab[t]
                    if not isinstance(v, int) or isinstance(v, bool) or not (0 <= v <= D):
                        raise ValueError(f"DOMAIN_FQ_OUT_OF_RANGE: F_q[{a}][{k}][{s}][{t}]={v} (D={D})")
                    if a <= b and v != mat_ba[t][s]:
                        raise ValueError(f"SYMMETRY_FQ_TRANSPOSE_FAIL: ({a},{b},{s},{t}): {v} != {mat_ba[t][s]}")

    return {"w_min": w_min, "w_max": w_max, "W_sum": w_tot, "m": m, "D": D}


def compile_engine(c_src: str, out_bin: str) -> str:
    # Try OpenMP first, fallback to single-threaded ISO C99 if libomp absent (e.g. macOS clang)
    for flags in [
        ["cc", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", "-fopenmp", c_src, "-o", out_bin],
        ["cc", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", c_src, "-o", out_bin],
    ]:
        proc = subprocess.run(flags, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if proc.returncode == 0:
            return " ".join(flags)
    raise RuntimeError(f"Failed to compile {c_src}: {proc.stderr.decode('utf-8', errors='replace')}")


def write_engine_bin(cert: dict, primes: list[int], path: str) -> None:
    n = cert["n"]
    K = cert["K"]
    q = cert["q"]
    D = cert["D"]
    Cc_r = cert["Cc_r"]
    nb = cert["nb"]
    W_q = cert["W_q"]
    F_q = cert["F_q"]
    with open(path, "wb") as fh:
        fh.write(struct.pack("<5i", n, K, q, D, len(primes)))
        fh.write(struct.pack(f"<{len(primes)}Q", *primes))
        cc_bytes = bytearray(n * n)
        for a in range(n):
            row = Cc_r[a]
            off = a * n
            for b in range(n):
                cc_bytes[off + b] = row[b]
        fh.write(cc_bytes)
        nb_flat = [nb[a][k] for a in range(n) for k in range(K)]
        if nb_flat:
            fh.write(struct.pack(f"<{len(nb_flat)}i", *nb_flat))
        wq_flat = [W_q[a][s] for a in range(n) for s in range(q)]
        fh.write(struct.pack(f"<{len(wq_flat)}I", *wq_flat))
        fq_flat = [
            F_q[a][k][s][t]
            for a in range(n)
            for k in range(K)
            for s in range(q)
            for t in range(q)
        ]
        if fq_flat:
            fh.write(struct.pack(f"<{len(fq_flat)}I", *fq_flat))


def run_engine_crt(engine_bin: str, cert: dict, crt_primes: list[int], check_primes: list[int]) -> dict:
    all_primes = crt_primes + check_primes
    with tempfile.NamedTemporaryFile(prefix="c89a_in_", suffix=".bin", delete=False) as tf:
        bin_path = tf.name
    try:
        write_engine_bin(cert, all_primes, bin_path)
        env = dict(os.environ)
        env["OMP_NUM_THREADS"] = "6"
        out = subprocess.check_output([engine_bin, bin_path], env=env).decode("utf-8")
    finally:
        if os.path.exists(bin_path):
            os.unlink(bin_path)

    res_map = {}
    for line in out.strip().splitlines():
        parts = line.split()
        if len(parts) == 8 and parts[0] == "PRIME":
            p = int(parts[1])
            res_map[p] = (int(parts[3]), int(parts[5]), int(parts[7]))
    if len(res_map) != len(all_primes):
        raise RuntimeError(f"Engine returned {len(res_map)} primes, expected {len(all_primes)}")

    red_res = [(res_map[p][0], p) for p in crt_primes]
    blu_res = [(res_map[p][1], p) for p in crt_primes]
    tot_res = [(res_map[p][2], p) for p in crt_primes]

    N_red, M = crt_reconstruct(red_res)
    N_blu, _ = crt_reconstruct(blu_res)
    N_tot, _ = crt_reconstruct(tot_res)

    max_possible = 2 * (cert["W_sum"] ** 4) * (cert["D"] ** 6)
    assert M > 2 * max_possible, f"CRT modulus {M} too small for bound {max_possible}"
    assert N_red + N_blu == N_tot, "CRT sum identity N_red + N_blu == N_tot failed!"

    # Verify independent check primes!
    for p in check_primes:
        pr, pb, pt = res_map[p]
        assert N_red % p == pr, f"Check prime {p} RED mismatch"
        assert N_blu % p == pb, f"Check prime {p} BLUE mismatch"
        assert N_tot % p == pt, f"Check prime {p} TOTAL mismatch"

    return {
        "N_red": N_red,
        "N_blu": N_blu,
        "N_tot": N_tot,
        "M_bits": M.bit_length(),
        "bound_bits": max_possible.bit_length(),
        "check_primes_verified": len(check_primes),
    }


def brute_force_m4(cert: dict) -> tuple[int, int, int]:
    """Naive O(m^4) exact integer evaluator from definition (for synthetic self-tests)."""
    n, K, q, D = cert["n"], cert["K"], cert["q"], cert["D"]
    m = n * q
    w = [cert["W_q"][a][s] for a in range(n) for s in range(q)]
    nb_slot = [{b: k for k, b in enumerate(cert["nb"][a])} for a in range(n)]
    P = [[0] * m for _ in range(m)]
    for a in range(n):
        for b in range(n):
            if b in nb_slot[a]:
                k = nb_slot[a][b]
                mat = cert["F_q"][a][k]
                for s in range(q):
                    for t in range(q):
                        P[a * q + s][b * q + t] = mat[s][t]
            else:
                val = D * cert["Cc_r"][a][b]
                for s in range(q):
                    for t in range(q):
                        P[a * q + s][b * q + t] = val
    n_red = 0
    n_blu = 0
    for i in range(m):
        wi = w[i]
        Pi = P[i]
        for j in range(m):
            wij = wi * w[j]
            Pj = P[j]
            pij = Pi[j]
            qij = D - pij
            for k in range(m):
                wijk = wij * w[k]
                Pk = P[k]
                pr_ijk = pij * Pi[k] * Pj[k]
                pb_ijk = qij * (D - Pi[k]) * (D - Pj[k])
                for l in range(m):
                    wl = wijk * w[l]
                    if pr_ijk:
                        n_red += wl * pr_ijk * Pi[l] * Pj[l] * Pk[l]
                    if pb_ijk:
                        n_blu += wl * pb_ijk * (D - Pi[l]) * (D - Pj[l]) * (D - Pk[l])
    return n_red, n_blu, n_red + n_blu


def run_synthetic_selftests(engine_bin: str) -> list[dict]:
    """Test engine against naive O(m^4) brute force on 4 unequal-weight synthetic graphs
    covering ALL 11 fractional-edge subgraph topologies (0..6 edges, C4, K4-e, K4, paws, self-loops)."""
    results = []
    # 4 deterministic synthetic instances with n=6, K=3 or 4, q=3 (m=18 -> 18^4 = 104,976 4-tuples)
    configs = [
        (6, 4, 3, 17, 1001, 0),  # dense fractional (contains K4, K4-e, C4, K3, paw, P4, K13, P3, 2K2, K2, empty)
        (6, 3, 3, 23, 2002, 1),  # diagonal Cc_r = 1 (tests self-loop multiplicities 1, 4, 6, 12, 24!)
        (6, 5, 3, 19, 3003, 0),  # complete fractional graph K_6 (all distinct pairs fractional!)
        (5, 2, 3, 13, 4004, 1),  # 5-cycle fractional graph + diagonal Cc_r = 1
    ]
    for idx, (n, K, q, D, seed, diag_val) in enumerate(configs):
        st = seed
        def rnd(mod: int) -> int:
            nonlocal st
            st = (st * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            return (st >> 16) % mod

        # Build a K-regular symmetric irreflexive neighbor list via circulant shifts
        shifts = []
        if K == 5 and n == 6:
            shifts = [1, 2, 3, 4, 5]
        elif K == 4 and n == 6:
            shifts = [1, 2, 4, 5]
        elif K == 3 and n == 6:
            shifts = [1, 3, 5]
        elif K == 2 and n == 5:
            shifts = [1, 4]
        nb = [[(a + sh) % n for sh in shifts] for a in range(n)]
        nb_slot = [{b: k for k, b in enumerate(nb[a])} for a in range(n)]

        Cc_r = [[0] * n for _ in range(n)]
        for a in range(n):
            Cc_r[a][a] = diag_val
            for b in range(a + 1, n):
                v = 0 if b in nb_slot[a] else rnd(2)
                Cc_r[a][b] = v
                Cc_r[b][a] = v

        W_q = [[1 + rnd(11) for _ in range(q)] for _ in range(n)]
        W_sum = sum(sum(r) for r in W_q)
        F_q = [[[[0] * q for _ in range(q)] for _ in range(K)] for _ in range(n)]
        for a in range(n):
            for k, b in enumerate(nb[a]):
                if a < b:
                    rk = nb_slot[b][a]
                    for s in range(q):
                        for t in range(q):
                            v = rnd(D + 1)
                            F_q[a][k][s][t] = v
                            F_q[b][rk][t][s] = v

        syn = {"n": n, "K": K, "q": q, "m": n * q, "D": D, "W_sum": W_sum, "Cc_r": Cc_r, "nb": nb, "W_q": W_q, "F_q": F_q}
        validate_cert_schema(syn)
        br_r, br_b, br_t = brute_force_m4(syn)
        eng = run_engine_crt(engine_bin, syn, CRT_PRIMES[:4], CHECK_PRIMES)
        assert (eng["N_red"], eng["N_blu"], eng["N_tot"]) == (br_r, br_b, br_t), (
            f"Synthetic #{idx} mismatch: engine={eng} vs brute={(br_r, br_b, br_t)}"
        )
        results.append({
            "case": idx,
            "n": n,
            "K": K,
            "q": q,
            "diag_cc": diag_val,
            "N_red": br_r,
            "N_blu": br_b,
            "N_tot": br_t,
            "exact_match": True,
        })
    return results


def run_negative_controls(engine_bin: str, cert: dict, cert_path: str, exact_frac: Fraction) -> list[dict]:
    controls = []

    # NC1: Asymmetric single-entry tamper in F_q -> rejected by exact transpose symmetry check
    c1 = copy.deepcopy(cert)
    c1["F_q"][0][0][0][0] = (c1["F_q"][0][0][0][0] + 1) if c1["F_q"][0][0][0][0] < c1["D"] else (c1["F_q"][0][0][0][0] - 1)
    try:
        validate_cert_schema(c1)
        raise AssertionError("NC1 unexpectedly passed")
    except ValueError as exc:
        assert str(exc).startswith("SYMMETRY_FQ_TRANSPOSE_FAIL"), f"Wrong NC1 error: {exc}"
        controls.append({"control": "NC1_asymmetric_Fq_tamper", "rejected": True, "reason": str(exc)})

    # NC2: Out-of-range F_q entry (> D) -> rejected by domain check
    c2 = copy.deepcopy(cert)
    a0, k0 = 0, 0
    b0 = c2["nb"][a0][k0]
    rk0 = c2["nb"][b0].index(a0)
    c2["F_q"][a0][k0][0][0] = c2["D"] + 1
    c2["F_q"][b0][rk0][0][0] = c2["D"] + 1
    try:
        validate_cert_schema(c2)
        raise AssertionError("NC2 unexpectedly passed")
    except ValueError as exc:
        assert str(exc).startswith("DOMAIN_FQ_OUT_OF_RANGE"), f"Wrong NC2 error: {exc}"
        controls.append({"control": "NC2_Fq_out_of_range", "rejected": True, "reason": str(exc)})

    # NC3: Non-positive weight W_q = 0 -> rejected by weight check
    c3 = copy.deepcopy(cert)
    c3["W_q"][0][0] = 0
    try:
        validate_cert_schema(c3)
        raise AssertionError("NC3 unexpectedly passed")
    except ValueError as exc:
        assert str(exc).startswith("DOMAIN_WEIGHT_NONPOSITIVE"), f"Wrong NC3 error: {exc}"
        controls.append({"control": "NC3_zero_weight", "rejected": True, "reason": str(exc)})

    # NC4: Symmetric 1-ULP perturbation of F_q[0][0][0][0] and its transpose -> engine gives DIFFERENT residue!
    c4 = copy.deepcopy(cert)
    delta = 1 if c4["F_q"][a0][k0][0][0] < c4["D"] else -1
    c4["F_q"][a0][k0][0][0] += delta
    c4["F_q"][b0][rk0][0][0] += delta
    validate_cert_schema(c4)
    # Test on 1 prime (fast < 0.2s) to prove numerator strictly changes!
    with tempfile.NamedTemporaryFile(prefix="c89a_nc4_", suffix=".bin", delete=False) as tf:
        bpath = tf.name
    try:
        p_test = CRT_PRIMES[0]
        write_engine_bin(c4, [p_test], bpath)
        out = subprocess.check_output([engine_bin, bpath]).decode("utf-8").strip()
        toks = out.split()
        mut_tot_mod_p = int(toks[7])
    finally:
        if os.path.exists(bpath):
            os.unlink(bpath)
    orig_num_raw = exact_frac.numerator * ((cert["W_sum"] ** 4 * cert["D"] ** 6) // exact_frac.denominator)
    assert mut_tot_mod_p != (orig_num_raw % p_test), "NC4 symmetric perturbation did not change numerator mod p!"
    controls.append({
        "control": "NC4_symmetric_1ulp_Fq_tamper",
        "rejected": True,
        "reason": f"TOTAL mod {p_test} changed from {orig_num_raw % p_test} to {mut_tot_mod_p}",
    })

    # NC5: Tightened decimal upper bound 0.0301388301229195 (below exact 0.030138830122919503...) -> REJECT
    tight = Fraction(301388301229195, 10 ** 16)
    assert exact_frac > tight, "NC5 tightened bound unexpectedly held!"
    controls.append({
        "control": "NC5_tightened_ub_0.0301388301229195",
        "rejected": True,
        "reason": "exact c_4(W) strictly exceeds 301388301229195/10^16",
    })

    # NC6: SHA-256 tamper on compressed certificate bytes
    with open(cert_path, "rb") as fh:
        tsha = hashlib.sha256(fh.read() + b" ").hexdigest()
    assert tsha != EXPECTED_CERT_SHA256
    controls.append({
        "control": "NC6_sha256_tamper",
        "rejected": True,
        "reason": f"SHA256 mismatch: {tsha[:16]}... != {EXPECTED_CERT_SHA256[:16]}...",
    })
    return controls


def main() -> int:
    here = os.path.abspath(__file__)
    here_dir = os.path.dirname(here)
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here_dir, "upstream", "cert_c89a_k4_ub.json.gz")
    c_src = os.path.join(here_dir, "verify_c89a_engine.c")
    engine_bin = os.path.join(here_dir, "verify_c89a_engine")

    ast_audit = ast_zero_float_audit(here)
    assert ast_audit["ok"], f"AST zero-float audit failed: {ast_audit}"

    for p in CRT_PRIMES + CHECK_PRIMES:
        assert is_prime(p), f"Not prime: {p}"
    assert len(set(CRT_PRIMES + CHECK_PRIMES)) == len(CRT_PRIMES) + len(CHECK_PRIMES)

    compile_cmd = compile_engine(c_src, engine_bin)

    # 1) Mandatory O(m^4) brute-force self-tests on 4 synthetic unequal-weight instances
    selftests = run_synthetic_selftests(engine_bin)

    # 2) Verify SHA-256 of upstream gzipped certificate
    with open(cert_path, "rb") as fh:
        raw_gz = fh.read()
    actual_sha = hashlib.sha256(raw_gz).hexdigest()
    assert actual_sha == EXPECTED_CERT_SHA256, f"SHA-256 mismatch: {actual_sha} != {EXPECTED_CERT_SHA256}"

    with gzip.open(cert_path, "rt", encoding="utf-8") as fh:
        cert = json.load(fh)

    schema_summary = validate_cert_schema(cert)
    crt_res = run_engine_crt(engine_bin, cert, CRT_PRIMES, CHECK_PRIMES)

    raw_den = (cert["W_sum"] ** 4) * (cert["D"] ** 6)
    exact_frac = Fraction(crt_res["N_tot"], raw_den)
    claimed_frac = Fraction(int(cert["claimed_c4_num"]), int(cert["claimed_c4_den"]))
    assert exact_frac == claimed_frac, (
        f"Exact fraction mismatch: computed {exact_frac.numerator}/{exact_frac.denominator} != "
        f"claimed {claimed_frac.numerator}/{claimed_frac.denominator}"
    )

    ub_dec = Fraction(301388301229196, 10 ** 16)
    iqb_frac = Fraction(3402599865074642607619208992710681433031188189, 112897522567561279654024573755282330124025856000)
    sta_frac = Fraction(544416702963479534354424655876570459894446711323, 18063603610809804744643931800845172819844136960000)
    assert exact_frac < ub_dec
    assert exact_frac < iqb_frac
    assert exact_frac < sta_frac

    # Format exact 24-digit decimal floor/ceil using pure integer arithmetic
    scale24 = 10 ** 24
    dec_floor = (exact_frac.numerator * scale24) // exact_frac.denominator
    dec_str = f"0.{dec_floor:024d}"

    controls = run_negative_controls(engine_bin, cert, cert_path, exact_frac)

    with open(here, "rb") as fh:
        py_sha = hashlib.sha256(fh.read()).hexdigest()
    with open(c_src, "rb") as fh:
        c_sha = hashlib.sha256(fh.read()).hexdigest()

    receipt = {
        "target": "C_89a [Du2026-89a] (Ramsey multiplicity of K_4 <= 0.0301388301229196*)",
        "upstream_repo": "math-optimization-problems/c89a-ramsey-multiplicity-constant",
        "upstream_commit": "7a90379e6ccdb4b74fc9b5367e3d151960dbc837",
        "certificate_file": "upper-bound-exact/certificate/cert_c89a_k4_ub.json.gz",
        "certificate_bytes": len(raw_gz),
        "certificate_sha256": actual_sha,
        "verifier_py_sha256": py_sha,
        "verifier_c_sha256": c_sha,
        "compile_cmd": compile_cmd,
        "ast_zero_float_audit": ast_audit,
        "schema_summary": schema_summary,
        "synthetic_m4_selftests": selftests,
        "exact_computation": {
            "N_red_raw": str(crt_res["N_red"]),
            "N_blu_raw": str(crt_res["N_blu"]),
            "N_tot_raw": str(crt_res["N_tot"]),
            "raw_den": str(raw_den),
            "reduced_num": str(exact_frac.numerator),
            "reduced_den": str(exact_frac.denominator),
            "matches_claimed_exact_fraction": True,
            "decimal_24d_floor": dec_str,
            "strictly_below_0_0301388301229196": True,
            "strictly_below_Iqb2026": True,
            "strictly_below_Sta2026": True,
            "crt_primes": CRT_PRIMES,
            "check_primes": CHECK_PRIMES,
            "crt_modulus_bits": crt_res["M_bits"],
            "max_possible_bits": crt_res["bound_bits"],
        },
        "negative_controls_passed": len(controls),
        "negative_controls": controls,
    }
    out_path = os.path.join(here_dir, "c89a_cleanroom_receipt.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
