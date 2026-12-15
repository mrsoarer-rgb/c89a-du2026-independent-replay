# Independent Clean-Room Replay: $C_{89a}$ (`[Du2026-89a]`, $0.0301388301229196$)

Independent zero-float, zero-shared-code replay of the unequal-weight $7{,}680$-block step-graphon upper bound certificate of G. Du (`[Du2026-89a]`, `math-optimization-problems/c89a-ramsey-multiplicity-constant`, commit `7a90379e6ccdb4b74fc9b5367e3d151960dbc837`).

## Scope & Provenance

- **Upstream data read:** `upper-bound-exact/certificate/cert_c89a_k4_ub.json.gz` (`4,929,767` bytes, SHA-256 `e4d5bdc7354c459ba86031847f290802dabd7769ef77b91ee63004b6ac0e8222`), `upper-bound-exact/SPEC.md`, and `upper-bound-exact/PROOF.md`.
- **Clean-room discipline:** None of the author's verification scripts (`verify_stdlib.py`, `verify_engine1_crt.py`, `test_negative_controls.py`) were read or executed.
- **Orthogonal algorithm:** Direct enumeration over all active unordered coarse 4-tuples $0 \le a \le b \le c \le d < 192$ with exact multinomial multiplicities and generic leaf-peeling / small-core sub-block contraction in zero-float ISO C99 (`uint64_t` / `__uint128_t`) modulo 10 distinct 30-bit CRT primes (`300`-bit product $\gg 2 \cdot (2 W_{\mathrm{sum}}^4 D^6) < 2^{262}$) plus 2 independent check primes (`1073741621`, `1073741567`), without using the upstream `C + G` 6-term decomposition.
- **Verification scope:** Independently certifies the exact finite weighted step-graphon density $c_4(W) = t(K_4, W) + t(K_4, 1 - W)$ and strict inequality against `301388301229196 / 10^16`, `[Iqb2026]`, and `[Sta2026]`. The standard blow-up realization inequality $C_{89a} \le c_4(W)$ (Thomason 1989; Lovász 2012) is cited rather than formalized here.

## Verified Receipts

- **Zero-float AST audit (`verify_c89a_cleanroom.py`):** `float_consts=0, float_names=0, div_ops=0, banned_imports=[]`; C99 engine compiled with `-O3 -std=c99 -Wall -Wextra -Werror`.
- **Synthetic $O(m^4)$ brute-force self-tests (`4/4` exact match):** Exact bit-for-bit equality against naive 4-nested-loop integer summation on 4 unequal-weight synthetic instances covering all 11 fractional-edge 4-vertex topologies and diagonal self-loops.
- **Schema & symmetry invariants:** `n=192, K=13, q=40, m=7680, D=16777216, W_sum=503316504`, weights in `[47038, 86600]`, exact symmetry of `Cc_r`, reciprocity/irreflexivity of `nb`, exact transpose symmetry `F_q[a][k][s][t] == F_q[b][rk][t][s]` and bounds `0 <= F_q <= D`.
- **Exact rational evaluation (matches `claimed_c4_num / claimed_c4_den` identically):**
  - Raw Red numerator: `21527926758749201236017138588713866789424390706297452249732043424779262804080`
  - Raw Blue numerator: `21605151334444656896923374225533453813653461276909604567486799804809732472944`
  - Reduced fraction: `1347908690412308066654391025445228768846182874475220525538088850924656102407 / 44723324857499088630017415751205910180002103085636290898536363352672413155328` (`0.030138830122919501776656... < 0.0301388301229196`).
- **Red negative controls (`6/6` rejected):** asymmetric `F_q` tamper, out-of-range `F_q > D`, zero weight `W_q = 0`, symmetric 1-ULP `F_q` tamper, tightened bound `0.0301388301229195`, and SHA-256 tamper.
- **Dual-architecture confirmation:** Confirmed bit-for-bit on both `Linux x86_64` and `macOS ARM64` under `python3 -I -B -W error`.

## Reproduction

```bash
curl -fsSL -o cert_c89a_k4_ub.json.gz \
  https://raw.githubusercontent.com/math-optimization-problems/c89a-ramsey-multiplicity-constant/7a90379e6ccdb4b74fc9b5367e3d151960dbc837/upper-bound-exact/certificate/cert_c89a_k4_ub.json.gz
echo "e4d5bdc7354c459ba86031847f290802dabd7769ef77b91ee63004b6ac0e8222  cert_c89a_k4_ub.json.gz" | sha256sum -c -
python3 -I -B -W error verify_c89a_cleanroom.py cert_c89a_k4_ub.json.gz
```

## Files and SHA-256 Digests

- `verify_c89a_cleanroom.py`: `c699bd1da33427c3a7e386a5cdf95a1150b8c7ec93136bb9340432c6d3a9aa2e`
- `verify_c89a_engine.c`: `69fdb2bb08e4bc411a87937dd93d7630ce735e8293b0d89f64bc7f082dff394e`

## Author & AI Disclosure

- **Author:** Reid Ryo Kawane (`@mrsoarer-rgb`, ORCID: `0009-0001-5616-7112`)
- **License:** Apache-2.0
- **AI assistance:** Prepared with AI assistance under the human author's direction, review, and verification.
