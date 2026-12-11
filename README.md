# Certified Upper Bound $c_2 \le 7{,}180{,}289 / 2{,}000{,}000 = 3.5901445$ for the 2D Centered Hardy–Littlewood Maximal Constant ($C_{47}$)

**AIRR.SCIENCE Record:** [`ARR-2026-1Z251Y2J12890RQ4`](https://airr.science/papers/ARR-2026-1Z251Y2J12890RQ4/)  
**ARK:** `ark:/77985/a1arr20261z251y2j12890rq4`  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Result

We establish the new certified upper bound for Problem $C_{47}$ (the sharp weak-$(1,1)$ constant $c_2$ of the centered 2D Hardy–Littlewood maximal operator for axis-parallel squares):

$$c_2 \le \frac{7{,}180{,}289}{2{,}000{,}000} = 3.5901445$$

improving `[Pinho2026c]` (`1149/320 = 3.590625*`, Dec 1, 2026) by **`-0.0004805`**, `[Kir2026]` (`3.590869*`, Nov 26, 2026) by **`-0.0007245`**, `[Tom2026]` (`3.59123*`, Nov 2026) by **`-0.0010855`**, and `[Lin2026]` (`3.879`, best refereed) by **`-0.2888555`**.

### Certificate Parameters (`cert/cert_c47_world_record.json`)
- Stability exponent: $\alpha = 19/16 = 1.1875$
- Grid spacing: $h = 1/40 = 0.025$
- Radial cutoff: $R = 33/20 = 66h = 1.65$
- Singular coefficient: $c = 177{,}901{,}867 / 100{,}002{,}200 \approx 1.778979532450$
- Canonical $D_4$-symmetric cubic B-spline knots: `1,116`
- Exact half-mass: `3.5901444328864987332698... < 7180289/2000000 = 3.5901445`
- SHA-256: `6dab05c4fbb0e04c849cbdc121e5f70adfb8c9de525ba1703309ed26d1200034`

## Five-Pillar Independent Verification

1. **Unmodified Community Reference Verifier (`kir_verify_mpmath.py`, 61-digit mpmath):** `ACCEPT` in `42.728s` (`C1`: `2,446` boxes depth `13`; `C2`: `40,195` boxes depth `26`; `C4`: `43,968` boxes depth `10`).
2. **Clean-Room C99 + 64/128-bit MPFR + Hardware `FE_UPWARD` (`verify/verify_c99_c47.c`):** `C99 ACCEPT` in `14.759s` (`C1`: `1,232` boxes depth `8`; `C2`: `1,989` boxes depth `19`; `C4`: `65,575` boxes depth `12`).
3. **12-Point 80-Digit Black-Box Raw Cauchy–Lévy Principal-Value Quadrature (`verify/verify_quad.py`):** `12/12 PASS`.
4. **8/8 Adversarial Negative Controls (`verify/run_neg_controls.py`):** `16/16 REJECT` across both verifiers with 100% matching failing conditions (`C3, C1, C4, C2, C4, C1, C4, C1`).
5. **Standalone `Init`-Only Lean 4.36.0 (`lean/C47Formal.lean`, `lean/C47CertCheck.lean`, `lean/AuditAxioms.lean`):** `28/28` theorems (`0` errors, `0` warnings, `0 sorry`, `0 native_decide`; all 9 certificate-clearing theorems in `C47CertCheck.lean` depend on **zero axioms**).

## Quick Reproduction

```bash
make verify
```
