#!/usr/bin/env python3
"""8/8 Adversarial Negative Control Suite for C_47 certificates."""
import copy, json, os, subprocess, sys, tempfile, time
from fractions import Fraction

def add_frac(s, d):
    f = Fraction(s) + d
    return f"{f.numerator}/{f.denominator}"

def mul_frac(s, d):
    f = Fraction(s) * d
    return f"{f.numerator}/{f.denominator}"

def main():
    cert_path = sys.argv[1]
    c99_bin = sys.argv[2]
    kir_py = sys.argv[3] if len(sys.argv) > 3 else None
    base = json.load(open(cert_path))
    h, R = Fraction(base["h"]), Fraction(base["R"])
    obs_key = ann_key = ext_key = None
    for k in sorted(base["a"].keys()):
        i, j = map(int, k.split(","))
        r = (i + j) * h
        if obs_key is None and Fraction(9, 10) <= r <= Fraction(1, 1): obs_key = k
        if ann_key is None and Fraction(11, 10) <= r <= Fraction(13, 10) and j >= 2: ann_key = k
        if ext_key is None and r >= R: ext_key = k

    controls = []
    d1 = copy.deepcopy(base); d1["bound"] = add_frac(d1["bound"], Fraction(-1, 1000))
    controls.append(("N1_C3_bound_too_low", d1))
    d2 = copy.deepcopy(base); d2["a"][ext_key] = "-1/100"
    controls.append(("N2_C1_negative_exterior_knot", d2))
    d3 = copy.deepcopy(base); d3["a"][obs_key] = add_frac(d3["a"][obs_key], Fraction(-1, 50))
    controls.append(("N3_C2_obstacle_dip", d3))
    d4 = copy.deepcopy(base); d4["c"] = mul_frac(d4["c"], Fraction(99, 100))
    for k in d4["a"]: d4["a"][k] = mul_frac(d4["a"][k], Fraction(99, 100))
    controls.append(("N4_C2_global_under_scaling", d4))
    d5 = copy.deepcopy(base); d5["a"][ann_key] = add_frac(d5["a"][ann_key], Fraction(1, 20)); d5["bound"] = add_frac(d5["bound"], Fraction(1, 10))
    controls.append(("N5_C4_annulus_hump", d5))
    d6 = copy.deepcopy(base); d6["c"] = add_frac(d6["c"], Fraction(-1, 20)); d6["a"]["0,0"] = add_frac(d6["a"]["0,0"], Fraction(1, 5)); d6["bound"] = add_frac(d6["bound"], Fraction(1, 2))
    controls.append(("N6_C4_singular_c_drop", d6))
    d7 = copy.deepcopy(base); d7["alpha"] = add_frac(d7["alpha"], Fraction(1, 100)); d7["bound"] = add_frac(d7["bound"], Fraction(1, 2))
    controls.append(("N7_alpha_shift", d7))
    d8 = copy.deepcopy(base); d8["R"] = add_frac(d8["R"], Fraction(-1, 50)); d8["bound"] = add_frac(d8["bound"], Fraction(1, 2))
    controls.append(("N8_R_shrink", d8))

    with tempfile.TemporaryDirectory() as td:
        for name, obj in controls:
            p = os.path.join(td, f"{name}.json")
            json.dump(obj, open(p, "w"))
            r1 = subprocess.run([c99_bin, p, "24"], env={**os.environ, "OMP_NUM_THREADS": "4"},
                                capture_output=True, text=True, timeout=60)
            assert r1.returncode != 0, f"C99 FAILED TO REJECT {name}!"
            msg = f"  [PASS] {name:28s} | C99=REJ"
            if kir_py:
                r2 = subprocess.run([sys.executable, kir_py, p, "--max-depth", "32"],
                                    capture_output=True, text=True, timeout=180)
                assert r2.returncode != 0, f"Kir FAILED TO REJECT {name}!"
                msg += " | Kir=REJ"
            print(msg, flush=True)
    print("ALL 8/8 ADVERSARIAL NEGATIVE CONTROLS REJECTED!")

if __name__ == "__main__":
    main()
