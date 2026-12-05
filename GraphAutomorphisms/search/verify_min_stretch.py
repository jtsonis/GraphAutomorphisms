#!/usr/bin/env python3
"""Independent exact re-check of the minimal-stretch and minimal-entry-sum maps of the
counterexample graph r3v4_00_01_12_13_23_23 (uses only verify_counterexample.py's checks:
own path code, turn closure + brute-force iterates, Nielsen reduction, sympy exact roots).

Reads results/min_stretch_golden.out (all 32 maps with stretch <= golden ratio, from the complete
matrix enumeration min_stretch_enum.c + min_stretch_realize.py) and results/min_entry_sum_maps.out
(all 16 maps with entry sum 10, from fastenum)."""
import os, re, sys
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_counterexample as V
X = V.X
GOLD = (1 + sp.sqrt(5)) / 2
TRIB = sp.CRootOf(X**3 - X**2 - X - 1, 0)

def load(path, pat):
    out = []
    for line in open(path):
        m = re.search(pat, line)
        if m:
            out.append((eval(m.group(1)), eval(m.group(2))))
    return out

def check(phi, E, target):
    M = V.matrix(E)
    ok = (V.valid_graph_map(phi, E) and V.irreducible(M) and V.tt_turns(E) and V.tt_brute(E, 10)
          and V.homotopy_equivalence(phi, E) is True)
    cp = sp.Poly(sp.Matrix(M).charpoly(X).as_expr(), X)
    rho = max(sp.real_roots(cp))
    return ok and sp.simplify(rho - target) == 0, sum(map(sum, M))

def main():
    R = os.path.join(HERE, "..", "results")
    gold = load(os.path.join(R, "min_stretch_golden.out"), r"^\s+(\(\d.*?\)) (\(\(.*\)\))\s*$")
    mins = load(os.path.join(R, "min_entry_sum_maps.out"), r"phi=(\(.*?\)) emap=(\(.*\))")
    allok = len(gold) == 32 and len(mins) == 16
    for name, maps, target in (("stretch = golden ratio", gold, GOLD), ("entry sum 10", mins, TRIB)):
        sums = {}
        for phi, E in maps:
            ok, s = check(phi, E, target)
            allok &= ok
            sums[s] = sums.get(s, 0) + 1
            if not ok:
                print("FAILED", phi, E)
        print(f"{name}: {len(maps)} maps, all valid with the expected exact stretch; entry sums {sums}")
    print("VERIFIED" if allok else "NOT VERIFIED")
    return 0 if allok else 1

if __name__ == "__main__":
    sys.exit(main())
