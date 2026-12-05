#!/usr/bin/env python3
"""Cross-check matenum3 (matrix method) against fastenum (path enumeration by entry sum):
both must produce the same set of valid maps with stretch <= CAP (exact), for each entry sum
s <= SMAX.  Usage: python3 crosscheck_mat.py "NV; edges" CAP SMAX"""
import os, sys
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from midas_search import enumerate_fast, exact_perron, trans_matrix
from matsearch2 import parse_graph, run_c, parse
g = parse_graph(sys.argv[1], "x"); cap = sp.nsimplify(sys.argv[2]); smax = int(sys.argv[3])
files, tot = run_c(g, float(cap), 4, "/tmp/claude-0/s/436186770276/scratchpad/xc")
_, found, res = parse(g, files)
A = {}
for r, M, cp, fs in res:
    if r <= cap:
        for phi, e in fs:
            A.setdefault(sum(map(sum, M)), set()).add((phi, e))
ok = True
for s in range(g.ne + 1, smax + 1):
    B = set()
    for f in enumerate_fast(g, s, float(cap) + 1e-6, jobs=4):
        if exact_perron(trans_matrix(g.ne, f.emap)) <= cap:
            B.add((f.phi, f.emap))
    a = A.get(s, set())
    print(f"s={s}: matenum3 {len(a)}  fastenum {len(B)}  {'OK' if a == B else 'MISMATCH'}", flush=True)
    ok &= a == B
print("ALL OK" if ok else "MISMATCH FOUND")
