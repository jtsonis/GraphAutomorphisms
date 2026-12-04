#!/usr/bin/env python3
"""Cross-check the pure-Python enumerator against the C enumerator: for each graph and entry sum,
both must produce the same set of irreducible train-track homotopy equivalences."""
import sys
from run_search import graphs_of_rank
from midas_search import enumerate_maps, enumerate_fast

bad = 0
for r in (2, 3):
    for g in graphs_of_rank(r):
        for s in range(g.ne + 1, g.ne + 5):
            a = sorted((f.phi, f.emap) for f in enumerate_maps(g, s, smin=s))
            b = sorted((f.phi, f.emap) for f in enumerate_fast(g, s, 1e9))
            ok = a == b
            bad += not ok
            print(f"{g.name:28s} s={s:2d} python={len(a):6d} C={len(b):6d} {'OK' if ok else 'MISMATCH'}",
                  flush=True)
sys.exit(1 if bad else 0)
