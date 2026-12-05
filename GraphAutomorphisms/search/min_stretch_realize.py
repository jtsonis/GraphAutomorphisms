"""Second stage of the complete minimal-stretch search (first stage: min_stretch_enum.c).

Usage: ./min_stretch_enum CAP PART NPARTS > leaves.out ; python3 min_stretch_realize.py leaves.out
For every candidate (vertex map, matrix) printed by min_stretch_enum, enumerates all reduced paths
realizing each row with exactly those edge counts, and keeps the maps that are train tracks and
homotopy equivalences (irreducibility is asserted). Prints the valid maps grouped by matrix, with
exact characteristic polynomial and Perron root."""
import sys, itertools
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from midas_search import G, Pi1, is_train_track, is_homotopy_equiv, is_irreducible_masks
import sympy as sp
g = G("cex", 4, [0,0,1,1,2,2], [0,1,2,3,3,3]); NE = 6
pi = Pi1(g)
def start(d): return g.src[d>>1] if d%2==0 else g.tgt[d>>1]
def fin(d): return g.tgt[d>>1] if d%2==0 else g.src[d>>1]
cache = {}
def paths(u, w, cnt):
    key = (u, w, cnt)
    if key in cache: return cache[key]
    out, c, p = [], list(cnt), []
    def dfs(v, left):
        if left == 0:
            if v == w: out.append(tuple(p))
            return
        for d in range(2*NE):
            if c[d>>1] and start(d) == v and (not p or d != p[-1]^1):
                c[d>>1] -= 1; p.append(d); dfs(fin(d), left-1); p.pop(); c[d>>1] += 1
    dfs(u, sum(c)); cache[key] = out; return out
x = sp.Symbol("x")
nleaf = nreal = 0; found = []
for line in open(sys.argv[1]):
    h, m = line.split("|"); phi = tuple(map(int, h.split())); a = list(map(int, m.split()))
    M = [tuple(a[6*i:6*i+6]) for i in range(6)]
    nleaf += 1
    rows = [paths(phi[g.src[i]], phi[g.tgt[i]], M[i]) for i in range(NE)]
    if any(not r for r in rows): continue
    nreal += 1
    for emap in itertools.product(*rows):
        if is_train_track(NE, emap) and is_homotopy_equiv(pi, phi, emap):
            assert is_irreducible_masks(NE, emap)
            found.append((phi, emap, M))
print(f"leaves={nleaf} realizable_matrices={nreal} valid_maps={len(found)}")
mats = {}
for phi, e, M in found: mats.setdefault(tuple(M), []).append((phi, e))
for M, fs in sorted(mats.items(), key=lambda kv: float(max(sp.real_roots(sp.Matrix(kv[0]).charpoly(x).as_expr())))):
    cp = sp.Matrix(M).charpoly(x).as_expr()
    r = max(sp.real_roots(cp))
    print(f"rho={float(r):.10f} charpoly={sp.factor(cp)} sum={sum(map(sum,M))} M={[list(r_) for r_ in M]} maps={len(fs)}")
    for phi, e in fs: print("     ", phi, e)
