# Graph 2 (r3v4_01_01_02_13_23_23): list every map with entry sum <= 9, the least Perron root
# among irreducible maps and among irreducible train tracks, and every valid map with its exact stretch.
# Run from search/: python3 verify_le9_graph2.py
import sys, itertools, collections
sys.path.insert(0, '.')
import numpy as np, sympy as sp
import verify_counterexample_2 as V
X = sp.Symbol('x')
NV, NE, SRC, TGT = V.NV, V.NE, V.SRC, V.TGT
S = 9; L = S - (NE - 1)
paths = {(u, w): [] for u in range(NV) for w in range(NV)}
def dfs(p, u, v):
    if p: paths[(u, v)].append(tuple(p))
    if len(p) == L: return
    for d in range(2*NE):
        if V.start(d) == v and (not p or d != p[-1]^1):
            p.append(d); dfs(p, u, V.finish(d)); p.pop()
for u in range(NV): dfs([], u, u)
st = collections.Counter(); valid = []; min_irr = (9, None); min_irrtt = (9, None)
for phi in itertools.product(range(NV), repeat=NV):
    cand = [sorted(paths[(phi[SRC[e]], phi[TGT[e]])], key=len) for e in range(NE)]
    def rec(k, budget, E):
        global min_irr, min_irrtt
        if k == NE:
            st['assignments'] += 1
            M = V.matrix(E)
            if not V.irreducible(M): return
            st['irreducible'] += 1
            rho = max(abs(np.linalg.eigvals(np.array(M, dtype=float))))
            if rho < min_irr[0]: min_irr = (rho, (phi, tuple(E)))
            if not V.tt_turns(E): return
            st['irreducible_tt'] += 1
            if rho < min_irrtt[0]: min_irrtt = (rho, (phi, tuple(E)))
            he = V.homotopy_equivalence(phi, E)
            if he is None: st['undecided'] += 1; print('UNDECIDED', phi, E); return
            if not he: return
            st['valid'] += 1
            valid.append((phi, tuple(E), sum(map(sum, M)), sp.factor(sp.Matrix(M).charpoly(X).as_expr())))
            return
        rem = NE - 1 - k
        for p in cand[k]:
            if len(p) + rem > budget: break
            rec(k+1, budget-len(p), E + [tuple(p)])
    rec(0, S, [])
print(dict(st))
print('min Perron root, irreducible:', min_irr)
print('min Perron root, irreducible train track:', min_irrtt)
gold = sp.GoldenRatio
for phi, E, s, cp in valid:
    lam = max(sp.real_roots(sp.Poly(cp, X)))
    print(s, phi, E, cp, 'stretch == phi' if sp.simplify(lam - gold) == 0 else f'stretch {float(lam)}')
