#!/usr/bin/env python3
"""Simulate the homotopy-equivalence refutation certificate `notHEB` (FiniteRange.lean) on top of
finite_range_sim: a homotopy equivalence induces a bijection c -> c A on the cycle space (A = signed
transition matrix, `GraphMap.cycles_bijOn`).  Certificate of failure: w in {0,1}^E, h in {0,1}^V,
a cycle z (from a fixed basis) with A w = delta h (mod 2) and z . w odd.  Then every c A (c a
cycle) has (c A) . w = c . (A w) = (boundary c) . h = 0 (mod 2), so z is not in the image."""
import itertools, sys
import finite_range_sim as F
from run_search import graphs_of_rank


def cycle_basis(g):
    # spanning tree by BFS from 0; each non-tree edge gives a fundamental cycle
    parent = {0: None}
    order = [0]
    tree = set()
    for v in order:
        for e in range(g.ne):
            for a, b in ((g.src[e], g.tgt[e]), (g.tgt[e], g.src[e])):
                if a == v and b not in parent:
                    parent[b] = (e, a)
                    tree.add(e)
                    order.append(b)

    def path_to_root(v):  # signed edge vector of the tree path root -> v
        vec = [0] * g.ne
        while parent[v] is not None:
            e, a = parent[v]
            vec[e] += 1 if g.tgt[e] == v else -1
            v = a
        return vec
    basis = []
    for e in range(g.ne):
        if e in tree:
            continue
        z = [0] * g.ne
        z[e] = 1
        ps, pt = path_to_root(g.src[e]), path_to_root(g.tgt[e])
        z = [z[i] + ps[i] - pt[i] for i in range(g.ne)]
        basis.append(z)
    return basis


def signed(n, E):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for d in E[i]:
            A[i][d >> 1] += 1 if d % 2 == 0 else -1
    return A


def not_he(g, E, basis):
    n, V = g.ne, g.nv
    A = signed(n, E)
    for w in itertools.product((0, 1), repeat=n):
        Aw = [sum(A[e][j] * w[j] for j in range(n)) for e in range(n)]
        for h in itertools.product((0, 1), repeat=V):
            if all((Aw[e] - (h[g.tgt[e]] - h[g.src[e]])) % 2 == 0 for e in range(n)):
                if any(sum(z[e] * w[e] for e in range(n)) % 2 for z in basis):
                    return True
    return False


if __name__ == "__main__":
    name = sys.argv[1]
    m, S = int(sys.argv[2]), int(sys.argv[3])
    c = [int(x) for x in sys.argv[4].split(",")]
    P, Q, KT = int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
    g = next(x for x in graphs_of_rank(int(name[1])) if x.name == name)
    basis = cycle_basis(g)
    print("basis", basis)
    orig = F.not_tt
    F.not_tt = lambda n, E, K: orig(n, E, K) or not_he(g, E, basis)
    st, fails = F.simulate(g, m, S, c, P, Q, K_TT=KT)
    for f in fails[:5]:
        print("FAIL", f)
