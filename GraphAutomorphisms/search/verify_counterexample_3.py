#!/usr/bin/env python3
"""Independent re-verification of the THIRD Midas counterexample (graph r4v3_00_00_01_11_12_22,
rank 4), reported by run_rank4_decide2.py. Adapted from verify_counterexample.py: data block, and the
exhaustive range is entry sum <= |F_MIN| (the minimal entry sum is at most that) instead of |F| - 1.

Nothing here imports midas_search.py, fastenum.c or run_search.py: paths, train track,
irreducibility, homotopy equivalence and Perron roots are all re-implemented, with different
algorithms where possible:

  * train track      -- (a) closure of the turns of the edge images under Df (as in the search), and
                         (b) brute force: f^k(e) reduced for every edge e and k <= K;
  * irreducible      -- (I + M)^(n-1) > 0 entrywise;
  * homotopy equiv.  -- induced map on pi_1(G, v0) (spanning tree), then Nielsen reduction of the
                        images of the free basis: a tuple of n words is a basis of F_n iff its
                        Nielsen reduction consists of n letters (up to inversion), one per generator;
  * stretch          -- exact: characteristic polynomial, its real roots isolated by sympy with
                        rational endpoints; comparisons are between disjoint rational intervals.

Claim checked:  f is an irreducible expanding train track homotopy equivalence with entry sum s_f
and stretch lambda_f, and EVERY irreducible expanding train track homotopy equivalence with entry
sum <= s_f - 1 has stretch > lambda_f, and at least one such map exists.  Then no map has both the
minimal entry sum (which is <= s_f - 1) and the minimal stretch (which is <= lambda_f): the Midas
Conjecture fails for the graph.
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

X = sp.Symbol("x")

# ---- the reported data (results/COUNTEREXAMPLE_RAW.txt) ----
NV = 3
SRC = [0, 0, 0, 1, 1, 2]
TGT = [0, 0, 1, 1, 2, 2]
NE = len(SRC)
PHI = (2, 0, 0)
F = ((11,), (11, 9, 7, 8), (9, 5), (4, 8, 11, 9, 5, 0), (0,), (2,))
F_MIN = ((6,), (5, 0, 4), (8, 10), (10,), (9, 5), (2,))  # a valid map with entry sum 10


def start(d):
    return TGT[d >> 1] if d & 1 else SRC[d >> 1]


def finish(d):
    return SRC[d >> 1] if d & 1 else TGT[d >> 1]


def inv(p):
    return tuple(d ^ 1 for d in reversed(p))


def reduce(w):
    st = []
    for d in w:
        if st and st[-1] == d ^ 1:
            st.pop()
        else:
            st.append(d)
    return tuple(st)


def is_reduced(w):
    return all(a != b ^ 1 for a, b in zip(w, w[1:]))


def is_path(u, w, p):
    for d in p:
        if start(d) != u:
            return False
        u = finish(d)
    return u == w


def image(E, d):
    return E[d >> 1] if d % 2 == 0 else inv(E[d >> 1])


def apply(E, w):
    return tuple(x for d in w for x in image(E, d))


def matrix(E):
    M = [[0] * NE for _ in range(NE)]
    for i in range(NE):
        for d in E[i]:
            M[i][d >> 1] += 1
    return M


# ---- checks ----

def valid_graph_map(phi, E):
    return all(len(E[e]) > 0 and is_reduced(E[e]) and is_path(phi[SRC[e]], phi[TGT[e]], E[e])
               for e in range(NE))


def irreducible(M):
    A = np.array(M, dtype=object) + np.eye(NE, dtype=object)
    P = np.eye(NE, dtype=object)
    for _ in range(NE - 1):
        P = P.dot(A)
    return all(P[i][j] > 0 for i in range(NE) for j in range(NE))


def tt_turns(E):
    R = set()
    for d in range(2 * NE):
        l = image(E, d)
        R.update(zip(l, l[1:]))
    stack = list(R)
    while stack:
        a, b = stack.pop()
        t = (image(E, a)[-1], image(E, b)[0])
        if t not in R:
            R.add(t)
            stack.append(t)
    return all(not (a >> 1 == b >> 1 and a != b) for a, b in R)


def tt_brute(E, K=8):
    for e in range(NE):
        w = (2 * e,)
        for _ in range(K):
            w = apply(E, w)
            if not is_reduced(w):
                return False
    return True


# pi_1 via a spanning tree rooted at 0
def tree():
    parent = {0: None}
    order = [0]
    for v in order:
        for e in range(NE):
            for a, b, d in ((SRC[e], TGT[e], 2 * e), (TGT[e], SRC[e], 2 * e + 1)):
                if a == v and b not in parent:
                    parent[b] = d          # letter from parent to b
                    order.append(b)
    T = {parent[v] >> 1 for v in parent if parent[v] is not None}
    return parent, T


PARENT, TREE = tree()
GENS = [e for e in range(NE) if e not in TREE]


def root_path(v):
    p = []
    while PARENT[v] is not None:
        d = PARENT[v]
        p.append(d)
        v = start(d)
    return tuple(reversed(p))


def loop_word(w):
    """word in the free basis GENS (as signed indices +-(k+1)) of a closed path w"""
    out = []
    for d in w:
        e = d >> 1
        if e in GENS:
            k = GENS.index(e) + 1
            out.append(k if d % 2 == 0 else -k)
    return free_red(out)


def free_red(w):
    st = []
    for x in w:
        if st and st[-1] == -x:
            st.pop()
        else:
            st.append(x)
    return st


def pi1_images(phi, E):
    """images of the generators of pi_1(G, 0) in pi_1(G, 0), via the path from 0 to phi(0)"""
    c = root_path(phi[0])
    imgs = []
    for e in GENS:
        loop = root_path(SRC[e]) + (2 * e,) + inv(root_path(TGT[e]))
        w = c + apply(E, loop) + inv(c)
        assert is_path(0, 0, w)
        imgs.append(loop_word(w))
    return imgs


def winv(w):
    return [-x for x in reversed(w)]


def nielsen_is_basis(words):
    words = [list(w) for w in words]
    n = len(words)
    changed = True
    while changed:
        changed = False
        if any(len(w) == 0 for w in words):
            return False
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                for cand in (words[i] + words[j], words[i] + winv(words[j]),
                             words[j] + words[i], winv(words[j]) + words[i]):
                    c = free_red(cand)
                    if len(c) < len(words[i]):
                        words[i] = c
                        changed = True
                        break
                if changed:
                    break
            if changed:
                break
    if not all(len(w) == 1 for w in words):
        # a Nielsen-reduced tuple generating F_n consists of letters; anything longer generates
        # a proper subgroup only if no length-preserving move helps.  Report undecided.
        return None
    return sorted(abs(w[0]) for w in words) == list(range(1, n + 1))


def stallings_generates(words, n):
    """Do the words (signed indices +-1..+-n) generate F_n? Stallings folding, written here
    independently: build the wedge of the words' cycles at a base vertex, fold until
    deterministic, and test for a single vertex with every label k = 1..n on one loop.
    A generating n-tuple of F_n is a basis (F_n is Hopfian)."""
    parent = {}

    def find(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    edges = set()
    nxt = [1]
    base = 0
    for w in words:
        if not w:
            continue
        cur = base
        for i, x in enumerate(w):
            if i == len(w) - 1:
                v = base
            else:
                v = nxt[0]; nxt[0] += 1
            a, b, k = (cur, v, x) if x > 0 else (v, cur, -x)
            edges.add((a, k, b))
            cur = v
    changed = True
    while changed:
        changed = False
        es = {(find(a), k, find(b)) for a, k, b in edges}
        out, inc = {}, {}
        for a, k, b in es:
            if (a, k) in out and find(out[(a, k)]) != find(b):
                parent[find(b)] = find(out[(a, k)]); changed = True; break
            out[(a, k)] = b
            if (b, k) in inc and find(inc[(b, k)]) != find(a):
                parent[find(a)] = find(inc[(b, k)]); changed = True; break
            inc[(b, k)] = a
        edges = es
    es = {(find(a), k, find(b)) for a, k, b in edges}
    verts = {a for a, _, _ in es} | {b for _, _, b in es}
    return verts == {find(base)} and sorted(k for _, k, _ in es) == list(range(1, n + 1))


def homotopy_equivalence(phi, E):
    """Nielsen reduction; when the naive Nielsen procedure is stuck (None), decide by folding."""
    imgs = pi1_images(phi, E)
    r = nielsen_is_basis(imgs)
    if r is None:
        r = stallings_generates(imgs, len(GENS))
        STATS_FOLD[r] += 1
    return r


STATS_FOLD = {True: 0, False: 0}


def perron_exact(M):
    cp = sp.Matrix(M).charpoly(X).as_expr()
    roots = sp.Poly(cp, X).intervals()  # real roots, disjoint rational isolating intervals
    best = max(roots, key=lambda r: r[0][1])
    return cp, best[0]


def lt_exact(M1, M2):
    """Perron root of M1 < Perron root of M2, decided exactly"""
    cp1, cp2 = sp.Matrix(M1).charpoly(X).as_expr(), sp.Matrix(M2).charpoly(X).as_expr()
    r1 = max(sp.real_roots(cp1))
    r2 = max(sp.real_roots(cp2))
    return bool(sp.simplify(r1 - r2) < 0) if r1 != r2 else False


def main():
    out = []

    def say(s):
        print(s)
        out.append(s)

    say(f"graph: V={NV}, edges " + " ".join(f"e{e}:{SRC[e]}->{TGT[e]}" for e in range(NE)))
    for name, phi, E in (("f (counterexample)", PHI, F), ("f_min (minimal entry sum)", None, F_MIN)):
        if phi is None:
            phi = next(p for p in itertools.product(range(NV), repeat=NV) if valid_graph_map(p, E))
        M = matrix(E)
        cp, iv = perron_exact(M)
        say(f"{name}: phi={phi} emap={E}")
        say(f"  graph map: {valid_graph_map(phi, E)}   entry sum: {sum(map(sum, M))}")
        say(f"  irreducible: {irreducible(M)}   train track (turns): {tt_turns(E)}   "
            f"(iterates k<=8): {tt_brute(E)}")
        say(f"  homotopy equivalence (Nielsen): {homotopy_equivalence(phi, E)}   "
            f"pi_1 images: {pi1_images(phi, E)}")
        say(f"  charpoly: {sp.factor(cp)}   Perron root in [{iv[0]}, {iv[1]}] "
            f"~ {float(max(sp.real_roots(cp))):.10f}")
    Mf = matrix(F)
    lam_f = max(sp.real_roots(sp.Matrix(Mf).charpoly(X).as_expr()))
    lam_f_hi = Fraction(*sp.Rational(perron_exact(Mf)[1][1]).as_numer_denom())

    # ---- exhaustive: every valid map with entry sum <= |F_MIN| has stretch > lambda_f ----
    s_max = sum(map(len, F_MIN))  # minimal entry sum <= s_max
    L = s_max - (NE - 1)
    paths = {(u, w): [] for u in range(NV) for w in range(NV)}

    def dfs(p, u, v):
        if p:
            paths[(u, v)].append(tuple(p))
        if len(p) == L:
            return
        for d in range(2 * NE):
            if start(d) == v and (not p or d != p[-1] ^ 1):
                p.append(d)
                dfs(p, u, finish(d))
                p.pop()
    for u in range(NV):
        dfs([], u, u)
    stats = dict(assignments=0, irreducible=0, below=0, below_tt=0, below_tt_he=0, undecided=0)
    min_sum_valid = None
    lam_hi = float(lam_f) + 1e-6
    for phi in itertools.product(range(NV), repeat=NV):
        cand = [sorted(paths[(phi[SRC[e]], phi[TGT[e]])], key=len) for e in range(NE)]

        def rec(k, budget, E):
            nonlocal min_sum_valid
            if k == NE:
                stats["assignments"] += 1
                M = matrix(E)
                if not irreducible(M):
                    return
                stats["irreducible"] += 1
                rho = max(abs(np.linalg.eigvals(np.array(M, dtype=float))))
                if rho > lam_hi:
                    return  # certainly above lambda_f (float margin 1e-6 >> rounding)
                stats["below"] += 1
                if not tt_turns(E):
                    return
                stats["below_tt"] += 1
                he = homotopy_equivalence(phi, E)
                if he is None:
                    stats["undecided"] += 1
                    say(f"  UNDECIDED HE: phi={phi} E={E}")
                    return
                if not he:
                    return
                # valid map with stretch <= lambda_f + 1e-6: compare exactly
                stats["below_tt_he"] += 1
                if not lt_exact(Mf, M):
                    say(f"  VALID MAP WITH STRETCH <= lambda_f: phi={phi} E={E}")
                return
            rem = NE - 1 - k
            for p in cand[k]:
                if len(p) + rem > budget:
                    break
                rec(k + 1, budget - len(p), E + [tuple(p)])
        rec(0, s_max, [])
    say(f"exhaustive check, entry sums <= {s_max}: {stats}")
    say(f"  homotopy-equivalence cases decided by Stallings folding (Nielsen stuck): {STATS_FOLD}")
    ok = stats["undecided"] == 0 and not any("VALID MAP WITH" in s for s in out)
    say("VERIFIED" if ok else "NOT VERIFIED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
