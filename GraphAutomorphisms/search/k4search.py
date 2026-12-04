#!/usr/bin/env python3
"""Exhaustive search for irreducible expanding train-track homotopy equivalences of K4
(the tetrahedron of the Lean `Graph` framework), by total edge-image length (= entry sum).

Letters: forward (e,True) = 2e, backward (e,False) = 2e+1.  inv(d) = d ^ 1.
"""
import sys, itertools
import numpy as np

SRC = [0, 1, 2, 3, 3, 3]
TGT = [1, 2, 0, 0, 1, 2]
NE, NV = 6, 4

def start(d): return SRC[d >> 1] if d % 2 == 0 else TGT[d >> 1]
def finish(d): return TGT[d >> 1] if d % 2 == 0 else SRC[d >> 1]

def inv_path(p): return tuple(x ^ 1 for x in reversed(p))

def reduced_paths(maxlen):
    """paths[(u,w)] = list of reduced edge paths u->w with 1 <= length <= maxlen"""
    paths = {(u, w): [] for u in range(NV) for w in range(NV)}
    def rec(u, cur, last):
        if cur:
            paths[(u0, finish(cur[-1]))].append(tuple(cur))
        if len(cur) == maxlen: return
        v = u if not cur else finish(cur[-1])
        for d in range(2 * NE):
            if start(d) != v: continue
            if cur and d == (cur[-1] ^ 1): continue
            cur.append(d); rec(u, cur, d); cur.pop()
    for u0 in range(NV):
        rec(u0, [], None)
    return paths

# ---------- homotopy-equivalence test: induced endomorphism of pi_1 is an automorphism ----------
TREE = {0, 1, 3}                 # e0,e1,e3 form a spanning tree
NONTREE = [2, 4, 5]              # generators of F_3
TPATH = {0: (), 1: (0,), 2: (0, 2), 3: (7,)}   # tree path v0 -> v

def letter_image(emap, d):
    return emap[d >> 1] if d % 2 == 0 else inv_path(emap[d >> 1])

def map_path(emap, p):
    out = []
    for d in p: out.extend(letter_image(emap, d))
    return tuple(out)

def free_reduce(w):
    st = []
    for x in w:
        if st and st[-1] == -x: st.pop()
        else: st.append(x)
    return st

def to_word(p):
    """edge path -> word in free group on non-tree edges (generator i+1 for NONTREE[i])"""
    w = []
    for d in p:
        e = d >> 1
        if e in TREE: continue
        g = NONTREE.index(e) + 1
        w.append(g if d % 2 == 0 else -g)
    return free_reduce(w)

def stallings_is_full(words, rank=3):
    parent = {}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    edges = set()
    nxt = [1]
    parent[0] = 0
    for w in words:
        cur = 0
        for i, x in enumerate(w):
            if i == len(w) - 1: nv = 0
            else:
                nv = nxt[0]; nxt[0] += 1; parent[nv] = nv
            edges.add((cur, x, nv)); edges.add((nv, -x, cur))
            cur = nv
    changed = True
    while changed:
        changed = False
        edges = {(find(a), x, find(b)) for (a, x, b) in edges}
        out = {}
        for (a, x, b) in edges:
            if (a, x) in out and out[(a, x)] != b:
                ra, rb = find(out[(a, x)]), find(b)
                if ra != rb:
                    parent[rb] = ra; changed = True
            else:
                out[(a, x)] = b
    verts = {find(a) for (a, x, b) in edges} | {find(b) for (a, x, b) in edges}
    if len(verts) != 1: return False
    labels = {x for (a, x, b) in edges}
    return all(g in labels and -g in labels for g in range(1, rank + 1))

def is_homotopy_equiv(phi, emap):
    words = []
    for e in NONTREE:
        loop = (TPATH_f(emap, phi, SRC[e]) + map_path(emap, (2 * e,)) +
                inv_path(TPATH_f(emap, phi, TGT[e])))
        t = TPATH[phi[0]]
        full = t + loop + inv_path(t)
        words.append(to_word(full))
    return stallings_is_full(words)

def TPATH_f(emap, phi, v):
    return map_path(emap, TPATH[v])

# ---------- train track via turns ----------
def is_train_track(emap):
    Df = [letter_image(emap, d)[0] for d in range(2 * NE)]
    turns = set()
    for d in range(2 * NE):
        li = letter_image(emap, d)
        for a, b in zip(li, li[1:]):
            turns.add(tuple(sorted((a ^ 1, b))))
    seen = set()
    stack = list(turns)
    while stack:
        t = stack.pop()
        if t in seen: continue
        seen.add(t)
        if t[0] == t[1]: return False
        stack.append(tuple(sorted((Df[t[0]], Df[t[1]]))))
    return True

# ---------- matrices ----------
def trans_matrix(emap):
    M = np.zeros((NE, NE), dtype=np.int64)
    for e in range(NE):
        for d in emap[e]: M[e, d >> 1] += 1
    return M

def is_irreducible(M):
    n = M.shape[0]
    R = (M > 0).astype(np.int64) | np.eye(n, dtype=np.int64)
    P = np.eye(n, dtype=np.int64)
    for _ in range(n): P = ((P @ R) > 0).astype(np.int64)
    return bool(P.all())

def perron(M):
    return max(np.linalg.eigvals(M.astype(float)).real)

# ---------- search ----------
def search(S, verbose=True):
    paths = reduced_paths(S - (NE - 1))
    results = []
    for phi in itertools.product(range(NV), repeat=NV):
        cand = [paths[(phi[SRC[e]], phi[TGT[e]])] for e in range(NE)]
        if any(len(c) == 0 for c in cand): continue
        emap = [None] * NE
        def rec(e, budget):
            if e == NE:
                yield tuple(emap); return
            rem = NE - e - 1
            for p in cand[e]:
                if len(p) + rem > budget: continue
                emap[e] = p
                yield from rec(e + 1, budget - len(p))
        for em in rec(0, S):
            tot = sum(len(p) for p in em)
            if tot < NE + 1: continue
            M = trans_matrix(em)
            if not is_irreducible(M): continue
            if not is_train_track(em): continue
            if not is_homotopy_equiv(phi, em): continue
            results.append((tot, perron(M), phi, em))
    return results

if __name__ == "__main__":
    S = int(sys.argv[1])
    res = search(S)
    res.sort(key=lambda r: (r[0], r[1]))
    print("total valid:", len(res))
    from collections import Counter
    c = Counter(r[0] for r in res)
    for k in sorted(c):
        best = min(r[1] for r in res if r[0] == k)
        print(f"entry sum {k}: {c[k]} maps, min stretch {best:.6f}")
    import pickle
    pickle.dump(res, open(f"/home/claude/k4_res_{S}.pkl", "wb"))
