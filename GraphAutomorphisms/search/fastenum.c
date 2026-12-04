/* Fast enumerator for the Midas search (companion to midas_search.py).
 *
 * Enumerates graph maps (vertex map phi + a nonempty reduced edge path for each edge) with entry
 * sum exactly S, and keeps those whose transition matrix is irreducible and which are train
 * tracks (turn closure under Df contains no degenerate turn).  The homotopy-equivalence test and
 * all exact arithmetic are done afterwards in Python on the (few) maps printed.
 *
 * A map is printed iff its Perron root is < CAP + 1e-9 (decided with Collatz-Wielandt bounds
 * from power iteration on M + I, which is primitive because M is irreducible); undecided cases
 * are printed too, so nothing is lost.  Every printed map is re-checked exactly in Python.
 *
 * Input (stdin):  nv ne  src[0..ne-1]  tgt[0..ne-1]  S  CAP  [PRUNE [PART NPARTS]]
 * PART/NPARTS: only vertex maps with index = PART mod NPARTS (for parallel runs).
 * With PRUNE=1, partial assignments whose Collatz-Wielandt lower bound exceeds CAP + 1e-9 are
 * skipped (sound: every completion has a larger Perron root); COUNT then counts survivors only.
 * Output: lines "M phi0 .. phi_{nv-1} | len e0-letters | len e1-letters ..." for reported maps,
 *         then "COUNT <irreducible train-track maps with entry sum S>".
 *
 * Letters: forward (e, true) = 2e, backward = 2e + 1; inverse is d ^ 1.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MAXE 12
#define MAXV 8
#define MAXL 24
#define MAXP 400000

static int nv, ne, S;
static int src[MAXE], tgt[MAXE];
static double CAP;

static int start_(int d) { return (d & 1) ? tgt[d >> 1] : src[d >> 1]; }
static int finish_(int d) { return (d & 1) ? src[d >> 1] : tgt[d >> 1]; }

/* path store */
typedef struct { unsigned char len, a, b; unsigned char l[MAXL]; unsigned mask; } Path;
static Path *paths;
static int npaths;
static int *byuw[MAXV][MAXV];
static int nbyuw[MAXV][MAXV];

static void gen_paths(int maxlen) {
    /* BFS by length, so each (u,w) list is sorted by length */
    int cap = MAXP;
    paths = malloc(sizeof(Path) * cap);
    npaths = 0;
    int lo = 0;
    for (int d = 0; d < 2 * ne; d++) {
        Path p; memset(&p, 0, sizeof p);
        p.len = 1; p.l[0] = d; p.a = start_(d); p.b = finish_(d); p.mask = 1u << (d >> 1);
        paths[npaths++] = p;
    }
    for (int L = 2; L <= maxlen; L++) {
        int hi = npaths;
        for (int i = lo; i < hi; i++) {
            Path q = paths[i];
            int last = q.l[q.len - 1];
            for (int d = 0; d < 2 * ne; d++) {
                if (start_(d) != q.b || d == (last ^ 1)) continue;
                if (npaths >= cap) { cap *= 2; paths = realloc(paths, sizeof(Path) * cap); }
                Path p = q;
                p.l[p.len++] = d; p.b = finish_(d); p.mask |= 1u << (d >> 1);
                paths[npaths++] = p;
            }
        }
        lo = hi;
    }
    for (int u = 0; u < nv; u++) for (int w = 0; w < nv; w++) { nbyuw[u][w] = 0; }
    for (int i = 0; i < npaths; i++) nbyuw[paths[i].a][paths[i].b]++;
    for (int u = 0; u < nv; u++) for (int w = 0; w < nv; w++) {
        byuw[u][w] = malloc(sizeof(int) * (nbyuw[u][w] + 1)); nbyuw[u][w] = 0;
    }
    for (int i = 0; i < npaths; i++) { int u = paths[i].a, w = paths[i].b; byuw[u][w][nbyuw[u][w]++] = i; }
}

static int phi[MAXV];
static int choice[MAXE];
static long long count_valid;
static unsigned full;

static int popc(unsigned x) { return __builtin_popcount(x); }

static int irreducible(void) {
    unsigned succ[MAXE];
    for (int e = 0; e < ne; e++) succ[e] = paths[choice[e]].mask;
    for (int s = 0; s < ne; s++) {
        unsigned seen = succ[s], fr = seen;
        while (fr) {
            unsigned nw = 0;
            while (fr) { int b = __builtin_ctz(fr); fr &= fr - 1; nw |= succ[b]; }
            fr = nw & ~seen; seen |= nw;
        }
        if (seen != full) return 0;
    }
    return 1;
}

/* image of letter d: first letter */
static int Df(int d) {
    Path *p = &paths[choice[d >> 1]];
    return (d & 1) ? (p->l[p->len - 1] ^ 1) : p->l[0];
}

static int train_track(void) {
    static unsigned char seen[2 * MAXE][2 * MAXE];
    int stack[4 * MAXE * MAXE][2]; int sp = 0;
    int nl = 2 * ne;
    for (int i = 0; i < nl; i++) memset(seen[i], 0, nl);
    int df[2 * MAXE];
    for (int d = 0; d < nl; d++) df[d] = Df(d);
    for (int e = 0; e < ne; e++) {
        Path *p = &paths[choice[e]];
        for (int k = 0; k + 1 < p->len; k++) {
            int a = p->l[k] ^ 1, b = p->l[k + 1];
            if (a > b) { int t = a; a = b; b = t; }
            if (!seen[a][b]) { seen[a][b] = 1; stack[sp][0] = a; stack[sp][1] = b; sp++; }
        }
    }
    while (sp) {
        sp--; int a = stack[sp][0], b = stack[sp][1];
        if (a == b) return 0;
        int x = df[a], y = df[b];
        if (x > y) { int t = x; x = y; y = t; }
        if (!seen[x][y]) { seen[x][y] = 1; stack[sp][0] = x; stack[sp][1] = y; sp++; }
    }
    return 1;
}

/* returns 1 if Perron root < CAP + 1e-9 or undecided, 0 if certainly >= */
static int below_cap(void) {
    double M[MAXE][MAXE];
    memset(M, 0, sizeof M);
    for (int e = 0; e < ne; e++) {
        Path *p = &paths[choice[e]];
        for (int k = 0; k < p->len; k++) M[e][p->l[k] >> 1] += 1.0;
    }
    double v[MAXE], w[MAXE];
    for (int i = 0; i < ne; i++) v[i] = 1.0;
    double thr = CAP + 1e-9;
    for (int it = 0; it < 4000; it++) {
        double lo = 1e300, hi = -1e300, nrm = 0;
        for (int i = 0; i < ne; i++) {
            double s = v[i];
            for (int j = 0; j < ne; j++) s += M[i][j] * v[j];
            w[i] = s;
            double r = s / v[i] - 1.0;
            if (r < lo) lo = r;
            if (r > hi) hi = r;
            nrm += s;
        }
        if (lo > thr) return 0;          /* lambda >= lo > cap */
        if (hi < thr) return 1;          /* lambda <= hi < cap + tol */
        for (int i = 0; i < ne; i++) v[i] = w[i] / nrm;
    }
    return 1; /* undecided: report, Python decides exactly */
}

static void report(void) {
    printf("M");
    for (int v = 0; v < nv; v++) printf(" %d", phi[v]);
    printf(" |");
    for (int e = 0; e < ne; e++) {
        Path *p = &paths[choice[e]];
        printf(" %d", p->len);
        for (int k = 0; k < p->len; k++) printf(" %d", p->l[k]);
        printf(" |");
    }
    printf("\n");
}


/* Sound lower bound on the spectral radius of the partial matrix whose rows 0..e are the images
 * chosen so far (rows of unassigned edges are zero; cycles can only use assigned rows, so the
 * spectral radius is that of the leading (e+1)x(e+1) block).  For any x >= 0 supported on a set
 * S with (P x)_i >= c x_i for all i in S, Collatz-Wielandt gives rho(P) >= c.  We take x from
 * power iteration and greedily shrink S, returning the best c found. */
static int PRUNE = 0;
static double partial_lower_bound(int e) {
    int m = e + 1;
    double P[MAXE][MAXE];
    for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) P[i][j] = 0;
    for (int i = 0; i < m; i++) {
        Path *p = &paths[choice[i]];
        for (int k = 0; k < p->len; k++) { int j = p->l[k] >> 1; if (j < m) P[i][j] += 1.0; }
    }
    double x[MAXE], y[MAXE];
    for (int i = 0; i < m; i++) x[i] = 1.0;
    for (int it = 0; it < 40; it++) {
        double nrm = 0;
        for (int i = 0; i < m; i++) { double s = x[i]; for (int j = 0; j < m; j++) s += P[i][j] * x[j]; y[i] = s; nrm += s; }
        for (int i = 0; i < m; i++) x[i] = y[i] / nrm;
    }
    int inS[MAXE]; for (int i = 0; i < m; i++) inS[i] = x[i] > 1e-300;
    double best = 0;
    for (int round = 0; round < m; round++) {
        double c = 1e300; int worst = -1;
        for (int i = 0; i < m; i++) if (inS[i]) {
            double s = 0; for (int j = 0; j < m; j++) if (inS[j]) s += P[i][j] * x[j];
            double r = s / x[i];
            if (r < c) { c = r; worst = i; }
        }
        if (worst < 0) break;
        if (c > best) best = c;
        inS[worst] = 0;
    }
    return best;
}

static void rec(int e, int budget, unsigned covered) {
    if (e == ne) {
        if (budget != 0) return;
        if (!irreducible()) return;
        if (!train_track()) return;
        count_valid++;
        if (below_cap()) report();
        return;
    }
    int rem = ne - e - 1;
    int u = phi[src[e]], w = phi[tgt[e]];
    int *lst = byuw[u][w];
    int nl = nbyuw[u][w];
    for (int i = 0; i < nl; i++) {
        Path *p = &paths[lst[i]];
        int L = p->len;
        if (L + rem > budget) break;
        if (rem == 0 && L != budget) continue;
        unsigned cov = covered | p->mask;
        if (popc(full & ~cov) > budget - L) continue;
        choice[e] = lst[i];
        if (PRUNE && e >= 1 && partial_lower_bound(e) > CAP + 1e-9) continue;
        rec(e + 1, budget - L, cov);
    }
}

int main(void) {
    if (scanf("%d %d", &nv, &ne) != 2) return 1;
    for (int e = 0; e < ne; e++) scanf("%d", &src[e]);
    for (int e = 0; e < ne; e++) scanf("%d", &tgt[e]);
    scanf("%d %lf", &S, &CAP);
    if (scanf("%d", &PRUNE) != 1) PRUNE = 0;
    int PART = 0, NPARTS = 1;
    if (scanf("%d %d", &PART, &NPARTS) != 2) { PART = 0; NPARTS = 1; }
    full = (ne == 32) ? 0xffffffffu : ((1u << ne) - 1);
    int maxlen = S - (ne - 1);
    if (maxlen > MAXL) { fprintf(stderr, "path too long\n"); return 1; }
    gen_paths(maxlen);
    long long tot = 1;
    for (int v = 0; v < nv; v++) tot *= nv;
    for (long long code = 0; code < tot; code++) {
        if (code % NPARTS != PART) continue;
        long long c = code;
        for (int v = 0; v < nv; v++) { phi[v] = c % nv; c /= nv; }
        int ok = 1;
        for (int e = 0; e < ne && ok; e++) if (nbyuw[phi[src[e]]][phi[tgt[e]]] == 0) ok = 0;
        if (!ok) continue;
        rec(0, S, 0);
    }
    printf("COUNT %lld\n", count_valid);
    return 0;
}
