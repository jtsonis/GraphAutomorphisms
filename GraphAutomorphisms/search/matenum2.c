/* Complete enumeration of irreducible train-track graph maps with stretch <= CAP, for an
 * arbitrary graph (generalizes the hardcoded matenum.c used on r3v4_00_01_12_13_23_23).
 *
 * For each vertex map phi, enumerate all nonnegative integer NExNE matrices M such that
 *   - row i is supported on a connected edge set containing phi(src i) and phi(tgt i)
 *     (the support of any edge path phi(src i) -> phi(tgt i)),
 *   - M is irreducible (strongly connected),
 *   - rho(M) <= CAP, where partial matrices are pruned as soon as a Collatz-Wielandt LOWER bound
 *     of their Perron root exceeds CAP + 1e-6 (sound: rho is monotone in the entries, and a
 *     matrix with some rows zeroed / entries decreased is entrywise smaller).
 * For each surviving leaf matrix, every row is realized as a reduced edge path with exactly the
 * prescribed edge counts (DFS), and every combination of realizations is tested for the
 * train-track property (turn closure under Df has no degenerate turn).  Maps that pass are
 * printed; the homotopy-equivalence test and exact Perron comparisons are done in Python
 * (matsearch2.py).
 *
 * Usage: matenum2 NV NE src0..src_{NE-1} tgt0..tgt_{NE-1} CAP [PART NPARTS]
 * Output lines:  "F phi0 .. | len letters | len letters ..."   (one per train-track map)
 * stderr: "leaves L realizable R ttmaps T"
 * Letters: forward e = 2e, backward e = 2e+1.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define MAXE 12
#define MAXV 8
#define MAXLEN 64
int NE, NV;
int src[MAXE], tgt[MAXE];
double CAP; int phi[MAXV];
int *sup[MAXV][MAXV], nsup[MAXV][MAXV];
double A[MAXE][MAXE];
long long nleaf = 0, nreal = 0, ntt = 0;

static int start_(int d) { return (d & 1) ? tgt[d >> 1] : src[d >> 1]; }
static int finish_(int d) { return (d & 1) ? src[d >> 1] : tgt[d >> 1]; }

static double lower_bound(void) {
    double x[MAXE], y[MAXE];
    for (int i = 0; i < NE; i++) x[i] = 1.0;
    for (int it = 0; it < 60; it++) {
        double nrm = 0;
        for (int i = 0; i < NE; i++) { double s = x[i]; for (int j = 0; j < NE; j++) s += A[i][j]*x[j]; y[i] = s; nrm += s; }
        for (int i = 0; i < NE; i++) x[i] = y[i]/nrm;
    }
    int in[MAXE]; for (int i = 0; i < NE; i++) in[i] = x[i] > 1e-300;
    double best = 0;
    for (int r = 0; r < NE; r++) {
        double c = 1e300; int worst = -1;
        for (int i = 0; i < NE; i++) if (in[i]) {
            double s = 0; for (int j = 0; j < NE; j++) if (in[j]) s += A[i][j]*x[j];
            if (s/x[i] < c) { c = s/x[i]; worst = i; }
        }
        if (worst < 0) break;
        if (c > best) best = c;
        in[worst] = 0;
    }
    return best;
}
/* rho(A) >= c ?  Exact criterion: c I - A is a nonsingular M-matrix (rho(A) < c) iff all its
 * leading principal minors are positive, i.e. Gaussian elimination without pivoting has only
 * positive pivots.  We call it with c = CAP + 1e-6, so floating error near the boundary only
 * affects matrices with rho within ~1e-6 of CAP, which are kept (pivot tolerance 1e-12 prunes
 * only when rho >= c - tiny > CAP). */
static int rho_ge(double c) {
    double B[MAXE][MAXE];
    for (int i = 0; i < NE; i++) for (int j = 0; j < NE; j++) B[i][j] = (i == j ? c : 0.0) - A[i][j];
    for (int k = 0; k < NE; k++) {
        double p = B[k][k];
        if (p <= 1e-12) return 1;
        for (int i = k+1; i < NE; i++) {
            if (B[i][k] == 0.0) continue;
            double f = B[i][k] / p;
            for (int j = k+1; j < NE; j++) B[i][j] -= f * B[k][j];
        }
    }
    return 0;
}
#define PRUNE() rho_ge(CAP + 1e-6)
static int strongly_connected(void) {
    int R[MAXE][MAXE];
    for (int i = 0; i < NE; i++) for (int j = 0; j < NE; j++) R[i][j] = (A[i][j] > 0) || i == j;
    for (int k = 0; k < NE; k++) for (int i = 0; i < NE; i++) for (int j = 0; j < NE; j++)
        if (R[i][k] && R[k][j]) R[i][j] = 1;
    for (int i = 0; i < NE; i++) for (int j = 0; j < NE; j++) if (!R[i][j]) return 0;
    return 1;
}

/* ---- realization of rows as reduced paths with exact edge counts ---- */
typedef struct { int len; unsigned char l[MAXLEN]; } P;
P *rp[MAXE]; int nrp[MAXE], caprp[MAXE];
static int cnt[MAXE]; static unsigned char cur[MAXLEN]; static int curlen;
static void dfs(int row, int v, int w, int left) {
    if (left == 0) {
        if (v == w) {
            if (nrp[row] >= caprp[row]) { caprp[row] = caprp[row] ? 2*caprp[row] : 64; rp[row] = realloc(rp[row], sizeof(P)*caprp[row]); }
            rp[row][nrp[row]].len = curlen; memcpy(rp[row][nrp[row]].l, cur, curlen); nrp[row]++;
        }
        return;
    }
    for (int d = 0; d < 2*NE; d++) {
        if (!cnt[d>>1] || start_(d) != v) continue;
        if (curlen && d == (cur[curlen-1] ^ 1)) continue;
        cnt[d>>1]--; cur[curlen++] = d;
        dfs(row, finish_(d), w, left-1);
        curlen--; cnt[d>>1]++;
    }
}
static int realize_row(int i) {
    int u = phi[src[i]], w = phi[tgt[i]], tot = 0;
    /* parity pre-check: in the multigraph of counted edges, odd-degree vertices = {u,w} sym diff */
    int deg[MAXV] = {0};
    for (int j = 0; j < NE; j++) { int c = (int)A[i][j]; cnt[j] = c; tot += c; deg[src[j]] += c; deg[tgt[j]] += c; }
    deg[u]++; deg[w]++;
    for (int v = 0; v < NV; v++) if (deg[v] & 1) return 0;
    if (tot > MAXLEN) { fprintf(stderr, "row too long\n"); exit(1); }
    nrp[i] = 0; curlen = 0;
    dfs(i, u, w, tot);
    return nrp[i] > 0;
}
static int choice[MAXE];
static int letter_first(int d) { /* first letter of the image of letter d */
    P *p = &rp[d>>1][choice[d>>1]];
    return (d & 1) ? (p->l[p->len-1] ^ 1) : p->l[0];
}
static int is_tt(void) {
    int Df[2*MAXE];
    for (int d = 0; d < 2*NE; d++) Df[d] = letter_first(d);
    static unsigned char seen[2*MAXE][2*MAXE];
    memset(seen, 0, sizeof seen);
    int st[4*MAXE*MAXE][2], sp = 0;
    for (int e = 0; e < NE; e++) {
        P *p = &rp[e][choice[e]];
        for (int k = 0; k + 1 < p->len; k++) {
            int a = p->l[k] ^ 1, b = p->l[k+1];
            if (a > b) { int t = a; a = b; b = t; }
            if (!seen[a][b]) { seen[a][b] = 1; st[sp][0] = a; st[sp][1] = b; sp++; }
        }
    }
    while (sp) {
        sp--; int a = st[sp][0], b = st[sp][1];
        if (a == b) return 0;
        int x = Df[a], y = Df[b];
        if (x > y) { int t = x; x = y; y = t; }
        if (!seen[x][y]) { seen[x][y] = 1; st[sp][0] = x; st[sp][1] = y; sp++; }
    }
    return 1;
}
static void combos(int e) {
    if (e == NE) {
        if (!is_tt()) return;
        ntt++;
        printf("F");
        for (int v = 0; v < NV; v++) printf(" %d", phi[v]);
        for (int i = 0; i < NE; i++) {
            P *p = &rp[i][choice[i]];
            printf(" | %d", p->len);
            for (int k = 0; k < p->len; k++) printf(" %d", p->l[k]);
        }
        printf("\n");
        return;
    }
    for (int k = 0; k < nrp[e]; k++) { choice[e] = k; combos(e+1); }
}
static void leaf(void) {
    int tot = 0;
    for (int i = 0; i < NE; i++) for (int j = 0; j < NE; j++) tot += (int)A[i][j];
    if (tot <= NE) return; /* irreducible with entry sum NE = permutation, rho = 1 */
    if (PRUNE()) return;
    nleaf++;
    for (int i = 0; i < NE; i++) if (!realize_row(i)) return;
    nreal++;
    combos(0);
}
int pos[MAXE*MAXE][2], npos;
static int row_parity(int i) { /* necessary for a path phi(src i) -> phi(tgt i) with these counts */
    int deg[MAXV] = {0};
    for (int j = 0; j < NE; j++) { int c = (int)A[i][j]; deg[src[j]] += c; deg[tgt[j]] += c; }
    deg[phi[src[i]]]++; deg[phi[tgt[i]]]++;
    for (int v = 0; v < NV; v++) if (deg[v] & 1) return 0;
    return 1;
}
static void weights(int k) {
    if (k == npos) { leaf(); return; }
    int i = pos[k][0], j = pos[k][1];
    double orig = A[i][j];
    int lastinrow = (k + 1 == npos) || pos[k+1][0] != i;
    while (1) {
        if (!lastinrow || row_parity(i)) weights(k+1);
        A[i][j] += 1;
        if (PRUNE()) break;
    }
    A[i][j] = orig;
}
static int succm[MAXE];
static void rows(int i) {
    if (i == NE) {
        if (!strongly_connected()) return;
        npos = 0;
        for (int a = 0; a < NE; a++) for (int b = 0; b < NE; b++) if (A[a][b] > 0) { pos[npos][0] = a; pos[npos][1] = b; npos++; }
        weights(0);
        return;
    }
    int u = phi[src[i]], w = phi[tgt[i]];
    for (int k = 0; k < nsup[u][w]; k++) {
        int S = sup[u][w][k];
        for (int j = 0; j < NE; j++) A[i][j] = (S >> j) & 1;
        succm[i] = S;
        if (i + 1 < NE) {
            /* every assigned row must reach an unassigned row: assigned rows' supports are
             * final, so a set of assigned rows closed under successors is a closed proper
             * subset of the final matrix, which would be reducible */
            int assigned = (1 << (i+1)) - 1, good = 0, ch = 1;
            for (int r = 0; r <= i; r++) if (succm[r] & ~assigned) good |= 1 << r;
            while (ch) { ch = 0; for (int r = 0; r <= i; r++) if (!((good >> r) & 1) && (succm[r] & good)) { good |= 1 << r; ch = 1; } }
            if (good != assigned) continue;
        }
        if (!PRUNE()) rows(i+1);
    }
    for (int j = 0; j < NE; j++) A[i][j] = 0;
}
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage\n"); return 1; }
    int a = 1;
    NV = atoi(argv[a++]); NE = atoi(argv[a++]);
    if (NE > MAXE || NV > MAXV) { fprintf(stderr, "too big\n"); return 1; }
    for (int i = 0; i < NE; i++) src[i] = atoi(argv[a++]);
    for (int i = 0; i < NE; i++) tgt[i] = atoi(argv[a++]);
    CAP = atof(argv[a++]);
    int part = 0, nparts = 1;
    if (argc > a + 1) { part = atoi(argv[a]); nparts = atoi(argv[a+1]); }
    for (int u = 0; u < NV; u++) for (int w = 0; w < NV; w++) {
        nsup[u][w] = 0; sup[u][w] = malloc(sizeof(int) << NE);
        for (int S = 1; S < (1 << NE); S++) {
            int vs = 1 << u, ch = 1;
            while (ch) { ch = 0; for (int e = 0; e < NE; e++) if ((S >> e) & 1) {
                int x = (vs >> src[e]) & 1, y = (vs >> tgt[e]) & 1;
                if (x != y) { vs |= (1 << src[e]) | (1 << tgt[e]); ch = 1; } } }
            int ok = (vs >> w) & 1;
            for (int e = 0; e < NE; e++) if (((S >> e) & 1) && !((vs >> src[e]) & 1)) ok = 0;
            if (ok) sup[u][w][nsup[u][w]++] = S;
        }
    }
    long long ncodes = 1; for (int v = 0; v < NV; v++) ncodes *= NV;
    for (long long code = 0; code < ncodes; code++) {
        if (code % nparts != part) continue;
        long long c = code; for (int v = 0; v < NV; v++) { phi[v] = c % NV; c /= NV; }
        rows(0);
        fflush(stdout);
    }
    fprintf(stderr, "leaves %lld realizable %lld ttmaps %lld\n", nleaf, nreal, ntt);
    return 0;
}
