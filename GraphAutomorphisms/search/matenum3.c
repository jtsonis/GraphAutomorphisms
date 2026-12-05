/* matenum3: complete enumeration of irreducible expanding train-track graph maps with stretch
 * <= CAP for an arbitrary graph.  Same output format and guarantees as matenum2.c, but the
 * matrix enumeration is done ONCE for all vertex maps: the vertex map phi is a constraint
 * satisfaction problem attached to the partial matrix (row i's support must be a connected edge
 * set joining phi(src i), phi(tgt i); row i's edge counts must have odd-degree vertex set
 * {phi(src i)} xor {phi(tgt i)}), kept arc-consistent at every node.
 *
 * Soundness of the pruning (all conditions are necessary for a leaf to produce a valid map):
 *   - rho(M) <= CAP: a partial matrix (unassigned rows zero, entries not yet incremented) is
 *     entrywise <= every completion, and rho is monotone; rho_ge tests rho >= CAP + 1e-6 via the
 *     M-matrix leading-minor criterion;
 *   - irreducibility: every assigned row must reach an unassigned row (supports are final);
 *   - vertex map CSP: arc consistency only removes values that cannot be in any solution.
 * Usage: matenum3 NV NE src.. tgt.. CAP [PART NPARTS [SPLITDEPTH]]
 *   parallel split: the subtree at rows-depth SPLITDEPTH (default 2) with index % NPARTS == PART.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#define MAXE 12
#define MAXV 8
#define MAXLEN 64
int NE, NV;
int src[MAXE], tgt[MAXE];
double CAP; int phi[MAXV];
double A[MAXE][MAXE];
long long nleaf = 0, nreal = 0, ntt = 0, nmat = 0;
uint64_t *pairmask;           /* pairmask[S] = {(u,w) : S is a connected edge set containing u,w} */
int *supl, nsupl;             /* supports with nonzero pairmask */
uint64_t Pc[MAXE];            /* current pair constraint per assigned row */
int ALLV;
static int start_(int d) { return (d & 1) ? tgt[d >> 1] : src[d >> 1]; }
static int finish_(int d) { return (d & 1) ? src[d >> 1] : tgt[d >> 1]; }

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
static void emit(void) {
    ntt++;
    printf("F");
    for (int v = 0; v < NV; v++) printf(" %d", phi[v]);
    for (int i = 0; i < NE; i++) {
        P *p = &rp[i][choice[i]];
        printf(" | %d", p->len);
        for (int k = 0; k < p->len; k++) printf(" %d", p->l[k]);
    }
    printf("\n");
}
static void combos(int e) {
    if (e == NE) { if (is_tt()) emit(); return; }
    for (int k = 0; k < nrp[e]; k++) { choice[e] = k; combos(e+1); }
}
/* arc consistency over rows 0..nr-1; returns 0 if some domain becomes empty */
static int propagate(int nr, int *dom) {
    for (int v = 0; v < NV; v++) dom[v] = ALLV;
    int ch = 1;
    while (ch) {
        ch = 0;
        for (int r = 0; r < nr; r++) {
            int a = src[r], b = tgt[r]; uint64_t Pm = Pc[r];
            if (a == b) {
                int nd = 0;
                for (int u = 0; u < NV; u++) if (((dom[a] >> u) & 1) && ((Pm >> (u*NV+u)) & 1)) nd |= 1 << u;
                if (nd != dom[a]) { dom[a] = nd; ch = 1; }
            } else {
                int na = 0, nb = 0;
                for (int u = 0; u < NV; u++) if ((dom[a] >> u) & 1) {
                    int W = (int)((Pm >> (u*NV)) & (uint64_t)ALLV) & dom[b];
                    if (W) { na |= 1 << u; nb |= W; }
                }
                if (na != dom[a] || nb != dom[b]) { dom[a] = na; dom[b] = nb; ch = 1; }
            }
            if (!dom[a] || !dom[b]) return 0;
        }
    }
    return 1;
}
/* pairs (u,w) compatible with the parity of row i's counts */
static uint64_t parity_pairs(int i) {
    int deg[MAXV] = {0};
    for (int j = 0; j < NE; j++) { int c = (int)A[i][j]; deg[src[j]] += c; deg[tgt[j]] += c; }
    int odd[MAXV], no = 0;
    for (int v = 0; v < NV; v++) if (deg[v] & 1) { if (no == 2) return 0; odd[no++] = v; }
    if (no == 1) return 0;
    uint64_t m = 0;
    if (no == 0) { for (int u = 0; u < NV; u++) m |= (uint64_t)1 << (u*NV+u); }
    else { m |= (uint64_t)1 << (odd[0]*NV+odd[1]); m |= (uint64_t)1 << (odd[1]*NV+odd[0]); }
    return m;
}
static int phidom[MAXV];
static void phis(int v) {
    if (v == NV) {
        for (int r = 0; r < NE; r++) if (!((Pc[r] >> (phi[src[r]]*NV + phi[tgt[r]])) & 1)) return;
        for (int i = 0; i < NE; i++) if (!realize_row(i)) return;
        nreal++;
        combos(0);
        return;
    }
    for (int u = 0; u < NV; u++) if ((phidom[v] >> u) & 1) { phi[v] = u; phis(v+1); }
}
static void leaf(void) {
    int tot = 0;
    for (int i = 0; i < NE; i++) for (int j = 0; j < NE; j++) tot += (int)A[i][j];
    if (tot <= NE) return; /* irreducible with entry sum NE = permutation, rho = 1 */
    if (PRUNE()) return;
    nleaf++;
    if (!propagate(NE, phidom)) return;
    phis(0);
}
int pos[MAXE*MAXE][2], npos;
static void weights(int k) {
    if (k == npos) { leaf(); return; }
    int i = pos[k][0], j = pos[k][1];
    double orig = A[i][j];
    int lastinrow = (k + 1 == npos) || pos[k+1][0] != i;
    uint64_t save = Pc[i];
    while (1) {
        if (!lastinrow) weights(k+1);
        else {
            Pc[i] = save & parity_pairs(i);
            int dom[MAXV];
            if (Pc[i] && propagate(NE, dom)) weights(k+1);
            Pc[i] = save;
        }
        A[i][j] += 1;
        if (PRUNE()) break;
    }
    A[i][j] = orig;
}
static int succm[MAXE];
static long long splitctr = 0; static int PART = 0, NPARTS = 1, SPLIT = 2;
static void rows(int i) {
    if (i == SPLIT) { if (splitctr++ % NPARTS != PART) return; }
    if (i == NE) {
        nmat++;
        npos = 0;
        for (int a = 0; a < NE; a++) for (int b = 0; b < NE; b++) if (A[a][b] > 0) { pos[npos][0] = a; pos[npos][1] = b; npos++; }
        weights(0);
        return;
    }
    for (int k = 0; k < nsupl; k++) {
        int S = supl[k];
        succm[i] = S;
        if (i + 1 < NE) {
            int assigned = (1 << (i+1)) - 1, good = 0, ch = 1;
            for (int r = 0; r <= i; r++) if (succm[r] & ~assigned) good |= 1 << r;
            while (ch) { ch = 0; for (int r = 0; r <= i; r++) if (!((good >> r) & 1) && (succm[r] & good)) { good |= 1 << r; ch = 1; } }
            if (good != assigned) continue;
        } else {
            /* last row: full strong connectivity by bitmask closure */
            int ok = 1;
            for (int s0 = 0; s0 < NE && ok; s0++) {
                int seen = 1 << s0, fr = seen;
                while (fr) { int nw = 0; for (int r = 0; r < NE; r++) if ((fr >> r) & 1) nw |= succm[r]; fr = nw & ~seen; seen |= nw; }
                if (seen != (1 << NE) - 1) ok = 0;
            }
            if (!ok) continue;
        }
        Pc[i] = pairmask[S];
        int dom[MAXV];
        if (!propagate(i+1, dom)) continue;
        for (int j = 0; j < NE; j++) A[i][j] = (S >> j) & 1;
        if (!PRUNE()) rows(i+1);
        for (int j = 0; j < NE; j++) A[i][j] = 0;
    }
}
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage\n"); return 1; }
    int a = 1;
    NV = atoi(argv[a++]); NE = atoi(argv[a++]);
    if (NE > MAXE || NV > MAXV) { fprintf(stderr, "too big\n"); return 1; }
    for (int i = 0; i < NE; i++) src[i] = atoi(argv[a++]);
    for (int i = 0; i < NE; i++) tgt[i] = atoi(argv[a++]);
    CAP = atof(argv[a++]);
    if (argc > a + 1) { PART = atoi(argv[a]); NPARTS = atoi(argv[a+1]); }
    if (argc > a + 2) SPLIT = atoi(argv[a+2]);
    ALLV = (1 << NV) - 1;
    pairmask = calloc((size_t)1 << NE, sizeof(uint64_t));
    supl = malloc(sizeof(int) << NE); nsupl = 0;
    for (int S = 1; S < (1 << NE); S++) {
        for (int u = 0; u < NV; u++) {
            int vs = 1 << u, ch = 1;
            while (ch) { ch = 0; for (int e = 0; e < NE; e++) if ((S >> e) & 1) {
                int x = (vs >> src[e]) & 1, y = (vs >> tgt[e]) & 1;
                if (x != y) { vs |= (1 << src[e]) | (1 << tgt[e]); ch = 1; } } }
            int ok = 1;
            for (int e = 0; e < NE; e++) if (((S >> e) & 1) && !((vs >> src[e]) & 1)) ok = 0;
            if (!ok) continue;
            for (int w = 0; w < NV; w++) if ((vs >> w) & 1) pairmask[S] |= (uint64_t)1 << (u*NV+w);
        }
        if (pairmask[S]) supl[nsupl++] = S;
    }
    rows(0);
    fprintf(stderr, "matrices %lld leaves %lld realizable %lld ttmaps %lld\n", nmat, nleaf, nreal, ntt);
    return 0;
}
