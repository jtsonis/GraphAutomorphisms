/* Complete minimal-stretch search for the counterexample graph r3v4_00_01_12_13_23_23
 * (first stage; second stage: min_stretch_realize.py). Usage: ./min_stretch_enum CAP [PART NPARTS].
 * For each vertex map phi, enumerate all nonnegative integer 6x6 matrices M with row i supported on
 * a connected edge set joining phi(src i), phi(tgt i), M strongly connected, and rho(M) <= CAP
 * (pruning by a Collatz-Wielandt lower bound, monotone in the entries; prune margin 1e-6).
 * No entry-sum bound is needed: in a strongly connected matrix every entry lies on a cycle, so
 * raising it eventually raises rho above CAP.
 * Prints "phi | M" for every leaf with rho estimate in (1 - 1e-9, CAP + 1e-6]. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define NE 6
#define NV 4
int src[NE] = {0,0,1,1,2,2}, tgt[NE] = {0,1,2,3,3,3};
double CAP; int phi[NV];
int sup[NV][NV][64], nsup[NV][NV];
double A[NE][NE];
long long nleaf = 0;
static double lower_bound(void) {
    double x[NE], y[NE];
    for (int i = 0; i < NE; i++) x[i] = 1.0;
    for (int it = 0; it < 60; it++) {
        double nrm = 0;
        for (int i = 0; i < NE; i++) { double s = x[i]; for (int j = 0; j < NE; j++) s += A[i][j]*x[j]; y[i] = s; nrm += s; }
        for (int i = 0; i < NE; i++) x[i] = y[i]/nrm;
    }
    int in[NE]; for (int i = 0; i < NE; i++) in[i] = x[i] > 1e-300;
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
static double upper_bound(void) { /* CW upper bound from power iteration on A+I (primitive) */
    double x[NE], y[NE];
    for (int i = 0; i < NE; i++) x[i] = 1.0;
    for (int it = 0; it < 3000; it++) {
        double nrm = 0;
        for (int i = 0; i < NE; i++) { double s = x[i]; for (int j = 0; j < NE; j++) s += A[i][j]*x[j]; y[i] = s; nrm += s; }
        for (int i = 0; i < NE; i++) x[i] = y[i]/nrm;
    }
    double c = 0;
    for (int i = 0; i < NE; i++) { double s = 0; for (int j = 0; j < NE; j++) s += A[i][j]*x[j]; if (s/x[i] > c) c = s/x[i]; }
    return c;
}
static int strongly_connected(void) {
    int R[NE][NE];
    for (int i = 0; i < NE; i++) for (int j = 0; j < NE; j++) R[i][j] = (A[i][j] > 0) || i == j;
    for (int k = 0; k < NE; k++) for (int i = 0; i < NE; i++) for (int j = 0; j < NE; j++)
        if (R[i][k] && R[k][j]) R[i][j] = 1;
    for (int i = 0; i < NE; i++) for (int j = 0; j < NE; j++) if (!R[i][j]) return 0;
    return 1;
}
int pos[NE*NE][2], npos;
static void leaf(void) {
    double lb = lower_bound();
    if (lb <= 1.0 - 1e-9 && upper_bound() <= 1.0 + 1e-9) return; /* not expanding */
    if (lb > CAP + 1e-6) return;
    nleaf++;
    printf("%d %d %d %d |", phi[0], phi[1], phi[2], phi[3]);
    for (int i = 0; i < NE; i++) for (int j = 0; j < NE; j++) printf(" %d", (int)A[i][j]);
    printf("\n");
}
static void weights(int k) {
    if (k == npos) { leaf(); return; }
    int i = pos[k][0], j = pos[k][1];
    double orig = A[i][j];
    while (1) {
        weights(k+1);
        A[i][j] += 1;
        if (lower_bound() > CAP + 1e-6) break;
    }
    A[i][j] = orig;
}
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
        if (lower_bound() <= CAP + 1e-6) rows(i+1);
    }
    for (int j = 0; j < NE; j++) A[i][j] = 0;
}
int main(int argc, char **argv) {
    CAP = atof(argv[1]);
    int part = argc > 3 ? atoi(argv[2]) : 0, nparts = argc > 3 ? atoi(argv[3]) : 1;
    for (int u = 0; u < NV; u++) for (int w = 0; w < NV; w++) {
        nsup[u][w] = 0;
        for (int S = 1; S < 64; S++) {
            int vs = 1 << u, ch = 1;
            while (ch) { ch = 0; for (int e = 0; e < NE; e++) if ((S >> e) & 1) {
                int a = (vs >> src[e]) & 1, b = (vs >> tgt[e]) & 1;
                if (a != b) { vs |= (1 << src[e]) | (1 << tgt[e]); ch = 1; } } }
            int ok = (vs >> w) & 1;
            for (int e = 0; e < NE; e++) if (((S >> e) & 1) && !((vs >> src[e]) & 1)) ok = 0;
            if (ok) sup[u][w][nsup[u][w]++] = S;
        }
    }
    for (int code = 0; code < 256; code++) {
        if (code % nparts != part) continue;
        int c = code; for (int v = 0; v < NV; v++) { phi[v] = c % 4; c /= 4; }
        rows(0);
    }
    fprintf(stderr, "leaves %lld\n", nleaf);
    return 0;
}
