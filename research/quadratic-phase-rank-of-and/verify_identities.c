// verify_identities.c: exhaustive check of an identity
//     sum_k weight_k * (-1)^{Q_k(x)} = denominator * [x = 0]   for every x in F_2^n,
// where each Q_k is a polynomial of degree <= 2 over F_2 given by its monomials.
// Input format: data/identity_nXX.json (keys "n", "denominator", "phases": [{"weight", "monomials"}]).
// The program evaluates every Q_k along a Gray code, using Q(x + e_i) = Q(x) + lin_i + <adj_i, x>,
// and compares the integer sum with the right-hand side at all 2^n points. Degree <= 2 is enforced on input.
// Build: cc -O2 -fopenmp -o verify_identities verify_identities.c      (OpenMP is optional)
// Usage: ./verify_identities data/identity_n24.json        Exit code 0 iff the identity holds.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NMAX 30
typedef struct { long long w; int c0; unsigned lin; unsigned adj[NMAX]; } Phase;

static long long number(const char **p) {
    while (**p == ' ' || **p == ':' || **p == ',') (*p)++;
    char *end; long long v = strtoll(*p, &end, 10);
    if (end == *p) { fprintf(stderr, "syntax error\n"); exit(2); }
    *p = end; return v;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: verify_identities file.json\n"); return 2; }
    FILE *f = fopen(argv[1], "rb"); if (!f) { perror(argv[1]); return 2; }
    fseek(f, 0, SEEK_END); long len = ftell(f); fseek(f, 0, SEEK_SET);
    char *buf = malloc(len + 1);
    if (fread(buf, 1, len, f) != (size_t)len) return 2;
    buf[len] = 0; fclose(f);

    const char *p = strstr(buf, "\"n\""); if (!p) return 2; p += 3; int n = (int)number(&p);
    p = strstr(buf, "\"denominator\""); if (!p) return 2; p += 13; long long N = number(&p);
    if (n < 1 || n > NMAX) { fprintf(stderr, "n out of range\n"); return 2; }
    if (N <= 0 || (N & (N - 1))) { fprintf(stderr, "denominator must be a positive power of 2\n"); return 2; }

    int K = 0;
    for (const char *s = buf; (s = strstr(s, "\"weight\"")); s += 8) K++;
    Phase *F = calloc(K, sizeof(Phase));
    int k = 0;
    for (const char *s = buf; (s = strstr(s, "\"weight\"")); k++) {
        s += 8; F[k].w = number(&s);
        const char *j = strstr(s, "\"monomials\""); if (!j) return 2; j += 11;
        while (*j != '[') j++;
        j++;                                                   // start of the monomial list
        for (;;) {
            while (*j == ' ' || *j == ',') j++;
            if (*j == ']') break;
            if (*j != '[') { fprintf(stderr, "syntax error in monomial\n"); return 2; }
            j++; int cnt = 0, v[2];
            for (;;) {
                while (*j == ' ' || *j == ',') j++;
                if (*j == ']') { j++; break; }
                if (cnt == 2) { fprintf(stderr, "monomial of degree > 2\n"); return 1; }
                v[cnt++] = (int)number(&j);
            }
            for (int i = 0; i < cnt; i++)
                if (v[i] < 0 || v[i] >= n) { fprintf(stderr, "bad variable index\n"); return 2; }
            if (cnt == 0) F[k].c0 ^= 1;
            else if (cnt == 1 || v[0] == v[1]) F[k].lin ^= 1u << v[0];   // x_i^2 = x_i over F_2
            else { F[k].adj[v[0]] ^= 1u << v[1]; F[k].adj[v[1]] ^= 1u << v[0]; }
        }
        s = j;
    }

    int lo = n > 16 ? 16 : n;
    long long blocks = 1LL << (n - lo), size = 1LL << lo, bad = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:bad)
    for (long long b = 0; b < blocks; b++) {
        long long *tot = calloc(size, sizeof(long long));
        unsigned x0 = (unsigned)(b << lo);
        for (int t = 0; t < K; t++) {
            const Phase *ph = &F[t];
            int q = ph->c0 ^ (__builtin_popcount(ph->lin & x0) & 1);   // Q(x0) directly
            for (int i = 0; i < n; i++)
                if ((x0 >> i) & 1) q ^= __builtin_popcount(ph->adj[i] & x0 & ((1u << i) - 1)) & 1;
            unsigned x = x0; long long w = ph->w;
            tot[0] += q ? -w : w;
            for (long long g = 1; g < size; g++) {
                int i = __builtin_ctzll(g);                            // bit flipped by the Gray code
                q ^= ((ph->lin >> i) & 1) ^ (__builtin_popcount(ph->adj[i] & x) & 1);
                x ^= 1u << i;
                tot[x & (size - 1)] += q ? -w : w;
            }
        }
        for (long long r = 0; r < size; r++) {
            long long expected = (b == 0 && r == 0) ? N : 0;
            if (tot[r] != expected) bad++;
        }
        free(tot);
    }
    printf("%s: n=%d denominator=%lld phases=%d  wrong points: %lld  ->  %s\n",
           argv[1], n, N, K, bad, bad ? "FAILS" : "HOLDS");
    return bad ? 1 : 0;
}
