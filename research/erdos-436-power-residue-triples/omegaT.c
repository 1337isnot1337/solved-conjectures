/* omegaT.c -- first n <= N with f(n)=f(n+1)=f(n+2)=1 for f(n) = zeta_k^{Omega_T(n)},
   where Omega_T(n) counts prime factors (with multiplicity) lying in T and
     rule 0:  T = {3}                         (f = zeta^{v_3(n)}; expected first triple 3^k-2)
     rule 1:  T = {3} U {p : p = 2 mod 3}
     rule 2:  T = {3} U {p : p = 1 mod 3}
     rule 3:  T = all primes                  (f = zeta^{Omega(n)})
   Exact integer sieve; prints the first triple or "none up to N".
   build: gcc -O2 -o omegaT omegaT.c      run: ./omegaT k N rule                      */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s k N rule\n", argv[0]); return 1; }
    long k = atol(argv[1]), N = atol(argv[2]); int rule = atoi(argv[3]);
    long M = N + 3;
    unsigned char *comp = calloc(M + 1, 1), *om = calloc(M + 1, 1);
    if (!comp || !om) { fprintf(stderr, "alloc\n"); return 1; }
    for (long i = 2; i * i <= M; i++)
        if (!comp[i]) for (long j = i * i; j <= M; j += i) comp[j] = 1;
    for (long p = 2; p <= M; p++) {
        if (comp[p]) continue;
        int inT = (p == 3) || (rule == 1 && p % 3 == 2) || (rule == 2 && p % 3 == 1) || (rule == 3);
        if (!inT) continue;
        for (long q = p; q <= M; q *= p) {
            for (long m = q; m <= M; m += q) om[m] = (unsigned char)((om[m] + 1) % k);
            if (q > M / p) break;
        }
    }
    for (long n = 1; n <= N; n++)
        if (om[n] == 0 && om[n + 1] == 0 && om[n + 2] == 0) {
            printf("k=%ld rule=%d: first triple at n=%ld\n", k, rule, n);
            return 0;
        }
    printf("k=%ld rule=%d: no triple with n <= %ld\n", k, rule, N);
    return 0;
}
