"""verify_f.py -- independent check of a completely multiplicative f: N -> mu_k given by its
prime values (file lines "p e", meaning f(p) = exp(2 pi i e / k)), for all primes p <= N.

It rebuilds F(n) = sum_p v_p(n) e_p (mod k) for n <= N by trial division over the given primes
(no SAT code involved), checks that every prime <= N is present, and prints the least n with
f(n) = f(n+1) = f(n+2) = 1 (i.e. F(n) = F(n+1) = F(n+2) = 0), or reports that there is none
with n + 2 <= N.  Such an f shows Lambda(k,3) >= (that n), resp. >= N - 1, by Proposition 1.

usage: python verify_f.py k N primevalues.txt
"""
import sys


def main():
    k, N, fn = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    e = {}
    for line in open(fn):
        if line.strip():
            p, v = map(int, line.split())
            e[p] = v % k
    # sieve of Eratosthenes, independent of the file
    isp = bytearray([1]) * (N + 1)
    isp[0] = isp[1] = 0
    for i in range(2, int(N ** 0.5) + 1):
        if isp[i]:
            isp[i * i::i] = bytearray(len(isp[i * i::i]))
    primes = [p for p in range(2, N + 1) if isp[p]]
    missing = [p for p in primes if p not in e]
    assert not missing, f"missing prime values, e.g. {missing[:5]}"
    F = [0] * (N + 1)
    for n in range(2, N + 1):
        if isp[n]:
            F[n] = e[n]
        else:
            for p in primes:          # least prime factor by trial division
                if n % p == 0:
                    F[n] = (e[p] + F[n // p]) % k
                    break
    for n in range(1, N - 1):
        if F[n] == 0 and F[n + 1] == 0 and F[n + 2] == 0:
            print(f"k={k}: first n with f(n)=f(n+1)=f(n+2)=1 is n={n}")
            return
    print(f"k={k}: no n <= {N-2} with f(n)=f(n+1)=f(n+2)=1  (so Lambda({k},3) >= {N-1})")


if __name__ == '__main__':
    main()
