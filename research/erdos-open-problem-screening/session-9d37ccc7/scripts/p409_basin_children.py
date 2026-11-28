# For primes p, count odd composite c with phi(c) = p-1 ("nontrivial odd children" of p under n -> phi(n)+1).
# Even children (>=4) are leaves; a basin is infinite only via an infinite chain of odd composites.
import sys, numpy as np
N = int(sys.argv[1])
phi = np.arange(N + 1, dtype=np.int64)
for p in range(2, N + 1):
    if phi[p] == p:  # p prime
        phi[p::p] -= phi[p::p] // p
isprime = np.zeros(N + 1, bool); idx = np.arange(N + 1); isprime[2:] = (phi[2:] == idx[2:] - 1)
odd_comp = (idx % 2 == 1) & (~isprime) & (idx > 1)
# children counts: for each odd composite c, key = phi(c)+1
keys = phi[odd_comp] + 1
cnt = np.bincount(keys, minlength=N + 2)
P = N // 6  # safe range: any c with phi(c)=p-1 <= P satisfies c <= 6P for these sizes
for lo, hi in [(10, 10**3), (10**3, 10**4), (10**4, 10**5), (10**5, P)]:
    if hi > P: hi = P
    if lo >= hi: continue
    ps = np.nonzero(isprime[lo:hi])[0] + lo
    for r in (1, 3):
        sel = ps[ps % 4 == r]
        c = cnt[sel]
        print(f"p in [{lo},{hi}) p%4=={r}: #p={len(sel)}, frac with >=1 odd composite child={np.mean(c>0):.3f}, mean #children={c.mean():.3f}")
    s5 = ps[ps % 8 == 5]; s1 = ps[ps % 8 == 1]
    print(f"   p%8==5 frac>0={np.mean(cnt[s5]>0):.3f} mean={cnt[s5].mean():.3f};  p%8==1 frac>0={np.mean(cnt[s1]>0):.3f} mean={cnt[s1].mean():.3f}")
