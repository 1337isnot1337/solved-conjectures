"""sat_lambda.py -- compute Lambda(k,3) = max over completely multiplicative f: N -> mu_k
of r(f) = min{n >= 1 : f(n)=f(n+1)=f(n+2)=1}, by SAT with lazily added triple constraints.

Additive notation: F(n) in Z/k with F(mn) = F(m)+F(n); "f(n)=1" <=> F(n)=0.
Variables: one-hot y[n][r] (F(n)=r) for 2 <= n <= NMAX.  Primes: exactly-one.
Composite n = p*m (p = least prime factor): y[p][s] & y[m][t] -> y[n][s+t], plus at-most-one.
Triple constraint T(n): not (F(n)=F(n+1)=F(n+2)=0)   (F(1)=0).
Symmetry breaking (k prime only): the first prime p with F(p) != 0 has F(p) = 1.

Exact mode: B = max first-run position over models found (so Lambda >= B); only run constraints
at positions n <= B are added (lazily, from the runs of the current model); UNSAT then certifies
that every f has a run starting at some n <= B, so Lambda(k,m) = B.
Bound mode (target T): constraints n <= T are added lazily; UNSAT certifies Lambda(k,m) <= T.

usage: python sat_lambda.py k NMAX [m] [solver] [batch] [target]  (target>0: bound mode)   (m = run length, default 3; m=2 reproduces Lambda(k,2))
"""
import sys, time
from pysat.solvers import Solver


def spf_table(N):
    spf = list(range(N + 1))
    i = 2
    while i * i <= N:
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf


def main():
    k = int(sys.argv[1]); NMAX = int(sys.argv[2])
    M = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    BATCH = int(sys.argv[5]) if len(sys.argv) > 5 else 20
    TARGET = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    sname = sys.argv[4] if len(sys.argv) > 4 else 'cadical153'
    spf = spf_table(NMAX)
    var = lambda n, r: (n - 2) * k + r + 1
    s = Solver(name=sname)
    t0 = time.time()
    primes = [n for n in range(2, NMAX + 1) if spf[n] == n]
    for n in range(2, NMAX + 1):
        ys = [var(n, r) for r in range(k)]
        if spf[n] == n:
            s.add_clause(ys)
        else:
            p = spf[n]; m = n // p
            for a in range(k):
                for b in range(k):
                    s.add_clause([-var(p, a), -var(m, b), var(n, (a + b) % k)])
        for a in range(k):
            for b in range(a + 1, k):
                s.add_clause([-ys[a], -ys[b]])
    # symmetry breaking for prime k
    isprime_k = all(k % d for d in range(2, k))
    if isprime_k:
        L = min(40, len(primes))
        for i in range(L):
            cl = [-var(primes[j], 0) for j in range(i)] + [var(primes[i], 0), var(primes[i], 1)]
            s.add_clause(cl)
    print(f"k={k} NMAX={NMAX} encoded in {time.time()-t0:.1f}s", flush=True)

    import numpy as np
    nv = (NMAX - 1) * k

    def values(model):
        a = np.array(model[:nv]).reshape(NMAX - 1, k) > 0
        v = np.zeros(NMAX + 1, dtype=np.int64)
        v[2:] = a.argmax(axis=1)
        return v

    def failures(v, limit):
        z = (v == 0)
        z[0] = False
        run = z[1:NMAX - M + 2].copy()
        for i in range(1, M):
            run &= z[1 + i:NMAX - M + 2 + i]
        idx = np.nonzero(run)[0] + 1
        return [int(x) for x in idx[:limit]]

    S = set()
    # exact mode (TARGET == 0): B = largest first-run position seen so far (Lambda >= B);
    #   only constraints n <= B are ever added, so UNSAT certifies Lambda <= B, hence Lambda = B.
    # bound mode (TARGET > 0): B = TARGET fixed; UNSAT certifies Lambda <= TARGET.
    B = TARGET if TARGET > 0 else 1
    best = 0
    it = 0
    while True:
        it += 1
        ok = s.solve()
        if not ok:
            if TARGET > 0:
                print(f"UNSAT: every f has an {M}-run starting at some n <= {TARGET}; best model first run={best}; "
                      f"{len(S)} constraints, {it} solves, {time.time()-t0:.1f}s", flush=True)
                print(f"RESULT {best} <= Lambda({k},{M}) <= {TARGET}")
            else:
                print(f"UNSAT with constraints n <= {B} (|S|={len(S)}), model with first run at {B} exists; "
                      f"{it} solves, {time.time()-t0:.1f}s", flush=True)
                print(f"RESULT Lambda({k},{M}) = {B}")
            return
        v = values(s.get_model())
        fl = failures(v, 10**9)
        if not fl or fl[0] > NMAX - M + 1:
            print(f"model with no {M}-run up to {NMAX}: lower bound Lambda >= {NMAX - M + 2}", flush=True)
            print("first prime values:", {p: int(v[p]) for p in primes[:60]})
            np.save(f"model_k{k}_m{M}_N{NMAX}.npy", v)
            return
        if fl[0] > best:
            best = fl[0]
            np.save(f"best_k{k}_m{M}.npy", v)
        if TARGET == 0 and fl[0] > B:
            B = fl[0]
        add = [n for n in fl if n <= B][:BATCH]
        for nf in add:
            S.add(nf)
            s.add_clause([-var(nf + i, 0) for i in range(M) if nf + i >= 2])
        if it % 100 == 0:
            print(f"  it={it} |S|={len(S)} first run={fl[0]} B={B} best={best} t={time.time()-t0:.1f}s", flush=True)


if __name__ == '__main__':
    main()
