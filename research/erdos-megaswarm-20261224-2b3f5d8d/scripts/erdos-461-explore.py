import math, random

def primes_lt(t):
    sieve = [True] * t
    for i in range(2, int(t**0.5) + 1):
        if sieve[i]:
            for j in range(i*i, t, i):
                sieve[j] = False
    return [p for p in range(2, t) if sieve[p]]

def eval_ruler(t, ps, beta, mods):
    # Returns f(n, t) and count of s_t > t/M for M=1,2,4,8,16
    vals = [1] * t
    deep = [False] * t
    for p in ps:
        m = mods[p]
        b = beta[p]
        # iterate multiples of p: x + b == 0 mod p (x in 1..t)
        # first x >= 1 with x == (-b) % p
        first = (-b) % p
        if first == 0: first = p
        for x in range(first, t + 1, p):
            r = (x + b) % m
            if r == 0:
                deep[x - 1] = True
            else:
                v = 1
                while r % p == 0:
                    v *= p
                    r //= p
                vals[x - 1] *= v
    seen = set()
    sing = 0
    gt = {1: 0, 2: 0, 4: 0, 8: 0, 16: 0}
    for i in range(t):
        if deep[i]:
            sing += 1
            for M in gt: gt[M] += 1
        else:
            v = vals[i]
            seen.add(v)
            for M in gt:
                if v * M > t:
                    gt[M] += 1
    return len(seen) + sing, gt

# Strategy A: Random ruler data
# Strategy B: Put all primes p in [y, t) greedily into a small "dump" set S, and random for p < y
# Strategy C: Put all primes p in [y, t) at midpoint t//2 (for p > t/2) or greedily, and coordinate descent on small primes!
random.seed(123)
for t in [100, 200, 400, 800]:
    ps = primes_lt(t)
    mods = {p: p**(int(math.log(t, p)) + 1) for p in ps}
    
    # Random average over 10 trials
    rand_f = []
    for _ in range(10):
        beta = {p: random.randrange(mods[p]) for p in ps}
        f, _ = eval_ruler(t, ps, beta, mods)
        rand_f.append(f)
    
    # Strategy B: greedy dump for p >= y, random for p < y
    best_b = (t, None, None)
    for alpha in [0.4, 0.5, 0.6, 0.7, 0.8]:
        y = int(t**alpha)
        S = set()
        beta = {}
        for p in ps:
            if p < y:
                beta[p] = random.randrange(mods[p])
            else:
                # choose residue mod p minimizing new elements added to S
                best_a = min(range(1, p+1), key=lambda a: sum(1 for x in range(a, t+1, p) if x not in S))
                S.update(range(best_a, t+1, p))
                # set beta[p] so x == best_a mod p gives x+beta[p] == 0 mod p (and deep if only 1 hit, or non-deep)
                beta[p] = (-best_a) % mods[p]
        f, gt = eval_ruler(t, ps, beta, mods)
        if f < best_b[0]:
            best_b = (f, alpha, gt)
    
    # Strategy D: Pr_Huang window X = (t // log2(t)) * t
    L = int(math.ceil(math.log2(t)))
    K = max(1, t // L)
    X = K * t
    best_w = t
    for j in range(min(K, 50)):
        n0 = X + j * t
        beta = {p: n0 % mods[p] for p in ps}
        f, _ = eval_ruler(t, ps, beta, mods)
        if f < best_w: best_w = f

    print(f"t={t:3d}: rand_avg={sum(rand_f)/len(rand_f)/t:.3f}t, PrHuang_win={best_w/t:.3f}t, dump_best={best_b[0]/t:.3f}t (alpha={best_b[1]}, gt={ {M: round(v/t,3) for M,v in best_b[2].items()} })")
