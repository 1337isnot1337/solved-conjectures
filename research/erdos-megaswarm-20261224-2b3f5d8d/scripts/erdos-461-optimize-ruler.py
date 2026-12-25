import math, random

def primes_lt(t):
    sieve = [True] * t
    for i in range(2, int(t**0.5) + 1):
        if sieve[i]:
            for j in range(i*i, t, i):
                sieve[j] = False
    return [p for p in range(2, t) if sieve[p]]

def optimize_f(t, steps=4000, seed=1):
    random.seed(seed)
    ps = primes_lt(t)
    # Use prime-power ruler: for each p < t, choose beta_p mod p^{K_p} where p^{K_p} > t
    mods = [p**(int(math.log(t, p)) + 1) for p in ps]
    P = len(ps)
    # Start from n = t * (t // log2(t)) (Pr_Huang start)
    L = max(1, int(math.ceil(math.log2(t))))
    n0 = (t // L) * t
    beta = [n0 % mods[idx] for idx in range(P)]
    
    # Maintain for each x in 0..t-1: val[x] = product of p^{v_p} (non-deep), deep_cnt[x]
    # Actually track per-prime contribution for fast updates!
    p_val = [[1]*t for _ in range(P)]
    p_deep = [[0]*t for _ in range(P)]
    val = [1]*t
    deep_cnt = [0]*t
    
    for idx, p in enumerate(ps):
        m = mods[idx]
        b = beta[idx]
        first = (-b) % p
        if first == 0: first = p
        for x in range(first, t+1, p):
            r = (x + b) % m
            if r == 0:
                p_deep[idx][x-1] = 1
                deep_cnt[x-1] += 1
            else:
                v = 1
                while r % p == 0:
                    v *= p
                    r //= p
                p_val[idx][x-1] = v
                val[x-1] *= v

    def score():
        seen = set()
        sing = 0
        for i in range(t):
            if deep_cnt[i] > 0:
                sing += 1
            else:
                seen.add(val[i])
        return len(seen) + sing

    cur = score()
    best = cur
    best_beta = list(beta)

    # Coordinate descent / SA
    for step in range(steps):
        idx = random.randrange(P)
        p = ps[idx]
        m = mods[idx]
        old_b = beta[idx]
        # propose new b: either random or aligned with an existing deep/high-val position
        if random.random() < 0.5:
            new_b = random.randrange(m)
        else:
            # pick a position x that is currently deep or has large val, align p to hit it
            x_target = random.randrange(1, t+1)
            # make x_target + new_b == 0 mod p (or mod m)
            if random.random() < 0.5:
                new_b = (-x_target) % m
            else:
                new_b = (-x_target + random.randrange(m // p) * p) % m
        if new_b == old_b: continue

        # Remove old contribution
        first = (-old_b) % p
        if first == 0: first = p
        for x in range(first, t+1, p):
            i = x - 1
            if p_deep[idx][i]:
                deep_cnt[i] -= 1
                p_deep[idx][i] = 0
            elif p_val[idx][i] > 1:
                val[i] //= p_val[idx][i]
                p_val[idx][i] = 1

        # Add new contribution
        first = (-new_b) % p
        if first == 0: first = p
        for x in range(first, t+1, p):
            i = x - 1
            r = (x + new_b) % m
            if r == 0:
                p_deep[idx][i] = 1
                deep_cnt[i] += 1
            else:
                v = 1
                while r % p == 0:
                    v *= p
                    r //= p
                p_val[idx][i] = v
                val[i] *= v

        nxt = score()
        if nxt <= cur:
            beta[idx] = new_b
            cur = nxt
            if cur < best:
                best = cur
                best_beta = list(beta)
        else:
            # revert
            first = (-new_b) % p
            if first == 0: first = p
            for x in range(first, t+1, p):
                i = x - 1
                if p_deep[idx][i]:
                    deep_cnt[i] -= 1
                    p_deep[idx][i] = 0
                elif p_val[idx][i] > 1:
                    val[i] //= p_val[idx][i]
                    p_val[idx][i] = 1
            first = (-old_b) % p
            if first == 0: first = p
            for x in range(first, t+1, p):
                i = x - 1
                r = (x + old_b) % m
                if r == 0:
                    p_deep[idx][i] = 1
                    deep_cnt[i] += 1
                else:
                    v = 1
                    while r % p == 0:
                        v *= p
                        r //= p
                    p_val[idx][i] = v
                    val[i] *= v

    # Analyze best_beta
    deep_n = sum(1 for i in range(t) if deep_cnt[i] > 0)
    gt_t = sum(1 for i in range(t) if deep_cnt[i] > 0 or val[i] > t)
    gt_t2 = sum(1 for i in range(t) if deep_cnt[i] > 0 or val[i] > t/2)
    gt_t4 = sum(1 for i in range(t) if deep_cnt[i] > 0 or val[i] > t/4)
    # distribution of small vals
    from collections import Counter
    cnt = Counter(val[i] for i in range(t) if deep_cnt[i] == 0)
    top5 = cnt.most_common(6)
    print(f"t={t:3d}: best f={best:3d} ({best/t:.3f}t) | deep={deep_n}, >t={gt_t} ({gt_t/t:.3f}t), >t/2={gt_t2} ({gt_t2/t:.3f}t), >t/4={gt_t4} ({gt_t4/t:.3f}t) | top vals={top5}")

for t in [50, 100, 200, 300]:
    optimize_f(t, steps=6000)
