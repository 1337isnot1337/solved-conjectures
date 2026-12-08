"""Exact check of partial fractions, extension estimates, and a dependence."""
from itertools import combinations
from math import isqrt
from random import Random


def tables(m, prime):
    q = 1 << m

    def mul(a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= prime
        return v

    def powf(a, n):
        v = 1
        while n:
            if n & 1:
                v = mul(v, a)
            a = mul(a, a)
            n >>= 1
        return v

    inv = [0]+[powf(i, q-2) for i in range(1,q)]
    assert all(mul(i, inv[i]) == 1 for i in range(1,q))
    trace = []
    for i in range(q):
        v, u = 0, i
        for _ in range(m):
            v ^= u
            u = mul(u,u)
        assert v in (0,1)
        trace.append(v)
    return mul, powf, inv, trace


def walsh(a):
    l = 1
    while l < len(a):
        for i in range(0,len(a),2*l):
            for j in range(i,i+l):
                x,y = a[j],a[j+l]
                a[j],a[j+l] = x+y,x-y
        l *= 2
    return a


def check(m, prime, powers=(1,3,5)):
    q = 1 << m
    mul, powf, inv, tr = tables(m,prime)
    rng = Random(564)
    for t in powers:
        weight = [powf(a,2*t) for a in inv]
        S = []
        for _ in range(5):
            candidates = list(range(q))
            rng.shuffle(candidates)
            for v in candidates:
                if v in S:
                    continue
                trial = S+[v]
                for x in trial:
                    span = {0}
                    for y in trial:
                        if y == x:
                            continue
                        a = weight[x ^ y]
                        if a in span:
                            break
                        span |= {a ^ b for b in span}
                    else:
                        continue
                    break
                else:
                    S = trial
                    break
            else:
                raise AssertionError("no suitable next vertex")
        pairs = list(combinations(S,2))
        counts = [0]*(1 << len(pairs))
        for z in range(q):
            if z in S:
                continue
            mask = 0
            for j,(x,y) in enumerate(pairs):
                a = x ^ y
                direct = inv[mul(a,mul(z ^ x,z ^ y))]
                assert direct == mul(weight[a] if t == 1 else mul(inv[a],inv[a]),
                                     inv[z ^ x] ^ inv[z ^ y])
                mask |= tr[powf(direct,t)] << j
            counts[mask] += 1
        transformed = walsh(counts[:])
        hi = max(map(abs,transformed[1:]))
        # Integer form of |sum| <= ((t+1)k-2)sqrt(q) + k+1.
        slack_removed = max(hi-len(S)-1,0)
        assert slack_removed**2 <= ((t+1)*len(S)-2)**2*q
        print(f"GF(2^{m}), t={t}: 1023 nontrivial sums; max={hi}; "
              f"all patterns seen={all(counts)}")


if __name__ == '__main__':
    check(8,0x11b)
    check(10,0x409)
    check(12,0x1053)
    check(14,0x402b,(1,))
    mul, p, inv, tr = tables(8,0x11b)
    S = [0]+[x for x in range(1,256) if p(x,3) == 1]
    assert len(S) == 4
    for z in range(256):
        if z not in S:
            bits = [tr[inv[mul(x^y,mul(z^x,z^y))]] for x,y in combinations(S,2)]
            assert sum(bits) % 2 == 0
    print("GF(4) subfield: all 252 outside vertices obey parity dependence")
