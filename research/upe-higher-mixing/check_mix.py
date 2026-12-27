"""Numerical check of Proposition 3 and property (P) of PROOF.md.

Part A: true level 1 data (l_1 = k+2, L_1 = 4 l_1^2), random words of level 2.
Part B: random abstract level-n data that satisfy (P) and (Q), shorter y.
Prints the number of words tested and of forbidden patterns found (must be 0).
"""
import random, sys

def bad(x, a, k):
    n = len(x) - k * a
    return sum(1 for p in range(max(n, 0)) if all(x[p + i * a] == i for i in range(k + 1)))

def concat(ws):
    return [c for w in ws for c in w]

def level(k, l, types, b, b1, Llen, rng, trials, words):
    """types: list of lists of words of length l; words: all level-n words."""
    byl = {l: [w for w in words if len(w) == l], l + 1: [w for w in words if len(w) == l + 1]}
    def rand_C():
        # random concatenation of exact length Llen
        while True:
            out, m = [], 0
            while m < Llen:
                w = rng.choice(words); out.append(w); m += len(w)
            if m == Llen: return concat(out)
    u = concat(words)
    while len(u) % l: u += b1
    a = l * (max(len(u), Llen) // l + 1 + rng.randrange(3))
    D = k * a // l
    found = total = 0
    control = 0
    for _ in range(trials):
        x = []
        for _ in range(3):
            t = rng.choice(types); c = rng.choice(t)
            f = rng.choice([1, 2, D // 2, D, 2 * D])
            y = rand_C()
            x += b * D + rng.choice([b, b1]) + b * D + u + b * D + y + b * D
            x += c * D + concat(rng.choice(t) for _ in range(f)) + c * D + b * D
        found += bad(x, a, k); total += len(x)
        control += bad(x, a + 1, k)
    return found, total, control

rng = random.Random(7)
for k in (2, 3):
    l = k + 2
    u0 = list(range(k + 1))
    letters = range(k + 1)
    W0 = [u0 + [y] for y in letters]; W1 = [[0] + u0 + [y] for y in letters]
    types = [[u0 + [y] for y in letters if y != o] for o in letters]
    print("A k", k, level(k, l, types, u0 + [0], [0] + u0 + [0], 4 * l * l, rng, 6, W0 + W1))
    tot = [0, 0, 0]
    for _ in range(12):
        l = rng.randrange(4, 9)
        types, words = [], []
        for _ in range(4):
            miss = [rng.randrange(k + 1) for _ in range(l)]
            t = [[rng.choice([c for c in letters if c != miss[j]]) for j in range(l)] for _ in range(4)]
            types.append(t); words += t
        b = rng.choice(words); j = rng.randrange(l + 1); b1 = b[:j] + [0] + b[j:]
        words.append(b1)
        r = level(k, l, types, b, b1, 4 * l, rng, 2, words)
        tot = [s + t for s, t in zip(tot, r)]
    print("B k", k, tuple(tot))
