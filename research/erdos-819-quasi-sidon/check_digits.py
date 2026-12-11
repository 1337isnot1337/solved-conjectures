"""Exact local tests of the three decoding cases in few-differences.md."""
from itertools import combinations, product
from math import lcm


def slopes(size):
    values = [1]
    while len(values) < size:
        old = [0] + values
        step = lcm(*(b - a for a, b in combinations(old, 2)))
        values = [a + step for a in old]
    return values


def check_linear():
    tested = 0
    coeff = [0] + slopes(4)
    limits = [abs(b // (a - b)) for a in coeff for b in coeff if a != b]
    for p, r in [(97, 96), (101, 102), (101, 100), (103, 100)]:
        B = (max(limits) + 3) * (1 + abs(p - r))
        keep = range(B + 1, r - B)
        for a, b in combinations(coeff, 2):
            assert b % (a - b) == 0 and (a - b) % p
            results = {((x + y) % r, (a*x + b*y) % p) for x in keep for y in keep}
            assert len(results) == len(keep)**2
            tested += len(results)
    assert tested
    return tested


def check_special():
    for p, g in [(5, 2), (7, 3), (11, 2), (13, 2), (17, 3), (19, 2), (23, 5)]:
        r = p - 1
        vals = [pow(g, x, p) for x in range(r)]
        assert len(set(vals)) == r
        sums = {((x+y) % r, (vals[x]-vals[r-1-y]) % p)
                for x, y in product(range(r), repeat=2) if x+y != r-1}
        assert len(sums) == r*(r-1)
        differences = {(x-y, (vals[x]+vals[r-1-y]) % p)
                       for x, y in product(range(r), repeat=2)}
        assert len(differences) == r*(r+1)//2


def check_carry():
    # Exhaust every digit at a cut, including both initial carries. Small
    # repeated prime factors are fine for this local test of a vector output.
    ps, gs = (3, 5, 3, 5), (2, 2, 2, 2)
    rs = [p - 1 for p in ps]
    words = list(product(*(range(r) for r in rs)))
    R = len(words)
    tested = 0
    for start, sign, carry in product(range(3), (1, -1), (0, 1)):
        outputs = set()
        for x in words:
            special = [sign * pow(g, z if sign == 1 else p-2-z, p)
                       for g, z, p in zip(gs, x, ps)]
            for y in words:
                if y[start] == rs[start]-1:
                    continue
                graph = tuple((v + (0 if k in (start, start+1) else 2*y[k-1])) % p
                              for k, (v, p) in enumerate(zip(special, ps)))
                # itertools.product runs the final digit fastest.
                X = sum(a * scale for a, scale in zip(x, (1, 2, 8, 16)))
                Y = sum(a * scale for a, scale in zip(y, (1, 2, 8, 16)))
                key = ((X + Y + carry) % R, graph)
                assert key not in outputs
                outputs.add(key)
        tested += len(outputs)
    return tested


if __name__ == "__main__":
    check_special()
    print("special pairs, 7 primes")
    print("linear digit pairs", check_linear())
    print("mixed block pairs", check_carry())
