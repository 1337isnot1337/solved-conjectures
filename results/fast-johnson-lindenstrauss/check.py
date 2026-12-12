"""Finite bookkeeping tests for the written fast JL argument, using exact arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from random import Random


def require(test):
    if not test:
        raise ArithmeticError("check failed")


def norm2(x):
    return sum(a*a for a in x)


def split(x, count):
    keep = set(sorted(range(len(x)), key=lambda i: -abs(x[i]))[:count])
    return ([a if i in keep else 0 for i, a in enumerate(x)],
            [0 if i in keep else a for i, a in enumerate(x)])


# Use toy sizes, with 16-slot gates to keep all Walsh entries rational.
N, B, M, R = 256, 16, 5, 40


def layer(x):
    v = list(x)
    for stride in (1, 2, 4, 8):
        for i in range(N):
            if not i & stride:
                a, b = v[i], v[i+stride]
                v[i], v[i+stride] = a+b, a-b
    return [Q(a, 4) for a in v]


def assign(x, perm):
    parts = [[0]*N for _ in range(2)]
    wires = {i: ((0, i//B), (1, perm[i]//B)) for i, a in enumerate(x) if a}
    degrees = Counter(v for ends in wires.values() for v in ends)
    bound = 0
    while wires:
        v = min((d, w) for w, d in degrees.items() if d)[1]
        bound = max(bound, degrees[v])
        for i in [i for i, ends in wires.items() if v in ends]:
            parts[v[0]][i] = x[i]
            degrees.subtract(wires.pop(i))
    return parts, bound


def check_phase(seed, peel):
    rng = Random(seed)
    signs = [[rng.choice((-1, 1)) for _ in range(N)] for _ in range(M+1)]
    perms = [rng.sample(range(N), N) for _ in range(M+1)]
    perms[0] = list(range(N))

    def advance(x, j):
        y = [0]*N
        for i, a in enumerate(x):
            y[perms[j][i] if j < M else i] = signs[j][i]*a
        return y if j == M else layer(y)

    def finish(x, j):
        for t in range(j, M+1):
            x = advance(x, t)
        return x

    # Compare all emitted terms transported with no further analysis masks
    # against the direct circuit. Also check conservation of squared energy.
    original = [rng.randrange(-11, 12) for _ in range(N)]
    active = [original]
    parts = []
    covered = set()
    for j in range(M+1):
        children = []
        for x in active:
            kept, light = split(x, R)
            parts.append(finish(light, j))
            if 0 < j < M:
                pieces, bound = assign(kept, perms[j])
                for side, piece in enumerate(pieces):
                    slots = [i if side == 0 else perms[j][i]
                             for i, a in enumerate(piece) if a]
                    if slots:
                        covered.add(side)
                        require(max(Counter(i//B for i in slots).values()) <= bound)
            else:
                pieces = [kept]
            for piece in pieces:
                sparse, rest = split(piece, peel)
                parts.append(finish(sparse, j))
                children.append(advance(rest, j))
        active = children
    parts.extend(active)
    require(covered == {0, 1})
    require([sum(row) for row in zip(*parts, strict=True)] == finish(original, 0))
    require(sum(map(norm2, parts)) == norm2(original))
    print(f"peel {peel}: recombination and energy exact for {len(parts)} terms")


def check_constants():
    a = Q(1, 128)
    for _ in range(9):
        require(4*a < 1)
        a *= Q(3, 2)
    require(a == Q(19683, 65536) and 4*a > 1)
    ell = 1024
    # At the first level, using e < 3. The displayed powers only improve later.
    require(2 * 3**13 * 2**(24*(ell//16)+5) <= 2**(5*(ell//2)))
    require(24 * 2**(ell//64) <= 2**(ell//32))
    require(3*ell//4 - 128*(ell//64) <= -ell//64)
    for a in range(257):
        require(max(a, 256-a) >= 128)
    print("base level, run lengths and nine exponents checked")


if __name__ == "__main__":
    check_constants()
    check_phase(1726, 3)
    check_phase(1727, 0)
