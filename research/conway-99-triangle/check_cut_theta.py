"""Finite parts of cut_theta.md. These calculations do not test existence."""
from itertools import combinations, product

LABELS = [(i, j) for i, j in combinations(range(14), 2) if i // 2 != j // 2]


def check(condition):
    if not condition:
        raise AssertionError("unexpected rooted profile")


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def residues(t):
    check(sum(t) % 2 == 0)
    h = [sum(t) // 2 - 3 * t[i] - t[i ^ 1] for i in range(14)]
    return [(h[i] + h[j]) % 8 for i, j in LABELS]


def check_evaluation(y, t):
    check(dot(y, y) == 336)
    check([a % 8 for a in y] == residues(t))
    for i in range(14):
        check(sum(a for a, edge in zip(y, LABELS, strict=True) if i in edge) == 0)


def matchings(xs):
    if not xs:
        yield ()
        return
    x = min(xs)
    for y in sorted(xs - {x, x ^ 1}):
        for rest in matchings(xs - {x, y}):
            yield ((x, y),) + rest


def run():
    # All checkerboards up to simultaneously reversing all seven axes.
    boards = []
    for signs in product((1, -1), repeat=6):
        s = [b for a in (1, *signs) for b in (a, -a)]
        c = [s[i] * s[j] for i, j in LABELS]
        t = [0] * 14
        for i in range(0, 14, 2):
            j = i if s[i] == 1 else i + 1
            t[j], t[j ^ 1] = (0, -2) if i == 0 else (-1, 1)
        check_evaluation([2 * a for a in c], t)
        boards.append(c)
    ips = {dot(x, y) for x, y in combinations(boards, 2)}
    check(len(boards) == 64 and ips == {36, 4, -12})
    check(all((4 * a) % 56 for a in ips))

    # Fix the four positive anchors by renaming. All relative orientations
    # and all perfect matchings on the other three axes are still tested.
    pos = {0, 2, 4, 6}
    h = [2, 0] * 4 + [-1] * 6
    t = [-2, 3] + [-1, 0] * 3 + [0] * 6
    products = set()
    seen = set()
    for pairs in matchings(set(range(8, 14))):
        b = [int(edge in pairs) - int(set(edge) <= pos) for edge in LABELS]
        y = [8 * a + h[i] + h[j] for a, (i, j) in zip(b, LABELS, strict=True)]
        check_evaluation(y, t)
        seen.add(tuple(y))
        for c in boards:
            check(dot(c, y) == 8 * dot(c, b))
            products.add(dot(c, b))
    check(len(seen) == 8 and products == {-9, -5, -3, -1, 1, 3})
    check(all(a % 7 for a in products))
    print("64 orientations, 8 Fano matchings, 512 relative products checked.")
    print("Checkerboard dot products", sorted(ips))
    print("Fano dot products", sorted(products))


if __name__ == "__main__":
    run()
