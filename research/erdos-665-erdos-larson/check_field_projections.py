"""Check all affine maps in four proper quadratic extension fields."""

from collections import Counter


def check(p):
    nonsquare = next(x for x in range(2, p) if pow(x, (p-1)//2, p) == p-1)
    field = [(x, y) for x in range(p) for y in range(p)]
    zero = (0, 0)

    def add(a, b):
        return ((a[0]+b[0]) % p, (a[1]+b[1]) % p)

    def sub(a, b):
        return ((a[0]-b[0]) % p, (a[1]-b[1]) % p)

    def mul(a, b):
        return ((a[0]*b[0]+nonsquare*a[1]*b[1]) % p,
                (a[0]*b[1]+a[1]*b[0]) % p)

    def f0(x):
        return add(mul(x, (2, 1)), (3, 2))

    base = {(x, 0) for x in range(p)}
    first = (base - {(0, 0)}) | {(1, 1)}
    second = {f0(x) for x in base - {(1, 0)}} | {f0((0, 1))}
    expected = {(mul((a, 0), (2, 1)), f0((b, 0)))
                for a in range(1, p) for b in range(p)}
    rich = set()
    for a in field:
        if a == zero:
            continue
        offsets = Counter(sub(y, image) for image in [mul(x, a) for x in first]
                          for y in second)
        rich.update((a, b) for b, count in offsets.items() if count >= p-2)
    assert rich == expected
    return len(field)*(len(field)-1), len(rich)


if __name__ == "__main__":
    counts = [check(p) for p in (11, 13, 17, 19)]
    print(f"Tested {sum(n for n, _ in counts)} affine maps, "
          f"recovering all {sum(r for _, r in counts)} predicted maps.")
