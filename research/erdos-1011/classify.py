"""Small independent check of the possible 12-vertex deletion graphs.

Graphs are tuples of neighborhood bit sets. Requires Python 3.10 or newer.
All constructions allow repeated neighborhoods. Only vertices on the same
independent side are interchangeable in combinations_with_replacement.
"""
from itertools import combinations_with_replacement


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def cycle(n):
    return tuple((1 << ((i-1) % n)) | (1 << ((i+1) % n)) for i in range(n))


def extend(g, neighbors):
    bit = 1 << len(g)
    return tuple(x | (bit if neighbors >> i & 1 else 0)
                 for i, x in enumerate(g)) + (neighbors,)


def independent(g):
    for s in range(1 << len(g)):
        if all(not g[i] & s for i in bits(s)):
            yield s


def groetzsch():
    pentagon = cycle(5)
    g = pentagon
    for neighbors in pentagon:
        g = extend(g, neighbors)
    return extend(g, 31 << 5)


def colorings(g, k):
    """All colorings up to renaming. A class is the mask of its vertices."""
    order = sorted(range(len(g)), key=lambda i: -g[i].bit_count())
    classes = [0]*k

    def search(i):
        if i == len(g):
            yield tuple(classes)
            return
        v = order[i]
        for j, old in enumerate(classes):
            if not g[v] & old:
                classes[j] |= 1 << v
                yield from search(i+1)
                classes[j] = old
            if not old:
                break

    yield from search(0)


def avoids_rainbow(g):
    large = [s for s in independent(g) if s.bit_count() >= 4]
    return any(all(any(not s & c for c in classes) for s in large)
               for classes in colorings(g, 4))


def remainders(m):
    """A shortest odd cycle is induced. Include every possible extension."""
    if m == 7:
        yield cycle(7)

    def grow(w):
        if len(w) == m:
            yield w
            return
        for s in independent(w):
            yield from grow(extend(w, s))

    yield from grow(cycle(5))


def candidates(n, d):
    """Attach the d independent neighbors of a maximum-degree vertex."""
    m = n-d-1
    for w in remainders(m):
        if any(x.bit_count() > d for x in w):
            continue
        types = [s for s in independent(w) if 2 <= s.bit_count() < d]
        for rows in combinations_with_replacement(types, d):
            if any(not 3 <= x.bit_count() + sum(t >> i & 1 for t in rows) <= d
                   for i, x in enumerate(w)):
                continue
            g = w
            for t in rows:
                g = extend(g, t)
            yield extend(g, ((1 << d)-1) << m)


def is_groetzsch(g):
    for apex, shadows in enumerate(g):
        if shadows.bit_count() != 5:
            continue
        base = ((1 << 11)-1) ^ shadows ^ (1 << apex)
        rows = sorted(g[i] & base for i in bits(base))
        # A simple 2-regular graph on five vertices is a pentagon.
        if all(x.bit_count() == 2 for x in rows):
            if sorted(g[i] & base for i in bits(shadows)) == rows:
                return True
    return False


def check():
    for n in (10, 11, 12):
        total = hard = 0
        for d in range(4, n-5):
            for g in candidates(n, d):
                total += 1
                if next(colorings(g, 3), None) is not None:
                    continue
                hard += 1
                if n == 10 or (n == 11 and not is_groetzsch(g)):
                    raise AssertionError(g)
                if n == 12 and not avoids_rainbow(g):
                    raise AssertionError(g)
        print(f"Order {n}, minimum degree at least 3: {hard} of {total} "
              "generated cases need at least 4 colors (with repetitions)")

    h = groetzsch()
    if next(colorings(h, 3), None) is not None:
        raise AssertionError(h)
    exceptions = {0} | {1 << (5+i) for i in range(5)}
    exceptions.update((1 << (5+i)) | (1 << (5+(i+1) % 5)) for i in range(5))
    found = {s for s in independent(h) if s.bit_count() <= 2
             and not avoids_rainbow(extend(h, s))}
    if exceptions != found:
        raise AssertionError(found)
    print("Low degree survivors: empty, one shadow, two consecutive shadows")


if __name__ == "__main__":
    check()
