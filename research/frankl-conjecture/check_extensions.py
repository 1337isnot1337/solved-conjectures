"""Enumerate all union-closed extensions in the six-point example."""

from itertools import combinations


def is_closed(family):
    return all(x | y in family for x, y in combinations(family, 2))


def extensions(family, holes):
    # Decide first on larger sets. When a member is included, every
    # strictly larger required union has already been decided.
    if not holes:
        yield family
        return
    x = holes[-1]
    yield from extensions(family, holes[:-1])
    if all((x | y) == x or (x | y) in family for y in family):
        yield from extensions(family | {x}, holes[:-1])


def check():
    a, b, c, s, p, q = (1 << i for i in range(6))
    base = {0, a, a | b, a | c, a | b | c}
    fibres = {
        0: base,
        s: set(),
        p: base | {c},
        s | p: base | {c},
        q: base | {b},
        s | q: base | {b},
        p | q: set(range(8)),
        s | p | q: set(range(8)),
    }
    family = {v | t for v, patterns in fibres.items() for t in patterns}
    assert len(family) == 45 and is_closed(family)
    holes = sorted(set(range(64)) - family)
    count = 0
    for enlarged in extensions(family, holes):
        extra = enlarged - family
        if extra:
            count += 1
            assert any(2 * sum(bool(x & i) for x in extra) > len(extra)
                       for i in (a, b, c))
    print(f"{count} proper union-closed extensions, none balanced on a,b,c")


if __name__ == "__main__":
    check()
