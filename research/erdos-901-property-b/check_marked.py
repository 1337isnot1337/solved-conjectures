"""Enumerate pairs of repair histories on a single three-state sample."""

from itertools import combinations, product


def points(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def histories(gray, limit):
    for k in range(min(gray.bit_count(), limit) + 1):
        for chosen in combinations(points(gray), k):
            yield sum(chosen)


def grouped(v, edges):
    """Test the disjoint-row loss and the necessity of record agreement."""
    tested = same = different = strict = 0
    limit = 2
    for sample in product(range(3), repeat=v):
        black = sum(1 << i for i, state in enumerate(sample) if state == 0)
        gray = sum(1 << i for i, state in enumerate(sample) if state == 1)
        dark = black | gray
        active = [f for f in edges if not f & ~dark]
        degrees = {z: sum(bool(f & z) for f in active) for z in points(gray)}
        assert sum(degrees.values()) == sum((f & gray).bit_count() for f in active)
        records = list(histories(gray, limit))
        if len(records) < 2:
            continue
        for e in edges:
            outer = [f for f in active if not f & e]
            if not outer:
                continue
            for s in records:
                if s & e:
                    continue
                current = [f for f in outer if not f & ~(black | s)]
                for other in records:
                    extra = [f for f in outer if not f & ~(black | other)
                             and f & ~(black | s)]
                    assert len(extra) <= sum(degrees[z] for z in points(other & ~s))
                    for cut in (1, 2, 3):
                        heavy = sum(z for z, d in degrees.items() if d >= cut)
                        bound = limit * (cut - 1)
                        tested += 1
                        if s & heavy != other & heavy:
                            different += len(extra) > bound
                            continue
                        same += 1
                        assert len(extra) <= bound
                        strict += int(bool(extra))
                        for e2 in edges:
                            if e2 & other:
                                continue
                            labels = e2 & ~e & black
                            covered = {f & e2 for f in outer
                                       if (f & e2).bit_count() == 1 and f & labels
                                       and not f & ~(black | other)}
                            assert len(covered) <= len(current) + bound
    assert same and different and strict
    return tested, same, different, strict


if __name__ == "__main__":
    complete = [sum(1 << x for x in e) for e in combinations(range(6), 3)]
    lines = [sum(1 << ((i + j) % 7) for j in (0, 1, 3)) for i in range(7)]
    for v, edges in [(6, complete), (7, lines + [7, 14, 28, 56, 112])]:
        print("history pairs, same record, exclusions, positive loss", grouped(v, edges))
