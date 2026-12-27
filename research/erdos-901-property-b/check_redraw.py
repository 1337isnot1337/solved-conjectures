"""Finite checks of the redraw lists and successive legal moves."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def points(s):
    while s:
        p = s & -s
        yield p
        s ^= p


def subsets(s):
    u = s
    while True:
        yield u
        if not u:
            break
        u = (u - 1) & s


def complete(v, n):
    return tuple(sum(1 << x for x in e) for e in combinations(range(v), n))


def fano():
    return tuple(sum(1 << ((i + j) % 7) for j in (0, 1, 3)) for i in range(7))


def redraw(v, edges, q):
    full = (1 << v) - 1
    count = 0
    for e in edges:
        for outside in subsets(full ^ e):
            available = [f for f in edges if f & ~(outside | e) == 0]
            short = [f for f in available if (f & e).bit_count() in (1, 2)]
            long = [f for f in available if (f & e).bit_count() > 2]
            disjoint = [f for f in available if not f & e]
            degrees = {x: sum(bool(x & f) for f in short) for x in points(e)}
            for other in edges:
                labels = tuple(points(other & outside))
                if not labels:
                    continue
                lists = {z: [f for f in short if f & other == z] for z in labels}
                # Check the loss after discarding disjoint and long active rows.
                missing = {}
                for mask in subsets(e):
                    neg = outside | mask
                    active = [f for f in available if not f & ~neg]
                    no_witness = sum(not any(f & other == z for f in active) for z in labels)
                    missing[mask] = {
                        z for z in labels if not any(f in active for f in lists[z])
                    }
                    assert len(missing[mask]) <= (
                        no_witness + len(disjoint) + sum(f in active for f in long)
                    )
                for mask in subsets(e):
                    for x in points(e):
                        assert len(missing[mask] ^ missing[mask ^ x]) <= degrees[x]
                # Test forcing the largest incident degree positive and forcing none.
                for fixed in (0, max(degrees, key=degrees.get)):
                    free = e ^ fixed
                    mass = {
                        t: q**t.bit_count() * (1 - q) ** (free ^ t).bit_count()
                        for t in subsets(free)
                    }
                    assert sum(mass.values()) == 1
                    for z in labels:
                        prob = sum(mass[t] for t in mass if z in missing[t])
                        assert prob >= prod(1 - q ** (f & e).bit_count() for f in lists[z])
                        count += 1
    return count


def mask_paths(v, edges):
    full = (1 << v) - 1
    n = edges[0].bit_count()
    prob = Q(1, n)
    paths = masks = 0
    all_masks = list(subsets(full))
    law = {t: prob**t.bit_count() * (1 - prob)**(full ^ t).bit_count() for t in all_masks}

    def mono(pos):
        return {e for e in edges if not e & pos or not e & ~pos}

    def legal(pos, e):
        current = mono(pos)
        return [x for x in points(e) if mono(pos ^ x) < current]

    def explore(pos, moves):
        # At every prefix choose one deterministic adversary edge, allowing
        # both positive and negative queries. Record every possible stop.
        if not mono(pos):
            return
        e = min(mono(pos), key=lambda f: (len(legal(pos, f)), f))
        yield moves, pos, e
        if len(moves) < 3:
            for x in legal(pos, e):
                yield from explore(pos ^ x, moves + ((e, x),))

    for start in all_masks:
        events = {}
        for moves, pos, e in explore(start, ()):
            paths += 1
            assert start & e == pos & e
            boxes = []
            for edge, x in moves:
                allowed = {t for t in all_masks if t & edge == x and not t & e}
                assert sum(law[t] for t in allowed) >= Q(1, 32 * n)
                boxes.append(allowed)
            for previous in events.get(len(moves), []):
                assert any(not (l & r) for l, r in zip(boxes, previous))
            events.setdefault(len(moves), []).append(boxes)
            # Union of masks must include all changes and avoid the stop.
            for combo in product(*boxes):
                union = 0
                for t in combo:
                    union |= t
                shadow = start & ~union if pos & e else start | union
                assert shadow & e == pos & e
                assert set(legal(shadow, e)) <= set(legal(pos, e))
                masks += 1
    return paths, masks


if __name__ == "__main__":
    systems = [(5, complete(5, 3)), (7, fano())]
    print("list product bounds", sum(
        redraw(v, edges, q)
        for v, edges in systems for q in (Q(1, 3), Q(1, 2), Q(2, 3))
    ))
    print("stop paths and assigned masks", [mask_paths(v, e) for v, e in systems])
