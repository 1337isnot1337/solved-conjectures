"""Decide whether a signed integer prefix admits the two-ray binary tail."""

from itertools import permutations, product


def feasible(prefix, cut=0, left_first=True):
    """Return a right-ray preference map, or None if no assignment works."""
    rank = {value: i for i, value in enumerate(prefix)}
    if len(rank) != len(prefix):
        raise ValueError("the prefix must have distinct entries")
    bound = 2 * max((abs(x - cut) for x in prefix), default=0) + 1
    required = {}
    for a in prefix:
        for h in range(-bound, bound + 1):
            if h == 0:
                continue
            progression = [a + i * h for i in range(4)]
            positions = [rank.get(x, len(prefix)) for x in progression]
            if positions != sorted(positions):
                continue
            tail = [x for x in progression if x not in rank]
            if len(tail) <= 1:
                return None
            rays = [(x >= cut) == left_first for x in tail]
            if rays != sorted(rays) or (len(tail) == 3 and rays[0] == rays[-1]):
                continue
            pairs = [(x, y) for x, y in zip(tail, tail[1:]) if (x < cut) == (y < cut)]
            if not pairs:
                return None
            assert len(pairs) == 1
            x, y = pairs[0]
            p = h & -h
            node = (p, x % p)
            preference = ((y // p) % 2) ^ (y < cut)
            if required.setdefault(node, preference) != preference:
                return None
    return required


def direct(prefix, left_first):
    """Independent enumeration for prefixes in [-2,2] and cut zero."""
    rank = {x: i for i, x in enumerate(prefix)}
    nodes = [(p, r) for p in (1, 2, 4) for r in range(p)]
    for bits in product((0, 1), repeat=len(nodes)):
        pref = dict(zip(nodes, bits))

        def before(x, y):
            if x in rank or y in rank:
                return rank.get(x, len(prefix)) < rank.get(y, len(prefix))
            if (x < 0) != (y < 0):
                return (x < 0) == left_first
            p = (x - y) & (y - x)
            return (x // p) % 2 == (pref[p, x % p] ^ (x < 0))

        if not any(
            all(before(a + j * h, a + (j + 1) * h) for j in range(3))
            for a in prefix for h in range(-5, 6) if h
        ):
            return True
    return False


if __name__ == "__main__":
    for size in range(4):
        for prefix in permutations(range(-2, 3), size):
            for left_first in (False, True):
                assert (feasible(prefix, left_first=left_first) is not None) == direct(prefix, left_first)
    assert feasible((0, 1, -2)) == {(1, 0): 1, (2, 0): 0}
    for prefix in permutations(range(-2, 3)):
        assert all(feasible(prefix, left_first=side) is None for side in (False, True))
    print('Checked all 172 short prefix/ray choices against direct enumeration and 240 interval order/ray choices.')
