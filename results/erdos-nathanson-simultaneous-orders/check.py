"""Finite cross-checks for the order-four repair. No search is used by the proof."""

from itertools import combinations_with_replacement, product


def residues():
    # Translate b to zero. Distinct labels can occupy the same class.
    cases = 0
    for q in range(7, 33):
        for c in range(1, q):
            exceptional = 2 * c % q
            allowed = set(range(q)) - {0, c, exceptional}
            pairs = {(u + v) % q for u, v in product(allowed, repeat=2)}
            for p in range(1, q):
                r = (c - p) % q
                if not r:
                    continue
                for x in range(q):
                    g = (4 * c - p - r + x) % q
                    if x in (p, r):
                        y = r if x == p else p
                        if y == exceptional:
                            assert (g - c) % q == c and c in pairs
                        else:
                            assert (g - 2 * c) % q in allowed
                    else:
                        assert (g - 2 * c) % q in pairs
                    cases += 1
    return cases


def comparisons():
    # A finite model with two singleton indices. Even the formal old terms
    # are permitted to satisfy arbitrary additive relations beyond Sidon.
    old = ("b", "y", "z", "x", "d")
    common = ("u", "v")
    reserved = {"y": ("i", "j"), "z": ("k", "l")}
    aux = common + reserved["y"] + reserved["z"]
    fixed = old + aux
    ordinary = ("r", "t")
    available = fixed[1:] + ordinary  # b is forbidden
    single = {y: ("b", y, *reserved[y]) for y in reserved}
    tests = 0

    def excluded(left, right):
        nonlocal tests
        tests += 1
        assert len(left) == len(right) <= 10
        if any(left.count(u) != right.count(u) for u in aux):
            return
        # Cancel all common terms. At most two slots remain on each
        # side, so Sidon uniqueness excludes a nonempty remainder.
        rest = list(right)
        unmatched = []
        for u in left:
            if u in rest:
                rest.remove(u)
            else:
                unmatched.append(u)
        assert 1 <= len(unmatched) == len(rest) <= 2, (left, right)

    def completions(length):
        return [t for t in combinations_with_replacement(available, length)
                if sum(x in ordinary for x in t) <= length - 2]

    # A prescribed pair has sum n - sum(pos) + sum(neg).
    pairs = [((p, q, *common), (x,))
             for p, q in combinations_with_replacement(fixed[1:], 2)
             for x in old if x not in (p, q)]
    pairs += [(("b", y, u), ()) for y in fixed[1:] for u in common]
    triples = completions(3)
    for pos, neg in pairs:
        for triple in triples:
            excluded(pos, neg + triple)
        for shift in single.values():
            for d in fixed + ordinary:
                excluded(shift + neg, pos + (d,))
    for shift in single.values():
        for four in completions(4):
            excluded(shift, four)
    for d, e in product(fixed + ordinary, repeat=2):
        excluded(single["y"] + (d,), single["z"] + (e,))
    doubles = [a + b for a, b in combinations_with_replacement(single.values(), 2)]
    for i, left in enumerate(doubles):
        for right in doubles[:i]:
            excluded(left, right)
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(f"Checked {residues()} residue cases and {comparisons()} formal comparisons.")
