"""Enumerate small placement histories, up to permutations of the labels."""

from itertools import combinations, product


def histories(parent, injective, anticipate, reconstruct):
    # A vertex is (a,b,c). On children b is the parent's a and c = f(b).
    # Copies at the same b share c. No other parent-child equalities occur.
    internal = set(parent[1:])
    f = {1: 2}  # root's b determines its c
    vertices = [(0, 1, 2)]

    def visit():
        i = len(vertices) - 1
        a, b, c = vertices[i]
        used = {label for v in vertices for label in v}
        prior = {label for v in vertices[:i] for label in v}
        if anticipate:
            # Predictions for every earlier vertex that has children.
            prior.update(f.values())
        known = used | set(f.values())
        # Pick the future c for children of i. f(a) is undefined at a leaf
        # in this model. All labels not yet named are equivalent.
        options = (known | {len(known)}) - {a, b, c}
        if injective:
            options -= set(f.values())
            # If f(a) is an old value z, its inverse recovers a from z.
            if reconstruct:
                options -= prior
        for value in options if i in internal else [None]:
            if value is not None:
                assert a not in f
                f[a] = value
            if len(vertices) == len(parent):
                yield tuple(vertices)
            else:
                x = vertices[parent[i + 1]][0]
                y = f[x]
                named = used | set(f.values())
                # Without anticipation a reserved, still unseen label can
                # be selected as the new a. Include that possibility.
                fresh = {len(named)}
                if not anticipate:
                    fresh |= named - used - {x, y}
                for new in fresh:
                    vertices.append((new, x, y))
                    yield from visit()
                    vertices.pop()
            if value is not None:
                del f[a]

    yield from visit()


def possible_chords(parent, vertices, injective):
    for i, j in combinations(range(len(vertices)), 2):
        matches = {(p, q) for p, x in enumerate(vertices[i])
                   for q, y in enumerate(vertices[j]) if x == y}
        if i == parent[j]:
            assert matches == {(0, 1)}
            continue
        if all(p == q for p, q in matches):
            continue
        # The minimum target closure has size 2. In the mode where c
        # does not determine b, an intersection solely at c is too small.
        left = {p for p, _ in matches}
        right = {q for _, q in matches}
        if injective or (left != {2} and right != {2}):
            yield i, j


def check(limit, anticipate, reconstruct):
    total = 0
    for n in range(2, limit + 1):
        for parents in product(*(range(i) for i in range(1, n))):
            parent = (None,) + parents
            for injective in [False, True]:
                for vertices in histories(parent, injective, anticipate, reconstruct):
                    total += 1
                    for edge in possible_chords(parent, vertices, injective):
                        return total, (parent, injective, vertices, edge)
    return total, None


if __name__ == "__main__":
    total, witness = check(6, True, True)
    assert witness is None, witness
    print("protected histories", total)
    for a, r in [(True, False), (False, True)]:
        _, witness = check(6, a, r)
        assert witness is not None
        print("possible chord without", "reconstruction" if a else "anticipation",
              witness)
