"""Exact small checks for LATIN-DEVIATIONS.md. Run with assertions on."""

from itertools import product


def progression_free(t, choices):
    return all((a+c-2*b) % t or a == b == c
               for a, b, c in product(choices, repeat=3))


def enumerate_labels(t, choices):
    values = range(t)
    single = sum((v-u) % t == s and s in choices
                 for u, v, s in product(values, repeat=3))
    assert single == t*len(choices)
    counts = []
    cross_block = False
    for symbols in (2, 3):
        count = 0
        for u, u1, v, v1, a, b, *rest in product(values, repeat=4+symbols):
            # Rectangle has symbols [a b] and [c a]. In a two-symbol
            # rectangle c=b. The values a,b,c are labels, not the symbols.
            c = rest[0] if rest else b
            if not (a in choices and b in choices and c in choices):
                continue
            if ((v-u) % t, (v1-u) % t, (v-u1) % t, (v1-u1) % t) == (a, b, c, a):
                count += 1
                cross_block |= u != u1 or v != v1
        counts.append(count)
    if progression_free(t, choices):
        assert not cross_block
        assert counts == [t*len(choices)]*2
    else:
        assert cross_block and counts[1] > t*len(choices)
    print(f"t={t} D={sorted(choices)}: counts {single}, {counts[0]}, {counts[1]}; "
          f"cross-block={cross_block}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    enumerate_labels(3, {0, 1})
    enumerate_labels(5, {1, 3})
    enumerate_labels(7, {0, 1, 3})
    enumerate_labels(5, {0, 1, 2})
