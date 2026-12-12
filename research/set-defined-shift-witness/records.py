"""Check the two-palette recording step by enumerating all assignments on one triple."""

from itertools import product


def kept(bits):
    if bits[1] == bits[2]:
        return None
    return (0, 1) if bits[0] == bits[1] else (0, 2)


def replace(entry, pos, new):
    return entry[:pos] + (new,) + entry[pos+1:]


def check_useful():
    for v in range(3):
        for b in (0, 1):
            sets = []
            for others in product((0, 1), repeat=2):
                x = others[:v] + (b,) + others[v:]
                pair = kept(x)
                if pair and v in pair:
                    w = next(w for w in pair if w != v)
                    assert x[w] == b
                    sets.append((others, w))
            assert len(sets) == (2 if v == 0 else 1)


def check_palettes(j):
    count = 0
    for x in product((0, 1), repeat=3):
        edge = kept(x)
        for y in product(range(j), repeat=3):
            if edge and y[edge[0]] == y[edge[1]]:
                continue
            for forbidden in product(range(j), repeat=2):
                if any(t == forbidden[b] for b, t in zip(x, y)):
                    continue
                new = tuple(t - (t > forbidden[b]) for b, t in zip(x, y))
                assert all(0 <= c < j-1 for c in new)
                assert edge is None or new[edge[0]] != new[edge[1]]
                # The sampled vertices retain the same colours. A conflict
                # at the unsampled vertex depends only on its hypothetical bit.
                for v in range(3):
                    for b in (0, 1):
                        arc = kept(replace(x, v, b))
                        if arc and v in arc and b == x[v]:
                            w = next(w for w in arc if w != v)
                            assert y[v] != y[w]
                count += 1
    return count


if __name__ == "__main__":
    check_useful()
    print("bit, colour and forbidden-pair records", sum(check_palettes(j) for j in range(2, 9)))
