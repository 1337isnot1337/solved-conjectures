"""Exact checks of the weighted phase identities used in the writeup."""

from random import Random


def row(k, w, x):
    # Twice the unnormalized pinned probability.
    return [(w[(x+d) % k] + w[(x-d) % k]) for d in range(k)]


def main():
    rng = Random(657)
    weight_cases = 0
    for k in range(2, 23):
        for _ in range(40):
            w = [rng.choice((0, 4, 5, 6, 7)) for _ in range(k)]
            pins = [x for x in range(k) if w[x]]
            if not pins:
                continue
            # Signed rows count both entries at self-opposite offsets.
            for x in pins:
                for d, val in enumerate(row(k, w, x)):
                    count = bool(w[(x+d) % k]) + bool(w[(x-d) % k])
                    assert count == (0 if val == 0 else 1 if val < 8 else 2)
            # Working on the whole cyclic group, normalized translation
            # averaging after re-centering produces w+P*w.
            p2 = {2*x % k for x in range(k)}
            for y in range(k):
                total = sum(row(k, w, x)[(y-x) % k] for x in range(k))
                assert len(p2)*total == k*(
                    len(p2)*w[y] + sum(w[(y+h) % k] for h in p2))
            weight_cases += 1
    coset_cases = 0
    for q in range(2, 22):
        k = 7*q
        w = [rng.randrange(4, 8) if a % 7 in (0, 2) else 0 for a in range(k)]
        h, t, mt = ([a for a in range(k) if a % 7 == r] for r in (0, 2, 5))
        p0, p1 = sum(w[a] for a in h), sum(w[a] for a in t)
        for y in h:
            r = row(k, w, y)
            assert [r[d] for d in t] == [w[(y+d) % k] for d in t]
            assert sum(r[d] for d in t+mt) == 2*p1
        for y in t:
            r = row(k, w, y)
            assert sum(r[d] for d in t+mt) == 2*p0
        assert all(sum(row(k, w, y)[d] for y in h) == p1 for d in t)
        coset_cases += 1
    print(f"{weight_cases} weighted rows and {coset_cases} two-coset models passed")


if __name__ == "__main__":
    main()
