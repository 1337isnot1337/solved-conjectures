

def selection_check():
    """Run the two-part selection argument on relabeled matroids."""
    from random import Random

    rng = Random(842)
    lines = "abc ade afg bdf beg cdg cef".split()
    fano = [set(range(7)) - {ord(c) - 97 for c in line} for line in lines]
    # The seven complements have circuit elimination and meet in two points.
    for a, b in combinations(fano, 2):
        assert len(a & b) == 2
        for x in a & b:
            assert any(e <= (a | b) - {x} for e in fano)

    runs = 0
    for k in (2, 4, 6, 8, 10):
        for m in (3, 4, 6):
            n = k * m + 1
            for _ in range(10):
                systems = []
                parts = []
                for t in range(k):
                    perm = list(range(n))
                    rng.shuffle(perm)
                    group = []
                    for p in range(0, n, 7):
                        group.extend({perm[p + v] for v in e} for e in fano if p + max(e) < n)
                    systems.append(group)
                    a, b = set(), set()
                    for v in perm:
                        if any(e <= a | {v} for e in group):
                            b.add(v)
                        else:
                            a.add(v)
                    assert not any(e <= a or e <= b for e in group)
                    parts.append((a, b))

                pool = set(range(n))
                chosen = set()
                while pool:
                    a, b = sorted(parts[0], key=len, reverse=True)
                    assert len(a) > len(b)
                    v = next(x for x in sorted(a)
                             if not any(e <= chosen | b | {x} for e in systems[0]))
                    used = {v}
                    for group, (a, b) in zip(systems[1:], parts[1:]):
                        opposite = b if v in a else a
                        bad = [e for e in group if e <= chosen | opposite | {v}]
                        if bad:
                            assert len(bad) == 1
                            used.add(min(bad[0] & opposite))
                    chosen.add(v)
                    assert len(used) <= k
                    used.update(sorted(pool - used)[:k - len(used)])
                    pool -= used
                    for group, (a, b) in zip(systems, parts):
                        a -= used
                        b -= used
                        assert a | b == pool
                        assert not any(e <= chosen | a or e <= chosen | b for e in group)
                assert len(chosen) == m + 1
                runs += 1
    print("selection runs", runs)

