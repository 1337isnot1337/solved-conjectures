#!/usr/bin/env python3
"""Construct physical cycle witnesses for the adjacent five-ear budget."""
import random


def fixture(n, sizes, rng):
    # Construct disjoint run supports. Remaining sites belong to seams.
    runs, used = {}, set()
    x = 0
    for k in sizes:
        runs[x] = k
        used.update(x + i for i in range(0, 2*k, 2))
        used.update(x + i for i in range(3, 2*k+2, 2))
        x += 2*k+2
    assert x <= n
    end = n
    edges = {frozenset((i, (i+1) % n)) for i in range(n)}
    short, long = {}, {}

    def ear(a, b, length, target):
        nonlocal end
        internal = list(range(end, end+length-1))
        end += length-1
        target[a] = internal
        path = [a] + internal + [b]
        edges.update(frozenset(z) for z in zip(path, path[1:]))

    for a in sorted(used):
        for x, k in runs.items():
            if 0 <= a-x < 2*k and (a-x) % 2 == 0:
                ear(a, a+3, 3, short)
                break
    candidates = [i for i in range(n) if i not in used and (i+1) % n not in used]
    rng.shuffle(candidates)
    occupied = set()
    for a in candidates:
        b = (a+1) % n
        if a not in occupied and b not in occupied:
            occupied.update((a,b))
            ear(a,b,5,long)

    degrees = [0]*end
    for edge in edges:
        for v in edge:
            degrees[v] += 1
    assert max(degrees) <= 3
    D = sum(k-1 for k in sizes)
    s = len(long)
    count = 0
    for a in range(D+1):
        rim = [0]
        remainder = a
        i = 0
        while i < n:
            k = runs.get(i, 0)
            gain = min(remainder, max(0,k-1))
            remainder -= gain
            if gain:
                terminal = i+2*k+1
                for j in range(gain+1):
                    rim.extend(short[i])
                    rim.append(i+3)
                    i += 3
                    if j < gain:
                        i -= 1
                        rim.append(i)
                while i < terminal:
                    i += 1
                    rim.append(i)
            else:
                i += 1
                rim.append(i % n)
        assert remainder == 0
        assert rim[-1] == rim[0]
        long_options = set(long)
        assert long_options <= {x for x,y in zip(rim,rim[1:]) if y == (x+1)%n}
        for b in range(s+1):
            selected = set(sorted(long)[:b])
            cycle = [rim[0]]
            for x,y in zip(rim,rim[1:]):
                if x in selected and y == (x+1)%n:
                    cycle.extend(long[x])
                cycle.append(y)
            assert cycle[0] == cycle[-1]
            assert len(cycle)-1 == len(set(cycle[:-1])) == n+2*a+4*b
            assert all(frozenset(z) in edges for z in zip(cycle,cycle[1:]))
            count += 1
    return s, count


def main():
    rng = random.Random(296)
    fixtures = witnesses = critical = 0
    for n in range(12,117,4):
        P = 1 << n.bit_length()
        if n == P//2:
            continue
        for _ in range(45):
            sizes = []
            room = n
            while room >= 4 and rng.randrange(5):
                k = rng.randint(1, min(8, room//2-1))
                sizes.append(k)
                room -= 2*k+2
            s, count = fixture(n,sizes,rng)
            D = sum(k-1 for k in sizes)
            target = (P-n)//2
            actual = target in {a+2*b for a in range(D+1) for b in range(s+1)}
            assert actual == (D+2*s >= target)
            fixtures += 1
            witnesses += count
            critical += actual
    print(f"Verified {witnesses} physical cycles in {fixtures} subcubic scaffolds; "
          f"{critical} realized the designated dyadic length.")


if __name__ == "__main__":
    main()
