"""Test the lower rounding with explicit point deletions in prime planes."""

def plane(q):
    inf = q*q
    vertical = [{x*q+y for y in range(q)} | {inf+q} for x in range(q)]
    flat = [{x*q+(m*x+b) % q for x in range(q)} | {inf+m}
            for m in range(q) for b in range(q)]
    infinity = set(range(inf, inf+q+1))
    return flat+vertical+[infinity], vertical, infinity


def check(q):
    lines, vertical, infinity = plane(q)
    full = set(range(q*q+q+1))
    arc = [x*q+x*x % q for x in range(q)]
    empty_rays = [ray for ray in lines[:q] if ray.isdisjoint(arc)]
    count = 0
    for v in range(9*q*q//10, len(full)+1):
        h, s = divmod(q*q-v, q)
        if v <= q*q and s <= h+1:
            holes = infinity.copy()
            for ray in vertical[:h]:
                holes.update(ray)
            holes.update(sorted(vertical[h]-infinity)[:s])
        elif v >= q*q+q:
            holes = set(range(len(full)-v))
        else:
            h, s = divmod(q*q+q-v, q)
            if h:
                assert h <= len(empty_rays)
                holes = {q*q}
                for ray in empty_rays[:h]:
                    holes.update(ray)
                holes.update(arc[:s])
            else:
                holes = set(arc[:s+1])
        assert len(full-holes) == v
        lengths = [len(line-holes) for line in lines]
        assert min(n for n in lengths if n >= 2) >= v//(q+1)
        count += 1
    return count


def check_upper_intervals(q):
    from math import comb
    from check_exceptional_lines import projective_lines

    lines = projective_lines(q)
    full = (1 << len(lines)) - 1
    cases = 0
    for e in range(1, 6):
        selected = [lines[m * q] for m in range(e)]
        targets = [lines[m * q + m * m % q] for m in range(e)]
        attained = set()
        for step in range(e + 1):
            if step:
                selected[step - 1] = targets[step - 1]
            union = 0
            for line in selected:
                union |= line
            retained = full ^ union
            for j in range(e + 1):
                if j:
                    private = selected[j - 1]
                    for line in selected:
                        if line != selected[j - 1]:
                            private &= ~line
                    assert private
                    retained |= private & -private
                sizes = [(line & retained).bit_count() for line in lines]
                assert min(k for k in sizes if k >= 2) == q + 1 - e
                assert (q + 1 - e) * (q + 1) > retained.bit_count()
                attained.add(len(lines) - retained.bit_count())
                cases += 1
        assert attained == set(range(e * q - comb(e, 2), e * q + 2))
    return cases


if __name__ == "__main__":
    print("Verified point counts and minimum block sizes for",
          sum(check(q) for q in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)),
          "explicit restrictions.")
    print("Verified all exceptional hole intervals using",
          sum(check_upper_intervals(q) for q in (19, 23, 31)),
          "explicit restrictions in three prime planes.")
