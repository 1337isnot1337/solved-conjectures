"""Finite audit for the near-saturation defect interval. Written proof is separate."""
from itertools import permutations


def runs(a):
    return bool(a) + sum(v-u != 2 for u, v in zip(a, a[1:]))


def patterns(last, floor=1, chosen=()):
    yield chosen
    for i in range(floor, last+1):
        if chosen and i-chosen[-1] == 3:
            continue
        yield from patterns(last, i+2, (*chosen, i))


def realizable_gains(a):
    out = {0}
    groups = []
    for i in a:
        if not groups or i != groups[-1][-1]+2:
            groups.append([])
        groups[-1].append(i)
    for group in groups:
        out = {x+y for x in out for y in range(0, 2*len(group), 2)}
    return out


def check_patterns():
    count = end_cases = 0
    for k in range(1, 16):
        last = 2*k-1
        for a in patterns(last):
            m, r = len(a), runs(a)
            c = k-m
            assert m+r <= k+1
            assert 2*(m-r) >= max(0, 2*k-2-4*c)
            marks = []
            if 1 not in a and 3 in a:
                assert a[0] == 3
                marks.append(3)
            if last not in a and last-2 in a:
                assert a[-1] == last-2
                marks.append(last-2)
            for mask in range(1 << len(marks)):
                remove = {p for i,p in enumerate(marks) if mask >> i & 1}
                b = tuple(p for p in a if p not in remove)
                gain = 2*(len(b)-runs(b))
                assert gain >= max(0,2*(m-r)-2*len(remove))
                if k <= 8:
                    assert realizable_gains(b) == set(range(0,gain+1,2))
                if k == 4 and m >= 3:
                    assert gain >= 2
                    end_cases += 1
            count += 1
    return count, end_cases


def check_uniform():
    for u in range(3):
        for v in range(3):
            omitted = (u,v)
            for size in (2,3):
                assert any(
                    omitted not in {(ls[i],rs[i]) for i in range(size)}
                            | {(ls[(i+1)%size],rs[i]) for i in range(size)}
                    for ls in permutations(range(3),size)
                    for rs in permutations(range(3),size)
                )
    for w in range(17, 10000, 2):
        d = (w-17)//8
        gain = w-9-4*d
        assert gain > 0 and gain % 2 == 0
        assert 4*w+4*gain >= 6*w-2 and 6*w+6*gain >= 8*w
        assert (1 << (4*w-1).bit_length()) <= 8*w


if __name__ == "__main__":
    patterns_checked, small_end_cases = check_patterns()
    check_uniform()
    print(f"Checked {patterns_checked} start sets and {small_end_cases} length-11 end cases, "
          "nine omitted branch cells, and the stated uniform interval threshold.")
