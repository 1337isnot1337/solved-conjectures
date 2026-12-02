from itertools import combinations
from check_exceptional_lines import projective_lines


def take_first(mask, count):
    chosen = 0
    for _ in range(count):
        bit = mask & -mask
        assert bit
        chosen |= bit
        mask ^= bit
    return chosen


def witness(mask, lines):
    return min(
        (v for line in lines if (v := (mask & line).bit_count()) >= 2), default=0
    )


def verify(q, retained_sets):
    lines = projective_lines(q)
    full = (1 << len(lines)) - 1
    count = gaps = steps = 0
    for s in retained_sets:
        n = s.bit_count()
        if n < q + 2:
            continue
        hlines = [line for line in lines if (s & line).bit_count() <= 1]
        holes = full ^ s
        remaining = [0]
        for line in reversed(hlines):
            remaining.append(remaining[-1] | line)
        remaining.reverse()
        reserve = holes & ~remaining[0]
        base_min = min(witness(s, lines), q + 2 - len(hlines))
        prev = n - 1
        for j, closed in enumerate(remaining):
            base = s | (holes & remaining[0] & ~closed)
            a = base.bit_count()
            assert witness(base, lines) >= base_min
            assert all((line & base) == (line & s) for line in hlines[j:])
            for size in range(a, a + reserve.bit_count() + 1):
                ss = base | take_first(reserve, size - a)
                assert ss.bit_count() == size and witness(ss, lines) >= base_min
                count += 1
            if prev + 1 < a:
                gap = a - prev - 1
                assert gap <= q - reserve.bit_count()
                if a > (gap - 1) + (gap - 1) * (gap - 2) // 2 * (q + 1):
                    deletions = 0
                    for _ in range(gap):
                        forbidden = deletions
                        for line in lines:
                            if (line & deletions).bit_count() >= 2:
                                forbidden |= line
                        free = base & ~forbidden
                        assert free
                        deletions |= free & -free
                    for k in range(1, gap + 1):
                        ss = base ^ take_first(deletions, k)
                        assert (
                            ss.bit_count() == a - k
                            and witness(ss, lines) >= base_min - 2
                        )
                        gaps += 1
            prev = a + reserve.bit_count()
            steps += 1
        assert prev == len(lines)
    return count, gaps, steps


for q in (2, 3, 5, 7, 11):
    lines = projective_lines(q)
    full = (1 << len(lines)) - 1
    if q <= 3:
        sets = range(full + 1)
    else:
        from random import Random

        rng = Random(q)
        sets = []
        for _ in range(220):
            used = rng.sample(lines, rng.randint(1, min(6, q - 1)))
            s = full
            for line in used:
                s &= ~line
            for line in used:
                if rng.randrange(2):
                    s |= 1 << rng.choice(
                        [i for i in range(len(lines)) if line >> i & 1]
                    )
            for i in rng.sample(range(len(lines)), rng.randint(0, q)):
                s &= ~(1 << i)
            sets.append(s)
    print(q, verify(q, sets))
