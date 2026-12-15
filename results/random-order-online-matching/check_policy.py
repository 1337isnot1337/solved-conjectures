"""Small exact tests comparing all actions against cap priority.

Each conditional value is summed over hidden permutations and over all
equally likely future sample lists. No posterior formula is used.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


def check(pools, schedule):
    n = pools[-1]
    perm = tuple(permutations(range(n)))
    draws = []
    weights = []
    for index, size, replace in schedule:
        population = pools[index]
        samples = (combinations_with_replacement if replace else combinations)(
            range(population), size)
        expanded = []
        for seq in samples:
            ways = 1
            total = 0
            if replace:
                for count in Counter(seq).values():
                    ways *= comb(total + count, count)
                    total += count
            expanded.append((seq, ways))
        # Each sequence maps to an observed unordered multiset.
        draws.append([[(tuple(sorted(p[i] for i in seq)), w) for seq, w in expanded]
                      for p in perm])
        weights.append(sum(w for _, w in expanded))

    future = [1] * (len(schedule) + 1)
    for t in reversed(range(len(schedule))):
        future[t] = future[t+1] * weights[t]
    decisions = 0
    strict = 0

    @lru_cache(None)
    def solve(t, posterior, free, caps):
        nonlocal decisions, strict
        if t == len(schedule) or not free:
            return 0
        groups = defaultdict(list)
        for p in posterior:
            for obs, count in draws[t][p]:
                groups[obs].append((p, count))
        result = 0
        for obs, updated in groups.items():
            ids = tuple(p for p, _ in updated)
            w = updated[0][1]
            if not all(v == w for _, v in updated):
                raise ValueError("nonuniform posterior")
            level = schedule[t][0]
            new = tuple(min(c, level) if x in obs else c for x, c in enumerate(caps))
            skip = solve(t+1, ids, free, new)
            actions = {}
            for x in set(obs).intersection(free):
                actions[x] = len(ids)*future[t+1] + solve(t+1, ids, free-{x}, new)
            best = max([skip, *actions.values()])
            if actions:
                high = max(new[x] for x in actions)
                if any(value != best for x, value in actions.items() if new[x] == high):
                    raise ArithmeticError((pools, schedule, obs, ids, free, caps, actions))
                decisions += 1
                strict += min(actions.values()) < best
            result += w*best
        return result

    solve(0, tuple(range(len(perm))), frozenset(range(n)), (len(pools)-1,)*n)
    solve.cache_clear()
    return decisions, strict


if __name__ == "__main__":
    totals = Counter()
    for pools in ((1, 2, 3), (1, 2, 4), (2, 3, 4), (1, 2, 3, 4)):
        largest = len(pools)-1
        options = [(0, 1, False), (largest-1, 2, True), (largest, 2, False),
                   (largest, pools[-1], False)]
        for schedule in product(options, repeat=3):
            count, strict = check(pools, schedule)
            totals.update(schedules=1, decisions=count, strict=strict)
    print(dict(totals))
