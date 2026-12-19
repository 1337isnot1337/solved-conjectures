"""Exhaust small directed templates, loops included, with arbitrary integer weights."""

from itertools import product


def check(k, rounds):
    # Each cell in a block is an independent set of twins of size m[i].
    # Maximum-weight selections can take whole cells.
    masks = range(1 << k)
    tests = 0
    tight = 0
    for out in product(masks, repeat=k):
        targets = [0] * len(masks)
        for source in masks:
            for i in range(k):
                if source >> i & 1:
                    targets[source] |= out[i]
        for weights in product(range(3), repeat=k):
            if not any(weights):
                continue
            value = [sum(w for i, w in enumerate(weights) if s >> i & 1)
                     for s in masks]
            total = sum(weights)
            alpha = max(value[s] for s in masks if not s & targets[s])
            # Dynamic program with state the labels blocked by all previous rows.
            dp = [0] * len(masks)
            for r in range(1, rounds + 1):
                dp = [max(value[s] + dp[b | targets[s]] for s in masks if not b & s)
                      for b in masks]
                bound = total + (r - 1) * alpha
                assert dp[0] <= bound, (out, weights, r, dp[0], bound)
                if r > 1 and alpha < total:
                    tests += 1
                    tight += dp[0] == bound
    print(f"{k} labels, {rounds} rounds, {tests} nontrivial tests, {tight} equalities")


if __name__ == "__main__":
    for k in (1, 2, 3):
        check(k, 6)
