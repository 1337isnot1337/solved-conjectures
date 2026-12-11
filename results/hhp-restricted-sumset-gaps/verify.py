"""Finite checks for the denomination and block estimates, using integer arithmetic."""


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def denominations(h):
    powers = [1] + [2 ** (2 ** (i - 1) + i) for i in range(1, h - 3)]
    p = powers[-1]
    coins = [p]
    for left, right in zip(powers, powers[1:]):
        coins.extend(range(p // right, p // left, p // right))
    require(len(set(coins)) == len(coins), f"duplicate denomination at {h=}")
    return p, sorted(coins)


def check_costs(h, p, coins):
    costs = [0]
    for t in range(1, 4 * p):
        costs.append(1 + min(costs[t - c] for c in coins if c <= t))
    require(max(costs) == costs[-1] == h - 1, f"minimum costs at {h=}")


def check_block(h, p, coins):
    # Include zero. A bit at i denotes an attainable sum i.
    x = h
    values = [0]
    block = list(range(x, x + x * x)) + [x + x * x * c for c in coins]
    values.extend(block)
    stop = 4 * p * x * x + h * x
    ordinary = 1
    for _ in range(h - 1):
        added = 0
        for a in values:
            added |= ordinary << a
        ordinary = added
    first = (4 * p - 1) * x * x + (h - 1) * x + 1
    width = 4 * p * x * x - first
    require(ordinary >> first & ((1 << width) - 1) == 0, f"ordinary hole at {h=}")
    added = 0
    for a in values:
        added |= ordinary << a
    require(added >> x & ((1 << (stop - x)) - 1) == (1 << (stop - x)) - 1,
            f"ordinary coverage at {h=}")
    # Exact maximum over subsets of at most p/2 elements below the next scale.
    top = sum(sorted(values, reverse=True)[:p // 2])
    ceiling = p // 2 * x + (sum(coins) + p // 2) * x * x
    require(top <= ceiling < stop, f"distinct bound at {h=}")


def main():
    for h, expected in enumerate([10, 46, 396, 13168], start=5):
        p, coins = denominations(h)
        require(sum(coins) == expected and 2 * expected < 7 * p, f"weight at {h=}")
        check_costs(h, p, coins)
        if h <= 7:
            check_block(h, p, coins)
        print(f"h={h} P={p} S={sum(coins)} targets={4*p} max_cost={h-1}")
    print("Passed all denomination checks (5–8) and first-block checks (5–7).")


if __name__ == "__main__":
    main()
