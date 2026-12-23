"""Exhaustive checks for the shorter misere cutoff. Python 3.10+."""
from itertools import combinations

from check_twin_leaf_periodicity import build, direct


def cores(n):
    """All labelled simple graphs, with masks for their closed neighbourhoods."""
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        rows = [1 << i for i in range(n)]
        for j, (x, y) in enumerate(pairs):
            if mask >> j & 1:
                rows[x] |= 1 << y
                rows[y] |= 1 << x
        yield rows


def check():
    graphs = comparisons = minimax = 0
    for n in range(1, 6):
        for rows in cores(n):
            graphs += 1
            for v in range(n):
                game = build(rows, v)
                # Compare with the full game on individually labelled leaves.
                if n <= 4:
                    for k in range(7):
                        actual = direct(rows, v, k)
                        for u in range(1 << n):
                            assert actual(u)[1] == game(u, k)[1]
                            minimax += 1
                for u in range(1 << n):
                    cutoff = max(1, u.bit_count())
                    for k in range(1, n+4):
                        same = game(u, k)[1] == game(u, k+2)[1]
                        assert same or k < cutoff
                        comparisons += 1
                game.cache_clear()
    assert (graphs, comparisons, minimax) == (1099, 1340632, 30142)
    print(graphs, "cores,", comparisons, "period comparisons,", minimax, "minimax checks")

    # Add leaves at an end of the six-vertex path. The first player loses with
    # two leaves and wins with four, even though the leaf counts have equal parity.
    path = [sum(1 << j for j in range(6) if abs(i-j) <= 1) for i in range(6)]
    game = build(path, 0)
    for k, expected in [(2, False), (4, True)]:
        assert direct(path, 0, k)(63)[1] == game(63, k)[1] == expected
    print("Six-vertex path with two and four leaves checked directly")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    check()
