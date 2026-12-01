"""Check the interval construction for all chord choices on a labelled path."""

from itertools import combinations


def edge_set(cycle):
    return {tuple(sorted(pair)) for pair in zip(cycle, cycle[1:] + cycle[:1])}


def check_path(n, edges):
    frontier = 0
    reached = set()
    volume = 0
    theta_count = 0
    while frontier < n - 1:
        crossing = [(a, b) for a, b in edges if a <= frontier < b]
        left = min(a for a, b in crossing)
        right = max(b for a, b in crossing)
        interval = set(range(left, right + 1))
        volume += len(interval)
        induced = {edge for edge in edges if set(edge) <= interval}
        reached.update(induced)
        if right - left > 1:
            if (left, right) in edges:
                cycles = [list(range(left, right + 1))]
            else:
                b = min(a for a, d in crossing if d == right)
                c = max(d for a, d in crossing if a == left)
                assert left < b <= frontier < c < right
                cycles = [
                    list(range(left, c + 1)),
                    list(range(b, right + 1)),
                    list(range(left, b + 1)) + list(range(right, c - 1, -1)),
                ]
                theta_count += 1
            for cycle in cycles:
                assert len(cycle) == len(set(cycle)) >= 3
                assert edge_set(cycle) <= edges
            assert all(any(set(edge) <= set(c) for c in cycles) for edge in induced)
            if len(cycles) == 3:
                assert sum(map(len, cycles)) == 2 * (len(interval) + 1)
        frontier = right
    assert reached == edges
    assert volume <= max(0, 2 * n - 2)
    return theta_count


def main():
    graphs = theta_count = 0
    for n in range(1, 8):
        path = {(i, i + 1) for i in range(n - 1)}
        optional = sorted(set(combinations(range(n), 2)) - path)
        for mask in range(1 << len(optional)):
            edges = path | {edge for i, edge in enumerate(optional) if mask >> i & 1}
            theta_count += check_path(n, edges)
            graphs += 1
    assert theta_count
    print(f'Checked {graphs} path-supported graphs and {theta_count} theta intervals.')


if __name__ == '__main__':
    main()
