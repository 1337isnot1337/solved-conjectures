"""Small, exact checks for the three-grade argument. Run without -O."""
from itertools import combinations

from check import check_layers


def graphs(n):
    edges = [1 << i | 1 << j for i, j in combinations(range(n), 2)]
    for k in range(n + 1):
        for graph in combinations(edges, k):
            degrees = [sum(bool(e & (1 << i)) for e in graph) for i in range(n)]
            if max(degrees, default=0) <= 2:
                yield graph, degrees


def check_moves():
    # Enumerate G[C] and U on up to four vertices each. Assign successive
    # labels to edges of G[C]. All other labellings follow by permuting B.
    count = 0
    for c in range(5):
        for graph, degrees in graphs(c):
            for b in range(len(graph), 5):
                moves = []
                for i, d in enumerate(degrees):
                    if d == 2:
                        mask = sum(1 << j for j, e in enumerate(graph) if e & (1 << i))
                        moves.append((mask, 1 << i))
                for j in range(len(graph), b):
                    moves.extend([(1 << j, 0)] * 2)
                q = 2*b - c + degrees.count(0)
                assert q == len(moves)
                options = {(0, 0)}
                for drop, take in moves:
                    options |= {(x | drop, y | take) for x, y in options if not x & drop}
                for x, y in options:
                    assert all(y & e for j, e in enumerate(graph) if x & (1 << j))
                for forbidden, _ in graphs(b):
                    best = max(x.bit_count() - y.bit_count() for x, y in options
                               if all(x & e != e for e in forbidden))
                    assert 3 * best >= q - len(forbidden)
                    count += 1
    print(count, "pairs of graphs passed the exchange bound")


if __name__ == "__main__":
    check_moves()
    for width, length in ((10, 12), (14, 13), (22, 10)):
        check_layers(width, length, 1)
