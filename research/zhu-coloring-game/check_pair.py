"""Exhaustive game trees for the prescribed first edge and the ordinary game."""

from functools import cache

# x = 8, y = 9. Each undirected edge appears once.
EDGES = (
    (0, 4), (0, 5), (1, 4), (1, 5), (2, 5),
    (6, 0), (6, 1), (6, 3), (6, 4), (6, 5), (6, 8), (6, 9),
    (7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5),
    (3, 8), (8, 9),
)
N = 10
BLANK = -1
NEIGHBORS = [set() for _ in range(N)]
for i, j in EDGES:
    NEIGHBORS[i].add(j)
    NEIGHBORS[j].add(i)


def play(position, vertex, color):
    return position[:vertex] + (color,) + position[vertex + 1:]


def check(k):
    palette = set(range(k))

    def moves(position):
        by_vertex = {}
        for v, c in enumerate(position):
            if c == BLANK:
                available = palette.difference(position[w] for w in NEIGHBORS[v])
                if not available:
                    return None
                by_vertex[v] = available
        return [(v, c) for v, colors in by_vertex.items() for c in sorted(colors)]

    @cache
    def wins(position, alice):
        legal = moves(position)
        if legal is None:
            return False
        if not legal:
            return True
        children = (wins(play(position, v, c), not alice) for v, c in legal)
        return any(children) if alice else all(children)

    first = (BLANK,) * N
    # The two adjacent vertices receive distinct colors. Renaming gives 0, 1.
    pair = play(play(first, 8, 0), 9, 1)
    replies = moves(pair)
    winning = [(v, c) for v, c in replies if wins(play(pair, v, c), False)]
    print(f"{k} colors, {len(replies)} moves after the pair, Alice wins with {winning}")
    expected = {3: (21, [(7, 2)]), 4: (29, [])}
    if (len(replies), winning) != expected[k]:
        raise AssertionError("Unexpected result after the prescribed pair")

    # In the ordinary game, rename Alice's opening color to 0.
    openings = [v for v in range(N) if wins(play(first, v, 0), False)]
    print(f"{k} colors, winning unrestricted opening vertices {openings}")
    if openings:
        raise AssertionError("Unexpected unrestricted win")
    wins.cache_clear()


if __name__ == "__main__":
    check(3)
    check(4)
