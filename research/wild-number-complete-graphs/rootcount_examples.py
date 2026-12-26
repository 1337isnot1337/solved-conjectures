"""An application of the fourteen-colour deletion test. See rootcount.md."""
from itertools import combinations

from anchor import EDGES, cuts, examples

POINTS = range(16)
SIXES = list(combinations(POINTS, 6))
SWITCHES = [(1, 4), (2, 7), (3, 8), (5, 10)]


def switch(colours, a, b):
    """Interchange the two colours on their alternating cycle through 0."""
    component = {0}
    while True:
        old = component.copy()
        for edge, colour in colours.items():
            if colour in (a, b) and component.intersection(edge):
                component.update(edge)
        if component == old:
            break
    for edge, colour in colours.items():
        if colour in (a, b) and edge[0] in component:
            assert edge[1] in component
            colours[edge] = b if colour == a else a
    return sorted(component)


def palette(colours, vertices):
    return len({colours[edge] for edge in combinations(vertices, 2)})


def main():
    colours = dict(zip(EDGES, dict(examples())["cyclic"], strict=True))
    assert max(palette(colours, s) for s in SIXES) == 13
    for a, b in SWITCHES:
        print(a, b, switch(colours, a, b))
    cuts([colours[edge] for edge in EDGES])  # checks the one-factorization
    assert max(palette(colours, s) for s in SIXES) == 14
    bases = [s for s in SIXES if palette(colours, s) == 14]
    fours = {q for s in bases for q in combinations(s, 4)}

    def covered(s):
        return any(q in fours for q in combinations(s, 4))

    assert len(bases) == 92 and len(fours) == 947
    assert all(covered(s) for s in combinations(POINTS, 7))
    assert not covered((1, 3, 6, 8, 9, 11))
    print(len(bases), "bases,", len(fours), "four-sets, at least 10 winning deletions")


if __name__ == "__main__":
    main()
