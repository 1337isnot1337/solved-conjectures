"""Compare pendant-shore transfers with direct physical ternary gate enumeration."""

from itertools import combinations_with_replacement, product


def physical_demands(order, edges):
    responses = set()
    for values in product((1, 2), repeat=len(edges)):
        divergence = [0] * order
        for (tail, head), value in zip(edges, values):
            divergence[tail] += value
            divergence[head] -= value
        responses.add(tuple(value % 3 for value in divergence))
    return responses


TRIANGLE = physical_demands(3, ((0, 1), (1, 2), (2, 0)))
DIAMOND = physical_demands(4, ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3)))
WORDS = {word for word in product((1, 2), repeat=4)
         if (word[0] + word[1] - word[2] - word[3]) % 3 == 0}


def topologies(diamonds):
    # First arc is the exterior bridge, then three from the triangle and
    # two from each diamond. Identical outgoing permutations are omitted.
    targets = tuple(range(1, diamonds + 3))
    capacities = {v: 2 for v in targets}
    sizes = (1, 3) + (2,) * diamonds

    def complete(group, heads):
        if group == len(sizes):
            yield heads
            return
        for row in combinations_with_replacement(targets, sizes[group]):
            if any(row.count(v) > capacities[v] for v in set(row)):
                continue
            for v in row:
                capacities[v] -= 1
            yield from complete(group + 1, heads + row)
            for v in row:
                capacities[v] += 1

    yield from complete(0, ())


def check(diamonds, heads):
    sites = range(diamonds + 3)
    sinks = (diamonds + 1, diamonds + 2)
    tails = (-1, 0, 0, 0) + tuple(v for v in range(1, diamonds + 1)
                                    for _ in range(2))
    incoming = [[i for i, h in enumerate(heads) if h == v] for v in sites]
    outgoing = [[i for i, t in enumerate(tails) if t == v] for v in sites]
    connected = {0}
    for _ in sites:
        for t, h in zip(tails[1:], heads[1:]):
            if t in connected or h in connected:
                connected.update((t, h))
    if len(connected) != len(sites):
        return None

    reached = {heads[0]}
    for _ in sites:
        reached.update(h for t, h in zip(tails[1:], heads[1:]) if t in reached)
    count = len(reached.intersection(sinks))
    entering = sum(t not in reached and h in reached
                   for t, h in zip(tails[1:], heads[1:]))
    assert 0 not in reached and count >= 1 and entering == 2 * count - 1
    if count == 1:
        outside = set(sites) - reached
        boundary = sum((t in outside) != (h in outside)
                       for t, h in zip(tails, heads))
        assert boundary == 1 and len(outside.intersection(sinks)) == 1

    responses = set()
    for values in product(range(3), repeat=len(heads)):
        if values[1:4] not in TRIANGLE:
            continue
        for site in range(1, diamonds + 1):
            demands = tuple(values[i] for i in incoming[site]) + tuple(
                -values[i] % 3 for i in outgoing[site])
            if demands not in DIAMOND:
                break
        else:
            output = tuple(sum(values[i] for i in incoming[v]) % 3 for v in sinks)
            for left, right in product((1, 2), repeat=2):
                word = (left, right) + output
                if (left + right) % 3 == values[0] and word in WORDS:
                    responses.add(word)
    assert {word for word in WORDS if word[0] != word[1]} <= responses
    if count == 2:
        assert responses == WORDS
    return count


if __name__ == "__main__":
    counts = {1: 0, 2: 0}
    for diamonds in range(3):
        for heads in topologies(diamonds):
            result = check(diamonds, heads)
            if result is not None:
                counts[result] += 1
    assert all(counts.values()) and len(WORDS) == 6
    print(f"{len(TRIANGLE)} triangle and {len(DIAMOND)} diamond responses "
          "enumerated on their physical edges")
    print(f"{counts[2]} connected shores reached both sinks and realized all six words")
    print(f"{counts[1]} connected shores had a one-terminal side of physical width at most three")
