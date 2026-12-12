"""Reconstruct five-flows for every wire and tripod boundary on two six-poles."""

from itertools import combinations, permutations, product


def matching(vertices, edges, socket_owners, used):
    """Return the chosen internal edges with these exact sockets used."""
    excluded = {socket_owners[i] for i in used}
    assert len(excluded) == len(used)
    left = {v for v in vertices - excluded if v[0] == 0}
    right = {v for v in vertices - excluded if v[0] == 1}
    if len(left) != len(right):
        return None
    neighbors = {v: [w for u, w in edges if u == v and w in right] for v in left}
    seen_from = {}

    def augment(u, seen):
        for w in neighbors[u]:
            if w not in seen:
                seen.add(w)
                if w not in seen_from or augment(seen_from[w], seen):
                    seen_from[w] = u
                    return True
        return False

    if not all(augment(u, set()) for u in left):
        return None
    return {(u, w) for w, u in seen_from.items()}


def fragment(full, removed):
    vertices = {v for edge in full for v in edge} - removed
    inside = [(v, w) for v, w in full if v in vertices and w in vertices]
    owners = [v if v in vertices else w for v, w in full if (v in vertices) != (w in vertices)]
    return vertices, inside, owners


def check_currents(vertices, currents, owners, word):
    divergence = dict.fromkeys(vertices, 0)
    for (v, w), current in currents.items():
        assert current % 5
        divergence[v] += current
        divergence[w] -= current
    for v, current in zip(owners, word, strict=True):
        assert current % 5
        divergence[v] += current
    assert all(value % 5 == 0 for value in divergence.values())


def load_layers(loads):
    twice = [i for i, z in enumerate(loads) if z == 2]
    once = [i for i, z in enumerate(loads) if z == 1]
    assert len(once) % 2 == 0
    return [twice + once[:len(once) // 2], twice + once[len(once) // 2:]]


def currents_from_layers(vertices, edges, owners, layers):
    first, second = [matching(vertices, edges, owners, used) for used in layers]
    assert first is not None and second is not None
    return {edge: 3 - 2 * ((edge in first) + (edge in second)) for edge in edges}


def check_balanced(full):
    removed = {(0, 0), (1, 0), (0, 22), (1, 3)}
    vertices, edges, owners = fragment(full, removed)
    assert len(owners) == len(set(owners)) == 6
    left = [i for i, v in enumerate(owners) if v[0] == 0]
    right = [i for i, v in enumerate(owners) if v[0] == 1]
    assert len(left) == len(right) == 3
    for encoded in combinations(range(6), 3):
        used = [i for i in range(6) if (i in encoded) == (i in left)]
        assert matching(vertices, edges, owners, used) is not None
    for order in permutations(right):
        pairs = list(zip(left, order))
        for levels in product(range(1, 5), repeat=3):
            scale = next(k for k in range(1, 5)
                         if all(k * value % 5 != 2 for value in levels))
            layers = [set(), set()]
            word = [0] * 6
            for pair, level in zip(pairs, levels):
                z = {3: 0, 1: 1, 4: 2}[scale * level % 5]
                for i in pair:
                    word[i] = level if owners[i][0] == 0 else -level
                for layer in layers[:z]:
                    layer.update(pair)
            scaled = currents_from_layers(vertices, edges, owners, layers)
            currents = {edge: current * pow(scale, -1, 5) for edge, current in scaled.items()}
            check_currents(vertices, currents, owners, word)
    print("All 384 combinations of wire pairings and flows lift on the balanced six-pole")


def check_one_color(full):
    vertices, edges, owners = fragment(full, {(1, 0), (1, 10)})
    assert len(owners) == len(set(owners)) == 6 and all(v[0] == 0 for v in owners)
    for chosen in combinations(range(6), 2):
        assert matching(vertices, edges, owners, chosen) is not None
    words = set()
    for x, y in product(range(1, 5), repeat=2):
        words.update(permutations((x, x, 3*x % 5, y, y, 3*y % 5)))
    tripod_words = words.copy()
    conserved = {w for w in product(range(1, 5), repeat=6) if sum(w) % 5 == 0}
    excepted = {w for w in conserved if len(set(w)) == 2 and w.count(w[0]) == 3}
    words = conserved - excepted
    assert len(tripod_words) == 660 and len(words) == 780 and len(excepted) == 40
    assert tripod_words <= words
    sign_changes = 0
    for word in words:
        for scale in range(1, 5):
            scaled = [value * scale % 5 for value in word]
            if 2 not in scaled:
                loads = [{3: 0, 1: 1, 4: 2}[value] for value in scaled]
                if sum(loads) == 4:
                    currents = currents_from_layers(vertices, edges, owners, load_layers(loads))
                    break
            if sorted(scaled) not in ([1, 1, 2, 3, 4, 4], [1, 1, 1, 1, 2, 4]):
                continue
            center = owners[scaled.index(2)]
            neighbors = [w for v, w in edges if v == center]
            kept = vertices - {center, *neighbors}
            inside = [(v, w) for v, w in edges if v in kept and w in kept]
            old = [i for i, owner in enumerate(owners) if owner != center]
            new = [(v, w) for v, w in edges if v in kept and w in neighbors]
            ports = [owners[i] for i in old] + [v for v, _ in new]
            loads = [{3: 0, 1: 1, 4: 2}[scaled[i]] for i in old] + [0] * len(new)
            currents = currents_from_layers(kept, inside, ports, load_layers(loads))
            currents.update(dict.fromkeys(new, 3))
            currents.update({(center, w): -1 for w in neighbors})
            sign_changes += 1
            break
        else:
            raise AssertionError("No reconstruction")
        assert set(currents) == set(edges)
        original = {e: x * pow(scale, -1, 5) for e, x in currents.items()}
        check_currents(vertices, original, owners, word)
    assert sign_changes > 0
    print(f"All {len(words)} ordered supported words lift; {sign_changes} use the sign change")


if __name__ == "__main__":
    graph = [((0, i), (1, (i + step) % 23)) for i in range(23) for step in (0, 1, 4)]
    check_balanced(graph)
    check_one_color(graph)
