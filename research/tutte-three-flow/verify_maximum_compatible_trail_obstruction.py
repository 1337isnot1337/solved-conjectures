"""Replay the reduced-word balls and the marked-edge repair using exact matrices."""

from itertools import product


IDENTITY = (1, 0, 0, 1)
SHIFTS = (0, 4, 8, 12)


def multiply(A, B, modulus):
    a, b, c, d = A
    x, y, z, w = B
    return ((a*x + b*z) % modulus, (a*y + b*w) % modulus,
            (c*x + d*z) % modulus, (c*y + d*w) % modulus)


def generators(modulus):
    result = []
    for k in SHIFTS:
        A = tuple(x % modulus for x in (k, -k*k-k-1, 1, -k-1))
        inverse = multiply(A, A, modulus)
        assert multiply(A, inverse, modulus) == IDENTITY
        result.append((A, inverse))
    return result


def word_ball(modulus, radius):
    palette = generators(modulus)
    seen = {IDENTITY}
    front = [(IDENTITY, None)]
    for length in range(1, radius + 1):
        following = []
        for old, last in front:
            for letter, signs in enumerate(palette):
                if last == letter:
                    continue
                for generator in signs:
                    new = multiply(old, generator, modulus)
                    assert new not in seen, (length, modulus)
                    seen.add(new)
                    following.append((new, letter))
        assert len(following) == 8 * 6**(length-1)
        front = following
    return seen


def directed_cycle(modulus):
    palette = generators(modulus)
    a, b = (palette[i][0] for i in (0, 2))
    word = multiply(a, b, modulus)
    site = IDENTITY
    route = []
    while True:
        route.extend([(site, 0), (multiply(site, a, modulus), 2)])
        site = multiply(site, word, modulus)
        if site == IDENTITY:
            break
    assert len({site for site, _ in route}) == len(route)
    for (u, label), (v, _) in zip(route, route[1:] + route[:1]):
        assert multiply(u, palette[label][0], modulus) == v
    return route


def verify_lift(route, marked):
    balances = []
    for index, (site, outgoing) in enumerate(route):
        incoming = route[index-1][1]
        assert {outgoing, incoming} == {0, 2}
        totals = [0, 0]
        for label, is_out in product(range(4), (True, False)):
            if site in marked:
                bank = int(label >= 2)
            else:
                bank = int(not is_out)
            flipped = label == (outgoing if is_out else incoming)
            signed = 1 if is_out else -1
            totals[bank] += -signed if flipped else signed
        m = -totals[0] % 3
        assert m and not (totals[1] - m) % 3
        balances.append(m)
    return len(balances)


def permutation_ball(order, radius):
    front = {()}
    states = {()}
    for _ in range(radius):
        front = {word + ((i, e),) for word in front for i in range(4)
                 if not word or i != word[-1][0] for e in range(1, order)}
        states.update(front)

    def step(word, i):
        if word and word[-1][0] == i:
            e = (word[-1][1] + 1) % order
            return word[:-1] + (((i, e),) if e else ())
        return word + ((i, 1),) if len(word) < radius else word

    for word in states:
        for i in range(4):
            vertex = word
            for _ in range(order):
                vertex = step(vertex, i)
                assert vertex in states
            assert vertex == word
        vertex = ()
        for i, e in word:
            for _ in range(e):
                vertex = step(vertex, i)
        assert vertex == word
    return len(states)


def verify_component_merges(classes):
    def mate(site):
        return site[::-1]

    # Each class begins as its own balanced auxiliary component. Each
    # unordered pair has two modes, of degrees 1/3, 2/2, or 3/1.
    ordinary = []
    for a in range(classes):
        local = [(a, b) for b in range(classes) if b != a]
        for level in (1, 2, 3):
            active = []
            for _, b in local:
                gap = (b-a) % classes
                degree = 3 if gap <= 2 else 1 if gap >= classes-2 else 2
                if degree >= level:
                    active.append((a, b))
            assert len(active) >= 2
            for u, w in zip(active, active[1:] + active[:1]):
                ordinary.append((u, mate(w)))

    previous = set()
    old_count = classes + 1
    while True:
        adj = {}
        degrees = {}
        for u, v in ordinary:
            w = mate(v)
            adj.setdefault(u, set()).add(w)
            adj.setdefault(w, set()).add(u)
            degrees[u] = degrees.get(u, 0) + 1
        assert all(degrees.get(u, 0) + degrees.get(mate(u), 0) == 4 for u in adj)
        good = {tuple(sorted(u)) for u in adj if degrees[u] != 2}
        assert previous <= good
        previous = good
        components = {}
        for u in adj:
            if u in components:
                continue
            frontier = [u]
            components[u] = u
            while frontier:
                for w in adj[frontier.pop()]:
                    if w not in components:
                        components[w] = u
                        frontier.append(w)
        count = len(set(components.values()))
        assert count < old_count
        old_count = count
        if count == 1:
            break
        target = next(label for u, label in components.items()
                      if mate(u) in components and components[mate(u)] != label)
        ordinary = [(v, u) if components[u] == target else (u, v) for u, v in ordinary]

    # Replay one compatible directed tour edge by edge.
    outgoing = {}
    for eid, (u, v) in enumerate(ordinary):
        outgoing.setdefault(u, []).append((mate(v), eid))
    start = ordinary[0][0]
    stack = [(start, None)]
    tour = []
    while stack:
        u, _ = stack[-1]
        if outgoing.get(u):
            stack.append(outgoing[u].pop())
        else:
            _, eid = stack.pop()
            if eid is not None:
                tour.append(eid)
    tour.reverse()
    assert len(tour) == len(set(tour)) == len(ordinary)
    for i, eid in enumerate(tour):
        assert mate(ordinary[eid][1]) == ordinary[tour[(i+1) % len(tour)]][0]
    return len(tour), len(good)


def main():
    for classes in (9, 12, 17):
        length, good = verify_component_merges(classes)
        print(f"{classes} components merged to one {length}-edge compatible tour, {good} lifted pairs")
    for order in (4, 5, 6):
        size = permutation_ball(order, 3)
        print(f"order-{order} permutation model: checked all {size} words through 3 syllables")
    for modulus in (2003, 200**10+1):
        size = len(word_ball(modulus, 5))
        print(f"mod {modulus}: {size} distinct reduced words through radius 5")
    modulus = 2003
    route = directed_cycle(modulus)
    neighbors = word_ball(modulus, 2)
    marked = set()
    blocked = set()
    for site, _ in route:
        if site not in blocked:
            marked.add(site)
            blocked.update(multiply(site, relative, modulus) for relative in neighbors)
    assert len(marked) >= 3
    assert len(route) > 10
    count = verify_lift(route, marked)
    print(f"{count}-edge simple directed cycle; checked {len(marked)} marked "
          f"pairs and all {count} pairs on its reversal")


if __name__ == "__main__":
    main()
