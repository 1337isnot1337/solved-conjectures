"""Check the four-state proof and reconstruct actual socket currents on a cubic graph."""

from collections import deque
from itertools import product
from random import Random


STATES = (1, 2, 3, 4)


def transfer(rows, h):
    return tuple(frozenset((u + delta) % 5 for u in row for delta in (-h, h)) - {0}
                 for row in rows)


def check_words():
    bad = []
    for word in product((1, 2), repeat=13):
        rows = tuple(frozenset({x}) for x in STATES)
        for h in word:
            rows = transfer(rows, h)
        if all(len(row) == 4 for row in rows):
            continue
        equal = [i for i in range(12) if word[i] == word[i+1]]
        assert not equal or equal == list(range(equal[0], equal[-1] + 1))
        bad.append(word)
    assert len(bad) == 158
    counts = [sum(word[i] == word[j] for word in bad)
              for i in range(3) for j in range(i+10, 13)]
    assert max(counts) == 84
    for word in product((1, 2), repeat=10):
        if len(set(word)) == 1 or all(a != b for a, b in zip(word, word[1:])):
            continue
        rows = tuple(frozenset({x}) for x in STATES)
        for h in word:
            rows = transfer(rows, h)
        for sign in (1, -1):
            assert any((sign * x) % 5 in reached for x, reached in zip(STATES, rows))
    # Exhaust the prescribed sockets on short gaps, including a single factor edge.
    for length in range(4):
        for word in product((1, 2), repeat=length):
            rows = tuple(frozenset({x}) for x in STATES)
            for h in word:
                rows = transfer(rows, h)
            for left, right, sign in product(STATES, STATES, (-1, 1)):
                assert any(u != left and (sign * v) % 5 != right
                           for u, row in zip(STATES, rows) for v in row)
    return len(bad), max(counts)


def cayley_fixture():
    """Use two explicit projective matrices over F31 to obtain the factor and matching."""
    def multiply(x, y):
        a, b, c, d = x
        u, v, w, z = y
        entries = tuple(t % 31 for t in (a*u+b*w, a*v+b*z, c*u+d*w, c*v+d*z))
        return min(entries, tuple(-t % 31 for t in entries))

    identity = (1, 0, 0, 1)
    forward = (3, 19, 21, 30)
    backward = (1, 19, 21, 28)
    matching = (0, 1, 30, 0)
    generators = (forward, backward, matching)
    assert multiply(forward, backward) == multiply(matching, matching) == identity
    # Vertex transitivity makes a radius-five collision test at the identity sufficient.
    seen = {identity}
    layer = [(identity, -1)]
    for _ in range(5):
        following = []
        for x, forbidden in layer:
            for j, generator in enumerate(generators):
                if j == forbidden:
                    continue
                y = multiply(x, generator)
                assert y not in seen
                seen.add(y)
                following.append((y, (1, 0, 2)[j]))
        layer = following

    index = {identity: 0}
    queue = deque([identity])
    step, mate = [], []
    while queue:
        x = queue.popleft()
        for permutation, generator in ((step, forward), (mate, matching)):
            y = multiply(x, generator)
            if y not in index:
                index[y] = len(index)
                queue.append(y)
            permutation.append(index[y])

    rings, position = [], {}
    for start in range(len(step)):
        if start in position:
            continue
        ring = []
        v = start
        while v not in position:
            position[v] = (len(rings), len(ring))
            ring.append(v)
            v = step[v]
        assert v == start and len(ring) == 31
        rings.append(ring)
    assert all(mate[mate[v]] == v != mate[v] for v in range(len(mate)))
    return rings, position, mate


def choose_marks(rings, position, mate):
    excluded, marked = set(), set()
    for v, w in enumerate(mate):
        if v > w or v in excluded or w in excluded:
            continue
        marked.update((v, w))
        for u in (v, w):
            i, j = position[u]
            ring = rings[i]
            excluded.update(ring[(j+t) % len(ring)] for t in range(-13, 14))
    return marked


def cycle_rank(rings, position, mate, marked):
    parent = list(range(len(rings)))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    for v in marked:
        i, j = root(position[v][0]), root(position[mate[v]][0])
        if i != j:
            parent[i] = j
    return len(marked) // 2 + len({root(i) for i in range(len(rings))})


def windows(rings, marked):
    tests = []
    for ring in rings:
        n = len(ring)
        marks = [j for j, v in enumerate(ring) if v in marked]
        if len(marks) <= 1:
            first = marks[0] + 1 if marks else 0
            tests.append([ring[(first+i) % n] for i in range(10)])
        else:
            for j, k in zip(marks, marks[1:] + [marks[0]+n]):
                if k-j >= 14:
                    tests.append([ring[(j+i) % n] for i in range(1, 14)])
    return tests


def admissible(word):
    if len(word) == 10:
        return len(set(word)) > 1 and any(a == b for a, b in zip(word, word[1:]))
    rows = tuple(frozenset({x}) for x in STATES)
    for h in word:
        rows = transfer(rows, h)
        if all(len(row) == 4 for row in rows):
            return True
    return False


def reconstruct(ring, allowed, edge_sign):
    for initial in STATES:
        reachable = {initial}
        parents = []
        for v in ring:
            pred = {}
            for u in reachable:
                for m in allowed[v]:
                    outgoing = (u - m) % 5
                    if outgoing:
                        pred[edge_sign[v] * outgoing % 5] = (u, m, outgoing)
            parents.append(pred)
            reachable = pred.keys()
            if not reachable:
                break
        if initial not in reachable:
            continue
        state = initial
        sockets = {}
        for v, pred in zip(reversed(ring), reversed(parents)):
            state, m, outgoing = pred[state]
            sockets[v] = (-state % 5, outgoing, m % 5)
        assert state == initial
        return sockets
    raise AssertionError("Prescribed currents have no closed lift")


def check_graph():
    rings, position, mate = cayley_fixture()
    marked = choose_marks(rings, position, mate)
    rank = cycle_rank(rings, position, mate, marked)
    assert rank > len(rings) and 108 * rank >= len(mate)
    rng = Random(362)
    key = [min(v, w) for v, w in enumerate(mate)]
    free = {key[v]: rng.choice((1, 2)) for v in range(len(mate)) if v not in marked}
    tests = [[key[v] for v in window] for window in windows(rings, marked)]
    resamples = 0
    while True:
        bad = next((test for test in tests if not admissible(tuple(free[k] for k in test))), None)
        if bad is None:
            break
        for k in sorted(set(bad)):
            free[k] = rng.choice((1, 2))
        resamples += 1

    for ordinary in (True, False):
        edge_sign = [1 if ordinary else rng.choice((-1, 1)) for _ in mate]
        allowed = [None] * len(mate)
        marked_sign = {}
        for v, w in enumerate(mate):
            if w < v:
                continue
            if v in marked:
                amount = rng.choice(STATES)
                sign = 1 if ordinary else rng.choice((-1, 1))
                marked_sign[v] = sign
                allowed[v], allowed[w] = (amount,), (-sign*amount % 5,)
            else:
                h = free[v]
                allowed[v] = allowed[w] = (-h, h)
        sockets = {}
        for ring in rings:
            sockets.update(reconstruct(ring, allowed, edge_sign))
        for ring in rings:
            for v, w in zip(ring, ring[1:] + ring[:1]):
                incoming, outgoing, m = sockets[v]
                assert 0 not in (incoming, outgoing, m) and (incoming+outgoing+m) % 5 == 0
                assert (sockets[w][0] + edge_sign[v]*outgoing) % 5 == 0
                opposite = sockets[mate[v]][2]
                assert (opposite-m) % 5 == 0 or (opposite+m) % 5 == 0
                if v in marked:
                    assert m == allowed[v][0] and (opposite + marked_sign[key[v]]*m) % 5 == 0
    return len(mate), len(rings), rank, len(marked) // 2, resamples


if __name__ == "__main__":
    bad, repeated = check_words()
    vertices, rings, rank, edges, resamples = check_graph()
    print(f"Nonfull words: {bad}/8192; worst allowed identification: {repeated}/4096")
    print(f"Reconstructed both prescriptions on {vertices} vertices, "
          f"{edges} marked matching edges, {resamples} window resamplings; "
          f"cycle rank increased from {rings} to {rank}")
