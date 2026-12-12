"""Exact cut and physical five-flow checks for the random tree-pair theorem."""
from fractions import Fraction
from itertools import permutations, product


def tree_scores_and_words(edges, owners):
    n = len(edges) + 1
    d = len(owners)
    scores = []
    for leaf in range(1 << d):
        scores.append(min(
            sum(((sites >> a) ^ (sites >> b)) & 1 for a, b in edges)
            + sum(((leaf >> i) ^ (sites >> a)) & 1 for i, a in enumerate(owners))
            for sites in range(1 << n)
        ))
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    parent = [-1] * n
    order = [0]
    for a in order:
        for b in adj[a]:
            if b != parent[a]:
                order.append(b)
                parent[b] = a
    words = set()
    for head in product(range(1, 5), repeat=d - 1):
        last = -sum(head) % 5
        if not last:
            continue
        word = head + (last,)
        total = [0] * n
        for a, x in zip(owners, word):
            total[a] += x
        for a in reversed(order[1:]):
            if total[a] % 5 == 0:
                break
            total[parent[a]] += total[a]
        else:
            assert total[0] % 5 == 0
            words.add(word)
    assert len(words) == 4 * 3 ** (d - 2)
    return scores, words


def check_wirings():
    # The two unlabeled six-leaf tree shapes.
    shapes = [([(0, 1), (0, 2), (0, 3)], (1, 1, 2, 2, 3, 3)),
              ([(0, 1), (1, 2), (2, 3)], (0, 0, 1, 2, 3, 3))]
    info = [tree_scores_and_words(*shape) for shape in shapes]
    shore_data = []
    for mask in range(1, 1 << 8):
        if mask.bit_count() <= 4:
            side = [(mask >> i) & 1 for i in range(8)]
            shore_data.append((side, mask.bit_count()))
    count = 0
    for i, (edges, owners) in enumerate(shapes):
        for j in range(i + 1):
            edges2, owners2 = shapes[j]
            internal = edges + [(4 + a, 4 + b) for a, b in edges2]
            inside = [sum(side[a] ^ side[b] for a, b in internal)
                      for side, _ in shore_data]
            scores, words = info[i]
            scores2, words2 = info[j]
            for perm in permutations(range(6)):
                mates = [owners2[p] + 4 for p in perm]
                h = min(Fraction(base + sum(side[a] ^ side[b]
                                            for a, b in zip(owners, mates)), size)
                        for (side, size), base in zip(shore_data, inside))
                eta = min(Fraction(scores[s] + scores2[sum(
                    ((s >> v) & 1) << p for v, p in enumerate(perm))], s.bit_count())
                          for s in range(1, 64) if s.bit_count() <= 3)
                assert h >= eta / (2 + eta)
                assert any(tuple(w[p] for p in perm) in words for w in words2)
                count += 1
    return count


def check_short_circuits():
    total = 0
    for length in (2, 3, 4):
        for ports in product(range(1, 5), repeat=length):
            if sum(ports) % 5:
                continue
            offsets = []
            x = 0
            for port in ports:
                x = (x - port) % 5
                offsets.append(x)
            shifts = [k for k in range(5) if all((x + k) % 5 for x in offsets)]
            assert len(shifts) == 5 - len(set(offsets)) and shifts
            for k in shifts:
                ring = [(k + x) % 5 for x in offsets]
                assert all((ring[i] - ring[i - 1] + ports[i]) % 5 == 0
                           for i in range(length))
            total += 1
    return total


def marked_fixture():
    # Four nine-circuits: one marked triple and three ordinary dimers apiece.
    rings = [[9 * j + i for i in range(9)] for j in range(4)]
    factor = [(row[i - 1], row[i]) for row in rings for i in range(9)]
    matching = [(8, 13), (0, 34), (1, 25), (17, 20), (9, 32), (10, 2),
                (26, 33), (18, 7), (19, 31), (35, 21), (27, 24), (28, 5),
                (22, 3), (12, 16), (15, 4), (29, 11), (23, 6), (30, 14)]
    blocks = [j if i in (0, 1, 8) else 4 + 3 * j + (i - 2) // 2
              for j in range(4) for i in range(9)]
    physical = factor + matching
    assert sorted(v for edge in matching for v in edge) == list(range(36))
    assert len({tuple(sorted(e)) for e in physical}) == len(physical)
    pairs = [(blocks[a], blocks[b]) for a, b in physical if blocks[a] != blocks[b]]
    assert all(sum(a == i or b == i for a, b in pairs) == (5 if i < 4 else 4)
               for i in range(16))
    widths = [100] * 16
    for shore in range(1 << 16):
        width = sum(((shore >> a) ^ (shore >> b)) & 1 for a, b in pairs)
        split = shore & 15
        widths[split] = min(widths[split], width)
    assert all(widths[s] == 5 * min(s.bit_count(), 4 - s.bit_count()) for s in range(16))
    # The complementary matching M and alternating factor dimers P
    # give the possible signs on all 28 native vertices.
    P = [(row[i], row[i + 1]) for row in rings for i in (1, 3, 5, 7)]
    adj = [[] for _ in blocks]
    for a, b in matching + P:
        adj[a].append(b)
        adj[b].append(a)
    phase = [None] * len(blocks)
    groups = []
    for root in range(len(blocks)):
        if phase[root] is not None:
            continue
        group = [root]
        phase[root] = 1
        for a in group:
            for b in adj[a]:
                if phase[b] is None:
                    phase[b] = -phase[a]
                    group.append(b)
                assert phase[b] == -phase[a]
        groups.append(group)
    lifts = 0
    for flips in product((-1, 1), repeat=len(groups)):
        signs = [0] * len(blocks)
        for group, flip in zip(groups, flips):
            for a in group:
                signs[a] = phase[a] * flip
        assert native_five_flow(physical, signs)
        lifts += 1
    return lifts


def native_five_flow(edges, signs):
    # Assign odd currents by allocating three slots per edge to its endpoints.
    copies = [i for i in range(len(edges)) for _ in range(3)]
    wants = [v for v, s in enumerate(signs) for _ in range((9 + 5 * s) // 2)]
    owner = [None] * len(copies)

    def augment(slot, visited):
        for j, edge in enumerate(copies):
            if j in visited or wants[slot] not in edges[edge]:
                continue
            visited.add(j)
            if owner[j] is None or augment(owner[j], visited):
                owner[j] = slot
                return True
        return False

    if len(wants) != len(copies) or not all(augment(i, set()) for i in range(len(wants))):
        return False
    div = [0] * len(signs)
    for i, (a, b) in enumerate(edges):
        value = 2 * sum(wants[owner[j]] == a for j in range(3 * i, 3 * i + 3)) - 3
        assert value % 5 != 0
        div[a] += value
        div[b] -= value
    return div == [5 * s for s in signs]


if __name__ == "__main__":
    print("Six-leaf tree contractions and parsimony cuts:", check_wirings())
    print("Physical short-circuit boundary words:", check_short_circuits())
    print("Four-terminal quotient, all 16 terminal splits; native lifts:", marked_fixture())
