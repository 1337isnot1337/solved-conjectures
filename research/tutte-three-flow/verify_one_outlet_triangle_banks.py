"""Construct and test physical ternary flows, including edges outside the bank trees."""

from collections import Counter, defaultdict
from itertools import product


def bank(kind):
    if kind == "diamond":
        return [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)], (0, 1), (2, 3)
    size = 4 if kind == "short" else 5
    edges = [(0, i) for i in range(1, size + 1)] + [(j, j+1) for j in range(1, size)]
    return edges, tuple(range(2, size)), (1, size)


def physical_rows(kind):
    edges, inputs, ears = bank(kind)
    n = max(max(edge) for edge in edges) + 1
    rows = {}
    for row in product((1, 2), repeat=len(edges)):
        currents = [0] * n
        for (u, v), x in zip(edges, row):
            currents[u] += x
            currents[v] -= x
        rows[tuple(x % 3 for x in currents)] = row
    for demand in product(range(3), repeat=n):
        if sum(demand) % 3 == 0 and any(demand[v] == 0 for v in ears):
            assert demand in rows
    return rows


def fixture(n, rows):
    kinds = ["short", "tall"] + ["diamond"] * (n-2)
    banks = [bank(kind) for kind in kinds]
    # The two-step arc out of a diamond is cut to produce one input and
    # one output. An additional external input goes to the tall fan.
    head_slots = [iter(b[1]) for b in banks]
    extra_input = (1, next(head_slots[1]))
    contacts = []
    exit_site = cut_input = None
    for u in range(n):
        for offset in (1, 2):
            v = (u + offset) % n
            tail = (u, banks[u][2][offset-1])
            head = (v, next(head_slots[v]))
            if u == n-2 and offset == 2:
                exit_site, cut_input = tail, head
            else:
                contacts.append((tail, head))
    assert exit_site and cut_input and extra_input != cut_input
    private = (0, 0)
    terminals = (extra_input, cut_input, private, exit_site)

    # Every contact joins exactly two physical bank vertices. Identify them
    # for the final independent divergence check, not for the bank solver.
    owner = {tail: head for tail, head in contacts}
    assert len(owner) == len(contacts)
    incoming = defaultdict(list)
    for tail, head in contacts:
        incoming[head[0]].append((tail, head))
    todo = [exit_site[0]]
    tree = {}
    for u in todo:
        for tail, head in incoming[u]:
            if tail[0] not in tree and tail[0] != exit_site[0]:
                tree[tail[0]] = (tail, head)
                todo.append(tail[0])
    assert len(todo) == n
    local_edges = [[((u, a), (u, b)) for a, b in data[0]] for u, data in enumerate(banks)]
    physical_edges = [[(owner.get(a, a), owner.get(b, b)) for a, b in block]
                      for block in local_edges]
    assert all(a != b for block in physical_edges for a, b in block)

    def reconstruct(demand):
        pending = Counter(demand)
        for u in reversed(todo):
            if u in tree:
                tail, head = tree[u]
                amount = -sum(x for (v, _), x in pending.items() if u == v)
                pending[tail] += amount
                pending[head] -= amount
        physical_div = Counter()
        for u, block in enumerate(physical_edges):
            n_sites = max(max(edge) for edge in banks[u][0]) + 1
            key = tuple(pending[u, j] % 3 for j in range(n_sites))
            assert sum(key) % 3 == 0 and any(key[j] == 0 for j in banks[u][2])
            currents = rows[kinds[u]][key]
            for (a, b), x in zip(block, currents):
                assert x in (1, 2)
                physical_div[a] += x
                physical_div[b] -= x
        for v in physical_div.keys() | demand.keys():
            assert (physical_div[v] - demand.get(v, 0)) % 3 == 0
        return physical_div

    for a, b, c in product(range(3), repeat=3):
        demand = dict(zip(terminals, (a, b, c, -(a+b+c))))
        reconstruct(demand)

    # Boundary degrees (2,2,1,3) are the deficits at the two head contacts,
    # private short centre and outgoing ear of the union of all banks.
    # Make an outside-bank edge join the inputs and/or the private bare edge
    # join the centre to the output. Prescribe every remaining balanced
    # boundary word and test both signs of each added internal edge.
    extras = [(extra_input, cut_input), (private, exit_site)]
    total = 0
    for mask in range(4):
        taken = [edge for i, edge in enumerate(extras) if mask >> i & 1]
        slots = []
        for t, d in zip(terminals, (2, 2, 1, 3)):
            slots.extend([t] * (d - sum(t in edge for edge in taken)))
        for word in product((1, 2), repeat=len(slots)):
            if sum(word) % 3:
                continue
            boundary = Counter()
            for v, x in zip(slots, word):
                boundary[v] += x
            for fixed in product((1, 2), repeat=len(taken)):
                demand = boundary.copy()
                for (a, b), x in zip(taken, fixed):
                    demand[a] -= x
                    demand[b] += x
                actual = reconstruct(demand)
                for (a, b), x in zip(taken, fixed):
                    actual[a] += x
                    actual[b] -= x
                assert all((actual[v] - boundary[v]) % 3 == 0 for v in actual.keys() | boundary.keys())
                total += 1
    return total


if __name__ == "__main__":
    rows = {kind: physical_rows(kind) for kind in ("diamond", "short", "tall")}
    for n in (5, 7, 13):
        total = fixture(n, rows)
        print(f"{n} banks: all 27 balanced effective words, {total} physical crossing/internal prescriptions.")
