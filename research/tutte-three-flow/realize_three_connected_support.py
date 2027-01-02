"""Construct a simple quintic graph fragment from its three-flow boundary support."""

import argparse
import json
from collections import defaultdict, deque


def _equations(patterns):
    """Return signed auxiliary sockets at each equation and the physical port owners."""
    rows = []
    ports = []
    if not patterns:
        return rows, ports

    base = patterns[0]
    leaves = deque(range(1, len(patterns)))
    next_symbol = len(patterns)
    while len(leaves) > 1:
        left, right = leaves.popleft(), leaves.popleft()
        gate = [(next_symbol, 1), (left, -1), (right, -1), (0, 1)]
        rows.extend([gate, [(symbol, -sign) for symbol, sign in gate]])
        leaves.append(next_symbol)
        next_symbol += 1

    for j, sign in enumerate(base):
        flips = [i for i in range(1, len(patterns)) if patterns[i][j] != sign]
        row = [(i, -sign) for i in flips]
        coefficient = (-sign * (1 - len(flips))) % 3
        if coefficient:
            row.append((0, 1 if coefficient == 1 else -1))
        ports.append(len(rows))
        rows.append(row)

    for symbol in range(next_symbol):
        for _ in range(3):
            rows.append([(symbol, 1), (symbol + next_symbol, -1)])
    return rows, ports


def _coarse_graph(port_count, patterns):
    if patterns:
        rows, port_owners = _equations(patterns)
    else:
        rows = [[] for _ in range(port_count)]
        port_owners = list(range(port_count))
    incident = [[] for _ in rows]
    edges = []

    def vertex():
        incident.append([])
        return len(incident) - 1

    def edge(a, b):
        identifier = len(edges)
        edges.append([a, b])
        incident[a].append(identifier)
        incident[b].append(identifier)

    for j, owner in enumerate(port_owners):
        incident[owner].append(-j - 1)
    sockets = defaultdict(lambda: {-1: [], 1: []})
    for v, row in enumerate(rows):
        for symbol, sign in row:
            sockets[symbol][-sign].append(v)
    for signs in sockets.values():
        while len(signs[1]) + len(signs[-1]) > 3:
            sign = 1 if len(signs[1]) >= 2 else -1
            join = vertex()
            edge(join, signs[sign].pop())
            edge(join, signs[sign].pop())
            signs[-sign].append(join)
        assert sorted(map(len, signs.values())) == [0, 3]
        center = vertex()
        for neighbor in signs[-1] + signs[1]:
            edge(center, neighbor)

    rail_length = 2 * max(2, len(rows))
    top = []
    for i in range(rail_length):
        if i % 2 == 0 and i // 2 < len(rows):
            top.append(i // 2)
        else:
            top.append(vertex())
    bottom = [vertex() for _ in top]
    for i, a in enumerate(top):
        edge(a, top[(i + 1) % rail_length])
        edge(bottom[i], bottom[(i + 1) % rail_length])
        edge(a, bottom[i])

    for v in range(len(incident)):
        while len(incident[v]) == 4 or len(incident[v]) > 5:
            if len(incident[v]) == 4:
                moved = [next(w for w in incident[v] if w >= 0)]
            else:
                moved = incident[v][:3]
            split = vertex()
            for wire in moved:
                incident[v].remove(wire)
                incident[split].append(wire)
                if wire < 0:
                    port_owners[-wire - 1] = split
                else:
                    ends = edges[wire]
                    ends[ends.index(v)] = split
            edge(v, split)
            edge(v, split)
    return incident, edges, port_owners

def _quintic_blocks(incident, coarse_edges, owners):
    offset = 0
    edges = []
    attachments = {}
    for v, wires in enumerate(incident):
        arity = len(wires)
        assert arity in (3, 5)
        left = range(offset, offset + 4)
        right = range(offset + 4, offset + 4 + arity)
        edges.extend((a, b) for a in left for b in right)
        if arity == 3:
            edges.extend((offset + j, offset + (j + 1) % 4) for j in range(4))
        for b, wire in zip(right, wires):
            attachments[v, wire] = b
        offset += 4 + arity
    for wire, (v, w) in enumerate(coarse_edges):
        edges.append((attachments[v, wire], attachments[w, wire]))
    return {
        "vertex_count": offset,
        "edges": edges,
        "port_owners": [attachments[v, -j - 1] for j, v in enumerate(owners)],
    }


def realize(port_count, patterns):
    """Accept sign tuples or one representative of each reversal pair, using integers ±1."""
    if port_count < 0:
        raise ValueError("port count must be nonnegative")
    representatives = set()
    for pattern in patterns:
        signs = tuple(pattern)
        if len(signs) != port_count or any(x not in (-1, 1) for x in signs):
            raise ValueError("every pattern must give one sign per port")
        if sum(signs) % 3:
            raise ValueError("every supplied tuple must be balanced modulo three")
        if signs and signs[0] == -1:
            signs = tuple(-s for s in signs)
        representatives.add(signs)
    if port_count:
        return _quintic_blocks(*_coarse_graph(port_count, sorted(representatives)))
    if representatives:
        edges = [(a, b) for a in range(6) for b in range(a + 1, 6)]
        return {"vertex_count": 6, "edges": edges, "port_owners": []}
    edges = [(a, b) for a in range(4) for b in range(a + 1, 4)]
    incident = [[i for i, pair in enumerate(edges) if v in pair] for v in range(4)]
    return _quintic_blocks(incident, edges, [])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("port_count", type=int)
    parser.add_argument("patterns", nargs="*", help="sign strings, one per reversal pair")
    args = parser.parse_args()
    try:
        if any(set(word) - {"+", "-"} for word in args.patterns):
            raise ValueError("patterns may contain only + and -")
        result = realize(args.port_count, [
            [1 if c == "+" else -1 for c in word] for word in args.patterns
        ])
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(result))
