"""Compare full orientation signatures with all completely paired block residuals."""

from itertools import product
from random import Random


def signatures(edges, degree, odd, ports):
    native = set()
    for choices in range(1 << len(edges)):
        imbalance = degree.copy()
        for i, pair in enumerate(edges):
            imbalance[pair[(choices >> i) & 1]] -= 2
        if not all(imbalance[v] in (1, -3) for v in odd):
            continue
        if any(imbalance[v] for v in set(range(len(degree))) - set(odd) - set(ports)):
            continue
        native.add((tuple(v for v in odd if imbalance[v] == -3),
                    tuple(imbalance[v] for v in ports)))
    return native


def complete_pairs(halfedges):
    if not halfedges:
        yield []
        return
    first = halfedges[0]
    for i in range(1, len(halfedges)):
        remaining = halfedges[1:i] + halfedges[i+1:]
        for pairs in complete_pairs(remaining):
            yield [(first, halfedges[i]), *pairs]


def residuals(edges, size, terminal_count):
    incidences = [[] for _ in range(size)]
    for i, pair in enumerate(edges):
        for j, vertex in enumerate(pair):
            incidences[vertex].append(2*i+j)
    systems = [list(complete_pairs(row)) for row in incidences[terminal_count:]]
    for system in product(*systems):
        transition = {}
        for pairs in system:
            for a, b in pairs:
                transition[a] = b
                transition[b] = a
        seen = set()
        residual = []
        for v in range(terminal_count):
            for start in incidences[v]:
                if start in seen:
                    continue
                arrival = start ^ 1
                while arrival in transition:
                    arrival = transition[arrival] ^ 1
                seen.update((start, arrival))
                residual.append((v, edges[arrival//2][arrival % 2]))
        yield residual


def bridgeless_block(edges, size, ports):
    vertices = set(range(size)) - set(ports)
    ordinary = [edge for edge in edges if not set(edge).intersection(ports)]
    if any(a in ports and b in ports for a, b in edges):
        return False
    for deleted in range(-1, len(ordinary)):
        connected = {min(vertices)}
        while True:
            reached = {x for i, edge in enumerate(ordinary)
                       if i != deleted and connected.intersection(edge) for x in edge}
            if reached.issubset(connected):
                break
            connected.update(reached)
        if connected != vertices:
            return False
    return True


def check_six_label_cuts(edges, size, odd, ports, native):
    owner = {v: (a if v == b else b) for a,b in edges for v in ports if v in (a,b)}
    inside = set(range(size)) - set(ports)
    ordinary = [edge for edge in edges if set(edge) <= inside]
    count = blocked = 0
    for out in ports:
        signs = tuple(-1 if p == out else 1 for p in ports)
        bad = []
        for sink in odd:
            positives = (set(odd)-{sink}) | {owner[p] for p in ports if p != out}
            targets = {owner[out],sink}
            forbidden = False
            for mask in range(1 << len(inside)):
                shore = {v for i,v in enumerate(sorted(inside)) if (mask >> i) & 1}
                if not targets <= shore or positives & shore:
                    continue
                width = sum((a in shore) != (b in shore) for a,b in ordinary)
                if width == 2:
                    forbidden = True
                    break
            assert forbidden == (((sink,),signs) not in native)
            if forbidden:
                bad.append(sink)
        assert len(bad) <= 1
        count += len(odd)
        blocked += len(bad)
    return count, blocked


def main():
    rng = Random(197951)
    instances = local = pairings = lost = 0
    candidate_tests = blocked_candidates = 0
    for k,b in ((1,1),(2,2),(3,1),(4,2),(5,1),(6,2),(7,1)):
        odd = list(range(k))
        ports = list(range(k, k+b))
        for step in range(28 if k <= 5 else 9):
            degree = [3]*k + [1]*b + [4]*(2 if step % 2 and k <= 5 else 1)
            ends = [v for v,d in enumerate(degree) for _ in range(d)]
            rng.shuffle(ends)
            edges = list(zip(ends[::2], ends[1::2]))
            native = signatures(edges, degree, odd, ports)
            recovered = set()
            for residual in residuals(edges, len(degree), k+b):
                projected = signatures(residual, degree[:k+b], odd, ports)
                assert projected.issubset(native)
                lost += projected != native
                recovered.update(projected)
                pairings += 1
            assert recovered == native
            instances += 1
            if k in (4,5) and bridgeless_block(edges, len(degree), ports):
                count, blocked = check_six_label_cuts(edges, len(degree), odd, ports, native)
                candidate_tests += count
                blocked_candidates += blocked
            if k <= 3 and bridgeless_block(edges, len(degree), ports):
                for deleted in range(-1,k):
                    inactive = () if deleted < 0 else (deleted,)
                    for signs in product((-1,1), repeat=b):
                        if k - 4*len(inactive) + sum(signs) == 0:
                            assert (inactive, signs) in native
                            local += 1
    assert instances >= 150 and local >= 8 and lost
    print(instances, "original blocks compared with", pairings, "paired residuals")
    print(local, "prescribed small-block routings;", lost, "pairings lose some native signatures")
    print(candidate_tests, "six-label sink choices compared to physical two-cuts;", blocked_candidates, "blocked")
    assert candidate_tests >= 20 and blocked_candidates


if __name__ == '__main__':
    main()
