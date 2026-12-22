"""Count paths with all beads collinear by sweeping along the bead line.

The direction table covers N = 1, 2, 3 and 4.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from split import halves

# One representative per symmetry class of unoriented bead lines.
# The vector is the shortest parity-compatible step. The number is the
# count of distinct unoriented directions (the two ends are counted later).
directions = {1: [(1, 2)], 2: [(2, 2), (1+1j, 2)],
              3: [(1, 2), (2+1j, 4)], 4: [(2, 2), (1+1j, 2), (3+1j, 4)]}
start = ((), False, frozenset())
finish = None


def graph(gap, d):
    paths = [tuple(complex(*q) for q in h[1:]) for h in halves(gap)]
    shapes = {i: [frozenset(p[:-1]) for p in paths if p[-1] == d*i]
              for i in range(1, gap+1) if any(p[-1] == d*i for p in paths)}
    prefixes = [frozenset(p) for p in paths]
    # Only retain occupied sites which could still be used in the future.
    future = {True: {0}, False: {0}}
    for i in shapes:
        for shape in shapes[i]:
            future[True].update(shape | {i*d})
    future[False].update(future[True])
    for p in prefixes:
        future[False].update(p)
    for key in future:
        future[key] = {p+j*d for p in future[key] for j in range(2*gap+1)}

    empty_or_prefix = [None] + prefixes

    def shift(sites, chosen):
        return frozenset(z-d for z in sites if z-d in future[chosen])

    def transitions(state):
        pending, chosen, occupied = state
        # pending holds (site, degree so far, component label) triples.
        past = {i: (count, label) for i, count, label in pending}
        here = past.get(0, (0, None))[0]
        if not here and pending:
            shifted = tuple((i-1, a, c-1) for i, a, c in pending)
            yield (shifted, chosen, shift(occupied, chosen)), 0
        if not here and 0 in occupied:
            return
        for count in range(0 if here else 1, 3-here):
            for targets in combinations(shapes, count):
                if any((j in past and past[j][0] == 2) or
                       (j not in past and j*d in occupied) for j in targets):
                    continue
                incident = [past[j][1] for j in (0,)+targets if j in past]
                if len(set(incident)) < len(incident):
                    continue  # Would form a cycle.
                merged = set(targets) | {j for j, _, c in pending if j and c in incident}
                if not merged and any(j for j, _, _ in pending):
                    continue  # This component would close before the end.
                updated = {i: a for i, a, _ in pending if i}
                for j in targets:
                    updated[j] = updated.get(j, 0)+1
                nxt = tuple((j-1, updated[j], (min(merged) if j in merged else past[j][1])-1)
                            for j in sorted(updated))
                used = occupied | {0} | {j*d for j in targets}
                for parts in product(*(shapes[j] for j in targets)):
                    sites = used.union(*parts)
                    if len(sites) != len(used) + count*(gap-1):
                        continue
                    # Only one degree-one bead gets a backward N-step prefix.
                    can_start = (here+count == 1 and not chosen)
                    for p in (empty_or_prefix if can_start else (None,)):
                        if p and sites & p:
                            continue
                        marked = chosen or p is not None
                        if nxt:
                            yield (nxt, marked, shift(sites | p if p else sites, marked)), count
                        elif marked:
                            yield finish, 0

    # Remove zero-edge transitions. They always reduce the pending work.
    @lru_cache(None)
    def effective(state):
        result = Counter()
        for (target, inc), number in Counter(transitions(state)).items():
            if target is not finish and not inc:
                for edge, count in effective(target).items():
                    result[edge] += number*count
            else:
                result[target, inc] += number
        return result

    reachable, todo = {}, [start]
    while todo:
        state = todo.pop()
        if state in reachable:
            continue
        out = effective(state)
        reachable[state] = out
        todo.extend(t for t, inc in out if t is not finish and t not in reachable)
    return reachable


def coefficients(edges, maximum):
    # A path with r graph edges has K=r+1 beads.
    states = [Counter() for _ in range(maximum+2)]
    states[0][start] = 1
    values = []
    for i in range(maximum):
        number = 0
        for state, ways in states[i].items():
            for (target, extra), mult in edges[state].items():
                if target is finish:
                    assert not extra
                    number += ways*mult
                else:
                    states[i+extra][target] += ways*mult
        values.append(number)
        states[i].clear()
    return values


# P and Q coefficients in ascending order. For a fixed unoriented direction
# the generating series, with exponent K-1, is z*P(z)/Q(z).
rational = {
    (1, 1): ([6], [1, -1]),
    (2, 2): ([18], [1, -1]),
    (2, 1+1j): ([32], [1, -2]),
    (3, 1): ([114, 42], [1, -2, -1]),
    (3, 2+1j): ([138], [1, -3]),
    (4, 2): ([774, -218, 16], [1, -6, 1]),
    (4, 1+1j): ([1152, -1944, 612, 328, -68, -112, 56],
                [1, -10, 16, -2, -11, 8, -2]),
    (4, 3+1j): ([516], [1, -4]),
}


def certify(gap, d):
    """Check a polynomial identity to its full degree bound."""
    g = graph(gap, d)
    p, q = rational[gap, d]
    # G = e_start (I-T)^(-1) b where deg(T) <= 2 and b is constant.
    # deg(det(I-T)*(Q*G-z*P)) <= D. det(I-T) has constant term 1.
    D = 2*len(g) + max(len(q)-1, len(p))
    for outgoing in g.values():
        assert all((inc == 0 if target is finish else 1 <= inc <= 2)
                   for target, inc in outgoing)
    series = coefficients(g, D+1)
    for i in range(D+1):
        lhs = sum(c*series[i-j] for j, c in enumerate(q) if j <= i)
        assert lhs == (p[i-1] if 1 <= i <= len(p) else 0)
    print(f"N={gap}, d={d}, states={len(g)}, identity through degree {D} verified")


def all_collinear(gap, k):
    """Return the number of walks with M=K for N in {1,2,3,4}, K>=2."""
    if gap not in directions or k < 2:
        raise ValueError("Expected 1 <= N <= 4 and K >= 2")
    total = 0
    for d, weight in directions[gap]:
        p, q = rational[gap, d]
        values = []
        for i in range(k-1):
            new = p[i] if i < len(p) else 0
            new -= sum(q[j]*values[-j] for j in range(1, min(len(q), i+1)))
            values.append(new)
        total += weight*values[-1]
    return total


if __name__ == "__main__":
    import sys
    if len(sys.argv) == 3:
        print(all_collinear(int(sys.argv[1]), int(sys.argv[2])))
    elif len(sys.argv) == 1:
        if not __debug__:
            raise SystemExit("Run with Python assertions enabled")
        for gap, ds in directions.items():
            for d, _ in ds:
                certify(gap, d)
    else:
        raise SystemExit("Usage: python3 tail.py [N K]")
