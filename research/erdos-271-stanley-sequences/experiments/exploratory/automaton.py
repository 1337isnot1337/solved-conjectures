"""Decide the finite-seed Stanley property of a positional finite automaton.

Digits are read from least to most significant; appending a zero must preserve
acceptance. State 0 is initial. A witness for a false identity is an integer,
or a reachable cycle for an infinite set of omissions.
"""
from collections import deque
from functools import cache


def digit_rule(base, digits, cutoff, prefix):
    """Represent f(b*n+d) = [d in D] f(n) for n >= cutoff."""
    prefix = set(prefix)
    digits = set(digits)
    assert 0 < cutoff and all(0 <= x < base * cutoff for x in prefix)
    errors = []
    for d in range(base):
        errors.append(frozenset(n for n in range(cutoff)
                                if ((base*n+d in prefix) !=
                                    (d in digits and n in prefix))))
    # A state is f (if active), with a finite set of membership changes.
    states = [(True, frozenset())]
    index = {states[0]: 0}
    transitions, finals = [], []
    for active, changes in states:
        row = []
        finals.append((active and 0 in prefix) != (0 in changes))
        for d in range(base):
            child = frozenset(x // base for x in changes if x % base == d)
            if active:
                child ^= errors[d]
            key = (active and d in digits, child)
            if key not in index:
                index[key] = len(states)
                states.append(key)
            row.append(index[key])
        transitions.append(row)
    return transitions, finals


def analyze(rows, finals, limit=100000):
    base = len(rows[0])
    assert all(len(row) == base for row in rows)
    assert all(finals[i] == finals[row[0]] for i, row in enumerate(rows))
    live = {i for i,v in enumerate(finals) if v}
    while True:
        more = {i for i,row in enumerate(rows) if any(j in live for j in row)}
        if more <= live:
            break
        live |= more

    @cache
    def advance(pair, digit):
        left, middle, carry, order = pair
        dest = set()
        for y in range(base):
            x = (2*y+carry-digit) % base
            a,c = rows[left][x], rows[middle][y]
            if a not in live or c not in live:
                continue
            new_order = order if x == y else x < y
            dest.add((a,c,(2*y+carry-x-digit)//base,new_order))
        return dest

    def covered(pairs):
        return any(finals[a] and finals[c] and order and carry==0
                   for a,c,carry,order in pairs)

    # Track last digit != 0 to ignore arbitrary leading zero padding.
    initial = (0, frozenset([(0,0,0,False)]), False)
    states = [initial]
    index = {initial: 0}
    examples = [(0,1)]
    graph, holes = [], set()
    for i, (target, pairs, canonical) in enumerate(states):
        val, place = examples[i]
        if canonical and covered(pairs):
            if finals[target]:
                return {'outcome':'progression', 'largest':val}
        elif canonical and not finals[target]:
            holes.add(i)
        row = []
        for z in range(base):
            next_pairs = frozenset().union(*(advance(p,z) for p in pairs))
            state = (rows[target][z], next_pairs, z != 0)
            if state not in index:
                if len(states) >= limit:
                    return {'outcome':'state limit', 'limit':limit}
                index[state] = len(states)
                states.append(state)
                examples.append((val + place*z, place*base))
            row.append(index[state])
        graph.append(row)

    # An infinite canonical omission language is equivalent to a cycle
    # in the reachable subgraph from which an omission can be reached.
    parents = [set() for _ in graph]
    for i,row in enumerate(graph):
        for j in row:
            parents[j].add(i)
    relevant = set(holes)
    pending = deque(holes)
    while pending:
        for p in parents[pending.popleft()] - relevant:
            relevant.add(p)
            pending.append(p)
    indegree = {s:len(parents[s] & relevant) for s in relevant}
    ready = deque(s for s in relevant if not indegree[s])
    removed = 0
    while ready:
        s = ready.popleft()
        removed += 1
        for j in set(graph[s]) & relevant:
            indegree[j] -= 1
            if not indegree[j]:
                ready.append(j)
    if removed < len(relevant):
        return {'outcome':'infinitely many omissions','states':len(graph)}
    return {'outcome':'finite omissions, three-free','states':len(graph),
            'zero_omitted':not finals[0]}


if __name__ == '__main__':
    def check(b,d,m,p):
        print(b,d,m,analyze(*digit_rule(b,d,m,p)))
    check(3,[0,1],1,[0,1])
    check(4,[0,1],1,[0,1])
    check(4,[0,1,2],1,[0,1,2])
    check(3,[0,1],1,[1])
