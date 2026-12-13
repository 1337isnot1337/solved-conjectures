"""Exact replay of the Heawood cut-crossing example."""

from functools import lru_cache

adj = [set() for _ in range(14)]
for i in range(7):
    for shift in (0, 1, 3):
        j = 7 + (i + shift) % 7
        adj[i].add(j)
        adj[j].add(i)
adj[0].remove(7)
adj[7].remove(0)
full = (1 << 14) - 1

@lru_cache(None)
def matchable(mask):
    if not mask:
        return True
    i = (mask & -mask).bit_length() - 1
    return any(mask & (1 << j) and
               matchable(mask ^ (1 << i) ^ (1 << j))
               for j in adj[i])

all_lengths, conformal_lengths = set(), set()

def visit(i, used, length):
    if i == 7:
        all_lengths.add(length)
        if matchable(full ^ used):
            conformal_lengths.add(length)
        return
    for j in adj[i]:
        if not (used & (1 << j)):
            visit(j, used | (1 << j), length + 1)

visit(0, 1, 0)
assert sorted(all_lengths) == [5, 7, 9, 11, 13]
assert sorted(conformal_lengths) == [5, 9, 13]

print("Gadget path lengths:", sorted(all_lengths))
print("Conformal gadget path lengths:", sorted(conformal_lengths))

adj[0].add(7)
adj[7].add(0)
matchable.cache_clear()

def paths(source, target, allowed):
    def visit(v, used, length):
        if v == target:
            yield used, length
            return
        for w in adj[v]:
            bit = 1 << w
            if allowed & bit and not used & bit:
                yield from visit(w, used | bit, length + 1)
    return tuple(visit(source, 1 << source, 0))

def edge_connectivity_at_least_three():
    from itertools import combinations
    edges = [(i,j) for i in range(7) for j in adj[i]]
    for size in range(3):
        for removed in combinations(edges, size):
            gone = {frozenset(e) for e in removed}
            todo, seen = [0], {0}
            while todo:
                u = todo.pop()
                for v in adj[u] - seen:
                    if frozenset((u,v)) not in gone:
                        seen.add(v)
                        todo.append(v)
            if len(seen) != 14:
                return False
    return True

assert edge_connectivity_at_least_three()
aport, bport = (4,6), (8,10)
port_mask = sum(1 << p for p in (*aport,*bport))
shore = full ^ 1 ^ (1 << 7)
a_all, a_conf = set(), set()
for q in (bport, bport[::-1]):
    first, second = (1 << aport[0]) | (1 << q[0]), (1 << aport[1]) | (1 << q[1])
    for m, d in paths(aport[0], q[0], (shore ^ port_mask) | first):
        for n, e in paths(aport[1], q[1], (shore ^ port_mask) | second):
            if m & n:
                continue
            a_all.add(d + e)
            if matchable(shore ^ (m | n)):
                a_conf.add(d + e)
b_all, b_conf = set(), set()
left_lobe, right_lobe = full ^ (1 << 7), full ^ 1
for m, d in paths(*aport, left_lobe):
    for n, e in paths(*bport, right_lobe):
        b_all.add(d + e)
        if matchable(left_lobe ^ m) and matchable(right_lobe ^ n):
            b_conf.add(d + e)
assert a_all == {6, 8, 10} and a_conf == {6, 10}
assert b_all == set(range(8,25,2)) and b_conf == set(range(8,25,4))
all_crossings = sorted({4 + a + b for a in a_all for b in b_all})
conf_crossings = sorted({4 + a + b for a in a_conf for b in b_conf})
assert all_crossings == list(range(18,39,2))
assert conf_crossings == list(range(18,39,4))
print("3-edge-connected construction, unrestricted:", all_crossings)
print("3-edge-connected construction, conformal:", conf_crossings)
