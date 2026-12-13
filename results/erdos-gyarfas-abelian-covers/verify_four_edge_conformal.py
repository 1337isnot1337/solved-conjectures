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
