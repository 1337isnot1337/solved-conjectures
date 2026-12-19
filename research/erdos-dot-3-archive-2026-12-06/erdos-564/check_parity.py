from collections import Counter
from itertools import combinations, permutations
from math import factorial

cycle = {(0, 1), (1, 2), (2, 0)}
for a, b, c in permutations(range(3)):
    signs = ((a, b) in cycle, (a, c) in cycle, (b, c) in cycle)
    assert any(signs) and not all(signs)

for n in range(3, 6):
    pairs = {p: i for i, p in enumerate(combinations(range(n), 2))}
    triples = tuple(combinations(range(n), 3))
    count = Counter()
    for x in range(1 << len(pairs)):
        y = 0
        for j, (a, b, c) in enumerate(triples):
            ab, bc, ac = ((x >> pairs[p]) & 1 for p in ((a,b),(b,c),(a,c)))
            y |= int(ab == bc and ac != ab) << j
        count[y] += 1
    assert count[0] == factorial(n)
    q = 1 << len(triples)
    mass = 1 << len(pairs)
    ft = [sum(v*(-1 if (x & s).bit_count() & 1 else 1)
              for x, v in count.items()) for s in range(q)]
    for d in range(1, 9):
        numer = sum(f**d for f in ft)
        assert numer % q == 0
        assert numer >= (mass**d if d % 2 == 0
                         else count[0] * mass**(d-1))
    print(n, mass, len(count), 'exact Fourier inequalities: d=1..8 passed')
