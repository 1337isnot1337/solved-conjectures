from fractions import Fraction
from itertools import permutations, combinations
from math import factorial

def bit(t):
    return t.index(min(t)) % 2

for k in range(3,10):
    differ=sum(bit(p[:-1]) != bit(p[1:]) for p in permutations(range(k)))
    probability=Fraction(differ,2*factorial(k))
    assert probability >= Fraction(k-2,2*k)
    print(k,probability)

# On an actual shift graph, verify the overlap construction, including
# global bit complementation at both signs for every priority permutation.
N,k=7,4
edges=list(combinations(range(N),k+1))
for ranks in permutations(range(N)):
    for flip in [0,1]:
        def selected(v):
            p=tuple(ranks[i] for i in v)
            return bit(p[:-1])==flip and bit(p[1:])!=flip
        assert all(not (selected(e[:-1]) and selected(e[1:])) for e in edges)
print('S_4(7): 5040 priority orders, both complements, all 21 edges passed')
