from itertools import combinations
D = ((5,5,4,1,1),(-1,3,0,3,7),(5,1,-4,5,1))
assert all(sum(x*x for x in row) == 68 for row in D)
assert all(sum(x*y for x,y in zip(a,b)) == 20 for a,b in combinations(D,2))
assert all(len(set(c)) > 1 for c in zip(*D))
for x in range(3):
    for y in range(3):
        assert (x*x-5*y*y)%3 != 0 or (x,y) == (0,0)
print('Verified rational Gram witness and nine residue pairs.')
from fractions import Fraction as F
v, k = 157, 13
a, b = F(285,2191), F(-1,7)
X = (F(3625,2191), F(11,7), F(669,313),F(669,313))
Y = (F(24,7),F(10,7),0,0)
assert k*a + 2*X[0] == k*b + 2*Y[0] == 5
assert v*a*a + sum(x*x for x in X) == v*b*b + sum(y*y for y in Y) == 17
assert v*a*b + sum(x*y for x,y in zip(X,Y)) == 5
assert all(len(set(c)) > 1 for c in zip((2,0,0,0),X,Y))
print('Verified all rational border coefficients for the exact order-12 dimensions.')
