from fractions import Fraction as F
from itertools import product

gens = [(0,0,1), (1,1,0), (1,0,1), (2,1,0), (0,1,1), (2,0,1)]
bound = 26
seen = {(0,0,0)}
queue = [(0,0,0)]
for a,b,c in queue:
    for x,y,z in gens:
        w = (a+x,b+y,c+z)
        if w[1] <= bound and w[2] <= bound and w not in seen:
            seen.add(w)
            queue.append(w)
expected = {(a,b,c) for b,c in product(range(bound+1), repeat=2)
            for a in range(max(0,b-c),2*(b+c)+1)}
assert seen == expected
whole = F(87,28)-F(240,209)-1
P, T = F(1,4), F(17,55)
R = whole-P-T
assert whole == F(5611,5852)
assert whole < F(960,1000)
assert R < F(401,1000)
assert whole-P < F(710,1000)
assert whole-T < F(651,1000)
all_two = F(87,28)-2
assert all_two == F(31,28)
assert all_two-P == F(6,7)
assert all_two-F(2,5) == F(99,140)
assert F(7,5)*(whole-P) < 1
assert F(3,2)*(whole-T) < 1
assert F(5,4)*max(whole-P,whole-T) < 1
assert R+all_two/2 < 1
assert R+whole/2 < 1
assert (1+whole)/2 < 1
assert F(1,4)+all_two/2 < 1
assert F(1,2)+all_two/2-min(F(1,8),F(1,10)) < 1
print(f"{len(seen)} monoid triples checked; all rational contradictions pass.")
