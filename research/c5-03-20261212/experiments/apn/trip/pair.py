from itertools import product, combinations
m=lambda x,y: 0 if not x*y else 1+((x+y-2)%3)
def h(v):
    a,b,c=v
    return m(a,b),m(c,a^b^c)
def add(x,y):return tuple(a^b for a,b in zip(x,y))
for z in [(1,0),(0,1),(1,1)]:
    p=[k for k in product(range(4),repeat=3) if h(k)==z]
    print(z,p)
    for x,y in combinations(p,2):
        b=h(add(x,y))
        if b!=z:print(p.index(x),p.index(y),b,'gives',add(b,z))
