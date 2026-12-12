from itertools import product, combinations
m=lambda x,y: 0 if not x*y else 1+((x+y-2)%3)
def h(v):
    a,b,c=v
    return m(a,b),m(c,a^b^c)
def add(x,y):return tuple(a^b for a,b in zip(x,y))
u=(1,1,0)
p=lambda z:[k for k in product(range(4),repeat=3) if h(k)==z and h(add(k,u))==z]
print(p((0,1)),p((1,1)))
for x,v in product(p((0,1)),p((1,1))):
 w=add(add(x,v),(2,2,0))
 print(x,v,w,h(w),h(add(w,u)))
