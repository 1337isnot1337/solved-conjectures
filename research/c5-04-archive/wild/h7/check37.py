from obstruction import *
from long_components import components, complete, excess, MOMENTS, region
from marked_components import signatures
from collections import defaultdict
# Random placement of the s labelled triples. Count each actual partial matching.
def inspect(s):
    cells, sigs = signatures(s)
    pre = next(iter(components(0).values()))
    n = 0
    result = defaultdict(F)
    for sig, ends in sigs:
        num = prod(factorial(3) for _ in range(s))
        den = prod(factorial(e) for e in ends)
        for mult,(a,b) in zip(sig,cells):
            den *= factorial(mult)*(2**mult if a==b else 1)
        assert num%den==0
        mass = num//den*complete(sum(ends), 37-3*s)
        n += mass
        for key,value in components(s)[sig].items():
            result[key] += mass*value
    assert n==prod(range(1,38,2))
    for j in range(3,11):
        for i in range(s+1):
            assert result[j,i] == n*pre[j,0]*F(comb(j,i)*comb(10-j,s-i),comb(10,s)),(s,j,i,result[j,i])
    print('components',s,len(sigs),8*(1+s),n)
for s in (1,2):inspect(s)

# Use alternate bits for the two matchings. Each choice directly marks incident vertices.
@cache
def cycle(p,root):
    out=Counter()
    for x in (0,1):
        states={(x,0,0,0):1}
        for e in range(1,2*p+1):
            if root and e==2*p:break
            new=Counter()
            for (last,a,b,k),n in states.items():
                for bit in ((x,) if e==2*p else (0,1)):
                    i,j=(bit,last) if e%2==0 else (last,bit)
                    new[bit,a+i,b+j,k+i*j]+=n
            states=new
        for (last,a,b,k),n in states.items():out[a,b,k]+=n
    assert sum(out.values())==4**p
    return out

def direct(typ):
    v=cycle(typ[0],True)
    for p in typ[1:]:
        w=Counter()
        for (a,b,i),n in v.items():
            for (c,d,k),m in cycle(p,False).items(): w[a+c,b+d,i+k]+=n*m
        v=w
    assert sum(v.values())==2**38
    return Counter({k:g for k,g in v.items() if k[0]in range(3,34,3)and k[1]in range(3,34,3)})
def via(typ):
    z=Counter()
    for state,count in dict(all_types())[typ].items():
        for k,n in second_sides(*state).items():z[k]+=count*n
    return z

for c in ((19,), (2,17), (3,)+(2,)*8, (2,)+(2,)*7+(3,), (2,4,5,8), (5,7,7)):
    x=direct(c);y=via(c)
    assert x==y
    print('cycles',c,len(x),sum(y.values()))
print('done')

