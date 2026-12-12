"""Twist y^2 = 1+a*x^6 over F_(p^2), CRT coordinates from elliptic quotients."""
from hashlib import sha256
from itertools import combinations_with_replacement
from math import gcd
from sys import argv
p = int(argv[1]) if len(argv)>1 else 41
q=p*p
d=next(t for t in range(2,p) if pow(t,(p-1)//2,p)==p-1)
def add(x,y):
    return (x+y)%p+p*((x//p+y//p)%p)
def neg(x):
    return (-x)%p+p*((-(x//p))%p)
def mul(x,y):
    u,v=x%p,x//p
    a,b=y%p,y//p
    return (u*a+d*v*b)%p+p*((u*b+v*a)%p)
def power(x,n):
    prod=1
    while n:
        if n%2: prod=mul(prod,x)
        x=mul(x,x)
        n//=2
    return prod
def inv(x):
    assert x
    a,b=x%p,x//p
    return mul(a+p*((-b)%p),pow((a*a-d*b*b)%p,-1,p))
a=next(x for x in range(2,q) if power(x,(q-1)//2)!=1 and power(x,(q-1)//3)!=1)
squares={mul(x,x):x for x in range(q)}
def points(c,e):
    for x in range(q):
        z=add(mul(c,power(x,e)),1)
        if z in squares:
            y=squares[z]
            yield x,y
            if y: yield x,neg(y)
def ecadd(P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    u,v=Q
    if x==u and add(y,v)==0: return None
    slope=mul(add(v,neg(y)),inv(add(u,neg(x)))) if x!=u else mul(mul(3,mul(x,x)),inv(add(y,y)))
    s=add(mul(slope,slope),neg(add(x,u)))
    t=add(mul(slope,add(x,neg(s))),neg(y))
    return (s,t)
def logs(c,n):
    for x in range(q):
        z=add(power(x,3),c)
        if z not in squares: continue
        g=x,squares[z]
        rows={None:0}
        u=g
        while u is not None:
            rows[u]=len(rows)
            u=ecadd(g,u)
        if len(rows)==n:return rows
    raise ValueError('not cyclic',p,c,n)
r=q-p+1
s=q+p+1
M=r*s
assert M==q*q+q+1 and gcd(r,s)==1
left,right=logs(mul(a,a),r),logs(a,s)
def image(x,y):
    U=left[(mul(a,mul(x,x)),mul(a,y))]
    V=right[(power(inv(x),2),mul(y,power(inv(x),3))) if x else None]
    return U+r*(((V-U)*pow(r,-1,s))%s)
C=set(image(x,y) for x,y in points(a,6))
print('p,q,d,a,N,C',p,q,d,a,M,len(C),flush=True)
assert len(C)==q+1 and 0 not in C
assert C=={M-x for x in C}=={(q*x)%M for x in C}
def orbit(x): return (x,q*x%M,q*q*x%M)
def check(k):
    if k==0: U={x for x in C if sum(orbit(x))==M}
    else:
        U=set()
        for x in C:
            w=set(orbit(x))
            v={M-y for y in w}
            if x==min(w|v):
                U.update(w if sha256(f'{x} {k}'.encode()).digest()[0]%2 else v)
    assert len(U)*2==len(C)
    A=U|{0}
    P={(x+y)%M for x,y in combinations_with_replacement(A,2)}
    assert len(P)==len(A)*(len(A)+1)//2
    assert C<=P
    P-=A
    assert P.isdisjoint((M-x)%M for x in P)
    buf=bytearray((M+7)//8)
    for z in P: buf[z//8]|=1<<(z%8)
    bits=int.from_bytes(buf,'little')
    mask=(1<<M)-1
    levels=[0]*4
    for x in U:
        carry=((bits<<x)|(bits>>(M-x)))&mask
        for j in range(len(levels)):
            levels[j],carry=levels[j]|carry,levels[j]&carry
    print(k,'excess holes',[M-l.bit_count()-len(C) for l in levels],flush=True)
    assert all(((levels[0]>>x)&1)==0 for x in C)
    if k==0:
        ordinary={x+y for x,y in combinations_with_replacement(A,2)}
        holes={x for x in C if x not in ordinary}
        print('ordinary unpaired',len(holes),flush=True)
        print('samples',sorted(U)[:10],sorted(U)[-4:],flush=True)
        open(f'cyclic/U{p}.txt','w').write(' '.join(map(str,sorted(U)))+'\n')
for k in (0,1):
    check(k)
