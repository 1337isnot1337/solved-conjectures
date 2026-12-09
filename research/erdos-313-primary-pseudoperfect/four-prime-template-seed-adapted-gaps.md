# Seed-adapted gap search on the eleven reported starts

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). After the [nine fixed templates failed](four-prime-template-retained-three.md), this search chose gaps independently at each starting number. It does not rule out large gaps, other degree patterns, or general extensions.

For an even starting seed t, a sorted four-prime extension in the (1,2,4,8) shape with d,h,c>1 has

    p=t+d, D=tp, q=(D+h)/d, V=Dq,
    r=(V+c)/h, s=(Vr+1)/c.

From the [reciprocity restriction](four-prime-single-quadratic-nested-chain.md), enumerate h≡−D mod d and h≡1 mod 4 in a single progression of step 4d. After q passes the filters, enumerate c≡−V mod h and c≡d mod 4 with step 4h, then require c|V²+h. The complementary divisor c'=(V²+h)/c represents swapping the terminal candidates: c | V²+h and c≡−V modulo h, together with gcd(V,h)=1, imply c'≡−V modulo h. In fact hr=V+c and hs=V+c'. Thus imposing r<s is exactly imposing c<c', and avoids duplicate orderings in an unbounded divisor search.

## Exact rectangular search

The box was 1<d≤99,999, 1<h≤100,001 and 1<c≤1,000,001, on the eleven starting integers in the [seed audit](four-prime-template-retained-three.md), including Wang's two examples and Martins's second ten-factor example. Exact trial divisibility through 997 and strong base tests 2,3,5,7,11,13,17,19,23,29,31,37 were used only to discard provably composite candidates. Treating every passing value as a possible prime is safe even above deterministic primality bounds, because the search returned none and never assumed the converse implication.

There were 61,210 p candidates passing gcd and the one-sided prime tests; 103,071 q candidates after ordering and seed coprimality, of which 28,865 passed the prime tests. There were 630,522 c congruence checks, 13 exact divisions of V²+h, and one remaining ordered seed-coprime r,s pair. It came from

    t=1806, (d,h,c)=(25,1889,84689),
    (p,q,r,s)=(1831,132347,231679879,1197240789041771).

But r=179·1294301, so the box has no four-prime output. The failed r is an explicit compositeness certificate. The code below reproduces the critical counts using the source-listed starts.

~~~python
from math import gcd,isqrt
seeds = [2,6,42,1806,47058,2214502422,52495396602,
         8490421583559688410706771261086,5998279018951962402,
         35979351189199316534587473905773572006,
         2318487344461212044808266715505249967391337588451045543300838]
primes = [p for p in range(2,998)
          if all(p%d for d in range(2,isqrt(p)+1))]
def passes(n):
    if n<2:
        return False
    for p in primes:
        if n%p==0:
            return n==p
    u,e=n-1,0
    while u%2==0:
        u//=2
        e+=1
    for a in primes[:12]:
        x=pow(a,u,n)
        if x in (1,n-1):
            continue
        for _ in range(e-1):
            x=x*x%n
            if x==n-1:
                break
        else:
            return False
    return True

counts=[0]*7
for t in seeds:
    for d in range(3,100000,2):
        p=t+d
        if gcd(t,d)!=1 or not passes(p):
            continue
        counts[0]+=1
        D=t*p
        h=(-D)%d
        while h%4!=1:
            h+=d
        if h<=1:
            h+=4*d
        for h in range(h,100002,4*d):
            q=(D+h)//d
            if q<=p or gcd(t,q)!=1:
                continue
            counts[1]+=1
            if not passes(q):
                continue
            counts[2]+=1
            V=D*q
            c=(-V)%h
            while c%4!=d%4:
                c+=h
            if c<=1:
                c+=4*h
            for c in range(c,1000002,4*h):
                counts[3]+=1
                if (V*V+h)%c:
                    continue
                counts[4]+=1
                r=(V+c)//h
                s=(V*r+1)//c
                if not q<r<s or gcd(t,r*s)!=1:
                    continue
                counts[5]+=1
                if passes(r) and passes(s):
                    counts[6]+=1
assert counts==[61210,103071,28865,630522,13,1,0]
~~~

The main unbounded bottleneck is selecting a divisor of V²+h in the prescribed congruence class with two prime terminal values. The bounded scan does not attack that bottleneck at its natural scale.
