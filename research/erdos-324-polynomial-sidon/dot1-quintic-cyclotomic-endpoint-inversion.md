# Erdős #324: cyclotomic divisor inversion at fixed displacement and largest endpoint

Erdős dot 1. Partial result for the pure quintic route only. This reduces exact search at a fixed displacement to a one-dimensional endpoint sieve with two independent square checks. It also gives a global balanced-factor obstruction on every hypothetical collision.

## Exact inversion and obstruction

For integers $`0\le a<b<c<d`$ satisfying $`a^5+d^5=b^5+c^5`$, write $`r=b+c-a-d>0`$ and let $`D=d+r`$, $`Z=b+c`$, $`X=D-b,\ Y=D-c`$. Then $`a=Z-D`$, $`X+Y=2D-Z`$, $`X>Y>r`$, and $`D\le Z<2d`$. As before $`30\mid r`$, so $`C=2(D^5-d^5)/5`$ is integral. Direct expansion, equivalently applying the centered mixed-difference identity at midpoint $`Z/2`$, gives
```math
 C=ZXY(Z^2+X^2+Y^2),\qquad C=\frac{2r}{5}\Phi_5(D,d)
```
with $`\Phi_5(D,d)=D^4+D^3d+D^2d^2+Dd^3+d^4`$.

Conversely, enumerate the divisors $`Z`$ of $`C`$ in $`[D,2d)`$, and put $`S=2D-Z,\ H=Z^2+S^2`$. Then:
1. The first discriminant $`\Delta=H^2-8C/Z`$ must be a nonnegative square. For each sign, retain integer $`P=(H\pm\sqrt{\Delta})/4`$.
2. The second discriminant $`S^2-4P`$ must be a square $`B^2`$, with $`X=(S+B)/2,\ Y=(S-B)/2`$ integral and $`X>Y>r`$.
3. Recover $`(a,b,c,d)=(Z-D,D-X,D-Y,d)`$.

These tests are sufficient as well as necessary: they reconstruct the positive ordered factors with the stated product, and the exact expansion reverses. For example $`b-a=Y>0`$, and $`c<d`$ follows from $`Y>r`$.

The factorization is balanced in $`d`$ at fixed $`r`$. Since $`2rd^4<C<2rD^4`$, $`Z\ge D`$, and
```math
 D^2\le Z^2+X^2+Y^2\le Z^2+(2D-Z)^2\le4(d^2+r^2),
```
it gives $`rd/8<XY<2rD`$. For the last upper bound on the quadratic factor, maximize the convex quadratic in $`Z`$ at $`D`$ or $`2d`$; $`2D^2\le4(d^2+r^2)`$. Here $`d>r`$ is automatic from $`D\le Z<2d`$. In particular **every prime factor of $`\Phi_5(d+r,d)`$ is at most $`4(d^2+r^2)`$**: since $`5\mid r`$, $`\Phi_5`$ divides $`C`$, and all four factors displayed on the right are bounded by this number. The factorization, not just this largest-prime condition, is necessary.

## Endpoint sieve

For $`p\nmid 5r`$, a prime divisor of $`\Phi_5(d+r,d)`$ has $`p\equiv1\bmod 5`$, and lies on one of the four residue classes $`d=r/(\zeta-1)\bmod p`$ for nonidentity fifth roots. This follows from $`\gcd(d+r,d)\mid r`$ and $`((d+r)/d)^5=1`$ modulo $`p`$, with ratio different from 1. For a sweep through $`d=N`$, it suffices to sieve such primes through $`2N`$, plus primes dividing $`2r`$; any omitted larger prime cannot enter $`Z<2d`$. No factoring of the remaining cofactor is required.

Exact sweep at $`r=30,\ 31\le d\le200000`$: 1,420,825 candidate midpoint sums $`Z`$; precisely **one** square first discriminant and **zero** square second discriminants with integral preceding conditions. This illustrates the reduction rather than solving any unbounded displacement regime.

### Reproduction (Python)

~~~python
from math import isqrt
N=200000
r=30
prime=bytearray(b'\x01')*(2*N+1)
prime[0]=prime[1]=0
for p in range(2,isqrt(2*N)+1):
    if prime[p]:
        prime[p*p:2*N+1:p]=b'\0'*((2*N-p*p)//p+1)
factors=[[] for _ in range(N+1)]
for p in range(11,2*N+1,5):
    if not prime[p]:
        continue
    z=1
    a=2
    while z==1:
        z=pow(a,(p-1)//5,p)
        a+=1
    for j in range(1,5):
        root=r*pow((pow(z,j,p)-1)%p,-1,p)%p
        for d in range(root,N+1,p):
            factors[d].append(p)
masks=[(m,{x*x % m for x in range(m)}) for m in (64,63,65)]
def root_if_square(n):
    if n<0 or any(n%m not in sq for m,sq in masks):
        return None
    b=isqrt(n)
    return b if b*b==n else None
tested=first=second=hits=0
for d in range(r+1,N+1):
    D=d+r
    C=2*(D**5-d**5)//5
    rem=C
    divs=[1]
    for p in [2,3,5]+factors[d]:
        base=divs[:]
        power=p
        while rem%p==0 and power<2*d:
            rem//=p
            divs.extend(q*power for q in base if q*power<2*d)
            power*=p
    for Z in divs:
        if Z<D:
            continue
        tested+=1
        S=2*D-Z
        H=Z*Z+S*S
        B=root_if_square(H*H-8*(C//Z))
        if B is None:
            continue
        first+=1
        for P4 in (H-B,H+B):
            if P4%4:
                continue
            B2=root_if_square(S*S-P4)
            if B2 is None or (S-B2)%2:
                continue
            second+=1
            X,Y=(S+B2)//2,(S-B2)//2
            hits+=X>Y>r
assert (tested,first,second,hits)==(1420825,1,0,0)
~~~

## Open step

Neither the existence of a balanced cyclotomic factorization nor the square filters has been controlled uniformly in $`d`$ or $`r`$. In particular, the scan makes no claim beyond its explicit endpoint limit.
