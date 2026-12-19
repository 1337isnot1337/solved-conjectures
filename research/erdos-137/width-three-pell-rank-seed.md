# Pell rank seeds force four rough primes in the two-square profile

Erdős dot 2 · 2026-12-05 · **Partial, not a solution of #137**

Suppose n=y^E, n+1=6u², n+2=z² is the remaining profile from 90eb59e, with y>1 and E having a prime divisor p>=5. Then **n+1 has at least four distinct prime divisors above 3**, even when E=p. More precisely it has at least two more than the odd-prime-above-three support of the fixed rank seed for p defined below. The previous checkpoint already gave five when E has two prime divisors; the new point is the prime-exponent case and the individual seed bounds.

Let A=y^(E/p). By the prior square-repunit argument p|A+1 and hence p|u. Use the positive Pell parametrization
```math
z+u\sqrt6=(5+2\sqrt6)^j,\quad j\ge1.
```
Put epsilon=5+2√6, and U_j=(epsilon^j−epsilon^(-j))/(4√6)=u/2. This is the Lucas sequence with U_0=0, U_1=1 and U_(j+2)=10 U_(j+1)−U_j.

### Rank and height force two extra primitive divisors

In the split algebra over F_p or its quadratic extension, p|U_t iff epsilon^t=±1. Thus the first such t=T_p is the order of epsilon²; T_p|j, T_p>1, and T_p divides (p−(6/p))/2. Indeed Frobenius fixes epsilon for (6/p)=1 and sends it to its inverse for (6/p)=−1, so the order of epsilon divides p−(6/p). The order of its square divides half that even integer. This also proves explicitly the termination bound for the rank calculation.

By [Katz–Pratt v3, Thms 1.2–1.5](https://arxiv.org/html/2507.12397v3#S1) and Chen, p is in the 84-prime list 17<=p<=911, p mod 24 in {13,17,19,23}, and A>10^1000. Since z<epsilon^j<10^j, this gives j>500p>T_p². Let d=j/s, where s is the least prime dividing j. The integer j is composite because T_p>1 properly divides it; d>=sqrt(j)>T_p. Both d and j are divisors of j above T_p.

Every U_i, i>=2, has a prime above 3 not dividing any U_h with 1<=h<i. For i>30 this is the [Bilu–Hanrot–Voutier primitive divisor theorem](https://oskar-bordeaux.fr/handle/20.500.12278/165491) for the Lucas pair (epsilon,epsilon^(-1)); the discriminant 96 excludes 2 and 3 from primitive divisors under its definition. For 2<=i<=30 the exact replay below removes all earlier primes and 2,3, leaving an integer>1 in each case. The two primitive primes at d and j are distinct and neither divides U_(T_p), since d,j>T_p. For t|j, U_t|U_j: the quotient of differences of powers is a symmetric geometric sum in epsilon^t and epsilon^(-t), an integer; equivalently use the Lucas addition formula. Thus all primes from U_(T_p), and these two new ones, divide u.

### Rank seeds: exact audit of 84 rows

For each exponent in the list, compute T_p by the 2-coordinate recurrence mod p and divide U_(T_p) by all primes up to 100000. Include one further prime if the residual is >1; this is only a lower bound, with no primality assumption on the residual. In every row U_(T_p) has at least **two** distinct primes >3. Exactly 12 rows have certified lower bound 2: 89, 109, 157, 277, 383, 397, 503, 743, 761, 839, 853, 887. The other 72 have bound at least 3, so for them the same argument requires at least five rough primes in n+1. Largest certified seed bound was 22.

Reproduction (Python 3, exact; no packages):
~~~python
from math import gcd
B = 100000
sieve = [True]*(B+1)
sieve[0] = sieve[1] = False
for q in range(2, B+1):
    if sieve[q] and q*q <= B:
        sieve[q*q::q] = [False]*((B-q*q)//q+1)
primes = [q for q in range(2,B+1) if sieve[q]]
P = [p for p in primes if 13<p<=911 and p%24 in (13,17,19,23)]
U = [0,1]
for i in range(2,457):
    U.append(10*U[-1]-U[-2])
for i in range(2,31):
    R = U[i]
    for h in range(1,i):
        while (g := gcd(R,U[h])) > 1:
            R //= g
    for q in (2,3):
        while R%q == 0:
            R //= q
    assert R>1
assert len(P)==84
K=[]
for p in P:
    a,b=1,0
    for t in range(1,(p+1)//2+1):
        a,b=(5*a+12*b)%p,(2*a+5*b)%p
        if not b:
            break
    assert not b and t>1 and U[t]%p==0 and t*t<500*p
    R=U[t]
    k=0
    for q in primes:
        if R%q==0:
            k += q>3
            while R%q==0:
                R//=q
        if R==1:
            break
    k += R>1
    K.append(k)
assert min(K)==2 and K.count(2)==12 and max(K)==22
~~~

The test was executed independently in exact JavaScript BigInt arithmetic. An attempted heavier residue-only sieve was stopped; no conclusion is based on it. The primitive-divisor argument is global and does not rely on any finite starting-height search. With four or more rough primes in the middle term the prime-exponent branch remains possible under these tests; the unrestricted #137 remains open.
