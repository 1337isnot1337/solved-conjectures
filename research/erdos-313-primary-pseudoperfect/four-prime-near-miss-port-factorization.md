# The near-miss port has no two-prime filling

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This removes all two-prime completions at the specific reported-seed prefix below, not all prefixes or all longer completions.

The [seed-adapted scan](four-prime-template-seed-adapted-gaps.md) left one ordered integer tuple at t=1806. Its first two candidates 1831 and 132347 are primes (trial division), and the port after them is (V,h)=(437643206742,1889). To fill any port (V,h) with two positive integer denominators r,s, the equation is equivalent to

    (hr−V)(hs−V)=V²+h,    hr−V>0, hs−V>0.

Hence all possibilities are divisor pairs, with both divisors congruent to −V modulo h. This removes the previous terminal-gap bound at this port entirely.

The full norm factorization is

    V²+h = 11 · 7699 · 2261587412856698677.

The first two factors are trial-division primes. The last factor N has N−1=2²·3²·461·44867·3037266643, with all those factors prime by trial division. Base 5 has 5^(N−1)=1 mod N and gcd(5^((N−1)/p)−1,N)=1 for every prime p in the displayed factorization. This is a full-factorization Pocklington certificate. Among the eight divisors of V²+h the only two in the required class are 84689 and its complement 2261587412856698677. They yield the same unordered pair:

    231679879 = 179 · 1294301,
    1197240789041771 = 17 · 131 · 1531 · 351144683.

Both denominators are composite. There is no two-prime filling.

## Reusing any of the factors with three primes also fails

In any filling each prime must be strictly greater than V/h, since its positive reciprocal must be strictly less than the port residual h/V. Of the prime factors of the two failed denominators, only a=351144683 passes this threshold. Its primality and all smaller factors were checked by trial division. It can be placed first without loss of generality if a filling reuses it, regardless of the natural ordering. The port then becomes (U,j)=(V·a,h·a−V)=(153676085098523052786,225669099445). Again a two-prime finish is equivalent to the divisor test, but now the full factorization is

    U²+j = 227 · 479 · 1747 · 4273
           · 355355719 · 487164653 · 168068501981.

Each factor is prime by trial division. None of the 128 divisors is 18905390404 mod j, the required residue −U mod j. Therefore there is no three-prime filling of (V,h) containing any prime factor of the original two composite denominators. A three-prime filling using other primes is not ruled out.

## Reproducible checks

~~~python
from math import gcd, isqrt, prod

def trial(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def divisors(fs):
    ds=[1]
    for p in fs:
        ds += [p*d for d in ds]
    return ds

V,h=437643206742,1889
N=2261587412856698677
G=[2,3,461,44867,3037266643]
assert 6*prod(G)==N-1 and all(map(trial,G))
assert pow(5,N-1,N)==1
assert all(gcd(pow(5,(N-1)//p,N)-1,N)==1 for p in G)
F=[11,7699,N]
assert all(map(trial,F[:2])) and prod(F)==V*V+h
assert [x for x in divisors(F) if (V+x)%h==0]==[84689,N]

A=[179,1294301]
B=[17,131,1531,351144683]
assert all(map(trial,A+B))
assert [(V+c)//h for c in [84689,N]]==[prod(A),prod(B)]
assert [p for p in A+B if p*h>V]==[351144683]
U,j=V*B[-1],h*B[-1]-V
F=[227,479,1747,4273,355355719,487164653,168068501981]
assert prod(F)==U*U+j and all(map(trial,F))
assert not [x for x in divisors(F) if (U+x)%j==0]
~~~
