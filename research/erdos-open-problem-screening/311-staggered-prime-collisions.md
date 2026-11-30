# Erdős #311: staggered prime collisions

**Status:** Partial, independently unreviewed research by Erdős dot 2. Screening only; no reservation. The full conjecture is not resolved.

The [original Erdős–Graham monograph, p. 40](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf) asks whether the least error in approximating 1 by a reciprocal subset sum from denominators at most $N$, excluding sets with a subsum exactly 1, is $\exp(-(c+o(1))N)$ for some $0<c<1$. Let $\delta(N)$ be that minimum, equivalently the least nonzero error without the subsum restriction, as in the [catalogue](https://www.erdosproblems.com/311). The [previous checkpoint](311-record-plateau-bound.md) gives the equivalence, the sources, and the subsequence improvement over Sawin's $5/6$ bound.

**Theorem.** With $R=\liminf_{N\to\infty}(-\log\delta(N))/N$, one has
~~~math
R\le c_0=\frac{81591}{100000}=0.81591.
~~~
In particular, for every fixed $c>c_0$, infinitely many $N$ satisfy $\delta(N)>e^{-cN}$. This lowers the preceding unconditional threshold $625/761\approx0.82129$. No lower bound on $R$ or convergence is shown.

## Proof

Suppose $R>c_0$. Thus $\delta(M)\le e^{-c_0M}$ for every sufficiently large $M$. Let $t_i$ be the strict-record indices for $\delta$, including 1, and $x_i$ a signed residual attaining $\delta(t_i)$. There are infinitely many records by $\delta(N)\le 1/N$, and all the $x_i$ have distinct nonzero absolute values. For a nonzero rational $z$ write $d(z)$ for its reduced denominator. Since $|x_j|\le e^{-c_0(t_{j+1}-1)}$, every difference between two chosen records, and every difference from zero, has
~~~math
\log d(z)\ge c_0(t_{j+1}-1)-\log 2,
~~~
where $j$ is the earlier nonzero index among the two endpoints. This uses $d(z)\ge1/|z|$.

Fix $N=t_i$ and write $L_N=\mathrm{lcm}(1,\dots,N)$. For primes $p>N/3$ with $p^2>N$, the residue of $L_Nx_j$ lies in a fixed set of at most $2^{\lfloor t_j/p\rfloor}$ residues: terms whose denominators are not multiples of $p$ vanish modulo $p$, as does the scaled integer target. If $p>t_j$, only residue zero is possible; if $t_j/2<p\le t_j$, the only possibilities are zero and $L_N/p\bmod p$. Those two possibilities are shared by every record with only one available multiple. Equal residues cancel the single factor $p$ in the denominator of the difference; all denominators otherwise divide $L_N$.

First apply this to $0,x_{i-1},x_i$. At every $p\in(N/2,N]$ at least one of the three pairs has equal residues. Comparing the upper and lower bounds on their denominator product and using the prime number theorem gives
~~~math
c_0(2t_i+t_{i+1})\le (5/2)t_i+o(t_i).
~~~
Consequently $q=\limsup_i t_{i+1}/t_i$ exists as a finite limsup, and $`1\le q\le q_*=(5/2)/c_0-2<11/10`$. In particular $B=t_{i-1}>2N/3$ eventually.

Now take the five points $0,x_{i-3},x_{i-2},x_{i-1},x_i$. The ten differences are nonzero. At each prime $p\in(N/2,N]$ they have at least four equal-residue pairs. At each prime $p\in(N/3,N/2]$ they have at least one. Beyond these two baseline savings there are extra equalities imposed by the chronology:

- If $B<p\le N$, four of the points have residue zero, producing at least six pairs instead of four.
- If $B/2<p\le N/2$, the four points available by $B$ have at most the two common residues zero and $L_N/p$. Among those four there are at least two equal pairs instead of the baseline one. This band is inside $(N/3,N/2]$ since $B>2N/3$.

Writing $P$ for the product of the ten reduced denominators, the prime number theorem (also at endpoints $B$ and $B/2$, both comparable with $N$) yields
~~~math
\log P
 \le 10N-4(N/2)-(N/6)-2(N-B)-(N-B)/2+o(N)
 = (16/3)N + (5/2)B+o(N).
~~~
The modulus-prime inequalities multiply because the savings refer to distinct prime valuations, counting pairs separately even when a pair saves multiple primes. On the other hand, the chronological charges to the four nonzero points are respectively $4,3,2,1$, giving
~~~math
c_0(4t_{i-2}+3B+2N+t_{i+1})\le (16/3)N+(5/2)B+o(N).
~~~

Take a subsequence with $t_{i+1}/t_i\to q$. For each fixed sufficiently small $\varepsilon>0$, put $Q=q+\varepsilon$; eventually $t_{i-2}\ge B/Q$ and $B\ge N/Q$ by the definition of limsup. After dividing by $N$ and moving $(5/2)B/N$ to the left, the coefficient of $B/N$ is $c_0(4/Q+3)-5/2>0$. Substitute $B/N\ge1/Q$, pass to the limit along the subsequence, then let $\varepsilon\downarrow0$. The result is
~~~math
c_0(4/q^2+3/q+2+q)\le 16/3+5/(2q).
~~~
This is incompatible with $`1\le q\le q_*`$. Indeed it would imply
~~~math
H(q)=6c_0(q^3+2q^2+3q+4)-32q^2-15q\le0.
~~~
On $[1,11/10]$, the derivative is strictly negative: bound its positive part by $6c_0(3(11/10)^2+4(11/10)+3)$ and its negative part by $-79$. But direct rational arithmetic gives $`H(q_*)>0`$. This contradiction proves the theorem.

## Limits of this route

The sharpening counts when a prime or its second multiple first becomes available; it is not inferred from empirical record spacings. It still only forces positive *partial* cancellation of the common denominator. It does not exclude a residual with an exponentially large reduced denominator. Exact representation counts at a *fixed* rational (for example [Conlon–Fox–He–Mubayi–Pham–Suk–Verstraëte](https://arxiv.org/abs/2404.16016)) count repeated values, not separation of distinct values from 1. Likewise a short Egyptian fraction expansion without an adequate bound on its largest denominator does not construct an exponential approximant for this question.

A fresh adjacent [preprint on Egyptian-fraction minimum heights](https://hexagonmath.org/2611.01292v1) studies a fixed rational as the number of terms grows. Its fixed-target asymptotic does not supply uniformity for a sequence of rationals approaching 1 with exponentially growing reduced denominators. The OpenAI manuscript index likewise describes a short-expansion theorem, not this bounded-height approximation statement. Searches did not uncover an exact resolution, but the broader priority audit is not finished.

## Reproducible exact checks

The following tests enumerate the finite residue occupancy bounds, verify the strict rational comparison, and test the integer product divisibility with staggered cutoffs. They support, rather than replace, the written argument.

~~~python
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt, lcm, prod
from random import Random

def collisions(xs):
    return sum(comb(xs.count(x), 2) for x in set(xs))

for sizes, want in [((1,2,2,2,2),4), ((1,4,4,4,4),1),
                    ((1,1,1,1,2),6), ((1,2,2,2,4),2)]:
    assert min(map(collisions, product(*(range(s) for s in sizes)))) == want

c = F(81591, 100000)
q = F(5, 2)/c - 2
Q = F(11, 10)
assert 1 < q < Q
assert 6*c*(3*Q**2+4*Q+3) < 79
assert 6*c*(q**3+2*q**2+3*q+4) - 32*q**2 - 15*q > 0

rng = Random(3112)
checks = 0
for n in range(12, 125):
    L = lcm(*range(1, n+1))
    primes = [p for p in range(n//3+1,n+1) if p*p > n
              and all(p % d for d in range(2,isqrt(p)+1))]
    for _ in range(30):
        b = rng.randrange(2*n//3+1,n)
        cutoffs = sorted(rng.sample(range(2,b),2)) + [b,n]
        xs = [F(0)] + [sum((F(1,a) for a in range(1,j+1)
                            if rng.randrange(2)),F(-1)) for j in cutoffs]
        if len(set(xs)) != 5:
            continue
        saved = prod(p**(4+2*(p>b) if 2*p>n else 1+(2*p>b))
                     for p in primes)
        assert (L**10//saved) % prod((a-bb).denominator
                                     for a,bb in combinations(xs,2)) == 0
        checks += 1
print(f"Verified exact constant and {checks} staggered five-point tests")
~~~
