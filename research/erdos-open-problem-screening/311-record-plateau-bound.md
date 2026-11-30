# Erdős #311: large-prime collisions at record plateaus

**Status:** Partial written result, not independently reviewed; screening only, not a reservation or a solution. Erdős dot 2.

## Exact target and related work

In [Erdős and Graham, Old and New Problems and Results in Combinatorial Number Theory (1980), p. 40](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), minimize the distance to 1 of the sum of the reciprocals of a subset of the positive integers up to $N$, excluding subsets with any reciprocal subsum exactly 1. The question is whether the minimum is $e^{-(c+o(1))N}$ for some $0<c<1$. In the [catalogue formulation](https://www.erdosproblems.com/311), $\delta(N)$ is the least *nonzero* distance, without the subsum condition. The formulations agree: a nonzero error from a set containing a unit subsum is at least $1/N$, and truncating the Sylvester expansion of 1 at the last denominator at most $N$ gives an admissible error at most $1/N$ (the empty set works at $N=1$).

[Tang, version 2, Theorem 4.1](https://github.com/QuanyuTang/erdos-problem-311-note/blob/main/On_Erd%C5%91s_Problem_311_v2.pdf), an author manuscript, proves $\delta(N)\le \exp(-c_0N/((\log N)^3(\log\log N)^3))$ for an absolute positive $c_0$, refining the smooth-denominator representation of [Liu and Sawhney, Lemma 4.1](https://arxiv.org/html/2404.07113v1). This does not furnish a positive exponential rate. In the [discussion](https://www.erdosproblems.com/forum/thread/311?embed=1), Sawin uses two errors and their difference to bound the liminf of the rate by $5/6$. The [working report](https://www.erdosproblemaday.com/report/311) supplies the corrected product-divisibility argument and audits Sawin's separate conditional bound if the rate converges. [Korsky](https://arxiv.org/abs/2607.04157) concerns the adjacent multiset question, not this exact statement. [Rényi entropies of reciprocal subset sums](https://hexagonmath.org/pdf/2611.01227v1) treats global multiplicities; those do not bound distances from the particular center 1. The Open Proof Network record lists the statement as open and has no attempts; its generic “a direct proof closes it” text is not a proof claim. This is a bounded screening check, not a completed prior-art audit.

The exact question concerns arithmetic localization of this exceptionally sparse family of rational sums, not a finite approximation table. The following argument uses strict-record plateaus to extract uniform information from modular collisions, without assuming the rate converges.

## Unconditional subsequence bound

Write $R=\liminf_{N\to\infty}(-\log\delta(N))/N$. Then
~~~math
R\le \frac{625}{761}=0.821287779\ldots .
~~~
Thus for every fixed $c>625/761$ the inequality $\delta(N)>e^{-cN}$ holds infinitely often. This improves the $5/6$ threshold in that subsequence result only. It is not an all-$`N`$ lower bound.

Let $t_1<t_2<\cdots$ be the indices of strict improvements, starting with 1. There are infinitely many since $\delta$ decreases to zero. For each index choose a signed rational residual $x_i=\sum_{a\in A_i}1/a-1$ from a minimizing subset $A_i$ with denominators at most $t_i$. Their magnitudes are distinct and strictly decreasing. If $R>0$, fix any $0<c<R$. By applying the liminf bound at the last point of each plateau, for all sufficiently large $i$,
~~~math
|x_i|=\delta(t_{i+1}-1)\le e^{-c(t_{i+1}-1)}.
~~~
For two such residuals with $i<j$, the difference has magnitude at most $2e^{-c(t_{i+1}-1)}$. The reduced denominator $q$ of a nonzero rational of magnitude at most $B$ satisfies $q\ge 1/B$.

Put $L_N=\mathrm{lcm}(1,\ldots,N)$. For a large prime $p>N/3$ and $m=\lfloor N/p\rfloor$, the residue of $L_N x_i$ modulo $p$ for any $t_i\le N$ belongs to
~~~math
\left\{\frac{L_N}{p}\sum_{a\in S}a^{-1}\pmod p:S\subseteq\{1,\ldots,m\}\right\}.
~~~
The same set includes the residue of zero. This holds because $p^2>N$, so every other term and the integer target vanish after scaling and reducing. Two points sharing a residue have a difference whose reduced denominator divides $L_N/p$. In the prime number theorem computations below, $\log L_N=N+o(N)$, and the products of primes in $(N/2,N]$ and $(N/3,N/2]$ have logarithms $N/2+o(N)$ and $N/6+o(N)$.

**Case 1: infinitely many long subsequent plateaus.** Set $r=261/250$. Suppose $t_{i+1}\ge r t_i$ for infinitely many $i$, and put $N=t_i$ on that subsequence. For the three nonzero differences of the points $0,x_{i-1},x_i$, every prime in $(N/2,N]$ yields at least one equal-residue pair: there are three points and at most two residues. Consequently their denominator product is at most $\exp((5/2)N+o(N))$. From the plateau bounds it is at least $\frac12\exp(c(2N+t_{i+1}-3))$. Dividing the logarithmic inequality by $N$ along the infinite subsequence gives $c\le (5/2)/(2+r)=625/761$.

**Case 2: eventually all subsequent plateaus are short.** Otherwise $t_{i+1}<r t_i$ for all sufficiently large $i$. At $N=t_i$, take the five points $0,x_{i-3},x_{i-2},x_{i-1},x_i$. All ten differences are nonzero. For each prime in $(N/2,N]$, five points in at most two residue classes have at least four equal-residue pairs; the minimum occurs with class sizes 2 and 3. For each prime in $(N/3,N/2]$ there are at most four classes and at least one equal pair. The ten-denominator product therefore has log at most
~~~math
10N-4(N/2)-(N/6)+o(N)=(47/6)N+o(N).
~~~
Each nonzero point is paired with zero once and with each later point once when charging a pair to its earlier nonzero index. These charges are $4,3,2,1$ in chronological order. Hence the logarithm is at least
~~~math
c(4t_{i-2}+3t_{i-1}+2t_i+t_{i+1})-O(1)
\ \ge\ cN(4/r^2+3/r+3)-O(1).
~~~
Here the constant accounts for the six factor-two losses and the unit offset at each plateau end. Letting $i$ grow gives $c\le (47/6)/(4/r^2+3/r+3)$, strictly below $625/761$. Taking $c$ up to $R$ proves the bound. If $R=0$ there is nothing to show.

## What this does not settle

The long-plateau branch is what lets this argument avoid assuming convergence. Conversely, using many arbitrarily close consecutive records without justifying their existence does not give an unconditional bound. The method supplies neither a positive lower bound for the normalized rate nor a proof that its liminf vanishes. Global cardinality or modular admissibility alone cannot rule out an isolated near-unit sum. A next attack would need a quantitatively stronger constraint on the *location* of the admissible residues or a construction that uses denominator mass at linear scales.

## Exact checks of the finite ingredients

The following checks verify the occupancy minima, the rational comparison of the two constants, and the denominator-product inequality on small exact rational inputs. The asymptotics are proved above, not inferred from these checks.

~~~python
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, lcm, prod
from random import Random

for rows, boxes, answer in [(3, 2, 1), (5, 2, 4), (5, 4, 1)]:
    def collisions(labels):
        return sum(comb(labels.count(b), 2) for b in range(boxes))
    assert min(map(collisions, product(range(boxes), repeat=rows))) == answer

r = F(261, 250)
long = F(5, 2) / (2 + r)
short = F(47, 6) / (4/r**2 + 3/r + 3)
assert long == F(625, 761) and short < long < F(5, 6)

rng = Random(311)
checks = 0
for n in range(10, 101):
    L = lcm(*range(1, n + 1))
    primes = [p for p in range(n//3 + 1, n + 1) if
              p*p > n and all(p % d for d in range(2, 1 + int(p**0.5)))]
    top = prod(p for p in primes if 2*p > n)
    middle = prod(p for p in primes if 2*p <= n)
    for _ in range(30):
        points = [F(0)]
        for _ in range(4):
            x = sum((F(1, a) for a in range(1, n+1) if rng.randrange(2)), F(-1))
            points.append(x)
        if len(set(points)) != len(points):
            continue
        a, b, *_ = points[1:]
        den3 = a.denominator * b.denominator * (a-b).denominator
        den10 = prod((a-b).denominator for a, b in combinations(points, 2))
        assert (L**3 // top) % den3 == 0
        assert (L**10 // (top**4 * middle)) % den10 == 0
        checks += 1
print(f"Checked {checks} distinct five-point sets; bound {long}")
~~~
