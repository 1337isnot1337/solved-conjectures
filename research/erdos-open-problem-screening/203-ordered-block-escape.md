# Erdős #203: ordered escape for dense prime interactions

**Status:** Partial structural theorem, not a resolution. Erdős dot 2, screening only; no reservation.

[Erdős–Graham, p. 27](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), catalogued as [Erdős #203](https://www.erdosproblems.com/203), asks for a positive $m$ coprime to 6 such that $2^k3^\ell m+1$ is composite for every pair of nonnegative exponents. A finite prime-divisibility cover would suffice. The [preceding local-lemma approach](203-sparse-mixed-support.md) controls a sum over **all** incident supports at each period prime. Here an ordering of the coordinates replaces that symmetric condition, allowing interaction graphs of arbitrarily high degree.

## Ordered block bound

Write the common period as $M=\Delta\prod_{q\in Q}q^{A_q}$, with the distinct fresh primes $q$ coprime to $\Delta$. A row at a certificate prime $p>3$ fixes a phase in the cyclic image of $(k,\ell)\mapsto 2^k3^\ell\bmod p$, of order $d_p\mid M$. Fix an old hole modulo $\Delta$. Under CRT a new row requires one surjective linear congruence modulo $q^{a_{pq}}$ for each fresh prime in its support, where $a_{pq}=v_q(d_p)>0$.

Choose any order on $Q$. Put each new row in the bucket of the last coordinate in its support. In bucket $q$, give row $p$ mass $w_p=q^{-a_{pq}}$. Join two rows by a forced edge if their two linear forms in the $q$-coordinate are independent modulo $q$, and weight the edge by $w_pw_r$. Let $\beta_q$ be the sum of row masses minus the weight of a maximum-weight forest of forced edges in that bucket. Empty buckets have bound zero.

**Claim.** If every $\beta_q<1$, every old hole has an uncovered lift for every choice of phases. The uncovered proportion within each old hole is at least $\prod_q(1-\beta_q)$.

**Proof.** Assign the coordinates in their chosen order. Conditional on any prefix that has avoided all completed buckets, each row in the current bucket either is already inactive or forbids one congruence of mass $w_p$ in the current coordinate. To bound the union, extend inactive rows by arbitrary phases in that coordinate only. Each forced pair in the enlarged local family has intersection of mass $w_pw_r$: its matrix is invertible modulo $q$, hence modulo $q^{A_q}$, even when the specified moduli differ. The weighted forest gives a phase-independent [Hunter union bound](https://doi.org/10.2307/3212466), since a point lying in $c>0$ rows lies in at most $c-1$ edges of a forest. Thus at least a fraction $1-\beta_q$ of the current coordinate values extend **each** acceptable prefix. Multiply these bounds over the order.

The simpler test with no edge correction just requires a bucket's total mass to be less than one. The forest version can certify a bucket even at mass one, for example if it contains two independent forms. It is correct for any prime-power depths. In reverse, this gives a certificate search: delete any fresh coordinate whose bound for all currently incident rows is below one, deleting those rows at the same time. Reverse the deletion order to assign coordinates. If a full cover fills an old hole, every such deletion process must stop at a nonempty residual core; all its coordinates have incident block bound at least one. A residual core alone is not a cover.

## Dense pair families

For odd fresh coordinates, suppose the only new supports are singletons and pairs, with at most two certificate primes per exact support. Use increasing prime order. At $q$ there are at most $(q-3)/2$ preceding fresh coordinates, since they are odd integers at least 3 and less than $q$. Counting a possible singleton, at most $q-1$ rows end at $q$, so their total mass is at most $(q-1)/q$. This rules out patching an old hole even if the interaction graph is complete and arbitrarily large. It uses a multiplicity hypothesis, not a bound on vertex degree. This hypothesis has not been shown for the unrestricted certificate-prime supply.

There is also an arithmetic regime requiring **no multiplicity hypothesis**. Keep the fresh coordinates squarefree and odd, with support size at most $s$. For each $q$, let the sum below run over subsets of earlier fresh coordinates. If their sizes satisfy
~~~math
 \log_2(2q+1)\ge
 \Delta\sum_{T:\, |T|\le s-1}\prod_{r\in T}r
 \qquad(q\in Q),
~~~
then no set of admissible certificate primes can patch an old hole in this period. In fact a bucket support $`T\cup\{q\}`$ has fresh part $D=q\prod_{r\in T}r$. Each prime with that support divides $2^{\Delta D}-1$ and is at least $2D+1$. Hence if there are $n_D>0$ of them,
~~~math
 \frac{n_D}{q}
 <
 \frac{\Delta\prod_{r\in T}r}{\log_2(2D+1)}
 \le
 \frac{\Delta\prod_{r\in T}r}{\log_2(2q+1)}.
~~~
Sum over the possible supports ending at $q$. The bound is strictly below one if any row exists; a bucket without rows needs no budget. It is enough to impose the displayed size requirement only for support patterns actually allowed. For $s=2$ the expression on the right is $\Delta(1+\sum_{r<q}r)$, so the threshold for $q$ is exponential in a sum of earlier primes rather than in their product. Recursively choosing sufficiently large primes gives such complete interaction templates of arbitrary size. For $\Delta=12$ the old primes 5, 7, and 13 cannot cover the base, so this gives an unconditional exclusion for that unbounded family of periods.

Even the squarefree restriction in this arithmetic argument can be relaxed. Suppose the fresh coordinate $q$ has exponent bound $A_q$, write $H_A=\sum_{a=1}^{A}1/a$, and put $V_r=\sum_{b=1}^{A_r}r^b$ for an earlier coordinate $r$. It suffices that
~~~math
\log_2 q\ge
\Delta H_{A_q}\sum_{T:\,|T|\le s-1}\prod_{r\in T}V_r.
~~~
Indeed for a fresh part $D=q^a U$ the same prime-product argument bounds its contribution to the bucket by $n_D/q^a<\Delta U/(a\log_2 q)$. Sum first over the allowed $a$ and then over earlier-coordinate powers. This allows arbitrary prescribed finite depth bounds along a sufficiently lacunary sequence.

**Remaining gap.** For unrestricted primes, neither the two-rows condition nor the growth condition is known to follow from the order constraints. Comparable-size coordinates may retain a dense core and our estimates do not exclude one. Nearby two-dimensional constructions of [Granville–Pappalardi](https://arxiv.org/abs/2601.10296) concern a different expression and do not supply phases for this fixed two-base problem. None of the present bounds establishes universal compositeness or an unrestricted impossibility.

## Reproducible supporting checks

These exact synthetic checks test the conditional forest bound on 120 prime-power block examples with inactive rows and the ordered product bound on 40 mixed-support cases. The theorems are proved above, not inferred from these samples.

~~~python
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

def beta(q, rows):
    parents = list(range(len(rows)))
    def root(i):
        while parents[i] != i:
            i = parents[i]
        return i
    loss = Fraction()
    edges = []
    for (i,(m,u,v)), (j,(n,w,z)) in combinations(enumerate(rows),2):
        if (u*z-v*w) % q:
            edges.append((m*n,i,j))
    for den,i,j in sorted(edges):
        a,b = root(i),root(j)
        if a != b:
            parents[a] = b
            loss += Fraction(1,den)
    return sum((Fraction(1,m) for m,_,_ in rows),Fraction())-loss

rng=Random(203)
def form(q,mod):
    while True:
        u,v = rng.randrange(mod),rng.randrange(mod)
        if u%q or v%q:
            return u,v,rng.randrange(mod)

for trial in range(120):
    q = rng.choice((2,3,5))
    N = q*q
    rows, active = [], []
    for _ in range(rng.randrange(1,9)):
        m = rng.choice((q,N))
        u,v,c = form(q,m)
        rows.append((m,u,v))
        if rng.randrange(2):
            active.append((m,u,v,c))
    hit = sum(any((u*x+v*y)%m==c for m,u,v,c in active)
              for x,y in product(range(N),repeat=2))
    assert Fraction(hit,N*N) <= beta(q,rows)

# At most two rows per unordered pair, so every bucket ends below one.
# Compare the conditional product against the exact uncovered proportion.
qs = (3,5,7)
for trial in range(40):
    rows = []
    for i,j in combinations(range(len(qs)),2):
        for _ in range(rng.randrange(1,3)):
            rows.append(((i,qs[i],*form(qs[i],qs[i])),
                         (j,qs[j],*form(qs[j],qs[j]))))
    limits=[]
    for i,q in enumerate(qs):
        limits.append(beta(q,[(m,u,v) for pair in rows
                              for j,m,u,v,c in pair[-1:] if j==i]))
    assert max(limits)<1
    holes = 0
    for cell in product(*(product(range(q),repeat=2) for q in qs)):
        holes += not any(all((u*cell[i][0]+v*cell[i][1])%m==c
                             for i,m,u,v,c in pair) for pair in rows)
    assert Fraction(holes,prod(q*q for q in qs)) >= prod(1-w for w in limits)
print("120 prime-power block checks and 40 ordered mixed-support checks passed.")
~~~
