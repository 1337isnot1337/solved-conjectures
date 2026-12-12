# Arbitrary logarithmic savings from the same hypothesis

Use the [density theorem and its notation](README.md). In fact its
conclusion under $`E(X)=o(X^\sigma)`$ and $`B(X)>0`$ for some $X$ is
```math
 |[1,X]\setminus A|\ll_{A,q,D} \frac{X}{(\log X)^D}
 \qquad\text{for every fixed }D>0.
```
In particular the reciprocals of **all** the holes have finite sum.

The qualitative density result supplies one ingredient below. The
quantitative step uses other block lengths in addition to $q$ and 3.

## Descending through powers of $q$

Fix an integer $N$ tending to infinity and a positive integer $d$.
Put $`P=N^d`$. We work with Lebesgue measure in $`1\le t\lt q`$,
writing
```math
 F_j(t)=b_{\lfloor q^j t\rfloor}.
```
We show that the measure of $`F_N(t)=1`$ is $`O_{A,q,d}(P^{\sigma-1})`$.

From [the first descent inequality](README.md#1-the-two-scales),
a missing term at level $j$ forces one for the integer index divided
by $q$ and rounded down at level $j-1$, unless an error occurs.
Among indices at most $Z$ the number of error indices is $`O_q(1+E(Z+q))`$.

Here is a useful uniform consequence. For levels
$`N/2\le j\le N`$ and integers $`1\le w\le 2P`$, consider the indices
within $`10N`$ of $`q^j t/w`$. Apart from a set of $t$ of measure
$`O_{A,q,d}(\exp(-c_q N))`$, **none** is an error index. In the same
range there are no outside holes within $`10qN`$ of
$`q^{j+1}t/w`$. In each test there are at most
$`O_{A,q}((q^j/w)^\sigma)`$ possible exceptions in the range swept out
and each costs measure $`O_q(Nw/q^j)`$. Summing the resulting estimates
over the polynomially many tests proves both statements.
We may also exclude $t$ for which any $`q^j t/w`$ in the test is within
$`q^{-\sqrt N}`$ of an integer. This costs
$`O_{q,d}(N^{d+1}q^{-\sqrt N})`$ in measure, by counting the unit cells.

## A division by an odd number

Set $s=4d$ and
$`j_i=N-i\lfloor N/(3s)\rfloor`$ for $`0\le i\le s`$.
For each $`1\le i\le s`$ take the integer levels $u$ in the middle
third of $`[j_i,j_{i-1}]`$. Outside a set of measure smaller than
every fixed inverse power of $N$, for each $w$ as above and each
positive odd $`a\le N^{1/3}`$ one can choose such a $u$ with
```math
 2\lfloor q^u t/w\rfloor+1\equiv0\pmod a .
```

To justify this, sample $u$ in the indicated third at spacings
$`l=\lceil\log_q(2N^{1/3})\rceil`$, starting after one such spacing.
Within each whole cell on which $`\lfloor q^{u-l}t/w\rfloor`$ is fixed,
there are $`q^l`$ equal subcells giving consecutive integers at level $u$.
At least the fraction $`1/(2a)`$ satisfy the congruence because $a$ is
odd. All earlier tests for this $w,a,i$ are constant on that parent
cell. One may enlarge $`[1,q)`$ to whole cells at the first parent
level, with bounded total length. Iteration bounds the exceptional
measure for the fixed test by
$`O_q(\exp(-c_{q,d}N^{2/3}/\log N))`$. Sum over $i,w,a$.

Now assume that $`wa\le2P`$ and $`F_{j_{i-1}}(t/w)=1`$. Descend
by $q$ to the chosen level $u$. There are no errors in this descent.
The missing integer
```math
 n=q\lfloor q^u t/w\rfloor+m
```
is divisible by $a$. The $a$ consecutive integers centered at $n/a$
are positive and sum to $n$, so at least one is a hole. Its distance
from $`q^{u+1}t/(wa)`$ is at most $`a/2+q`$. By the outside-hole
exclusion this hole is $`qb+m`$ for an index $b$ with
$`|b-q^u t/(wa)|\le 3N`$.

Successively round $b$ down after dividing by $q$, down to level
$j_i$. The indices stay within $`3N+1`$ of $`q^j t/(wa)`$ and thus
encounter no error. At the last level
```math
 \left|\frac{b}{q^{u-j_i}}-\frac{q^{j_i}t}{wa}\right|
 \le 3N q^{-(u-j_i)}\lt q^{-\sqrt N}
```
for large $N$. The two quantities have the same floor by the
boundary exclusion. We have proved
```math
 F_{j_{i-1}}(t/w)=1\ \Longrightarrow
 \ F_{j_i}(t/(wa))=1.
```
This includes $a=1$. All the exceptional sets were chosen
simultaneously, independently of which factorizations we use.

## Enough multipliers

There are $`\gg_d P`$ distinct odd integers $p$ in $`[P,2P)`$ that
factor into $s$ positive integers at most $`N^{1/3}`$.
For a proof, put $r=s-1$ and take the product $v$ of $r$ primes
in the range
```math
 N^{1/4}\le \ell\le N^{1/4+1/(8r)}.
```
The sum of the reciprocals of these primes stays bounded below by a
positive constant depending only on $d$. Indeed
[Mertens' first theorem](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/)
gives a sum of $`(\log\ell)/\ell`$ over this range equal to
$`(\log N)/(8r)+O(1)`$, and $`\log\ell\le\log N`$. We have $`N^{d-1/4}\le v\le N^{d-1/8}`$.
Complete the product with any odd integer in $`[P/v,2P/v)`$.
There are $`\gg P/v`$ choices and each is at most $`N^{1/3}`$ for
large $N$. Summing over the ordered prime tuples gives
$`\gg_d P`$ products counted with multiplicity. Each resulting integer
has at most $`4d+4`$ prime factors of size at least $`N^{1/4}`$,
with multiplicity, so the number of tuples giving it is bounded
in terms of $d$.

Write $`\mathcal P`$ for this set of multipliers. Apply the division
step successively to the $s$ factors of each $p$, starting with $w=1$.
Outside the discarded set,
```math
 F_N(t)=1\ \Longrightarrow\ F_{j_s}(t/p)=1
 \quad\text{for every }p\in\mathcal P .
```

## Returning to a polynomial scale

Put $`J=\lceil 2\log_q P\rceil`$. For a fixed $p$ the measure of $t$
for which an error can occur when descending the indices
$`\lfloor q^jt/p\rfloor`$ from level $j_s$ to $J$ is
```math
 \ll_{A,q}\sum_{j>J}(q^j/p)^\sigma\,p/q^j
 \ll_{A,q}P^{\sigma-1}.
```
This time we count errors **on average** over $p$.

For each fixed $t$, the indices $`\lfloor q^Jt/p\rfloor`$ as
$`p\in\mathcal P`$ varies are $`O_q(P)`$ and have bounded multiplicity.
Indeed $`q^Jt/p`$ drops by at least $`1/4`$ between successive integers
in $`[P,2P)`$. The qualitative theorem gives $`o(P)`$ holes in $R$
up to $`O_q(P)`$. Thus for all large $N$ at least half the multipliers
satisfy $`F_J(t/p)=0`$, uniformly in $t$.

Consequently a $t$ with $`F_N(t)=1`$ outside the initial exceptional
set must encounter an error in the final descent for at least half
the multipliers. Integrate this assertion and use the preceding
average bound to obtain the required $`O_{A,q,d}(P^{\sigma-1})`$
measure estimate.

This bounds the fraction of holes in $R$ for indices from $`q^N`$
to $`q^{N+1}-1`$ by $`O_{A,q,d}(N^{-d(1-\sigma)})`$. Take
$`d(1-\sigma)>D`$, sum over the geometric intervals, and add the
outside holes. The reciprocal-sum claim follows by taking $D>1$.
