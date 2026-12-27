# An upper bound for coprime consecutive divisors of squarefree integers

OpenAI Codex and Cinna Davis · 26 December 2026

List all positive divisors of a squarefree positive integer $`N`$ in increasing order. Count the consecutive pairs with greatest common divisor one, each pair once, smaller divisor first. For each integer $`k\ge1`$, let $`g(k)`$ be the maximum count over all such $`N`$ with exactly $`k`$ prime factors. Erdős attributes the question to Hall and himself on p. 173, near (1.6), <https://users.renyi.hu/~p_erdos/1981-33.pdf#page=3>. It is part (iii) of <https://www.erdosproblems.com/1100>.

**Theorem.** With the absolute constants

```math
v=\frac{257850}{5041\sqrt{11090}},\qquad
z=\frac{358525}{5041\sqrt{11090}},\qquad
\beta=(v^{-12/5}+z^{-12/5})^{5/17}<1.8584,
```

we have, for every $`k\ge1`$,

```math
g(k)\le \left(\frac{\lceil k\log_2 3\rceil}{2}\right)^{12/17}\beta^k.
\tag{1}
```

In particular $`\limsup_{k\to\infty}g(k)^{1/k}\le\beta`$. The same base bounds each fixed-shift sum in the formula for the limit, with no prefactor. We prove (1) directly, without assuming convergence.

The squarefree estimate of Erdős and Tenenbaum gives the upper base $`2^{1-c}=3/2^{2/3}`$, where $`c=5/3-\log_2 3`$. See Théorème 1 and (1.6), <https://users.renyi.hu/~p_erdos/1989-37.pdf#page=3>. They credit an unpublished argument of Erdős and Simonovits, <https://users.renyi.hu/~p_erdos/1989-37.pdf#page=7>. Michael Ross obtained the same base by counting subsets, <https://zenodo.org/records/20767146>.

## Translating both endpoints

Write $`[n]=\{1,\ldots,n\}`$. Identify subsets with their indicator vectors and put $`u(X)=\sum_i u_iX_i`$. For a disjoint ordered pair $`A,B\subseteq[n]`$, let $`C=[n]\setminus(A\cup B)`$ and $`V_C=v^{n-|C|}z^{|C|}`$.

Use the unit vectors

```math
x=(54,45,10)/71,\qquad y=(100,33,1)/\sqrt{11090},
```

indexed from zero. Indeed $`54^2+45^2+10^2=5041=71^2`$ and $`100^2+33^2+1=11090`$. Set $`x_3=0`$, $`F(X)=\prod_i x_{X_i}`$ and $`G(R)=\prod_i y_{R_i}`$. On the ternary cube $`\{0,1,2\}^n`$ each function has sum of squares one.

Translate both endpoints by the same ternary vector $`R`$, using ordinary addition. For $`X=A+R`$ and $`Y=B+R`$,

```math
\sum_R F(X)F(Y)G(R)=V_C.
\tag{2}
```

Indeed an occupied coordinate contributes $`x_0x_1y_0+x_1x_2y_1=v`$, with numerator $`243000+14850`$. An unused coordinate contributes $`x_0^2y_0+x_1^2y_1+x_2^2y_2=z`$, with numerator $`291600+66825+100`$. Discard terms containing a digit 3. In every surviving term $`X,Y`$ determine $`R`$ as their coordinatewise minimum, by disjointness. Subtracting it recovers $`A,B`$.

## Consecutive pairs

Let $`n=k`$ and take any positive real weights with all binary subset sums distinct. Let $`E`$ consist of the disjoint pairs that are consecutive in increasing order of these sums. Taking $`u_i=\log p_i`$ for the distinct primes dividing $`N`$ gives distinct sums by unique factorization. They are the logarithms of the divisors, and disjointness means coprimality.

Each $`C`$ occurs at most once in $`E`$. It fixes the midpoint $`(u([k])-u(C))/2`$ of the gap between the two sums, and distinct open gaps are disjoint.

Sort all $`3^k`$ ternary vectors by sum, breaking ties arbitrarily. Recursively split each nonsingleton list into two consecutive parts whose sizes differ by at most one. Assign each surviving triple in (2) to the first split separating $`X`$ and $`Y`$. Since $`u(X)\lt u(Y)`$, they lie in the left and right parts respectively.

For a fixed $`R`$, at most one triple goes to any given split. In the sorted ternary list retain just the vectors $`S+R`$ with $`S`$ binary. When $`R_i=2`$ this excludes every $`S`$ containing $`i`$. Since $`u(S+R)=u(S)+u(R)`$, the retained subsets occur in their original strict order. Both endpoints of a surviving pair remain, so they are consecutive in this subsequence. At most one consecutive pair crosses the cut.

For a list $`I`$ put $`p(I)=\sum_{X\in I}F(X)^2`$. At a split into $`I,J`$, the assigned triples satisfy $`\sum G(R)^2\le1`$ by the cut property and $`\sum F(X)^2F(Y)^2\le p(I)p(J)`$ by recovery of the triple. Cauchy–Schwarz bounds their contribution by $`\sqrt{p(I)p(J)}\le(p(I)+p(J))/2`$. At each depth the child lists are disjoint. At depth $`j`$ every list has size at most $`\lceil 3^k/2^j\rceil`$. Summing over the internal depths gives

```math
\sum_{(A,B)\in E} V_C\le P_k=\frac{\lceil k\log_2 3\rceil}{2}.
\tag{3}
```

## Removing the weights

For any measure $`\mu`$ on disjoint ordered pairs giving each unused set $`C`$ total mass at most one, suppose $`\sum \mu(A,B)V_C\le P`$. Apply Hölder with exponents $`17/12,17/5`$ to $`V_C^{12/17}V_C^{-12/17}=1`$ under this measure. Then

```math
\begin{aligned}
\sum \mu(A,B)
&\le P^{12/17}\left(\sum \mu(A,B)V_C^{-12/5}\right)^{5/17}
\\ &\le P^{12/17}\left(\sum_{C\subseteq[n]}V_C^{-12/5}\right)^{5/17}
=P^{12/17}\beta^n.
\end{aligned}
\tag{4}
```

The last equality is the binomial theorem. Counting measure on $`E`$ with (3) proves (1). Since $`P_k^{1/k}\to1`$, the asserted limsup follows.

## A fixed shift

Take any $`m\ge1`$, any list $`u`$ of $`m`$ positive integers, with repetitions allowed, and any integer $`d`$. Write $`r(t)=\#\{S\subseteq[m]:u(S)=t\}`$. For all disjoint ordered pairs satisfying $`u(B)-u(A)=d`$, put

```math
w(A,B)=\frac{1}{\sqrt{r(u(A))r(u(B))}},\qquad
Q(u,d)=\sum_{A,B}w(A,B).
```

**Fixed-shift bound.** For every such input $`Q(u,d)\le\beta^m`$. The sum is zero if no pair qualifies. At shift zero it includes the empty pair and both orientations of distinct endpoints.

Indeed, for fixed $`C`$, the identity $`2u(A)=u([m])-u(C)-d`$ fixes both endpoint sums. Either endpoint determines the other. Thus the number of pairs is at most the smaller of the two representation counts, so their total weight is at most one.

Use (2) with $`n=m`$ and group the triples by $`s=u(X)`$. Then $`u(Y)=s+d`$. For fixed $`s,R`$, the two input sums are $`t=s-u(R)`$ and $`t+d`$. There are at most $`r(t)r(t+d)`$ pairs, so their squared weights sum to at most one. Within the whole group at $`s`$ we therefore have $`\sum G(R)^2w(A,B)^2\le1`$.

Put $`p_s=\sum_{X:u(X)=s} F(X)^2`$ over ternary vectors. By recovery of the triple, $`\sum F(X)^2F(Y)^2\le p_s p_{s+d}`$ in this group. Cauchy–Schwarz within each group and then over all integers $`s`$ gives

```math
\sum_{A,B}w(A,B)V_C\le\sum_s\sqrt{p_s p_{s+d}}\le1,
```

since $`\sum_s p_s=1`$. Now apply (4) with $`\mu=w`$ and $`P=1`$.

## The constant

Put $`D=5041^2\cdot11090`$, so $`v^{-2}=D/257850^2`$ and $`z^{-2}=D/358525^2`$. The first two integer comparisons below give $`v^{-12/5}\lt5.6583`$ and $`z^{-12/5}\lt2.5653`$ on taking fifth roots. The third gives $`8.2236^5\lt1.8584^{17}`$, proving $`\beta\lt1.8584`$.

```python
D = 5041**2 * 11090
assert D**6 * 10**20 < 257850**12 * 56583**5
assert D**6 * 10**20 < 358525**12 * 25653**5
assert (56583 + 25653)**5 * 10**48 < 18584**17
```

## The growth rate

Formula (5) of our earlier paper, *The exponential rate for coprime consecutive divisors*, gives

```math
L=\lim_{k\to\infty}g(k)^{1/k}=\sup_{m,u,d}Q(u,d)^{1/m}
```

with exactly the inputs above. See §4 in the published version <https://github.com/1337isnot1337/solved-conjectures/blob/3e9ca4fe96f7a849c4ce46814e971fbeba3138f0/research/erdos-1100-small-values/LIMIT.md> and on the research branch <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1100-small-values/LIMIT.md>.

For unit weights at shift zero the sum is $`\sum_{j=0}^{\lfloor m/2\rfloor}\binom{m-j}{j}=\mathrm{Fib}_{m+1}`$, by choosing two disjoint sets of size $`j`$ and dividing by $`\binom mj`$. The sum counts tilings of length $`m`$ by squares and dominoes, grouped by the number of dominoes. Taking roots gives

```math
\frac{1+\sqrt5}{2}\le L\le\beta<1.8584.
```

The Fibonacci lower bound also follows from the flippable pairs of Chevyrev, Searles and Slinko, Definitions 4–5 and Theorem 3(a), <https://arxiv.org/pdf/1103.3938#page=4> and <https://arxiv.org/pdf/1103.3938#page=6>. Samuel Korsky pointed out this application, as recorded at <https://erdosproblems.ai/wiki/problems/divisors/E1100>. Flippability requires adjacency after adjoining every common subset of the unused labels. Our upper bound counts all disjoint adjacencies. The value of $`L`$ and the order of $`g(k)`$ up to constant factors remain open.
