# Finite words concentrate on a common set of frequencies

This is a quantitative version of the [necessary entropy bound](ENTROPY.md). It uses finite Fourier sums only. The same exceptional frequencies work for every word, so the subspace can be chosen before seeing the signs.

## The bound

Let $`H(d)>0`$ be nondecreasing. For a word $`x\in\{-1,1\}^N`$ indexed from zero, require the absolute sum over every arithmetic progression contained in the word to be at most $`H(d)`$, where $`d`$ is the positive common difference. Define

```math
v_q=\frac{1}{q+H(q)^2},\qquad
B=\sum_{1\le q\le\sqrt N}v_q,\qquad
\widehat x(k)=\frac1N\sum_{n=0}^{N-1} x_n e^{2\pi i kn/N}.
```

**Theorem.** There are absolute positive constants $`c,K`$ with the following property. For all sufficiently large $`B`$ and every integer $`8\le M\le B`$, there is a set $`S\subseteq\mathbb Z/N\mathbb Z`$ depending only on $`N,H,M`$ such that

```math
|S|\le KN \exp(-c B/M),\qquad
\sum_{k\notin S}|\widehat x(k)|^2\le K/M
```

for every admissible word. Consequently, the number of admissible words is at most

```math
\exp\left(O\left(N\frac{(\log B)^2}{B}\right)\right). \tag{1}
```

For $`H(d)=C\sqrt d`$ this is $`\exp(O_C(N(\log\log N)^2/\log N))`$. Also, for each fixed error tolerance a space of dimension $`O(N^{1-\delta})`$ captures all but that fraction of the squared norm of every word, with $`\delta>0`$ depending on the tolerance and $`C`$.

For general nondecreasing $`H`$, $`B`$ tends to infinity if and only if $`\sum H(q)^{-2}`$ diverges. Indeed, condensation at powers of four compares the two series with the sums of $`s_j/(1+s_j)`$ and $`s_j`$, respectively, for $`s_j=4^j/H(4^j)^2`$. Thus (1) also gives a finite proof of the zero-entropy direction of the criterion.

## Counting near returns in Lebesgue measure

Write $`\|y\|`$ for distance to the nearest integer. For any integer $`Q\ge4`$, set

```math
B_Q=\sum_{q\le Q}v_q,\qquad
Y(t)=\#\{1\le q\le Q:\ \|qt\|\le v_q/M\}.
```

We show that, for $`B_Q`$ larger than an absolute constant,

```math
\lambda\{t\in[0,1):Y(t)< c_1 B_Q/M\}
\le 2\exp(-c_2 B_Q/M) \tag{2}
```

with positive absolute constants. This lower-tail estimate allows sudden jumps of $`H`$. Treating encounters with different denominators as independent would not be justified.

Take the ordinary continued fraction of an irrational $`t`$ chosen with Lebesgue law. Its digits are $`a_1,a_2,\ldots`$, and its convergent denominators start with $`q_{-1}=0,q_0=1`$ and satisfy $`q_{n+1}=a_{n+1}q_n+q_{n-1}`$. Conditional on a fixed prefix through digit $`n`$,

```math
\Pr(a_{n+1}\ge b\mid a_1,\ldots,a_n)
=\frac{1+r}{b+r},\qquad r=q_{n-1}/q_n,\quad b\ge1\text{ integral}. \tag{3}
```

Indeed, in the remaining variable $`z=[0;a_{n+1},\ldots]`$ the linear fractional parameterization $`t=(p_n+p_{n-1}z)/(q_n+q_{n-1}z)`$ has absolute derivative $`(q_n+q_{n-1}z)^{-2}`$. Integrate from zero to $`1/b`$ and divide by the integral up to one. The same formula covers the empty prefix.

**First exposure.** For each $`L=4^j`$ with $`j\ge1`$ and $`4L\le Q`$, record whether some convergent denominator lies in $`[L,4L)`$. Denote this indicator by $`I_j`$. Reveal the prefix through the last denominator $`q_n<L`$ together with the information $`q_{n+1}\ge L`$, without revealing the next digit. These stopped partitions refine one another as the threshold increases. At the next threshold $`4L`$ the value of $`I_j`$ is known.

On any cell at threshold $`L`$, write $`u=L/q_n>1`$. By (3) the conditional probability of missing the entire band is

```math
\frac{\lceil u-r\rceil+r}{\lceil 4u-r\rceil+r}
\le\frac{u+1}{4u}\le\frac12 .
```

Use weights $`w_j=L v_{4L}\le1`$ and let $`W=\sum_j w_j`$. Since $`v_q`$ decreases, the sum of $`v_q`$ over the next band $`[4L,16L)`$ is at most $`12w_j`$. These next bands cover every integer from 16 to $`Q`$, so $`W\ge(B_Q-\sum_{q<16}1/q)/12`$.

The conditional mean of $`\exp(-w_j I_j)`$ is at most $`1-(1-e^{-w_j})/2\le\exp(-w_j/4)`$. Iteration and Markov's inequality give

```math
\Pr\left(\sum_j w_j I_j\lt W/8\right)\le e^{-W/8}.
```

On the complementary event,

```math
\sum_{n\ge1:\ q_n\le Q}q_n v_{q_n}\ge W/8. \tag{4}
```

Each occupied band supplies at least its weight, and these bands are disjoint.

**Second exposure.** Now work with the ordinary digit filtration, without conditioning on (4). For $`n\ge1`$ with $`q_n\le Q`$ declare a hit if

```math
a_{n+1}\ge\left\lceil\frac{M}{q_n v_{q_n}}\right\rceil .
```

Every hit contributes to $`Y`$ by $`\|q_n t\|<1/q_{n+1}\le 1/(a_{n+1}q_n)`$. The denominators from $`n=1`$ onward are strictly increasing. The conditional probability $`p_n`$ of a hit given the first $`n`$ digits is at least $`q_n v_{q_n}/(3M)`$ by (3). Put both the hit indicator $`J_n`$ and $`p_n`$ equal to zero after the cutoff.

Since $`\mathbb E(e^{-J_n}\mid a_1,\ldots,a_n)=1-(1-e^{-1})p_n\le e^{-p_n/2}`$, iteration up to $`n=Q`$ gives

```math
\mathbb E\exp\left(\tfrac12\sum p_n-\sum J_n\right)\le1 .
```

There can be no later hits since $`q_n\ge n`$. On (4), the sum of the probabilities is at least $`W/(24M)`$. The probability that (4) holds but fewer than $`W/(96M)`$ hits occur is at most $`\exp(-W/(96M))`$. Adding the probability lost at the first exposure proves (2).

## Discrete grid and progression sums

Take

```math
D=\left\lfloor\frac{\sqrt N}{M} e^{-B/(16M)}\right\rfloor
```

and let $`Q`$ be the largest positive integer up to $`D`$ with $`M Q/v_Q\le N`$. This cutoff retains $`B_Q\ge B/2`$ for large $`B`$. Indeed the loss above $`D`$ is at most $`\log M+B/(16M)+O(1)`$ by $`v_q\le1/q`$. Here $`B\le1+\log\sqrt N`$, so the floor has bounded cost. The other discarded indices up to $`D`$ have $`v_q<Mq/N`$ and cost at most $`M D(D+1)/(2N)\le1`$. These estimates also show that the retained prefix exists and grows.

Let $`S`$ contain exactly those $`k`$ for which $`Y(k/N)<c_1 B_Q/M`$. The set in (2) has boundary among the at most $`2\sum_{q\le Q}q`$ arc endpoints. Thus its fraction on the grid of mesh $`1/N`$ differs from its length by $`O(Q^2/N)`$, allowing also grid points at endpoints. Since $`Q^2/N\le\exp(-B/(8M))`$, (2) gives the asserted size bound.

For a fixed admissible word put $`\nu(k)=|\widehat x(k)|^2`$, a probability distribution by Parseval. For each $`q\le Q`$ let $`m=\lfloor M/(4v_q)\rfloor\ge M/(8v_q)`$. We have $`mq\le N`$. Every cyclic run of $`m`$ terms of step $`q`$ splits at the wrap into at most two ordinary progressions. Parseval applied to its sums over starting points gives

```math
\sum_k \nu(k)\left|\sum_{j=0}^{m-1}e^{2\pi i jqk/N}\right|^2
\le4 H(q)^2.
```

When $`\|qk/N\|\le v_q/M`$, all the summands fit in an arc of angle at most $`\pi/2`$. Projecting on its middle direction lower-bounds the modulus by $`m/\sqrt2`$. Consequently

```math
\mathbb E_{\nu}Y(k/N)
\le \frac{512}{M^2}\sum_{q\le Q}H(q)^2v_q^2
\le \frac{512 B_Q}{M^2}.
```

Outside $`S`$ the count is at least $`c_1 B_Q/M`$, proving the leakage bound.

## Counting and correlations

Choose $`M=\lfloor c'B/\log B\rfloor`$ with $`c'>0`$ sufficiently small. The Fourier subspace on $`S`$ is closed under conjugation in the time domain because $`S=-S`$. Its real dimension is at most $`KN/B^2`$. Every admissible word has squared Euclidean distance at most $`KN/M`$ from its projection on this subspace. The projected words lie in the ball of radius $`\sqrt N`$. A maximal separated net at radius $`\sqrt{N/M}`$ has size at most $`(1+2\sqrt M)^{KN/B^2}`$ by comparing the volumes of disjoint half-radius balls with the enlarged ball. Rounding each net point to coordinate signs incurs at most $`O(N/M)`$ Hamming errors for any word whose projection is covered there, since each error costs at least one in squared distance to the net point. Each Hamming ball has at most $`\exp(O((N/M)\log M))`$ words by the binomial bound. This proves (1).

At the endpoint take instead a fixed $`M>2K`$. Define cyclic correlations $`r(s)=N^{-1}\sum_n x_n x_{n+s\bmod N}`$. As the Fourier transform of $`\nu`$ they satisfy

```math
\sum_s |r(s)|^2=N\sum_k\nu(k)^2
\ge\frac{N}{4|S|}\gg_C N^{\delta(C)} .
```

For comparison, they are also bounded above in total square by $`O_C(\sqrt N)`$. For each frequency, pigeonhole the $`\lfloor\sqrt N\rfloor+1`$ multiples from zero onward into $`\lfloor\sqrt N\rfloor`$ equal intervals modulo one. Some $`1\le q\le\sqrt N`$ has $`\|qk/N\|\le1/\lfloor\sqrt N\rfloor`$. Use the cyclic Parseval bound above with $`m=\lfloor\sqrt N/8\rfloor`$ for large $`N`$. The same arc estimate gives $`\nu(k)\ll_C N^{-1/2}`$. Summing $`\nu(k)^2`$ proves the upper bound. In particular neither a few fixed Fourier modes nor uniformly bounded total squared cyclic correlation is compatible with an endpoint family.
