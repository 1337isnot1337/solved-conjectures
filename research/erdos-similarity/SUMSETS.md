# Two infinite summands in the Erdős similarity problem

[Statement and examples](OVERVIEW.md) · [Source comparison and checks](AUDIT.md) · [Issue 532](https://github.com/1337isnot1337/solved-conjectures/issues/532)

For a finite set $`P\subset\mathbb R`$ with at least two elements, let $`R(P)`$ be its diameter divided by the smallest distance between distinct elements.

**Theorem.** Suppose $`X\subset\mathbb R`$ has finite subsets $`P`$ with $`m=|P|\to\infty`$ along which
```math
\log R(P)=o\left(\frac{m^2}{\log m}\right).
```
Let $`Y\subset\mathbb R`$ be any infinite set. For every $`\eta>0`$ there is a compact $`E\subset[0,1]`$ of Lebesgue measure greater than $`1-\eta`$ containing no translate of $`t(X+Y)`$ or $`t(X-Y)`$ for any real $`t\ne0`$.

The point of using two scales is that a copy of $`P`$ visits many different intervals. In each interval we try a new frequency on the *same* very small offsets from $`Y`$. One successful frequency suffices, whatever the location within that interval. We can count the possible outcomes as the dilation varies without any bound on the ratios of successive offsets.

## A random frequency

Fix an integer $`L\ge 8`$. Put $`B=16L`$ and $`\rho=1/(32L)`$. Consider any positive numbers $`b_1,\ldots,b_k`$ with $`b_{j+1}\le\rho b_j`$. Choose independent uniform integers $`r_1,\ldots,r_k`$ in $`\{1,\ldots,B\}`$ and form
```math
\lambda=\sum_{j=1}^k\frac{r_j}{B b_j}.
```
Write $`\mathbb T=\mathbb R/\mathbb Z`$ and denote distance to the nearest integer by $`\|\cdot\|`$. Call the draw good at $`s\in[1,2]`$ if the points $`\lambda s b_i`$ modulo one come within $`1/L`$ of every point of $`\mathbb T`$.

**Lemma.** At any fixed $`s`$, the probability of a draw that is not good is at most
```math
L\exp(-k/B).
```

Use the $`L`$ equally spaced points $`u/L`$ on the circle. Fix one such target. Reveal the integers in order $`r_k,\ldots,r_1`$. At step $`i`$, the sum of contributions to $`\lambda s b_i`$ from $`j>i`$ is fixed. The contribution from $`r_i`$ runs through $`s/B,2s/B,\ldots,s`$. The circular gaps between consecutive points of this set in circular order are at most $`s/B`$, since the steps through the first full turn already have this property. Thus with conditional probability at least $`1/B`$ the partial sum comes within $`2/B`$ of the target. On this event no later choices can spoil a hit within $`1/(2L)`$, since
```math
\sum_{j\lt i}\frac{s b_i r_j}{B b_j}
 \le \frac{2\rho}{1-\rho},
\qquad
\frac{2}{B}+\frac{2\rho}{1-\rho}\lt\frac1{2L}.
```
By successive conditioning the probability of no such step is at most $`(1-1/B)^k`$. Take the union bound over the targets and use the covering radius $`1/(2L)`$ of their grid. This proves the lemma. It requires no independence between the final phases.

## Keeping the number of dilation tests finite

Associate to $`s`$ the following point of $`\mathbb T^{k^2}`$.
```math
D(s)_{ij}=\frac{s b_i}{B b_j}\pmod 1.
```
Divide each circle into $`Q=2LBk`$ equal half-open arcs. For each product cell actually met by $`D([1,2])`$, choose one representative $`s'`$ from its preimage. There are at most $`Q^{k^2}`$ representatives, chosen without looking at any random draws. If $`D(s)`$ and $`D(s')`$ are in the same cell, **every** allowed draw satisfies
```math
\|\lambda s b_i-\lambda s' b_i\|
 \le \sum_{j=1}^k r_j \|D(s)_{ij}-D(s')_{ij}\|
 \le kB/Q=1/(2L).
```
Integrality of the $`r_j`$ is essential here. A draw good at $`s'`$ therefore gives a $`2/L`$-dense set of phases at $`s`$. This also holds for their negatives. The number of connected components of a cell's preimage is immaterial.

## Choosing the intervals

We may assume $`Y`$ bounded, since otherwise the conclusion is immediate. Work first with $`X+Y`$. Choose a block $`P`$ from the hypothesis. Write $`d=\mathop{\mathrm{diam}} P`$, $`R=R(P)`$ and
```math
\{u_1,\ldots,u_m\}=(P-\min P)/d\subset[0,1].
```
The minimum separation is $`1/R`$. Put $`N=\lceil 16R\rceil`$ and $`h=1/N`$. Choose an accumulation point $`y_0`$ of $`Y`$ and a sign $`\sigma\in\{-1,1\}`$ from whose side infinitely many points approach it. After fixing $`k`$ we may choose the above $`b_j`$ successively so that
```math
y_0+\sigma d b_j\in Y,\qquad 0\lt b_1\lt h/(10 B).
```
In particular $`\lambda\ge1/(B b_1)>10/h`$ for every draw. The point $`y_0`$ need not be in $`Y`$.

For $`0\le j\le3N`$ let $`I_j=[jh,(j+1)h)`$ and $`I_j^+=((j-1)h,(j+2)h)`$. Choose an independent random frequency $`\lambda_j`$ for each interval by the lemma. Let $`H`$ be the one-periodic open set obtained by taking all integer translates of
```math
\bigcup_{j=0}^{3N}\{w\in I_j^+:\|\lambda_j w\|\lt 3/L\}.
```
The density $`|H\cap[0,1]|`$ is at most $`80/L`$ for **every** assignment. Indeed, each enlarged interval meets at most $`3h\lambda_j+2`$ periods of length $`1/\lambda_j`$, with selected fraction $`6/L`$ in a full period. Each cost is at most $`(3h+2/\lambda_j)6/L\le 20h/L`$, and projecting modulo one cannot increase total length.

We seek an assignment such that
```math
\forall z\in[0,1]\ \forall s\in[1,2]\ \exists i,l:
\quad z+s(u_i+\sigma b_l)\in H .
```
Take grids on $`[0,1]`$ and $`[1,2]`$ of step $`h/8`$, including the endpoints. For each pair $`(z_0,s_0)`$ of grid points, record the indices of the intervals $`I_j`$ containing $`z_0+s_0u_i`$. They are $`m`$ distinct indices, since the separation is at least $`1/R\ge16h`$. There are at most $`(8N+1)^2`$ lists.

For each list and each representative $`s'`$ from the phase construction, require that at least one index on the list has a draw good at $`s'`$. The probability that any requirement fails is at most
```math
(8N+1)^2 Q^{k^2} L^m\exp(-mk/B).
```
Take $`k=\lfloor m/(8B\log m)\rfloor`$. For fixed $`L`$ and sufficiently large $`m`$, $`\log Q\le2\log m`$, so $`k^2\log Q\le mk/(4B)`$. Both $`2\log(8N+1)`$ and $`m\log L`$ are $`o(mk/B)`$ along the chosen blocks. Thus the displayed probability bound tends to zero. Fix a successful assignment.

For actual $`z,s`$, round to grid points within $`h/8`$ and separately take a representative $`s'`$ for $`D(s)`$. These two roundings need not agree on the dilation. Pick the good interval on that list, say $`I_j`$ for row $`i`$. Every $`z+s(u_i+\sigma b_l)`$ lies in $`I_j^+`$ since its distance to $`z_0+s_0u_i`$ is at most $`h/4+2b_1\lt h`$. The phases $`\sigma\lambda_j s b_l`$ are $`2/L`$-dense. Apply this to $`-\lambda_j(z+s u_i)`$ to obtain the required hit. Periodicity gives the conclusion for every real $`z`$.

## Removing all copies

Fix $`a>0`$. Every translate of $`t(X+Y)`$ with $`a\le t\le 2a`$ contains a translate of the configuration just tested, scaled by $`ad`$ and with $`s=t/a`$. Indeed its selected points are
```math
x+t(\min P+y_0)+ad\,s(u_i+\sigma b_l).
```
Thus $`adH`$ meets every such copy. Every translate of $`adH`$ also works, since the copy's translation was arbitrary. Averaging this translate over one period, its expected length inside $`[0,1]`$ is at most $`80/L`$. Choose one translate with at most that cost. Reflection handles negative dilations, and replacing $`Y`$ by $`-Y`$ handles differences.

Use $`a=2^n`$ for every integer $`n`$ and choose $`L`$ separately in each construction so the sum of all costs for both signs and both sumsets is less than $`\eta`$. The complement in $`[0,1]`$ of the union of these open sets is the claimed compact set.
