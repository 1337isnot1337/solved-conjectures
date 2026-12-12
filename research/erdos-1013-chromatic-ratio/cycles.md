# Almost one independent test per required color

For a finite triangle-free graph $`D`$ take independent sets $`B_1,\ldots,B_q`$. Say these sets **force $`r`$ colors** if every proper coloring, with any number of labels, uses at least $`r`$ labels on some one $`B_i`$.

**Theorem.** As $`r\to\infty`$, one can simultaneously take

```math
q=(1+o(1))r,\qquad |V(D)|=r^{2+o(1)}.
```

Both leading scales are necessary. Giving every covered vertex the first index covering it, and using fresh labels elsewhere, shows $`q\ge r`$. Also $`\chi(D)\ge r`$, so the [known order bound](PRIOR.md) gives $`|V(D)|=\Omega(r^2\log r)`$. The exponent in the theorem leaves a gap in the factors of subpolynomial size. With at most two memberships per vertex the [exact minimum](pairs.md) is $`2r-2`$.

## Application and scope

Take $`k\gt r`$, a triangle-free $`k`$-chromatic graph $`G`$ of order $`n`$, and the [transversal number](linear.md) $`\tau_r(G)`$. Applying the construction there gives

```math
 h(k+1)\le n+(1+o(1))r\tau_r(G)+r^{2+o(1)}.
```

Here the errors depend only on $`r`$. This improves the number of copies of a neighborhood needed to test an arbitrary growing palette with auxiliary order close to quadratic. It does not bound $`\tau_r(G)`$ on a minimum graph. [Erdős 1013(ii)](https://www.erdosproblems.com/1013) remains open.

## Parameters and random memberships

All logarithms are natural. For large integer $`r`$ take integers $`L,s`$ with

```math
3\le L,\qquad \log s\le L,\qquad 16L\le s\le (\log r)/8.
```

Set

```math
\begin{aligned}
q &= \lceil (1+16L/s)r\rceil, & A&=r^{4/L},
 \\ \rho &=2^{-s-2}, & m&=\lceil r^2\exp(32s) A^3\rceil .
\end{aligned}
```

The construction gives $`q`$ tests on $`m`$ vertices. For example, take $`L=\lceil(\log r)^{1/3}\rceil`$ and $`s=\lceil(\log r)^{2/3}\rceil`$ for large $`r`$. This gives relative overhead $`O((\log r)^{-1/3})`$ on the test count and order $`r^2\exp(O((\log r)^{2/3}))`$.

Independently for each of the $`m`$ vertices, take a uniform $`s`$-subset $`X`$ of $`[q]`$, then a uniformly random subset $`S`$ of $`X`$ conditional on $`|S|\ge L`$. Keep $`S`$ as its memberships. The test $`B_i`$ contains the vertices with $`i\in S`$. Only pairs with disjoint memberships will be eligible as edges.

## Short cycles defeat stars

Give each index a list of at most $`r-1`$ labels from $`[qr]`$. For each label $`c`$ let $`T_c`$ consist of the indices listing it. Thus

```math
\sum_c |T_c|\le q(r-1).
```

Call a label small if $`|T_c|\le q/A`$. There are at most $`rA`$ other labels. For each of these other labels choose either a center $`a_c\in T_c`$ or a collection of at most $`s^2`$ unordered pairs of distinct indices. Fix all the lists and choices before the draw.

Say that $`c`$ accepts $`S`$ if $`S\subseteq T_c`$ and one of the following holds.

* The label is small.
* It has a center and $`a_c\in S`$.
* It has a collection of pairs and at least one of them lies in $`S`$.

We first show that with probability at least $`2^{-s-1}`$, no centered label accepts $`S`$. Form a loopless directed graph on $`[q]`$. Put an arc $`i\to j`$ for distinct indices if none of the centered labels listed at $`i`$ has center $`j`$. Each outdegree is at least $`q-r`$.

With probability at least $`1/2`$ the sample $`X`$ induces minimum outdegree at least $`L`$. Indeed, first draw $`s`$ times independently with replacement. Given the index at any specified position, its number $`Z`$ of outneighbors among the other draws, with repetitions counted, is binomial of mean at least

```math
 (s-1)(q-r)/q\ge 7L.
```

Consequently $`\Pr(Z\lt L)\le e^L\mathbb E e^{-Z}\le\exp(L-7L(1-e^{-1}))\le e^{-3L}`$. The union bound gives failure probability at most $`s e^{-3L}`$. The chance of a repetition is at most $`\binom{s}{2}/q=o(1)`$. Conditioning on distinct draws gives the assertion.

In such an $`X`$ the last vertex of a longest directed simple path has at least $`L`$ outneighbors on the path. Going back to the earliest one gives a directed cycle of length at least $`L+1`$. The set of its vertices has probability at least $`2^{-s}`$ of being selected as $`S`$ given $`X`$. For each possible center $`j`$ on this cycle, its predecessor fails to list any label with center $`j`$. No centered label accepts the cycle set.

## Simultaneously avoiding the other labels

Given $`|S|=j`$, the set is uniform among $`j`$-subsets of $`[q]`$. The chance any small label accepts it is at most

```math
 \sum_{c\ \mathrm{small}}\left(\frac{|T_c|}{q}\right)^j
 \le rA^{1-L}\le r^{-5/3}.
```

For a specified pair, acceptance using that pair requires it to occur and all remaining points to be in $`T_c`$. The probability is zero if either endpoint lies outside $`T_c`$. Otherwise, as $`j\ge3`$, it is at most $`(s/q)^2 |T_c|/q`$ by sampling without replacement. Summing over choices of pairs and labels gives at most $`s^4 r/q^2`$. Both bounds are $`o(\rho)`$ uniformly in the allowed parameters. Thus the probability **no** label accepts $`S`$ is at least $`3\rho/2`$ for large $`r`$.

By the binomial lower-tail bound, for these fixed lists and choices the chance that fewer than $`\rho m`$ vertices have no accepting label is at most $`\exp(-\rho m/12)`$. There are at most $`\exp(O(qrs^2\log(qr)))`$ specifications. Indeed $`qr`$ list slots including blanks suffice, and each of the $`qr`$ labels needs at most a center or $`2s^2`$ pair entries and a type. Since $`\rho m/(qrs^2\log(qr))\to\infty`$, we can fix memberships for which **all** specifications leave at least $`\rho m`$ vertices without an accepting label.

## Many disjoint pairs in any proposed coloring

Take any assignment of labels using at most $`r-1`$ on each $`B_i`$. Since every vertex is covered, we may rename the labels in $`[qr]`$. Use its actual lists and supports $`T_c`$. Every vertex of label $`c`$ has $`S\subseteq T_c`$.

Let $`n_c`$ be the class size and set $`\eta=\rho/(2(s+1))`$. In a nonempty class of a nonsmall label, call a vertex good if **fewer** than $`\eta n_c`$ members of its class are disjoint from it in memberships. Choose one of the following descriptions.

1. If the good vertices have a common index, choose it as center. If there are no good vertices, choose any index of $`T_c`$.
2. Otherwise choose a good membership set $`U`$ and for each $`i\in U`$ a good membership set $`U_i`$ in that class missing $`i`$. Use the pairs $`\{i,j\}`$ for $`i\in U`$ and $`j\in U_i`$. There are at most $`s^2`$. Any class member meeting $`U`$ and all the $`U_i`$ contains a listed pair. At most $`(s+1)\eta n_c`$ members fail to meet all these sets.

Small labels accept their own whole classes. The second descriptions leave at most $`\rho m/2`$ class members in total unaccepted by their own labels. Hence among classes with a center at least $`\rho m/2`$ vertices are not good. Write $`b_c`$ for the number of these in each centered class. Each has at least $`\eta n_c`$ disjoint partners in its class. Counting unordered pairs and using Cauchy–Schwarz, the number $`M`$ of eligible monochromatic pairs satisfies

```math
 M\ge\frac{\eta}{2}\sum_c b_c n_c
 \ge\frac{\eta}{2}\sum_c b_c^2
 \ge\frac{\eta\rho^2 m^2}{8rA},
```

where the sums range over centered classes only.

## Sampling the graph

Use the [triangle-free sampling estimate](linear.md#two-costs) on the eligible pairs with $`p=1/(2\sqrt m)`$. Conditional on triangle-freeness the probability a fixed such assignment is proper is at most $`\exp(-M/(4\sqrt m))`$. A union bound over at most $`(qr)^m`$ assignments is strictly less than one for large $`r`$, since

```math
 \frac{\eta\rho^2\sqrt m}{32 r A}
 \ge\frac{\rho^3\exp(16s)\sqrt A}{64(s+1)}
 \gg \log(qr).
```

For the last comparison, $`s+(\log r)/L\ge 2\sqrt{\log r}`$ since $`s\ge L`$. We get a triangle-free graph in which all $`B_i`$ are independent and no proper coloring has all test palettes too small. This proves the theorem.

This argument builds on the random memberships and conditional sampling in the [earlier construction](linear.md). The use of several membership sizes lets a directed cycle avoid every proposed center. The pairs in the second description keep track of classes with no such center. This is written research for [issue 1368](https://github.com/1337isnot1337/solved-conjectures/issues/1368), without independent review or Lean verification.
