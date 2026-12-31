# A uniform initial interval of increase

**Theorem.** Let $`\lambda`$ be a nonrectangular partition of $`n\ge7`$. Write $`f_k`$ for the number of standard tableaux of shape $`\lambda`$ whose major index is $`k`$ above the minimum. Then

```math
 f_{k-1}\le f_k\qquad (1\le k\le\lfloor n/2\rfloor).
```

The bound is in terms of the number of cells. The midpoint of the polynomial can be much farther from the start. The restriction at size six matters, since $`(4,2)`$ has a drop at degree three.

This is a step towards [Billey–Konvalinka–Swanson 8.1](https://arxiv.org/pdf/1905.00975#page=24). The proof uses no finite computation. We exhibit a Hilbert series whose coefficients are the consecutive differences up to the stated cutoff. A strict counting inequality for hooks lets us remove a variable of weight one. This inserts the factor needed to test a difference.

The [Lean verification](HOOK-GAPS.md) derives this theorem from the major index on standard fillings. It gives a counting proof of (G1) using nonattacking rooks and constructs the regular sequence by prime avoidance and depth.

## Gaps and hooks

Let $`G`$ be a finite set of positive integers whose complement in the nonnegative integers is closed under addition. In other words, $`G`$ is the gap set of a numerical semigroup. Write

```math
 g(u)=\#(G\cap[1,u]),\qquad
 H(\mu)=\#\{x\in\mu:h(x)\in G\},
```

where $`h(x)`$ is the hook length. All counts of cells include multiplicity. We first show for every partition $`\mu`$ of $`N`$ that

```math
 H(\mu)\ge g(N).
 \tag{G1}
```

Here is a proof using the Wronski map on a Schubert cell. See [Mukhin, Tarasov and Varchenko, Sections 3.1 and 3.4](https://arxiv.org/pdf/0711.4079#page=10) for the construction and finite-fiber property. We include the argument for the fiber used here.

Let $`d`$ be the number of rows and $`e_i=\mu_i+d-i`$. Form the polynomials

```math
 p_i(z)=z^{e_i}+
 \sum_{\substack{0\le b\lt e_i\\ b\notin\{e_1,\ldots,e_d\}}}
         x_{i,b} z^b,
 \qquad \deg x_{i,b}=e_i-b.
```

The variable weights in row $`i`$ are its hooks. Indeed, the missing exponents below $`e_i`$ are $`b=j-1+d-\mu'_j`$ for $`1\le j\le\mu_i`$. They avoid the pivots since the difference $`e_r-b=\mu_r-j+\mu'_j-r+1`$ is positive if $`j\le\mu_r`$ and negative otherwise. There are exactly $`\mu_i`$ missing exponents.

Divide the Wronskian of the $`p_i`$ by its nonzero leading coefficient to make it monic. It has degree $`\sum e_i-\binom d2=N`$ by the Vandermonde determinant. The coefficient of $`z^{N-j}`$ is homogeneous of weight $`j`$. All $`N`$ lower coefficients vanish simultaneously only at the origin. In fact, choose a basis of the same span with distinct orders of vanishing at zero. The order of its Wronskian is the sum of the orders minus $`\binom d2`$, again by the Vandermonde determinant. If any $`x_{i,b}`$ is nonzero, the coefficient matrix has a nonzero maximal minor with strictly smaller column-index sum than $`\sum e_i`$, by replacing pivot $`e_i`$ by $`b`$. Row reduction starting at the **lowest** powers takes pivot columns with minimum possible sum, so the Wronskian has order less than $`N`$.

Now set to zero the variables whose weights are gaps. Only $`N-H(\mu)`$ variables remain. Every surviving monomial then has weight in the semigroup, so at most $`N-g(N)`$ of the equations remain. Their common complex zero set is still just the origin. By the height theorem the number of equations is at least the number of variables, giving (G1). This also holds for the empty diagram.

## A strict inequality

Suppose $`G\ne\varnothing`$, with largest gap $`P`$. We prove for every nonrectangle $`\lambda`$ of size $`n\ge\max(7,2P)`$ that

```math
 H(\lambda)\ge |G|+1.
 \tag{G2}
```

The integer one is a gap. For $`P=1`$ the assertion is the existence of at least two corners. Let $`P\ge2`$ and suppose, to the contrary, that $`H(\lambda)=|G|`$. The hooks in a suffix of rows are unchanged by deletion of all earlier rows. Thus a row with at least $`P`$ cells **strictly below** it contains no gap hook, by (G1) applied to those lower rows.

Transpose if necessary so that the first row has length $`L`$ at least the number of rows. Let $`a`$ be the number of rows of length $`L`$, and $`B=n-aL`$ the size of the diagram below them. Then $`B\ge1`$. The rightmost cell in row $`a`$ has hook one, so $`B\lt P`$. Put

```math
 k=\lceil(P-B)/L\rceil.
```

We have $`1\le k\lt P`$. The rightmost hooks in the first $`a`$ rows are $`a,a-1,\ldots,1`$. Those of length at least $`k+1`$ have at least $`kL+B\ge P`$ cells below their rows. Thus every integer in $`[k+1,a]`$ is a nongap.

Since $`aL\ge2P-B\gt2(k-1)L`$ we have $`a\ge2k-1`$. If $`a\ge2k+1`$ the interval contains $`k+1`$ consecutive integers starting at $`k+1`$, so all integers at least $`k+1`$ are nongaps by addition. This contradicts the gap at $`P`$. Hence

```math
 a\in\{2k-1,2k\}.
```

### Excluding k ≥ 2

If $`k\ge3`$, triple sums from $`[k+1,2k-1]`$ cover $`[3k+3,6k-3]`$, an interval of at least $`k+1`$ integers. Adding copies of $`k+1`$ proves that all integers from $`3k+3`$ on are nongaps. But $`L\ge a`$, so

```math
 P\ge(k-1)L+B+1\ge(k-1)(2k-1)+2\ge3k+3.
```

If $`k=2`$, then $`a=3`$ or $`4`$. For $`a=4`$, both 3 and 4 are nongaps. For $`a=3`$ use $`2(L+B+1)\le2P\le3L+B`$ to get $`B\le L-2`$. Thus the last two hooks of the first row are 4 and 3, again nongaps since $`2L+B\ge P`$. In either case $`P\ge L+B+1\ge6`$ since $`L\ge a+1`$. Every integer from six on is a sum of threes and fours, a contradiction.

### Two longest rows

Now $`k=1`$. Suppose first $`a=2`$. Since 2 is a nongap, $`G`$ consists of the odd integers up to $`P=2u-1`$ for some $`u\ge2`$. No hook in the first row is a gap. The integers in $`[1,n]`$ missing from that row of hooks, in order, are

```math
 s_i=L+i-\lambda_{i+1}\qquad (1\le i\le n-L)
```

with zero padding, by [the first-row cancellation](PROOF.md). Thus $`s_i\le2i-1`$ for $`1\le i\le u`$ since the first $`u`$ odd numbers are among the missing integers. In particular $`\lambda_{i+1}\ge L+1-i`$. We have $`2L= n-B\gt P`$, so $`L\ge u`$, and hence at least $`u+1`$ rows. Thus $`L\ge u+1`$ and

```math
 B\ge\sum_{i=2}^u(L+1-i)=(u-1)(L-u/2)\ge(u-1)(u/2+1).
```

For $`u\ge3`$ this is at least $`2u-1=P`$. For $`u=2`$ we need $`L-1\le B\lt3`$ and $`L\ge3`$, forcing $`\lambda=(3,3,2)`$. But it has two hooks of length one and a hook of length three, contradicting equality.

### A unique longest row

It remains that $`k=a=1`$. Denote the lower diagram by $`\nu`$, of size $`B`$. Put $`\delta=P-B\ge1`$, so that $`L\ge P+\delta`$. If $`r`$ of the $`s_i`$ above are gaps, first-row cancellation and the assumed equality give

```math
 r=H(\nu)\ge g(B)\ge1.
```

The largest index of a gap among the missing integers is at least $`r`$, so $`\nu_r\ge L+r-P\ge\delta+r`$. This gives $`B\ge r(\delta+r)`$. If $`B\ge\delta+2r`$, pair integers in $`[\delta,B]`$ by sending $`j`$ to $`P-j`$. Each pair, including any singleton, contains a gap since $`P`$ is a gap. Thus $`g(B)\ge(B-\delta+1)/2\gt r`$.

We must therefore have $`r=1`$ and $`B=\delta+1`$. If $`\delta\ge2`$, the same interval contains a gap distinct from one. If $`\delta=1`$ then $`B=2,P=3`$ and $`2\ge\nu_1\ge L+1-P`$, giving $`n\le6`$. This proves (G2).

## Consecutive coefficients

Remove a single weight one from the hook multiset of $`\lambda`$. Use the remaining $`n-1`$ weights for variables of a complex polynomial ring. Put $`K=\lfloor n/2\rfloor`$. We show that forms of weights $`1,2,\ldots,K`$ can be chosen to form a regular sequence.

By [Bender and Spaenlehauer, Theorem 3.8](https://arxiv.org/pdf/2305.07439#page=21), it suffices that for any subset $`J`$ of the variables, at least $`K-(n-1-|J|)`$ of those weights belong to the additive monoid generated by the weights in $`J`$. Here $`K\le n-2`$ as required. Take the complement of that monoid **through $`K`$** as $`G`$, declaring every integer above $`K`$ to be a nongap. This still gives an additive monoid. If $`G`$ is empty, the condition is automatic. Otherwise (G2) gives at least $`|G|+1`$ hooks in the gap set, hence at least $`|G|`$ variables outside $`J`$ even after removing one weight. This proves the condition.

Here is the short argument for sufficiency. Vary all coefficients of the forms independently. On the stratum of points whose nonzero coordinates are indexed by $`J`$, each of the indicated weights allows a monomial nonzero on the stratum, so the forms impose at least $`|J|+K-(n-1)`$ independent linear conditions on their coefficients at any fixed point. The stratum has dimension $`|J|`$. Hence the incidence variety of simultaneous zeros has dimension at most the parameter dimension plus $`n-1-K`$. The generic fiber has dimension at most $`n-1-K`$ by the fiber dimension theorem, taking the finitely many strata together. Thus the forms have the required codimension and constitute a regular sequence in the polynomial ring, which is Cohen–Macaulay.

The Hilbert series of the quotient is

```math
 \frac{(1-q)\prod_{j=1}^K(1-q^j)}{\prod_{h\in\lambda}(1-q^h)}.
```

Indeed, multiplication by a regular element of weight $`j`$ is injective and passing to the quotient multiplies the series by $`1-q^j`$. The displayed series has nonnegative coefficients by construction. Through degree $`K`$ it agrees with $`(1-q)F(q)`$ by the hook formula, proving the theorem.

## Author checks

The [optional checker](check_early.py) uses [the earlier enumeration helpers](check_thin.py). Run `python3 check_early.py` with Python 3.12. It tested (G2) on 4,499,172 pairs of shapes and gap sets through size 30, up to transposition. It also expanded the hook product for 4,388,220 comparisons in the theorem on all 226,008 nonrectangles of sizes 7 through 44 up to transposition. All passed. To generate every gap set, the program visits potential nongaps in increasing order and closes under addition after each inclusion. Later choices cannot change any decision at a smaller integer.

[Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709) · [General theorem](PROOF.md) · [Overview](README.md)
