# Tensor overlap moments for the original binary support

For a prime $`p`$, multiplier $`x\ne0`$, and positive integer $`m`$, take $`S=S_m=\{\sum_{0\le i<m}w_ix^i:w_i\in\{0,1\}\}`$, $`Y=|S|`$, and put

```math
 h(z)=|S\cap(S+z)|/Y,\quad Z_b=\sum_z h(z)^b,\quad
 H_b(z)=L^{-1}\sum_{r=0}^{L-1}h(x^{-r}z)^b,\qquad 1\le L\le m.
```

Here $`b\ge1`$ is an integer, $`h(0)=H_b(0)=1`$, $`\sum H_b=Z_b`$, and $`Z_1=Y`$. The off-zero mass is $`Z_b-1`$. A lower bound for $`Y_m`$ also applies at every original width $`N\ge m`$. At logarithmic widths no greater than the multiplicative order of the multiplier, any hypothetical sequence with vanishing binary growth rate must satisfy the overlap estimates (3)–(7).

## An estimate for signed differences on specified sites

Let $`T_k`$ be the union of the signed subset sums with coefficients in $`\{-1,0,1\}`$ on at most $`k`$ distinct sites of $`\{L-1,\ldots,m-1\}`$. Then for every $`z\in T_k`$, at every prime and order,

```math
 -L^{-1}\sum_{r=0}^{L-1}\ln h(x^{-r}z)\le k\ln Y/L,\qquad
 H_b(z)\ge\exp(-bk\ln Y/L).                                          \tag{1}
```

Choose the lexicographically first word for every endpoint. Give the $`Y`$ words equal probabilities and denote their conditional bit entropies, given the preceding bits, by $`e_i`$. The sum of these numbers is $`\ln Y`$. The projection of the representative words onto any site set has distinct partial sums for distinct projected patterns. Otherwise one could substitute the lexicographically earlier pattern for the later one and preserve the total. Thus the log size of the support complementary to a mask $`W`$ is at least the joint entropy of the complementary bits, which is at least $`\ln Y-\sum_{i\in W}e_i`$ by the chain rule and conditioning. When $`z`$ is a difference of two words on $`W`$, the overlap at $`z`$ contains a translate of this whole complementary support. Apply that bound for a single representation and the masks $`W-r`$ supporting $`x^{-r}z`$. Each original site is charged at most $`|W|\le k`$ times across all $`L`$ masks. Every overlap is positive. Averaging the logarithms and using the arithmetic-geometric mean inequality proves (1). [Complementary support entropy and conductance, (1)–(2)](the-binary-support-itself-is-a-small-cut-in-the-power-cayley-graph.md).

At $`2Y-1\le p`$, Pollard's truncated representation theorem gives for any nonempty support $`S\subseteq\mathbb F_p`$

```math
 Z_b\le 1+2\sum_{j=1}^{Y-1}(j/Y)^b\le1+2Y/(b+1).                   \tag{2}
```

Indeed, for $`r(z)=Yh(z)`$ and every integer $`1\le t\le Y`$, it gives $`\sum_z\min(r(z),t)\ge t(2Y-t)`$, with equality for an interval. The total representation mass is $`Y^2`$, so each $`\sum_z(r(z)-t)_+`$ is at most the interval value. On the integer grid every convex power $`r^b`$ is a linear function plus a nonnegative combination of these hinges. The interval list has $`Y`$ at zero and two occurrences of each $`1,\ldots,Y-1`$, proving (2). The integral of the increasing function $`s^b`$ bounds the last sum after division by $`Y^b`$. In particular, writing $`\lambda=k\ln Y/L`$, one has $`(|T_k|-1)e^{-b\lambda}\le2Y/(b+1)`$. For $`0<\lambda\le1/2`$, choose $`b=\lfloor1/\lambda\rfloor`$ to get $`Y\gg(|T_k|-1)/\lambda`$. [Pollard’s 1974 theorem](https://doi.org/10.1112/jlms/s2-8.3.460). [Statement of the truncated representation inequality](https://www.sfu.ca/~jed/Papers/Huczynska%20Jedwab%20Johnson.%20Additive%20triples.%20Preprint.pdf#page=2).

## Expansion across intermediate overlap levels at every prime

Fix $`0<c_0\le C_0`$, a real $`A\ge1`$, and write $`\kappa=(\ln Y)/(m\ln2)`$. There are $`\eta>0`$ and $`p_0`$ depending only on $`c_0,C_0,A`$ such that if

```math
 p\ge p_0,\qquad c_0\ln p\le m\le C_0\ln p,\qquad
 \mathop{\mathrm{ord}}_p(x)\ge m,\qquad \ln Y\le\eta m ,
```

then for $`B(t)=\{z:1-h(z)\le t\}`$ one has

```math
 |B(2t)|>2^A |B(t)|\quad(\kappa\le t\le1/4),\qquad
 |B(t)|-1\ll_A Y\,t(t+\kappa)^{A-1}\quad(0\lt t\le1/2).               \tag{3}
```

Thus there are more than $`(2^A-1)|B(t)|`$ shifts with the actual overlap in $`[1-2t,1-t)`$ at every scale in the first range.

The deficit $`1-h(z)=|(S+z)\triangle S|/(2Y)`$ is subadditive, and $`B(t)+B(t)\subseteq B(2t)`$. The binary-support conductance bound gives $`\sum_{i<m}(1-h(x^i))\le(\ln Y)/(2\ln2)`$, so $`B(\kappa)`$ contains at least $`m/2`$ of these powers. For $`t\le1/2`$ we have $`|B(t)|\le2Y`$ by total mass. If some scale in $`[\kappa,1/4]`$ fails to expand, $`B(t)`$ has additive doubling at most $`2^A`$. Green–Ruzsa then places it in a proper coset progression of rank at most $`r_A`$ and size at most $`C_A Y`$. For sufficiently small $`\eta`$ and large $`p`$, its size is less than $`p`$ and its additive subgroup must be trivial. Properness makes its box volume equal its cardinality. For such a progression of rank $`r`$ and volume $`V`$, the all-prime geometric-power visit theorem bounds its fraction of hits by

```math
 C_r\left[(\ln(2V)/m)^{1/4}+(\ln(2V)/\ln p)^{1/2}\right].
```

Choosing $`\eta`$ small and then $`p_0`$ large in terms of the fixed parameters makes this strictly less than $`1/2`$ for all $`r\le r_A`$. This contradicts the hits in $`B(\kappa)`$. The choice is uniform across the scales. [Green–Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2). [Every-prime geometric-power visit bound, (1)](how-often-powers-visit-a-fixed-rank-progression-at-every-prime.md).

Choose $`\eta`$ also small enough that $`\kappa\le1/4`$ and $`2Y<p`$. For $`\kappa\le t\le1/4`$, iterate until a scale in $`(1/4,1/2]`$, where $`|B|\le2Y`$. This gives $`|B(t)|\le2Y(4t)^A`$, which holds also on $`[1/4,1/2]`$. When $`0<t<\kappa`$, let $`j=\lfloor\kappa/t\rfloor`$. Subadditivity gives $`jB(t)\subseteq B(\kappa)`$, a proper subset of the field. Cauchy–Davenport yields $`j(|B(t)|-1)+1\le|B(\kappa)|`$. As $`j\ge\kappa/(2t)`$, this proves the second part of (3).

## Tensor powers and the original growth rate

For the parameters in (3), uniformly for all integers $`b\ge2`$ and all smoothing lengths $`1\le L\le m`$,

```math
 \frac{Z_b-1}{Y}\ll_A b^{-1}(b^{-1}+\kappa)^{A-1}.                  \tag{4}
```

In particular the total normalized mass $`Z_b/Y`$ is at most $`Y^{-1}+C_A b^{-A}`$ for $`2\le b\le1/\kappa`$. For the proof, the sites where $`h\le1/2`$ contribute at most $`2^{1-b}Y`$. There are at most $`2Y`$ other sites. For each with $`h>1/2`$, integrate $`b(1-t)^{b-1}`$ from $`1-h`$ to $`1/2`$ and add $`2^{-b}`$. Omitting zero and using (3) gives

```math
 Z_b-1\le 2^{2-b}Y+C_A Y\int_0^{1/2}b(1-t)^{b-1}t(t+\kappa)^{A-1}\,dt .
```

The terms with $`t^A`$ and $`\kappa^{A-1}t`$ in the integrand are bounded using $`(1-t)^{b-1}\le e^{-(b-1)t}`$, giving (4).

It follows also that for every integer $`q\ge1`$ with $`bq\ge2`$ and $`0<\delta<1`$,

```math
 \frac{|\{z\ne0:H_b(z)\ge1-\delta\}|}{Y}
 \ll_A (1-\delta)^{-q}(bq)^{-1}\big((bq)^{-1}+\kappa\big)^{A-1}.     \tag{5}
```

Indeed convexity gives $`H_b(z)^q\le H_{bq}(z)`$; summing off zero and using (4) pays exactly $`Z_{bq}-1`$. In particular taking $`q=\lceil1/\delta\rceil`$ at $`0<\delta\le1/2`$ bounds the relative number of these shifts by $`C_A(\delta/b)(\kappa+\delta/b)^{A-1}`$.

Consequently, on any hypothetical slow sequence $`(\ln Y)/m\to0`$, for each fixed $`C,D>0`$ one has $`(Z_b-1)/Y=o(b^{-D})`$ whenever $`b\to\infty`$ and $`b\le\kappa^{-C}`$. To see this, use (4) with a fixed $`A`$ sufficiently large in terms of $`C,D`$. A fixed-power lower tail in this range would exclude a slow sequence, but such a lower tail is not known. The diagonal $`1/Y`$ must be restored for the total normalized mass.

Combining (1) and (4) at $`b=\lfloor1/\lambda\rfloor`$, where $`k\ge1`$ and $`0<\lambda=k\ln Y/L\le1/2`$, yields the all-prime amplification

```math
 Y\gg_A (|T_k|-1)\left(\frac{L}{k\ln Y}\right)^A .                   \tag{6}
```

Indeed $`b\ge2`$, $`b^{-1}\le2\lambda`$, $`\kappa\le\lambda/\ln2`$, and each nonzero member of $`T_k`$ contributes at least $`e^{-1}`$. The gain over the Pollard comparison holds for every fixed $`A`$ under the correspondingly small growth hypothesis. At $`L\asymp m\asymp N`$, the optimizing range has $`k\ll m/\ln Y`$. Since the original logarithmic-width dissociation bound gives $`\ln Y\gg m(\ln\ln m/\ln m)^3`$, the elementary count $`|T_k|\le(2m+1)^k`$ remains $`\exp(o(m))`$ there, even for the entire union of masks. Thus this use of the mask lower bound and the budget does not give a fixed positive exponent unconditionally. The content of (3)–(5) is the uniform suppression of the actual off-zero moments by arbitrary fixed powers throughout the specified range. [Every-prime dissociation bound at logarithmic widths](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width).

## A scale-dependent expansion factor

In the same width and order range there is a constant $`\kappa_0>0`$, depending only on $`c_0,C_0`$, such that at $`\kappa\le\kappa_0`$

```math
 |B(2t)|>\kappa^{-1/24}|B(t)|\quad(\kappa\le t\le1/4),\qquad
 (Z_{\lfloor1/\kappa\rfloor}-1)/Y\le\exp[-c(\ln(1/\kappa))^2]        \tag{7}
```

for an absolute $`c>0`$. We track the rank dependence in the progression argument. Write $`Q=\ln p`$, let $`r\ge1`$ and $`V`$ be the rank and volume of a progression containing at least half of the original powers, and put $`B=\ln((r+2)(r+1)!V)`$ in this argument.

If $`m\ge16(r+2)`$, a block of at most $`8(r+2)`$ consecutive sites contains at least $`r+2`$ hits, by partitioning all sites into blocks of this length and a remainder. Attach a leading coordinate one to the coordinate vector for each hit. Any $`r+2`$ such columns have a nonzero integral relation of coefficient length at most $`e^B`$. Indeed, for a minimally dependent subset the signed maximal minors on independent rows give the relation, and each determinant is at most $`(r+1)!V`$. Its coefficient sum is zero. It produces a polynomial vanishing at $`x`$ modulo $`p`$; shifting its smallest index to zero inside the short block gives degree at most $`8(r+2)`$. Assume $`B<Q/4`$, so the relation is nonzero modulo $`p`$. Some primitive irreducible factor $`F`$ is marked at $`x`$, with degree $`d\le8(r+2)`$, root $`\alpha`$ and $`H=\ln M(F)\le B`$ by the coefficient length bound. A cyclotomic factor would force $`m\le\mathop{\mathrm{ord}}_p(x)\le2d^2`$ by the totient bound.

For nontorsion $`F`$, put $`h_*=H/d`$. The elementary bound $`h_*^{-1}\ll d^3`$ holds including for nonmonic polynomials and nonunits. For a unit, choose a prime $`\ell\in(4d,8d)`$. If the largest conjugate modulus $`R`$ satisfied $`R^{8d^2}\le2`$, the first $`d`$ power sums of the roots and of their $`\ell`$-th powers would all be integers of magnitude at most $`2d`$. They agree modulo $`\ell`$, hence agree as integers. Newton's identities would identify the two multisets, forcing torsion. Otherwise $`h_*\ge(\ln R)/d\gg d^{-3}`$. For a nonintegral number or an integral nonunit, $`H\ge\ln2`$.

If $`dB\le Q/4`$, partition the sites into intervals of length $`T=\lfloor Q/(2H)\rfloor`$, allowing a short last interval. Then $`T\ge Q/(4H)`$. Every determinant relation $`G`$ within one such interval also vanishes at $`\alpha`$: otherwise its nonzero integral resultant with $`F`$ has absolute value at most $`\|G\|_1^d e^{(T-1)H}<p`$ but is divisible by $`p`$. For a native relation $`G(\alpha)=0`$ whose highest two exponents have gap $`g`$, comparison at all expanding places gives $`g h_*\le\ln\|G\|_1`$. In detail, writing $`a\ne0`$ for the leading coefficient, at each expanding archimedean place one has $`|\alpha|^g\le(\|G\|_1-|a|)/|a|`$. At each expanding finite place the ultrametric bound gives $`|\alpha|_v^g\le1/|a|_v`$. Summing normalized logarithms gives the inequality. Hence the interval cannot have $`r+2`$ hits successively spaced at least $`s=\lfloor B/h_*\rfloor+1`$ apart. Greedy selection covers its hits by at most $`r+1`$ intervals of $`s`$ sites. Since $`B/h_*\ge1`$, summing the at least $`m/2`$ hits gives, with an absolute implied constant,

```math
 1\ll(r+1)\left(d^3B/m+dB/Q\right).
```


Now suppose a scale in (7) doubles by at most $`D=\kappa^{-1/24}`$. Green–Ruzsa's explicit bounds give rank $`r\ll D^4\ln(2D)`$ and progression size at most $`2Y\exp(CD^4\ln^2(2D))`$. Write $`u=\ln(2/\kappa)`$. Since $`Y\ge2`$, $`1/m\le\kappa`$. Thus $`r\ll\kappa^{-1/6}u`$, and when $`\kappa`$ is sufficiently small the progression has size less than $`p`$, its subgroup is trivial, and $`B\ll\kappa m+\kappa^{-1/6}u^2`$. In particular $`r^2=o(m)`$, $`dB=o(Q)`$ since $`d\le8(r+2)`$, and

```math
 (r+1)^4 B/m\ll \kappa^{1/3}u^4+\kappa^{1/6}u^6=o(1).
```

These estimates first exclude the short-width, coefficient-size and torsion exceptions, then contradict the bound obtained from the $`m/2`$ hits. This proves expansion at all the indicated scales. Put $`a=\ln(1/\kappa)/(24\ln2)`$. Dyadic iteration gives $`|B(t)|\le2Y(4t)^a`$ throughout $`[\kappa,1/4]`$. At $`t=\sqrt\kappa`$, the mass of $`h^b`$ off zero in this ball is at most $`2Y(4\sqrt\kappa)^a`$; the remainder is at most $`Y(1-\sqrt\kappa)^{b-1}`$, since $`\sum h=Y`$. Taking $`b=\lfloor1/\kappa\rfloor`$ proves (7).

## What remains after removing the linear term of the logarithm

Let $`S`$ be nonempty and proper, so $`h(z)<1`$ away from zero. For $`2Y-1\le p`$, summing (2) without the diagonal gives

```math
 \sum_{z\ne0}-\ln(1-h(z))
 \le 2\big[(Y-1)\ln Y-\ln((Y-1)!)\big]\lt 2Y .
```

All terms in the power series are nonnegative, and the integral of $`-\ln v`$ from zero to one bounds the factorial expression after normalization. The linear term is exactly $`Y-1`$. For the remainder

```math
 R=\sum_{z\ne0}\big[-\ln(1-h(z))-h(z)\big]
   =\sum_{b\ge2}(Z_b-1)/b,
```

one has the following comparison whenever $`2Y<p`$:

```math
 (Z_2-1)/2\le R\le8(Z_2-1).
```

The series gives the lower bound. For $`0<t\le1/2`$, use $`j=\lfloor1/(2t)\rfloor`$ and $`jB(t)\subset B(1/2)`$. This last set is proper: if all shifts had overlap at least $`1/2`$, then $`Y=\sum h\ge p/2`$. Cauchy–Davenport gives $`|B(t)|-1\le4t(|B(1/2)|-1)\le16t(Z_2-1)`$. For $`g(v)=-\ln(1-v)-v`$, $`g(v)\le v^2`$ at $`v\le1/2`$ by its power series. The high values have base cost at most $`4g(1/2)(Z_2-1)`$. Integrating the remaining part using $`g'(1-t)=(1-t)/t`$ and the last ball bound costs at most $`16(Z_2-1)\int_0^{1/2}(1-t)\,dt=6(Z_2-1)`$. The total coefficient $`1+4g(1/2)+6`$ is less than eight. The original support has conductance at most $`\kappa/2`$, so the all-prime energy theorem gives $`Z_2/Y=o(1)`$ on any slow sequence in the stated regime. The full logarithmic sum is therefore $`Y-1+o(Y)`$. The vanishing remainder and the scale-dependent moment estimate are necessary features of a hypothetical slow sequence; the uniform positive lower bound on $`(\ln Y)/m`$ remains open. [All-prime energy estimate, (6)](how-often-powers-visit-a-fixed-rank-progression-at-every-prime.md#sets-with-many-additive-quadruples).
