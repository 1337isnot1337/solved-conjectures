# A common interval for nondegenerate representations by signed powers

Fix a nontorsion algebraic unit $`\alpha`$, a nonzero target $`v\in\mathbb Q(\alpha)`$ and an integer $`t\ge1`$. A representation uses at most $`t`$ distinct integer exponents with coefficients in $`\{-1,1\}`$. It is nondegenerate if no nonempty subset of its terms sums to zero. **One interval of consecutive exponents meets every nondegenerate representation of the target.** Its length is independent of the target and of the range from which the exponents are taken.

Count each embedding of $`\mathbb Q(\alpha)`$ separately. Put $`\rho_\sigma=|\sigma(\alpha)|`$, let $`u`$ count those with $`\rho_\sigma=1`$, and write

```math
 H=\sum_{\rho_\sigma>1}\ln\rho_\sigma=\ln M(\alpha)>0,
 \qquad
 A_c=\sum_{\rho_\sigma\ne1}
       \ln\frac{c}{1-\exp(-|\ln\rho_\sigma|)}.
```

The interval may be taken to have the following number of sites, including both ends.

```math
  1+G_t(c),\qquad
  G_t(c)=\left\lfloor\frac{A_c+u\ln t}{H}\right\rfloor .
```

Use $`c=2`$ for arbitrary signs. Use $`c=1`$ if a sign has been prescribed at each site and every representation respects it. The same $`c=1`$ bound holds for a family of pairwise disjoint representations with arbitrary signs. When $`u=0`$ one interval for the given target meets all representations of all finite sizes.

## Splitting at a gap

Subtract two representations. The resulting signed Laurent polynomial has coefficient magnitudes at most $`c`$ and total absolute coefficient sum at most $`2t`$. Consider a gap in the union of their sites from $`a`$ to $`b`$, with $`g=b-a`$. Let $`z`$ be the value of the terms on the right multiplied by $`\alpha^{-b}`$. It also equals the negative of the normalized left sum. The unit assumption makes $`z`$ integral even for Laurent exponents. At each expanding embedding use the left sum and at each contracting embedding use the right sum. These give

```math
 |\sigma z|\le
 \begin{cases}
 c\rho_\sigma^{-g}/(1-\rho_\sigma^{-1}) & \rho_\sigma>1,
 \\ c/(1-\rho_\sigma) & \rho_\sigma\lt1 .
 \end{cases}
```

At a unit-circle embedding both sums bound the same magnitude. The smaller of the two absolute coefficient sums is at most $`t`$. Consequently $`|N(z)|\le\exp(A_c-gH)t^u`$. If $`g>G_t(c)`$, integrality forces $`z=0`$. Cutting at all such gaps shows that the difference sums to zero on each resulting component, including when the two rows cancel at some sites. This is the integral-norm argument underlying gap theorems for lacunary polynomials. [Lenstra's gap theorem and its factorization context](https://www-verimag.imag.fr/~grenetb/publis/Gre15.pdf#page=1)

## Finding one interval for every row

Write $`G=G_t(c)`$. First take a nonempty finite family of representations. In each row separately, split at successive exponent gaps greater than $`G`$. Among all components of all rows choose one, $`C`$, whose last site $`b`$ is as small as possible. Its signed sum is nonzero by nondegeneracy.

Every other row has a site within distance $`G`$ of some site of $`C`$. Otherwise $`C`$ would be isolated in the union of those two rows, and the preceding splitting result would force its signed sum to be zero. The component of the other row containing the nearby site has a site at or below $`b+G`$ and ends at or above $`b`$. With successive gaps at most $`G`$, it meets $`[b,b+G]`$. The chosen row meets the interval at $`b`$.

For an infinite family, fix one representation. Only finitely many integer intervals of this length meet it. If each interval missed another row, those finitely many rows together with the fixed one would contradict the finite-family result. This argument also gives the assertion for all arities when $`u=0`$, since then the same bound works for every finite family. An empty family imposes no restriction.

In particular, if $`k`$ pairwise disjoint nondegenerate rows represent the same nonzero target with at most $`t`$ terms each, then

```math
                   H(k-1)\le A_1+u\ln t.
```

For a Salem number $`\beta>1`$ of degree $`d`$, this reads $`(k-1)\ln\beta\le 2\ln(1/(1-\beta^{-1}))+(d-2)\ln t`$. At a fixed Salem number, producing more disjoint rows forces the maximum number of terms to grow at least exponentially in $`k`$. For example, take $`2k`$ disjoint nondegenerate rows of equal size $`t`$ and equal nonzero value. Give one group of $`k`$ rows an overall minus sign. Pairing the two groups can yield at most $`k!`$ primitive partitions. Their contribution per site is at most $`k^{1/(2t)}\le((1+G_t(1))/2)^{1/(2t)}`$. This tends to one as $`t\to\infty`$ at any fixed source, even when the occupied sites interleave.

## A bound directly in the finite cyclic group

Take a signed list $`W`$ on $`m\ge1`$ distinct integer sites in any abelian group. For $`t\ge1`$, define $`g_t`$ to be the largest gap between successive occupied sites of any primitive signed zero sum on at most $`2t`$ of the list's sites. Here the signs in the zero sum may be chosen freely. Put $`g_t=0`$ if there is no such gap. Let $`q_t`$ be the maximum number of the list's sites lying in any interval of $`g_t+1`$ consecutive integers.

Any two representations of the same nonzero value using at most $`t`$ sites and respecting the given signs have a difference with at most $`2t`$ sites and coefficients of magnitude at most one. Partition its support into primitive signed zero sums by successively removing a minimal zero subsum. No such part can straddle a gap greater than $`g_t`$ in the union of the two rows. The difference therefore vanishes on each component. The common-interval proof applies verbatim, with $`g_t`$ in place of $`G_t(c)`$.

For a fixed sign at every site let $`Z_{\le s,b}(W)`$ count unordered partitions of the whole word into $`b`$ primitive parts, each of size at most $`s\ge2`$. Write $`Z_{\le s}(W)`$ for the count over all part numbers. Then

```math
 Z_{\le s,b}(W)\le q_{s-1}^{\,m-b},
 \qquad
 Z_{\le s}(W)\le q_{s-1}^{\,m-\lceil m/s\rceil}.
```

Start each new part at the least unused site. Until it closes, its partial sum is nonzero. Its remaining sites in any valid completion nondegenerately represent the negative of that sum, with at most $`s-1`$ terms. Choose one common interval for all such tails by a deterministic rule. For the partition being encoded, append the least site of its tail in that interval. This step has at most $`q_{s-1}`$ choices. A zero sum forces closure by primitivity. Thus the encoding recovers the unordered parts, with one forced starting move per part. The decision tree has at most $`q_{s-1}`$ branches per paid move, and its terminal histories with $`b`$ parts use exactly $`m-b`$ paid moves. All histories use at most $`m-\lceil m/s\rceil`$ paid moves, which gives the second bound directly. For native powers of a unit the same argument works using the maximum occupancy of an interval of $`1+G_{s-1}(1)`$ sites.

For the application let $`n=\lfloor\log_2 p\rfloor`$ and let $`h=n^{-1}\ln K`$, where $`K`$ counts the ordinary binary subset sums of $`1,y,\ldots,y^{n-1}`$ in the additive group modulo $`p`$. If a signed subword on $`m\le n`$ sites attains the earlier lower bound $`Z_{\le s}(W)\ge(1/(22h))^n>1`$, the group itself must satisfy

```math
       q_{s-1}\ge (1/(22h))^{\,n/(m-\lceil m/s\rceil)} .
```

In particular a primitive signed zero of size at most $`2s-2`$ must have an internal gap of at least this quantity minus one in the chosen ordering. This applies separately to every ordering of the sites, since reordering preserves the partition count. The algebraic estimate depends on the unit and can grow with its degree. The uniform positive lower bound for $`h`$ over all eligible multipliers on a density-one prime set remains open. [Earlier partition lower bound, PR #1332](https://github.com/1337isnot1337/solved-conjectures/pull/1332) · [Finite-field formulation](https://arxiv.org/abs/1810.13363)
