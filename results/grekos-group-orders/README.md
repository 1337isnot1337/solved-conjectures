# Typical deletion orders in translatable semigroups

The typical order after deleting one element from an additive basis of order at most $`h`$ is **exactly $`2h-1`$ in every infinite abelian group**. Over all translatable semigroups it is within one of this value. This answers the [asymptotic question of Bienvenu, Girard and Lê, Section 1.4, p. 9](https://ems.press/content/serial-article-files/37164?nt=1#page=9) and gives the sharp bound in the group setting of [Lambert, Lê and Plagne, Theorem 7](https://arxiv.org/pdf/1508.02662#page=5).

For comparison, [Xiao-Hui Yan, Theorem 1.1](https://www.researchgate.net/publication/418987456_The_exact_value_of_Grekos%27_S_function) states the exact value $`2h-1`$ for integer bases. The infinite-group conclusion here ranges over other ambient groups as well. The bounds for general translatable semigroups leave a gap of one for $`h\ge4`$.

## Statement

An infinite cancellative abelian semigroup $`T`$ is translatable if $`T\setminus(x+T)`$ is finite for every $`x\in T`$. The order of $`A\subseteq T`$ is the least positive $`h`$ such that $`hA`$ is cofinite in $`T`$, or infinity if none exists. Sums use exactly the indicated number of terms and allow repetitions. The number $`S_T(h)`$ is the least bound on the orders after all but finitely many singleton deletions, valid for every basis of order at most $`h`$.

**Theorem.** For every such $`T`$ and every infinite abelian group $`G`$,

```math
2h-2\ \le\ S_T(h)\ \le\ 2h-1,\qquad
S_G(h)=2h-1\qquad(h\ge2).
```

At one the value is one by cofiniteness. In particular $`S_T(h)/h\to2`$ uniformly in $`T`$. For every $`T`$ the values at two and three are respectively three and five. The value for groups at two was already known.

## Meaning and proof

For an upper bound, the [uniform group and semigroup theorem](https://github.com/1337isnot1337/solved-conjectures/blob/b87b25bc55efbef72c2d3485f59e09266ef9b7e4/research/grekos-exact-order/extension.md) and its [array proof](https://github.com/1337isnot1337/solved-conjectures/blob/b87b25bc55efbef72c2d3485f59e09266ef9b7e4/research/grekos-exact-order/upper.md) from [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620) give $`2h-1`$. For a lower bound we need infinitely many bad deletions in a single basis at each order.

* The [symmetric construction](proof.md) gives a stronger result if $`G`$ has exponent two or $`|\{dg:g\in G\}|=|G|`$ for $`1\le d\le 2h-1`$. One basis of order $`h`$ attains $`2h-1`$ after **every** nonempty deletion of cardinality less than $`|G|`$. This includes the two-sided integers, all infinite torsion-free or divisible groups and every countable abelian group of unbounded exponent. In the last case a finite dilate would be killed by some positive integer, bounding the exponent of the whole group.
* The [prime-field construction](sharp.md) handles every remaining group. In a vector space we arrange that deleting each of infinitely many specified elements loses its sum with a common element. Passing to an infinite kernel makes the losses infinite. For odd primes the key is to protect the common sum even for new unmarked terms. This limits the cancellation possible when two short words of different lengths have the same value.
* The [reduction and lifting argument](uniform.md) combines these results and treats non-groups by the classification of translatable semigroups and the earlier one-sided theorems [at general orders](https://github.com/1337isnot1337/solved-conjectures/issues/1597) and [at order three](https://github.com/1337isnot1337/solved-conjectures/issues/1575).

## Deleting a finite set

For a regular deletion of size $`k`$, the remaining set must still be a basis. Write $`X_T(h,k)`$ for the maximum remaining order and $`S_T(h,k)`$ for the bound required only outside a finite exceptional family in each basis. For $`h,k\ge2`$ the [finite-deletion theorem](sets.md) gives

```math
X_T(h,k-1)\le S_T(h,k)\le X_T(h,k-1)+h-1.
```

* In unbounded exponent, at fixed $`k`$ the maximum grows like $`h^{k+1}`$ up to constants and the typical order like $`h^k`$. At fixed $`h`$ **both** grow like $`k^{h-1}`$. A [quotient counterexample](sets.md#the-quotient-lift-at-fixed-order) identifies the problem in the earlier fixed-order lower bound.
* In [bounded exponent](bounded.md) the growth is logarithmic in $`k`$ at fixed $`h`$, with a sharp leading constant. In particular equality of the two functions holds for almost all deletion sizes at fixed order. This answers the [question about strict inequality before Theorem 10](https://ems.press/content/serial-article-files/37164?nt=1#page=9) in the negative in general.

## Beyond translatability

The [face criterion](faces.md) characterizes regular finite deletions in any infinite cancellative abelian monoid finitely generated modulo its units. It gives a uniform order bound, finiteness of all essential subsets in a basis and a bound on their number at each fixed size. These address the extension discussed on [page 8 of the same paper](https://ems.press/content/serial-article-files/37164?nt=1#page=8).

The [boundary construction](boundary.md) gives a sharp distinction when the group of differences has unbounded exponent. For fixed deletion size $`k`$ as the order $`h`$ grows, the typical order is of smaller order than the maximum **exactly when the monoid is translatable**. In higher-dimensional positive orthants both grow like $`h^{k+1}`$ up to constants. The construction uses infinitely many intervals of increasing heights in one basis.

## Scope and verification

The [source comparison and self-review](REVIEW.md) include finite checks of the [symmetric construction](check.py), [length inequalities](check_vector.py), [prime-field construction](check_sharp.py), [finite-set estimates](check_sets.py) and [face bounds](check_faces.py). There is no independent review. The proofs do not depend on the computations.

**Lean status:** partial. [`GrekosGroupOrders.lean`](../../lean/Conjectures/GrekosGroupOrders.lean) proves the upper bound $`S_G(h)\le 2h-1`$ in every infinite abelian group and the equality $`S_G(h)=2h-1`$ under either hypothesis of the symmetric construction, which includes all torsion-free and all divisible groups. The prime-field construction, the quotient lifting and the semigroup bounds are not formalized. See the [formalization scope](FORMALIZATION.md). [Issue 1719](https://github.com/1337isnot1337/solved-conjectures/issues/1719) records the results.

The exact group theorem concerns the typical order. Attainment after every deletion is asserted only under the hypotheses of the symmetric construction above. The [simultaneous orders three and four over the nonnegative integers](https://github.com/1337isnot1337/solved-conjectures/issues/1713) and the [one-sided exact formula at higher orders](https://github.com/1337isnot1337/solved-conjectures/issues/1620) are separate questions.
