# Typical deletion orders in translatable semigroups

[Bienvenu, Girard and Lê, Section 1.4, p. 9](https://ems.press/content/serial-article-files/37164?nt=1#page=9) ask for the asymptotic of the typical deletion order for a fixed translatable semigroup. The leading constant is **two**, uniformly over all such semigroups. For the two-sided integers and other classes of groups we determine the entire function.

## Statement

An infinite cancellative abelian semigroup $`T`$ is translatable if $`T\setminus(x+T)`$ is finite for every $`x\in T`$. The order of $`A\subseteq T`$ is the least positive $`h`$ such that $`hA`$ is cofinite in $`T`$, or infinity if none exists. Sums use exactly the indicated number of terms and allow repetitions. The number $`S_T(h)`$ is the least bound on the orders after all but finitely many singleton deletions, valid for every basis of order at most $`h`$.

**Uniform theorem.** For $`h\ge8`$ and $`k`$ the least integer at least two with $`h-k\le (k+1)2^{k-1}`$,

```math
2h-3k\ \le\ S_T(h)\ \le\ 2h-1.
```

In particular, the error from $`2h`$ is at most logarithmic, since $`k\le\lceil\log_2 h\rceil`$. The [proof of the uniform theorem](uniform.md) handles small dilates by a vector space construction. It bounds the number of omissions in translates of short sumsets and uses that bound to choose which marks a representation must contain. The non-group case uses the classification of translatable semigroups and the [earlier one-sided theorem](https://github.com/1337isnot1337/solved-conjectures/issues/1597). The published upper bound $`2h`$ already gives the asserted asymptotic together with the new lower bound.

**Exact theorem.** Let $`G`$ be an infinite abelian group. Suppose $`G`$ has exponent two or that $`|\{dg:g\in G\}|=|G|`$ for every positive integer $`d`$. Then

```math
S_G(1)=1,\qquad S_G(h)=2h-1\quad(h\ge2).
```

The dilate hypothesis holds for infinite torsion-free groups, infinite divisible groups and all countable abelian groups of unbounded exponent. In the last case a finite dilate would be killed by some positive integer, giving a bound on the exponent of the whole group. For a fixed $`h\ge2`$ it suffices to impose the dilate hypothesis through $`2h-1`$.

**Prime-field quotients.** The [common-term construction](sharp.md) gives the same exact value at each $`h\ge3`$ if $`G/(p\cdot G)`$ is infinite for a prime $`p=2`$ or $`p\ge h-2`$. In particular $`S_G(h)=2h-1`$ at orders three, four and five in **every infinite abelian group**. This extension concerns infinitely many singleton deletions. The simultaneous assertion below uses the hypotheses of the symmetric construction.

## Meaning and proof

The [symmetric construction](proof.md) in the exact theorem produces a basis of order $`h`$ attaining $`2h-1`$ after **every** nonempty deletion of cardinality less than $`|G|`$. In particular this holds for every nonempty finite deletion, giving the lower bound. It follows that the minimum over single deletions, maximized over those bases, also equals $`2h-1`$.

For the matching upper bound use the [uniform group and semigroup theorem](https://github.com/1337isnot1337/solved-conjectures/blob/b87b25bc55efbef72c2d3485f59e09266ef9b7e4/research/grekos-exact-order/extension.md) and its [array proof](https://github.com/1337isnot1337/solved-conjectures/blob/b87b25bc55efbef72c2d3485f59e09266ef9b7e4/research/grekos-exact-order/upper.md) from [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620). A basis of order at most $`h`$ has $`hA`$ cofinite by translation. The theorem makes $`(2h-1)(A\setminus\{a\})`$ cofinite except at finitely many $`a`$. The value at one is immediate from cofiniteness.

## Scope and verification

The [source comparison and self-review](REVIEW.md) include finite checks of the [symmetric construction](check.py), the [vector argument](check_vector.py) and the [prime-field extension](check_sharp.py). There is no independent review or Lean verification. The proofs do not depend on the computations. [Issue 1719](https://github.com/1337isnot1337/solved-conjectures/issues/1719) records the new results.

The exact theorem uses both signs. The [simultaneous orders three and four over the nonnegative integers](https://github.com/1337isnot1337/solved-conjectures/issues/1713), the separate one-sided exact formula at higher orders and the exact values for general groups remain open here.
