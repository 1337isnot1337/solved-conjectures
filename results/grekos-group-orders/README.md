# Typical deletion orders in infinite abelian groups

[Bienvenu, Girard and Lê, Section 1.4, p. 9](https://ems.press/content/serial-article-files/37164?nt=1#page=9) ask for the asymptotic of the typical deletion order for a fixed translatable semigroup. For the two-sided integers and the classes of groups below we determine the entire function.

**Theorem.** Let $`G`$ be an infinite abelian group. Suppose $`G`$ has exponent two or that $`|\{dg:g\in G\}|=|G|`$ for every positive integer $`d`$. Then

```math
S_G(1)=1,\qquad S_G(h)=2h-1\quad(h\ge2).
```

In particular $`S_G(h)/h\to2`$. The dilate hypothesis holds for infinite torsion-free groups, infinite divisible groups and all countable abelian groups of unbounded exponent. In the last case a finite dilate would be killed by some positive integer, giving a bound on the exponent of the whole group. For a fixed $`h\ge2`$ it suffices to impose the dilate hypothesis through $`2h-1`$.

## Meaning and proof

The order of $`A\subseteq G`$ is the least positive $`h`$ such that $`hA`$ is cofinite in $`G`$, or infinity if none exists. Sums use exactly the indicated number of terms and allow repetitions. The number $`S_G(h)`$ is the least bound on the orders after all but finitely many singleton deletions, valid for every basis of order at most $`h`$.

The [symmetric construction](proof.md) produces a basis of order $`h`$ attaining $`2h-1`$ after **every** nonempty deletion of cardinality less than $`|G|`$. In particular this holds for every nonempty finite deletion, giving the lower bound. It follows that the minimum over single deletions, maximized over those bases, also equals $`2h-1`$.

For the matching upper bound use the [uniform group theorem](https://github.com/1337isnot1337/solved-conjectures/blob/b87b25bc55efbef72c2d3485f59e09266ef9b7e4/research/grekos-exact-order/extension.md) and its [array proof](https://github.com/1337isnot1337/solved-conjectures/blob/b87b25bc55efbef72c2d3485f59e09266ef9b7e4/research/grekos-exact-order/upper.md) from [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620). Take $`T=G`$ there, so every translate equals $`T`$. A basis of order at most $`h`$ has $`hA`$ cofinite by translation. The theorem makes $`(2h-1)(A\setminus\{a\})`$ cofinite except at finitely many $`a`$. The value at one is immediate from cofiniteness.

## Scope and verification

The [source comparison and self-review](REVIEW.md) include [finite checks](check.py) of the construction. There is no independent review or Lean verification. The proof is mathematical and does not depend on the computations. The new lower bound is from [issue 1719](https://github.com/1337isnot1337/solved-conjectures/issues/1719). The upper bound is earlier work in this repository.

The basis uses both signs. It leaves open the [simultaneous orders three and four over the nonnegative integers](https://github.com/1337isnot1337/solved-conjectures/issues/1713), the separate one-sided exact formula at higher orders, and groups outside the stated hypotheses.
