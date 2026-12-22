# The three logarithmic densities in Klotz’s problem

Suppose a list of forbidden finite sets of positive integers is closed under multiplication by any positive integer. How dense can a set be if it contains none of them?

Measure density up to $N$ by the sum of reciprocals of the selected numbers divided by $`\log N`$. There are three ways to take the limit.

* Let $a$ be the best lower logarithmic density of a single admissible set.
* Let $b$ be the best upper logarithmic density of a single admissible set.
* For $c$, pick the best set separately at every cutoff, then take the limit.

**The third limit always exists. For nonempty forbidden systems the exact range is**

```math
  0\le a\le b\le c\lt1.
```

Every such triple occurs even when the forbidden sets are just pairs of different integers with one dividing the other. For example, the finite optima can approach a coefficient of 0.9 while every individual set has logarithmic density zero.

[Proof](proof.md) · [Sources, scope and verification](prior-art.md)

## What this answers

[Klotz, pp. 19–22](https://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3213.pdf#page=3), gives sufficient conditions for agreement and raises the question of its generality. The classification settles the unrestricted range. The separate question about one fixed linear equation on p. 23 is answered in [Klotz’s logarithmic density question for one linear equation](../klotz-linear-equation/).

The proof compares reciprocal weights before and after admitting new primes. To separate the limits, one family of forbidden ratios applies permanently and a second applies on alternating intervals. A third rule lets us vary the finite optimum without changing either density of individual sets.

**Lean status:** full. [`KlotzLogarithmicDensity.lean`](../../lean/Conjectures/KlotzLogarithmicDensity.lean) proves the complete classification with only the standard axioms. See the [formalization scope](FORMALIZATION.md).

Written proof with a self-check. No independent review or external refereeing is claimed.
