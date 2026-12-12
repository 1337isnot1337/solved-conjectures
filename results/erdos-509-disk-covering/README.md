# Erdős–Herzog–Piranian disk-covering conjecture

**Partial result.** [Erdős 509](https://www.erdosproblems.com/509) asks whether the set $`\{z:|P(z)|\le1\}`$ of every monic nonconstant complex polynomial admits a finite disk cover of total radius at most two. The general case remains open.

**Lean status:** none. Written proofs with author checks. No independent review. The [rational tests](check_power_maps.py) check finite instances of the construction. [Sources and proof audit](POWER-AUDIT.md) · [Issue #839](https://github.com/1337isnot1337/solved-conjectures/issues/839)

## A sharp bound for inverse images

Let $H(E)$ be the infimum of the sums of radii of finite disk covers of a compact plane set $E$. For each integer $m\ge2$,

```math
 H(\{z:z^m\in E\})^m\le m H(E).
```

The factor $m$ is best possible even when $E$ is a finite union of intervals on the nonnegative real axis. The [proof](POWER-MAPS.md) combines separate disks for the inverse branches with a disk centered at the origin. It decides which branches to group using only the centers and radii in the given cover.

## Consequences for polynomial lemniscates

* **Rotations.** If the root multiset is invariant under a rotation of finite order $m\ge3$, a finite cover costs less than $`(2.59m)^{1/m}<2`$. The multiplicity at the center is unrestricted.
* **Quadratic compositions.** Among compositions of monic quadratics with total degree $n$ the largest minimum cost is $`2^{1-1/n}`$. A rescaled Chebyshev polynomial attains it.
* **Collinear roots.** When all roots lie on a line, the minimum cost is half the length of the intersection of the lemniscate with that line. The same sharp degree bound holds. A [strip estimate](COLLINEAR.md) allows all the roots to move off the line while retaining the bound two.

These conclusions allow disconnected lemniscates. [Power-map proof and applications](POWER-MAPS.md) · [Collinear proof and strip width](COLLINEAR.md)
