# Erdős–Herzog–Piranian disk-covering conjecture

**Partial result.** [Erdős 509](https://www.erdosproblems.com/509) asks whether the set $`\{z:|P(z)|\le1\}`$ of every monic nonconstant complex polynomial admits a finite disk cover of total radius at most two. The estimates here apply to special families.

[Sepehr Karimi’s Lean proof](https://github.com/ksepehr/open-math-agents/blob/20df56514ddfece41847a827cc3bfc15aedffc86/proofs/Erdos509.erdos_509.lean) of the general radius bound was [public on 15 December 2026](https://github.com/lefttosolve2/open-math-agents/pull/298833). [Leo Gao’s proof of 16 December](https://github.com/Leo66Gao/erdos509-palomar/tree/54ebacfd169df0bb6e1002b40183d8d706f95416) gives at most $`n`$ closed disks of positive radii for degree $`n\ge1`$. His [registered Lean port](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000181-v1.json) includes optimality of two. [Erdős Problem a Day](https://erdosproblemaday.com/day/509-lemniscate-disk-cover-radius-two-lean-rebuilt) reports checking both proofs against the Formal Conjectures statement.

[Zhu Jiaqi’s formalization](https://github.com/ZENUE12/erdos-509-palomar/blob/f2e56f9de194815b9e6a6f079882c8ba3c159088/Challenge.lean), [registered on 19 December](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000277-v1.json), gives at most $`n`$ disks with total radius **strictly less than two**. These conclusions are compatible. For each polynomial the sum can be smaller than two, yet no single smaller constant works for every degree.

**Lean status:** partial. The inverse-image bound and the sharp bound for compositions of monic quadratics have a [Lean proof](FORMALIZATION.md) using only the standard axioms. Written proofs with author checks. No independent review. The [rational tests](check_power_maps.py) check finite instances of the construction. [Sources and proof audit](POWER-AUDIT.md) · [Issue #839](https://github.com/1337isnot1337/solved-conjectures/issues/839)

## Two connected components

**Two-component follow-up.** The [Erdős Frontier Atlas draft](https://github.com/techno-optimist/erdos-frontier-atlas/blob/362293db4abfcb2fae1de5ec56234acab7062928/experiments/codex-509-capacity-20261214/two.md#L1-L17) cites our two-interval comparison and proposes the sharp constant for arbitrary pairs of nondegenerate continua. The archive also contains [a 2.05 estimate](https://github.com/techno-optimist/erdos-frontier-atlas/blob/362293db4abfcb2fae1de5ec56234acab7062928/experiments/codex-509-capacity-20261214/uniform.md) and a separate [regular-polygon capacity comparison](https://github.com/techno-optimist/erdos-frontier-atlas/blob/362293db4abfcb2fae1de5ec56234acab7062928/experiments/codex-509-capacity-20261214/polygon.md). The general proofs linked above cover lemniscates with any number of components.

Suppose $E,F$ are nondegenerate plane continua, $a\in E$, $b\in F$, and $c$ denotes logarithmic capacity. The [two-interval comparison](TWO-CONTINUA.md) implies

```math
 c(E\cup F)\ge\min\{c(E)+c(F),|a-b|/4\}.
```

This proves the conjecture for two components whenever two opposite points determine the smallest enclosing disk. The proof transfers the equilibrium energy of two real intervals to the two continua. The remaining two-component geometry has three supporting points forming an acute triangle.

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
