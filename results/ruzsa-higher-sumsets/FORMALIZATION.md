# Lean formalization of the higher sumset bounds

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3480) with Claude Sonnet 5.6.

This page covers Theorem 1 and the general upper bound of the [exponent proof](PROOF.md), and Theorem 2 of the [exact-size note](EXACT.md). The [Lean source](../../lean/Conjectures/RuzsaHigherSumsets.lean) is one module with namespace `RuzsaHigherSumsets`. It uses no published result as a hypothesis.

## Objects

`excessValues G r h m D` is the set of natural numbers $`n`$ for which there are finite nonempty $`A,B\subseteq G`$ with $`|A|=m`$, $`|A+rB|=m+D`$ and $`|A+hB|=m+D+n`$. Here $`jB`$ is Mathlib's pointwise `j • B`, the $`j`$-fold sumset. A pair $`(m,D)`$ is attainable when this set is nonempty. A torsion-free abelian group is an `AddCommGroup` with `IsAddTorsionFree`. `order r h m D` is the real number

```math
\begin{cases} D^{2-r/h}, & D\le m,\\ m^{2-r/h}(D/m)^{h/r}, & D\gt m. \end{cases}
```

## Statements

**Theorem 1** is `theorem1`. In every nontrivial torsion-free abelian group and for all $`1\le D\le m`$, the set `excessValues G 1 2 m D` has a greatest element $`M`$, and

```math
\frac{D^{3/2}}{24}\le M\le D\sqrt{\frac{1+2D+D^2/m}{2}} .
```

`theorem1_sharp` gives the same statement with the lower bound $`D^{3/2}/(12\sqrt3)`$ of §3 of the written proof, for all $`1\le D\le m`$.

`excessValues_eq_int` states that every nontrivial torsion-free abelian group gives the same set of values as $`\mathbb Z`$, for all $`r\le h`$.

**The general upper bound** (bound (2)) is `excess_le_order`. For $`1\le r\lt h`$ and $`p=h/r`$ there is $`C\gt 0`$, depending only on $`r,h`$, such that for all finite nonempty $`A,B`$ in any torsion-free abelian group with $`|A+rB|=|A|+D`$,

```math
|A+hB|-|A+rB|\le C\,D\,\bigl(D(1+D/|A|)^{p-1}\bigr)^{1-r/h} .
```

The explicit form before simplification is `excess_le`, and the sharper bound for $`r=1,h=2`$ is `excess_two_le`.

**Theorem 2** is `theorem2`. For $`1\le r\lt h`$ there are $`c,C\gt 0`$, depending only on $`r,h`$, such that for every nontrivial torsion-free abelian group and every attainable pair with $`m\ge 1`$ and $`D\gt 0`$, the set of values has a greatest element $`M`$ with $`c\cdot\mathrm{order}\le M\le C\cdot\mathrm{order}`$.

The other claims about which sizes occur, again for $`1\le r\lt h`$ and nontrivial torsion-free groups:

| Claim | Theorem |
| --- | --- |
| For $`D=0`$ and $`m\ge 1`$ the only value is zero | `excess_eq_zero` |
| No pair with $`0\lt D\lt r`$ is attainable | `not_attainable` |
| Every pair with $`r\le D\le m`$ is attainable | `attainable_of_le` |
| Only finitely many pairs with $`m\ge 1`$ and $`D\ge r`$ are not attainable | `finite_not_attainable` |

**Prescribed iterated sumsets** (statement (6)) is `exists_card_nsmul_eq`: for $`1\le r\lt h`$ there are $`T_0,C`$ such that every $`T\ge T_0`$ has a set $`B\subset\mathbb Z`$ with $`|rB|=T`$ and $`T^h\le C\,|hB|^r`$.

## How the proof differs from the written one

The written upper bound cites Plünnecke's inequality from order $`r`$ to order $`h`$. Mathlib has the case that starts at order one, so the module proves the general case as `pluennecke`: for $`1\le r\le h`$ and nonempty $`A`$, some nonempty $`X\subseteq A`$ satisfies

```math
|X+hB|^r\,|A|^h\le |A+rB|^h\,|X|^r .
```

It follows G. Petridis, [Plünnecke's inequality](https://arxiv.org/abs/1101.2532), which takes a separating set of minimum weight in the addition graph and needs neither Menger's theorem nor product graphs.

The projection bound $`e^r\le d^h`$ (`card_pow_le_of_projections`) is proved from the arithmetic and geometric mean inequality applied to ratios of prefix counts, instead of through entropy.

For $`D\le m`$ one construction (a block with one gap and isolated starting points) covers both the thin bases and the bounded values of $`D`$. Isolated starting points are placed in separate layers of $`G\times\mathbb Z`$, and finite configurations are then moved to $`\mathbb Z`$.

The sets $`qB_0`$ are counted by a recursion on the axis lengths (`card_axes`, `cnt`). The general elementary symmetric formula (2) of the exact-size note is not stated separately. Section 4 of that note also describes a block on which formula (3) holds for every product; the module keeps only the overlaps it needs for Theorem 2, so that claim is not stated.

## Not covered

The historical and source-comparison remarks of the written pages and the two numerical examples in the review record are not formalized. No leading constant is claimed to be optimal, and nothing is said about uniformity in $`r,h`$.
