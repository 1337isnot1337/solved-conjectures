# Lean formalization of the adjacent gcd counterexample

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3719) with Claude Opus 5.6.

The formalization proves the main theorem, the universal upper bound of Appendix A and the finite approximation and attainment results of Appendix B. No published theorem is assumed. The namespace is `ErdosAdjacentGcdPermutations`.

## Definitions

A permutation is an `Equiv.Perm ℕ+`, a bijection of the positive integers. For a permutation $`a`$ the Lean definitions `g`, `L` and `gam` are

```math
g_i(a)=\gcd(a_i,a_{i+1}),\qquad L(a)=\liminf_{i\to\infty}\frac{g_i(a)}{i},\qquad \gamma=\sup_a L(a).
```

`L` and `gam` take values in `ℝ≥0∞`, the extended nonnegative reals. The upper bound below shows that they are finite.

## Main theorem

- `counterexamples`: there are permutations $`a`$ and $`b`$ with $`L(a)=108/215`$ and $`L(b)=125/248`$, where $`1/2\lt 108/215\lt 125/248`$. Both have $`g_{18}=8`$, so neither satisfies $`g_i\gt i/2`$ at every index.
- `exact_liminf`: the value $`125/248`$ with the liminf written out in full.
- `eventually_gcd_gt`: one permutation $`b`$, fixed before $`c`$, has $`g_i(b)\gt ci`$ for all large $`i`$, for every real $`c\lt 125/248`$.
- `not_forall_le_half`: the bound $`L(a)\le 1/2`$ fails for some permutation.
- `gam_bounds`: $`125/248\le\gamma\le 13/24`$. `half_lt_gam` states $`\gamma\gt1/2`$.

**Lean excerpt**

```lean
theorem counterexamples : ∃ a b : Equiv.Perm ℕ+,
    L a = 108 / 215 ∧ L b = 125 / 248 ∧ (1 / 2 : ℝ≥0∞) < 108 / 215 ∧
      (108 / 215 : ℝ≥0∞) < 125 / 248 ∧ g a 18 = 8 ∧ g b 18 = 8
```

## Appendix A

- `finite_inequality` (A.1): for a nonempty list of $`\ell`$ distinct positive integers $`b_1,\ldots,b_\ell`$ with smallest adjacent gcd $`d`$, or $`d=b_1`$ when $`\ell=1`$,

```math
\sum_{i=1}^{\ell}\frac d{b_i}\le\frac{13}{24}(\ell+1).
```

- `L_le_upper`: every permutation satisfies $`L(a)\le 13/24`$.

## Appendix B

The level $`L`$ of the written proof is called `j` in Lean. `sset j M` is the set $`S`$ of integers from 1 to $`M`$ without prime factors greater than $`j`$. `delta j` is $`\delta`$, `minCost (sset j M)` is $`F`$, and `tauB j M`, `QB j M`, `CB j M` are $`\tau`$, $`Q`$, $`C`$. A partition of $`S`$ is a list of nonempty lists whose concatenation lists every element of $`S`$ exactly once. `minCost` is an infimum, and `exists_minCost` shows that some partition attains it.

- `lower_bound` and `upper_bound` (B.1): for $`M\ge1`$, and $`j\ge1`$ in the upper bound,

```math
\frac1C\le\gamma\le\frac{1+2/j}{Q}.
```

- `le_QB` and `QB_le`: $`1-\tau\le Q\le2(1-\tau)`$.
- `tauB_tendsto`: $`\tau\to0`$ as $`M\to\infty`$ for fixed $`j`$.
- `interval_width`: for $`j\ge2`$, $`M\ge1`$ and $`\tau\le1/j`$ the difference of the two bounds equals the left side and is at most the right side of

```math
\frac{2}{jQ}+\frac{2\tau}{QC}\le\frac{2}{j(1-1/j)}+\frac{2}{j(1-1/j)^2}.
```

- `finite_approximation` collects these statements for $`j\ge2`$ and includes the existence of some $`M\ge1`$ with $`\tau\le1/j`$. `width_tendsto` shows that the last bound tends to zero as $`j\to\infty`$.
- `Part.realize` (B.2): if a labelled partition of the positive integers has $`\limsup H(u)/u\le D`$ with $`D\gt0`$, some permutation has $`L\ge1/D`$. `realize_lists` is the same statement for blocks given as lists `B i` with labels `t i ≤ blockGcd (B i)`.
- `exists_L_eq_gam` (B.4): some permutation $`a`$ has $`L(a)=\gamma`$.

In `Part.realize` the partition is stored by a structure `Part`. It gives each integer its successor in its block (0 at the end), the label of its block and a rank that increases by one along the block. Labels are constant on blocks and at most every adjacent gcd and every entry, and each cutoff has only finitely many integers with a label up to it. `Part.H u` is the sum of $`|B|+1`$ over the blocks with label at most $`u`$, counted entry by entry with weight 2 for the last entry of a block. The limsup condition says that for every $`D'\gt D`$ the inequality $`H(u)\le D'u`$ holds for all large $`u`$.

## Differences from the written proof

- Connectors come from the reserved set of factorials $`n!`$ with $`n\ge10`$. In `Part.realize` the blocks are cut at these factorials before the blocks are joined, which adds at most $`2\sqrt u`$ to $`H(u)`$. The written proof takes the connectors out of later blocks, and out of multiples of 16 or 25 in the two examples.
- The excess weights in Appendix A are bookkept by a potential at the peaks of the list.
- The stages of B.4 start at level 0 instead of level 2.

## Scope

The formalization does not cover historical statements about earlier work, namely the theorems of Erdős, Freud and Hegyvári with $`g_i\gt i/2`$ and $`61/90`$ and the bound $`13/20`$ of Ji. No closed form for $`\gamma`$ is claimed.

## Source

The main file is [ErdosAdjacentGcdPermutations.lean](../../lean/Conjectures/ErdosAdjacentGcdPermutations.lean). Its submodules are

- [Join](../../lean/Conjectures/ErdosAdjacentGcdPermutations/Join.lean) and [Basic](../../lean/Conjectures/ErdosAdjacentGcdPermutations/Basic.lean) for the joining construction,
- [Density](../../lean/Conjectures/ErdosAdjacentGcdPermutations/Density.lean) and [Scale](../../lean/Conjectures/ErdosAdjacentGcdPermutations/Scale.lean) for limits of costs,
- [Family](../../lean/Conjectures/ErdosAdjacentGcdPermutations/Family.lean) and [Examples](../../lean/Conjectures/ErdosAdjacentGcdPermutations/Examples.lean) for the two permutations,
- [Weights](../../lean/Conjectures/ErdosAdjacentGcdPermutations/Weights.lean), [ListIneq](../../lean/Conjectures/ErdosAdjacentGcdPermutations/ListIneq.lean) and [Upper](../../lean/Conjectures/ErdosAdjacentGcdPermutations/Upper.lean) for Appendix A,
- [Finite](../../lean/Conjectures/ErdosAdjacentGcdPermutations/Finite.lean), [Lower](../../lean/Conjectures/ErdosAdjacentGcdPermutations/Lower.lean) and [UpperFinite](../../lean/Conjectures/ErdosAdjacentGcdPermutations/UpperFinite.lean) for B.1 and B.3,
- [Glue](../../lean/Conjectures/ErdosAdjacentGcdPermutations/Glue.lean) and [Attain](../../lean/Conjectures/ErdosAdjacentGcdPermutations/Attain.lean) for B.4.
