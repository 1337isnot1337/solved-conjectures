# Lean formalization of the common complement theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof in [#4014](https://github.com/1337isnot1337/solved-conjectures/pull/4014) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the [original argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fuglede-cyclic-density/proof.md).

The [Lean source](../../lean/Conjectures/FugledeCyclicDensity.lean) proves both cases of the theorem in the [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fuglede-cyclic-density/proof.md), without assuming any published result. Uyar's reduction at odd primes, which the written proof cites, is proved in Lean as well.

## Definitions

All sets are finite sets of residues modulo a positive integer $`N`$.

- `SpectralPair A B`: both sets are nonempty, they have the same size $`m`$, and the matrix $`M`$ with entries $`\exp(2\pi i xy/N)`$ for $`x\in A`$, $`y\in B`$ satisfies $`MM^*=mI`$.
- `Tiles A T`: every residue is $`a+t`$ for exactly one pair with $`a\in A`$ and $`t\in T`$.
- `CommonComplement B T`: the set $`T`$ tiles with every $`A`$ for which `SpectralPair A B` holds.

## Theorems

Names are in the namespace `FugledeCyclicDensity`. In each statement $`B`$ belongs to at least one spectral pair and has size $`m`$.

- `common_complement_of_density`: if $`N\lt 30m`$, then $`B`$ has a common complement.
- `common_complement_of_index`: if $`N=3\cdot 2^a m`$ or $`N=4\cdot 3^a m`$ for a natural number $`a\ge 0`$, then $`B`$ has a common complement.
- `card_dvd_of_density`: if $`N\lt 30m`$, then $`m`$ divides $`N`$.
- `index_ne_360_div_13`: the ratio $`N/m`$ is never $`360/13`$.
- `small_prime_two`: let $`N=2^n h`$ and $`m=2^v s`$ with $`h,s`$ odd and $`h\le 3s`$. Then $`h=s`$ or $`h=3s`$, also $`v\le n`$, and $`B`$ has a common complement.
- `small_prime_three`: let $`N=3^n h`$ and $`m=3^v s`$ with $`h,s`$ prime to three, $`h\le 4s`$ and $`h\equiv s`$ modulo three. Then $`h=s`$ or $`h=4s`$, also $`v\le n`$, and $`B`$ has a common complement.
- `odd_prime_reduction`: let $`p`$ be an odd prime, $`N=p^n h`$ and $`m=p^v s`$ with $`p`$ prime to $`h`$ and $`s`$, and $`h\lt ps`$. Then $`v\le n`$, and there is a set $`B_0`$ of size $`s`$ modulo $`h`$ that belongs to a spectral pair, such that $`B`$ has a common complement whenever $`B_0`$ has one. This is the existence form of Uyar's Proposition 7 under his condition (5). The explicit complement, in product coordinates, is in `odd_prime`.
- `tiles_of_density` and `tiles_of_index`: under the same hypotheses on $`N/m`$, every set of size $`m`$ that belongs to a spectral pair tiles.

**Lean excerpt**

```lean
theorem common_complement_of_density {N : ℕ} [NeZero N] (B : Finset (ZMod N))
    (hB : ∃ A, SpectralPair A B) (hN : N < 30 * B.card) : ∃ T, CommonComplement B T

theorem common_complement_of_index {N : ℕ} [NeZero N] (B : Finset (ZMod N))
    (hB : ∃ A, SpectralPair A B) (a : ℕ)
    (hN : N = 3 * 2 ^ a * B.card ∨ N = 4 * 3 ^ a * B.card) : ∃ T, CommonComplement B T
```

## How the proof is organized

The argument runs in the product of the residues modulo $`p^n`$ and modulo $`h`$. The Chinese remainder theorem, with unit multipliers on the columns, carries it back to residues modulo $`N`$.

- [Cuts](../../lean/Conjectures/FugledeCyclicDensity/Cuts.lean) has the complementary cuts and the deletion of one splitting position. Inequality (1) of the written proof is `Setup.cut` in [Support](../../lean/Conjectures/FugledeCyclicDensity/Support.lean).
- [FourPoints](../../lean/Conjectures/FugledeCyclicDensity/FourPoints.lean) has the packings of bound (2), in `Pk.exists_set` and `Pk.bound`, and the four-label construction, in `real4_zmod`.
- [Support](../../lean/Conjectures/FugledeCyclicDensity/Support.lean) and [Isolate](../../lean/Conjectures/FugledeCyclicDensity/Isolate.lean) have the support statements (3) and (4), in `dv_full` and `dv_partial`, and the isolation of one prefix. Divisibility by $`p`$ among algebraic integers replaces the Fourier transform in characteristic $`p`$.
- [Branch](../../lean/Conjectures/FugledeCyclicDensity/Branch.lean) and [SmallPrime](../../lean/Conjectures/FugledeCyclicDensity/SmallPrime.lean) have the complete branch of section 6, statement (5), in `no_sum`, and the induction for the primes two and three.
- [OddAux](../../lean/Conjectures/FugledeCyclicDensity/OddAux.lean), [OddStep](../../lean/Conjectures/FugledeCyclicDensity/OddStep.lean) and [OddPrime](../../lean/Conjectures/FugledeCyclicDensity/OddPrime.lean) prove the reduction at odd primes.

The last step checks the remaining fractions, whose numerators divide 360, by a finite computation in the Lean kernel (`ratio_check`).

## Scope

The theorem concerns finite cyclic groups under the stated density or index hypothesis. The ratio 30 and the real-line problem are not covered, as in the written proof. Nothing is claimed about the optimality of the bound 30.
