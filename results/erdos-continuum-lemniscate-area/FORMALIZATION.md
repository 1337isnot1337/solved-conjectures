# Lean formalization of the area estimate

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [the Lean proofs](https://github.com/1337isnot1337/solved-conjectures/pull/3878) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the [mathematical proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-continuum-lemniscate-area/PROOF.md).

The Lean development proves Theorem 1, the estimate (1), Theorem 2 and Proposition 3 of the [written proof](PROOF.md). No published theorem is assumed. All names below are in the namespace `ErdosContinuumLemniscateArea`.

[Lean source](../../lean/Conjectures/ErdosContinuumLemniscateArea.lean)

## Definitions

- `lemniscateArea z` is the planar Lebesgue measure of the closed sublevel of a monic polynomial with the zeros `z : Fin n → ℂ`. Repeated zeros are allowed. The value lies in `ℝ≥0∞`.
- The capacity is `DiscriminantsAndCapacity.capacity`, the transfinite diameter. The theorem `DiscriminantsAndCapacity.logCapacity_eq` identifies it for compact sets with the capacity defined by the logarithmic energy.
- `realSegment t` is the segment from $`-2t`$ to $`2t`$ in the plane.
- `continuumInf c` and `segmentInf c` are the infima $`a(c)`$ and $`s(c)`$. They range over all positive degrees.
- `diskInf n c` and `circleInf n c` are the infima $`d_n(c)`$ and $`t_n(c)`$ in degree $`n`$. The zeros have modulus at most $`1-c`$ and equal to $`1-c`$, respectively.

## Theorems

**Theorem 1** is `theorem_one`. There are absolute constants $`C_1,C_2>0`$ such that two statements hold for every $`0\lt c\lt1`$. First, let $`K`$ be a compact connected set of capacity $`1-c`$ and let $`P`$ be a monic polynomial of positive degree with all zeros in $`K`$. Then the area of the sublevel is at least $`C_1c^2`$. Second, the segment $`[-2(1-c),2(1-c)]`$ is compact and connected and has capacity $`1-c`$, and some monic polynomial of positive degree with all zeros in it has sublevel area at most $`C_2c^2`$.

The theorem `theorem_one_connected` gives the lower bound for every connected set of capacity $`1-c`$, compact or not. Positive capacity forces such a set to be bounded (`isBounded_of_capacity_pos`).

**The estimate (1)** is `area_infima`, with the constant $`16\pi`$ on the right.

```math
C_1c^2\le a(c)\le s(c)\le16\pi c^2\qquad(0\lt c\lt1).
```

**Theorem 2** is `theorem_two`. There is an absolute constant $`C>0`$ such that every injective holomorphic function $`f`$ on the open unit disc with $`f(0)=0`$ and $`f'(0)=1`$ satisfies the following bound for every $`L>0`$. Here $`D`$ is the open unit disc.

```math
\left|\left\{\zeta\in f(D):|(f^{-1})'(\zeta)|>L\right\}\right|\le CL^{-4}.
```

The theorem `theorem_two_conformal` removes the normalization. For an injective holomorphic function $`\psi`$ on the disc the bound is $`C|\psi'(0)|^{-2}L^{-4}`$. In both statements the inverse is Mathlib's `Function.invFunOn` on the unit ball. The theorem `theorem_two_sharp` shows that the exponent 4 cannot be improved, even for a function with bounded image: for one such function the area is at least $`\frac{\pi}{64}L^{-4}`$ for all $`L\ge1`$.

**The variance disk** is `variance_disk`. If all zeros have modulus at most $`1-c`$, the area is at least $`\pi(2c-c^2)`$, and this number is larger than $`\pi c^2`$.

**Proposition 3** is `proposition_three`. There are absolute constants $`C_1,C_2>0`$ such that for every $`n\ge1`$ and $`0\lt c\lt1`$, with $`Y=\min(n,\log(1/c))`$,

```math
\frac{C_1}{\log(2+Y)}\le d_n(c)\le t_n(c)\le\frac{C_2}{\log(2+Y)}.
```

The theorem `disk_all_degrees` states the consequence for the infimum over all positive degrees. For $`0\lt c\le e^{-2}`$ it lies between two absolute positive multiples of $`1/\log\log(1/c)`$.

## Proof in Lean

The proof of Theorems 1 and 2 follows the written argument, with smooth truncations in place of distributional Laplacians. Two steps are different. The set $`K`$ is first enclosed in a lemniscate of a monic polynomial with zeros in $`K`$, and the exterior map and Green function of this lemniscate are used instead of those of $`K`$. In Theorem 2 the saddles are counted with a graph of descending paths that has no cycles, not with winding numbers of the gradient. The potential of the polynomial and the exterior Green function are cut off smoothly, so all integrations by parts are for continuously differentiable functions. The upper bound uses a probability on the segment with an explicit density and one point mass, and approximates it by integer multiplicities.

Two steps for Proposition 3 differ from the written proof. The number of zeros of a bounded function is bounded by dividing by Blaschke factors instead of Jensen's formula. The zeros of the reflected polynomial are placed on the circle by the maximum principle and the reflection symmetry, not by counting sign changes. The separating polynomial is constructed as in the written proof, by moving the pole and truncating power series.

The submodules are in the directory [ErdosContinuumLemniscateArea](../../lean/Conjectures/ErdosContinuumLemniscateArea).

## Scope

The constants are absolute, but only $`16\pi`$ is stated explicitly. The inequality of Geng and Qiu is used in the weaker form without the term $`|b|^2`$ for the mean $`b`$ of the zeros. The guaranteed inradius and the best constants are not treated, as in the written proof.
