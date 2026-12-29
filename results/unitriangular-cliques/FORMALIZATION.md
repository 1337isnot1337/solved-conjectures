# Lean formalization of the unitriangular clique asymptotics

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3826) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The written result is in [the proof](proof.md). The Lean development is [UnitriangularCliques.lean](../../lean/Conjectures/UnitriangularCliques.lean) together with its submodules in [the UnitriangularCliques folder](../../lean/Conjectures/UnitriangularCliques). Everything is in the namespace `UnitriangularCliques` and works over every finite field `F`, with $`q`$ = `Fintype.card F`.

**Status: partial.** Every written theorem is proved, except that the displayed inequality on odd orders with exponent $`M-7/4`$ takes the repository's [written deficiency theorem](../tallini-partial-ovoids/global-gap.md) for partial ovoids, which has no Lean proof, as an explicit hypothesis. In its place the development proves a weaker deficiency theorem, and this suffices for the theorem that no single polynomial gives $`\omega_n(q)`$.

## Definitions

- `U n F` is the subgroup of `GL (Fin n) F` of upper triangular matrices with ones on the diagonal, and `nil g` is the matrix $`g-1`$.
- `ncMax S` is the largest size of a finite pairwise noncommuting subset of `S`, and `omega n F` is `ncMax` of all of `U n F`, so it models $`\omega_n(q)`$.
- `topSet n F` is the set of `g` for which `nil g` has nilpotency index $`n`$ or $`n-1`$.
- `symp` is the alternating form $`x_3y_0-x_0y_3+x_1y_2-x_2y_1`$ on `Fin 4 → F`. `ovoidNumber F` is the largest number of projective points of `Projectivization F (Fin 4 → F)` that are pairwise nonorthogonal for `symp`, so it models $`\mu(q)`$, the largest size of a partial ovoid of $`W(3,q)`$. `chartNumber F` is the same maximum in the affine chart of triples.
- `expo n` is $`M=\binom{n-1}2`$. `mainTerm n q μ` is $`A+B+D(\mu-1)`$ with $`A`$, $`B`$, $`D`$ as in the theorem of the proof.
- `deficiency F` is the real number $`\delta(q)=q^2+1-\mu(q)`$.

## Main statements

For $`n\ge5`$:

- `ncMax_topSet_eq`: `ncMax (topSet n F) = mainTerm n (Fintype.card F) (ovoidNumber F)`, the exact maximum on the two largest nilpotency indices. It rests on `ncMax_long` (the regular matrices and the boundary case together, that is, the matrices for which the entry $`(1,n-1)`$ or $`(2,n)`$ of $`X^{n-2}`$ is nonzero, contribute $`A+B`$), `ncMax_inner_eq` (the interior case contributes $`D`$ times `chartNumber F`), their sum `ncMax_top`, and `ovoidNumber_eq`, which says `ovoidNumber F = chartNumber F + 1`. The separate theorem `ncMax_regular` says that the regular matrices alone contribute $`A`$. `ncMax_topSet_five_two` evaluates the maximum for $`n=5`$ over a field with two elements: it is 44.
- `ncMax_small_le`: the matrices with $`X^{n-2}=0`$ contribute at most `smallConst (n-1)` times $`q^{N-n-1}=q^{M-2}`$, where $`N=\binom n2`$, with a constant depending only on $`n`$. This covers the sections on smaller indices and on enlarging the commuting families.
- `omega_bounds`: there is a natural number $`C`$, depending only on $`n`$, such that for every finite field

```math
\mathrm{mainTerm}\le\omega_n(q)\le\mathrm{mainTerm}+Cq^{M-2}.
```

- `omega_expansion`: there is a real $`C`$ such that for every finite field

```math
\left|\omega_n(q)-\big(q^M+q^{M-1}-(n-3)q^{M-3}\delta(q)\big)\right|\le Cq^{M-2}.
```

- `omega_leading`: for every $`\varepsilon\gt0`$ there is $`Q`$ such that $`\lvert\omega_n(q)/q^M-1\rvert\lt\varepsilon`$ for all finite fields with $`q\ge Q`$.
- `chartNumber_le` and `chartNumber_of_char_two`: $`\mu(q)-1\le q^2`$, with equality in characteristic two. `omega_char_two` gives the even-order expansion $`\omega_n(q)=q^M+q^{M-1}+O_n(q^{M-2})`$.
- `deficiency_lower_bound`: there is $`Q`$ such that $`\delta(q)\ge q^{9/8}/32`$ for every finite field of odd order $`q\ge Q`$. This is proved without hypotheses.
- `omega_odd_bound`: there is $`Q`$ such that for every finite field of odd order $`q\ge Q`$

```math
\omega_n(q)\le q^M+q^{M-1}-\tfrac1{64}(n-3)q^{M-15/8}.
```

- `omega_odd_bound_of_deficiency`: assuming `DeficiencyTheorem`, there are $`c\gt0`$ and $`Q`$ such that for every finite field of odd order $`q\ge Q`$

```math
\omega_n(q)\le q^M+q^{M-1}-\tfrac12(n-3)cq^{M-7/4}.
```

- `omega_odd_bound_same_constant`: if the deficiency bound holds with a given constant $`c\gt0`$, then the last inequality holds with the same $`c`$.
- `no_polynomial`: there is no real polynomial $`P`$ and no $`Q`$ such that $`\omega_n(q)=P(q)`$ for every finite field with $`q\ge Q`$.

**Lean excerpt**

```lean
theorem no_polynomial {n : ℕ} (hn : 5 ≤ n) :
    ¬ ∃ (P : ℝ[X]) (Q : ℕ), ∀ (F : Type) [Field F] [Fintype F], Q ≤ Fintype.card F →
      (omega n F : ℝ) = P.eval (Fintype.card F : ℝ)
```

The proof of `no_polynomial` compares the fields `GaloisField 2 k` with the prime fields `ZMod p` for odd primes $`p`$, using `omega_char_two` and `omega_odd_bound`.

## The assumed deficiency theorem

`DeficiencyTheorem` states the [written theorem](../tallini-partial-ovoids/global-gap.md) used by the proof: there is an absolute $`c\gt0`$ such that for all sufficiently large odd $`q`$, every partial ovoid of $`W(3,q)`$ has at most $`q^2+1-cq^{5/4}`$ points, that is, $`\mu(q)\le q^2+1-cq^{5/4}`$. It is a hypothesis of `omega_odd_bound_of_deficiency` only. No other theorem uses it.

`deficiency_lower_bound` follows the same strategy with the exponent $`9/8`$. Its submodules prove a count of square values of polynomials of degree at most four, Segre's lemma of tangents in affine form, the interpolating plane curve and a component of odd multiplicity, which is a conic by a Stepanov bound for its rational points, and the passage from that conic to a hyperbola through almost all points of a polar section (`exists_hyperbola`). Two good polar sections then cannot share a ray (`no_common_ray`). Moments of the number of points in polar planes (`sum_deficit_sq`) and a polarity bound on collinear triples (`sum_nonSimple_le`) produce such a ray when $`\delta(q)`$ is at most of order $`q^{9/8}`$ (`core_contradiction`). The Stepanov bound requires the curve degree to satisfy $`(4t)^8\le q`$, which is why the exponent is $`9/8`$ and not $`5/4`$.

## Not covered

The landing page says that the correction eventually exceeds the error by a factor growing at least as $`q^{1/4}`$ on odd orders. This also needs `DeficiencyTheorem`. Without hypotheses the development gives the factor $`q^{1/8}`$.

The Python checks in dimension five are cross-checks and are not formalized. The open questions named in the source, such as the quasi-polynomial question, are not addressed.
