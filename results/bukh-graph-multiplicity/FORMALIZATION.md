# Lean formalization of the eigenvalue multiplicity results

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3808) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The module [BukhGraphMultiplicity](../../lean/Conjectures/BukhGraphMultiplicity.lean) and its [submodules](../../lean/Conjectures/BukhGraphMultiplicity) prove the theorems of [PROOF.md](PROOF.md), [RATE.md](RATE.md) and [DEFICIT.md](DEFICIT.md). No published theorem is assumed. All names below are in the namespace `BukhGraphMultiplicity`.

## Definitions

- `mult A μ` is the dimension of the eigenspace of the real matrix `A` at the real number `μ`. It is applied to symmetric matrices only.
- `graphMult G μ` is `mult` of the real adjacency matrix of the finite simple graph `G`. `Es n μ` is its maximum over all simple graphs on `Fin n`.
- `TotallyRealInt μ` says that the real number `μ` is integral over the integers and that every complex root of its minimal polynomial over the rationals is real. `deg μ` is the degree $`d`$ of this polynomial. The degree-one case is included in the general theorems.
- `deficit μ n` is $`n/d-E_s(n,\mu)`$.
- `conjTrace μ` is the sum of the conjugates of `μ`.
- `Representable μ` says that some symmetric integer matrix of positive order has only conjugates of `μ` as real eigenvalues.
- `Interlacers μ` is the set of monic integer polynomials of degree $`d-1`$ with a root strictly between each two consecutive roots of the minimal polynomial $`f`$ of `μ`. `meanDeriv μ` is the real polynomial $`f'/d`$.
- `cosNum Q` is $`2\cos(2\pi/Q)`$.

Orders of magnitude are stated with Mathlib's `=Θ[Filter.atTop]`, for a fixed number `μ`.

## Results of PROOF.md

- `tendsto_Es_div` (Theorem 1): for every totally real algebraic integer, $`E_s(n,\mu)/n`$ tends to $`1/d`$.
- `Es_le_div`: $`E_s(n,\mu)\le n/d`$ for every $`n`$.
- `exists_matrix` (Theorem 2): for every natural number $`m`$ there is a symmetric integer matrix of order $`4dm`$ with multiplicity at least $`4m-1`$ at `μ`.
- `isGreatest_mult_of_not_representable`: if `μ` is not representable and $`m\ge1`$, then $`4m-1`$ is the largest multiplicity over all symmetric integer matrices of order $`4dm`$.
- `rank_one_correction` (Lemma 3): let $`B`$ be a symmetric rational matrix such that for every prime $`p`$ some orthogonal $`g_p`$ over the $`p`$-adic numbers makes $`g_pBg_p^{\mathsf T}`$ integral. Then $`gBg^{\mathsf T}-czz^{\mathsf T}`$ is an integer matrix for some rational orthogonal $`g`$, rational $`c`$ and rational column $`z`$.

**Lean excerpt**

```lean
theorem tendsto_Es_div {μ : ℝ} (h : TotallyRealInt μ) :
    Tendsto (fun n : ℕ => (Es n μ : ℝ) / n) atTop (𝓝 (1 / deg μ))
```

## Result of RATE.md

- `Es_lower`: for each `μ` there is a constant $`C\gt0`$ with $`E_s(n,\mu)\ge n/d-Cn/\log n`$ for all $`n\ge2`$.
- `exists_matrix_bounded`: the matrices of order $`4dm`$ and multiplicity at least $`4m-1`$ can be chosen with entries at most $`K^m`$ in absolute value, where $`K`$ depends only on `μ`. The written proof uses order $`4dm+1`$ and multiplicity at least $`4m-2`$ at this step.

## Results of DEFICIT.md

- `deficit_isTheta_log` (Theorem 1): if $`f'/d`$ is outside the convex hull of the interlacing polynomials, the deficit has order exactly $`n/\log n`$. `deficit_isTheta_log_of_empty` is the case of no interlacing polynomials.
- `rounding_isLittleO` (the lemma of Section 1), stated along a sequence of integer matrices $`G+R`$ with the Euclidean operator norm. `rounding` is a quantitative form for each order.
- `exceptional_lower` (Section 2): under the hypothesis of Theorem 1 there are $`c\gt0`$ and $`n_0`$, depending only on `μ`, such that a symmetric integer matrix of order $`n\ge n_0`$, with entries at most $`H`$ in absolute value for a real $`H\ge1`$ and multiplicity $`m`$ at `μ`, satisfies the inequality below. `exponential_entries` deduces exponential growth of $`2+nH`$ in $`n`$ when $`n-dm`$ stays bounded.

```math
c\,n\le(n-dm)\log(2+nH)
```

- `interlacers_cosNum_of_squarefree`: there are no interlacing polynomials for $`2\cos(2\pi/Q)`$ if $`Q\gt20`$ is square-free, neither prime nor twice a prime, and $`Q\ne30`$. The written proof cites Yatsyna for this statement. `interlacers_cosNum_eq_empty` proves it for every positive $`Q`$ divisible by two different odd primes, one of them at least 7. `deficit_cosNum_isTheta` is the resulting order of the deficit.
- `minpoly_cosNum_21` and `Es_cos_21`: the minimal polynomial of $`2\cos(2\pi/21)`$ and the example $`n/6-E_s(n,2\cos(2\pi/21))=\Theta(n/\log n)`$.
- `bukh_question` states that some totally real algebraic integer $`\mu`$ of degree $`d>1`$ satisfies $`E_s(n,\mu)\le n/d-C\sqrt n`$ for every real $`C`$ and all sufficiently large $`n`$ depending on $`C`$. The proof uses $`2\cos(2\pi/21)`$, of degree six. This answers Bukh's question on the second term.
- `infinite_deficit_isTheta_log`: infinitely many `μ` have a deficit of order $`n/\log n`$. By `not_representable_of_isTheta_log` such numbers are not representable.
- `deficit_lower_sqrt` and `deficit_isTheta_sqrt` (Theorem 2): if the conjugates have sum positive or less than $`-d`$, the deficit is at least $`c\sqrt n`$ for some $`c\gt0`$ and all large $`n`$. If `μ` is also representable, the order is exactly $`\sqrt n`$.
- `representable_of_deg_two`, `deficit_bounded` and `deficit_isTheta_of_deg_two` (Section 4): every totally real quadratic integer is representable. In degree two the deficit is bounded if the conjugates have sum $`-2`$, $`-1`$ or $`0`$, and has order $`\sqrt n`$ otherwise.

**Lean excerpt**

```lean
theorem Es_cos_21 : (fun n : ℕ => (n : ℝ) / 6 - Es n (2 * Real.cos (2 * Real.pi / 21)))
    =Θ[Filter.atTop] fun n : ℕ => (n : ℝ) / Real.log n
```

## Differences from the written proofs

- Theorem 2 of PROOF.md does not go through Lemma 3. Adding a sufficiently large even multiple of the trace form to the top-coefficient form gives a positive definite form with odd determinant. The proof enlarges four copies to a unimodular lattice stable under multiplication by `μ`. After adding a coordinate of norm $`-1`$, the theorem `lorentz` gives a standard basis, and the integer matrix is read off from the positive coordinates. One negative coordinate serves all $`m`$ copies, which also gives the bound on the entries. Lemma 3 is proved separately by reflections and weak approximation, as in the text.
- The rational model with integral local bases in Section 2 of PROOF.md is not stated on its own, since the lattice construction replaces it.
- The blow-up of an integer matrix uses the lines of nonvertical slope in the affine plane over a prime field.
- The rounding lemma counts cells of a grid instead of covering by balls. The convex hull argument uses a separating linear functional and a compactness bound instead of convergent sequences of rows.
- The statement for $`2\cos(2\pi/Q)`$ is proved through integral moments and Fourier transforms on cyclic groups of prime order.
- Lean proves Bukh’s $`O_\mu(\sqrt n)`$ bound on the deficit for representable numbers and the Estes–Guralnick result on representability in degree two. See the [discussion of prior work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/PRIOR-ART.md).
