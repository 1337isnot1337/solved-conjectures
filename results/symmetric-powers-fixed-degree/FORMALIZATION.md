# Lean formalization of the fixed-degree theorem (partial)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the partial Lean formalization in [#4020](https://github.com/1337isnot1337/solved-conjectures/pull/4020) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the [original proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/symmetric-powers-fixed-degree/PROOF.md).

**Status: partial.** The main theorem is stated in Lean but not proved. It is proved only in degrees one and two, with explicit bounds. The elementary claims of the written package and several self-contained steps of the local and global arguments are proved. No published theorem is assumed as a hypothesis.

[Lean source](../../lean/Conjectures/SymmetricPowersFixedDegree.lean), with submodules in [the module folder](../../lean/Conjectures/SymmetricPowersFixedDegree/).

## Definitions

In `SymmetricPowersFixedDegree.Basic`:

* `IsSymmCharpoly g`: some symmetric integer matrix, of any order, has characteristic polynomial $`g\in\mathbb Z[X]`$.
* `Realizable f`: `IsSymmCharpoly (f ^ m)` for some $`m\ge1`$.
* `HasExponentBound d B`: every realizable monic $`f\in\mathbb Z[X]`$ of degree $`d`$ has a realization of $`f^m`$ with $`1\le m\le B`$.
* `FixedDegreeTheorem`: for every $`d\ge1`$ some `B` satisfies `HasExponentBound d B`. This is the theorem of the [README](README.md) and [proof](PROOF.md).

**Lean excerpt**

```lean
def IsSymmCharpoly (g : ℤ[X]) : Prop :=
  ∃ n : ℕ, ∃ A : Matrix (Fin n) (Fin n) ℤ, A.IsSymm ∧ A.charpoly = g

def Realizable (f : ℤ[X]) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ IsSymmCharpoly (f ^ m)

def HasExponentBound (d B : ℕ) : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = d → Realizable f →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ B ∧ IsSymmCharpoly (f ^ m)

def FixedDegreeTheorem : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ B : ℕ, HasExponentBound d B
```

## What is proved

Claims from the README and the opening of PROOF.md:

* `IsSymmCharpoly.mul`, `IsSymmCharpoly.pow_mul`: direct sums. A realization of $`f^m`$ gives one of $`f^{mk}`$.
* `order_eq`: a realizing matrix of $`f^m`$, with $`f`$ monic, has order $`m\deg f`$.
* `leadingCoeff_eq_one_or_neg_one`, `Realizable.monic_or_neg_monic`: if a positive power of an integer polynomial is the characteristic polynomial of an integer matrix, its leading coefficient is $`\pm1`$.
* `realizable_neg_iff`: $`-f`$ is realizable iff $`f`$ is (by doubling the exponent).
* `realizable_iff_factorial`: if `HasExponentBound d B`, a monic $`f`$ of degree $`d`$ is realizable iff $`f^{B!}`$ is realized.
* `realizable_roots_real`: every complex root of a realizable polynomial is real.
* `abs_entry_le`: if $`A`$ is a symmetric integer matrix with characteristic polynomial $`f^m`$, $`m\ge1`$, and every real root $`x`$ of $`f`$ satisfies $`\lvert x\rvert\le R`$, then every entry satisfies $`\lvert A_{ij}\rvert\le R`$. The proof uses the spectral theorem.
* `abs_root_le`: every real root of a monic integer $`f`$ satisfies $`\lvert x\rvert\le 1+\sum_{k\lt\deg f}\lvert f_k\rvert`$ (`rootBound f`), via Cauchy's bound.
* `bounded_matrices_finite`, `isSymmCharpoly_pow_iff`: for a fixed exponent the candidate matrices have order $`m\deg f`$ and entries bounded by `rootBound f`, so they form a finite set.
* `realizable_iff_search`, `realizable_iff_search_factorial`, `exists_search_of_fixedDegreeTheorem`: given an exponent bound in degree $`d`$, realizability of a monic $`f`$ of degree $`d`$ is equivalent to a search over explicit finite sets, either over all $`1\le m\le B`$ or at the single exponent $`B!`$. So `FixedDegreeTheorem` would give decidability in each fixed degree, nonuniformly, as the README says.

The theorem in the two lowest degrees, with explicit bounds ([LowDegree](../../lean/Conjectures/SymmetricPowersFixedDegree/LowDegree.lean)). These cases are not stated in the written package:

* `hasExponentBound_one`: `HasExponentBound 1 1`.
* `realizable_quadratic_iff`: a monic integer quadratic is realizable iff its discriminant is nonnegative.
* `hasExponentBound_two`: `HasExponentBound 2 4`. The fourth power of such a quadratic is realized by a symmetric matrix of order eight, built from Lagrange's four-square theorem (`isSymmCharpoly_quadratic`).

Statements from PRIOR-ART.md and the proof:

* `aeval_eq_zero_of_dvd_pow`: if the characteristic polynomial of a symmetric integer matrix $`A`$ divides $`g^k`$, then $`g(A)=0`$. In particular a realizing matrix of $`\prod_j q_j^{a_jm}`$ is killed by $`\prod_j q_j`$ ("by diagonalizability", PROOF.md §1). The proof uses only that a nilpotent symmetric integer matrix is zero. `minpoly_eq_of_squarefree` gives the equality: if $`g`$ is monic and squarefree over $`\mathbb Q`$, $`g`$ divides the characteristic polynomial and the characteristic polynomial divides $`g^k`$, then $`g`$ is the minimal polynomial of $`A`$.
* `realizable_iff_minpoly`: for monic $`f`$ irreducible over $`\mathbb Q`$, $`f`$ is realizable iff it is the minimal polynomial over $`\mathbb Q`$ of some symmetric integer matrix.

Steps of the local transfer lemma and the global proof:

* `span_lattice`, `le_levelLattice` (LOCAL.md §1): if $`T^eM\subseteq M`$ then $`M'=\sum_{j\lt e}T^jM`$ contains $`M`$ and is $`T`$-stable. With $`T=\varpi^{-w}N`$ these are $`M\subseteq M'`$ and $`NM'\subseteq\varpi^wM'`$.
* `pow_eq_zero_of_levels`, `nilpotent_approximation` (LOCAL.md §1): in a basis where the entry of $`N`$ in row $`u`$ and column $`v`$ is divisible by $`\varpi^k`$ whenever $`k\le w+b_v-b_u`$, with $`0\le b_u\le(e-1)w`$ and $`w=et`$, deleting the entries divisible by $`\varpi^t`$ gives $`N'`$ with $`(N')^e=0`$ and $`N-N'\equiv0`$ modulo $`\varpi^t`$. `review_arith` is the check $`e(w-t+1)-(e-1)w=e`$ of REVIEW.md.
* `neg_one_eq_sum_four_sq` (PROOF.md §2): $`-1`$ is a sum of four squares in $`\mathbb Z_p`$ for every prime $`p`$, by Hensel's lemma from two squares modulo odd $`p`$ and from $`-7+1+1+4`$ for $`p=2`$.
* `quatMat_transpose_mul`, `exists_neg_one_form`, `graph_isotropic`, `graph_pairing` (PROOF.md §2): the four-square identity gives $`U`$ over $`\mathbb Z_p`$ with $`U^{\mathsf T}U=-I_4`$. Its graph is totally isotropic for the unit form in eight variables, and the graphs of $`U`$ and $`-U`$ pair by $`2I_4`$.
* `traceValued_spec`, `traceValued_unique`, `traceValued_smul_left`, `traceValued_symm` (PROOF.md §2): for a finite-dimensional commutative algebra $`E`$ with nondegenerate trace form acting self-adjointly for a form $`\beta`$, the unique $`b`$ with $`\mathop{\mathrm{Tr}}(a\,b(v,w))=\beta(av,w)`$ exists, is $`E`$-linear in the first variable and is symmetric when $`\beta`$ is.
* `finite_overorders` (PROOF.md §1): if $`O/S`$ is finite, only finitely many subrings lie between $`S`$ and $`O`$. `finite_intermediate` is the version for subgroups.
* `finite_subgroups_index_le` (PROOF.md §4): $`\mathbb Z^r`$ has only finitely many subgroups of index at most $`C`$.
* `so_bracket` (PROOF.md §4): for distinct $`\sigma,\tau,\upsilon`$ the bracket of $`E_{\sigma\tau}-E_{\tau\sigma}`$ and $`E_{\tau\upsilon}-E_{\upsilon\tau}`$ is $`E_{\sigma\upsilon}-E_{\upsilon\sigma}`$.
* `nilpotent_two_by_two` (REVIEW.md): for $`\varepsilon\ne0`$ the matrix with upper-right entry $`\varepsilon`$ is killed by $`X^2`$ and by no nonzero polynomial of degree at most one.

## What is not covered

* **The main theorem** `FixedDegreeTheorem` is not proved in any degree $`d\ge3`$. Its proof needs the effective equidistribution theorem of Einsiedler, Lindenstrauss, Mohammadi and Wieser (Theorem 1.1 of arXiv 2503.21068) for adelic periods, with spin groups, restriction of scalars, adelic points, Haar measures and the complexity of intermediate groups. It also needs Hasse–Minkowski over number fields, the spinor norm lift and Elgamal's admissible test function. None of these is in Mathlib. A faithful hypothesis in the generality of that theorem would require building this whole framework, so none is stated.
* From the local transfer lemma (LOCAL.md): the inclusion $`M'\subseteq\varpi^{-(e-1)w}M`$ and the adapted basis for $`M\subseteq M'`$ (elementary divisors), which supply the two hypotheses of `nilpotent_approximation`, the refinement to exactly $`r`$ Jordan blocks of length $`e`$, the persistence of coprime factorizations, the Newton iterations of §2, the flag and cyclic-module argument of §3, and the lemma as a whole.
* From the global proof: the choice of the maximal-rank order, the bounded index at the primes of $`P`$ and the regular summand at the other primes, positivity of $`b`$ at the real places, the common rational space, the intermediate Lie algebra classification beyond the bracket identity, the compactness argument and the final lattice search (§§2–5).

All proved declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
