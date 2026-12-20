# Lean formalization of the adjacency Nordhaus–Gaddum bound

The module `AbreuBrondaniAdjacencyNG` proves the main inequality of [the written theorem](PROOF.md) for every finite simple graph, together with the sharp Seidel spread bound, its attainment at every order, and the sufficiency half of the equality case. The necessity half of the equality case is formalized only partially. It uses Mathlib's `SimpleGraph.adjMatrix`, its Hermitian spectral theorem and its sorted eigenvalue list `Matrix.IsHermitian.eigenvalues₀`. It assumes no unproved linear algebra: the Courant–Fischer steps and the spectral estimates are proved in the file. The axiom audit lists only `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/AbreuBrondaniAdjacencyNG.lean)

## Definitions

- `lambda2 G h` is the entry at index $`1`$ of `(adjMatrix_isHermitian G).eigenvalues₀`, where `h : 2 ≤ Fintype.card V`. Mathlib lists these eigenvalues in nonincreasing order (`eigenvalues₀_antitone`), with multiplicity, as the sorted roots of the characteristic polynomial. So `lambda2 G h` is the second-largest adjacency eigenvalue $`\lambda_2(G)`$. The lemma `lambda2_antitone_spec` records the ordering.
- `Gᶜ` is Mathlib's complement graph, and `seidel G` is the Seidel matrix $`J-I-2A`$.
- `IsSeidel S` means that $`S`$ is symmetric, has zero diagonal and has every off-diagonal entry equal to $`1`$ or $`-1`$.
- `Mn n` is $`M_n=(n-2)^2+4\lfloor n^2/4\rfloor`$. The theorem statements write it out in full.
- `pathBlowup t` is the graph on `Fin 4 × Fin t`. Its four classes of size $`t`$ lie along a path with consecutive classes completely joined. The end classes are cliques and the inner classes are independent sets. Lean labels the classes $`0,1,2,3`$ along the path, so classes $`0`$ and $`3`$ are the cliques. This is the path $`Q_+,P_-,P_+,Q_-`$ of the written proof under the relabelling $`Q_+\mapsto0`$, $`P_-\mapsto1`$, $`P_+\mapsto2`$, $`Q_-\mapsto3`$; the isomorphism is only a renaming of classes and is not stated in Lean.

## Main theorems

**Lean excerpt**

```lean
theorem lambda2_add_lambda2_compl_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    lambda2 G hn + lambda2 Gᶜ hn ≤
      -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1)
```

This proves the inequality in Conjecture 17. For every simple graph on $`n\ge2`$ vertices,

```math
\lambda_2(G)+\lambda_2(\overline G)\le -1+\sqrt{n^2/2-n+1}.
```

It follows from `lambda2_add_lambda2_compl_le_sharp`, which proves the stronger bound $`\lambda_2(G)+\lambda_2(\overline G)\le -1+\tfrac12\sqrt{M_n}`$. The sharp bound is strictly smaller at odd orders.

**Lean excerpt**

```lean
theorem seidel_spread_sq_le {S : Matrix V V ℝ} (hS : IsSeidel S) (hH : S.IsHermitian)
    (hn : 2 ≤ Fintype.card V) (k l : V) :
    (hH.eigenvalues k - hH.eigenvalues l) ^ 2 ≤
      ((Fintype.card V : ℝ) - 2) ^ 2 + 4 * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ)
```

For every Seidel matrix of order $`n\ge2`$, the squared difference of any two eigenvalues, and so the squared spread, is at most $`M_n`$. The corollary `seidel_spread_le` gives the weaker bound $`\sqrt{2n^2-4n+4}`$. The proof of `seidel_spread_attained` shows that for every $`n\ge2`$ the two-block matrix `blockSeidel (n/2) (n - n/2)`, of order $`n`$, has largest and smallest eigenvalues that differ by exactly $`\sqrt{M_n}`$. So $`M_n`$ is the exact maximum squared Seidel spread at every order.

**Lean excerpt**

```lean
theorem pathBlowup_equality (t : ℕ) (ht : 1 ≤ t) :
    lambda2 (pathBlowup t) (pb_two_le t ht) + lambda2 (pathBlowup t)ᶜ (pb_two_le t ht) =
      -1 + Real.sqrt ((Fintype.card (Fin 4 × Fin t) : ℝ) ^ 2 / 2 -
        Fintype.card (Fin 4 × Fin t) + 1)
```

This is the sufficiency direction of the equality case: the four-class path blow-up of order $`4t`$ attains the bound. The order hypothesis needed by `lambda2` is discharged by the lemma `pb_two_le`, so the only hypothesis is $`t\ge1`$. The theorem `even_of_equality` proves that equality forces $`n`$ to be even.

## How the proof differs from the written argument

The Lean proof follows the reduction in [the written proof](PROOF.md). The second adjacency eigenvalues are bounded by Rayleigh quotients of unit vectors orthogonal to the all-ones vector (`exists_unit_perp`). This reduces the adjacency sum to $`w^{\mathsf T}Sw-z^{\mathsf T}Sz`$ for the Seidel matrix. The bilinear form is then compared with a switched and reordered threshold Seidel matrix. Lean's `Tuple.sort` provides the reordering, which sorts by the key $`\lvert q_i\rvert/(\lvert p_i\rvert+\lvert q_i\rvert)`$.

The file replaces the two cited external theorems with self-contained arguments.

- In place of the Xiong–Hou interval theorem, `thr_eig_zero` and `thrV_eig_zero` prove directly that a threshold Seidel matrix of order at least two has no eigenvalue in the open interval from $`-1`$ to $`1`$. The proof writes out the eigenvalue equations along the creation order. It shows that a nonzero first coordinate propagates a sign invariant that contradicts the last row, and that a zero first coordinate forces the whole vector to vanish.
- In place of the Haemers–Topcu classification, `spread_sq_le_Mn` derives $`s(T)^2\le M_n`$ from the trace identities $`\sum\mu_k=0`$ and $`\sum\mu_k^2=n(n-1)`$, using $`\lvert\mu_k\rvert\ge1`$. At odd orders, a parity argument on the $`n-2`$ middle eigenvalues removes the final unit.

## What is not formalized

The necessity half of the equality characterization is not formalized beyond `even_of_equality`. That half says equality implies $`4\mid n`$ and that $`G`$ is the four-class path blow-up. The written proof obtains it from the uniqueness of spread maximizers and the rank-one interlacing equality analysis. The uniqueness of the spread maximizers at odd orders is not formalized either. The finite exact spectral checks in `verify.py` are separate and are not part of this module.
