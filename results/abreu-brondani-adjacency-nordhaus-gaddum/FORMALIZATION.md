# Lean formalization of the adjacency Nordhaus–Gaddum bound and its equality case

Two modules prove [the written theorem](PROOF.md), the inequality together with its equality case, for every finite simple graph on at least two vertices.

- `AbreuBrondaniAdjacencyNG` proves the inequality, the sharp bound on the Seidel spread, its attainment at every order $`n\ge2`$, and equality for the path blow-up with four classes of equal size. [Lean source](../../lean/Conjectures/AbreuBrondaniAdjacencyNG.lean)
- `AbreuBrondaniEqualityCase` imports the first module. It proves that equality holds for no other graph, and it determines the Seidel matrices of maximum spread at every order $`n\ge2`$. [Lean source](../../lean/Conjectures/AbreuBrondaniEqualityCase.lean)

The modules use Mathlib's `SimpleGraph.adjMatrix`, its Hermitian spectral theorem and its sorted eigenvalue list `Matrix.IsHermitian.eigenvalues₀`. No theorem has a hypothesis that stands for an unproved step. The Courant–Fischer steps and the spectral estimates are proved in the files, and direct arguments replace the two theorems that the written proof cites. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

- `lambda2 G h` is the entry at index $`1`$ of `(adjMatrix_isHermitian G).eigenvalues₀`, where `h : 2 ≤ Fintype.card V`. Mathlib lists these eigenvalues in nonincreasing order (`eigenvalues₀_antitone`), with multiplicity, as the sorted roots of the characteristic polynomial. So `lambda2 G h` is the second-largest adjacency eigenvalue $`\lambda_2(G)`$. The lemma `lambda2_antitone_spec` records the ordering.
- `Gᶜ` is Mathlib's complement graph, and `seidel G` is the Seidel matrix $`J-I-2A`$.
- `IsSeidel S` means that $`S`$ is symmetric, has zero diagonal and has every off-diagonal entry equal to $`1`$ or $`-1`$.
- `Mn n` is $`M_n=(n-2)^2+4\lfloor n^2/4\rfloor`$. The main theorems write it out in full.
- `pathBlowup t` is the graph on `Fin 4 × Fin t`. Its four classes of size $`t`$ lie along a path with consecutive classes completely joined. The end classes are cliques and the inner classes are independent sets. Lean labels the classes $`0,1,2,3`$ along the path, so classes $`0`$ and $`3`$ are the cliques. This is the path $`Q_+,P_-,P_+,Q_-`$ of the written proof, labelled in this order.
- `IsTwoBlock S B τ ε` means that $`S`$ has zero diagonal and that $`S_{ij}=\varepsilon\tau_i\tau_jb_{ij}`$ for $`i\ne j`$. Here $`\varepsilon`$ and every $`\tau_i`$ are $`1`$ or $`-1`$, and $`b_{ij}`$ is $`1`$ if $`i`$ and $`j`$ both lie in $`B`$ and $`-1`$ otherwise. So $`S`$ is the matrix $`T_0`$ of the written proof, with blocks $`B`$ and its complement, up to the order of the vertices, switching and negation.
- `secondLargest`, `target` and `BalancedPathBlowup` restate, in the second module, the [definitions](../../integrations/prove2me/Definitions/Def_Prove2MeAdjacencyNordhausGaddum.lean) of the prove2.me mission, for graphs on `Fin n`. `secondLargest hn G` is the entry at index $`1`$ of the sorted eigenvalue list of the adjacency matrix, and `target n` is $`-1+\sqrt{n^2/2-n+1}`$. `BalancedPathBlowup G` says that $`4\mid n`$ and that the vertices have labels in `Fin 4`, each used $`n/4`$ times, with the following adjacency rule. Two vertices are adjacent exactly when their labels differ by one, or when they are distinct and share the label $`0`$ or share the label $`3`$.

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
theorem equality_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    lambda2 G hn + lambda2 Gᶜ hn =
        -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) ↔
      ∃ t : ℕ, 1 ≤ t ∧ Fintype.card V = 4 * t ∧ Nonempty (G ≃g pathBlowup t)
```

This is the equality case. For every simple graph on $`n\ge2`$ vertices, equality holds if and only if $`n=4t`$ for some $`t\ge1`$ and $`G`$ is isomorphic to `pathBlowup t`. The necessity is the theorem `iso_pathBlowup_of_equality`. The sufficiency is `equality_of_iso_pathBlowup`. It carries `pathBlowup_equality`, the theorem of the first module that `pathBlowup t` attains the bound for every $`t\ge1`$, along the isomorphism.

**Lean excerpt**

```lean
theorem sharp_bound (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    secondLargest hn G + secondLargest hn Gᶜ ≤ target n ∧
    (secondLargest hn G + secondLargest hn Gᶜ = target n ↔ BalancedPathBlowup G)
```

This combines the inequality and its equality case for graphs on `Fin n`. It is the [statement of the mission](../../integrations/prove2me/missions/abreu-brondani-adjacency-nordhaus-gaddum/goal.lean), for the restated definitions.

**Lean excerpt**

```lean
theorem seidel_spread_sq_le {S : Matrix V V ℝ} (hS : IsSeidel S) (hH : S.IsHermitian)
    (hn : 2 ≤ Fintype.card V) (k l : V) :
    (hH.eigenvalues k - hH.eigenvalues l) ^ 2 ≤
      ((Fintype.card V : ℝ) - 2) ^ 2 + 4 * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ)
```

For every Seidel matrix of order $`n\ge2`$, the squared difference of any two eigenvalues, and so the squared spread, is at most $`M_n`$. The corollary `seidel_spread_le` gives the weaker bound $`\sqrt{2n^2-4n+4}`$. The proof of `seidel_spread_attained` shows that for every $`n\ge2`$ the two-block matrix `blockSeidel (n/2) (n - n/2)`, of order $`n`$, has largest and smallest eigenvalues that differ by exactly $`\sqrt{M_n}`$. So $`M_n`$ is the exact maximum squared Seidel spread at every order $`n\ge2`$.

**Lean excerpt**

```lean
theorem seidel_spread_sq_eq_iff {S : Matrix V V ℝ} (hS : IsSeidel S) (hH : S.IsHermitian)
    (hn : 2 ≤ Fintype.card V) :
    (∃ k l, (hH.eigenvalues k - hH.eigenvalues l) ^ 2 =
        ((Fintype.card V : ℝ) - 2) ^ 2 + 4 * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ)) ↔
      ∃ (B : Finset V) (τ : V → ℝ) (ε : ℝ), IsTwoBlock S B τ ε ∧
        B.card ≤ Bᶜ.card + 1 ∧ Bᶜ.card ≤ B.card + 1
```

This classifies the Seidel matrices of maximum spread at every order $`n\ge2`$, even or odd. Two eigenvalues have squared difference $`M_n`$ if and only if $`S`$ is a two-block matrix whose block sizes differ by at most one. At orders two and three every Seidel matrix has this form (`twoBlock_of_card_le_three`).

## How the proof differs from the written argument

The proof of the inequality follows the reduction in [the written proof](PROOF.md). The second eigenvalues of $`G`$ and $`\overline G`$ are bounded by the Rayleigh quotients of unit vectors $`z`$ and $`w`$ orthogonal to the all-ones vector (`exists_unit_perp`). This bounds the adjacency sum by $`-1+\tfrac12(w^{\mathsf T}Sw-z^{\mathsf T}Sz)`$, where $`S`$ is the Seidel matrix of $`G`$. With $`p=w+z`$ and $`q=w-z`$ the difference in brackets is $`p^{\mathsf T}Sq`$. This bilinear form is then compared with that of a switched and reordered threshold Seidel matrix. Mathlib's `Tuple.sort` provides the reordering, which sorts by the key $`\lvert q_i\rvert/(\lvert p_i\rvert+\lvert q_i\rvert)`$.

Self-contained arguments replace the two cited external theorems.

- In place of the Xiong–Hou interval theorem, `thr_eig_zero` and `thrV_eig_zero` prove directly that a threshold Seidel matrix of order at least two has no eigenvalue in the open interval from $`-1`$ to $`1`$. The proof writes out the eigenvalue equations along the creation order. It shows that a nonzero first coordinate propagates a sign invariant that contradicts the last row, and that a zero first coordinate forces the whole vector to vanish.
- In place of the Haemers–Topcu classification, `spread_sq_le_Mn` bounds the spread $`s(T)`$ of a switched threshold matrix $`T`$ with eigenvalues $`\mu_k`$. It derives $`s(T)^2\le M_n`$ from the trace identities $`\sum\mu_k=0`$ and $`\sum\mu_k^2=n(n-1)`$, using $`\lvert\mu_k\rvert\ge1`$. At odd orders, a parity argument on the $`n-2`$ middle eigenvalues removes the final unit. For the equality case, `exists_twoBlock` proves the block form of an extremal threshold matrix, as described below.

The equality case also starts from unit vectors $`w`$ and $`z`$ orthogonal to the all-ones vector, so it needs no analysis of equality in rank-one interlacing. The value $`w^{\mathsf T}Sw-z^{\mathsf T}Sz`$ is the sum over $`i,j`$ of $`S_{ij}(w_iw_j-z_iz_j)`$, and equality in the adjacency bound forces it to be $`\sqrt{M_n}`$. The following steps hold for every Seidel matrix $`S`$ of order $`n\ge4`$ and all unit vectors $`w,z`$ that reach this maximum.

1. There is a switched threshold matrix $`T`$ whose off-diagonal entries have the signs of the nonzero coefficients $`w_iw_j-z_iz_j`$ (`exists_threshold`). So $`T`$ also reaches the maximum, and $`T_{ij}=S_{ij}`$ wherever the coefficient is nonzero (`comparison`).
2. All but two eigenvalues of $`T`$ are $`\pm1`$. The vectors $`w`$ and $`z`$ are eigenvectors for the other two, $`M\gt1`$ and $`m\lt-1`$, and $`\lvert M+m\rvert\le1`$. Hence $`T^2=I+(M^2-1)ww^{\mathsf T}+(m^2-1)zz^{\mathsf T}`$ (`spread_equality`).
3. So $`T^2-I`$ has rank at most two, and its $`3\times3`$ minors vanish. Number the positions of the threshold order from $`0`$, and let $`c_j`$ be the entry of $`T`$, before switching, between position $`j`$ and every earlier position. If the sequence $`c_1,c_2,\ldots`$ first changes at position $`a`$, so that $`a\ge2`$, and changes again at position $`r`$, then the principal minor at positions $`0,a,r`$ is $`16(a-1)(r-a)(n-1-r)`$ (`second_change_last`). So a second change can only be at the last position, and switching the last vertex removes it. This leaves two blocks, one of which may be empty (`exists_twoBlock`).
4. On the two blocks $`T`$ acts as a $`2\times2`$ quotient matrix with eigenvalues $`M`$ and $`m`$. Its trace shows that the block sizes differ by at most one, and its eigenvectors show that no coefficient $`w_iw_j-z_iz_j`$ with $`i\ne j`$ vanishes (`quotient_algebra`). Hence $`S=T`$ (`twoBlock_of_extremal`).

For a graph with equality, $`n`$ is even (`even_of_equality`) and order two is excluded directly (`quad_eq_of_card_two`). So the steps apply, and the blocks have equal size. The vectors $`w`$ and $`z`$ are linearly independent combinations of the two block indicators, up to the switching signs. As both are orthogonal to the all-ones vector, the switching signs sum to zero on each block (`balanced_twoBlock_of_equality`). The two signs on the two blocks label the vertices with the four classes along the path (`exists_labelling_of_twoBlock`). A graph has such a labelling with classes of size $`t`$ exactly when it is isomorphic to `pathBlowup t` (`exists_labelling_iff_iso`).

The second module restates some steps from inside proofs of the first: the threshold completion in `exists_threshold`, the parity argument in `sq_eq_one_of_spread_eq` and the trace identities in `thrV_spectrum`. The invariance of `lambda2` under isomorphism (`lambda2_congr`) follows the argument of `NormalizedNordhausGaddum.lambda2_comap` in the same Lean package.

## Scope

The two modules cover the whole theorem of [PROOF.md](PROOF.md): the inequality, both directions of the equality case, the exact maximum of the Seidel spread at every order $`n\ge2`$, and the classification of the matrices that attain it. The theorems of Xiong–Hou and Haemers–Topcu are not formalized, and the Lean proofs do not use them. The finite exact spectral checks in `verify.py` are separate and are not part of these modules.
