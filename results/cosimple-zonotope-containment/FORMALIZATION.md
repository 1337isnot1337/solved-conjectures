# Lean formalization of the cosimple zonotope counterexample

The target is [Question 1.17 of Blanco, Criado and Santos, arXiv v4](https://arxiv.org/abs/2603.24784v4), answered in the negative by the [written proof](PROOF.md). The module is [`CosimpleZonotopeContainment`](../../lean/Conjectures/CosimpleZonotopeContainment.lean). It formalizes the explicit example with half-sides 3 and 5, so the dimension is 36 and there are 38 generators. Its two final statements are `CosimpleZonotopeContainment.contained_cosimple_eq_up_to_signs` and `CosimpleZonotopeContainment.question_1_17_negative`. Both depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

The box is $B=([-3,3]\times[-5,5])\cap\mathbb Z^2$, stored as `Fin 7 × Fin 11`. The list `gpt` enumerates the 38 representatives $x$ of the pairs $`\{x,-x\}`$ of nonzero box points, starting with the unit rows $(1,0)$ and $(0,1)$. The lattice $\Lambda=\mathbb Z^S/A\mathbb Z^2$ is written in the basis of images of the 36 other coordinate vectors, so it is `Fin 36 → ℤ`. The generator `U s` of the row $x$ is the coordinate vector of $x$ for a non-unit row. For the unit row $(1,0)$, respectively $(0,1)$, it is minus the vector of first, respectively second, coordinates of the 36 other rows. The theorem `U_dependence_iff` states that the real dependences of `U` are exactly the vectors $(x\cdot t)_{x\in S}$ with $t\in\mathbb R^2$, which is the column space of $A$ as in the proof.

* `zonotope v` is $Z[v]=\sum_k[0,v_k]\subseteq\mathbb R^{36}$ for a finite list of integer vectors.
* `Spanning v` means that the vectors span $\mathbb R^{36}$, the standard condition for $Z[v]$ to be full-dimensional.
* `Cosimple v` means that there is a real dependence $\sum_k\lambda_k v_k=0$ whose coefficients are nonzero and have pairwise distinct absolute values.
* `StrongLonelyRunner w`, for 37 vectors in $\mathbb Z^{36}$, means that the 37 maximal minors `minor w k` (determinants after deleting one vector) are nonzero with pairwise distinct absolute values.
* Containment up to translation is `∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U`, with an arbitrary real translation.

## Main statements

**Lean excerpt**

```lean
theorem contained_cosimple_eq_up_to_signs (hw0 : ∀ j, w j ≠ 0) (hspan : Spanning w)
    (hcos : Cosimple w) (hcont : ∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U) :
    ∃ e : Fin m ≃ Fin 38, ∃ ε : Fin m → ℤ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ j, w j = ε j • U (e j)
```

Here `w : Fin m → Fin 36 → ℤ` is an arbitrary finite list of nonzero lattice vectors. If it spans, is cosimple and a translate of its zonotope lies in $Z[U]$, then it is the list $U$ up to signs and order. This is the theorem of the proof, stated for generating lists.

*Informal corollary (not part of the Lean statement).* Every lattice zonotope is a translate of the zonotope of its reduced generating list, which has the same span and no zero vectors; whether a zonotope is cosimple is defined through that list. Since `contained_cosimple_eq_up_to_signs` allows arbitrary translations, applying it to the reduced list shows that every full-dimensional cosimple lattice zonotope contained in $Z[U]$ up to translation is a translate of $Z[U]$. This reduction step is argued here in prose only and is not formalized.

**Lean excerpt**

```lean
theorem question_1_17_negative :
    Spanning U ∧ Cosimple U ∧ (∀ s, U s ≠ 0) ∧
      (∀ s s', s ≠ s' → ¬ ∃ r : ℝ, toR (U s) = r • toR (U s')) ∧
      ∀ w : Fin 37 → Fin 36 → ℤ, StrongLonelyRunner w →
        ¬ ∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U
```

The list $U$ consists of nonzero, pairwise non-parallel vectors, so it is the reduced generating list of $Z[U]$. It spans, and the linear form $x_1+7x_2$ gives a cosimple dependence (`U_cosimple`). No strong lonely runner zonotope of dimension 36 with lattice generators fits in $Z[U]$ after any translation. The signed cofactor dependence of a strong lonely runner list is proved in `cofactor_dependence` by Laplace expansion. With `strongLonelyRunner_spanning` and `strongLonelyRunner_ne_zero` it reduces this to `no_37_generator_cosimple_inside`.

## Proof structure

* **Width model.** `width_le` proves that containment of a translate bounds every lattice width. `model` packages this with the lower bound $\lVert\Phi(h)\rVert_1\ge3$, from spanning and cosimplicity (`three_le_of_cosimple`), into the structure `Model`. The bridge `key_eval` identifies integral functionals with balanced combinations of signed box points.
* **Section 1.** `norm_vT` and `diff_norm` give norm 3 for the image of each zero-sum triple and norm 4 for the difference of two triples through a point. The latter uses the parity argument. `sunflower` is the sunflower-type lemma for more than seven three-element multisets that pairwise share exactly one element. With `fam_card`, it defines the label `lab`. The lemma `fam_card` shows by `decide` that every nonzero box point lies in at least eight triples. The written proof states the sharper count of at least nine (eleven for half-sides 3 and 5); Lean checks only the bound $8$, because `sunflower` needs more than seven triples. Its properties are `lab_neg`, `lab_ne` and `vT_eq_uv`.
* **Section 2.** `F_step` is equation (3). `F_zero` proves vanishing on the whole box by strong induction along a closure certificate. The certificate is checked by `cert_ok` using `decide +kernel`. Each step uses one splitting with all pairwise differences in the box, or two splittings with four distinct summands, as in the proof. `eq_one` is equation (1).
* **Section 3.** `card_ge_37` shows that a spanning cosimple list has at least 37 vectors. Every coordinate occurs among the labels, so the list has 37 or 38 vectors. In the case of 37 vectors, `no_37` builds the linear form, finds a repeated value and walks back along the difference. This bounds the number of points $q$ with $q-z$ in the box by two. `diff_check` (by `decide +kernel`) shows that every nonzero difference with at most two such points has a common factor, which contradicts the nonvanishing of the form on nonzero box points.

## Scope

This is a **partial** formalization of the written theorem: only the instance with excess $k=2$, half-sides 3 and 5 and dimension 36 is checked. The clause of the written theorem giving every $k\ge2$ in arbitrarily large dimension is not formalized, so the Lean status of the result is partial.

The formalization covers the complete theorem for the explicit 36-dimensional example, including the inductive vanishing argument and the sunflower-type lemma. The vanishing argument is instantiated on the grid with half-sides 3 and 5 by a kernel-checked certificate. The general box induction of Section 2 and the Chinese remainder construction of Section 4, which give examples with any fixed excess $k\ge2$ in arbitrarily large dimension, are not formalized. The modelling choices are the following: `Spanning` is taken as the full-dimensionality condition, and the candidate is given by a cosimple list of nonzero lattice generators (for instance its reduced generating list). The passage from a zonotope to its reduced generating list is the informal corollary above. The independent mathematical review of the written proof required before publication on `main` is separate from this formalization. No `sorry`, custom axiom or `native_decide` is used.

[Lean source](../../lean/Conjectures/CosimpleZonotopeContainment.lean)
