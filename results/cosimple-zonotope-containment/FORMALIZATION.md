# Lean formalization of the cosimple zonotope counterexample

The target is the theorem of the [written proof](PROOF.md), which answers [Question 1.17 of Blanco, Criado and Santos, arXiv v4](https://arxiv.org/abs/2603.24784v4) in the negative. Two modules cover it.

* [`CosimpleZonotopeContainment`](../../lean/Conjectures/CosimpleZonotopeContainment.lean) proves the explicit example with half-sides 3 and 5, of dimension 36 with 38 generators. Its final statements are `CosimpleZonotopeContainment.contained_cosimple_eq_up_to_signs` and `CosimpleZonotopeContainment.question_1_17_negative`.
* [`CosimpleZonotopeFamily`](../../lean/Conjectures/CosimpleZonotopeFamily.lean) proves the general part: for each $k\ge2$ there are such examples with $d+k$ generators in arbitrarily large dimensions $d$. Its final statement is `CosimpleZonotopeFamily.cosimple_zonotope_family`.

These theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

Both modules use the following notions, the first with $d=36$ and the second for every $d$. The theorem `CosimpleZonotopeFamily.definitions_agree` states that they coincide for $d=36$.

* `zonotope v` is $Z[v]=\sum_k[0,v_k]\subseteq\mathbb R^d$ for a finite list of integer vectors.
* `Spanning v` means that the vectors span $\mathbb R^d$, the standard condition for $Z[v]$ to be full-dimensional.
* `Cosimple v` means that there is a real dependence $\sum_k\lambda_k v_k=0$ whose coefficients are nonzero and have pairwise distinct absolute values.
* `StrongLonelyRunner w`, for $d+1$ vectors in $\mathbb Z^d$, means that the $d+1$ maximal minors `minor w k` (determinants after deleting one vector) are nonzero with pairwise distinct absolute values.
* Containment up to translation is `∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U`, with an arbitrary real translation.

In the 36-dimensional example the box is $B=([-3,3]\times[-5,5])\cap\mathbb Z^2$, stored as `Fin 7 × Fin 11`. The list `gpt` enumerates the 38 representatives $x$ of the pairs $`\{x,-x\}`$ of nonzero box points, starting with the unit rows $(1,0)$ and $(0,1)$. The lattice $\Lambda=\mathbb Z^S/A\mathbb Z^2$ is written in the basis of images of the 36 other coordinate vectors, so it is `Fin 36 → ℤ`. The generator `U s` of the row $x$ is the coordinate vector of $x$ for a non-unit row. For the unit row $(1,0)$, respectively $(0,1)$, it is minus the vector of first, respectively second, coordinates of the 36 other rows. The theorem `U_dependence_iff` states that the real dependences of `U` are exactly the vectors $(x\cdot t)_{x\in S}$ with $t\in\mathbb R^2$, which is the column space of $A$ as in the proof.

In the family the box is $B=\prod_{i=1}^k([-a_i,a_i]\cap\mathbb Z)$ with half-sides `a : Fin k → ℤ`, all at least 4. The rows `row a` are the nonzero box points whose first nonzero coordinate is positive, with the coordinate units last. The list `U a` is written in the basis given by the non-unit rows, as above, and `CosimpleZonotopeFamily.U_dependence_iff` identifies its real dependences with the column space of $A$.

## Main statements for the family

**Lean excerpt**

```lean
theorem cosimple_zonotope_family (k : ℕ) (hk : 2 ≤ k) (D : ℕ) :
    ∃ d : ℕ, D ≤ d ∧ ∃ U : Fin (d + k) → Fin d → ℤ,
      Spanning U ∧ Cosimple U ∧ (∀ s, U s ≠ 0) ∧
      (∀ s s', s ≠ s' → ¬ ∃ r : ℝ, toR (U s) = r • toR (U s')) ∧
      (∀ (m : ℕ) (w : Fin m → Fin d → ℤ), (∀ j, w j ≠ 0) → Spanning w → Cosimple w →
        (∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U) →
        (∃ e : Fin m ≃ Fin (d + k), ∃ ε : Fin m → ℤ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
          ∀ j, w j = ε j • U (e j)) ∧
        ∃ t : Fin d → ℝ, zonotope w = (fun p => t + p) '' zonotope U) ∧
      ∀ w : Fin (d + 1) → Fin d → ℤ, StrongLonelyRunner w →
        ¬ ∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U
```

For every $k\ge2$ and every $D$ there are a dimension $d\ge D$ and a list $U$ of $d+k$ vectors in $\mathbb Z^d$ that is spanning, cosimple and reduced (no zero vectors and no two parallel vectors). Any finite spanning cosimple list of nonzero lattice vectors whose zonotope has a real translate inside $Z[U]$ is $U$ up to signs and order, and its zonotope is a translate of $Z[U]$. No translate of a strong lonely runner zonotope of dimension $d$ with generators in $\mathbb Z^d$ lies in $Z[U]$.

## Main statements for dimension 36

**Lean excerpt**

```lean
theorem contained_cosimple_eq_up_to_signs (hw0 : ∀ j, w j ≠ 0) (hspan : Spanning w)
    (hcos : Cosimple w) (hcont : ∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U) :
    ∃ e : Fin m ≃ Fin 38, ∃ ε : Fin m → ℤ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ j, w j = ε j • U (e j)
```

Here `w : Fin m → Fin 36 → ℤ` is an arbitrary finite list of nonzero lattice vectors. If it spans, is cosimple and a translate of its zonotope lies in $Z[U]$, then it is the list $U$ up to signs and order. This is the theorem of the proof, stated for generating lists.

The written theorem speaks of lattice zonotopes, and calls one cosimple when its reduced generating list is cosimple. The Lean theorems, here and for the family, are stated for generating lists. One applies them to the reduced generating list $w$ of the candidate zonotope, which has nonzero vectors.

**Lean excerpt**

```lean
theorem question_1_17_negative :
    Spanning U ∧ Cosimple U ∧ (∀ s, U s ≠ 0) ∧
      (∀ s s', s ≠ s' → ¬ ∃ r : ℝ, toR (U s) = r • toR (U s')) ∧
      ∀ w : Fin 37 → Fin 36 → ℤ, StrongLonelyRunner w →
        ¬ ∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U
```

The list $U$ consists of nonzero, pairwise non-parallel vectors, so it is the reduced generating list of $Z[U]$. It spans, and the linear form $x_1+7x_2$ gives a cosimple dependence (`U_cosimple`). No strong lonely runner zonotope of dimension 36 with lattice generators fits in $Z[U]$ after any translation. The signed cofactor dependence of a strong lonely runner list is proved in `cofactor_dependence` by Laplace expansion. With `strongLonelyRunner_spanning` and `strongLonelyRunner_ne_zero` it reduces this to `no_37_generator_cosimple_inside`.

## Proof structure for the family

The module imports the lemmas on signed units, `sunflower`, `three_le_of_cosimple` and `val_inj` from the first module. The other steps are proved for a general box.

* **Section 1.** `width_le` and `key_eval` give the width bounds, collected in `Model`. `fam_card` shows that every nonzero box point lies in at least eight zero-sum triples, counting ordered pairs with `card_shift`. The label `lab` and its properties `lab_neg`, `lab_ne` and `vT_eq_uv` follow as in the written proof.
* **Section 2.** `F_vanish` replaces the successive enlargement of boxes by one induction on the squared length of $x$. It writes $x=\tfrac{x+\delta}2+\tfrac{x-\delta}2$ with $\delta\equiv x$ modulo 2, $`|\delta_i|\le2`$ and $`|\delta|\le|x|`$. By `exists_two_splits`, every point other than zero and the points $\pm b_l$ has two such vectors $\delta\ne\pm\delta'$. When all $`|x_i|\le2`$ one splitting suffices. Otherwise the four summands have distinct labels, so one of the two splittings avoids the label of $-x$. `eq_one` is equation (1).
* **Section 3.** `no_grouping` shows that a candidate list has at least $d+k$ vectors. Inside its proof, each value of the linear form is attained at a box point $q$ with $q-z$ outside the box, namely one with least product with $z$. This gives the outer bound of (4), that the product is at most $2(k-1)$, so every factor is at most $2(k-1)$. The hypothesis `Imprimitive` then gives a common factor $p\ge2$ of the coordinates of $z$, and $z/p$ is a nonzero box point where the linear form vanishes, a contradiction.
* **Section 4.** `exists_imprimitive` takes one Fermat number $p_b$ for each tuple $b$ with entries from 0 to $2k-3$, instead of distinct odd primes, and solves $2a_i\equiv b_i$ modulo $p_b$ by the Chinese remainder theorem with arbitrarily large $a_i$. If every factor of (4) is at most $2(k-1)$ for a nonzero difference $z$, some $p_b$ divides every $z_i$. This is the condition `Imprimitive` used in Section 3.
* **The list.** `U_cosimple` uses a generic linear form. `U_ne_zero` and `U_reduced` follow from `dependence_support`, which evaluates a dependence at $b_l$, $2b_l$ and $3b_l$. `zonotope_eq_translate` gives the translate.

## Proof structure for dimension 36

* **Width model.** `width_le` proves that containment of a translate bounds every lattice width. `model` packages this with the lower bound $\lVert\Phi(h)\rVert_1\ge3$, from spanning and cosimplicity (`three_le_of_cosimple`), into the structure `Model`. The bridge `key_eval` identifies integral functionals with balanced combinations of signed box points.
* **Section 1.** `norm_vT` and `diff_norm` give norm 3 for the image of each zero-sum triple and norm 4 for the difference of two triples through a point. The latter uses the parity argument. `sunflower` is the sunflower-type lemma for more than seven three-element multisets that pairwise share exactly one element. With `fam_card`, it defines the label `lab`. The lemma `fam_card` shows by `decide` that every nonzero box point lies in at least eight triples. The written proof states the sharper count of at least nine (eleven for half-sides 3 and 5); Lean checks only the bound $8$, because `sunflower` needs more than seven triples. Its properties are `lab_neg`, `lab_ne` and `vT_eq_uv`.
* **Section 2.** `F_step` is equation (3). `F_zero` proves vanishing on the whole box by strong induction along a closure certificate. The certificate is checked by `cert_ok` using `decide +kernel`. Each step uses one splitting with all pairwise differences in the box, or two splittings with four distinct summands, as in the proof. `eq_one` is equation (1).
* **Section 3.** `card_ge_37` shows that a spanning cosimple list has at least 37 vectors. Every coordinate occurs among the labels, so the list has 37 or 38 vectors. In the case of 37 vectors, `no_37` builds the linear form, finds a repeated value and walks back along the difference. This bounds the number of points $q$ with $q-z$ in the box by two. `diff_check` (by `decide +kernel`) shows that every nonzero difference with at most two such points has a common factor, which contradicts the nonvanishing of the form on nonzero box points.

## Scope

The two modules together cover the written theorem: the example of dimension 36 with 38 generators, and for each $k\ge2$ examples with $d+k$ generators in arbitrarily large dimensions $d$. In both the exclusion of strong lonely runner zonotopes is proved for the definition by maximal minors.

The modelling choices are the following. `Spanning` is taken as the full-dimensionality condition, and a candidate zonotope is given by a spanning cosimple list of nonzero lattice generators, for instance its reduced generating list. The existence of a reduced generating list for each lattice zonotope is a standard fact and is not formalized. The family uses boxes with all half-sides at least 4, while the written construction allows half-sides 3 when some half-side is at least 4. The box with half-sides 3 and 5 is covered by the first module, and other boxes with a half-side 3 are not covered.

The independent mathematical review of the written proof is separate from this formalization. No `sorry`, custom axiom or `native_decide` is used.

Lean sources: [36-dimensional example](../../lean/Conjectures/CosimpleZonotopeContainment.lean) · [family](../../lean/Conjectures/CosimpleZonotopeFamily.lean)
