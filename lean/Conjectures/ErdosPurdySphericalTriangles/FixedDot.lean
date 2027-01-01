import Conjectures.ErdosPurdySphericalTriangles.Labels
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Pairs with a fixed dot product

The published theorem of Fox, Pach, Sheffer, Suk and Zahl on semialgebraic bipartite graphs in the
plane is stated as a hypothesis. The bound for pairs of sites with a given dot product follows by
stereographic projection.
-/

namespace ErdosPurdySphericalTriangles

open Finset MvPolynomial

open Classical in
/-- Fox, Pach, Sheffer, Suk and Zahl, *A semi-algebraic version of Zarankiewicz's problem*,
Theorem 1.1 (1), for planar point sets. A relation is described by a Boolean combination of `t`
inequalities `0 ≤ fᵢ(p, q)` with polynomials of degree at most `t`. If its graph on `A × B` has no
complete bipartite subgraph with `k` vertices on each side, it has
`O_{t,k}((|A||B|)^(2/3) + |A| + |B|)` edges. -/
def SemialgebraicZarankiewicz : Prop :=
  ∀ t k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (f : Fin t → MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) (Φ : (Fin t → Prop) → Prop),
      (∀ i, (f i).totalDegree ≤ t) → ∀ A B : Finset (Fin 2 → ℝ),
      (¬ ∃ A' ⊆ A, ∃ B' ⊆ B, A'.card = k ∧ B'.card = k ∧ ∀ a ∈ A', ∀ b ∈ B',
        Φ fun i => 0 ≤ eval (Sum.elim a b) (f i)) →
      (((A ×ˢ B).filter fun p => Φ fun i => 0 ≤ eval (Sum.elim p.1 p.2) (f i)).card : ℝ) ≤
        C * (((A.card : ℝ) * B.card) ^ ((2 : ℝ) / 3) + A.card + B.card)

open Classical in
/-- The bound of Section 1 for pairs of sites of the unit sphere with a given dot product. -/
def FixedDotBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (c : ℝ) (A B : Finset Site), (∀ a ∈ A, OnSphere a) → (∀ b ∈ B, OnSphere b) →
    (((A ×ˢ B).filter fun p => dot p.1 p.2 = c).card : ℝ) ≤
      C * (((A.card : ℝ) * B.card) ^ ((2 : ℝ) / 3) + A.card + B.card)

/-- Three distinct sites of the unit sphere have at most two common partners. -/
theorem no_k33 {c : ℝ} {A B : Finset Site} (hA : ∀ a ∈ A, OnSphere a) (hB : ∀ b ∈ B, OnSphere b)
    (hAc : 3 ≤ A.card) (h : ∀ a ∈ A, ∀ b ∈ B, dot a b = c) : B.card ≤ 2 := by
  classical
  obtain ⟨x, hx, y, hy, hne, hn⟩ : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dot x y ≠ -1 := by
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hAc
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hTc
    have hx := hT (by simp : x ∈ _)
    have hy := hT (by simp : y ∈ _)
    have hz := hT (by simp : z ∈ _)
    have anti : ∀ u v : Site, OnSphere u → OnSphere v → dot u v = -1 → v = -u := by
      intro u v hu hv h
      have : dot (u + v) (u + v) = 0 := by
        rw [dot_add, add_dot, add_dot, hu, hv, dot_comm v u, h]; norm_num
      exact (neg_eq_of_add_eq_zero_right (dot_self_eq_zero this)).symm
    by_cases h1 : dot x y = -1
    · by_cases h2 : dot x z = -1
      · exact absurd ((anti x y (hA x hx) (hA y hy) h1).trans
          (anti x z (hA x hx) (hA z hz) h2).symm) hyz
      · exact ⟨x, hx, z, hz, hxz, h2⟩
    · exact ⟨x, hx, y, hy, hxy, h1⟩
  exact card_two_planes (gram_ne (hA x hx) (hA y hy) (dot_lt_one (hA x hx) (hA y hy) hne).ne hn)
    c c B fun b hb => ⟨hB b hb, h x hx b hb, h y hy b hb⟩

/-- Stereographic projection from `(0, 0, 1)`. -/
noncomputable def stereo (a : Site) : Fin 2 → ℝ := ![a 0 / (1 - a 2), a 1 / (1 - a 2)]

theorem stereo_spec {a : Site} (ha : OnSphere a) (h : a 2 ≠ 1) :
    (stereo a 0 ^ 2 + stereo a 1 ^ 2 + 1) * (1 - a 2) = 2 := by
  have h1 : 1 - a 2 ≠ 0 := sub_ne_zero.mpr h.symm
  have ha' : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1 := ha
  simp only [stereo, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  linarith

theorem stereo_inj {a b : Site} (ha : OnSphere a) (hb : OnSphere b) (h1 : a 2 ≠ 1) (h2 : b 2 ≠ 1)
    (h : stereo a = stereo b) : a = b := by
  have e1 := stereo_spec ha h1
  have e2 := stereo_spec hb h2
  rw [h] at e1
  have h2' : 1 - b 2 ≠ 0 := sub_ne_zero.mpr h2.symm
  have hne : stereo b 0 ^ 2 + stereo b 1 ^ 2 + 1 ≠ 0 := by positivity
  have e : 1 - a 2 = 1 - b 2 := mul_left_cancel₀ hne (e1.trans e2.symm)
  have g0 := congrFun h 0
  have g1 := congrFun h 1
  simp only [stereo, Matrix.cons_val_zero, Matrix.cons_val_one] at g0 g1
  rw [e, div_left_inj' h2'] at g0 g1
  exact site_ext g0 g1 (by linarith)

/-- The polynomial whose zero set is the fixed-dot-product relation in two charts. -/
noncomputable def dotPoly (c : ℝ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  C 4 * (X (.inl 0) * X (.inr 0)) + C 4 * (X (.inl 1) * X (.inr 1))
    + (X (.inl 0) ^ 2 + X (.inl 1) ^ 2 - 1) * (X (.inr 0) ^ 2 + X (.inr 1) ^ 2 - 1)
    - C c * ((X (.inl 0) ^ 2 + X (.inl 1) ^ 2 + 1) * (X (.inr 0) ^ 2 + X (.inr 1) ^ 2 + 1))

theorem dotPoly_degree (c : ℝ) : (dotPoly c).totalDegree ≤ 4 := by
  have hX : ∀ i : Fin 2 ⊕ Fin 2, (X i : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).totalDegree ≤ 1 :=
    fun i => (totalDegree_X i).le
  have hX2 : ∀ i : Fin 2 ⊕ Fin 2, (X i ^ 2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).totalDegree ≤ 2 :=
    fun i => (totalDegree_X_pow i 2).le
  have h1 : (1 : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).totalDegree ≤ 2 := by simp
  have hs : ∀ i j : Fin 2 ⊕ Fin 2,
      (X i ^ 2 + X j ^ 2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).totalDegree ≤ 2 :=
    fun i j => (totalDegree_add _ _).trans (max_le (hX2 i) (hX2 j))
  have hC : ∀ (r : ℝ) (p : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ), p.totalDegree ≤ 4 →
      (C r * p).totalDegree ≤ 4 := fun r p hp => by
    refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C]; omega
  have hm : ∀ p q : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ, p.totalDegree ≤ 2 → q.totalDegree ≤ 2 →
      (p * q).totalDegree ≤ 4 := fun p q hp hq => (totalDegree_mul _ _).trans (by omega)
  unfold dotPoly
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)
  · exact hC _ _ (hm _ _ ((hX _).trans one_le_two) ((hX _).trans one_le_two))
  · exact hC _ _ (hm _ _ ((hX _).trans one_le_two) ((hX _).trans one_le_two))
  · exact hm _ _ ((totalDegree_sub _ _).trans (max_le (hs _ _) h1))
      ((totalDegree_sub _ _).trans (max_le (hs _ _) h1))
  · exact hC _ _ (hm _ _ ((totalDegree_add _ _).trans (max_le (hs _ _) h1))
      ((totalDegree_add _ _).trans (max_le (hs _ _) h1)))

theorem dotPoly_eval {a b : Site} (ha : OnSphere a) (hb : OnSphere b) (h1 : a 2 ≠ 1)
    (h2 : b 2 ≠ 1) (c : ℝ) :
    eval (Sum.elim (stereo a) (stereo b)) (dotPoly c) = 0 ↔ dot a b = c := by
  have h1' : 1 - a 2 ≠ 0 := sub_ne_zero.mpr h1.symm
  have h2' : 1 - b 2 ≠ 0 := sub_ne_zero.mpr h2.symm
  have ea := stereo_spec ha h1
  have eb := stereo_spec hb h2
  have a0 : stereo a 0 * (1 - a 2) = a 0 := by simp [stereo, h1']
  have a1 : stereo a 1 * (1 - a 2) = a 1 := by simp [stereo, h1']
  have b0 : stereo b 0 * (1 - b 2) = b 0 := by simp [stereo, h2']
  have b1 : stereo b 1 * (1 - b 2) = b 1 := by simp [stereo, h2']
  have key : eval (Sum.elim (stereo a) (stereo b)) (dotPoly c) * ((1 - a 2) * (1 - b 2))
      = 4 * (dot a b - c) := by
    simp only [dotPoly, map_sub, map_add, map_mul, map_pow, eval_C, eval_X, map_one, Sum.elim_inl,
      Sum.elim_inr]
    unfold dot
    have s1 : (stereo a 0 ^ 2 + stereo a 1 ^ 2 - 1) * (1 - a 2) = 2 * a 2 := by linarith
    have s2 : (stereo b 0 ^ 2 + stereo b 1 ^ 2 - 1) * (1 - b 2) = 2 * b 2 := by linarith
    calc _ = 4 * ((stereo a 0 * (1 - a 2)) * (stereo b 0 * (1 - b 2)))
        + 4 * ((stereo a 1 * (1 - a 2)) * (stereo b 1 * (1 - b 2)))
        + ((stereo a 0 ^ 2 + stereo a 1 ^ 2 - 1) * (1 - a 2))
          * ((stereo b 0 ^ 2 + stereo b 1 ^ 2 - 1) * (1 - b 2))
        - c * (((stereo a 0 ^ 2 + stereo a 1 ^ 2 + 1) * (1 - a 2))
          * ((stereo b 0 ^ 2 + stereo b 1 ^ 2 + 1) * (1 - b 2))) := by ring
      _ = _ := by rw [a0, a1, b0, b1, s1, s2, ea, eb]; ring
  constructor
  · intro h; rw [h, zero_mul] at key; linarith
  · intro h
    rw [h, sub_self, mul_zero] at key
    exact (mul_eq_zero.mp key).resolve_right (mul_ne_zero h1' h2')

theorem eq_pole {a : Site} (ha : OnSphere a) (h : a 2 = 1) : a = !₂[0, 0, 1] := by
  have ha' : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1 := ha
  rw [h] at ha'
  have h0 : a 0 = 0 := by nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1)]
  have h1 : a 1 = 0 := by nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1)]
  exact site_ext h0 h1 h

/-- The fixed-dot-product bound follows from the published theorem. -/
theorem fixedDotBound_of_zarankiewicz (hZ : SemialgebraicZarankiewicz) : FixedDotBound := by
  classical
  obtain ⟨K, hK, H⟩ := hZ 4 3
  refine ⟨K + 1, by linarith, fun c A B hA hB => ?_⟩
  set A1 := A.filter fun a => a 2 ≠ 1 with hA1
  set B1 := B.filter fun b => b 2 ≠ 1 with hB1
  let f : Fin 4 → MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := fun i => if i = 0 then dotPoly c
    else if i = 1 then -dotPoly c else 0
  let Φ : (Fin 4 → Prop) → Prop := fun p => p 0 ∧ p 1
  have hΦ : ∀ a ∈ A1, ∀ b ∈ B1,
      (Φ fun i => 0 ≤ eval (Sum.elim (stereo a) (stereo b)) (f i)) ↔ dot a b = c := by
    intro a ha b hb
    obtain ⟨ha, ha'⟩ := mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := mem_filter.mp hb
    rw [← dotPoly_eval (hA a ha) (hB b hb) ha' hb' c]
    simp only [Φ, f, ite_true, ite_eq_right (by decide : (1 : Fin 4) ≠ 0), map_neg]
    constructor
    · rintro ⟨h1, h2⟩; linarith
    · intro h; rw [h]; simp
  have hdeg : ∀ i, (f i).totalDegree ≤ 4 := by
    intro i
    simp only [f]
    split_ifs
    · exact dotPoly_degree c
    · rw [totalDegree_neg]; exact dotPoly_degree c
    · simp
  clear_value f Φ
  have iA : Set.InjOn stereo (A1 : Set Site) := by
    intro a ha b hb h
    obtain ⟨ha, ha'⟩ := mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := mem_filter.mp hb
    exact stereo_inj (hA a ha) (hA b hb) ha' hb' h
  have iB : Set.InjOn stereo (B1 : Set Site) := by
    intro a ha b hb h
    obtain ⟨ha, ha'⟩ := mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := mem_filter.mp hb
    exact stereo_inj (hB a ha) (hB b hb) ha' hb' h
  have h1 := H f Φ hdeg (A1.image stereo) (B1.image stereo) (by
    rintro ⟨A', hA', B', hB', cA, cB, h⟩
    obtain ⟨S, hS, rfl⟩ := subset_image_iff.mp hA'
    obtain ⟨T, hT, rfl⟩ := subset_image_iff.mp hB'
    have hS' : S ⊆ A1 := by exact_mod_cast hS
    have hT' : T ⊆ B1 := by exact_mod_cast hT
    rw [card_image_of_injOn (iA.mono hS)] at cA
    rw [card_image_of_injOn (iB.mono hT)] at cB
    have := no_k33 (c := c) (A := S) (B := T) (fun a ha => hA a (mem_filter.mp (hS' ha)).1)
      (fun b hb => hB b (mem_filter.mp (hT' hb)).1) cA.ge fun a ha b hb =>
        (hΦ a (hS' ha) b (hT' hb)).mp (h _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb))
    omega)
  rw [card_image_of_injOn iA, card_image_of_injOn iB] at h1
  have h2 : ((A1 ×ˢ B1).filter fun p => dot p.1 p.2 = c).card ≤
      ((A1.image stereo ×ˢ B1.image stereo).filter fun p =>
        Φ fun i => 0 ≤ eval (Sum.elim p.1 p.2) (f i)).card := by
    refine card_le_card_of_injOn (fun p => (stereo p.1, stereo p.2)) ?_ ?_
    · rintro ⟨a, b⟩ h
      obtain ⟨h, hd⟩ := mem_filter.mp h
      obtain ⟨ha, hb⟩ := mem_product.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩,
        (hΦ a ha b hb).mpr hd⟩
    · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
      obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp h).1
      obtain ⟨ha', hb'⟩ := mem_product.mp (mem_filter.mp h').1
      exact Prod.ext (iA ha ha' (congrArg Prod.fst e)) (iB hb hb' (congrArg Prod.snd e))
  have h3 : ((A ×ˢ B).filter fun p => dot p.1 p.2 = c) ⊆
      ((A1 ×ˢ B1).filter fun p => dot p.1 p.2 = c) ∪
        (({!₂[0, 0, 1]} : Finset Site) ×ˢ B ∪ A ×ˢ ({!₂[0, 0, 1]} : Finset Site)) := by
    rintro ⟨a, b⟩ h
    obtain ⟨h, hd⟩ := mem_filter.mp h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    by_cases h1 : a 2 = 1
    · refine mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨?_, hb⟩))
      exact mem_singleton.mpr (eq_pole (hA a ha) h1)
    by_cases h2 : b 2 = 1
    · refine mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨ha, ?_⟩))
      exact mem_singleton.mpr (eq_pole (hB b hb) h2)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨ha, h1⟩, mem_filter.mpr ⟨hb, h2⟩⟩, hd⟩)
  have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_product, card_product, card_singleton, one_mul, mul_one] at h4
  have h5 : (((A ×ˢ B).filter fun p => dot p.1 p.2 = c).card : ℝ) ≤
      ((A1.image stereo ×ˢ B1.image stereo).filter fun p =>
        Φ fun i => 0 ≤ eval (Sum.elim p.1 p.2) (f i)).card + (B.card + A.card) := by
    have := Nat.cast_le (α := ℝ).mpr (h4.trans (Nat.add_le_add_right h2 _))
    rwa [Nat.cast_add, Nat.cast_add] at this
  have a1 : (A1.card : ℝ) ≤ A.card := by exact_mod_cast card_filter_le _ _
  have b1 : (B1.card : ℝ) ≤ B.card := by exact_mod_cast card_filter_le _ _
  have h6 : ((A1.card : ℝ) * B1.card) ^ ((2 : ℝ) / 3) ≤ ((A.card : ℝ) * B.card) ^ ((2 : ℝ) / 3) := by
    gcongr
  have h7 : 0 ≤ ((A.card : ℝ) * B.card) ^ ((2 : ℝ) / 3) := by positivity
  have h8 : K * (((A1.card : ℝ) * B1.card) ^ ((2 : ℝ) / 3) + A1.card + B1.card) ≤
      K * (((A.card : ℝ) * B.card) ^ ((2 : ℝ) / 3) + A.card + B.card) := by gcongr
  linarith

end ErdosPurdySphericalTriangles
