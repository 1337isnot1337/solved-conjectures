import Conjectures.ErdosPurdySphericalTriangles.Curves
import Conjectures.ErdosPurdySphericalTriangles.FixedDot
import Conjectures.ErdosPurdySphericalTriangles.Latitudes

/-!
# Removing triangles on rich circles

Section 8.1. The fixed-dot-product bound limits the number of circles of one height with many
sites, and each such circle accounts for `O(n)` strict triangles.
-/

namespace ErdosPurdySphericalTriangles

open Finset

open Classical in
/-- The fixed-dot-product bound with the constant `C`. -/
def FixedDotWith (C : ℝ) : Prop :=
  ∀ (c : ℝ) (A B : Finset Site), (∀ a ∈ A, OnSphere a) → (∀ b ∈ B, OnSphere b) →
    (((A ×ˢ B).filter fun p => dot p.1 p.2 = c).card : ℝ) ≤
      C * (((A.card : ℝ) * B.card) ^ ((2 : ℝ) / 3) + A.card + B.card)

open Classical in
/-- A finite family of unit normals whose circles at height `t` each have more than `q ≥ 2C`
sites of `P` has `O(n²/q³ + n/q)` members. -/
theorem rich_normals {C q : ℝ} (hC : 0 < C) (hF : FixedDotWith C) (hq : 2 * C ≤ q) (t : ℝ)
    (P : Finset Site) (hP : ∀ p ∈ P, OnSphere p) (E : Finset Site) (hE : ∀ e ∈ E, OnSphere e)
    (hr : ∀ e ∈ E, q < (P.filter fun p => dot e p = t).card) :
    (E.card : ℝ) ≤ (4 * C) ^ 3 * (P.card : ℝ) ^ 2 / q ^ 3 + 4 * C * P.card / q := by
  have hq0 : 0 < q := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (E.card : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (P.card : ℝ) := ⟨_, rfl⟩
  rw [← hL, ← hn]
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have h1 : q * L ≤ C * ((L * n) ^ ((2 : ℝ) / 3) + L + n) := by
    rw [hL, hn]
    refine le_trans ?_ (hF t E P hE hP)
    have : ((E ×ˢ P).filter fun p => dot p.1 p.2 = t).card =
        ∑ e ∈ E, (P.filter fun p => dot e p = t).card := by
      simp only [card_filter, sum_product]
    rw [this]
    push_cast
    calc q * (E.card : ℝ) = ∑ _e ∈ E, q := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun e he => (hr e he).le
  set X := (L * n) ^ ((2 : ℝ) / 3) with hX
  have hX3 : X ^ 3 = (L * n) ^ 2 := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]; norm_num
  have hX0 : 0 ≤ X := by positivity
  have h2 : q * L ≤ 2 * C * (X + n) := by nlinarith
  have t1 : 0 ≤ (4 * C) ^ 3 * n ^ 2 / q ^ 3 := by positivity
  have t2 : 0 ≤ 4 * C * n / q := by positivity
  rcases le_total X n with h | h
  · have : L ≤ 4 * C * n / q := by
      rw [le_div_iff₀ hq0]; nlinarith
    linarith
  · have h3 : q * L ≤ 4 * C * X := by nlinarith
    have h4 : (q * L) ^ 3 ≤ (4 * C * X) ^ 3 := by gcongr
    have h5 : L ^ 2 * (L * q ^ 3) ≤ L ^ 2 * ((4 * C) ^ 3 * n ^ 2) := by
      calc L ^ 2 * (L * q ^ 3) = (q * L) ^ 3 := by ring
        _ ≤ (4 * C * X) ^ 3 := h4
        _ = (4 * C) ^ 3 * X ^ 3 := by ring
        _ = _ := by rw [hX3]; ring
    have h6 : L ≤ (4 * C) ^ 3 * n ^ 2 / q ^ 3 := by
      rcases hL0.eq_or_lt with h0 | h0
      · rw [← h0]; exact t1
      · rw [le_div_iff₀ (by positivity)]
        exact le_of_mul_le_mul_left h5 (by positivity)
    linarith

open Classical in
/-- The rich normals of one height form a finite set with the same bound. -/
theorem exists_rich_normals {C q : ℝ} (hC : 0 < C) (hF : FixedDotWith C) (hq : 2 * C ≤ q) (t : ℝ)
    (P : Finset Site) (hP : ∀ p ∈ P, OnSphere p) : ∃ E : Finset Site,
      (E.card : ℝ) ≤ (4 * C) ^ 3 * (P.card : ℝ) ^ 2 / q ^ 3 + 4 * C * P.card / q ∧
      ∀ e, OnSphere e → q < (P.filter fun p => dot e p = t).card → e ∈ E := by
  set B := (4 * C) ^ 3 * (P.card : ℝ) ^ 2 / q ^ 3 + 4 * C * P.card / q with hB
  set S : Set Site := {e | OnSphere e ∧ q < (P.filter fun p => dot e p = t).card} with hS
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨E, hE, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊B⌋₊ + 1)
    have := rich_normals hC hF hq t P hP E (fun e he => (hE he).1) (fun e he => (hE he).2)
    rw [hc] at this
    push_cast at this
    have h2 := Nat.lt_floor_add_one B
    linarith
  refine ⟨hfin.toFinset, ?_, fun e h1 h2 => hfin.mem_toFinset.mpr ⟨h1, h2⟩⟩
  exact rich_normals hC hF hq t P hP _ (fun e he => (hfin.mem_toFinset.mp he).1)
    fun e he => (hfin.mem_toFinset.mp he).2

open Classical in
/-- The number of strict triangles removed in one direction. -/
theorem removal_cost {C q : ℝ} (hC : 0 < C) (hF : FixedDotWith C) (hq : 2 * C ≤ q)
    {K : ℕ} {k l s : ℝ} (hs : Shape k l) {o : Site} {F Hts : Finset ℝ}
    {R : Set Site → Site → Site → Prop} (hR : BadCurves K k l s o F Hts R) (P : Finset Site)
    (hP : ∀ p ∈ P, OnSphere p) (T : Finset (Site × Site × Site))
    (hT : ∀ x y z, (x, y, z) ∈ T → x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ Strict k l s x y z) :
    ((T.filter fun t => ¬ Survives K Hts o R P q t.1 t.2.1).card : ℝ) ≤
      K * (((4 * C) ^ 3 * (P.card : ℝ) ^ 2 / q ^ 3 + 4 * C * P.card / q) * (K * (8 * P.card))) := by
  set B := (4 * C) ^ 3 * (P.card : ℝ) ^ 2 / q ^ 3 + 4 * C * P.card / q with hB
  choose N hN1 hN2 using fun t => exists_rich_normals hC hF hq t P hP
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) (hN1 0)
  let H : ℝ → Site → Set ℝ := fun t e =>
    {h | ∃ a, OnSphere a ∧ {b | R (latitude o e t) a b}.Infinite ∧ dot e a = h}
  have hex : ∀ t e, ∃ U : Finset ℝ, U.card ≤ K ∧ (AtMost K (H t e) → H t e ⊆ U) := by
    intro t e
    by_cases h : AtMost K (H t e)
    · obtain ⟨U, h1, h2⟩ := h; exact ⟨U, h1, fun _ => h2⟩
    · exact ⟨∅, by simp, fun h' => (h h').elim⟩
  choose U hU1 hU2 using hex
  let G : ℝ → Site → ℝ → Finset (Site × Site × Site) := fun t e h =>
    T.filter fun u => dot e u.1 = h ∧ dot e u.2.1 = t
  have hsub : (T.filter fun t => ¬ Survives K Hts o R P q t.1 t.2.1) ⊆
      Hts.biUnion fun t => ((N t).filter OnSphere).biUnion fun e => (U t e).biUnion (G t e) := by
    rintro ⟨x, y, z⟩ h
    obtain ⟨hxT, h⟩ := mem_filter.mp h
    unfold Survives at h
    push Not at h
    obtain ⟨D, ⟨e, t, he, ht, rfl, hA⟩, hy, hinf, V, hV, hVD, hc⟩ := h
    have hrich : q < (P.filter fun p => dot e p = t).card := by
      refine hc.trans_le ?_
      exact_mod_cast card_le_card fun p hp => mem_filter.mpr ⟨hV hp, (hVD p hp).2.2⟩
    have hx := (hT _ _ _ hxT).1
    refine mem_biUnion.mpr ⟨t, ht, mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨hN2 t e he hrich, he⟩,
      mem_biUnion.mpr ⟨dot e x, hU2 t e hA ⟨x, hP x hx, hinf, rfl⟩,
        mem_filter.mpr ⟨hxT, rfl, hy.2.2⟩⟩⟩⟩
  have hG : ∀ t e h, OnSphere e → (G t e h).card ≤ 8 * P.card := by
    intro t e h he
    refine latitude_cost (s := s) hs he h t P _ ?_
    intro x y z hh
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hh
    obtain ⟨g1, g2, g3, g4⟩ := hT _ _ _ h1
    exact ⟨g1, g2, g3, g4, h2, h3⟩
  have h1 : ∀ t e, OnSphere e → ((U t e).biUnion (G t e)).card ≤ K * (8 * P.card) := by
    intro t e he
    refine card_biUnion_le.trans ((sum_le_sum fun h _ => hG t e h he).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hU1 t e)
  have h2 : ∀ t, ((((N t).filter OnSphere).biUnion fun e => (U t e).biUnion (G t e)).card : ℝ) ≤
      B * (K * (8 * P.card)) := by
    intro t
    have := card_biUnion_le.trans
      (sum_le_sum fun e (he : e ∈ (N t).filter OnSphere) => h1 t e (mem_filter.mp he).2)
    rw [sum_const, smul_eq_mul] at this
    have h3 : (((N t).filter OnSphere).card : ℝ) ≤ B :=
      le_trans (by exact_mod_cast card_filter_le _ _) (hN1 t)
    calc _ ≤ ((((N t).filter OnSphere).card * (K * (8 * P.card)) : ℕ) : ℝ) := by
          exact_mod_cast this
      _ ≤ _ := by push_cast; gcongr
  calc _ ≤ ((Hts.biUnion fun t => ((N t).filter OnSphere).biUnion fun e =>
        (U t e).biUnion (G t e)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ t ∈ Hts, ((((N t).filter OnSphere).biUnion fun e =>
        (U t e).biUnion (G t e)).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _t ∈ Hts, B * (K * (8 * P.card)) := sum_le_sum fun t _ => h2 t
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have : (Hts.card : ℝ) ≤ K := by exact_mod_cast hR.card_Hts
        gcongr

end ErdosPurdySphericalTriangles
