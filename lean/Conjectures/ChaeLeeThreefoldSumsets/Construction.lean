import Conjectures.ChaeLeeThreefoldSumsets.Cover

/-!
The construction lemma: from a structured pair `D`, `P₀` to a set whose `(r+1)`-fold sums are
exactly the complement of the prescribed holes.
-/

namespace ChaeLeeThreefoldSumsets

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Popular sums of distinct elements. -/
def popular (D : Finset G) (r : ℕ) (e : ℝ) : Finset G :=
  univ.filter fun y => e ≤ (edges D r y).card

lemma edges_foldSum {D : Finset G} {r : ℕ} {y : G} {E : Finset G} (h : E ∈ edges D r y) :
    y ∈ foldSum r D := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_edges.1 h
  have := foldSum_of_finset E D (fun x => x) (fun x hx => h1 hx)
  rwa [h2, h3] at this

lemma popular_card (D : Finset G) {r U : ℕ} (hr : 2 ≤ r) {H : ℝ}
    (hU : 2 * (r ^ r * 2 ^ r) ≤ U) (hD : 2 * r ≤ D.card) (hD1 : H ^ r ≤ D.card * U)
    (hD2 : ((foldSum r D).card : ℝ) ≤ H ^ r * U) :
    (D.card : ℝ) ≤ (popular D r ((D.card : ℝ) ^ (r - 1) / (U : ℝ) ^ 3)).card * U := by
  set b : ℝ := (D.card : ℝ) with hb
  have hbp : 0 < b := by rw [hb]; exact_mod_cast (by omega : 0 < D.card)
  have hUp : (0:ℝ) < U := by
    have : 0 < r ^ r * 2 ^ r := by positivity
    exact_mod_cast (by omega : 0 < U)
  set e := b ^ (r - 1) / (U : ℝ) ^ 3 with he
  set Y := popular D r e with hY
  have h1 : ((D.powersetCard r).card : ℝ) ≤ Y.card * b ^ (r - 1) + (foldSum r D).card * e := by
    have h2 : (D.powersetCard r).card = ∑ y ∈ Y ∪ foldSum r D, (edges D r y).card := by
      refine Finset.card_eq_sum_card_fiberwise (f := fun S => ∑ x ∈ S, x) fun S hS => ?_
      refine Finset.mem_union_right _ (edges_foldSum (E := S) ?_)
      exact Finset.mem_filter.2 ⟨hS, rfl⟩
    have h3 : ∑ y ∈ Y ∪ foldSum r D, ((edges D r y).card : ℝ) ≤
        ∑ y ∈ Y ∪ foldSum r D, ((if y ∈ Y then b ^ (r - 1) else 0) +
          if y ∈ foldSum r D then e else 0) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have he0 : 0 ≤ e := by positivity
      by_cases h : y ∈ Y
      · have : ((edges D r y).card : ℝ) ≤ b ^ (r - 1) := by
          rw [hb]; exact_mod_cast edges_card D (by omega : 1 ≤ r) y
        simp only [h, ite_true]; split_ifs <;> linarith
      · have h4 : y ∈ foldSum r D := (Finset.mem_union.1 hy).resolve_left h
        have h5 : ¬ e ≤ (edges D r y).card := fun h' => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
        simp only [h, h4, ite_true, ite_false]; push Not at h5; linarith
    rw [h2]; push_cast
    refine h3.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 Finset.subset_union_left, Finset.inter_eq_right.2
      Finset.subset_union_right]
    simp
  -- lower bound for the number of `r`-subsets
  have h2 : (b / 2) ^ r ≤ r ^ r * (D.powersetCard r).card := by
    rw [Finset.card_powersetCard]
    have h3 := Nat.pow_le_choose (α := ℝ) r D.card
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : b / 2 ≤ ((D.card + 1 - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast
      have : (2:ℝ) * r ≤ b := by rw [hb]; exact_mod_cast hD
      linarith
    have h5 : ((r.factorial : ℕ) : ℝ) ≤ (r:ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    calc (b / 2) ^ r ≤ ((D.card + 1 - r : ℕ) : ℝ) ^ r := by gcongr
      _ ≤ _ := h3
      _ ≤ _ := by rw [mul_comm]; gcongr
  have hbr : b ^ r = b ^ (r - 1) * b := by rw [← pow_succ]; congr 1; omega
  have h6 : (foldSum r D).card * e ≤ b ^ r / U := by
    calc _ ≤ (b * U * U) * e := by gcongr; exact hD2.trans (by gcongr)
      _ = _ := by rw [he, hbr]; field_simp
  have h7 : b ^ r ≤ (r ^ r * 2 ^ r) * (Y.card * b ^ (r - 1) + b ^ r / U) := by
    rw [div_pow, div_le_iff₀ (by positivity)] at h2
    calc b ^ r ≤ _ := h2
      _ = (r ^ r * 2 ^ r) * ((D.powersetCard r).card : ℝ) := by ring
      _ ≤ _ := by gcongr; linarith
  have hU' : 2 * ((r:ℝ) ^ r * 2 ^ r) ≤ U := by exact_mod_cast hU
  have h8 : ((r:ℝ) ^ r * 2 ^ r) * (b ^ r / U) ≤ b ^ r / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hUp (by norm_num)]
    have := mul_le_mul_of_nonneg_right hU' (by positivity : 0 ≤ b ^ r)
    linarith
  have h9 : b ^ (r - 1) * b ≤ b ^ (r - 1) * (Y.card * U) := by
    rw [← hbr]
    have h10 : 2 * ((r:ℝ) ^ r * 2 ^ r) * (Y.card * b ^ (r - 1)) ≤ U * (Y.card * b ^ (r - 1)) := by gcongr
    linarith
  exact le_of_mul_le_mul_left h9 (by positivity)

/-- Exponent of the covering number. -/
def eN (r : ℕ) : ℕ := 23 * r + 14

/-- Loss exponent in the number of holes. -/
def eT (r : ℕ) : ℕ := eN r * (r + 1) + 50

/-- One translate family adapted to the popular sums. -/
lemma exists_palette (P₀ Y : Finset G) {r U : ℕ} {H : ℝ} (hr : 2 ≤ r)
    (hU8 : 8 ≤ U) (hn : H ^ (r + 2) = Fintype.card G)
    (hUH : (U : ℝ) ^ eN r ≤ H) (hnU : (Fintype.card G : ℝ) ≤ Real.exp U)
    (hP : ((foldSum 1 P₀).card : ℝ) ≤ H ^ 2 * U)
    (hS : (Fintype.card G : ℝ) ≤ (translates P₀ Y).card * (U : ℝ) ^ 2) :
    ∃ X : Finset G, X.card ≤ U ^ eN r ∧
      ∀ g, U ^ (23 * r + 10) ≤ (served Y (translates X P₀) g).card := by
  have hU1' : (8:ℝ) ≤ U := by exact_mod_cast hU8
  have hU1 : (1:ℝ) ≤ U := by linarith
  have hUp : (0:ℝ) < U := by linarith
  have hH1 : 1 ≤ H := (one_le_pow₀ hU1).trans hUH
  set δ : ℝ := 1 / (U:ℝ) ^ 2 with hδ
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; exact one_le_pow₀ hU1
  refine cover_many P₀ Y (U ^ (23 * r + 10)) (U ^ eN r) (δ := δ) hδ1 ?_ ?_ ?_
  · rw [hδ, one_div_mul_eq_div, div_le_iff₀ (by positivity)]; exact hS
  · have h1 : (P₀.card : ℝ) ≤ H ^ 2 * U :=
      le_trans (by exact_mod_cast Finset.card_le_card (subset_foldSum_one P₀)) hP
    rw [hδ, div_div, one_div_mul_eq_div, le_div_iff₀ (by positivity), ← hn]
    push_cast
    calc (U:ℝ) ^ (23 * r + 10) * P₀.card * (U ^ 2 * 2)
        ≤ (U:ℝ) ^ (23 * r + 10) * (H ^ 2 * U) * (U ^ 2 * U) := by gcongr; linarith
      _ = (U:ℝ) ^ eN r * H ^ 2 := by unfold eN; ring
      _ ≤ H * H ^ 2 := by gcongr
      _ ≤ H ^ r * H ^ 2 := by
          gcongr
          exact le_self_pow₀ hH1 (by omega)
      _ = _ := by ring
  · have h1 : 1 - δ / 4 ≤ Real.exp (-(δ / 4)) := by
      have := Real.add_one_le_exp (-(δ / 4)); linarith
    have h2 : (1 - δ / 4) ^ (U ^ eN r) ≤ Real.exp (-((U:ℝ) ^ (23 * r + 12) / 4)) := by
      calc _ ≤ Real.exp (-(δ / 4)) ^ (U ^ eN r) := pow_le_pow_left₀ (by linarith) h1 _
        _ = _ := by
          rw [← Real.exp_nat_mul]; congr 1
          rw [hδ]; unfold eN; push_cast; field_simp; ring
    have h3 : Real.exp (-((U:ℝ) ^ (23 * r + 10))) ≤ (1 / 2) ^ (U ^ (23 * r + 10)) := by
      have : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        have := Real.exp_one_gt_d9; linarith
      calc _ = Real.exp (-1) ^ (U ^ (23 * r + 10)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le this _
    refine lt_of_lt_of_le ?_ h3
    calc _ ≤ Real.exp (-((U:ℝ) ^ (23 * r + 12) / 4)) * Real.exp U := by gcongr
      _ = Real.exp (-((U:ℝ) ^ (23 * r + 12) / 4) + U) := by rw [Real.exp_add]
      _ < _ := by
        rw [Real.exp_lt_exp]
        have h4 : (U:ℝ) ≤ (U:ℝ) ^ (23 * r + 10) := le_self_pow₀ hU1 (by omega)
        have h5 : (U:ℝ) ^ (23 * r + 12) = (U:ℝ) ^ (23 * r + 10) * U * U := by ring
        have h6 : (U:ℝ) ^ (23 * r + 10) * 8 * 8 ≤ (U:ℝ) ^ (23 * r + 10) * U * U := by gcongr
        rw [h5]; linarith

/-- A common shift of the holes with all the required first-moment properties. -/
lemma exists_shift (T D P : Finset G) {r U : ℕ} {H : ℝ} (hr : 2 ≤ r) (hU : 8 * (r + 3) ≤ U)
    (hUr : 8 * (r * r) ≤ U) (hH1 : 1 ≤ H) (hn : H ^ (r + 2) = Fintype.card G)
    (hT : (T.card : ℝ) * (U : ℝ) ^ eT r ≤ H ^ 2)
    (hD : ∀ j, 1 ≤ j → j ≤ r + 1 → ((foldSum j D).card : ℝ) ≤ H ^ r * U)
    (hP : ∀ j, 1 ≤ j → j ≤ r + 1 →
      ((foldSum j P).card : ℝ) ≤ H ^ 2 * (U : ℝ) ^ (eN r * (r + 1) + 1)) :
    ∃ z : G, (∀ x ∈ foldSum (r + 1) D, x - z ∉ T) ∧
      (∀ j, 1 ≤ j → j ≤ r + 1 → ∀ x ∈ foldSum j P, x - z ∉ T) ∧
      ∃ F : Finset G, (F.card : ℝ) * (U : ℝ) ^ 40 ≤ H ^ 2 ∧
        ∀ i j, 1 ≤ i → i < r → i + j = r + 1 → ∀ y ∈ foldSum i D, ∀ u ∈ foldSum j P,
          y + u - z ∈ T → y ∈ F := by
  have hUn : 1 ≤ U := by omega
  have hU1 : (1:ℝ) ≤ U := by exact_mod_cast hUn
  have hUp : (0:ℝ) < U := by linarith
  have hHp : 0 < H := by linarith
  set W : ℝ := (U : ℝ) ^ (eN r * (r + 1) + 1) with hW
  have hW1 : 1 ≤ W := one_le_pow₀ hU1
  set S0 := foldSum (r + 1) D ∪ (Finset.Icc 1 (r + 1)).biUnion fun j => foldSum j P with hS0
  set S1 := (Finset.Icc 1 r ×ˢ Finset.Icc 1 r).biUnion fun ij =>
    foldSum ij.1 D ×ˢ foldSum ij.2 P with hS1
  have hn0 : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  -- averages
  have a0 := shift_average S0 (fun x => x) T
  have a1 := shift_average S1 (fun q => q.1 + q.2) T
  have a0' : ∑ z : G, ((S0.filter fun s => s - z ∈ T).card : ℝ) = S0.card * T.card := by
    exact_mod_cast a0
  have a1' : ∑ z : G, ((S1.filter fun q => q.1 + q.2 - z ∈ T).card : ℝ) = S1.card * T.card := by
    exact_mod_cast a1
  have c0 : (S0.card : ℝ) ≤ H ^ r * (W * (r + 2)) := by
    have h1 : (S0.card : ℝ) ≤ (foldSum (r + 1) D).card +
        ∑ j ∈ Finset.Icc 1 (r + 1), ((foldSum j P).card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h2 : ∑ j ∈ Finset.Icc 1 (r + 1), ((foldSum j P).card : ℝ) ≤ (r + 1) * (H ^ r * W) := by
      refine (Finset.sum_le_card_nsmul _ _ (H ^ r * W) fun j hj => ?_).trans ?_
      · obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hj
        refine (hP j h3 h4).trans ?_
        have := pow_le_pow_right₀ hH1 hr
        gcongr
      · rw [nsmul_eq_mul, Nat.card_Icc]; push_cast; simp
    have h3 : H ^ r * (U:ℝ) ≤ H ^ r * W := by
      have : (U:ℝ) ≤ W := le_self_pow₀ hU1 (by omega)
      gcongr
    have h4 := hD (r + 1) (by omega) le_rfl
    calc (S0.card : ℝ) ≤ H ^ r * W + (r + 1) * (H ^ r * W) := by linarith
      _ = _ := by ring
  have c1 : (S1.card : ℝ) ≤ H ^ (r + 2) * (U * W * (r * r)) := by
    have h1 : (S1.card : ℝ) ≤ ∑ ij ∈ Finset.Icc 1 r ×ˢ Finset.Icc 1 r,
        (((foldSum ij.1 D ×ˢ foldSum ij.2 P).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ((Finset.sum_le_card_nsmul _ _ ((H ^ r * U) * (H ^ 2 * W)) fun ij hij => ?_).trans ?_)
    · obtain ⟨h3, h4⟩ := Finset.mem_product.1 hij
      rw [Finset.mem_Icc] at h3 h4
      rw [Finset.card_product]; push_cast
      have := hD ij.1 h3.1 (by omega)
      have := hP ij.2 h4.1 (by omega)
      gcongr
    · rw [nsmul_eq_mul, Finset.card_product, Nat.card_Icc]; push_cast
      exact le_of_eq (by ring)
  -- combined potential
  have hfin : ∑ z : G, (((S0.filter fun s => s - z ∈ T).card : ℝ) +
      ((S1.filter fun q => q.1 + q.2 - z ∈ T).card : ℝ) * ((U:ℝ) ^ 40 / H ^ 2)) < Fintype.card G := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, a0', a1', ← hn]
    have hT' : (T.card : ℝ) ≤ H ^ 2 / (U:ℝ) ^ eT r := by
      rwa [le_div_iff₀ (by positivity)]
    have ht0 : (0:ℝ) ≤ T.card := Nat.cast_nonneg _
    have heT : (U:ℝ) ^ eT r = W * (U:ℝ) ^ 49 := by rw [hW]; unfold eT; ring
    have hr2 : (4:ℝ) * (r + 2) ≤ (U:ℝ) ^ 49 := by
      have h1 : (4:ℝ) * (r + 2) ≤ U := by exact_mod_cast (by omega : 4 * (r + 2) ≤ U)
      exact h1.trans (le_self_pow₀ hU1 (by norm_num))
    have hr3 : (4:ℝ) * (r * r) ≤ (U:ℝ) ^ 8 := by
      have h1 : (4:ℝ) * (r * r) ≤ U := by exact_mod_cast (by omega : 4 * (r * r) ≤ U)
      exact h1.trans (le_self_pow₀ hU1 (by norm_num))
    have b0 : (S0.card : ℝ) * T.card ≤ H ^ (r + 2) / 4 := by
      calc _ ≤ (H ^ r * (W * (r + 2))) * (H ^ 2 / (U:ℝ) ^ eT r) := by gcongr
        _ = H ^ (r + 2) * ((r + 2) / (U:ℝ) ^ 49) := by rw [heT, pow_add]; field_simp
        _ ≤ H ^ (r + 2) * (1 / 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        _ = _ := by ring
    have b1 : (S1.card : ℝ) * T.card * ((U:ℝ) ^ 40 / H ^ 2) ≤ H ^ (r + 2) / 4 := by
      calc _ ≤ (H ^ (r + 2) * (U * W * (r * r))) * (H ^ 2 / (U:ℝ) ^ eT r) * ((U:ℝ) ^ 40 / H ^ 2) := by
              gcongr
        _ = H ^ (r + 2) * ((r * r) / (U:ℝ) ^ 8) := by rw [heT, pow_add]; field_simp
        _ ≤ H ^ (r + 2) * (1 / 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        _ = _ := by ring
    have : 0 < H ^ (r + 2) := by positivity
    linarith
  have hex : ∃ z : G, ((S0.filter fun s => s - z ∈ T).card : ℝ) +
      ((S1.filter fun q => q.1 + q.2 - z ∈ T).card : ℝ) * ((U:ℝ) ^ 40 / H ^ 2) < 1 := by
    by_contra hcon; push Not at hcon
    have := Finset.sum_le_sum fun z (_ : z ∈ (univ : Finset G)) => hcon z
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at this
    linarith
  obtain ⟨z, hz⟩ := hex
  have hpos : 0 ≤ ((S1.filter fun q => q.1 + q.2 - z ∈ T).card : ℝ) * ((U:ℝ) ^ 40 / H ^ 2) := by
    positivity
  have hS0z : ∀ s ∈ S0, s - z ∉ T := by
    have h1 : ((S0.filter fun s => s - z ∈ T).card : ℝ) < 1 := by linarith
    have h2 : (S0.filter fun s => s - z ∈ T).card = 0 := by
      have : (S0.filter fun s => s - z ∈ T).card < 1 := by exact_mod_cast h1
      omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h2
    exact fun s hs => h2 hs
  refine ⟨z, fun x hx => hS0z x (Finset.mem_union_left _ hx), fun j h1 h2 x hx => hS0z x
    (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨h1, h2⟩, hx⟩)),
    (S1.filter fun q => q.1 + q.2 - z ∈ T).image Prod.fst, ?_, ?_⟩
  · have h1 : (((S1.filter fun q => q.1 + q.2 - z ∈ T).image Prod.fst).card : ℝ) ≤
        (S1.filter fun q => q.1 + q.2 - z ∈ T).card := by exact_mod_cast Finset.card_image_le
    have h2 : ((S1.filter fun q => q.1 + q.2 - z ∈ T).card : ℝ) * ((U:ℝ) ^ 40 / H ^ 2) ≤ 1 := by
      have : (0:ℝ) ≤ (S0.filter fun s => s - z ∈ T).card := Nat.cast_nonneg _
      linarith
    rw [mul_div_assoc', div_le_one (by positivity)] at h2
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  · intro i j hi hir hij y hy u hu hT
    refine Finset.mem_image.2 ⟨(y, u), Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨(i, j), ?_, ?_⟩, hT⟩, rfl⟩
    · simp only [Finset.mem_product, Finset.mem_Icc]; omega
    · exact Finset.mem_product.2 ⟨hy, hu⟩

/-- The popular sums used in `construction` lie in the `r`-fold sumset of `D` and are at least
`|D| / U` in number. -/
lemma popular_large (D : Finset G) {r U : ℕ} {H : ℝ} (hr : 2 ≤ r) (hUz : uZero r ≤ U)
    (hUH : (U : ℝ) ^ eN r ≤ H) (hD1 : H ^ r ≤ D.card * U)
    (hD2 : ((foldSum r D).card : ℝ) ≤ H ^ r * U) :
    popular D r ((D.card : ℝ) ^ (r - 1) / (U : ℝ) ^ 3) ⊆ foldSum r D ∧
      (D.card : ℝ) ≤ (popular D r ((D.card : ℝ) ^ (r - 1) / (U : ℝ) ^ 3)).card * U := by
  have hz := hUz
  unfold uZero at hz
  generalize 3 ^ (4 * r + 3) = w3 at hz
  have z1 : 2 * kOne r ≤ U := by omega
  have z7 : 2 * (r ^ r * 2 ^ r) ≤ U := by
    refine le_trans (Nat.mul_le_mul_left _ ?_) z1
    unfold kOne
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hUn : 1 ≤ U := by omega
  have hU1 : (1:ℝ) ≤ U := by exact_mod_cast hUn
  have hUp : (0:ℝ) < U := by linarith
  have hH1 : 1 ≤ H := (one_le_pow₀ hU1).trans hUH
  have hDU : (U:ℝ) ≤ D.card := by
    have : (U:ℝ) * U ≤ D.card * U := by
      calc (U:ℝ) * U = U ^ 2 := by ring
        _ ≤ (U:ℝ) ^ eN r := pow_le_pow_right₀ hU1 (by unfold eN; omega)
        _ ≤ H := hUH
        _ ≤ H ^ r := le_self_pow₀ hH1 (by omega)
        _ ≤ _ := hD1
    exact le_of_mul_le_mul_right this hUp
  have hDU' : U ≤ D.card := by exact_mod_cast hDU
  refine ⟨fun y hy => ?_, popular_card D hr z7 (by omega) hD1 hD2⟩
  have h1 := (Finset.mem_filter.1 hy).2
  have h2 : (0:ℝ) < (D.card : ℝ) ^ (r - 1) / (U : ℝ) ^ 3 := by
    have : (0:ℝ) < D.card := by linarith
    positivity
  have h3 : 0 < (edges D r y).card := by exact_mod_cast h2.trans_le h1
  obtain ⟨E, hE⟩ := Finset.card_pos.1 h3
  exact edges_foldSum hE

/-- The construction lemma. The set `P₀` is required only for the one set of popular sums of `D`,
as in the written lemma. -/
theorem construction (T D : Finset G) {r U : ℕ} {H : ℝ} (hr : 2 ≤ r) (hUz : uZero r ≤ U)
    (hn : H ^ (r + 2) = Fintype.card G) (hUH : (U : ℝ) ^ eN r ≤ H)
    (hnU : (Fintype.card G : ℝ) ≤ Real.exp U)
    (hU : ∀ a, 1 ≤ a → a ≤ r → (∀ x : G, a • x = 0) ∨ ker G a ≤ U)
    (hk : ∀ x : G, (r + 1) • x = 0 → x = 0)
    (hT : (T.card : ℝ) * (U : ℝ) ^ eT r ≤ H ^ 2)
    (hD1 : H ^ r ≤ D.card * U)
    (hD : ∀ j, 1 ≤ j → j ≤ r + 1 → ((foldSum j D).card : ℝ) ≤ H ^ r * U)
    (hload : ∀ x : G, (T.filter fun τ => ∃ u ∈ foldSum r D, ∃ v ∈ foldSum r D, τ = x + u - v).card ≤ U)
    (hP : ∃ P₀ : Finset G,
      (∀ j, 1 ≤ j → j ≤ r + 1 → ((foldSum j P₀).card : ℝ) ≤ H ^ 2 * U) ∧
      (Fintype.card G : ℝ) ≤
        (translates P₀ (popular D r ((D.card : ℝ) ^ (r - 1) / (U : ℝ) ^ 3))).card * (U : ℝ) ^ 2) :
    ∃ A : Finset G, foldSum (r + 1) A = Tᶜ := by
  -- numerical preliminaries
  have hz := hUz
  unfold uZero at hz
  generalize 3 ^ (4 * r + 3) = w3 at hz
  have z1 : 2 * kOne r ≤ U := by omega
  have z5 : 8 * (r + 3) ≤ U := by omega
  have z6 : (4 * r + 2) ^ (2 * r + 1) ≤ U := by omega
  have hrr : 8 * (r * r) ≤ U := by
    refine le_trans ?_ z6
    calc 8 * (r * r) ≤ (4 * r + 2) ^ 2 := by nlinarith
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hUn : 1 ≤ U := by omega
  have hU1 : (1:ℝ) ≤ U := by exact_mod_cast hUn
  have hUp : (0:ℝ) < U := by linarith
  have hH1 : 1 ≤ H := (one_le_pow₀ hU1).trans hUH
  have hHp : 0 < H := by linarith
  -- popular sums and the palette
  set Y := popular D r ((D.card : ℝ) ^ (r - 1) / (U : ℝ) ^ 3) with hY
  obtain ⟨P₀, hP1, hP2⟩ := hP
  obtain ⟨X, hX1, hX2⟩ := exists_palette P₀ Y hr (by omega) hn hUH hnU (hP1 1 le_rfl (by omega)) hP2
  set P := translates X P₀ with hPdef
  have hPj : ∀ j, 1 ≤ j → j ≤ r + 1 →
      ((foldSum j P).card : ℝ) ≤ H ^ 2 * (U : ℝ) ^ (eN r * (r + 1) + 1) := by
    intro j h1 h2
    have h3 : ((foldSum j P).card : ℝ) ≤ (X.card : ℝ) ^ j * (foldSum j P₀).card := by
      exact_mod_cast foldSum_translates_card X P₀ j
    have h4 : (X.card : ℝ) ≤ (U:ℝ) ^ eN r := by exact_mod_cast hX1
    calc _ ≤ _ := h3
      _ ≤ ((U:ℝ) ^ eN r) ^ j * (H ^ 2 * U) := by
          have := hP1 j h1 h2
          gcongr
      _ ≤ ((U:ℝ) ^ eN r) ^ (r + 1) * (H ^ 2 * U) := by
          have := pow_le_pow_right₀ (one_le_pow₀ (n := eN r) hU1) h2
          gcongr
      _ = _ := by rw [← pow_mul, pow_succ (U:ℝ) (eN r * (r + 1))]; ring
  obtain ⟨z, hz1, hz2, F, hF1, hF2⟩ := exists_shift T D P hr z5 hrr hH1 hn hT hD hPj
  -- the lists attached to a point `g`
  set M := U ^ (23 * r + 7) with hM
  set Z : G → Finset G := fun g => univ.filter fun τ =>
    τ - z ∈ T ∧ ∃ u ∈ foldSum r D, ∃ v ∈ foldSum r D, τ = g + u - v with hZ
  have hZc : ∀ g, (Z g).card ≤ U := by
    intro g
    refine le_trans (Finset.card_le_card_of_injOn (fun τ => τ - z) ?_ ?_) (hload (g - z))
    · intro τ hτ
      obtain ⟨h1, u, hu, v, hv, h2⟩ := (Finset.mem_filter.1 hτ).2
      exact Finset.mem_filter.2 ⟨h1, u, hu, v, hv, by dsimp only; rw [h2]; abel⟩
    · intro a _ b _ h; simpa using h
  set Λ : G → G → Finset G := fun g y => (Z g).image fun τ => τ - g + y with hΛ
  have hlist : ∀ g, ∃ Yg : Finset G, Yg ⊆ Y ∧ (∀ y ∈ Yg, g - y ∈ P) ∧ Yg.card = M ∧
      ∀ y ∈ Yg, ∀ y' ∈ Yg, y ≠ y' → Disjoint (Λ g y) (Λ g y') := by
    intro g
    set S := (served Y P g).image fun c => g - c with hS
    have hSc : U ^ (23 * r + 10) ≤ S.card := by
      rw [hS, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; exact hX2 g
    obtain ⟨S', h1, h2, h3⟩ := greedy (fun y y' => y = y' ∨ ¬ Disjoint (Λ g y) (Λ g y'))
      (fun a b h => by rw [disjoint_comm, eq_comm]; exact h) (fun a => Or.inl rfl) (U ^ 3) M S
      (by
        intro y _
        have hsub : (S.filter fun y' => y = y' ∨ ¬ Disjoint (Λ g y) (Λ g y')) ⊆
            insert y ((Z g ×ˢ Z g).image fun q => q.1 + y - q.2) := by
          intro y' hy'
          rcases (Finset.mem_filter.1 hy').2 with h | h
          · exact h ▸ Finset.mem_insert_self _ _
          · obtain ⟨a, ha, hb⟩ := Finset.not_disjoint_iff.1 h
            obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨τ', hτ', he⟩ := Finset.mem_image.1 hb
            refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(τ, τ'),
              Finset.mem_product.2 ⟨hτ, hτ'⟩, ?_⟩)
            dsimp only at he ⊢
            have : y' = (τ' - g + y') - τ' + g := by abel
            rw [this, he]; abel
        have h6 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have h4 : ((Z g ×ˢ Z g).image fun q => q.1 + y - q.2).card ≤ U * U := by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_product]; exact Nat.mul_le_mul (hZc g) (hZc g)
        have h5 : U * U + 1 ≤ U ^ 3 := by
          have : U ^ 3 = U * U * U := by ring
          rw [this]; nlinarith
        convert h6.trans ((Nat.add_le_add_right h4 1).trans h5)) (Nat.one_le_pow _ _ hUn) (by
        refine le_trans (le_of_eq ?_) hSc; rw [hM]; ring)
    refine ⟨S', fun y hy => ?_, fun y hy => ?_, h2, fun y hy y' hy' hne => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (h1 hy)
      exact (Finset.mem_filter.1 hc).2
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (h1 hy)
      rw [sub_sub_cancel]; exact (Finset.mem_filter.1 hc).1
    · have := h3 y hy y' hy' hne
      push Not at this; exact this.2
  choose Yg hYg1 hYg2 hYg3 hYg4 using hlist
  -- the sample
  have hsamp : ∀ g, g - z ∉ T → 0 ≤ theta r H U ∧ theta r H U ≤ 1 ∧
      pr (theta r H U) (fun B => ∀ y ∈ Yg g, ∀ E ∈ edges D r y, E ⊆ B → Spoiled D r (Λ g) F B E)
        < 1 / (Fintype.card G : ℝ) := by
    intro g hg
    refine sampling_num D (Yg g) F (Λ g) hr hUz hn ?_ hnU hU (hYg4 g) ?_ ?_ (hYg3 g) hD1 ?_ hF1 ?_
    · exact (pow_le_pow_right₀ hU1 (by unfold eN; omega)).trans hUH
    · intro y _ hy
      obtain ⟨τ, hτ, he⟩ := Finset.mem_image.1 hy
      have : τ = g := by
        have h1 : τ - g = 0 := by simpa using he
        exact sub_eq_zero.1 h1
      exact hg (this ▸ (Finset.mem_filter.1 hτ).2.1)
    · exact fun y _ => Finset.card_image_le.trans (hZc g)
    · exact le_trans (by exact_mod_cast Finset.card_le_card (subset_foldSum_one D))
        (hD 1 le_rfl (by omega))
    · exact fun y hy => (Finset.mem_filter.1 (hYg1 g hy)).2
  have hB : ∃ B : Finset G, ∀ g, g - z ∉ T → ∃ y ∈ Yg g, ∃ E ∈ edges D r y, E ⊆ B ∧
      ¬ Spoiled D r (Λ g) F B E := by
    by_cases hne : ∃ g, g - z ∉ T
    swap
    · push Not at hne; exact ⟨∅, fun g hg => absurd (hne g) hg⟩
    obtain ⟨g₀, hg₀⟩ := hne
    obtain ⟨hθ0, hθ1, _⟩ := hsamp g₀ hg₀
    have h1 := pr_union hθ0 hθ1 (univ.filter fun g => g - z ∉ T)
      (A := fun B => ∃ g, g - z ∉ T ∧
        ∀ y ∈ Yg g, ∀ E ∈ edges D r y, E ⊆ B → Spoiled D r (Λ g) F B E)
      (fun g B => ∀ y ∈ Yg g, ∀ E ∈ edges D r y, E ⊆ B → Spoiled D r (Λ g) F B E)
      (fun B ⟨g, hg, h⟩ => ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩, h⟩)
    have hn0 : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have h2 : ∑ g ∈ univ.filter (fun g => g - z ∉ T), pr (theta r H U)
        (fun B => ∀ y ∈ Yg g, ∀ E ∈ edges D r y, E ⊆ B → Spoiled D r (Λ g) F B E) < 1 := by
      refine lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty
        ⟨g₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg₀⟩⟩
        fun g hg => (hsamp g (Finset.mem_filter.1 hg).2).2.2) ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one hn0]
      exact_mod_cast Finset.card_filter_le _ _
    obtain ⟨B, hB⟩ := exists_of_pr_lt_one (h1.trans_lt h2)
    refine ⟨B, fun g hg => ?_⟩
    push Not at hB
    exact hB g hg
  obtain ⟨B, hB⟩ := hB
  -- deletions and the restricted palette
  set B' := (B ∩ D).filter fun v => ¬ ∃ m : G → ℕ, supp m ⊆ B ∩ D ∧ ∑ v, m v < r ∧
    ∑ v, m v • v ∈ F ∧ ¬ ∀ x : G, m v • x = 0 with hB'
  set C := P.filter fun c => ∀ m : G → ℕ, supp m ⊆ B ∩ D → ∑ v, m v = r →
    ∑ v, m v • v + c - z ∉ T with hC
  have hB'D : B' ⊆ D := (Finset.filter_subset _ _).trans Finset.inter_subset_right
  set A := B' ∪ C with hA
  have hmain : ∀ x, x ∈ foldSum (r + 1) A ↔ x - z ∉ T := by
    intro g
    constructor
    · intro hg hgT
      obtain ⟨a, ha, rfl⟩ := mem_foldSum.1 hg
      set I := univ.filter fun i => a i ∈ B' with hI
      have hIc : ∀ i ∈ Iᶜ, a i ∈ C := by
        intro i hi
        have h1 : a i ∉ B' := by simpa [hI] using hi
        exact (Finset.mem_union.1 (ha i)).resolve_left h1
      have hIm : ∀ i ∈ I, a i ∈ B' := fun i hi => (Finset.mem_filter.1 hi).2
      have hcard : I.card + Iᶜ.card = r + 1 := by rw [Finset.card_add_card_compl]; simp
      have hsum := Finset.sum_add_sum_compl I a
      have hu : ∑ i ∈ Iᶜ, a i ∈ foldSum Iᶜ.card P :=
        foldSum_of_finset _ P a fun i hi => (Finset.mem_filter.1 (hIc i hi)).1
      have hs : ∑ i ∈ I, a i ∈ foldSum I.card D :=
        foldSum_of_finset _ D a fun i hi => hB'D (hIm i hi)
      rcases Nat.eq_zero_or_pos I.card with h0 | h0
      · rw [Finset.card_eq_zero] at h0
        rw [h0, Finset.sum_empty, zero_add, ← h0] at hsum
        rw [← hsum] at hgT
        exact hz2 _ (by rw [h0] at hcard ⊢; simp at hcard ⊢) (by omega) _ hu hgT
      obtain ⟨m, hm1, hm2, hm3⟩ := mult_props I a (B ∩ D)
        (fun i hi => (Finset.mem_filter.1 (hIm i hi)).1)
      by_cases h1 : I.card = r + 1
      · have h2 : Iᶜ = ∅ := by rw [← Finset.card_eq_zero]; omega
        rw [h2, Finset.sum_empty, add_zero] at hsum
        rw [← hsum] at hgT
        rw [h1] at hs
        exact hz1 _ hs hgT
      by_cases h2 : I.card = r
      · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (by omega : Iᶜ.card = 1)
        have h3 := hIc j (by rw [hj]; simp)
        rw [hj, Finset.sum_singleton, ← hm3] at hsum
        rw [← hsum] at hgT
        exact (Finset.mem_filter.1 h3).2 m hm1 (hm2.trans h2) hgT
      · rw [← hsum] at hgT
        have h3 := hF2 I.card Iᶜ.card h0 (by omega) hcard _ hs _ hu hgT
        obtain ⟨m, hm1, hm2, hm3⟩ := mult_props I a B' hIm
        have h4 : ∀ v, m v • v = 0 := by
          intro v
          by_cases hv : v ∈ supp m
          · have h5 := (Finset.mem_filter.1 (hm1 hv)).2
            by_contra h6
            exact h5 ⟨m, hm1.trans (Finset.filter_subset _ _), by omega, hm3 ▸ h3,
              fun h7 => h6 (h7 v)⟩
          · have : m v = 0 := by simpa [mem_supp] using hv
            rw [this, zero_smul]
        have h5 : ∑ i ∈ I, a i = 0 := by rw [← hm3]; exact Finset.sum_eq_zero fun v _ => h4 v
        rw [h5, zero_add] at hgT
        exact hz2 _ (by omega) (by omega) _ hu hgT
    · intro hg
      obtain ⟨y, hy, E, hE, hEB, hsp⟩ := hB g hg
      obtain ⟨⟨hE1, hE2⟩, hE3⟩ := mem_edges.1 hE
      unfold Spoiled at hsp
      push Not at hsp
      obtain ⟨hsp1, hsp2⟩ := hsp
      have hEA : E ⊆ A := by
        intro v hv
        refine Finset.mem_union_left _ (Finset.mem_filter.2
          ⟨Finset.mem_inter.2 ⟨hEB hv, hE1 hv⟩, ?_⟩)
        rintro ⟨m, h1, h2, h3, h4⟩
        exact h4 (hsp2 m h1 h2 h3 v hv)
      have hcC : g - y ∈ C := by
        refine Finset.mem_filter.2 ⟨hYg2 g y hy, fun m h1 h2 h3 => hsp1 m h1 h2 ?_⟩
        rw [hE3]
        refine Finset.mem_image.2 ⟨∑ v, m v • v + (g - y), Finset.mem_filter.2
          ⟨Finset.mem_univ _, h3, _, foldSum_of_mult D m h2 (h1.trans Finset.inter_subset_right),
            y, edges_foldSum hE, by abel⟩, by abel⟩
      have h1 := foldSum_of_finset E A (fun x => x) fun x hx => hEA hx
      rw [hE2, hE3] at h1
      have h2 := foldSum_add h1 (subset_foldSum_one A (Finset.mem_union_right _ hcC))
      rwa [add_sub_cancel] at h2
  -- undo the shift
  have hinj : Function.Injective fun x : G => (r + 1) • x := by
    intro a b h
    dsimp only at h
    exact sub_eq_zero.1 (hk (a - b) (by rw [smul_sub, h, sub_self]))
  obtain ⟨w, hw⟩ := (Finite.injective_iff_surjective.1 hinj) z
  dsimp only at hw
  refine ⟨A.image fun x => x - w, ?_⟩
  ext x
  rw [Finset.mem_compl]
  have hx := hmain (x + z)
  rw [add_sub_cancel_right] at hx
  rw [← hx]
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_foldSum.1 h
    refine mem_foldSum.2 ⟨fun i => a i + w, fun i => ?_, ?_⟩
    · obtain ⟨b, hb, he⟩ := Finset.mem_image.1 (ha i)
      dsimp only at he ⊢
      rw [← he, sub_add_cancel]; exact hb
    · rw [Finset.sum_add_distrib]; simp [hw]
  · intro h
    obtain ⟨a, ha, he⟩ := mem_foldSum.1 h
    refine mem_foldSum.2 ⟨fun i => a i - w, fun i => Finset.mem_image.2 ⟨_, ha i, rfl⟩, ?_⟩
    rw [Finset.sum_sub_distrib, he]; simp [hw]

end

end ChaeLeeThreefoldSumsets
