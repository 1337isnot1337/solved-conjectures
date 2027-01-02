import Conjectures.ErdosPurdyTriangleShapes.Maxima

/-!
# The equilateral equality cases

On every circle of an optimal equilateral configuration the angles form full squares and at most
one run of consecutive vertices of a further square.  For similar triangles as many squares as
possible are joined to regular twelve-gons, and two squares left over are completed by the run.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace Real

set_option linter.unusedSectionVars false

section Group

variable {G : Type*} [AddCommGroup G]

/-- Outside the full squares there is at most one run of fewer than four points. -/
def OneRun (q : G) (F : Finset G) : Prop :=
  ∃ x : G, ∃ u ≤ 3, F \ squares q F = (range u).image fun i => x + i • q

lemma square_add {q : G} (h4 : 4 • q = 0) {F : Finset G} {y : G} (hy : y ∈ squares q F) :
    y + q ∈ squares q F := by
  obtain ⟨a0, a1, a2, a3⟩ := mem_filter.1 hy
  refine mem_filter.2 ⟨a1, a2, a3, ?_⟩
  have : y + q + q + q + q = y + 4 • q := by abel
  rwa [this, h4, add_zero]

lemma square_sub {q : G} (h4 : 4 • q = 0) {F : Finset G} {y : G} (hy : y + q ∈ squares q F) :
    y ∈ squares q F := by
  have := square_add h4 (square_add h4 (square_add h4 hy))
  rwa [show y + q + q + q + q = y + 4 • q by abel, h4, add_zero] at this

/-- The largest number of quarter-turn pairs means full squares and at most one run. -/
theorem sh_eq_iff {q : G} (h4 : 4 • q = 0) (h2 : 2 • q ≠ 0) (F : Finset G) :
    sh q F = orthogonalPairs #F ↔ OneRun q F := by
  have hsum := sh_add_defect q F
  have hAF : squares q F ⊆ F := filter_subset _ _
  have hcard := card_sdiff_add_card_eq_card hAF
  have hdvd : 4 ∣ #(squares q F) := by
    have := dvd_of_translate (θ := q) (by rw [addOrderOf_four h4 h2]; norm_num)
      fun y hy => square_add h4 (F := F) hy
    rwa [addOrderOf_four h4 h2] at this
  have hinj : ∀ x : G, Set.InjOn (fun i : ℕ => x + i • q) (range 4) := by
    intro x i hi j hj hij
    have hij : i • q = j • q := add_left_cancel hij
    have := nsmul_inj_mod.1 hij
    have hi := mem_range.1 (mem_coe.1 hi)
    have hj := mem_range.1 (mem_coe.1 hj)
    rwa [addOrderOf_four h4 h2, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  constructor
  · intro h
    have hd : defect q F ≤ 1 := by unfold orthogonalPairs at h; split_ifs at h <;> omega
    by_cases hB : (F \ squares q F).Nonempty
    swap
    · exact ⟨0, 0, by norm_num, by rw [not_nonempty_iff_eq_empty.1 hB]; rfl⟩
    have step : ∀ b ∈ F \ squares q F, b + q ∈ F → b + q ∈ F \ squares q F := fun b hb hb' =>
      mem_sdiff.2 ⟨hb', fun hs => (mem_sdiff.1 hb).2 (square_sub h4 hs)⟩
    have last : ∀ b ∈ F \ squares q F, b + q ∉ F ∨ b + q + q ∉ F ∨ b + q + q + q ∉ F := by
      intro b hb
      by_contra hno
      push Not at hno
      obtain ⟨h5, h6⟩ := mem_sdiff.1 hb
      exact h6 (mem_filter.2 ⟨h5, hno⟩)
    obtain ⟨e, he, he'⟩ : ∃ e ∈ F \ squares q F, e + q ∉ F := by
      obtain ⟨b, hb⟩ := hB
      by_cases h5 : b + q ∈ F
      · have b1 := step b hb h5
        by_cases h6 : b + q + q ∈ F
        · have b2 := step _ b1 h6
          refine ⟨_, b2, ?_⟩
          rcases last b hb with h | h | h
          · exact absurd h5 h
          · exact absurd h6 h
          · exact h
        · exact ⟨_, b1, h6⟩
      · exact ⟨b, hb, h5⟩
    have uniq : ∀ x ∈ F, x + q ∉ F → x = e := fun x hx hx' =>
      card_le_one.1 hd x (mem_filter.2 ⟨hx, hx'⟩) e
        (mem_filter.2 ⟨(mem_sdiff.1 he).1, he'⟩)
    have loc : ∀ b ∈ F \ squares q F, b = e ∨ b + q = e ∨ b + q + q = e := by
      intro b hb
      by_cases h5 : b + q ∈ F
      · by_cases h6 : b + q + q ∈ F
        · refine Or.inr (Or.inr (uniq _ h6 ?_))
          rcases last b hb with h | h | h
          · exact absurd h5 h
          · exact absurd h6 h
          · exact h
        · exact Or.inr (Or.inl (uniq _ h5 h6))
      · exact Or.inl (uniq _ (mem_sdiff.1 hb).1 h5)
    by_cases c2 : e - q - q ∈ F \ squares q F
    · have c1 : e - q ∈ F \ squares q F := by
        have hm : e - q - q + q ∈ F := by
          by_contra hno
          have := uniq _ (mem_sdiff.1 c2).1 hno
          refine h2 ?_
          have h7 : e - q - q = e - 2 • q := by abel
          rw [h7] at this; exact sub_eq_self.1 this
        have := step _ c2 hm
        rwa [sub_add_cancel] at this
      refine ⟨e - q - q, 3, le_rfl, ?_⟩
      ext b
      rw [mem_image]
      constructor
      · intro hb
        rcases loc b hb with h | h | h
        · exact ⟨2, by simp, by rw [h]; abel⟩
        · exact ⟨1, by simp, by rw [← h]; abel⟩
        · exact ⟨0, by simp, by rw [← h]; simp⟩
      · rintro ⟨i, hi, rfl⟩
        have hi := mem_range.1 hi
        interval_cases i
        · simpa using c2
        · rw [one_nsmul, sub_add_cancel]; exact c1
        · rw [show e - q - q + 2 • q = e by abel]; exact he
    · by_cases c1 : e - q ∈ F \ squares q F
      · refine ⟨e - q, 2, by norm_num, ?_⟩
        ext b
        rw [mem_image]
        constructor
        · intro hb
          rcases loc b hb with h | h | h
          · exact ⟨1, by simp, by rw [h]; abel⟩
          · exact ⟨0, by simp, by rw [← h]; simp⟩
          · exact absurd (by rw [← h, add_sub_cancel_right, add_sub_cancel_right]; exact hb) c2
        · rintro ⟨i, hi, rfl⟩
          have hi := mem_range.1 hi
          interval_cases i
          · simpa using c1
          · rw [one_nsmul, sub_add_cancel]; exact he
      · refine ⟨e, 1, by norm_num, ?_⟩
        ext b
        rw [mem_image]
        constructor
        · intro hb
          rcases loc b hb with h | h | h
          · exact ⟨0, by simp, by rw [h]; simp⟩
          · exact absurd (by rw [← h, add_sub_cancel_right]; exact hb) c1
          · exact absurd (by rw [← h, add_sub_cancel_right, add_sub_cancel_right]; exact hb) c2
        · rintro ⟨i, hi, rfl⟩
          have hi := mem_range.1 hi
          interval_cases i
          simpa using he
  · rintro ⟨x, u, hu, hB⟩
    have hBu : #(F \ squares q F) = u := by
      rw [hB, card_image_of_injOn ((hinj x).mono fun i hi => ?_), card_range]
      have := mem_range.1 (mem_coe.1 hi)
      exact mem_coe.2 (mem_range.2 (by omega))
    have hd : defect q F ≤ 1 := by
      refine card_le_one.2 ?_
      have key : ∀ y ∈ {y ∈ F | y + q ∉ F}, y = x + (u - 1) • q := by
        intro y hy
        obtain ⟨h5, h6⟩ := mem_filter.1 hy
        have h7 : y ∈ F \ squares q F :=
          mem_sdiff.2 ⟨h5, fun hs => h6 (hAF (square_add h4 hs))⟩
        rw [hB] at h7
        obtain ⟨i, hi, rfl⟩ := mem_image.1 h7
        have hi := mem_range.1 hi
        by_cases h8 : i + 1 < u
        · refine absurd ?_ h6
          have : x + (i + 1) • q ∈ F \ squares q F := by
            rw [hB]; exact mem_image.2 ⟨i + 1, mem_range.2 h8, rfl⟩
          rw [succ_nsmul, ← add_assoc] at this
          exact (mem_sdiff.1 this).1
        · rw [show i = u - 1 by omega]
      intro a ha b hb
      rw [key a ha, key b hb]
    have h0 : 4 ∣ #F → defect q F = 0 := by
      intro h5
      have : u = 0 := by omega
      rw [this, range_zero, image_empty, sdiff_eq_empty_iff_subset] at hB
      exact card_eq_zero.2 (filter_eq_empty_iff.2 fun y hy h6 => h6 (hAF (square_add h4 (hB hy))))
    have h1 := sh_le_orthogonalPairs h4 h2 F
    unfold orthogonalPairs at h1 ⊢
    split_ifs at h1 ⊢ with h5
    · have := h0 h5; omega
    · omega

/-- The largest number of inscribed equilateral triangles means the largest number of full
twelve-point orbits, with the partial square joined to two remaining full squares. -/
theorem ctr_eq_iff {q w : G} (h4 : 4 • q = 0) (h2 : 2 • q ≠ 0) (h3 : 3 • w = 0) (hw : w ≠ 0)
    (F : Finset G) (h : sh q F = orthogonalPairs #F) : ctr w F = 3 * internalEquilaterals #F ↔
      #(twelves q w F) = 12 * (#(squares q F) / 12) ∧ (#(squares q F) % 12 = 8 →
        ∀ x ∈ F \ squares q F, x + w ∈ F ∧ x - w ∈ F) := by
  have hle := ctr_le_of_sh h4 h2 h3 hw F h
  have hVA : #(twelves q w F) ≤ #(squares q F) := card_filter_le _ _
  have hAF : squares q F ⊆ F := filter_subset _ _
  set T := {x ∈ F | x + w ∈ F ∧ x - w ∈ F} with hT
  have hBT := card_le_card (inter_subset_left (s₁ := F \ squares q F) (s₂ := T))
  obtain ⟨a1, a2, a3, b1, b2, a4, a5, a6⟩ := rows h4 h2 h3 hw F h
  change ctr w F ≤ #(twelves q w F) + 3 * #(F \ squares q F ∩ T) at a5
  change #(F \ squares q F ∩ T) = 0 ∨ #(twelves q w F) + 8 ≤ #(squares q F) at a6
  constructor
  · intro he
    unfold internalEquilaterals at he
    refine ⟨by omega, fun h8 => ?_⟩
    have h5 : F \ squares q F ∩ T = F \ squares q F :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    intro x hx
    rw [← h5] at hx
    exact (mem_filter.1 (mem_inter.1 hx).2).2
  · rintro ⟨c1, c2⟩
    refine le_antisymm hle ?_
    have hVT : twelves q w F ⊆ T := fun x hx => by
      obtain ⟨d0, d1, d2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hAF d0, hAF d1, hAF d2⟩
    by_cases h8 : #(squares q F) % 12 = 8
    · have c2 := c2 h8
      set B := F \ squares q F with hB
      have h3' : ∀ y : G, y + w + w = y - w := fun y => by
        rw [← sub_eq_zero, show y + w + w - (y - w) = 3 • w by abel, h3]
      have h3'' : ∀ y : G, y - w - w = y + w := fun y => by
        rw [← sub_eq_zero, show y - w - w - (y + w) = -(3 • w) by abel, h3, neg_zero]
      have up : ∀ x ∈ B, x + w ∈ T ∧ x - w ∈ T := fun x hx => by
        have hx0 := (mem_sdiff.1 hx).1
        obtain ⟨d1, d2⟩ := c2 x hx
        exact ⟨mem_filter.2 ⟨d1, by rw [h3']; exact d2, by rw [add_sub_cancel_right]; exact hx0⟩,
          mem_filter.2 ⟨d2, by rw [sub_add_cancel]; exact hx0, by rw [h3'']; exact d1⟩⟩
      have hsub : (twelves q w F ∪ B) ∪ (B.image (· + w) ∪ B.image (· - w)) ⊆ T := by
        refine union_subset (union_subset hVT fun x hx => ?_) (union_subset ?_ ?_)
        · exact mem_filter.2 ⟨(mem_sdiff.1 hx).1, c2 x hx⟩
        · exact image_subset_iff.2 fun x hx => (up x hx).1
        · exact image_subset_iff.2 fun x hx => (up x hx).2
      have e1 : Disjoint (twelves q w F) B := Finset.disjoint_left.2 fun x hx hx' =>
        (mem_sdiff.1 hx').2 (mem_filter.1 hx).1
      have e2 : Disjoint (B.image (· + w)) (B.image (· - w)) := by
        rw [Finset.disjoint_left]
        intro y hy hy'
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        obtain ⟨x', hx', hxx⟩ := mem_image.1 hy'
        have hxx : x' - w = x + w := hxx
        have h5 := b1 x hx x' hx'
        have h6 : x' - x = w + w := by
          rw [show x' - x = x' - w - x + w by abel, hxx]; abel
        rw [h6, show 4 • (w + w) = 3 • w + 3 • w + (w + w) by abel, h3, zero_add, zero_add] at h5
        refine hw ?_
        rw [show 3 • w = w + w + w by abel, h5, zero_add] at h3; exact h3
      have e3 : Disjoint (twelves q w F ∪ B) (B.image (· + w) ∪ B.image (· - w)) := by
        rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro y hy hy' <;>
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hy'
        · have := (mem_filter.1 hy).2.2
          rw [add_sub_cancel_right] at this; exact (mem_sdiff.1 hx).2 this
        · have := (mem_filter.1 hy).2.1
          rw [sub_add_cancel] at this; exact (mem_sdiff.1 hx).2 this
        · exact (b2 x hx).1 hy
        · exact (b2 x hx).2 hy
      have h9 := card_le_card hsub
      rw [card_union_of_disjoint e3, card_union_of_disjoint e1, card_union_of_disjoint e2,
        card_image_of_injective _ (add_left_injective w),
        card_image_of_injective _ sub_left_injective] at h9
      change _ ≤ #T
      unfold internalEquilaterals
      omega
    · have h9 := card_le_card hVT
      change _ ≤ #T
      unfold internalEquilaterals
      omega

end Group

/-! ### Equality for point sets -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {τ : Target} {r : ℕ}

/-- The balanced sizes are, up to order, the only best ones. -/
theorem scores_eq (hr : 3 ≤ r) {n : ℕ} (hn : max 10000 (100 * r) ≤ n) {u : Fin r → ℕ}
    (hu : ∑ i, u i = n) :
    (rigidScore n u = rigidScore n (balanced r n) ↔ ∃ e : Equiv.Perm (Fin r), u = balanced r n ∘ e) ∧
    (regularScore n u = regularScore n (balanced r n) ↔
      ∃ e : Equiv.Perm (Fin r), u = balanced r n ∘ e) := by
  have b0 : Best 0 n (balanced r n) := (best_iff (by norm_num) hr hn).2 ⟨Equiv.refl _, rfl⟩
  have b1 : Best 1 n (balanced r n) := (best_iff (by norm_num) hr hn).2 ⟨Equiv.refl _, rfl⟩
  have e1 := six_rigid hu
  have e2 := six_rigid b0.1
  have e3 := six_regular hu
  have e4 := six_regular b1.1
  constructor
  · rw [← best_iff (t := 0) (by norm_num) hr hn]
    constructor
    · intro h
      refine ⟨hu, fun v hv => (b0.2 v hv).trans ?_⟩
      rw [h] at e1; omega
    · intro h
      have h1 := b0.2 u hu
      have h2 := h.2 _ b0.1
      omega
  · rw [← best_iff (t := 1) (by norm_num) hr hn]
    constructor
    · intro h
      refine ⟨hu, fun v hv => (b1.2 v hv).trans ?_⟩
      rw [h] at e3; omega
    · intro h
      have h1 := b1.2 u hu
      have h2 := h.2 _ b1.1
      omega

/-- Equality on one circle. -/
lemma circle_eq {F : Finset Real.Angle} {c : ℕ} (hc : 4 ≤ c)
    (h : 3 * (sh qt F * c) + ctr tt F = 3 * (orthogonalPairs #F * c) + 3 * internalEquilaterals #F) :
    sh qt F = orthogonalPairs #F ∧ ctr tt F = 3 * internalEquilaterals #F := by
  have h1 : sh qt F = orthogonalPairs #F := by
    by_contra hne
    have h1 : (sh qt F + 1) * c ≤ orthogonalPairs #F * c :=
      Nat.mul_le_mul_right _ (lt_of_le_of_ne (sh_qt_le F) hne)
    have h2 := ctr_le tt F
    have h3 : #F ≤ 3 * internalEquilaterals #F + 11 := by unfold internalEquilaterals; omega
    rw [add_mul, one_mul] at h1
    omega
  exact ⟨h1, by rw [h1] at h; omega⟩

/-- Extremal sets for an equilateral target lie on orthogonal circles of one radius. -/
lemma equi_structure (hr : 3 ≤ r) (hE : Module.finrank ℝ E = 2 * r) :
    ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.Ext S → High r τ S → τ.Equi →
      ∃ ω, OnCircles r S ω ∧ (τ.L = {1} → τ.a ^ 2 = 2 * ω ^ 2) := by
  rcases hr.eq_or_lt with h | h
  · subst h
    obtain ⟨N, hN⟩ := structure_three (E := E) hE
    refine ⟨N, fun τ S h1 h2 h3 he => ?_⟩
    rcases hN τ S h1 h2 h3 with h | h
    · exact h.2
    · exact absurd he h.1
  · obtain ⟨N, hN⟩ := structure_four (E := E) h hE
    exact ⟨N, fun τ S h1 h2 h3 _ => (hN τ S h1 h2 h3).2⟩

/-- All optimal sets for congruent equilateral triangles. -/
theorem rigid_equality (hr : 3 ≤ r) (hE : Module.finrank ℝ E = 2 * r) :
    ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.L = {1} → τ.Equi →
      (τ.N S = rigidScore #S (balanced r #S) ↔
        ∃ (P : Fin r → Submodule ℝ E) (φ : Fin r → ℂ →ₗᵢ[ℝ] E) (o : E) (ω : ℝ)
          (F : Fin r → Finset Real.Angle), Circles P φ (fun _ => ω) ∧
          S = conf φ o (fun _ => ω) F ∧ τ.a ^ 2 = 2 * ω ^ 2 ∧
          (∃ e : Equiv.Perm (Fin r), (fun i => #(F i)) = balanced r #S ∘ e) ∧
          ∀ i, OneRun qt (F i)) := by
  obtain ⟨N1, h1⟩ := congruence_upper (E := E) hr hE
  obtain ⟨N2, h2⟩ := equi_structure (E := E) hr hE
  refine ⟨max (max N1 N2) (max 10000 (100 * r)), fun τ S hS hL he => ?_⟩
  have hS1 := le_of_max_le_left (le_of_max_le_left hS)
  have hS2 := le_of_max_le_right (le_of_max_le_left hS)
  have hS3 := le_of_max_le_right hS
  constructor
  · intro hv
    have hext : τ.Ext S := fun S' hS' => by
      rw [hv, ← hS']; exact (h1 τ S' (hS' ▸ hS1) hL).1
    have hhigh : High r τ S := fun u hu => by rw [hv]; exact (scores_le hr hS3 hu).1
    obtain ⟨ω, ⟨P, φ, o, F, hc, hSF, h4⟩, hω⟩ := h2 τ S hS2 hext hhigh he
    have hω := hω hL
    have hsum : ∑ i, #(F i) = #S := by rw [hSF, hc.card_conf]
    have e1 := N_rigid (o := o) hc hL he hω F hsum
    rw [← hSF, hv] at e1
    have e2 := (scores_le hr hS3 hsum).1
    have e3 : ∀ i ∈ univ, sh qt (F i) * (#S - #(F i)) ≤ orthogonalPairs #(F i) * (#S - #(F i)) :=
      fun i _ => Nat.mul_le_mul_right _ (sh_qt_le _)
    have e4 := sum_le_sum e3
    have e5 : rigidScore #S (fun i => #(F i)) = rigidScore #S (balanced r #S) := by
      refine le_antisymm e2 ?_
      rw [e1]; exact Nat.add_le_add_left e4 _
    refine ⟨P, φ, o, ω, F, hc, hSF, hω, (scores_eq hr hS3 hsum).1.1 e5, fun i => ?_⟩
    have e6 : ∑ i, sh qt (F i) * (#S - #(F i)) =
        ∑ i, orthogonalPairs #(F i) * (#S - #(F i)) := by
      rw [e1] at e5
      unfold rigidScore at e5
      exact (Nat.add_left_cancel e5).symm
    have e7 := (sum_eq_sum_iff_of_le e3).1 e6 i (mem_univ i)
    exact (sh_eq_iff four_qt two_qt_ne _).1
      (Nat.eq_of_mul_eq_mul_right (by have := h4 i; omega) e7)
  · rintro ⟨P, φ, o, ω, F, hc, hSF, hω, he', hF⟩
    have hsum : ∑ i, #(F i) = #S := by rw [hSF, hc.card_conf]
    have e1 := N_rigid (o := o) hc hL he hω F hsum
    rw [← hSF] at e1
    rw [← (scores_eq hr hS3 hsum).1.2 he', e1]
    unfold rigidScore
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [(sh_eq_iff four_qt two_qt_ne _).2 (hF i)]

/-- All optimal sets for similar equilateral triangles. -/
theorem regular_equality (hr : 3 ≤ r) (hE : Module.finrank ℝ E = 2 * r) :
    ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.L = Set.Ioi 0 → τ.Equi →
      (τ.N S = regularScore #S (balanced r #S) ↔
        ∃ (P : Fin r → Submodule ℝ E) (φ : Fin r → ℂ →ₗᵢ[ℝ] E) (o : E) (ω : ℝ)
          (F : Fin r → Finset Real.Angle), Circles P φ (fun _ => ω) ∧
          S = conf φ o (fun _ => ω) F ∧
          (∃ e : Equiv.Perm (Fin r), (fun i => #(F i)) = balanced r #S ∘ e) ∧
          ∀ i, OneRun qt (F i) ∧
            #(twelves qt tt (F i)) = 12 * (#(squares qt (F i)) / 12) ∧
            (#(squares qt (F i)) % 12 = 8 →
              ∀ x ∈ F i \ squares qt (F i), x + tt ∈ F i ∧ x - tt ∈ F i)) := by
  have upper : ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.L = Set.Ioi 0 → τ.Equi →
      τ.N S ≤ regularScore #S (balanced r #S) := by
    rcases hr.eq_or_lt with h | h
    · subst h
      obtain ⟨N, hN⟩ := similarity_upper_three (E := E) hE
      refine ⟨N, fun τ S h1 h2 he => ?_⟩
      obtain ⟨k, J, hk, hJ1, hJ2⟩ := exists_kJ_nat #S
      rcases hN τ S h1 h2 k J hk hJ1 hJ2 with h | h | h
      · exact h.2
      · exact absurd he h.1
      · exact absurd he h.1
    · obtain ⟨N, hN⟩ := similarity_upper_four (E := E) h hE
      exact ⟨N, fun τ S h1 h2 _ => (hN τ S h1 h2).1⟩
  obtain ⟨N1, h1⟩ := upper
  obtain ⟨N2, h2⟩ := equi_structure (E := E) hr hE
  refine ⟨max (max N1 N2) (max 10000 (100 * r)), fun τ S hS hL he => ?_⟩
  have hS1 := le_of_max_le_left (le_of_max_le_left hS)
  have hS2 := le_of_max_le_right (le_of_max_le_left hS)
  have hS3 := le_of_max_le_right hS
  constructor
  · intro hv
    have hext : τ.Ext S := fun S' hS' => by
      rw [hv, ← hS']; exact h1 τ S' (hS' ▸ hS1) hL he
    have hhigh : High r τ S := fun u hu => by
      rw [hv]; exact (scores_le hr hS3 hu).1.trans (rigid_le_regular _ _)
    obtain ⟨ω, ⟨P, φ, o, F, hc, hSF, h4⟩, -⟩ := h2 τ S hS2 hext hhigh he
    have hsum : ∑ i, #(F i) = #S := by rw [hSF, hc.card_conf]
    have e1 := N_regular (o := o) hc hL he F hsum
    rw [← hSF, hv] at e1
    have e2 := (scores_le hr hS3 hsum).2
    have e3 : ∀ i ∈ univ, 3 * (sh qt (F i) * (#S - #(F i))) + ctr tt (F i) ≤
        3 * (orthogonalPairs #(F i) * (#S - #(F i))) + 3 * internalEquilaterals #(F i) :=
      fun i _ => circle_regular_le (F i) (h4 i)
    have e4 := sum_le_sum e3
    have l1 : ∑ i, (3 * (sh qt (F i) * (#S - #(F i))) + ctr tt (F i)) =
        3 * ∑ i, sh qt (F i) * (#S - #(F i)) + ∑ i, ctr tt (F i) := by
      rw [sum_add_distrib, ← mul_sum]
    have l2 : ∑ i, (3 * (orthogonalPairs #(F i) * (#S - #(F i))) +
        3 * internalEquilaterals #(F i)) = 3 * ∑ i, orthogonalPairs #(F i) * (#S - #(F i)) +
          3 * ∑ i, internalEquilaterals #(F i) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have l3 : regularScore #S (fun i => #(F i)) =
        (∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard 3, ∏ i ∈ T, #(F i)) +
          ∑ i, orthogonalPairs #(F i) * (#S - #(F i)) + ∑ i, internalEquilaterals #(F i) := rfl
    have e5 : regularScore #S (fun i => #(F i)) = regularScore #S (balanced r #S) := by omega
    have e6 := (sum_eq_sum_iff_of_le e3).1 (by omega)
    refine ⟨P, φ, o, ω, F, hc, hSF, (scores_eq hr hS3 hsum).2.1 e5, fun i => ?_⟩
    obtain ⟨e7, e8⟩ := circle_eq (h4 i) (e6 i (mem_univ i))
    exact ⟨(sh_eq_iff four_qt two_qt_ne _).1 e7,
      (ctr_eq_iff four_qt two_qt_ne three_tt tt_ne _ e7).1 e8⟩
  · rintro ⟨P, φ, o, ω, F, hc, hSF, he', hF⟩
    have hsum : ∑ i, #(F i) = #S := by rw [hSF, hc.card_conf]
    have e1 := N_regular (o := o) hc hL he F hsum
    rw [← hSF] at e1
    have a1 : ∀ i, sh qt (F i) = orthogonalPairs #(F i) := fun i =>
      (sh_eq_iff four_qt two_qt_ne _).2 (hF i).1
    have a2 : ∀ i, ctr tt (F i) = 3 * internalEquilaterals #(F i) := fun i =>
      (ctr_eq_iff four_qt two_qt_ne three_tt tt_ne _ (a1 i)).2 (hF i).2
    rw [← (scores_eq hr hS3 hsum).2.2 he']
    simp only [a1, a2] at e1
    rw [← mul_sum] at e1
    unfold regularScore rigidScore
    beta_reduce
    omega

end ErdosPurdyTriangleShapes
