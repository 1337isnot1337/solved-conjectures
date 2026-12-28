import Conjectures.ErdosPurdyIsoscelesTriangles.Recover

/-!
# The radii and the line at the level of parts
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma pyth_sq {U V : Submodule ℝ E} (h : U ⟂ V) {a z o : E} (ha : a - o ∈ U) (hz : z - o ∈ V) :
    ‖a - z‖ ^ 2 = ‖a - o‖ ^ 2 + ‖z - o‖ ^ 2 := by
  have : a - z = (a - o) - (z - o) := by abel
  rw [this, norm_sub_sq_real, Submodule.IsOrtho.inner_eq h ha hz]
  ring

lemma exists_ne_of_dir {X : Finset E} (h : dir X ≠ ⊥) : ∃ x ∈ X, ∃ y ∈ X, x ≠ y := by
  by_contra hno
  push Not at hno
  apply h
  rw [dir, vectorSpan_eq_bot_iff_subsingleton]
  exact fun x hx y hy => hno x hx y hy

lemma ne_bot_of_finrank {P : Submodule ℝ E} (h : Module.finrank ℝ P ≠ 0) : P ≠ ⊥ := by
  rintro rfl; exact h (finrank_bot ℝ E)

lemma sum_inter_ge {ι : Type*} [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {A G G' : Finset ι}
    (hA : A ⊆ G) {c b : ℝ} (h1 : c ≤ ∑ i ∈ A, w i) (h2 : ∑ i ∈ G \ G', w i ≤ b) :
    c - b ≤ ∑ i ∈ A ∩ G', w i := by
  have h3 := sum_inter_add_sum_sdiff A G' w
  have h4 : ∑ i ∈ A \ G', w i ≤ ∑ i ∈ G \ G', w i :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff hA Subset.rfl) fun _ _ _ => hw _
  linarith

variable [FiniteDimensional ℝ E] {w : Finset E → ℝ} (hw : ∀ X, 0 ≤ w X)
  {Q : Finset (Finset E)} {h : ℝ} (hF : DefectLE w Q h) (hne : ∀ X ∈ Q, X.Nonempty)
include hw hF hne

lemma sum_sdiff_le {A C G G' : Finset (Finset E)} {R : Finset E → Prop} (hAG : A ⊆ G)
    (hAC : A ⊆ C) {b b' : ℝ} (h1 : ∑ X ∈ G \ G', w X ≤ b) (h2 : ∑ X ∈ C with ¬ R X, w X ≤ b') :
    ∑ X ∈ A \ {X ∈ A | X ∈ G' ∧ R X}, w X ≤ b + b' := by
  have hsub : A \ {X ∈ A | X ∈ G' ∧ R X} ⊆ (G \ G') ∪ {X ∈ C | ¬ R X} := by
    intro X hX
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hX
    by_cases h5 : X ∈ G'
    · refine mem_union_right _ (mem_filter.2 ⟨hAC h3, fun h6 => h4 (mem_filter.2 ⟨h3, h5, h6⟩)⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨hAG h3, h5⟩)
  have h3 := sum_le_sum_of_subset_of_nonneg (f := w) hsub fun _ _ _ => hw _
  have h4 := sum_union_inter (s₁ := G \ G') (s₂ := {X ∈ C | ¬ R X}) (f := w)
  have h5 : 0 ≤ ∑ i ∈ (G \ G') ∩ {X ∈ C | ¬ R X}, w i := sum_nonneg fun _ _ => hw _
  linarith

lemma three_radii {o : E} {P₁ P₂ P₃ : Submodule ℝ E} (h12 : P₁ ⟂ P₂) (h13 : P₁ ⟂ P₃)
    (h23 : P₂ ⟂ P₃) {r₁ r₂ r₃ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃)
    {C₁ C₂ C₃ : Finset (Finset E)}
    (k₁ : ∀ X ∈ C₁, X ∈ Q ∧ Sph X ∧ dir X = P₁ ∧ ∀ x ∈ X, x - o ∈ P₁ ∧ ‖x - o‖ = r₁)
    (k₂ : ∀ X ∈ C₂, X ∈ Q ∧ Sph X ∧ dir X = P₂ ∧ ∀ x ∈ X, x - o ∈ P₂ ∧ ‖x - o‖ = r₂)
    (k₃ : ∀ X ∈ C₃, X ∈ Q ∧ Sph X ∧ dir X = P₃ ∧ ∀ x ∈ X, x - o ∈ P₃ ∧ ‖x - o‖ = r₃)
    (hvol : h < (∑ X ∈ C₁, w X) * (∑ X ∈ C₂, w X) * ∑ X ∈ C₃, w X) :
    r₁ = r₂ ∨ r₁ = r₃ ∨ r₂ = r₃ := by
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2, n3⟩ := hno
  have h1 := hF (C₁ ×ˢ C₂ ×ˢ C₃) (by
    rintro ⟨X, Y, Z⟩ ht
    obtain ⟨hX, hYZ⟩ := mem_product.1 ht
    obtain ⟨hY, hZ⟩ := mem_product.1 hYZ
    dsimp only at hX hY hZ
    obtain ⟨a1, a2, a3, a4⟩ := k₁ X hX
    obtain ⟨b1, b2, b3, b4⟩ := k₂ Y hY
    obtain ⟨c1, c2, c3, c4⟩ := k₃ Z hZ
    obtain ⟨x, hx⟩ := hne X a1
    obtain ⟨y, hy⟩ := hne Y b1
    obtain ⟨z, hz⟩ := hne Z c1
    refine ⟨mem_product.2 ⟨a1, mem_product.2 ⟨b1, c1⟩⟩, Or.inl ⟨a2, b2, c2, Or.inl ?_⟩, ?_⟩
    · change dir X ⟂ dir Y
      rw [a3, b3]; exact h12
    · have e1 := pyth_sq h12 (a4 x hx).1 (b4 y hy).1
      have e2 := pyth_sq h13 (a4 x hx).1 (c4 z hz).1
      have e3 := pyth_sq h23 (b4 y hy).1 (c4 z hz).1
      rw [(a4 x hx).2] at e1 e2
      rw [(b4 y hy).2] at e1 e3
      rw [(c4 z hz).2] at e2 e3
      rintro (hid | hid | hid)
      · have := hid x hx y hy z hz
        rw [dist_eq_iff_sq] at this
        exact n3 ((sq_eq_sq₀ hr₂ hr₃).1 (by linarith))
      · have := hid y hy x hx z hz
        rw [dist_eq_iff_sq, norm_sub_rev] at this
        exact n2 ((sq_eq_sq₀ hr₁ hr₃).1 (by linarith))
      · have := hid z hz x hx y hy
        rw [dist_eq_iff_sq, norm_sub_rev, norm_sub_rev z y] at this
        exact n1 ((sq_eq_sq₀ hr₁ hr₂).1 (by linarith)))
  have h2 : vol w (C₁ ×ˢ C₂ ×ˢ C₃) =
      (∑ X ∈ C₁, w X) * (∑ X ∈ C₂, w X) * ∑ X ∈ C₃, w X := by
    rw [vol, sum_product, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun X _ => ?_
    rw [sum_product, sum_mul]
    refine sum_congr rfl fun Y _ => ?_
    rw [mul_sum]
  linarith

theorem even_recover {p : ℕ} (hp : 2 ≤ p) (hE : Module.finrank ℝ E = 2 * p)
    {P : Fin p → Submodule ℝ E} (hP : IsFrame P) {c : ℝ} (hc : 0 < c) (hh : 0 ≤ h)
    (hcl : ∀ l, c ≤ ∑ i ∈ cls Q (P l), w i) {β : ℝ} (hβ : β = (p + 2) * (h / (c * c)))
    (hβc : β ≤ c / 2) (hvol : h < (c / 2) ^ 3) :
    ∃ (o : E) (ρ : Fin p → ℝ) (Cg : Fin p → Finset (Finset E)), (∀ l, 0 < ρ l) ∧
      (∀ l, Cg l ⊆ cls Q (P l) ∧ ∑ X ∈ cls Q (P l) \ Cg l, w X ≤ β ∧
        ∀ X ∈ Cg l, ∀ x ∈ X, x - o ∈ P l ∧ ‖x - o‖ = ρ l) ∧
      ∀ l m k, l ≠ m → l ≠ k → m ≠ k → ρ l = ρ m ∨ ρ l = ρ k ∨ ρ m = ρ k := by
  have hhc : 0 ≤ h / (c * c) := by positivity
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set G := univ.biUnion fun l => cls Q (P l) with hG
  have hGQ : G ⊆ Q := biUnion_subset.2 fun l _ => filter_subset _ _
  have hclG : ∀ l, cls Q (P l) ⊆ G := fun l => subset_biUnion_of_mem (fun l => cls Q (P l))
    (mem_univ l)
  obtain ⟨o, G', hG', hwt, hort⟩ := exists_center hw hF hne hP hGQ hc hh hcl
  have hin : ∀ l, ∀ X ∈ cls Q (P l), X ∈ G' → ∀ x ∈ X, x - o ∈ P l := by
    intro l X hX hXG x hx
    have : (ℝ ∙ (x - o)) ≤ P l := hP.le_of_ortho (D := ⊤) (fun _ => le_top)
      (by rw [finrank_top, hE]) le_top l fun m hm => by
        have h1 := hort X hXG m (by rw [(mem_filter.1 hX).2.2]; exact hP.ortho _ _ hm.symm) x hx
        rw [Submodule.isOrtho_iff_le, Submodule.span_singleton_le_iff_mem]; exact h1
    exact this (Submodule.mem_span_singleton_self _)
  have hrad : ∀ l, ∃ r : ℝ, ∃ Cg ⊆ cls Q (P l), ∑ X ∈ cls Q (P l) \ Cg, w X ≤ β ∧
      ∀ X ∈ Cg, ∀ x ∈ X, x - o ∈ P l ∧ ‖x - o‖ = r := by
    intro l
    obtain ⟨m, hm⟩ : ∃ m, m ≠ l := Fintype.exists_ne_of_one_lt_card
      (by rw [Fintype.card_fin]; omega) l
    have hK := sum_inter_ge hw (hclG m) (hcl m) hwt
    have hK2 : c / 2 ≤ ∑ k ∈ cls Q (P m) ∩ G', w k := by
      refine le_trans ?_ hK
      rw [hβ] at hβc
      nlinarith
    obtain ⟨k0, hk0, i0, hi0, hwt'⟩ := exists_apex_base hw hF hne
      (K := cls Q (P m) ∩ G') (C := cls Q (P l))
      (inter_subset_left.trans (filter_subset _ _)) (filter_subset _ _)
      (fun X hX => (mem_filter.1 hX).2.1)
      (fun k hk i hi => by
        unfold padj
        rw [(mem_filter.1 (mem_inter.1 hk).1).2.2, (mem_filter.1 hi).2.2]
        exact hP.ortho _ _ hm)
      (fun k hk i hi j hj hid => by
        have := (hid.symm).ortho (hne k (mem_filter.1 (mem_inter.1 hk).1).1)
        rw [(mem_filter.1 hi).2.2, (mem_filter.1 hj).2.2, Submodule.isOrtho_self] at this
        exact ne_bot_of_finrank (by rw [hP.two]; norm_num) this)
      (half_pos hc) hc hh hK2 (hcl l)
    obtain ⟨hk0c, hk0G⟩ := mem_inter.1 hk0
    obtain ⟨x0, hx0⟩ := hne k0 (mem_filter.1 hk0c).1
    obtain ⟨z0, hz0⟩ := hne i0 (mem_filter.1 hi0).1
    refine ⟨√(‖x0 - z0‖ ^ 2 - ‖x0 - o‖ ^ 2),
      {X ∈ cls Q (P l) | X ∈ G' ∧ ApexId k0 i0 X}, filter_subset _ _, ?_, ?_⟩
    · refine (sum_sdiff_le hw hF hne (hclG l) Subset.rfl hwt hwt').trans (le_of_eq ?_)
      rw [hβ]; field_simp
    · intro X hX x hx
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hX
      have h4 := hin l X h1 h2 x hx
      refine ⟨h4, ?_⟩
      have h5 := pyth_sq (hP.ortho _ _ hm) (hin m k0 hk0c hk0G x0 hx0) h4
      have h6 := dist_eq_iff_sq.1 (h3 x0 hx0 z0 hz0 x hx)
      rw [h6, h5, add_sub_cancel_left, Real.sqrt_sq (norm_nonneg _)]
  choose ρ Cg hCg hwCg hcirc using hrad
  have hwt2 : ∀ l, c / 2 ≤ ∑ X ∈ Cg l, w X := fun l => by
    have h1 := sum_sdiff (f := w) (hCg l)
    have := hwCg l
    have := hcl l
    linarith
  have hpos : ∀ l, 0 < ρ l := by
    intro l
    have : (Cg l).Nonempty := by
      by_contra hemp
      have h1 := hwt2 l
      rw [not_nonempty_iff_eq_empty.1 hemp, sum_empty] at h1
      linarith
    obtain ⟨X, hX⟩ := this
    have hXc := mem_filter.1 (hCg l hX)
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_ne_of_dir (X := X)
      (by rw [hXc.2.2]; exact ne_bot_of_finrank (by rw [hP.two]; norm_num))
    have h1 := (hcirc l X hX x hx).2
    have h2 := (hcirc l X hX y hy).2
    refine lt_of_le_of_ne (h1 ▸ norm_nonneg _) fun h0 => hxy ?_
    rw [← h0, norm_eq_zero, sub_eq_zero] at h1 h2
    rw [h1, h2]
  refine ⟨o, ρ, Cg, hpos, fun l => ⟨hCg l, hwCg l, hcirc l⟩, fun l m k hlm hlk hmk => ?_⟩
  have hk : ∀ l, ∀ X ∈ Cg l, X ∈ Q ∧ Sph X ∧ dir X = P l ∧ ∀ x ∈ X, x - o ∈ P l ∧ ‖x - o‖ = ρ l :=
    fun l X hX => ⟨(mem_filter.1 (hCg l hX)).1, (mem_filter.1 (hCg l hX)).2.1,
      (mem_filter.1 (hCg l hX)).2.2, hcirc l X hX⟩
  refine three_radii hw hF hne (hP.ortho _ _ hlm) (hP.ortho _ _ hlk) (hP.ortho _ _ hmk)
    (hpos l).le (hpos m).le (hpos k).le (hk l) (hk m) (hk k) (hvol.trans_le ?_)
  have hc2 : 0 ≤ c / 2 := by positivity
  calc (c / 2) ^ 3 = c / 2 * (c / 2) * (c / 2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (hwt2 l) (hwt2 m) hc2 (hc2.trans (hwt2 l))) (hwt2 k) hc2
      (mul_nonneg (hc2.trans (hwt2 l)) (hc2.trans (hwt2 m)))

omit hw hF hne in
/-- In odd dimension a direction orthogonal to all the planes lies in the line. -/
lemma IsFrame.le_line {p : ℕ} (hE : Module.finrank ℝ E = 2 * p + 1)
    {P : Fin p → Submodule ℝ E} (hP : IsFrame P) {W U : Submodule ℝ E}
    (hW : Module.finrank ℝ W = 1) (hWP : ∀ l, P l ⟂ W) (hU : ∀ l, U ⟂ P l) : U ≤ W := by
  have h1 := sum_finrank_le_aux P univ fun i _ j _ => hP.ortho i j
  have h2 : ∑ i, Module.finrank ℝ (P i) = 2 * p := by simp [hP.two, mul_comm]
  have h3 := Submodule.finrank_add_finrank_orthogonal (univ.sup P : Submodule ℝ E)
  have hWle : W ≤ (univ.sup P)ᗮ := by
    rw [← Submodule.isOrtho_iff_le, Submodule.isOrtho_comm, Submodule.isOrtho_iff_le]
    exact Finset.sup_le fun l _ => hWP l
  have hUle : U ≤ (univ.sup P)ᗮ := by
    rw [← Submodule.isOrtho_iff_le, Submodule.isOrtho_comm, Submodule.isOrtho_iff_le]
    exact Finset.sup_le fun l _ => (hU l).symm
  rw [Submodule.eq_of_le_of_finrank_le hWle (by omega)]
  exact hUle

omit hw hF hne in
lemma finrank_line_orthogonal {p : ℕ} (hE : Module.finrank ℝ E = 2 * p + 1) {W : Submodule ℝ E}
    (hW : Module.finrank ℝ W = 1) : Module.finrank ℝ Wᗮ = 2 * p := by
  have := Submodule.finrank_add_finrank_orthogonal W
  omega

/-- The parts of the line class. -/
noncomputable def lcls (Q : Finset (Finset E)) (W : Submodule ℝ E) : Finset (Finset E) :=
  {X ∈ Q | ¬ Sph X ∧ dir X = W}

theorem odd_recover {p : ℕ} (hp : 0 < p) (hE : Module.finrank ℝ E = 2 * p + 1)
    {P : Fin p → Submodule ℝ E} (hP : IsFrame P) {W : Submodule ℝ E}
    (hW : Module.finrank ℝ W = 1) (hWP : ∀ l, P l ⟂ W) {c : ℝ} (hc : 0 < c) (hh : 0 ≤ h)
    (hcl : ∀ l, c ≤ ∑ i ∈ cls Q (P l), w i) (hL : c ≤ ∑ i ∈ lcls Q W, w i)
    {β : ℝ} (hβ : β = (p + 2) * (h / (c * c))) (hβc : β ≤ c / 2) :
    ∃ (o : E) (ρ : ℝ) (Cg : Fin p → Finset (Finset E)) (Lg : Finset (Finset E)), 0 < ρ ∧
      (∀ l, Cg l ⊆ cls Q (P l) ∧ ∑ X ∈ cls Q (P l) \ Cg l, w X ≤ β ∧
        ∀ X ∈ Cg l, ∀ x ∈ X, x - o ∈ P l ∧ ‖x - o‖ = ρ) ∧
      Lg ⊆ lcls Q W ∧ ∑ X ∈ lcls Q W \ Lg, w X ≤ β ∧ ∀ X ∈ Lg, ∀ x ∈ X, x - o ∈ W := by
  have hhc : 0 ≤ h / (c * c) := by positivity
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set C := univ.biUnion fun l => cls Q (P l) with hC
  have hCQ : C ⊆ Q := biUnion_subset.2 fun l _ => filter_subset _ _
  have hclC : ∀ l, cls Q (P l) ⊆ C := fun l => subset_biUnion_of_mem (fun l => cls Q (P l))
    (mem_univ l)
  have hCmem : ∀ X ∈ C, Sph X ∧ ∃ l, dir X = P l := fun X hX => by
    obtain ⟨l, _, hl⟩ := mem_biUnion.1 hX
    exact ⟨(mem_filter.1 hl).2.1, l, (mem_filter.1 hl).2.2⟩
  set L := lcls Q W with hLdef
  have hLQ : L ⊆ Q := filter_subset _ _
  obtain ⟨o, G', hG', hwt, hort⟩ := exists_center hw hF hne hP (union_subset hCQ hLQ) hc hh hcl
  have hinL : ∀ X ∈ L, X ∈ G' → ∀ x ∈ X, x - o ∈ W := by
    intro X hX hXG x hx
    have : (ℝ ∙ (x - o)) ≤ W := hP.le_line hE hW hWP fun m => by
      have h1 := hort X hXG m (by rw [(mem_filter.1 hX).2.2]; exact (hWP m).symm) x hx
      rw [Submodule.isOrtho_iff_le, Submodule.span_singleton_le_iff_mem]; exact h1
    exact this (Submodule.mem_span_singleton_self _)
  have hK := sum_inter_ge hw (subset_union_right (s₁ := C)) hL hwt
  have hK2 : c / 2 ≤ ∑ k ∈ L ∩ G', w k := by
    refine le_trans ?_ hK
    rw [hβ] at hβc
    nlinarith
  have hCw : c ≤ ∑ i ∈ C, w i := (hcl ⟨0, hp⟩).trans
    (sum_le_sum_of_subset_of_nonneg (hclC _) fun _ _ _ => hw _)
  obtain ⟨k0, hk0, i0, hi0, hwt'⟩ := exists_apex_base hw hF hne
    (K := L ∩ G') (C := C) (inter_subset_left.trans hLQ) hCQ (fun X hX => (hCmem X hX).1)
    (fun k hk i hi => by
      unfold padj
      obtain ⟨_, l, hl⟩ := hCmem i hi
      rw [(mem_filter.1 (mem_inter.1 hk).1).2.2, hl]
      exact (hWP l).symm)
    (fun k hk i hi j hj hid => (mem_filter.1 (mem_inter.1 hk).1).2.1
      (hid.sph (hne i (hCQ hi)) (hne j (hCQ hj))))
    (half_pos hc) hc hh hK2 hCw
  obtain ⟨hk0L, hk0G⟩ := mem_inter.1 hk0
  obtain ⟨z0, hz0⟩ := hne i0 (hCQ hi0)
  have hWne : W ≠ ⊥ := ne_bot_of_finrank (by rw [hW]; norm_num)
  obtain ⟨x1, hx1, x2, hx2, hx12⟩ := exists_ne_of_dir (X := k0)
    (by rw [(mem_filter.1 hk0L).2.2]; exact hWne)
  have hdW : dir k0 = W := (mem_filter.1 hk0L).2.2
  have hspan : (ℝ ∙ (x1 - x2)) = W := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, ← hdW]; exact sub_mem_dir hx1 hx2
    · rw [hW, finrank_span_singleton (sub_ne_zero.2 hx12)]
  set o' := o + W.starProjection (z0 - o) with ho'
  have ho'W : o' - o ∈ W := by
    rw [ho', add_sub_cancel_left]; exact Submodule.starProjection_apply_mem _ _
  have hcirc : ∀ l, ∀ X ∈ cls Q (P l), X ∈ G' → ApexId k0 i0 X → ∀ z ∈ X,
      z - o' ∈ P l ∧ ‖z - o'‖ = √(‖x1 - z0‖ ^ 2 - ‖x1 - o'‖ ^ 2) := by
    intro l X hX hXG hid z hz
    have hzW : z - o' ∈ Wᗮ := by
      have h1 : z - z0 ∈ Wᗮ := by
        rw [← hspan, Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact inner_diff_eq_zero (hid x1 hx1 z0 hz0 z hz).symm (hid x2 hx2 z0 hz0 z hz).symm
      have h2 : z - o' = (z - z0) + ((z0 - o) - W.starProjection (z0 - o)) := by
        rw [ho']; abel
      rw [h2]
      exact Submodule.add_mem _ h1 (Submodule.sub_starProjection_mem_orthogonal _)
    have h1 : (ℝ ∙ (z - o')) ≤ P l := hP.le_of_ortho (D := Wᗮ) (fun m => hWP m)
      (finrank_line_orthogonal hE hW).le ((Submodule.span_singleton_le_iff_mem _ _).2 hzW) l
      fun m hm => by
        have h1 := hort X hXG m (by rw [(mem_filter.1 hX).2.2]; exact hP.ortho _ _ hm.symm) z hz
        rw [Submodule.isOrtho_iff_le, Submodule.span_singleton_le_iff_mem]
        have h3 : z - o' = (z - o) - (o' - o) := by abel
        rw [h3]
        exact Submodule.sub_mem _ h1 ((hWP m).symm ho'W)
    refine ⟨h1 (Submodule.mem_span_singleton_self _), ?_⟩
    have h4 : x1 - o' ∈ W := by
      have h3 : x1 - o' = (x1 - o) - (o' - o) := by abel
      rw [h3]; exact Submodule.sub_mem _ (hinL k0 hk0L hk0G x1 hx1) ho'W
    have h5 := pyth_sq (Submodule.isOrtho_orthogonal_right W) h4 hzW
    have h6 := dist_eq_iff_sq.1 (hid x1 hx1 z0 hz0 z hz)
    rw [h6, h5, add_sub_cancel_left, Real.sqrt_sq (norm_nonneg _)]
  have hwCg : ∀ l, ∑ X ∈ cls Q (P l) \ {X ∈ cls Q (P l) | X ∈ G' ∧ ApexId k0 i0 X}, w X ≤ β := by
    intro l
    refine (sum_sdiff_le hw hF hne ((hclC l).trans subset_union_left) (hclC l) hwt hwt').trans
      (le_of_eq ?_)
    rw [hβ]; field_simp
  refine ⟨o', √(‖x1 - z0‖ ^ 2 - ‖x1 - o'‖ ^ 2), fun l => {X ∈ cls Q (P l) | X ∈ G' ∧ ApexId k0 i0 X}, L ∩ G', ?_,
    fun l => ⟨filter_subset _ _, hwCg l, ?_⟩, inter_subset_left, ?_, ?_⟩
  · -- positivity of the radius
    have hcne : ({X ∈ cls Q (P ⟨0, hp⟩) | X ∈ G' ∧ ApexId k0 i0 X}).Nonempty := by
      by_contra hemp
      have h1 := hwCg ⟨0, hp⟩
      rw [not_nonempty_iff_eq_empty.1 hemp, sdiff_empty] at h1
      have := hcl ⟨0, hp⟩
      linarith
    obtain ⟨X, hX⟩ := hcne
    obtain ⟨hXc, hXG, hid⟩ := mem_filter.1 hX
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_ne_of_dir (X := X)
      (by rw [(mem_filter.1 hXc).2.2]; exact ne_bot_of_finrank (by rw [hP.two]; norm_num))
    have h1 := (hcirc _ X hXc hXG hid x hx).2
    have h2 := (hcirc _ X hXc hXG hid y hy).2
    refine lt_of_le_of_ne (h1 ▸ norm_nonneg _) fun h0 => hxy ?_
    rw [← h0, norm_eq_zero, sub_eq_zero] at h1 h2
    rw [h1, h2]
  · intro X hX
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hX
    exact hcirc l X h1 h2 h3
  · rw [sdiff_inter_self_left]
    have h1 : ∑ i ∈ L \ G', w i ≤ ∑ i ∈ (C ∪ L) \ G', w i :=
      sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff subset_union_right Subset.rfl)
        fun _ _ _ => hw _
    refine h1.trans (hwt.trans ?_)
    rw [hβ]
    nlinarith
  · intro X hX x hx
    obtain ⟨h1, h2⟩ := mem_inter.1 hX
    have h3 : x - o' = (x - o) - (o' - o) := by abel
    rw [h3]; exact Submodule.sub_mem _ (hinL X h1 h2 x hx) ho'W

end ErdosPurdyIsoscelesTriangles
