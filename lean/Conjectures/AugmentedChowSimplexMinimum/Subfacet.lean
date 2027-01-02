import Conjectures.AugmentedChowSimplexMinimum.Ext

/-!
# The step of a line shelling

Let `F` be a facet of a polytope `P` and let `S` be the set of the facets that come before `F` in a line shelling. The part
of the boundary of `F` that is covered by `S` consists of the facets of `F` that are seen from the
point where the line meets the hyperplane of `F`, or of the facets that are not seen from this point. With the results of the
file `Ext` this gives the change of the `cd`-index of the semisuspension in terms of polytopes.
-/

namespace AugmentedChowSimplexMinimum

open Finset Module

set_option linter.unusedSectionVars false

variable {N : ℕ}

/-- A nonempty face of a polytope, as a polytope. -/
def faceP (P : Polytope N) (F : Face P) (hF : F ≠ ⊥) : Polytope N where
  carrier := F.1
  nonempty := Set.nonempty_iff_ne_empty.2 fun h => hF (Subtype.ext h)
  exists_finset := by
    obtain ⟨s, hs⟩ := P.exists_family
    obtain ⟨I, _, h3⟩ := isF_of_isExposed (fun i : s => i.1) (F := F.1) (by rw [← hs]; exact F.2)
    classical
    exact ⟨I.image fun i => i.1, by rw [h3, coe_image]⟩

lemma sum_filter_iff {α M : Type*} [AddCommMonoid M] (S : Finset α) {A B : α → Prop} {hA : DecidablePred A}
    {hB : DecidablePred B} (h : ∀ x ∈ S, A x ↔ B x) (f : α → M) : ∑ x ∈ S with A x, f x = ∑ x ∈ S with B x, f x :=
  sum_congr (by ext u; rw [mem_filter, mem_filter]; exact and_congr_right (h u)) fun _ _ => rfl

section face

variable (P : Polytope N) (F : Face P) (hF : F ≠ ⊥)

/-- The faces of a face `F` are the faces of the polytope that are contained in `F`. -/
def faceEmb : Face (faceP P F hF) ↪o Face P := OrderEmbedding.ofMapLEIff
  (fun z => ⟨z.1, by
    obtain ⟨ψ, h1, h2⟩ := face_fun (faceP P F hF) z
    obtain ⟨G, hG⟩ := face_trans P F ψ h1
    have : z.1 = G.1 := Set.ext fun x => (h2 x).trans (hG x).symm
    rw [this]; exact G.2⟩) fun _ _ => Iff.rfl

lemma faceEmb_range (x : Face P) : x ∈ Set.range (faceEmb P F hF) ↔ x ≤ F := by
  constructor
  · rintro ⟨z, rfl⟩; exact z.2.subset
  · intro h; exact ⟨⟨x.1, x.2.mono F.2.subset h⟩, rfl⟩

lemma cdx_faceEmb (x y : Face (faceP P F hF)) :
    cdx (frank P) (faceEmb P F hF x) (faceEmb P F hF y) = cdx (frank (faceP P F hF)) x y :=
  cdx_embed (faceEmb P F hF) (k := 0) (fun _ => rfl)
    (fun _ z _ _ h2 => (faceEmb_range P F hF _).2 (h2.le.trans ((faceEmb_range P F hF _).1 ⟨z, rfl⟩))) x y

lemma cdIndex_faceP : cdIndex (faceP P F hF) = cdx (frank P) ⊥ F := (cdx_faceEmb P F hF ⊥ ⊤).symm

open scoped Classical in
lemma sum_Ico_face {M : Type*} [AddCommMonoid M] (g : Face P → M) (C : Face P → Prop) (w : Face (faceP P F hF)) :
    ∑ x ∈ Ico (faceEmb P F hF w) F with C x, g x = ∑ z ∈ Ico w ⊤ with C (faceEmb P F hF z), g (faceEmb P F hF z) := by
  symm
  refine sum_bij (fun z _ => faceEmb P F hF z) (fun z hz => ?_) (fun _ _ _ _ h => (faceEmb P F hF).injective h)
    (fun x hx => ?_) fun _ _ => rfl
  · obtain ⟨h1, h2⟩ := mem_filter.1 hz
    obtain ⟨h3, h4⟩ := mem_Ico.1 h1
    exact mem_filter.2 ⟨mem_Ico.2 ⟨(faceEmb P F hF).le_iff_le.2 h3, (faceEmb P F hF).lt_iff_lt.2 h4⟩, h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨h3, h4⟩ := mem_Ico.1 h1
    obtain ⟨z, rfl⟩ := (faceEmb_range P F hF x).2 h4.le
    exact ⟨z, mem_filter.2 ⟨mem_Ico.2 ⟨(faceEmb P F hF).le_iff_le.1 h3, (faceEmb P F hF).lt_iff_lt.1 h4⟩, h2⟩, rfl⟩

open scoped Classical in
lemma sum_Ioo_face {M : Type*} [AddCommMonoid M] (g : Face P → M) (C : Face P → Prop) (C' : Face (faceP P F hF) → Prop)
    (h : ∀ z, C' z ↔ z ≠ ⊤ ∧ C (faceEmb P F hF z)) :
    ∑ x ∈ Ioo ⊥ F with C x, g x = ∑ z with z ≠ ⊥ ∧ C' z, g (faceEmb P F hF z) := by
  symm
  refine sum_bij (fun z _ => faceEmb P F hF z) (fun z hz => ?_) (fun _ _ _ _ h => (faceEmb P F hF).injective h)
    (fun x hx => ?_) fun _ _ => rfl
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hz).2
    obtain ⟨h3, h4⟩ := (h z).1 h2
    exact mem_filter.2 ⟨mem_Ioo.2 ⟨(faceEmb P F hF).lt_iff_lt.2 (bot_lt_iff_ne_bot.2 h1),
      (faceEmb P F hF).lt_iff_lt.2 (lt_top_iff_ne_top.2 h3)⟩, h4⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨h3, h4⟩ := mem_Ioo.1 h1
    obtain ⟨z, rfl⟩ := (faceEmb_range P F hF x).2 h4.le
    exact ⟨z, mem_filter.2 ⟨mem_univ _, ((faceEmb P F hF).lt_iff_lt.1 h3).ne', (h z).2 ⟨((faceEmb P F hF).lt_iff_lt.1 h4).ne, h2⟩⟩, rfl⟩

end face

/-- The facets for which `a F (p - q) - 1` has the sign of `σ`. -/
def sideSet {P : Polytope N} (a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ) (q p : Eu N) (σ : ℝ) : Set (Face P) :=
  {F | ∃ h : F ⋖ ⊤, 0 < σ * (a ⟨F, h⟩ (p - q) - 1)}

lemma side_iff {P : Polytope N} {a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ} {q p : Eu N} {σ : ℝ} {x : Face P} :
    Side a q p σ x ↔ ∃ G ∈ sideSet a q p σ, x ≤ G :=
  ⟨fun ⟨F, h1, h2⟩ => ⟨F.1, ⟨F.2, h2⟩, h1⟩, fun ⟨G, ⟨h, h2⟩, h1⟩ => ⟨⟨G, h⟩, h1, h2⟩⟩

section semi

variable (P : Polytope N) {q : Eu N} (hq : q ∈ P.carrier) (hq' : ∀ F : Face P, q ∈ F.1 → F = ⊤)
  {a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ}
  (ha : ∀ F, ∀ x ∈ P.carrier, a F (x - q) ≤ 1 ∧ (a F (x - q) = 1 ↔ x ∈ F.1.1))
  {p : Eu N} (hp : p - q ∈ vectorSpan ℝ P.carrier) (hne : ∀ F, a F (p - q) ≠ 1)
include hq hq' ha hp hne

/-- The boundary of the union of the facets of one class. -/
lemma inBd_sideSet {σ : ℝ} (hσ : σ ≠ 0) (x : Face P) :
    InBd (sideSet a q p σ) x ↔ Side a q p σ x ∧ Side a q p (-σ) x := by
  have hE := isEulerian_face P
  have hS : ∀ G ∈ sideSet a q p σ, G ⋖ ⊤ := fun G h => h.1
  constructor
  · intro h
    obtain ⟨h1, G, h2, h3, h4⟩ := exists_of_inBd hE hS h
    refine ⟨side_iff.2 h1, ⟨G, h2⟩, h4, ?_⟩
    have h5 : ¬ 0 < σ * (a ⟨G, h2⟩ (p - q) - 1) := fun h => h3 ⟨h2, h⟩
    have h6 := lt_of_le_of_ne (not_lt.1 h5) (mul_ne_zero hσ (sub_ne_zero.2 (hne _)))
    linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨y, h3, h4, ⟨G', h5, h6⟩, h7⟩ := exists_both_ridge P hq hq' ha hp hne _ hσ h1 h2
    obtain ⟨G, h8, h9⟩ := side_iff.1 h4
    refine inBd_of_ridge hE hS h3 h7 h8 h9 G'.2 (fun ⟨h10, h11⟩ => ?_) h5
    linarith

open scoped Classical in
lemma semiCD_sideSet {σ : ℝ} (hσ : σ ≠ 0) (h0 : Side a q p σ ⊥) (h0' : Side a q p (-σ) ⊥) (h2 : 2 ≤ frank P ⊤) :
    semiCD P (sideSet a q p σ) = ee (frank P ⊤ - 1) + (1 / 2 : ℝ) •
      (∑ x with x ≠ ⊥ ∧ Side a q p σ x, cdx (frank P) ⊥ x * kap (frank P ⊤ - frank P x) +
        (ee (frank P ⊤ - 2) + (1 / 2 : ℝ) • ∑ x with x ≠ ⊥ ∧ Side a q p σ x ∧ Side a q p (-σ) x,
          cdx (frank P) ⊥ x * kap (frank P ⊤ - 1 - frank P x)) * lc) := by
  rw [semiCD, dite_eq_left (side_iff.1 h0), cdx_semi _ _ (frank_bot P) h2 _
    ((inBd_sideSet P hq hq' ha hp hne hσ ⊥).2 ⟨h0, h0'⟩)]
  simp only [side_iff, inBd_sideSet P hq hq' ha hp hne hσ]
  congr!

end semi

section step

variable (P : Polytope N) {q : Eu N} (hq : q ∈ P.carrier) (hq' : ∀ F : Face P, q ∈ F.1 → F = ⊤)
  {a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ}
  (ha : ∀ F, ∀ x ∈ P.carrier, a F (x - q) ≤ 1 ∧ (a F (x - q) = 1 ↔ x ∈ F.1.1))
  (F : {F : Face P // F ⋖ ⊤}) (hF : F.1 ≠ ⊥)
include hq hq' ha

/-- The directions in the affine hull of a facet. -/
lemma mem_vectorSpan_facet {g y : Eu N} (hg : g ∈ F.1.1) (hy : y - q ∈ vectorSpan ℝ P.carrier) (h : a F (y - q) = 1) :
    y - g ∈ vectorSpan ℝ F.1.1 := by
  have hgP := F.1.2.subset hg
  have h1 : vectorSpan ℝ F.1.1 ≤ vectorSpan ℝ P.carrier := vectorSpan_mono ℝ F.1.2.subset
  let K : Submodule ℝ (Eu N) := vectorSpan ℝ P.carrier ⊓ LinearMap.ker (a F)
  have h2 : vectorSpan ℝ F.1.1 ≤ K := by
    refine le_inf h1 ?_
    rw [vectorSpan_eq_span_vsub_set_right ℝ hg, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change a F (x - g) = 0
    rw [show x - g = (x - q) - (g - q) by abel, map_sub, ((ha F x (F.1.2.subset hx)).2).2 hx, ((ha F g hgP).2).2 hg, sub_self]
  have h3 : K < vectorSpan ℝ P.carrier := by
    refine lt_of_le_of_ne inf_le_left fun h3 => ?_
    have h4 : g - q ∈ K := h3 ▸ vsub_mem_vectorSpan ℝ hgP hq
    have h5 : a F (g - q) = 0 := h4.2
    rw [((ha F g hgP).2).2 hg] at h5
    exact one_ne_zero h5
  have h4 := Submodule.finrank_lt_finrank_of_lt h3
  have h5 := (isEulerian_face P).cov _ _ F.2
  rw [frank_top, frank, dimOne, ite_eq_right (Set.Nonempty.ne_empty ⟨g, hg⟩), Polytope.dim] at h5
  have h6 := Submodule.eq_of_le_of_finrank_le h2 (by omega)
  rw [h6]
  refine ⟨?_, ?_⟩
  · rw [show y - g = (y - q) - (g - q) by abel]
    exact Submodule.sub_mem _ hy (vsub_mem_vectorSpan ℝ hgP hq)
  · change a F (y - g) = 0
    rw [show y - g = (y - q) - (g - q) by abel, map_sub, h, ((ha F g hgP).2).2 hg, sub_self]

set_option maxHeartbeats 1000000 in
/-- **The step of a line shelling.** -/
theorem facet_step (hP : 2 ≤ P.dim) {dir : Eu N} (hdir : dir ∈ vectorSpan ℝ P.carrier) (h0 : a F dir ≠ 0)
    (hinj : ∀ G, a G dir = a F dir → G = F) {S S' : Set (Face P)} (hS : ∀ G, G ∈ S ↔ ∃ h : G ⋖ ⊤, a F dir < a ⟨G, h⟩ dir)
    (hSS : ∀ G, G ∈ S' ↔ G = F.1 ∨ G ∈ S) (hne : S.Nonempty) (hne' : ∃ G, a G dir < a F dir) :
    ∃ (PF : Polytope N) (q' p : Eu N) (b : {R : Face PF // R ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ) (σ : ℝ) (M : ℕ) (Q : Polytope M),
      PF.dim + 1 = P.dim ∧ Q.dim + 2 = P.dim ∧ q' ∈ PF.carrier ∧ (∀ R : Face PF, q' ∈ R.1 → R = ⊤) ∧
      (∀ R, ∀ x ∈ PF.carrier, b R (x - q') ≤ 1 ∧ (b R (x - q') = 1 ↔ x ∈ R.1.1)) ∧
      p - q' ∈ vectorSpan ℝ PF.carrier ∧ (∀ R, b R (p - q') ≠ 1) ∧ σ ≠ 0 ∧ Side b q' p σ ⊥ ∧ Side b q' p (-σ) ⊥ ∧
      semiCD P S' - semiCD P S = (cdIndex PF - semiCD PF (sideSet b q' p σ)) * lc + cdIndex Q * ld := by
  classical
  have hE := isEulerian_face P
  have hrF := hE.cov _ _ F.2
  have hrt := frank_top P
  have hF : F.1 ≠ ⊥ := fun h => by rw [h, frank_bot] at hrF; omega
  let PF := faceP P F.1 hF
  let e := faceEmb P F.1 hF
  have hPF : frank PF ⊤ = frank P F.1 := rfl
  have hPFd := frank_top PF
  obtain ⟨q', h1, h2⟩ := exists_interior PF
  have hqP : q' ∈ P.carrier := F.1.2.subset h1
  have hlt : ∀ z : Face PF, z ≠ ⊤ ↔ e z < F.1 := fun z => by
    rw [← lt_top_iff_ne_top, ← e.lt_iff_lt]; rfl
  set x := a F dir with hx
  let p := q + x⁻¹ • dir
  have hpq : p - q = x⁻¹ • dir := by simp [p]
  have hpG : ∀ G, a G (p - q) = a G dir / x := fun G => by rw [hpq, map_smul, smul_eq_mul, div_eq_inv_mul]
  have hpF : a F (p - q) = 1 := by rw [hpG, div_self h0]
  have hp : p - q' ∈ vectorSpan ℝ PF.carrier :=
    mem_vectorSpan_facet P hq hq' ha F h1 (by rw [hpq]; exact Submodule.smul_mem _ _ hdir) hpF
  -- the facets of the facet
  have hG : ∀ R : {R : Face PF // R ⋖ ⊤}, ∃ G : {G : Face P // G ⋖ ⊤}, G ≠ F ∧ e R.1 ≤ G.1 := by
    intro R
    have h3 : e R.1 < F.1 := (hlt _).1 R.2.ne
    have h4 := (isEulerian_face PF).cov _ _ R.2
    have h5 : frank P (e R.1) = frank PF R.1 := rfl
    have hc := card_Ioo_two hE (h3.trans F.2.lt) (by omega)
    obtain ⟨G, h7, h8⟩ := exists_mem_ne (by rw [hc]; norm_num) F.1
    obtain ⟨h9, h10⟩ := mem_Ioo.1 h7
    have h11 := hE.mono h9
    exact ⟨⟨G, covBy_of_rank hE h10 (by omega)⟩, fun h => h8 (congrArg Subtype.val h), h9.le⟩
  choose g hgF hgR using hG
  have hFG : ∀ G : {G : Face P // G ⋖ ⊤}, G ≠ F → ¬ F.1 ≤ G.1 := fun G h h3 =>
    (F.2.eq_or_eq h3 G.2.le).elim (fun h4 => h (Subtype.ext h4)) G.2.ne
  have hinter : ∀ G : {G : Face P // G ⋖ ⊤}, G ≠ F → ∃ z : Face PF, z ≠ ⊤ ∧ ∀ y, y ∈ z.1 ↔ y ∈ F.1.1 ∧ y ∈ G.1.1 := by
    intro G h
    obtain ⟨H, hH⟩ := face_inf P F.1 G.1
    obtain ⟨z, hz⟩ := (faceEmb_range P F.1 hF H).2 fun y hy => ((hH y).1 hy).1
    refine ⟨z, fun h3 => hFG G h fun y hy => ((hH y).1 ?_).2, fun y => ?_⟩
    · rw [← hz, h3]; exact hy
    · rw [← hH, ← hz]; rfl
  have ht : ∀ G : {G : Face P // G ⋖ ⊤}, G ≠ F → 0 < 1 - a G (q' - q) := fun G h => by
    obtain ⟨z, h3, h4⟩ := hinter G h
    refine sub_pos.2 (lt_of_le_of_ne (ha G q' hqP).1 fun h5 => h3 (h2 z ((h4 q').2 ⟨h1, ((ha G q' hqP).2).1 h5⟩)))
  let b : {R : Face PF // R ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ := fun R => (1 - a (g R) (q' - q))⁻¹ • a (g R)
  have hbval : ∀ R y, b R (y - q') - 1 = (1 - a (g R) (q' - q))⁻¹ * (a (g R) (y - q) - 1) := fun R y => by
    have h3 := inv_mul_cancel₀ (ht _ (hgF R)).ne'
    simp only [b, LinearMap.smul_apply, smul_eq_mul]
    rw [show y - q' = (y - q) - (q' - q) by abel, map_sub _ (y - q)]
    linear_combination h3
  have hb : ∀ R, ∀ y ∈ PF.carrier, b R (y - q') ≤ 1 ∧ (b R (y - q') = 1 ↔ y ∈ R.1.1) := by
    intro R y hy
    have hyP : y ∈ P.carrier := F.1.2.subset hy
    have h3 := ht _ (hgF R)
    have h4 := ha (g R) y hyP
    have h5 := hbval R y
    refine ⟨sub_nonpos.1 (h5 ▸ mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 h3).le (sub_nonpos.2 h4.1)), ?_⟩
    rw [← sub_eq_zero, h5, mul_eq_zero, or_iff_right (inv_pos.2 h3).ne', sub_eq_zero, h4.2]
    obtain ⟨z, h6, h7⟩ := hinter _ (hgF R)
    have h8 : R.1 ≤ z := fun u hu => (h7 u).2 ⟨R.1.2.subset hu, hgR R hu⟩
    have h9 : z = R.1 := (R.2.eq_or_eq h8 le_top).resolve_right h6
    rw [← h9, h7]
    exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
  have hbp : ∀ R τ, 0 < (τ * x) * (b R (p - q') - 1) ↔ 0 < τ * (a (g R) dir - x) := fun R τ => by
    rw [hbval, hpG, show (τ * x) * ((1 - a (g R) (q' - q))⁻¹ * (a (g R) dir / x - 1)) =
      (1 - a (g R) (q' - q))⁻¹ * (τ * (a (g R) dir - x)) by field_simp]
    exact mul_pos_iff_of_pos_left (inv_pos.2 (ht _ (hgF R)))
  have hbne : ∀ R, b R (p - q') ≠ 1 := fun R h => by
    have h3 := hbval R p
    rw [h, sub_self, hpG] at h3
    have h4 := (mul_eq_zero.1 h3.symm).resolve_left (inv_pos.2 (ht _ (hgF R))).ne'
    rw [sub_eq_zero, div_eq_one_iff_eq h0] at h4
    exact hgF R (hinj _ h4)
  have key : ∀ τ : ℝ, τ ≠ 0 → ∀ z : Face PF, Side b q' p (τ * x) z ↔
      z ≠ ⊤ ∧ ∃ G : {G : Face P // G ⋖ ⊤}, 0 < τ * (a G dir - x) ∧ e z ≤ G.1 := by
    intro τ hτ z
    constructor
    · intro h
      refine ⟨h.ne_top.ne, ?_⟩
      obtain ⟨R, h3, h4⟩ := h
      exact ⟨g R, (hbp R τ).1 h4, (e.le_iff_le.2 h3).trans (hgR R)⟩
    · rintro ⟨hz, G, h3, h4⟩
      have hGF : G ≠ F := by rintro rfl; rw [← hx, sub_self, mul_zero] at h3; exact lt_irrefl _ h3
      obtain ⟨z', h5, h6⟩ := hinter G hGF
      let φ : Eu N × ℝ →ₗ[ℝ] ℝ := (a G).comp (LinearMap.fst ℝ _ _) - (1 + a G q) • LinearMap.snd ℝ _ _
      have hφ : ∀ y, φ (y, 1) = a G (y - q) - 1 := fun y => by simp [φ]; ring
      have h7 := side_of_support PF h1 h2 hb hp hbne (σ := -(τ * x)) (neg_ne_zero.2 (mul_ne_zero hτ h0)) h5 (φ := φ)
        (fun y hy => by rw [hφ]; exact sub_nonpos.2 (ha G y (F.1.2.subset hy)).1)
        (fun y hy => by
          rw [hφ, sub_eq_zero, (ha G y (F.1.2.subset hy)).2, h6]
          exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩)
        (by
          rw [hφ, hpG, show -(τ * x) * (a G dir / x - 1) = -(τ * (a G dir - x)) by field_simp]
          linarith)
      rw [neg_neg] at h7
      exact h7.mono PF fun y hy => (h6 y).2 ⟨z.2.subset hy, h4 hy⟩
  have keyA : ∀ z : Face PF, Side b q' p x z ↔ z ≠ ⊤ ∧ ∃ G ∈ S, e z ≤ G := fun z => by
    have h3 := key 1 one_ne_zero z
    simp only [one_mul, sub_pos] at h3
    rw [h3]
    refine and_congr_right fun _ => ⟨fun ⟨G, h4, h5⟩ => ⟨G.1, (hS _).2 ⟨G.2, h4⟩, h5⟩, fun ⟨G, h4, h5⟩ => ?_⟩
    obtain ⟨h6, h7⟩ := (hS _).1 h4
    exact ⟨⟨G, h6⟩, h7, h5⟩
  have hS'n : ∀ G : {G : Face P // G ⋖ ⊤}, G.1 ∉ S' ↔ a G dir < x := fun G => by
    rw [hSS, hS]
    constructor
    · intro h
      push Not at h
      exact lt_of_le_of_ne (h.2 G.2) fun h3 => h.1 (congrArg Subtype.val (hinj _ h3))
    · rintro h (h3 | ⟨h3, h4⟩)
      · rw [show G = F from Subtype.ext h3] at h; exact lt_irrefl _ h
      · exact lt_asymm h h4
  have keyO : ∀ z : Face PF, Side b q' p (-x) z ↔ z ≠ ⊤ ∧ ∃ G, G ⋖ ⊤ ∧ G ∉ S' ∧ e z ≤ G := fun z => by
    have h3 := key (-1) (by norm_num) z
    rw [show (-1 : ℝ) * x = -x by ring] at h3
    rw [h3]
    refine and_congr_right fun _ => ⟨fun ⟨G, h4, h5⟩ => ⟨G.1, G.2, (hS'n G).2 (by linarith), h5⟩, fun ⟨G, h4, h5, h6⟩ => ?_⟩
    have := (hS'n ⟨G, h4⟩).1 h5
    exact ⟨⟨G, h4⟩, by linarith, h6⟩
  have hbt : (⊥ : Face PF) ≠ ⊤ := (face_bot_lt_top PF).ne
  obtain ⟨G₀, hG₀⟩ := hne
  obtain ⟨G₁, hG₁⟩ := hne'
  have hA0 : Side b q' p x ⊥ := (keyA _).2 ⟨hbt, G₀, hG₀, bot_le⟩
  have hO0 : Side b q' p (-x) ⊥ := (keyO _).2 ⟨hbt, G₁, G₁.2, (hS'n _).2 hG₁, bot_le⟩
  obtain ⟨M, Q, hQ, hQc⟩ := exists_both_polytope PF h1 h2 hb hp hbne _ h0 hA0 hO0
  refine ⟨PF, q', p, b, x, M, Q, by omega, by omega, h1, h2, hb, hp, hbne, h0, hA0, hO0, ?_⟩
  have hSf : ∀ G ∈ S, G ⋖ ⊤ := fun G h => ((hS G).1 h).1
  have hSf' : ∀ G ∈ S', G ⋖ ⊤ := fun G h => ((hSS G).1 h).elim (fun h => h ▸ F.2) (hSf G)
  have hFS : F.1 ∉ S := fun h => by obtain ⟨_, h3⟩ := (hS _).1 h; exact lt_irrefl _ h3
  have hFS' : ¬ ∃ G ∈ S, F.1 ≤ G := fun ⟨G, h3, h4⟩ => by
    rcases F.2.eq_or_eq h4 (hSf G h3).le with h5 | h5
    · exact hFS (h5 ▸ h3)
    · exact (hSf G h3).ne h5
  have hsub : ∀ y, y < F.1 → ∃ z : Face PF, z ≠ ⊤ ∧ e z = y := fun y hy => by
    obtain ⟨z, rfl⟩ := (faceEmb_range P F.1 hF y).2 hy.le
    exact ⟨z, (hlt z).2 hy, rfl⟩
  have hridge : ∀ R : {R : Face PF // R ⋖ ⊤}, frank P (e R.1) + 2 = frank P ⊤ := fun R => by
    have h4 := (isEulerian_face PF).cov _ _ R.2
    have h5 : frank P (e R.1) = frank PF R.1 := rfl
    omega
  have hex : ∃ G ∈ S, (⊥ : Face P) ≤ G := ⟨G₀, hG₀, bot_le⟩
  have hex' : ∃ G ∈ S', (⊥ : Face P) ≤ G := ⟨G₀, (hSS _).2 (Or.inr hG₀), bot_le⟩
  rw [semiCD, semiCD, dite_eq_left hex, dite_eq_left hex', cdIndex_faceP]
  refine semi_step hE (frank_bot P) hSS F.2 (bot_lt_iff_ne_bot.2 hF) (by omega) (A := fun y => ∃ G ∈ S, y ≤ G)
    (O := fun y => ∃ G, G ⋖ ⊤ ∧ G ∉ S' ∧ y ≤ G) (fun _ _ => Iff.rfl) hFS' ?_ hex ⟨G₁, G₁.2, (hS'n _).2 hG₁, bot_le⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ hex hex'
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hsub y hy
    obtain ⟨R, h3, h4⟩ := exists_coatom_le (lt_top_iff_ne_top.2 hz)
    rcases lt_or_gt_of_ne (fun h => hgF ⟨R, h3⟩ (hinj _ h)) with h5 | h5
    · exact Or.inr ⟨_, (g ⟨R, h3⟩).2, (hS'n _).2 h5, (e.le_iff_le.2 h4).trans (hgR ⟨R, h3⟩)⟩
    · exact Or.inl ⟨_, (hS _).2 ⟨(g ⟨R, h3⟩).2, h5⟩, (e.le_iff_le.2 h4).trans (hgR ⟨R, h3⟩)⟩
  · rintro y z h3 ⟨G, h4, h5, h6⟩; exact ⟨G, h4, h5, h3.trans h6⟩
  · intro y hy
    refine ⟨fun h => (exists_of_inBd hE hSf h).1, fun h => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hsub y hy
    obtain ⟨R, h3, h4⟩ := (keyA z).2 ⟨hz, h⟩
    have h5 := (hbp R 1).1 (by rw [one_mul]; exact h4)
    exact inBd_of_ridge hE hSf (e.le_iff_le.2 h3) (hridge R) ((hS _).2 ⟨(g R).2, by linarith⟩) (hgR R) F.2 hFS R.1.2.subset
  · intro y hy
    refine ⟨fun h => (exists_of_inBd hE hSf' h).2, fun h => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hsub y hy
    obtain ⟨R, h3, h4⟩ := (keyO z).2 ⟨hz, h⟩
    have h5 := (hbp R (-1)).1 (by rw [show (-1 : ℝ) * x = -x by ring]; exact h4)
    exact inBd_of_ridge hE hSf' (e.le_iff_le.2 h3) (hridge R) ((hSS _).2 (Or.inl rfl)) R.1.2.subset (g R).2
      ((hS'n _).2 (by linarith)) (hgR R)
  · intro y hy
    have h3 : ∀ R, y ≤ R → ∀ G, (G ∈ S ∧ R ⋖ G) ↔ G ∈ S' ∧ R ⋖ G := fun R h3 G =>
      ⟨fun h => ⟨(hSS G).2 (Or.inr h.1), h.2⟩, fun h => ⟨((hSS G).1 h.1).resolve_left fun h4 =>
        hy (h3.trans (h4 ▸ h.2.le)), h.2⟩⟩
    exact exists_congr fun R => and_congr_right fun h4 => existsUnique_congr (h3 R h4)
  · exact fun h => hFS' (exists_of_inBd hE hSf h).1
  · intro h
    obtain ⟨_, G, h3, h4, h5⟩ := exists_of_inBd hE hSf' h
    rcases F.2.eq_or_eq h5 h3.le with h6 | h6
    · exact h4 ((hSS G).2 (Or.inl h6))
    · exact h3.ne h6
  · intro y hy h
    obtain ⟨z, hz, hzy⟩ := hsub y hy
    have h3 := alt_side PF h1 h2 hb hp hbne _ h0 ((keyO z).2 ⟨hz, by rw [hzy]; exact h⟩)
    have h4 := sum_Ico_face P F.1 hF (fun y => (-1 : ℝ) ^ frank P y) (fun y => ¬ ∃ G ∈ S, y ≤ G) z
    have h5 : ∀ u ∈ Ico z ⊤, (¬ ∃ G ∈ S, faceEmb P F.1 hF u ≤ G) ↔ ¬ Side b q' p x u := fun u hu => by
      rw [keyA]
      have := (mem_Ico.1 hu).2.ne
      exact not_congr ⟨fun h => ⟨this, h⟩, fun h => h.2⟩
    subst hzy
    exact (sum_filter_iff _ (fun _ _ => Iff.rfl) _).trans (h4.trans ((sum_filter_iff _ h5 _).trans h3))
  · rw [hQc]
    congr 2
    have h4 := sum_Ioo_face P F.1 hF (fun y => cdx (frank P) ⊥ y * kap (frank P F.1 - 1 - frank P y))
      (fun y => (∃ G ∈ S, y ≤ G) ∧ ∃ G, G ⋖ ⊤ ∧ G ∉ S' ∧ y ≤ G) (fun z => Side b q' p x z ∧ Side b q' p (-x) z) fun z => by
        rw [keyA, keyO]; exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩
    symm
    refine Eq.trans (by congr!) (h4.trans (sum_congr (by congr!) fun z _ => ?_))
    rw [← cdx_faceEmb]; rfl
  · rw [semiCD_sideSet PF h1 h2 hb hp hbne h0 hA0 hO0 (by omega), ← hQc]
    congr 3
    have h4 := sum_Ioo_face P F.1 hF (fun y => cdx (frank P) ⊥ y * kap (frank P F.1 - frank P y))
      (fun y => ∃ G ∈ S, y ≤ G) (fun z => Side b q' p x z) fun z => by rw [keyA]
    symm
    refine Eq.trans (by congr!) (h4.trans (sum_congr (by congr!) fun z _ => ?_))
    rw [← cdx_faceEmb]; rfl

end step

end AugmentedChowSimplexMinimum
