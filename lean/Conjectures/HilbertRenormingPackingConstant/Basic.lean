import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Zorn
import Mathlib.Data.Set.Card

/-!
# Simultaneous packing and covering constant: definitions and basic facts

For a normed space `X`, a set `D ⊆ X` is *2-separated* if distinct points of `D` are at
distance at least `2`, and *`r`-dense* if every point of `X` is within distance `r` of `D`.
The constant `γ(X)` is the infimum of the `r > 0` for which a 2-separated `r`-dense set exists.
-/

namespace HilbertRenormingPackingConstant

open Metric Set

variable {X : Type*} [NormedAddCommGroup X]

/-- `D` is `s`-separated: distinct points of `D` have distance at least `s`. -/
def IsSepBy (s : ℝ) (D : Set X) : Prop := ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → s ≤ ‖d - d'‖

/-- `D` is 2-separated. -/
def IsSep (D : Set X) : Prop := IsSepBy 2 D

/-- `D` is `r`-dense: every point of the space is within distance `r` of a point of `D`. -/
def IsDenseBy (r : ℝ) (D : Set X) : Prop := ∀ x : X, ∃ d ∈ D, ‖x - d‖ ≤ r

/-- The simultaneous packing and covering constant
`γ(X) = inf {r > 0 : X has a 2-separated r-dense subset}`. -/
noncomputable def gamma (X : Type*) [NormedAddCommGroup X] : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ D : Set X, IsSep D ∧ IsDenseBy r D}

/-- A maximal 2-separated set (which exists by Zorn's lemma) is 2-dense. -/
theorem exists_sep_dense_two : ∃ D : Set X, IsSep D ∧ IsDenseBy 2 D := by
  obtain ⟨m, hm⟩ := zorn_subset {D : Set X | IsSep D} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    intro d hd d' hd' hne
    obtain ⟨s, hs, hds⟩ := hd
    obtain ⟨s', hs', hds'⟩ := hd'
    rcases hchain.total hs hs' with h | h
    · exact hc hs' d (h hds) d' hds' hne
    · exact hc hs d hds d' (h hds') hne)
  refine ⟨m, hm.prop, fun x => ?_⟩
  by_contra hx
  push Not at hx
  have hxm : x ∉ m := fun h => by have := hx x h; simp at this; linarith
  have hins : IsSep (insert x m) := by
    intro d hd d' hd' hne
    rcases hd with rfl | hd <;> rcases hd' with rfl | hd'
    · exact absurd rfl hne
    · exact (hx d' hd').le
    · rw [norm_sub_rev]; exact (hx d hd).le
    · exact hm.prop d hd d' hd' hne
  exact hxm (hm.eq_of_subset hins (subset_insert x m) ▸ mem_insert x m)

theorem gamma_set_nonempty :
    ({r : ℝ | 0 < r ∧ ∃ D : Set X, IsSep D ∧ IsDenseBy r D}).Nonempty :=
  ⟨2, two_pos, exists_sep_dense_two⟩

theorem gamma_set_bddBelow :
    BddBelow {r : ℝ | 0 < r ∧ ∃ D : Set X, IsSep D ∧ IsDenseBy r D} :=
  ⟨0, fun _ hr => hr.1.le⟩

/-- A lower bound for all admissible radii is a lower bound for `γ`. -/
theorem le_gamma {c : ℝ}
    (h : ∀ r : ℝ, 0 < r → ∀ D : Set X, IsSep D → IsDenseBy r D → c ≤ r) : c ≤ gamma X :=
  le_csInf gamma_set_nonempty (fun r ⟨hr, D, hD, hDr⟩ => h r hr D hD hDr)

theorem gamma_le {r : ℝ} (hr : 0 < r) {D : Set X} (hD : IsSep D) (hDr : IsDenseBy r D) :
    gamma X ≤ r :=
  csInf_le gamma_set_bddBelow ⟨hr, D, hD, hDr⟩

theorem gamma_le_two : gamma X ≤ 2 := by
  obtain ⟨D, hD, hDr⟩ := exists_sep_dense_two (X := X)
  exact gamma_le two_pos hD hDr

theorem gamma_nonneg : 0 ≤ gamma X := le_gamma fun _ hr _ _ _ => hr.le

/-- If `γ(X) > c`, then every 2-separated `r`-dense set has `r > c`. -/
theorem lt_of_lt_gamma {c : ℝ} (hc : c < gamma X) {r : ℝ} {D : Set X} (hD : IsSep D)
    (hDr : IsDenseBy r D) : c < r := by
  have hr0 : 0 ≤ r := by
    obtain ⟨d, -, hd⟩ := hDr 0
    exact (norm_nonneg _).trans hd
  rcases hr0.lt_or_eq with hr | hr
  · exact hc.trans_le (gamma_le hr hD hDr)
  · -- radius `0`: then `D` is `1`-dense as well
    have h1 : IsDenseBy 1 D := fun x => by
      obtain ⟨d, hd, h⟩ := hDr x; exact ⟨d, hd, h.trans (by rw [← hr]; norm_num)⟩
    have hle := gamma_le one_pos hD h1
    have hg : gamma X ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hε' : IsDenseBy ε D := fun x => by
        obtain ⟨d, hd, h⟩ := hDr x; exact ⟨d, hd, h.trans (by rw [← hr]; exact hε.le)⟩
      simpa using gamma_le hε hD hε'
    linarith

/-- Scaling: an `s`-separated `r`-dense set gives a 2-separated `2r/s`-dense set. -/
theorem scale_sep_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s r : ℝ}
    (hs : 0 < s) {Q : Set E} (hQ : IsSepBy s Q) (hQr : IsDenseBy r Q) :
    IsSep ((fun q => (2 / s) • q) '' Q) ∧ IsDenseBy (2 / s * r) ((fun q => (2 / s) • q) '' Q) := by
  have hc : 0 < 2 / s := by positivity
  constructor
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    have hqq : q ≠ q' := fun h => hne (by simp only [h])
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
    have := hQ q hq q' hq' hqq
    calc (2 : ℝ) = 2 / s * s := by field_simp
      _ ≤ 2 / s * ‖q - q'‖ := by gcongr
  · intro x
    obtain ⟨q, hq, h⟩ := hQr ((2 / s)⁻¹ • x)
    refine ⟨(2 / s) • q, mem_image_of_mem _ hq, ?_⟩
    have : x - (2 / s) • q = (2 / s) • ((2 / s)⁻¹ • x - q) := by
      rw [smul_sub, smul_inv_smul₀ hc.ne']
    rw [this, norm_smul, Real.norm_of_nonneg hc.le]
    gcongr

/-! ### Separated sets in compact sets -/

/-- A 2-separated subset of a compact set has a bounded number of points. -/
theorem exists_card_bound {K : Set X} (hK : IsCompact K) :
    ∃ M : ℕ, ∀ P : Finset X, IsSep (P : Set X) → (P : Set X) ⊆ K → P.card ≤ M := by
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact hK one_pos
  refine ⟨ht.toFinset.card, fun P hP hPK => ?_⟩
  classical
  have hc : ∀ p ∈ P, ∃ c ∈ ht.toFinset, p ∈ ball c 1 := by
    intro p hp
    obtain ⟨c, hc⟩ := mem_iUnion.1 (hcov (hPK hp))
    obtain ⟨hct, hpc⟩ := mem_iUnion.1 hc
    exact ⟨c, ht.mem_toFinset.2 hct, hpc⟩
  choose! f hf using hc
  refine Finset.card_le_card_of_injOn f (fun p hp => (hf p hp).1) ?_
  intro p hp p' hp' hpp
  by_contra hne
  have h1 := (hf p hp).2
  have h2 := (hf p' hp').2
  rw [Finset.mem_coe] at hp hp'
  rw [mem_ball, dist_eq_norm] at h1 h2
  rw [hpp] at h1
  have := hP p hp p' hp' hne
  have : ‖p - p'‖ < 2 := by
    calc ‖p - p'‖ = ‖(p - f p') - (p' - f p')‖ := by congr 1; abel
      _ ≤ ‖p - f p'‖ + ‖p' - f p'‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add h1 h2
      _ = 2 := by norm_num
  linarith

/-- A set all of whose finite subsets have at most `M` elements is finite. -/
theorem finite_of_card_le {α : Type*} {S : Set α} (M : ℕ)
    (h : ∀ P : Finset α, (P : Set α) ⊆ S → P.card ≤ M) : S.Finite := by
  by_contra hS
  obtain ⟨P, hPS, hP⟩ := Set.Infinite.exists_subset_card_eq hS (M + 1)
  have := h P hPS
  omega

/-- A 2-separated set meets every compact set in a finite set. -/
theorem sep_inter_finite {D : Set X} (hD : IsSep D) {K : Set X} (hK : IsCompact K) :
    (D ∩ K).Finite := by
  obtain ⟨M, hM⟩ := exists_card_bound hK
  refine finite_of_card_le M fun P hP => hM P ?_ (fun x hx => (hP hx).2)
  intro d hd d' hd' hne
  exact hD d (hP hd).1 d' (hP hd').1 hne

/-! ### Products with the maximum norm -/

/-- Fact (1): two distinct points of a 2-separated subset of `Y × H` (maximum norm) whose
second components are at distance less than `2` have first components at distance at least `2`,
and conversely. -/
theorem sep_fst {Y H : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup H]
    {D : Set (Y × H)} (hD : IsSep D) {p q : Y × H} (hp : p ∈ D) (hq : q ∈ D) (hne : p ≠ q)
    (h2 : ‖p.2 - q.2‖ < 2) : 2 ≤ ‖p.1 - q.1‖ := by
  have := hD p hp q hq hne
  rw [Prod.norm_def] at this
  simp only [Prod.fst_sub, Prod.snd_sub] at this
  rcases le_max_iff.1 this with h | h
  · exact h
  · linarith

theorem sep_snd {Y H : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup H]
    {D : Set (Y × H)} (hD : IsSep D) {p q : Y × H} (hp : p ∈ D) (hq : q ∈ D) (hne : p ≠ q)
    (h1 : ‖p.1 - q.1‖ < 2) : 2 ≤ ‖p.2 - q.2‖ := by
  have := hD p hp q hq hne
  rw [Prod.norm_def] at this
  simp only [Prod.fst_sub, Prod.snd_sub] at this
  rcases le_max_iff.1 this with h | h
  · linarith
  · exact h

/-- Products of packings: `γ(Y ⊕∞ H) ≤ max(γ(Y), γ(H))` (Fact 2.5 of the source paper). -/
theorem gamma_prod_le {Y H : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup H] :
    gamma (Y × H) ≤ max (gamma Y) (gamma H) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r₁, ⟨hr₁, D₁, hD₁, hD₁r⟩, hr₁lt⟩ :=
    exists_lt_of_csInf_lt (gamma_set_nonempty (X := Y)) (lt_add_of_pos_right (gamma Y) hε)
  obtain ⟨r₂, ⟨hr₂, D₂, hD₂, hD₂r⟩, hr₂lt⟩ :=
    exists_lt_of_csInf_lt (gamma_set_nonempty (X := H)) (lt_add_of_pos_right (gamma H) hε)
  have hsep : IsSep (D₁ ×ˢ D₂) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩ hne
    rw [Prod.norm_def]
    simp only [Prod.mk_sub_mk]
    by_cases haa : a = a'
    · have hbb : b ≠ b' := fun h => hne (by rw [haa, h])
      exact le_max_of_le_right (hD₂ b hb b' hb' hbb)
    · exact le_max_of_le_left (hD₁ a ha a' ha' haa)
  have hdense : IsDenseBy (max r₁ r₂) (D₁ ×ˢ D₂) := by
    rintro ⟨x, y⟩
    obtain ⟨a, ha, h1⟩ := hD₁r x
    obtain ⟨b, hb, h2⟩ := hD₂r y
    refine ⟨(a, b), ⟨ha, hb⟩, ?_⟩
    rw [Prod.norm_def]
    simp only [Prod.mk_sub_mk]
    exact max_le_max h1 h2
  calc gamma (Y × H) ≤ max r₁ r₂ := gamma_le (lt_max_of_lt_left hr₁) hsep hdense
    _ ≤ max (gamma Y + ε) (gamma H + ε) := max_le_max hr₁lt.le hr₂lt.le
    _ = max (gamma Y) (gamma H) + ε := max_add_add_right _ _ _

end HilbertRenormingPackingConstant
