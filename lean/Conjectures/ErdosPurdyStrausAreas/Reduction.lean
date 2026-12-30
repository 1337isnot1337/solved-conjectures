import Conjectures.ErdosPurdyStrausAreas.Examples
import Conjectures.ErdosPurdyStrausAreas.Lines
import Conjectures.ErdosPurdyStrausAreas.Six
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Reduction to odd orders in general position

`OddGeneralPosition` is the part of the written proof that is not formalized here: a set of
`2k + 1` points, `k ≥ 3`, with at most `k` on a line and area ratio at most `k` is the centred
hexagon or the grid. It implies both written theorems for every `n ≥ 6`. For `n = 6` they are
proved without it.
-/

namespace ErdosPurdyStrausAreas

/-- **The unproved part.** A set of `2k + 1` points, `k ≥ 3`, with no `k + 1` on a line and
area ratio at most `k` is an affine image of the centred hexagon (`k = 3`) or of the grid
(`k = 4`). This is not a published theorem: it is what §2–§7 of the written equality proof
establish. -/
def OddGeneralPosition : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ S : Finset Pt, S.card = 2 * k + 1 →
    (∀ p q : Pt, p ≠ q → (S.filter fun x => det2 p q x = 0).card ≤ k) →
    ∀ r : ℝ, HasAreaRatio S r → r ≤ k →
      (k = 3 ∧ ∃ f : Pt ≃ᵃ[ℝ] Pt, S.image f = hexagon) ∨
      (k = 4 ∧ ∃ f : Pt ≃ᵃ[ℝ] Pt, S.image f = grid)

/-- Invertible affine images of the three families of the classification. -/
def IsExtremalShape (n : ℕ) (S : Finset Pt) : Prop :=
  ∃ f : Pt ≃ᵃ[ℝ] Pt,
    (∃ X : Finset ℝ, X.card = n - (n - 1) / 2 - 1 ∧ RowGaps ((n - 1) / 2) X ∧
      S.image f = rows ((n - 1) / 2) X) ∨
    (n = 7 ∧ S.image f = hexagon) ∨ (n = 9 ∧ S.image f = grid)

private lemma image_symm_image (S : Finset Pt) (f : Pt ≃ᵃ[ℝ] Pt) :
    (S.image f).image f.symm = S := by
  rw [Finset.image_image]
  have : (f.symm ∘ f : Pt → Pt) = id := funext fun x => f.symm_apply_apply x
  rw [this, Finset.image_id]

/-- **Sufficiency**, for every `n ≥ 6`: each set of the three families has ratio `k`. -/
theorem IsExtremalShape.hasAreaRatio {n : ℕ} (hn : 6 ≤ n) {S : Finset Pt}
    (h : IsExtremalShape n S) : HasAreaRatio S (((n - 1) / 2 : ℕ) : ℝ) := by
  obtain ⟨f, h⟩ := h
  have key : HasAreaRatio (S.image f) (((n - 1) / 2 : ℕ) : ℝ) := by
    rcases h with ⟨X, hX, hg, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
    · rw [e]
      refine rows_hasAreaRatio (by omega) ?_ hg
      rw [← Finset.card_pos]; omega
    · rw [e]; simpa using hexagon_hasAreaRatio
    · rw [e]; simpa using grid_hasAreaRatio
  have := key.image f.symm
  rwa [image_symm_image] at this

/-- A finite set of at least three points cannot have the property that, whichever point is
deleted, the rest is centrally symmetric about one of its own points. -/
private lemma not_all_deletions_symmetric {S : Finset Pt} {m : ℕ} (hm : S.card = m + 1)
    (hm2 : 2 ≤ m)
    (h : ∀ x ∈ S, ∃ c ∈ S.erase x, ∀ y ∈ S.erase x, (2 : ℝ) • c - y ∈ S.erase x) :
    False := by
  choose! c hc hsym using h
  have hsum : ∀ x ∈ S, (m : ℝ) • c x = (∑ y ∈ S, y) - x := by
    intro x hx
    have e : ∑ y ∈ S.erase x, ((2 : ℝ) • c x - y) = ∑ y ∈ S.erase x, y :=
      Finset.sum_bij' (fun y _ => (2 : ℝ) • c x - y) (fun y _ => (2 : ℝ) • c x - y)
        (hsym x hx) (hsym x hx) (fun y _ => sub_sub_cancel _ _) (fun y _ => sub_sub_cancel _ _)
        (fun y _ => rfl)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem hx, hm,
      Nat.add_sub_cancel, Finset.sum_erase_eq_sub hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      sub_eq_iff_eq_add, ← two_smul ℝ (∑ y ∈ S, y - x), mul_comm, ← smul_smul] at e
    exact smul_right_injective Pt (two_ne_zero' ℝ) e
  have hm0 : (m : ℝ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  have inj : Set.InjOn c S := by
    intro x hx y hy e
    have h1 := hsum x hx
    have h2 := hsum y hy
    rw [e, h2] at h1
    exact (sub_right_inj.1 h1).symm
  have surj : S.image c = S := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact Finset.mem_of_mem_erase (hc x hx)
    · rw [Finset.card_image_of_injOn inj]
  obtain ⟨top, htop, hmax⟩ := Finset.exists_max_image S (fun p : Pt => toLex p)
    (Finset.card_pos.1 (by omega))
  obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (surj.symm ▸ htop : top ∈ S.image c)
  have : 1 < (S.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨z, hz, hne⟩ := Finset.exists_mem_ne this top
  have h1 := hmax z (Finset.mem_of_mem_erase hz)
  have h2 := hmax _ (Finset.mem_of_mem_erase (hsym x hx z hz))
  rw [e, Prod.Lex.toLex_le_toLex] at h2
  rw [Prod.Lex.toLex_le_toLex] at h1
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2
  apply hne
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · linarith
  · linarith
  · linarith
  · exact Prod.ext h1 (by linarith)

/-- A set with an affine image that is the hexagon or grid is centrally symmetric about one of
its points. -/
private lemma symmetric_of_image {S : Finset Pt} (f : Pt ≃ᵃ[ℝ] Pt) (Z : Finset (ℤ × ℤ))
    (c₀ : ℤ × ℤ) (hc : c₀ ∈ Z) (hZ : ∀ z ∈ Z, (2 * c₀.1 - z.1, 2 * c₀.2 - z.2) ∈ Z)
    (e : S.image f = Z.image castPt) :
    ∃ c ∈ S, ∀ y ∈ S, (2 : ℝ) • c - y ∈ S := by
  have mem : ∀ x : Pt, x ∈ S ↔ f x ∈ Z.image castPt := by
    intro x
    rw [← e]
    exact ⟨Finset.mem_image_of_mem _, fun h => by
      obtain ⟨y, hy, exy⟩ := Finset.mem_image.1 h
      exact f.injective exy ▸ hy⟩
  have hfc : f (f.symm (castPt c₀)) = castPt c₀ := f.apply_symm_apply _
  refine ⟨f.symm (castPt c₀), (mem _).2 (hfc.symm ▸ Finset.mem_image_of_mem _ hc),
    fun y hy => (mem _).2 ?_⟩
  obtain ⟨z, hz, ez⟩ := Finset.mem_image.1 ((mem y).1 hy)
  have refl : ∀ a b : Pt, f ((2 : ℝ) • a - b) = (2 : ℝ) • f a - f b := by
    intro a b
    have hv : ∀ x y : Pt, f y - f x = f.linear (y - x) := fun x y =>
      (f.toAffineMap.linear_apply_vsub y x).symm
    have h1 := hv a ((2 : ℝ) • a - b)
    have h2 := hv b a
    have : (2 : ℝ) • a - b - a = a - b := by module
    rw [this, ← h2] at h1
    rw [sub_eq_iff_eq_add.1 h1]
    module
  rw [refl, hfc, ← ez]
  refine Finset.mem_image.2 ⟨_, hZ z hz, ?_⟩
  ext <;> simp [castPt]

/-- The classification for every `n ≥ 6`, given the odd general-position case. -/
private lemma classify (H : OddGeneralPosition) {n : ℕ} (hn : 6 ≤ n) {S : Finset Pt}
    (hS : S.card = n) {r : ℝ} (h : HasAreaRatio S r)
    (hr : r ≤ (((n - 1) / 2 : ℕ) : ℝ)) :
    r = (((n - 1) / 2 : ℕ) : ℝ) ∧ IsExtremalShape n S := by
  by_cases long : ∃ p q : Pt, p ≠ q ∧
      (n - 1) / 2 + 1 ≤ (S.filter fun x => det2 p q x = 0).card
  · obtain ⟨p, q, hpq, hl⟩ := long
    obtain ⟨e, f, X, hX⟩ := classification_of_long_line hn hS h hr hpq hl
    exact ⟨e, f, Or.inl ⟨X, hX⟩⟩
  have short : ∀ p q : Pt, p ≠ q →
      (S.filter fun x => det2 p q x = 0).card ≤ (n - 1) / 2 := by
    intro p q hpq
    by_contra hc
    exact long ⟨p, q, hpq, by omega⟩
  -- `n = 6`
  rcases (show n = 6 ∨ 7 ≤ n by omega) with rfl | h7
  · have gen : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → det2 a b c ≠ 0 := by
      intro a ha b hb c hc hab hac hbc h0
      have sub : ({a, b, c} : Finset Pt) ⊆ S.filter fun x => det2 a b x = 0 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        rcases hx with rfl | rfl | rfl
        · exact ⟨ha, by simp only [det2]; ring⟩
        · exact ⟨hb, by simp only [det2]; ring⟩
        · exact ⟨hc, h0⟩
      have card : ({a, b, c} : Finset Pt).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hbc
        · simp [hab, hac]
      have h2 : (6 - 1) / 2 = 2 := rfl
      have := (Finset.card_le_card sub).trans (short a b hab)
      omega
    have := two_lt_of_six_general hS gen h
    norm_num at hr
    linarith
  set k := (n - 1) / 2 with hk
  have k3 : 3 ≤ k := by omega
  rcases (show n = 2 * k + 1 ∨ n = 2 * k + 2 by omega) with odd | even
  · rcases H k k3 S (by omega) short r h hr with ⟨k3', f, e⟩ | ⟨k4, f, e⟩
    · have := (h.image f).mono (e ▸ hexagon_hasAreaRatio) subset_rfl
      have := hexagon_hasAreaRatio.mono (e ▸ h.image f) subset_rfl
      refine ⟨?_, f, Or.inr (Or.inl ⟨by omega, e⟩)⟩
      rw [k3']; push_cast; linarith
    · have := (h.image f).mono (e ▸ grid_hasAreaRatio) subset_rfl
      have := grid_hasAreaRatio.mono (e ▸ h.image f) subset_rfl
      refine ⟨?_, f, Or.inr (Or.inr ⟨by omega, e⟩)⟩
      rw [k4]; push_cast; linarith
  · exfalso
    refine not_all_deletions_symmetric (m := 2 * k + 1) (S := S) (by omega) (by omega)
      fun x hx => ?_
    set S' := S.erase x with hS'
    have card' : S'.card = 2 * k + 1 := by rw [hS', Finset.card_erase_of_mem hx]; omega
    have short' : ∀ p q : Pt, p ≠ q → (S'.filter fun x => det2 p q x = 0).card ≤ k :=
      fun p q hpq => (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans (short p q hpq)
    have nc : Noncollinear S' := by
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (show 1 < S'.card by omega)
      by_contra hn'
      have : S' ⊆ S'.filter fun x => det2 p q x = 0 := fun z hz => by
        rw [Finset.mem_filter]
        refine ⟨hz, ?_⟩
        by_contra h0
        exact hn' ⟨p, hp, q, hq, z, hz, h0⟩
      have := (Finset.card_le_card this).trans (short' p q hpq)
      omega
    obtain ⟨r', h'⟩ := exists_hasAreaRatio nc
    have le : r' ≤ (k : ℝ) := (h.mono h' (Finset.erase_subset _ _)).trans hr
    rcases H k k3 S' card' short' r' h' le with ⟨_, f, e⟩ | ⟨_, f, e⟩
    · exact symmetric_of_image f hexagonZ (0, 0) (by decide) (by decide) e
    · exact symmetric_of_image f gridZ (1, 1) (by decide) (by decide) e

/-- **The equality theorem**, assuming the odd general-position case. -/
theorem equality_cases_of_oddGeneralPosition (H : OddGeneralPosition) {n : ℕ} (hn : 6 ≤ n)
    {S : Finset Pt} (hS : S.card = n) (r : ℝ) :
    (HasAreaRatio S r ∧ r ≤ (((n - 1) / 2 : ℕ) : ℝ)) ↔
      r = (((n - 1) / 2 : ℕ) : ℝ) ∧ IsExtremalShape n S := by
  constructor
  · rintro ⟨h, hr⟩
    exact classify H hn hS h hr
  · rintro ⟨rfl, h⟩
    exact ⟨h.hasAreaRatio hn, le_rfl⟩

/-- **The sharp ratio**, assuming the odd general-position case. -/
theorem sharp_ratio_of_oddGeneralPosition (H : OddGeneralPosition) {n : ℕ} (hn : 6 ≤ n) :
    IsLeast {x : ℝ | ∃ S : Finset Pt, S.card = n ∧ HasAreaRatio S x}
      (((n - 1) / 2 : ℕ) : ℝ) := by
  refine ⟨exists_card_hasAreaRatio (by omega), ?_⟩
  rintro x ⟨S, hS, h⟩
  by_contra hx
  push Not at hx
  exact hx.ne (classify H hn hS h hx.le).1

/-- **The sharp ratio for six points**: the least area ratio is `2`. -/
theorem sharp_ratio_six :
    IsLeast {x : ℝ | ∃ S : Finset Pt, S.card = 6 ∧ HasAreaRatio S x} 2 := by
  refine ⟨by simpa using exists_card_hasAreaRatio (n := 6) (by norm_num), ?_⟩
  rintro x ⟨S, hS, h⟩
  by_contra hx
  push Not at hx
  by_cases long : ∃ p q : Pt, p ≠ q ∧ 3 ≤ (S.filter fun x => det2 p q x = 0).card
  · obtain ⟨p, q, hpq, hl⟩ := long
    have := (classification_of_long_line (n := 6) le_rfl hS h (by norm_num; linarith) hpq hl).1
    norm_num at this
    linarith
  refine absurd (two_lt_of_six_general hS (fun a ha b hb c hc hab hac hbc h0 => ?_) h)
    (not_lt.2 hx.le)
  refine long ⟨a, b, hab, ?_⟩
  have sub : ({a, b, c} : Finset Pt) ⊆ S.filter fun x => det2 a b x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl | rfl
    · exact ⟨ha, by simp only [det2]; ring⟩
    · exact ⟨hb, by simp only [det2]; ring⟩
    · exact ⟨hc, h0⟩
  refine le_trans (le_of_eq ?_) (Finset.card_le_card sub)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using hbc
  · simp [hab, hac]

/-- **The equality cases for six points**: affine images of two rows of three. -/
theorem equality_cases_six {S : Finset Pt} (hS : S.card = 6) (r : ℝ) :
    (HasAreaRatio S r ∧ r ≤ 2) ↔ r = 2 ∧ ∃ f : Pt ≃ᵃ[ℝ] Pt, ∃ X : Finset ℝ,
      X.card = 3 ∧ RowGaps 2 X ∧ S.image f = rows 2 X := by
  constructor
  · rintro ⟨h, hr⟩
    have low : (2 : ℝ) ≤ r := sharp_ratio_six.2 ⟨S, hS, h⟩
    have e : r = 2 := le_antisymm hr low
    refine ⟨e, ?_⟩
    by_cases long : ∃ p q : Pt, p ≠ q ∧ 3 ≤ (S.filter fun x => det2 p q x = 0).card
    · obtain ⟨p, q, hpq, hl⟩ := long
      exact (classification_of_long_line (n := 6) le_rfl hS h (by norm_num; linarith) hpq hl).2
    refine absurd (two_lt_of_six_general hS (fun a ha b hb c hc hab hac hbc h0 => ?_) h)
      (not_lt.2 hr)
    refine long ⟨a, b, hab, ?_⟩
    have sub : ({a, b, c} : Finset Pt) ⊆ S.filter fun x => det2 a b x = 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl | rfl
      · exact ⟨ha, by simp only [det2]; ring⟩
      · exact ⟨hb, by simp only [det2]; ring⟩
      · exact ⟨hc, h0⟩
    refine le_trans (le_of_eq ?_) (Finset.card_le_card sub)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hbc
    · simp [hab, hac]
  · rintro ⟨rfl, f, X, hX, hg, e⟩
    have : IsExtremalShape 6 S := ⟨f, Or.inl ⟨X, hX, hg, e⟩⟩
    exact ⟨by simpa using this.hasAreaRatio le_rfl, le_rfl⟩

end ErdosPurdyStrausAreas
