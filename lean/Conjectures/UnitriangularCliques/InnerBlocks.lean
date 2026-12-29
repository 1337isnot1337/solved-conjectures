import Conjectures.UnitriangularCliques.Inner
import Conjectures.UnitriangularCliques.Ovoid

/-!
# Blocks of the inner matrices and the affine symplectic chart

Two inner matrices are placed in the same block if their commutator is a multiple of the corner
unit. Each block has `(q-1) q^n` elements, where `n = m + 3`, and its largest pairwise
noncommuting subsets correspond to largest pairwise nonorthogonal sets in the affine chart.
-/

namespace UnitriangularCliques

open Finset Matrix

variable {F : Type*} [Field F] {m : ℕ}

/-- The commutator is a multiple of the corner unit. -/
def SameBlock (X Y : Matrix (Fin (m + 3)) (Fin (m + 3)) F) : Prop :=
  ∃ τ : F, X * Y - Y * X = τ • corner F m

namespace InnerFrame

variable {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} {ζ : F} {b φ : Fin (m + 3) → F}

theorem comb_inner (h : InnerFrame X ζ b φ) (hm : 2 ≤ m) {c : Fin (m + 1) → F} (hc : c 0 ≠ 0)
    (s t u : F) : Inner (comb X b φ c s t u) :=
  ⟨h.comb_su (by omega) c s t u, c 0 ^ (m + 1) * ζ, mul_ne_zero (pow_ne_zero _ hc) h.hζ,
    h.comb_pow_top hm c s t u⟩

theorem coeff_ne_zero (h : InnerFrame X ζ b φ) (hm : 2 ≤ m) {c : Fin (m + 1) → F} {s t u : F}
    (hY : Inner (comb X b φ c s t u)) : c 0 ≠ 0 := by
  intro hc
  obtain ⟨-, ζ', hζ', hp⟩ := hY
  rw [h.comb_pow_top hm, hc, zero_pow (by omega), zero_mul, zero_smul] at hp
  exact (smul_ne_zero hζ' corner_ne_zero) hp.symm

theorem sameBlock_comb (h : InnerFrame X ζ b φ) (c : Fin (m + 1) → F) (s t u : F) :
    SameBlock X (comb X b φ c s t u) := by
  refine ⟨-(ζ * t), ?_⟩
  have h1 : X * powSum X c = powSum X c * X := ((powSum_commute (Commute.refl X) c).eq).symm
  simp only [comb, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h.X_mul_P, h.X_mul_Q,
    h.X_mul_R, h.P_mul_X, h.Q_mul_X, h.R_mul_X, h1, smul_zero, add_zero, zero_add]
  rw [sub_add_cancel_left, smul_smul, ← neg_smul, mul_comm]

/-- The block of `X` in terms of the coordinates. -/
theorem block_eq (h : InnerFrame X ζ b φ) (hm : 2 ≤ m) :
    {Y | Inner Y ∧ SameBlock X Y} =
      (fun p : (Fin (m + 1) → F) × F × F × F => comb X b φ p.1 p.2.1 p.2.2.1 p.2.2.2) ''
        ({c | c 0 ≠ 0} ×ˢ Set.univ) := by
  ext Y
  constructor
  · rintro ⟨hY, τ, hτ⟩
    obtain ⟨c, s, t, u, rfl⟩ := h.exists_comb (by omega) hY.1 hτ
    exact ⟨(c, s, t, u), ⟨h.coeff_ne_zero hm hY, trivial⟩, rfl⟩
  · rintro ⟨⟨c, s, t, u⟩, ⟨hc, -⟩, rfl⟩
    exact ⟨h.comb_inner hm hc s t u, h.sameBlock_comb c s t u⟩

theorem comb_injective (h : InnerFrame X ζ b φ) : Function.Injective
    (fun p : (Fin (m + 1) → F) × F × F × F => comb X b φ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨c, s, t, u⟩ ⟨c', s', t', u'⟩ hh
  have h0 : comb X b φ (c - c') (s - s') (t - t') (u - u') = 0 := by
    rw [comb_sub]; exact sub_eq_zero.2 hh
  obtain ⟨h1, h2, h3, h4⟩ := h.comb_eq_zero h0
  rw [sub_eq_zero] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- Coordinates of a block element in the affine chart. -/
def toChart (ζ : F) (p : (Fin (m + 1) → F) × F × F × F) : F × F × F :=
  (p.2.2.2 / p.1 0, p.2.1 / p.1 0, ζ * p.2.2.1 / p.1 0)

theorem commute_iff_chartForm (h : InnerFrame X ζ b φ) (hm : m ≠ 0)
    {p p' : (Fin (m + 1) → F) × F × F × F} (hp : p.1 0 ≠ 0) (hp' : p'.1 0 ≠ 0) :
    Commute (comb X b φ p.1 p.2.1 p.2.2.1 p.2.2.2) (comb X b φ p'.1 p'.2.1 p'.2.2.1 p'.2.2.2) ↔
      chartForm (toChart ζ p) (toChart ζ p') = 0 := by
  have : chartForm (toChart ζ p) (toChart ζ p') =
      (ζ * (p.2.2.1 * p'.1 0 - p'.2.2.1 * p.1 0) + (p.2.2.2 * p'.2.1 - p'.2.2.2 * p.2.1)) /
        (p.1 0 * p'.1 0) := by
    simp only [chartForm, toChart]
    field_simp
    ring
  rw [h.comb_commute_iff hm, this, div_eq_zero_iff, or_iff_left (mul_ne_zero hp hp')]

end InnerFrame

theorem Inner.sameBlock_trans (hm : 2 ≤ m) {X Y Z : Matrix (Fin (m + 3)) (Fin (m + 3)) F}
    (hX : Inner X) (hY : StrictUpper Y) (hZ : StrictUpper Z) (h : SameBlock X Y)
    (h' : SameBlock X Z) : SameBlock Y Z := by
  obtain ⟨ζ, b, φ, hf⟩ := hX.exists_frame
  obtain ⟨τ, hτ⟩ := h
  obtain ⟨τ', hτ'⟩ := h'
  obtain ⟨c, s, t, u, rfl⟩ := hf.exists_comb (by omega) hY hτ
  obtain ⟨c', s', t', u', rfl⟩ := hf.exists_comb (by omega) hZ hτ'
  exact ⟨_, hf.comb_comm (by omega) c c' s t u s' t' u'⟩

theorem SameBlock.symm {X Y : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (h : SameBlock X Y) :
    SameBlock Y X := by
  obtain ⟨τ, h⟩ := h
  exact ⟨-τ, by rw [neg_smul, ← h, neg_sub]⟩

theorem SameBlock.of_commute {X Y : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (h : Commute X Y) :
    SameBlock X Y := ⟨0, by rw [h.eq, sub_self, zero_smul]⟩

section Finite

variable [Fintype F]

/-- A block of inner matrices has `(q - 1) q^n` elements. -/
theorem Inner.ncard_block (hm : 2 ≤ m) {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : Inner X) :
    {Y | Inner Y ∧ SameBlock X Y}.ncard = (Fintype.card F - 1) * Fintype.card F ^ (m + 3) := by
  obtain ⟨ζ, b, φ, h⟩ := hX.exists_frame
  rw [h.block_eq hm, Set.ncard_image_of_injective _ h.comb_injective, Set.ncard_prod,
    ncard_coeff_ne_zero, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_prod]
  ring

/-- The largest pairwise noncommuting sets in a block have the size of the largest pairwise
nonorthogonal sets in the affine chart. -/
theorem Inner.isNcMax_block (hm : 2 ≤ m) {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F}
    (hX : Inner X) : IsNcMax {Y | Inner Y ∧ SameBlock X Y} (chartNumber F) := by
  classical
  obtain ⟨ζ, b, φ, h⟩ := hX.exists_frame
  have hm0 : m ≠ 0 := by omega
  rw [h.block_eq hm]
  constructor
  · intro I hI hn
    obtain ⟨J, hJ, rfl⟩ := Finset.subset_set_image_iff.1 hI
    rw [card_image_of_injective _ h.comb_injective]
    have hne : ∀ p ∈ J, ∀ q ∈ J, p ≠ q →
        chartForm (InnerFrame.toChart ζ p) (InnerFrame.toChart ζ q) ≠ 0 := by
      intro p hp q hq hpq h0
      refine hn (by simpa using ⟨_, _, _, _, hp, rfl⟩) (by simpa using ⟨_, _, _, _, hq, rfl⟩)
        (h.comb_injective.ne hpq) ?_
      exact (h.commute_iff_chartForm hm0 (hJ hp).1 (hJ hq).1).2 h0
    have hinj : Set.InjOn (InnerFrame.toChart (m := m) ζ) (J : Set _) := by
      intro p hp q hq e
      by_contra hpq
      exact hne p hp q hq hpq (by rw [e, chartForm_self])
    rw [← card_image_of_injOn hinj]
    refine card_le_pairMax ?_
    rw [coe_image]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
    exact hne p hp q hq fun e' => e (e' ▸ rfl)
  · obtain ⟨T, hT, hc⟩ := exists_pairMax fun x y : F × F × F => chartForm x y ≠ 0
    change T.card = chartNumber F at hc
    let g : F × F × F → (Fin (m + 1) → F) × F × F × F := fun x =>
      (fun _ => 1, x.2.1, x.2.2 / ζ, x.1)
    have hg : ∀ x, InnerFrame.toChart ζ (g x) = x := by
      intro x
      simp [InnerFrame.toChart, g, mul_div_cancel₀ _ h.hζ]
    have hginj : Function.Injective g := Function.LeftInverse.injective hg
    refine ⟨(T.image g).image fun p => InnerFrame.comb X b φ p.1 p.2.1 p.2.2.1 p.2.2.2, ?_, ?_, ?_⟩
    · rw [coe_image, coe_image]
      refine Set.image_mono ?_
      rintro _ ⟨x, -, rfl⟩
      exact ⟨one_ne_zero, trivial⟩
    · rw [coe_image, coe_image]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hne hcom
      have h0 := (h.commute_iff_chartForm hm0 one_ne_zero one_ne_zero).1 hcom
      rw [hg, hg] at h0
      exact hT hx hy (fun e => hne (e ▸ rfl)) h0
    · rw [card_image_of_injective _ h.comb_injective, card_image_of_injective _ hginj, hc]

/-- The contribution of the inner matrices in terms of their number. -/
theorem ncMax_inner (hm : 2 ≤ m) :
    ncMax {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F | Inner X} *
      ((Fintype.card F - 1) * Fintype.card F ^ (m + 3)) =
      chartNumber F * {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F | Inner X}.ncard := by
  classical
  have hfin : {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F | Inner X}.Finite := Set.toFinite _
  have h := isNcMax_blocks hfin.toFinset SameBlock
    ((Fintype.card F - 1) * Fintype.card F ^ (m + 3)) (chartNumber F)
    (fun X _ => SameBlock.of_commute (Commute.refl X))
    (fun X _ Y _ h => h.symm)
    (fun X hX Y hY Z hZ h h' => by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hX hY hZ
      exact hY.sameBlock_trans hm hX.1 hZ.1 h.symm h')
    (fun X _ Y _ h => SameBlock.of_commute h)
    (fun X hX => by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hX ⊢
      exact hX.ncard_block hm)
    (fun X hX => by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hX ⊢
      exact hX.isNcMax_block hm)
  rwa [Set.Finite.coe_toFinset, ← Set.ncard_eq_toFinset_card _ hfin] at h

end Finite

/-- A strictly upper triangular matrix commuting with an inner matrix, and whose power `X^(n-2)`
does not vanish, is an inner matrix. -/
theorem Inner.of_commute (hm : 2 ≤ m) {X Y : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : Inner X)
    (hY : StrictUpper Y) (hY0 : Y ^ (m + 1) ≠ 0) (h : Commute X Y) : Inner Y := by
  obtain ⟨ζ, b, φ, hf⟩ := hX.exists_frame
  obtain ⟨τ, hτ⟩ := SameBlock.of_commute h
  obtain ⟨c, s, t, u, rfl⟩ := hf.exists_comb (by omega) hY hτ
  refine hf.comb_inner hm (fun hc => hY0 ?_) s t u
  rw [hf.comb_pow_top hm, hc, zero_pow (by omega), zero_mul, zero_smul]

end UnitriangularCliques
