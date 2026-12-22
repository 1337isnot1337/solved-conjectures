import Conjectures.TutteGrowth.Marks

/-!
# Signed boundary weights on small and large classes

A small class contains at most one mark. Removing that vertex leaves a product
in the unit interval. A large class is inexpensive by the weight budget even
when it contains several multipliers of either sign. These two observations
give both the sign condition and an anchor at every pin or mark.
-/

namespace TutteGrowth

open Finset

structure Regime (w c z K : ℝ) : Prop where
  edge : 0 < w
  lower : -1 - w < c
  nonzero : c ≠ 0
  field : 0 < z
  strict : z < 1
  unit : 1 ≤ K
  factor : |(c + w) / c| ≤ K

noncomputable def tailSize (z K : ℝ) (M L : ℕ) : ℝ := K ^ M * z ^ (L + 1)

def Light (c z K : ℝ) (M L : ℕ) : Prop :=
  tailSize z K M L ≤ 1 ∧ -c * tailSize z K M L < 1

variable {w c z K : ℝ} {L M : ℕ}

theorem Regime.tail_nonneg (p : Regime w c z K) (M L : ℕ) : 0 ≤ tailSize z K M L :=
  mul_nonneg (pow_nonneg (zero_le_one.trans p.unit) _) (pow_nonneg p.field.le _)

variable {V : Type*} {v u x : V} {E F : Finset (Sym2 V)} {S X : Finset V}
  {ζ : V → ℝ}

namespace Marks

theorem plain_prod (m : Marks w c z E ζ S v M L) (p : Regime w c z K)
    (h : ∀ x ∈ X, x ∉ S) : mono ζ X ∈ Set.Icc (0 : ℝ) 1 := by
  have hs : ∀ x ∈ X, ζ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rcases m.plain x (h x hx) with h | h
    · rw [h]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [h]
      exact ⟨p.field.le, p.strict.le⟩
  exact ⟨prod_nonneg (fun x hx => (hs x hx).1),
    by simpa [mono] using prod_le_prod₀ (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2)⟩

theorem large (m : Marks w c z E ζ S v M L) (p : Regime w c z K)
    (h : L + 1 ≤ X.card) : |mono ζ X| ≤ tailSize z K M L :=
  (m.budget p.field.le p.unit p.factor).mono_le p.unit p.field.le p.strict.le h

theorem positive (m : Marks w c z E ζ S v M L) (p : Regime w c z K)
    (hc : 0 < c) (X : Finset V) : 0 ≤ mono ζ X := by
  apply prod_nonneg
  intro x _
  by_cases hx : x ∈ S
  · rw [m.marked x hx]
    exact mul_nonneg (div_nonneg (add_nonneg hc.le p.edge.le) hc.le) p.field.le
  · rcases m.plain x hx with h | h
    · exact h.ge
    · exact p.field.le.trans h.ge

variable [Fintype V]

theorem close (hf : F ⊆ E) (hs : (cls (join ⊥ F) x).card < L + 1)
    (hu : u ∈ cls (join ⊥ F) x) : Within E L x u := by
  by_contra h
  exact hs.not_ge (separated_of_far h F hf (mem_cls.mp hu))

theorem single (m : Marks w c z E ζ S v M L) (p : Regime w c z K)
    (hf : F ⊆ E) (hs : (cls (join ⊥ F) x).card < L + 1) (hx : x ∈ S) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, mono ζ (cls (join ⊥ F) x) = (c + w) / c * a := by
  classical
  let X := cls (join ⊥ F) x
  have hi : x ∈ X := self_mem_cls
  have h := m.plain_prod p (X := X.erase x) fun y hy hys =>
    m.apart x hx y hys (mem_erase.mp hy).1.symm (close hf hs (mem_erase.mp hy).2)
  refine ⟨z * mono ζ (X.erase x), ⟨mul_nonneg p.field.le h.1,
    (mul_le_of_le_one_right p.field.le h.2).trans p.strict.le⟩, ?_⟩
  change mono ζ X = _
  rw [← mul_assoc, ← m.marked x hx]
  exact (mul_prod_erase X ζ hi).symm

theorem star (m : Marks w c z E ζ S v M L) (p : Regime w c z K) (hl : Light c z K M L) :
    Star c ⊥ E ζ := by
  rcases lt_or_gt_of_ne p.nonzero with hc | hc
  · refine Or.inl ⟨hc, fun F hf x => ?_⟩
    rcases le_or_gt (L + 1) (cls (join ⊥ F) x).card with h | h
    · exact (le_abs_self _).trans ((m.large p h).trans hl.1)
    by_cases ht : ∃ y ∈ cls (join ⊥ F) x, y ∈ S
    · obtain ⟨y, hy, hm⟩ := ht
      have he := cls_eq_iff.mpr (mem_cls.mp hy)
      rw [he] at h ⊢
      obtain ⟨a, ha, he⟩ := m.single p hf h hm
      rw [he]
      have hb : (c + w) / c ≤ 1 := (div_le_iff_of_neg hc).mpr (by linarith [p.edge])
      exact (mul_le_of_le_one_left ha.1 hb).trans ha.2
    · push Not at ht
      exact (m.plain_prod p ht).2
  · exact Or.inr ⟨hc, fun F _ x => m.positive p hc _⟩

theorem anchor (m : Marks w c z E ζ S v M L) (p : Regime w c z K)
    (hl : Light c z K M L) (hx : ζ x = 0 ∨ x ∈ S) : Anchor c ⊥ E ζ x := by
  rcases lt_or_gt_of_ne p.nonzero with hc | hc
  · let b := max 0 (max (-(c + w)) (-c * tailSize z K M L))
    have hb : 0 ≤ b := le_max_left _ _
    refine ⟨b, hb, max_lt zero_lt_one (max_lt (by linarith [p.lower]) hl.2), ?_⟩
    intro F hf
    rcases hx with hp | hm
    · have hz : mono ζ (cls (join ⊥ F) x) = 0 := prod_eq_zero self_mem_cls hp
      rwa [hz, mul_zero]
    rcases le_or_gt (L + 1) (cls (join ⊥ F) x).card with h | h
    · exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (m.large p h))
        (neg_nonneg.mpr hc.le)).trans ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨a, ha, he⟩ := m.single p hf h hm
    rw [he, ← mul_assoc, show -c * ((c + w) / c) = -(c + w) by field_simp [p.nonzero]]
    exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) ha.1).trans
      (mul_le_of_le_one_right hb ha.2)
  · exact ⟨0, le_rfl, zero_lt_one, fun _ _ => mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hc.le) (m.positive p hc _)⟩

end Marks

end TutteGrowth
