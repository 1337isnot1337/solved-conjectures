import Conjectures.MooreRootsChoice

namespace MooreGap.Cage.Graph
open Finset Roots
open scoped Classical
noncomputable section

def Apart (δ : ℝ) : Prop :=
  ∀ i j : Fin 256, i ≠ j → 2*δ ≤ |alpha i - alpha j|

theorem separated (k : ℕ) [NeZero k] : ∃ δ : ℝ, 0 < δ ∧
    ∀ i j : Fin k, i ≠ j → 2*δ ≤ |alpha i - alpha j| := by
  let f (ij : Fin k × Fin k) :=
    if ij.1 = ij.2 then (1:ℝ) else |alpha ij.1 - alpha ij.2|
  obtain ⟨ij,_,best⟩ := exists_min_image univ f univ_nonempty
  have pos : 0 < f ij := by
    unfold f
    split
    · exact one_pos
    next ne => exact abs_pos.mpr (sub_ne_zero.mpr (fun h => ne (alpha_injective k h)))
  refine ⟨f ij / 2, by positivity, ?_⟩
  intro i j ne
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (best (i,j) (mem_univ _)).trans_eq ?_
  change (if i = j then 1 else |alpha i - alpha j|) = _
  rw [ite_eq_right ne]

theorem apart : ∃ δ : ℝ, 0 < δ ∧ Apart δ := separated 256

variable {V : Type} [Fintype V]

def block (x : V → ℝ) (ε : ℝ) (i : Fin 256) :=
  univ.filter fun v => |x v - alpha i| ≤ ε

def countAt (x : V → ℝ) (a : ℝ) := (univ.filter fun v => x v = a).card

def hits (x : V → ℝ) := univ.filter fun v => p 256 (x v) = 0

variable [DecidableEq V]

def band (x : V → ℝ) (ε : ℝ) := univ.biUnion (block x ε)

theorem in_band {x : V → ℝ} {ε : ℝ} {v : V} :
    v ∈ band x ε ↔ ∃ i : Fin 256, |x v - alpha i| ≤ ε := by
  simp [band,block]

theorem band_card (x : V → ℝ) {δ ε : ℝ} (sep : Apart δ) (small : ε < δ) :
    (band x ε).card = ∑ i, (block x ε i).card := by
  apply card_biUnion
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have l := (mem_filter.mp hv).2
  have r := (mem_filter.mp hw).2
  have h := abs_sub (x v - alpha j) (x v - alpha i)
  rw [sub_sub_sub_cancel_left] at h
  linarith [sep i j ne]

theorem hits_zero (x : V → ℝ) : hits x = band x 0 := by
  ext v
  rw [in_band]
  simp only [hits,mem_filter,mem_univ,true_and,abs_nonpos_iff,sub_eq_zero]
  constructor
  · exact fun h => ⟨_,all_roots (by decide) h⟩
  · rintro ⟨i,eq⟩
    rw [eq,root]

theorem hits_card (x : V → ℝ) :
    (hits x).card = ∑ i : Fin 256, countAt x (alpha i) := by
  obtain ⟨δ,pos,sep⟩ := apart
  rw [hits_zero,band_card x sep pos]
  simp only [block,countAt,abs_nonpos_iff,sub_eq_zero]

theorem hits_sub (x : V → ℝ) {ε : ℝ} (nn : 0 ≤ ε) : hits x ⊆ band x ε := by
  rw [hits_zero]
  intro v hv
  obtain ⟨i,hi⟩ := in_band.mp hv
  exact in_band.mpr ⟨i,hi.trans nn⟩

end
end MooreGap.Cage.Graph
