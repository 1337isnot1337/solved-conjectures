import Conjectures.CillerueloQuasiSidon.PlaneStage
import Conjectures.CillerueloQuasiSidon.StageInject

/-!
# Plane offsets in the coordinates of a pair of labels (planes.md)

`simultaneous_projection` gives one offset for a mark of label `i` whose coordinates in the basis
`(d_i, d_j)` follow a prescribed target `θ j` for every partner `j ≠ i`. The decoding theorems of
this module (`instage_inj`, `cross_inj`) state their offset hypotheses with the coordinate map
`crd` of `StageInject`. This file converts one into the other, with the order of the basis
exchangeable.

* `dirZ P d i`: the direction `d i` of `simultaneous_projection` reduced modulo `P`.
* `crd_swap`: the coordinates in the basis `(v, u)` are those in `(u, v)` exchanged.
* `exists_plane_offsets`: for `n` directions and `ρ > 0` there are directions and a bound `P₀`
  such that for every prime `P ≥ P₀` the directions are pairwise independent and every label
  `l < n` and every family of targets `θ j` has an offset whose `crd (dirZ l) (dirZ j)`
  coordinates are within `ρ` of `θ j`, for all `j ≠ l`.
* `offset_swapped`: the same offset read in the basis `(d_j, d_l)`: the coordinates are within
  `ρ` of the exchanged target.

Together with a choice of the target `θ j` for each partner `j` (the roles `X` or `Y` inside a
stage, the targets `(z + τ, 0)` and `(0, z')` across a change of stage, with the partner
directions of the three stage classes disjoint) this is the "choice of targets for each partner"
of planes.md.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The direction `d i` reduced modulo `P`. -/
def dirZ (P : ℕ) (d : ℕ → ℤ × ℤ) (i : ℕ) : ZMod P × ZMod P :=
  (((d i).1 : ℤ), ((d i).2 : ℤ))

section

variable {P : ℕ} [Fact P.Prime]

lemma det2_dirZ (d : ℕ → ℤ × ℤ) (i j : ℕ) :
    det2 (dirZ P d i) (dirZ P d j) =
      (((d i).1 * (d j).2 - (d i).2 * (d j).1 : ℤ) : ZMod P) := by
  simp [det2, dirZ]

/-- The coordinates in the exchanged basis are the exchanged coordinates. -/
lemma crd_swap {u v : ZMod P × ZMod P} (h : det2 u v ≠ 0) (p : ZMod P × ZMod P) :
    crd v u p = ((crd u v p).2, (crd u v p).1) := by
  have h' : det2 v u ≠ 0 := by
    intro h0; apply h; unfold det2 at h0 ⊢; linear_combination -h0
  apply crd_of_eq h'
  have := crd_spec h p
  conv_lhs => rw [this]
  ext <;> simp <;> ring

/-- The coordinates in the basis `(u, v)` follow a prescribed target. -/
lemma crd_near {u v : ZMod P × ZMod P} (h : det2 u v ≠ 0) (p : ZMod P × ZMod P) (θ : ℝ × ℝ)
    (ρ : ℝ)
    (hp : ∀ α β : ZMod P, p = (α * u.1 + β * v.1, α * u.2 + β * v.2) →
      Near ((α.val : ℝ) / P - θ.1) ρ ∧ Near ((β.val : ℝ) / P - θ.2) ρ) :
    Near (((crd u v p).1.val : ℝ) / P - θ.1) ρ ∧ Near (((crd u v p).2.val : ℝ) / P - θ.2) ρ :=
  hp _ _ (crd_spec h p)

end

/-- **Offsets in the coordinates of a pair of labels.** See the module docstring. -/
theorem exists_plane_offsets (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ d : ℕ → ℤ × ℤ, ∃ P₀ : ℕ, ∀ (P : ℕ) [Fact P.Prime], P₀ ≤ P →
      (∀ i < n, ∀ j < n, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0) ∧
      ∀ l < n, ∀ θ : ℕ → ℝ × ℝ, ∃ v : ZMod P × ZMod P, ∀ j < n, j ≠ l →
        Near (((crd (dirZ P d l) (dirZ P d j) v).1.val : ℝ) / P - (θ j).1) ρ ∧
        Near (((crd (dirZ P d l) (dirZ P d j) v).2.val : ℝ) / P - (θ j).2) ρ := by
  obtain ⟨d, P₀, hd⟩ := simultaneous_projection n ρ hρ
  refine ⟨d, P₀, fun P _ hP0 => ?_⟩
  have hP : P.Prime := Fact.out
  obtain ⟨hdet, hv⟩ := hd P hP hP0
  have hdet' : ∀ i < n, ∀ j < n, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0 := by
    intro i hi j hj hij
    rw [det2_dirZ]; exact hdet i hi j hj hij
  refine ⟨hdet', fun l hl θ => ?_⟩
  obtain ⟨v, hv'⟩ := hv l hl θ
  refine ⟨v, fun j hj hjl => ?_⟩
  exact crd_near (hdet' l hl j hj (Ne.symm hjl)) v (θ j) ρ (fun α β h => hv' j hj hjl α β h)

/-- The offset of `exists_plane_offsets` in the basis `(d_j, d_l)`. -/
lemma offset_swapped {P : ℕ} [Fact P.Prime] {d : ℕ → ℤ × ℤ} {l j : ℕ}
    (hdet : det2 (dirZ P d l) (dirZ P d j) ≠ 0) (v : ZMod P × ZMod P) (θ : ℝ × ℝ) (ρ : ℝ)
    (h : Near (((crd (dirZ P d l) (dirZ P d j) v).1.val : ℝ) / P - θ.1) ρ ∧
        Near (((crd (dirZ P d l) (dirZ P d j) v).2.val : ℝ) / P - θ.2) ρ) :
    Near (((crd (dirZ P d j) (dirZ P d l) v).1.val : ℝ) / P - θ.2) ρ ∧
      Near (((crd (dirZ P d j) (dirZ P d l) v).2.val : ℝ) / P - θ.1) ρ := by
  rw [crd_swap hdet]
  exact ⟨h.2, h.1⟩

end CillerueloQuasiSidon
