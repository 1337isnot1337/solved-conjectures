import Conjectures.FourierCircuitProduct

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

namespace Circuits
open ABSS Module Real
variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
variable {H : Finset G} {D : Submodule (ZMod 2) G} {p a : ℝ}

def fails (H : Finset G) (D : Submodule (ZMod 2) G) (ω : G → Bool) :=
  ¬ D ≤ Submodule.span (ZMod 2) (sample H ω : Set G)

structure Safe (H : Finset G) (p a : ℝ) (D : Submodule (ZMod 2) G) : Prop where
  inside : D ≤ Submodule.span (ZMod 2) (H : Set G)
  failure : chance (draw p) (fails H D) ≤ (finrank (ZMod 2) D:ℝ)*exp (-(a*p^7))

omit [Fintype G] [DecidableEq G] in
theorem space_bound (h : D ≤ Submodule.span (ZMod 2) (H : Set G)) :
    finrank (ZMod 2) D ≤ H.card :=
  (Submodule.finrank_mono h).trans (finrank_span_finset_le_card H)

theorem safe_zero (H : Finset G) (p a : ℝ) : Safe H p a ⊥ := by
  refine ⟨bot_le,?_⟩
  simp [chance_eq,avg,fails]

theorem Safe.cost (h : Safe H p a D) (lp : 0 ≤ p) (up : p ≤ 1)
    (bound : H.card*exp (-(a*p^7)) ≤ 1/2) :
    (finrank (ZMod 2) D:ℝ) ≤ 2*(H.card*p) := by
  have lim : chance (draw p) (fails H D) ≤ 1/2 := h.failure.trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (space_bound h.inside))
      (exp_pos _).le).trans bound)
  let d : ℝ := finrank (ZMod 2) D
  have main : d ≤ avg (draw p) (fun ω => ((sample H ω).card:ℝ) +
      (if fails H D ω then d else 0)) := by
    apply le_trans (avg_const (draw_sum (G:=G) p) d).symm.le
    refine avg_mono (draw_nn lp up) fun ω => ?_
    by_cases bad : fails H D ω
    · simp [bad]
    rw [ite_eq_right bad,add_zero]
    exact Nat.cast_le.mpr (space_bound (not_not.mp bad))
  rw [avg_add,sample_mean,avg_indicator] at main
  change d ≤ _
  linarith only [main,mul_le_mul_of_nonneg_left lim (show 0 ≤ d by unfold d; positivity)]

theorem safe_max (H : Finset G) (p a : ℝ) :
    ∃ D : Submodule (ZMod 2) G, Safe H p a D ∧
      ∀ E : Submodule (ZMod 2) G, Safe H p a E → finrank (ZMod 2) E ≤ finrank (ZMod 2) D := by
  let I := (range (H.card+1)).filter fun k =>
    ∃ E : Submodule (ZMod 2) G, Safe H p a E ∧ finrank (ZMod 2) E = k
  have mem {E : Submodule (ZMod 2) G} (h : Safe H p a E) : finrank (ZMod 2) E ∈ I :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (space_bound h.inside)),E,h,rfl⟩
  have non : I.Nonempty := ⟨_,mem (safe_zero H p a)⟩
  obtain ⟨D,h,e⟩ := (mem_filter.mp (I.max'_mem non)).2
  exact ⟨D,h,fun _ k => e.symm ▸ le_max' I _ (mem k)⟩


end Circuits
end
end FourierDim
