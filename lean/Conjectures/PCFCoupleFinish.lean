import Conjectures.PCFCoupleConcentration
import Conjectures.PCFCoupleTest

/-! Singleton lower tail at the cutoff, for a test covered by
the rigid blocks, with all schedule and stage exceptions in E. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}

theorem Coupling.bound (h : Coupling N A Q a I B f σ q T E)
    (ha : 0 < a) (small : a ≤ 1/100) (pos : 0 < Q)
    (tiny : 1000000*(a+2*a*exp 2000000) ≤ 1/1000) :
    prob (fun ω => ((singles (stage N A f σ ω q) T).card:ℝ) < (T.card:ℝ)/20) ≤
      prob E + exp (-(T.card:ℝ)/10000000) + exp (-(T.card:ℝ)/10000000) +
        (T.card:ℝ)*(2*(Q:ℝ)+1)*exp (-(a^2)*Q/10) := by
  obtain ⟨L⟩ := chronology σ
  obtain ⟨M,sys⟩ := h.blocks.system
  let U := T ∩ I.biUnion B
  have cap (x : V) (hx : x ∈ U) : Q ≤ (M.colors x).card := by
    obtain ⟨j,hj,m⟩ := mem_biUnion.mp (mem_inter.mp hx).2
    rw [(sys j hj _ m).2,padded_size,h.lists]
    exact le_max_left _ _
  have hu : 99*T.card ≤ 100*U.card := by exact_mod_cast h.covered
  have ideal := M.lower L.order L.unique L.full U T.card Q (card_le_card inter_subset_left)
    hu h.short pos cap
  have actual := h.mismatch ha small pos tiny L sys
  refine (prob_mono ?_).trans (((prob_or _ _).trans
    (add_le_add actual ideal)).trans_eq (by ring))
  intro ω fail
  by_contra! none
  obtain ⟨⟨he,low⟩,high⟩ := none
  exact (not_lt.mpr (h.test L he low high)) fail

end
end PCF
