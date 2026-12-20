import Conjectures.ABSSLabelEvent

/-! Independent bijections on the parent groups induce a partition of the labels with the required mass and conflict bounds. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}

theorem partition (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C) :
    ∃ h : V → V,
      (∀ z, Block (fiber S.X g z) (fiber S.I h z) (fun x i => S.w (x,i)) b K) ∧
      (∀ z, ∑ t, (pairs G.R (fiber S.X g z) (fiber S.X g t):ℝ) *
        pairs G.L (fiber S.I h z) (fiber S.I h t) ≤ b^2/(100000*K^2)) ∧
      ∀ i ∈ S.I, G.g (h i) = G.g i := by
  choose p' draws using fun A => Draw.matching (ready.balanced A)
  have draw : Law S p' := draws
  obtain ⟨ω,pos,ok⟩ := select ready budget draw _ (event_reads r K)
    (event_rare ready r budget draw)
  have live := draw.live pos
  obtain ⟨h,labels⟩ := r.labels live
  refine ⟨h,?_,?_,?_⟩
  · intro z
    rw [labels]
    exact test_pass ready r live (fun u => ok z (Or.inl u))
  · intro z
    simp_rw [labels]
    exact load_ok r budget live z (le_of_not_gt (fun u => ok z (Or.inr u)))
  intro i hi
  have mem : i ∈ J S g ω (h i) := by
    rw [← labels]
    exact mem_fiber.mpr ⟨hi,rfl⟩
  exact (G.mem_pool.mp (r.Jsub live _ mem)).2.symm

end
end ABSS.Label
