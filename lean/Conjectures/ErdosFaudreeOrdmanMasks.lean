import Conjectures.ErdosFaudreeOrdmanFiniteRange
import Conjectures.ErdosFaudreeOrdmanLabels
import Conjectures.ErdosFaudreeOrdmanCompact

/-! Use the same finite type space for every graph with q covering
cliques. A mask lists the covering cliques through a vertex. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Finset Filter ErdosFaudreeOrdmanCliqueRatio
open scoped Classical
noncomputable section

def masks (q : ℕ) (c : Fin q) : Finset (Finset (Fin q)) := univ.filter fun s => c ∈ s

variable {q n : ℕ}

theorem encoding (G : SimpleGraph (Fin n)) (hq : cc G = q) :
    ∃ f : Fin n → Finset (Fin q), ∀ u v, u ≠ v → (G.Adj u v ↔ meet (masks q) (f u) (f v)) := by
  obtain ⟨F,h,size⟩ := cc_spec G
  let e := Fintype.equivFinOfCardEq (show Fintype.card (↥F) = q by
    rw [Fintype.card_coe,size,hq])
  let f (v : Fin n) : Finset (Fin q) := univ.filter fun c => v ∈ (e.symm c).val
  have mem (v : Fin n) (c : Fin q) : f v ∈ masks q c ↔ v ∈ (e.symm c).val := by
    simp [masks,f]
  refine ⟨f,?_⟩
  intro u v ne
  constructor
  · intro adj
    obtain ⟨K,hK,a,b⟩ := h.2 u v adj
    refine ⟨e ⟨K,hK⟩,(mem _ _).mpr ?_,(mem _ _).mpr ?_⟩ <;> simp [a,b]
  rintro ⟨c,a,b⟩
  exact h.1 _ (e.symm c).property ((mem _ _).mp a) ((mem _ _).mp b) ne

theorem cost_of_plans {z : ℝ}
    (plans : ∀ x ∈ laws (Finset (Fin q)), Template (meet (masks q)) z x) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), cc G = q → (cp G:ℝ) < z*n^2 := by
  filter_upwards [uniform _ _ plans] with n cost
  intro G size
  obtain ⟨f,adj⟩ := encoding G size
  exact cost G f adj

theorem rate_bound (G : SimpleGraph (Fin n)) (hn : 0 < n) (hq : 0 < q) (size : cc G = q)
    {t : ℝ} (cost : (cp G:ℝ) < (t*q)*n^2) : rate G < t := by
  unfold rate
  rw [size,div_lt_iff₀ (by positivity)]
  exact cost.trans_eq (by ring)

end
end ErdosFaudreeOrdmanRectangle.Lift
