import Conjectures.UlamMomentPlace
import Conjectures.UlamMomentJoint

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r : ℕ} {p : Pattern r} {u v : ℝ} {M L : Link n}

def requested (s : Sample n r) (d : Option (Fin r) × Option (Fin r)) (e : Fin n × Fin n) :=
  (∀ i, d.1 = some i → e.1 = (s i).1) ∧ (∀ i, d.2 = some i → e.2 = (s i).2)

theorem request_bound (m : Limits L u v) (s : Sample n r)
    (d : Option (Fin r) × Option (Fin r)) :
    prob (fun w : ↥L => requested s d w.val) ≤ cost u v u d := by
  have _ := m.live.to_subtype
  rcases d with ⟨_|i,_|j⟩
  · exact prob_le_one _
  · exact (prob_mono (fun _ h => h.2 j rfl)).trans (m.prob_right _)
  · exact (prob_mono (fun _ h => h.1 i rfl)).trans (m.prob_left _)
  rw [cost,ite_self]
  exact (prob_mono (F:=fun w : ↥L => w.val = ((s i).1,(s j).2))
    (fun _ h => Prod.ext (h.1 i rfl) (h.2 j rfl))).trans (prob_cell m _)

theorem conditional (m : Limits L u v) (s : Sample n r) (p : Pattern r) :
    prob (fun z : Fin r → ↥L => Exact p s (actual z)) ≤ weight u v u p := by
  have _ := m.live.to_subtype
  let E (j : Fin r) (w : ↥L) := requested s (p j) w.val
  have sub (z : Fin r → ↥L) (e : Exact p s (actual z)) :
      ∀ j ∈ univ, E j (z j) :=
    fun j _ => ⟨fun i => (e.1 j i).mp,fun i => (e.2 j i).mp⟩
  refine (prob_mono sub).trans ?_
  rw [prob_all univ E,weight,weight_product]
  exact prod_le_prod₀ (fun j _ => prob_nonneg _) (fun j _ => request_bound m s _)

theorem corr_le (a : M.Nonempty) (m : Limits L u v) (p : Pattern r) :
    corr M L p ≤ weight u v u p := by
  have _ := a.to_subtype
  rw [corr_eq]
  refine (avg_mono (fun w => conditional m (actual w) p)).trans (avg_const _).le

theorem limits_weight_nn (m : Limits M u v) (p : Pattern r) : 0 ≤ weight u v u p := by
  have := m.upos
  have := m.vpos
  unfold weight
  positivity

theorem required_edge {s : Sample n r} {z : Fin r → ↥L} (e : Exact p s (actual z))
    {j i k : Fin r} (h : p j = (some i,some k)) :
    ((s i).1,(s k).2) ∈ L := by
  have a := (e.1 j i).mp (congrArg Prod.fst h)
  have b := (e.2 j k).mp (congrArg Prod.snd h)
  exact (show (z j).val = ((s i).1,(s k).2) from Prod.ext a b) ▸ (z j).property

theorem corr_event (m : Limits L u v) (p : Pattern r)
    (E : (Fin r → ↥M) → Prop)
    (inc : ∀ w z, Exact p (actual w) (actual (M:=L) z) → E w) :
    corr M L p ≤ weight u v u p * prob E := by
  have _ := m.live.to_subtype
  rw [corr_eq,prob,← avg_mul]
  apply avg_mono
  intro w
  by_cases h : E w
  · rw [ite_eq_left h,mul_one]
    exact conditional m _ _
  have no (z : Fin r → ↥L) : ¬ Exact p (actual w) (actual z) :=
    fun e => h (inc w z e)
  simp [prob,no,h,avg_const]

end
end Ulam.Moment
