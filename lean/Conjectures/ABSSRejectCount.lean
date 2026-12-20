import Conjectures.ABSSRejectSource
import Conjectures.ABSSRejectHybrid

namespace ABSS.Reject
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}
variable {L : Cell V → Cell V → Prop} {U : Finset (Cell V)} {θ H u γ : ℝ}

def badRows (P : V → V → ℝ) (L : Cell V → Cell V → Prop) (U : Finset (Cell V))
    (x : V → Option V) := (rejects P L U x).image Prod.fst

omit [Fintype V] in
theorem badRows_card (P : V → V → ℝ) (L : Cell V → Cell V → Prop) (U : Finset (Cell V))
    (x : V → Option V) : (badRows P L U x).card = (rejects P L U x).card := by
  refine card_image_of_injOn ?_
  intro a ha b hb e
  have p := (mem_filter.mp ha).2.1.1
  have q := (mem_filter.mp hb).2.1.1
  change a.1 = b.1 at e
  rw [e] at p
  exact Prod.ext e (Option.some.inj (p.symm.trans q))

def crosses (P : V → V → ℝ) (L : Cell V → Cell V → Prop) (U : Finset (Cell V))
    (x y : V → Option V) (z : V) (r : V → Bool) : Prop :=
  hit P (target P L U (mix r y x)) z (mix r x y z)

def captured (P : V → V → ℝ) (L : Cell V → Cell V → Prop) (U : Finset (Cell V))
    (x y : V → Option V) (r : V → Bool) : ℝ :=
  ∑ z ∈ badRows P L U x, if crosses P L U x y z r then 1 else 0

omit [Fintype V] in
theorem captured_card (P : V → V → ℝ) (L : Cell V → Cell V → Prop) (U : Finset (Cell V))
    (x y : V → Option V) (r : V → Bool) :
    captured P L U x y r ≤ (rejects P L U x).card := by
  refine le_trans (b:=∑ _z ∈ badRows P L U x, (1:ℝ)) ?_ ?_
  · exact sum_le_sum fun _ _ => by split <;> simp
  simp [badRows_card]

theorem captured_source (P : V → V → ℝ) (L : Cell V → Cell V → Prop)
    (U : Finset (Cell V)) (x y : V → Option V) (r : V → Bool) :
    captured P L U x y r ≤ source P L U (mix r x y) (mix r y x) := by
  unfold source captured crosses
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by split <;> simp)

theorem crosses_chance {x : V → Option V} {z : V} (hz : z ∈ badRows P L U x)
    (y : V → Option V) : 1/4 ≤ chance (law fair) (crosses P L U x y z) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨hu,pa,c,ne,e,pc⟩ := mem_filter.mp ha
  rw [← fair_split a.1 c.1 ne]
  refine chance_mono fair_pos fun r hr => ?_
  refine ⟨a.2,?_,hu,c.1,c.2,?_,e⟩
  · simpa only [mix,hr.1,ite_true] using pa
  · simpa [mix,hr.2] using pc

theorem captured_mean (P : V → V → ℝ) (L : Cell V → Cell V → Prop)
    (U : Finset (Cell V)) (x y : V → Option V) :
    (rejects P L U x).card / (4:ℝ) ≤ avg (law fair) (captured P L U x y) := by
  unfold captured
  rw [avg_sum _ _ (fun z r => if crosses P L U x y z r then (1:ℝ) else 0)]
  refine le_trans (b:=∑ _z ∈ badRows P L U x, (1:ℝ)/4) ?_ ?_
  · simp [badRows_card,div_eq_mul_inv]
  exact sum_le_sum fun z hz => (crosses_chance hz y).trans_eq (chance_eq _ _)

end
end ABSS.Reject
