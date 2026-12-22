import Conjectures.ABSSLabelDefs
import Conjectures.ABSSLabelLocal
import Conjectures.ABSSDrawDefs

/-! The events for blocks with a common parent can be grouped using only that parent and its neighbors. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}
  {π : V → (V → V) → ℝ}

def read (G : Board V) (A : V) := insert A (univ.filter (G.linked A))

@[simp] theorem mem_read {A D : V} : D ∈ read G A ↔ D = A ∨ G.linked A D := by
  simp [read]

theorem read_sym (G : Board V) (x y : V) (h : x ∈ read G y) : y ∈ read G x := by
  rw [mem_read] at h ⊢
  rcases h with eq | ⟨u,hu,v,hv,e⟩
  · exact Or.inl eq.symm
  exact Or.inr ⟨v,hv,u,hu,G.rs e⟩

theorem read_size (sh : Shape G B d Q) (A : V) :
    ((read G A).card:ℝ) ≤ 2*B*d+1 := by
  let W (x : V) := (univ.filter (G.R x)).image G.g
  have sub : univ.filter (G.linked A) ⊆ (G.group A).biUnion W := by
    intro D m
    obtain ⟨_,u,hu,v,hv,e⟩ := mem_filter.mp m
    exact mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩,G.mem_group.mp hv⟩⟩
  have bd : ((univ.filter (G.linked A)).card:ℝ) ≤ 2*B*d := calc
    _ ≤ ((∑ x ∈ G.group A, (W x).card:ℕ):ℝ) :=
      Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _ ∈ G.group A, d := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun x _ => (Nat.cast_le.mpr card_image_le).trans (sh.degree x)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (sh.small _) sh.d0
  apply le_trans (Nat.cast_le.mpr (card_insert_le _ _))
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left bd _

def Law (S : State G) (π : V → (V → V) → ℝ) :=
  ∀ A, Draw.Matching (S.part false A) (S.part true A) (π A)

theorem select (ready : Ready S B d Q p K e) (budget : Budget B d Q p K b C)
    (draw : Law S π)
    (test : V → (V → V → V) → Prop)
    (loc : ∀ z ω η, (∀ j ∈ read G (G.g z), ω j = η j) → (test z ω ↔ test z η))
    (rare : ∀ z, chance (law π) (test z) ≤ (4*B+1)*risk b C K) :
    ∃ ω, (∀ z, π z (ω z) ≠ 0) ∧ ∀ z, ¬test z ω := by
  let bad (A : V) (ω : V → V → V) := ∃ z ∈ G.group A, test z ω
  have nn := fun z => (draw z).nn
  have Bp := budget.pB
  have dp := ready.sh.d0
  have rp : 0 < risk b C K := Real.exp_pos _
  have cost (A) : chance (law π) (bad A) ≤ (2*B)*((4*B+1)*risk b C K) := by
    refine ((chance_exists (law_nonneg nn) (G.group A) test).trans
      (sum_le_sum (fun z _ => rare z))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ready.sh.small _) (by positivity)
  have eq (A) (ω η : V → V → V) (same : ∀ j ∈ read G A, ω j = η j) : bad A ω ↔ bad A η := by
    exact exists_congr fun z => and_congr_right fun hz =>
      loc z ω η (by rw [G.mem_group.mp hz]; exact same)
  obtain ⟨ω,live,ok⟩ := simultaneous nn (fun z => (draw z).one) (read G)
    (by intro i; simp) (read_sym G) (read_size ready.sh) (by positivity)
    bad eq cost (by positivity) (by linarith only [budget.rare])
  exact ⟨ω,live,fun z fail => ok (G.g z) ⟨z,G.mem_group.mpr rfl,fail⟩⟩

end
end ABSS.Label
