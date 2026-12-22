import Conjectures.ABSSPartTail

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V]
    {L : V → V → Prop} {x u z : V} {S : Finset V} {T : Finset (Perm V)} {q : ℝ}

def assigned (u v : V) : Finset (Perm V) := univ.filter fun σ : Perm V => σ u = v

theorem holds_all (u : V) : Holds u univ := fun _ _ _ _ _ _ => mem_univ _

theorem holds_assign (u v : V) : Holds u (assigned u v) := by
  intro σ m x y hx hy
  exact mem_filter.mpr ⟨mem_univ _,
    (exchange_other hx.symm hy.symm σ).trans (mem_filter.mp m).2⟩

theorem assigned_bound (u v : V) : vol (assigned u v) * Fintype.card V ≤
    Fintype.card (Perm V) := by
  have h := release_size u v (assigned u v) univ (fun _ m => (mem_filter.mp m).2)
  refine le_trans ?_ (show vol (((assigned u v) ×ˢ univ).image (release u)) ≤
      Fintype.card (Perm V) from Nat.cast_le.mpr (card_le_univ _))
  rw [h]
  simp only [vol,card_univ,le_refl]

theorem unconditioned (hn : 5 ≤ Fintype.card V) (nq : 0 ≤ q) (high : q ≤ 1)
    (a : cap L q) {b : ℝ} (lo : b ≤ vol S) (x : V) :
    vol (bad q L x S) ≤ risk q b * Fintype.card (Perm V) := by
  simpa only [inter_univ,vol,card_univ] using tail (x:=x) hn nq high a (holds_all x) lo

theorem label_tail (hn : 5 ≤ Fintype.card V) (nq : 0 ≤ q) (high : q ≤ 1)
    (a : cap L q) {b : ℝ} (lo : b ≤ vol S) (x y : V) (A : Finset V) :
    vol ((bad q L x S).filter fun σ : Perm V => y ∈ A.image σ) * Fintype.card V ≤
      vol A * (risk q b * Fintype.card (Perm V)) := by
  have sub : (bad q L x S).filter (fun σ : Perm V => y ∈ A.image σ) ⊆
      A.biUnion (fun u => bad q L x S ∩ assigned u y) := by
    intro σ m
    obtain ⟨z,h⟩ := mem_filter.mp m
    obtain ⟨u,v,k⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨u,v,mem_inter.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,k⟩⟩⟩
  refine (mul_le_mul_of_nonneg_right (vol_cover sub) (Nat.cast_nonneg _)).trans ?_
  rw [sum_mul]
  have h (u : V) (_ : u ∈ A) : vol (bad q L x S ∩ assigned u y) * Fintype.card V ≤
      risk q b * Fintype.card (Perm V) := by
    refine (mul_le_mul_of_nonneg_right (tail hn nq high a (holds_assign u y) lo)
      (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (assigned_bound _ _) (by unfold risk; positivity)
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]; rfl)
end
end ABSS.Part
