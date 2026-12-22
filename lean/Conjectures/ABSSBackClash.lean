import Conjectures.ABSSDriftLine

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)
variable (ω : V → Option V)

def returned (b : Bool) (x : V) :=
  A.avail ω b x ∧ probed A.P (atIndex b x) ω

def extras := S.cells.filter fun c => A.returned ω false c.1 ∨ A.returned ω true c.2

theorem target_in {a c : Cell V} (hc : c ∈ S.clash a) :
    c.2 ∈ S.foes a.2 (G.g c.1) := by
  obtain ⟨u,e⟩ := S.mem_clash.mp hc
  exact mem_filter.mpr ⟨G.mem_pool.mpr ⟨u.2.1,u.2.2.symm⟩,e.2⟩

theorem target_size {a : Cell V} (v : S.allowed a) {y : V} (hy : y ∈ S.neighbors a.1) :
    ((S.foes a.2 (G.g y)).card:ℝ) ≤ A.Q := by
  have g : G.linked (G.g a.2) (G.g y) :=
    ⟨a.1,G.mem_group.mpr v.2.2,y,G.mem_group.mpr rfl,(mem_filter.mp hy).2⟩
  apply size_le (A.sh.forb a.2 _ g)
  intro i hi
  obtain ⟨u,l⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨G.mem_group.mpr (G.mem_pool.mp u).2,l⟩

theorem extras_clash {γ : ℝ} (h : A.Good γ ω) (n : 0 ≤ γ)
    {a : Cell V} (v : S.allowed a) :
    ((S.clash a ∩ A.extras ω).card:ℝ) ≤ 2*γ*A.d*A.Q := by
  let rows := (A.back ω false (S.neighbors a.1)).biUnion fun y =>
    (S.foes a.2 (G.g y)).image (Prod.mk y)
  let cols := (S.neighbors a.1).biUnion fun y =>
    (A.back ω true (S.foes a.2 (G.g y))).image (Prod.mk y)
  have nr : ((S.neighbors a.1).card:ℝ) ≤ A.d :=
    size_le (A.sh.degree _) (fun _ e => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2⟩)
  have hr : (rows.card:ℝ) ≤ γ*A.d*A.Q := by
    apply le_trans (Nat.cast_le.mpr (card_biUnion_le))
    rw [Nat.cast_sum]
    apply (sum_le_sum (g:=fun _ => A.Q) fun y hy =>
      (Nat.cast_le.mpr card_image_le).trans (A.target_size v (mem_filter.mp hy).1)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h.degree _ v.1).2 A.sh.q0
  have hc : (cols.card:ℝ) ≤ A.d*(γ*A.Q) := by
    apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum]
    have l (y : V) (hy : y ∈ S.neighbors a.1) :
        (((A.back ω true (S.foes a.2 (G.g y))).image (Prod.mk y)).card:ℝ) ≤ γ*A.Q := by
      have e : G.linked (G.g a.2) (G.g y) :=
        ⟨a.1,G.mem_group.mpr v.2.2,y,G.mem_group.mpr rfl,(mem_filter.mp hy).2⟩
      exact (Nat.cast_le.mpr card_image_le).trans (h.forb _ v.2.1 _ e).2
    apply (sum_le_sum l).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right nr (mul_nonneg n A.sh.q0)
  rw [show 2*γ*A.d*A.Q = γ*A.d*A.Q + A.d*(γ*A.Q) by ring]
  refine union_size hr hc ?_
  intro c hc
  obtain ⟨u,w⟩ := mem_inter.mp hc
  obtain ⟨l,e⟩ := S.mem_clash.mp u
  have y : c.1 ∈ S.neighbors a.1 := mem_filter.mpr ⟨l.1,e.1⟩
  have i := target_in u
  rcases (mem_filter.mp w).2 with k|k
  · exact Or.inl (mem_biUnion.mpr ⟨c.1,mem_filter.mpr ⟨y,k⟩,mem_image.mpr ⟨c.2,i,rfl⟩⟩)
  · exact Or.inr (mem_biUnion.mpr ⟨c.1,y,mem_image.mpr ⟨c.2,mem_filter.mpr ⟨i,k⟩,rfl⟩⟩)

end Round

end
end ABSS
