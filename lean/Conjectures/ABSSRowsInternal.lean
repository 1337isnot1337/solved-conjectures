import Conjectures.ABSSRowsTail
import Conjectures.ABSSPartImages

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {c d : ℝ} {u x z : V}
    {R : V → V → Prop} {T : Finset (Perm V)} {S : Finset V}

structure Sparse (R : V → V → Prop) (d : ℝ) : Prop where
  sym : ∀ {x y}, R x y → R y x
  irr : ∀ x, ¬ R x x
  deg : ∀ x, vol (nbr R x) ≤ d
  nonneg : 0 ≤ d
  few : 10*d ≤ Fintype.card V
  big : 5 ≤ Fintype.card V

def touch (R : V → V → Prop) (x z : V) (T : Finset (Perm V)) :=
  T.filter fun σ : Perm V => R (σ x) (σ z)

def collision (R : V → V → Prop) (S : Finset V) :=
  univ.filter fun σ : Perm V => ∃ x ∈ S, ∃ z ∈ S, R (σ x) (σ z)

theorem one_edge (h : Sparse R d) (t : Holds u T) (zx : z ≠ x) (zu : z ≠ u) :
    vol (touch R x z T) ≤ 2*d/Fintype.card V * vol T := by
  have d0 := h.nonneg
  have n : (0:ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr (show 0 < Fintype.card V from lt_of_lt_of_le (by decide) h.big)
  let q := 10*d/Fintype.card V
  have low : 0 ≤ q := by unfold q; positivity
  have high : q ≤ 1 := (div_le_one n).mpr h.few
  have g : cap R q := fun x => (h.deg _).trans_eq (by unfold q; field_simp)
  have a := hit_bound h.big low high g t (x:=x) (S:={z})
    (fun e => zx (mem_singleton.mp e).symm) (fun e => zu (mem_singleton.mp e).symm)
  have eq : q/5 = 2*d/Fintype.card V := by unfold q; ring
  simpa [hit,touch,eq] using a

theorem touch_bound (h : Sparse R d) (t : Holds u T) (x z : V) :
    vol (touch R x z T) ≤ 2*d/Fintype.card V * vol T := by
  by_cases zx : z = x
  · subst z
    have empty : touch R x x T = ∅ := by
      ext σ
      simp [touch,h.irr]
    rw [empty,vol,card_empty,Nat.cast_zero]
    have := h.nonneg
    unfold vol
    positivity
  by_cases a : z = u
  · have sub : touch R x z T ⊆ touch R z x T := fun _ m =>
      mem_filter.mpr ⟨(mem_filter.mp m).1,h.sym (mem_filter.mp m).2⟩
    exact (vol_mono sub).trans (one_edge h t (Ne.symm zx) (by subst z; exact Ne.symm zx))
  exact one_edge h t zx a

theorem collision_bound (h : Sparse R d) (t : Holds u T) (size : vol S ≤ c) :
    vol (collision R S ∩ T) ≤ (c*c*(2*d/Fintype.card V)) * vol T := by
  have sub : collision R S ∩ T ⊆ (S ×ˢ S).biUnion (fun p => touch R p.1 p.2 T) := by
    intro σ m
    obtain ⟨a,b⟩ := mem_inter.mp m
    obtain ⟨x,w,z,k,e⟩ := (mem_filter.mp a).2
    exact mem_biUnion.mpr ⟨(x,z),mem_product.mpr ⟨w,k⟩,mem_filter.mpr ⟨b,e⟩⟩
  refine (vol_cover sub).trans ((sum_le_sum (fun p _ => touch_bound h t p.1 p.2)).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,← mul_assoc]
  have := h.nonneg
  have m := vol_nonneg T
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (vol_nonneg S) size) (by positivity)) m
end
end ABSS.Rows
