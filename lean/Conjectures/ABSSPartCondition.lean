import Conjectures.ABSSPartTest

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V]
    {L : V → V → Prop} {x u z : V} {S : Finset V} {T : Finset (Perm V)} {q : ℝ}

theorem room (hn : 5 ≤ Fintype.card V) (high : q ≤ 1) (a : cap L q)
    (non : (hit L x S T).Nonempty) (u : V) :
    (Fintype.card V : ℝ)/2 ≤ vol (free x u S) := by
  obtain ⟨σ,m⟩ := non
  have sub : S.image σ ⊆ nbr L (σ x) := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2 v hv⟩
  have lim := (vol_mono sub).trans (a _)
  rw [vol,card_image_of_injective _ σ.injective] at lim
  have eq : (free x u S).card + (insert x (insert u S)).card = Fintype.card V := by
    rw [free,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have bound : (insert x (insert u S)).card ≤ S.card + 1 + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add (card_insert_le _ _) le_rfl)
  have b : ((insert x (insert u S)).card:ℝ) ≤ S.card + 1 + 1 := by exact_mod_cast bound
  have c : vol (free x u S) + (insert x (insert u S)).card = (Fintype.card V:ℝ) := by
    unfold vol
    exact_mod_cast eq
  have p : (5:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right high (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

theorem shift_bound (hn : 5 ≤ Fintype.card V) (_nq : 0 ≤ q) (high : q ≤ 1)
    (a : cap L q) (h : Holds u T) (zx : z ≠ x) (zu : z ≠ u) (out : z ∉ S) :
    vol (hit L x (insert z S) T) ≤ q/5 * vol (hit L x S T) := by
  rcases (hit L x S T).eq_empty_or_nonempty with zero|non
  · have empty : hit L x (insert z S) T = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro σ m
      have p : σ ∈ hit L x S T :=
        mem_filter.mpr ⟨(mem_filter.mp m).1,fun i hi =>
          (mem_filter.mp m).2 i (mem_insert_of_mem hi)⟩
      rw [zero] at p
      exact notMem_empty _ p
    simp [empty,zero,vol]
  have bound := vol_cover (shift_cover (L:=L) h zx zu out)
  have fee (σ : Perm V) (_ : σ ∈ hit L x S T) :
      vol ((nbr L (σ x)).image (Prod.mk σ)) ≤ q * Fintype.card V / 10 :=
    (Nat.cast_le.mpr card_image_le).trans (a _)
  have cost := bound.trans (sum_le_sum fee)
  rw [vol,card_image_of_injective _ (shift_inj z),card_product,Nat.cast_mul,
    sum_const,nsmul_eq_mul] at cost
  have pos : 0 < (Fintype.card V:ℝ)/2 := by
    have p : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
    positivity
  apply le_of_mul_le_mul_right _ pos
  refine (mul_le_mul_of_nonneg_left (room hn high a non u) (vol_nonneg _)).trans ?_
  refine cost.trans ?_
  unfold vol
  exact le_of_eq (by ring)

theorem hit_bound (hn : 5 ≤ Fintype.card V) (nq : 0 ≤ q) (high : q ≤ 1)
    (a : cap L q) (h : Holds u T) (hx : x ∉ S) (hu : u ∉ S) :
    vol (hit L x S T) ≤ (q/5)^S.card * vol T := by
  induction S using Finset.induction_on with
  | empty => simp [hit]
  | @insert z S out ih =>
    rw [mem_insert,not_or] at hx hu
    rw [card_insert_of_notMem out,pow_succ',mul_assoc]
    exact (shift_bound hn nq high a h (Ne.symm hx.1) (Ne.symm hu.1) out).trans
      (mul_le_mul_of_nonneg_left (ih hx.2 hu.2) (by positivity))
end
end ABSS.Part
