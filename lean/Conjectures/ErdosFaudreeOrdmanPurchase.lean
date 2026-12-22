import Conjectures.ErdosFaudreeOrdmanProfiles

/-! Convert approximation by profile purchases into exact purchases.
Shrink a nearby purchase slightly. The strict margins on supported
entries then allow individual two-position profiles to fill the gaps. -/

namespace ErdosFaudreeOrdmanRectangle.Profiles
open Finset Filter Topology
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype I] {S : C → Finset I}

def symmetrize (S : C → Finset I) : (I → I → ℝ) →ₗ[ℝ] (I → I → ℝ) where
  toFun M := (1/2:ℝ) • ∑ i, ∑ j, M i j • edge S i j
  map_add' M N := by simp only [Pi.add_apply,add_smul,sum_add_distrib,smul_add]
  map_smul' t M := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← smul_sum,RingHom.id_apply]
    exact smul_comm _ _ _

theorem symmetrize_apply (S : C → Finset I) (M : I → I → ℝ) (i j : I) :
    symmetrize S M i j = if meet S i j then (M i j + M j i)/2 else 0 := by
  let G (a b : I) := if meet S a b then M a b else 0
  have aux (a b : I) : M a b • edge S a b =
      G a b • unit a b + G a b • unit b a := by
    by_cases hm : meet S a b <;> simp [G,edge,hm,smul_add]
  have swap : meet S j i ↔ meet S i j := by simp only [meet,and_comm]
  change ((1/2:ℝ) • ∑ a, ∑ b, M a b • edge S a b) i j = _
  have pick (a b : I) : (∑ r, ∑ s, G r s * unit r s a b) = G a b := by
    rw [sum_eq_single a]
    · simp [unit]
    · intro r _ hr
      simp [unit,hr]
    · simp
  have rev (a b : I) : unit b a i j = unit a b j i := by simp only [unit,and_comm]
  simp only [aux,Pi.smul_apply,Finset.sum_apply,Pi.add_apply,smul_eq_mul,sum_add_distrib]
  rw [pick]
  have second : (∑ a, ∑ b, G a b * unit b a i j) = G j i := by
    simp_rw [rev]
    exact pick j i
  rw [second]
  unfold G
  rw [swap]
  split <;> ring

theorem symmetrize_edge (S : C → Finset I) (a b : I) :
    symmetrize S (edge S a b) = edge S a b := by
  ext i j
  rw [symmetrize_apply]
  by_cases hs : meet S a b
  · have hj : ¬meet S i j → ¬(a = i ∧ b = j) ∧ ¬(b = i ∧ a = j) := by
      intro hn
      constructor
      · rintro ⟨rfl,rfl⟩
        exact hn hs
      · rintro ⟨rfl,rfl⟩
        exact hn (by simpa only [meet,and_comm] using hs)
    rw [edge,ite_eq_left hs]
    by_cases h : meet S i j
    · simp only [ite_eq_left h,Pi.add_apply,unit,and_comm]
      ring
    · simp [h,unit,(hj h).1,(hj h).2]
  · simp [edge,hs]

theorem Buys.fixed {M : I → I → ℝ} {t : ℝ} (h : Buys S M t) : symmetrize S M = M := by
  induction h with
  | free => exact map_zero _
  | one =>
    simp only [supply,map_smul,map_sum]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      split
      · exact map_zero _
      · exact symmetrize_edge _ _ _
  | add _ _ hi hj => rw [map_add,hi,hj]
  | scale _ _ ih => rw [map_smul,ih]

theorem demand_apply (S : C → Finset I) (x : I → ℝ) (i j : I) :
    demand S x i j = if meet S i j then x i*x j else 0 := by
  change symmetrize S (fun a b => x a * x b) i j = _
  rw [symmetrize_apply]
  split <;> ring

theorem demand_fixed (S : C → Finset I) (x : I → ℝ) :
    symmetrize S (demand S x) = demand S x := by
  simp only [demand,map_smul,map_sum,symmetrize_edge]

omit [Fintype I] in
theorem Buys.sum {A : Type} [Fintype A] {M : A → I → I → ℝ} {t : A → ℝ}
    (h : ∀ i, Buys S (M i) (t i)) : Buys S (∑ i, M i) (∑ i, t i) := by
  have aux (s : Finset A) : Buys S (∑ i ∈ s, M i) (∑ i ∈ s, t i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Buys.free (S:=S) (le_refl (0:ℝ)))
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact (h i).add ih
  exact aux univ

def cost (M : I → I → ℝ) := (1/2:ℝ) * ∑ i, ∑ j, M i j

theorem fill (S : C → Finset I) {M : I → I → ℝ} (h : ∀ i j, 0 ≤ M i j) :
    Buys S (symmetrize S M) (cost M) := by
  have hh (i j : I) : Buys S (M i j • edge S i j) (M i j) := by
    simpa using (buy_edge S i j).scale (h i j)
  exact (Buys.sum fun i => Buys.sum (hh i)).scale (by norm_num : (0:ℝ) ≤ 1/2)

theorem cost_le (S : C → Finset I) {x : I → ℝ} (hx : ∀ i, 0 < x i)
    (sx : ∑ i, x i = 1) : cost (demand S x) ≤ 1/2 := by
  have le : (∑ i, ∑ j, demand S x i j) ≤ ∑ i, ∑ j, x i * x j := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [demand_apply]
    split
    · exact le_rfl
    · exact (mul_pos (hx i) (hx j)).le
  simp only [← mul_sum,sx,mul_one] at le
  unfold cost
  linarith

end
end ErdosFaudreeOrdmanRectangle.Profiles
