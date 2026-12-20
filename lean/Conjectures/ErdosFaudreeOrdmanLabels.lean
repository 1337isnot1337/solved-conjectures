import Conjectures.ErdosFaudreeOrdmanExact
import Conjectures.ErdosFaudreeOrdmanPlan

/-! Edge incidence rows and the limiting label law. For a diagonal row
both the profile count and its target count both orientations. -/

namespace ErdosFaudreeOrdmanRectangle.Profiles
open Finset
open scoped Classical
noncomputable section

variable {I C : Type} {S : C → Finset I}

def Profile.pairs (p : Profile S) (i j : I) :=
  univ.filter fun t : p.V × p.V => t.1 ≠ t.2 ∧ p.labels t.1 = i ∧ p.labels t.2 = j

theorem Profile.count (p : Profile S) (i j : I) :
    p.edges i j = ((p.pairs i j).card:ℝ) := by
  let g (a b : p.V) : ℝ := if a ≠ b ∧ p.labels a = i ∧ p.labels b = j then 1 else 0
  have row (a b : p.V) :
      (if a = b then (0 : I → I → ℝ) else edge S (p.labels a) (p.labels b)) i j =
        g a b + g b a := by
    by_cases he : a = b
    · simp [he,g]
    · simp only [ite_eq_right he,edge,ite_eq_left (p.ok a b he),Pi.add_apply,unit,g,
        he,Ne.symm he,ne_eq,not_false_eq_true,true_and]
  have sumg : ∑ a, ∑ b, g a b = ((p.pairs i j).card : ℝ) := by
    rw [pairs,← sum_boole,Fintype.sum_prod_type]
  have rev : (∑ a, ∑ b, g b a) = ((p.pairs i j).card : ℝ) := sum_comm.trans sumg
  simp only [edges,supply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,row,sum_add_distrib,sumg,rev]
  ring

theorem Profile.pairs_comm (p : Profile S) (i j : I) :
    (p.pairs i j).card = (p.pairs j i).card := by
  apply card_bij (fun t _ => Prod.swap t)
  · rintro ⟨a,b⟩ h
    obtain ⟨ne,ha,hb⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,ne.symm,hb,ha⟩
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · rintro ⟨a,b⟩ h
    obtain ⟨ne,ha,hb⟩ := (mem_filter.mp h).2
    exact ⟨(b,a),mem_filter.mpr ⟨mem_univ _,ne.symm,hb,ha⟩,rfl⟩

variable {A : Type} [Fintype A] {x : I → ℝ} {p : A → Profile S} {b : A → ℝ}

def label (p : A → Profile S) (b : A → ℝ) (x : I → ℝ) (i j : I) (a : A) :=
  b a * ((p a).pairs i j).card / (x i * x j)

theorem labels (hx : ∀ i, 0 < x i) (hb : ∀ a, 0 < b a)
    (he : ∀ i j, (∑ a, b a * ((p a).pairs i j).card) = if meet S i j then x i*x j else 0)
    (i j : I) :
    (∀ a, 0 ≤ label p b x i j a) ∧
    (∀ a, label p b x i j a = label p b x j i a) ∧
    (∑ a, label p b x i j a) = if meet S i j then 1 else 0 := by
  refine ⟨fun a => div_nonneg (mul_nonneg (hb a).le (Nat.cast_nonneg _))
    (mul_pos (hx i) (hx j)).le,?_,?_⟩
  · intro a
    unfold label
    rw [(p a).pairs_comm i j,mul_comm (x i)]
  · unfold label
    rw [← sum_div,he]
    split
    · exact div_self (mul_pos (hx i) (hx j)).ne'
    · exact zero_div _

variable [Fintype I] [Fintype C]

theorem finite_nine (S : C → Finset I) (hq : 9 ≤ Fintype.card C)
    (hx : ∀ i, 0 < x i) (sx : ∑ i, x i = 1) :
    ∃ (A : Type) (_ : Fintype A) (p : A → Profile S) (b : A → ℝ),
      (∀ a, 0 < b a ∧ 2 ≤ Fintype.card (p a).V) ∧
      (∑ a, b a) < (Fintype.card C:ℝ)/56 ∧
      ∀ i j, (∑ a, b a * ((p a).pairs i j).card) = if meet S i j then x i*x j else 0 := by
  obtain ⟨t,ht,paid⟩ := nine S hq hx sx
  obtain ⟨A,ia,p,b,hb,hs,he⟩ := paid.plan
  refine ⟨A,ia,p,b,hb,hs.trans_lt ht,?_⟩
  intro i j
  have eq := congrFun (congrFun he i) j
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Profile.count,demand_apply] using eq

end
end ErdosFaudreeOrdmanRectangle.Profiles
