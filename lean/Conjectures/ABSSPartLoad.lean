import Conjectures.ABSSPartAggregate

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {T : Finset ι} {S : ι → Finset V} {B : ι → Finset (Perm V)}

omit [Fintype V] [DecidableEq ι] in
theorem load_bound {A : Finset (Atom ι V)} {s : Atom ι V → Finset V}
    {r : ℝ} (load : ∀ x, ∑ z ∈ A.filter (fun z => x ∈ s z), vol z.2 ≤ r)
    (X : Finset V) :
    ∑ z ∈ A.filter (fun z => ¬Disjoint X (s z)), vol z.2 ≤ vol X * r := by
  have h := sum_le_sum (s:=X) (fun x _ => load x)
  rw [sum_const,nsmul_eq_mul] at h
  simp only [sum_filter] at h ⊢
  rw [sum_comm] at h
  refine le_trans (sum_le_sum ?_) h
  intro z _
  by_cases bad : ¬ Disjoint X (s z)
  · obtain ⟨x,hx,e⟩ := not_disjoint_iff.mp bad
    rw [ite_eq_left bad]
    refine le_trans ?_ (single_le_sum (fun y _ => ?_) hx)
    · rw [ite_eq_left e]
    split <;> first | exact vol_nonneg _ | exact le_rfl
  rw [ite_eq_right bad]
  exact sum_nonneg fun _ _ => by split <;> first | exact vol_nonneg _ | exact le_rfl

theorem near_load (l : Local T S B) {r : ℝ}
    (row : ∀ x, (∑ i ∈ T, if x ∈ S i then vol (B i) else 0) ≤ r)
    (col : ∀ x, (∑ i ∈ T, vol ((B i).filter fun σ : Perm V => x ∈ (S i).image σ)) ≤ r)
    {z : Atom ι V} (m : z ∈ atoms T S B) :
    (∑ u ∈ near T S B z, vol u.2) ≤ vol (S z.1) * r + vol (S z.1) * r := by
  obtain ⟨_,σ,_,eq⟩ := mem_atoms.mp m
  have same : vol (labels S z) = vol (S z.1) := by
    rw [labels_eq m (show σ ∈ z.2 by rw [eq]; exact block_self ..),vol,
      card_image_of_injective _ σ.injective]
    rfl
  let A := atoms T S B
  have a := load_bound (A:=A) (s:=fun v => S v.1) (fun x =>
    (row_charge l x).trans (row x)) (S z.1)
  have b := load_bound (A:=A) (s:=labels S) (fun x =>
    (label_charge l x).trans (col x)) (labels S z)
  rw [same] at b
  refine le_trans ?_ (add_le_add a b)
  simp only [near,sum_filter,A,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have p := vol_nonneg u.2
  split_ifs <;> first | linarith | tauto
end
end ABSS.Part
