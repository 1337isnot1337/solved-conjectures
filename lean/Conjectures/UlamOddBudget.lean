import Conjectures.UlamOddAssign

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

namespace Rule
variable {f : Rule r} {S : Finset (Fin r)} {K : Fin r → ℕ} {b : ℕ}

theorem volume {C : ListAt r n} (gen : cl f S = univ)
    (free : ∀ x ∈ S, n ≤ K x) (cost : ∀ x T, (C x T).card ≤ K x) :
    (family f C).card ≤ ∏ x, K x := by
  have wb := words gen free cost (W := univ.filter (Obeys f C)) (D := ∅)
    (fun _ hg => (mem_filter.mp hg).2) (by simp [Fixed])
  rw [sdiff_empty] at wb
  exact card_image_le.trans wb

theorem widen (gen : cl f S = univ) (le : S.card ≤ d) (ub : d ≤ r) :
    ∃ T, cl f T = univ ∧ T.card = d := by
  obtain ⟨T,sub,_,eq⟩ := exists_subsuperset_card_eq (subset_univ S) le
    (by rw [card_univ,Fintype.card_fin]; exact ub)
  exact ⟨T,Subset.antisymm (subset_univ _) (gen ▸ mono f sub),eq⟩

theorem simple {C : Finset (Fin n) → Finset (Fin n)} (cost : ∀ T, (C T).card ≤ b)
    (gen : cl f S = univ) (le : S.card ≤ d) (ub : d ≤ r) :
    (family f (fun _ => C)).card ≤ n^d * b^(r-d) := by
  obtain ⟨T,all,len⟩ := widen gen le ub
  let K (x : Fin r) := if x ∈ T then n else b
  have free (x) (hx : x ∈ T) : n ≤ K x := by simp [K,hx]
  have use (x : Fin r) (U) : (C U).card ≤ K x := by
    unfold K
    split
    · simpa using card_le_univ (C U)
    exact cost _
  apply (volume (C := fun _ => C) all free use).trans
  rw [← prod_mul_prod_compl T]
  have p : ∏ x ∈ T, K x = n^d := by
    rw [← len,← prod_const]
    exact prod_congr rfl fun _ hx => ite_eq_left hx
  have w : ∏ x ∈ Tᶜ, K x = b^(r-d) := by
    rw [show r-d = Tᶜ.card by rw [card_compl,Fintype.card_fin,len],← prod_const]
    exact prod_congr rfl fun _ hx => ite_eq_right (mem_compl.mp hx)
  rw [p,w]

theorem sum_rules {A : System (Fin n)} {X : Finset ℕ} {C}
    (a : Uniform r A) (guide : Guide r X A C)
    (cap : ∀ f : Rule r, Active r X f → (family f (fun _ => C)).card ≤ b) :
    A.card ≤ rules r * b := by
  let D := univ.filter (Active r X)
  have sub : A ⊆ D.biUnion (fun f => family f (fun _ => C)) := by
    intro e he
    obtain ⟨f,act,g,_,eq,ob⟩ := assign a guide he
    exact mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,act⟩,mem_image.mpr
      ⟨g,mem_filter.mpr ⟨mem_univ _,ob⟩,eq⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  calc
    _ ≤ ∑ _ ∈ D, b := sum_le_sum fun f hf => cap f (mem_filter.mp hf).2
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_univ D)

end Rule

end
end Ulam.Odd
