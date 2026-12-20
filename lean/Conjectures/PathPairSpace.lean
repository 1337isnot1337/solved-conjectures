import Conjectures.PathPairLayers

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type} [Fintype W] {b d n Q m : ℕ} {N : ℕ → W → W}

theorem row_witness {p : ℕ × W} {j : ℕ} (hp : p ∈ row N j) :
    ∃ w, (j,N j w) = p := by
  obtain ⟨w,_,e⟩ := mem_image.mp hp
  exact ⟨w,e⟩

variable {q : Fin d → ℕ}

theorem cut_row {z : Word q} {P : ℕ → ℕ} (j : ℕ) (hj : P j < d)
    (hm : 0 < m) (h : ∀ i, m ≤ q i) :
    (row (fun j => cut z (P j)) j).card ≤ Fintype.card (Word q) / m := by
  let k : Fin d := ⟨P j,hj⟩
  let S := row (fun j => cut z (P j)) j
  have a (p : ℕ × Word q) (hp : p ∈ S) : p.1 = j ∧ p.2 k = z k := by
    obtain ⟨x,rfl⟩ := row_witness hp
    exact ⟨rfl,ite_eq_left rfl⟩
  let l (p : (ℕ × Word q) × Fin (q k)) := update p.1.2 k p.2
  have b : (S ×ˢ (univ : Finset (Fin (q k)))).card ≤
      (univ : Finset (Word q)).card := by
    refine card_le_card_of_injOn l (fun _ _ => mem_univ _) ?_
    intro p hp v hv e
    obtain ⟨p1,p2⟩ := a p.1 (mem_product.mp hp).1
    obtain ⟨v1,v2⟩ := a v.1 (mem_product.mp hv).1
    refine Prod.ext (Prod.ext (p1.trans v1.symm) ?_) ?_
    · funext i
      by_cases r : i = k
      · subst i
        exact p2.trans v2.symm
      simpa only [l,update_of_ne r] using congrFun e i
    · simpa only [l,update_self] using congrFun e k
  rw [card_product,card_univ,card_univ,Fintype.card_fin] at b
  exact (Nat.le_div_iff_mul_le hm).mpr ((Nat.mul_le_mul_left S.card (h k)).trans b)

theorem rack_card (n : ℕ) (N : ℕ → W → W) (b : ℕ) :
    Fintype.card (Rack n N b) ≤ (∑ j ∈ range (n+1), (row N j).card) * b := by
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ card_biUnion_le

theorem row_card (N : ℕ → W → W) (j : ℕ) : (row N j).card ≤ Fintype.card W :=
  card_image_le.trans (card_univ.le)

theorem sum_rows {r : ℕ → ℕ} {k U L : ℕ}
    (a : ∀ i, r i ≤ U) (h : ∀ i < k, r (i+1) ≤ L) :
    (∑ j ∈ range (k+1), r j) ≤ k * L + U := by
  rw [sum_range_succ']
  refine Nat.add_le_add ?_ (a _)
  refine (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
end
end PathPair
