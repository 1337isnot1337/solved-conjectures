import Conjectures.YanPengBalanceExist
import Conjectures.YanPengBalanceStar

namespace YanPengSparsePerfection.Turan
open Finset

variable {V : Type} {q r : ℕ} {U : Finset V} {c : V → Fin q}

theorem Balanced.part_lower (hc : Balanced c U) (i : Fin q) :
    (U.card : ℝ) / q - 1 ≤ (part c U i).card := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  rw [sub_le_iff_le_add,div_le_iff₀' hq]
  exact_mod_cast hc.lower i

theorem product_lower (x : Fin q → ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ i, t ≤ x i) (S : Finset (Fin q)) (r : ℕ) :
    (S.card.choose r : ℝ) * t^r ≤
      ∑ s ∈ powersetCard r S, ∏ i ∈ s, (x i : ℝ) := by
  calc
    _ = ∑ _ ∈ powersetCard r S, t^r := by rw [sum_const,nsmul_eq_mul,card_powersetCard]
    _ ≤ _ := by
      refine sum_le_sum fun s hs => ?_
      rw [← (mem_powersetCard.mp hs).2,← prod_const]
      exact prod_le_prod₀ (fun _ _ => ht) fun i _ => hx i

theorem product_upper (x : Fin q → ℕ) {t : ℝ} (hx : ∀ i, (x i : ℝ) ≤ t)
    (S : Finset (Fin q)) (r : ℕ) :
    ∑ s ∈ powersetCard r S, (∏ i ∈ s, (x i : ℝ)) ≤
      (S.card.choose r : ℝ) * t^r := by
  calc
    _ ≤ ∑ _ ∈ powersetCard r S, t^r := by
      refine sum_le_sum fun s hs => ?_
      rw [← (mem_powersetCard.mp hs).2,← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hx i
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard]

theorem divided_lower (hq : 0 < q) (hs : q ≤ U.card) : 0 ≤ (U.card : ℝ) / q - 1 := by
  rw [sub_nonneg,le_div_iff₀ (by positivity : 0 < (q : ℝ)),one_mul]
  exact_mod_cast hs

theorem Balanced.degree_lower [DecidableEq V] (hc : Balanced c U) (hr : 1 ≤ r)
    (hs : q ≤ U.card) (x : V) (hx : x ∈ U) :
    ((q-1).choose (r-1) : ℝ) * ((U.card : ℝ) / q - 1)^(r-1) ≤
      degree (completeParts r c U) x := by
  have hq := (Nat.zero_le (c x).val).trans_lt (c x).isLt
  rw [completeParts_degree hx hr]
  simp only [Nat.cast_sum,Nat.cast_prod]
  simpa using product_lower (fun i => (part c U i).card) (divided_lower hq hs)
    hc.part_lower (univ.erase (c x)) (r-1)

theorem Balanced.edges_lower (hc : Balanced c U) (hq : 0 < q)
    (hs : q ≤ U.card) (r : ℕ) :
    (q.choose r : ℝ) * ((U.card : ℝ) / q - 1)^r ≤ (completeParts r c U).card := by
  classical
  rw [completeParts_card]
  simp only [Nat.cast_sum,Nat.cast_prod]
  simpa using product_lower (fun i => (part c U i).card) (divided_lower hq hs)
    hc.part_lower univ r

end YanPengSparsePerfection.Turan
