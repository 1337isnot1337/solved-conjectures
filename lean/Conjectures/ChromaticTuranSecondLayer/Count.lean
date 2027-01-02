import Conjectures.ChromaticTuranSecondLayer.Rigid

/-!
# Nonadjacent pairs in a rule graph
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

/-- The weighted number of ordered nonadjacent pairs, equal vertices included. -/
noncomputable def nonadj {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) : ℝ :=
  ∑ a, ∑ b, if G.Adj a b then 0 else f a * f b

lemma nonadj_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    nonadj G (fun _ => 1) = (Fintype.card V : ℝ) ^ 2 - 2 * edges G := by
  have h1 : ∀ a : V, (∑ b, if G.Adj a b then (0 : ℝ) else 1 * 1)
      = Fintype.card V - #(univ.filter fun b => G.Adj a b) := fun a => by
    have h2 : ∀ b, (if G.Adj a b then (0 : ℝ) else 1 * 1) = 1 - if G.Adj a b then 1 else 0 :=
      fun b => by split_ifs <;> norm_num
    rw [sum_congr rfl fun b _ => h2 b, sum_sub_distrib, sum_boole]; simp
  rw [nonadj, sum_congr rfl fun a _ => h1 a, sum_sub_distrib, two_mul_edges_eq]
  simp; ring

lemma nonadj_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : W → ℝ) : nonadj G (fun v => f (e v)) = nonadj H f := by
  rw [nonadj, nonadj, ← e.toEquiv.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [← e.toEquiv.sum_comp]
  refine sum_congr rfl fun b _ => ?_
  have : H.Adj (e.toEquiv a) (e.toEquiv b) ↔ G.Adj a b := e.map_rel_iff
  simp only [this]; rfl

variable {P R : Type*} [Fintype P] [Fintype R] {T : SimpleGraph P} {root : R → P}
  {S : R → Finset (Sym2 P)}

/-- The number of vertices with root `i`. -/
noncomputable def size (root : R → P) (i : P) : ℕ := #(univ.filter fun x => root x = i)

lemma sum_size (root : R → P) : ∑ i, size root i = Fintype.card R := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := root) (t := univ) fun _ _ => by simp]; rfl

lemma sum_miss (T : SimpleGraph P) (root : R → P) (S : R → Finset (Sym2 P)) :
    (∑ x, (#(S x) : ℝ)) = ∑ i, (size root i : ℝ) * #(inc T i) - gain T root S := by
  have h1 : ∑ x, (#(inc T (root x)) : ℝ) = ∑ i, (size root i : ℝ) * #(inc T i) := by
    rw [← sum_fiberwise (s := univ) (g := root)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]; rfl
  rw [gain, sum_sub_distrib, h1]; ring

lemma sum_avoid (hT : T.IsAcyclic) :
    (∑ x, ∑ y, if Avoid T (S x ∪ S y) (root x) (root y) then (1 : ℝ) else 0)
      = ∑ i, (size root i : ℝ) ^ 2 + miss2 T root S := by
  have h1 : ∀ i j, (∑ x ∈ univ.filter (fun x => root x = i), ∑ y ∈ univ.filter (fun y => root y = j),
      if Avoid T (S x ∪ S y) (root x) (root y) then (1 : ℝ) else 0)
      = (#(univ.filter fun x => root x = i ∧ j ∈ sub T root S x) : ℝ)
        * #(univ.filter fun y => root y = j ∧ i ∈ sub T root S y) := by
    intro i j
    have h2 : ∀ x ∈ univ.filter (fun x => root x = i), ∀ y ∈ univ.filter (fun y => root y = j),
        (if Avoid T (S x ∪ S y) (root x) (root y) then (1 : ℝ) else 0)
          = (if j ∈ sub T root S x then 1 else 0) * if i ∈ sub T root S y then 1 else 0 := by
      intro x hx y hy
      have hx := (mem_filter.1 hx).2
      have hy := (mem_filter.1 hy).2
      have h3 : Avoid T (S x ∪ S y) (root x) (root y)
          ↔ j ∈ sub T root S x ∧ i ∈ sub T root S y := by
        rw [avoid_union hT, mem_sub, mem_sub, hx, hy]
        exact and_congr_right fun _ => ⟨Avoid.symm, Avoid.symm⟩
      by_cases h4 : j ∈ sub T root S x <;> by_cases h5 : i ∈ sub T root S y <;> simp [h3, h4, h5]
    rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => h2 x hx y hy]
    simp_rw [← mul_sum]
    rw [← sum_mul, sum_boole, sum_boole, filter_filter, filter_filter]
  have h3 : ∀ i, (univ.filter fun x => root x = i ∧ i ∈ sub T root S x)
      = univ.filter fun x => root x = i := fun i => by
    ext x; simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
    rintro rfl; exact root_mem_sub x
  calc _ = ∑ i, ∑ j, ∑ x ∈ univ.filter (fun x => root x = i), ∑ y ∈ univ.filter (fun y => root y = j),
      (if Avoid T (S x ∪ S y) (root x) (root y) then (1 : ℝ) else 0) := by
        rw [← sum_fiberwise (s := univ) (g := root)]
        refine sum_congr rfl fun i _ => ?_
        exact (sum_congr rfl fun x _ => (sum_fiberwise univ root _).symm).trans sum_comm
    _ = _ := by
      simp_rw [h1]
      rw [miss2, Nat.cast_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← add_sum_erase univ _ (mem_univ i), h3, Nat.cast_sum]
      simp only [Nat.cast_mul, size]
      ring

/-- The weighted count of nonadjacent pairs of a rule graph. -/
theorem nonadj_rule (hT : T.IsAcyclic) (hsub : ∀ x, ∀ e ∈ S x, e ∈ T.edgeSet) (b β : ℝ) :
    nonadj (ruleGraph T root S) (Sum.elim (fun _ => b) fun _ => β)
      = b ^ 2 * (∑ i, (size root i : ℝ) ^ 2 + miss2 T root S)
        + 2 * b * β * (∑ i, (size root i : ℝ) * #(inc T i) - gain T root S)
        + β ^ 2 * #T.edgeFinset := by
  have h1 : ∀ x : R, (∑ e : T.edgeSet, if e.1 ∉ S x then (0 : ℝ) else b * β) = b * β * #(S x) := by
    intro x
    have h2 : ∀ e : T.edgeSet, (if e.1 ∉ S x then (0 : ℝ) else b * β)
        = b * β * if e.1 ∈ S x then 1 else 0 := fun e => by split_ifs <;> simp
    rw [sum_congr rfl fun e _ => h2 e, ← mul_sum, sum_boole]
    congr 2
    refine card_bij (fun e _ => e.1) (fun e he => (mem_filter.1 he).2)
      (fun _ _ _ _ h => Subtype.ext h) fun e he => ⟨⟨e, hsub x e he⟩, by simpa using he, rfl⟩
  have h3 : ∀ e : T.edgeSet, (∑ e' : T.edgeSet, if e ≠ e' then (0 : ℝ) else β * β) = β ^ 2 := by
    intro e
    simp only [ne_eq, ite_not]
    rw [sum_ite_eq]; simp [sq]
  have h4 : ∀ x y : R, (if ¬ Avoid T (S x ∪ S y) (root x) (root y) then (0 : ℝ) else b * b)
      = b ^ 2 * if Avoid T (S x ∪ S y) (root x) (root y) then 1 else 0 := fun x y => by
    split_ifs <;> simp_all [sq]
  rw [nonadj, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, rule_inl_inl, rule_inl_inr, rule_inr_inr, Sum.elim_inl,
    Sum.elim_inr]
  have h5 : ∀ (e : T.edgeSet) (x : R),
      (ruleGraph T root S).Adj (Sum.inr e) (Sum.inl x) ↔ e.1 ∉ S x := fun _ _ => Iff.rfl
  simp only [h5]
  rw [sum_add_distrib, sum_add_distrib, sum_comm (s := (univ : Finset T.edgeSet))]
  simp only [mul_comm β b]
  simp only [h1, h3, h4]
  simp only [← mul_sum]
  rw [sum_avoid hT, sum_miss T]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← SimpleGraph.edgeFinset_card]
  ring

/-- The cost bound in closed form. -/
theorem cost_bound (h : RuleSys T root S) (p : Picks T root S) (t : ℝ) :
    2 * ∑ C ∈ comps T, treeCost t (#C - 1) + ∑ i, (#(inc T i) : ℝ) ^ 2
      - 2 * (2 + 4 * t) * #T.edgeFinset + 2 * p.slack t
      ≤ (miss2 T root S : ℝ) - 2 * t * gain T root S := by
  have h1 := p.cost_ge h t
  rw [base_cost h.acyclic] at h1
  linarith

lemma sum_inc (T : SimpleGraph P) : ∑ i, #(inc T i) = 2 * #T.edgeFinset := by
  simp_rw [card_inc]; exact T.sum_degrees_eq_twice_card_edges

end ChromaticTuranSecondLayer
