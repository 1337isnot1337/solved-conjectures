import Conjectures.MooreDetProduct

namespace MooreGap.Det
open Polynomial Finset Real
noncomputable section

theorem all_factors {q : ℚ[X]} (q0 : aeval (0:ℝ) q = 0)
    (T : Multiset (ℤ[X] × Finset ℝ)) (h : ∀ a ∈ T, Factor.Record a.1 a.2) :
    0 ≤ ((T.map fun a : ℤ[X] × Finset ℝ => a.2.val).sum.map (term q)).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,Multiset.sum_add]
    exact add_nonneg (restricted_sum (h a (by simp)) q0)
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

theorem product_log {V : Type} [Fintype V] {f : V → ℝ} {p : ℤ[X]} {q : ℚ[X]}
    (q0 : aeval (0:ℝ) q = 0) (mon : p.Monic)
    (sp : (p.map (Int.castRingHom ℝ)).Splits)
    (roots : (p.map (Int.castRingHom ℝ)).roots = Finset.univ.val.map f) :
    0 ≤ ∑ i ∈ Finset.univ.filter (fun i => aeval (f i) q ≠ 0), log |f i| := by
  obtain ⟨T,hT,_,eq⟩ := Factor.decompose mon sp
  have h := all_factors q0 T hT
  rw [← eq,roots,Multiset.map_map] at h
  rw [Finset.sum_filter]
  exact h

theorem nonneg {V : Type} [Fintype V] {f : V → ℝ} {p : ℤ[X]} {m : ℕ}
    (hm : m = 3 ∨ m = 5) (z : ℕ) (mon : p.Monic)
    (sp : (p.map (Int.castRingHom ℝ)).Splits)
    (roots : (p.map (Int.castRingHom ℝ)).roots = Finset.univ.val.map f) :
    0 ≤ ∑ i ∈ Finset.univ.filter (fun i => Roots.P (z:ℝ) m (f i) ≠ 0), log |f i| := by
  have zero : aeval (0:ℝ) (test z m) = 0 := by
    rw [eval_test]
    rcases hm with rfl|rfl <;> simp [Roots.P]
  simpa only [eval_test] using product_log zero mon sp roots

end
end MooreGap.Det
