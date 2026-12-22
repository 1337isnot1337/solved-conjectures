import Conjectures.CagePrimeSign
import Conjectures.MooreFactorPoly

/-! An irreducible factor over the integers contributes once for each
sign it contains. Repeated factors are handled additively. -/

namespace MooreGap.Cage.Prime
open Polynomial
noncomputable section

private theorem count_two (s : Multiset ℝ) (hs : s.Nodup) (x : ℝ) :
    s.count x + s.count (-x) =
    (if x ∈ s ∨ -x ∈ s then 1 else 0) + (if x ∈ s ∧ -x ∈ s then 1 else 0) := by
  rw [Multiset.count_eq_of_nodup hs,Multiset.count_eq_of_nodup hs]
  by_cases a : x ∈ s <;> by_cases b : -x ∈ s <;> simp [a,b]

theorem count_factor {p : ℤ[X]} {S : Finset ℝ} (hp : Factor.Record p S)
    {x y : ℝ} (h : SameZeros (x^2) (y^2)) :
    S.val.count x + S.val.count (-x) = S.val.count y + S.val.count (-y) := by
  have mem (a : ℝ) : a ∈ S.val ↔ aeval a p = 0 := by
    rw [← hp.roots,mem_roots (hp.monic.map _).ne_zero,IsRoot.def,
      show Int.castRingHom ℝ = algebraMap ℤ ℝ from Subsingleton.elim _ _,eval_map_algebraMap]
  have he := zeros_equiv h p
  have any : (x ∈ S.val ∨ -x ∈ S.val) ↔ (y ∈ S.val ∨ -y ∈ S.val) := by
    simpa only [mem] using he.1
  have all : (x ∈ S.val ∧ -x ∈ S.val) ↔ (y ∈ S.val ∧ -y ∈ S.val) := by
    simpa only [mem] using he.2
  rw [count_two _ S.nodup,count_two _ S.nodup,if_congr any rfl rfl,if_congr all rfl rfl]

theorem count_family (T : Multiset (ℤ[X] × Finset ℝ))
    (hT : ∀ q ∈ T, Factor.Record q.1 q.2) {x y : ℝ} (h : SameZeros (x^2) (y^2)) :
    let R := (T.map fun q => q.2.val).sum
    R.count x + R.count (-x) = R.count y + R.count (-y) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    have hi := ih fun q hq => hT q (Multiset.mem_cons_of_mem hq)
    have ha := count_factor (hT a (Multiset.mem_cons_self _ _)) h
    dsimp only at hi ⊢
    rw [Multiset.map_cons,Multiset.sum_cons]
    simp only [Multiset.count_add]
    omega

end
end MooreGap.Cage.Prime
