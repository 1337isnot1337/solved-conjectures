import Conjectures.MooreFactorRoots
import Conjectures.MooreFactorBound

namespace MooreGap.Factor
open Polynomial
noncomputable section

/-- A factor is recorded once per occurrence in the product. -/
structure Record (p : ℤ[X]) (S : Finset ℝ) : Prop where
  monic : p.Monic
  irreducible : Irreducible p
  splits : (p.map (Int.castRingHom ℝ)).Splits
  roots : (p.map (Int.castRingHom ℝ)).roots = S.val

theorem Record.valid {p : ℤ[X]} {S : Finset ℝ} (h : Record p S) : Valid S where
  nonempty := has_root h.monic (h.monic.irreducible_iff_natDegree.mp h.irreducible).1
    h.splits h.roots
  trace := integral_trace h.monic h.splits h.roots
  discr := product_bound h.monic h.splits h.roots

theorem decompose {p : ℤ[X]} (hm : p.Monic) (sp : (p.map (Int.castRingHom ℝ)).Splits) :
    ∃ T : Multiset (ℤ[X] × Finset ℝ), (∀ q ∈ T, Record q.1 q.2) ∧
      (T.map Prod.fst).prod = p ∧
      (p.map (Int.castRingHom ℝ)).roots = (T.map fun q => q.2.val).sum := by
  induction deg : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hp : p = 1
    · subst p
      exact ⟨0,by simp⟩
    by_cases hi : Irreducible p
    · let S : Finset ℝ := ⟨_,distinct hm hi⟩
      have q : Record p S := ⟨hm,hi,sp,rfl⟩
      exact ⟨{(p,S)},by simpa only [Multiset.mem_singleton,forall_eq] using q,
        by simp,by simp [S]⟩
    rw [hm.irreducible_iff_natDegree] at hi
    push Not at hi
    obtain ⟨a,b,ma,mb,eq,pa,pb⟩ := hi hp
    rw [← eq,ma.natDegree_mul mb] at deg
    rw [← eq,Polynomial.map_mul] at sp
    have na := (ma.map (Int.castRingHom ℝ)).ne_zero
    have nb := (mb.map (Int.castRingHom ℝ)).ne_zero
    obtain ⟨sa,sb⟩ := (splits_mul na nb).mp sp
    obtain ⟨L,hl,el,rl⟩ := ih a.natDegree (by omega) ma sa rfl
    obtain ⟨R,hr,er,rr⟩ := ih b.natDegree (by omega) mb sb rfl
    refine ⟨L+R,fun q hq => ?_,?_,?_⟩
    · exact (Multiset.mem_add.mp hq).elim (hl q) (hr q)
    · rw [Multiset.map_add,Multiset.prod_add,el,er,eq]
    · rw [← eq,Polynomial.map_mul,roots_mul (mul_ne_zero na nb),rl,rr,
        Multiset.map_add,Multiset.sum_add]

end
end MooreGap.Factor
