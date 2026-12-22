import Conjectures.MooreFifthBasic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

namespace MooreGap.Fifth
open Finset Matrix Spectrum EvenWalk
open scoped Classical
noncomputable section

open Polynomial

theorem rational_root {p : ℤ[X]} (hm : p.Monic) (q : ℚ)
    (hq : (q:ℝ) ∈ (p.map (Int.castRingHom ℝ)).roots) :
    ∃ n : ℤ, (q:ℝ) = (n:ℝ) := by
  have root : (p.map (Int.castRingHom ℚ)).IsRoot q := by
    apply Polynomial.IsRoot.of_map (f := Rat.castHom ℝ) _ Rat.cast_injective
    rw [Polynomial.map_map,show (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ by ext;simp]
    exact isRoot_of_mem_roots hq
  have hi : IsIntegral ℤ q := by
    refine ⟨p,hm,?_⟩
    rw [← Polynomial.eval_map]
    exact root
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨n,by rw [←hn];simp⟩

theorem nonsquare (t : ℤ) {z : ℕ} (hz : 0 < z) :
    (t:ℝ)^2 ≠ 5*(z:ℝ)^2 := by
  intro eq
  have hq : ((t:ℚ)/z)^2 = 5 := by
    rw [div_pow,div_eq_iff (by positivity)]
    exact_mod_cast eq
  have hi : IsIntegral ℤ ((t:ℚ)/z) := by
    apply IsIntegral.of_pow (show 0 < 2 by norm_num)
    rw [hq]
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℚ) (x:=5)
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hn] at hq
  have sq : n^2 = 5 := by
    change (n:ℚ)^2 = 5 at hq
    exact_mod_cast hq
  rcases le_or_gt (|n|) 2 with lo|hi
  · nlinarith [sq_abs n,abs_nonneg n]
  · have big : 3 ≤ |n| := by omega
    nlinarith [sq_abs n]

end
end MooreGap.Fifth
