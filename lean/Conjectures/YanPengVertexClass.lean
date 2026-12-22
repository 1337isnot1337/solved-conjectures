import Conjectures.YanPengVertexWeak
import Conjectures.YanPengPlaceBuild

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place

theorem weak_threshold (hr : 3 ≤ r) (hq : 0 < q) (t : ℕ) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → n ≤ 2*m →
      (space r t:ℝ)*n^(r-3) ≤ pairScale r q / 2 * (m:ℝ)^(r-2) := by
  have p : 0 < pairScale r q / 2 := half_pos (pairScale_pos _ hq)
  obtain ⟨N,hN⟩ := exists_nat_gt ((space r t:ℝ)*2^(r-3)/(pairScale r q / 2))
  refine ⟨N,?_⟩
  intro m n hm hn
  have hn' : (n:ℝ) ≤ 2*m := by exact_mod_cast hn
  have high := (div_le_iff₀ p).mp (hN.le.trans (Nat.cast_le.mpr hm))
  calc
    _ ≤ (space r t:ℝ)*(2*m:ℝ)^(r-3) := by gcongr
    _ = (space r t:ℝ)*2^(r-3)*m^(r-3) := by rw [mul_pow]; ring
    _ ≤ ((m:ℝ)*(pairScale r q / 2))*m^(r-3) :=
      mul_le_mul_of_nonneg_right high (by positivity)
    _ = _ := by rw [show r-2 = r-3+1 by omega,pow_succ]; ring

theorem class_small (r : ℕ) (hq : 0 < q) : slack r q ≤ 1/(2*(q:ℝ)) := by
  have hk : (1:ℝ) ≤ K r := by exact_mod_cast Nat.succ_le_of_lt (K_pos r)
  unfold slack
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem hole_sub (sub : P ⊆ G) (x : V) : star (absent r c W G) x ⊆
    star (completeParts r c W) x \ star P x := by
  intro e he
  obtain ⟨hs,hx⟩ := mem_star.mp he
  obtain ⟨hc,hg⟩ := mem_sdiff.mp hs
  exact mem_sdiff.mpr ⟨mem_star.mpr ⟨hc,hx⟩,fun h => hg (sub (mem_star.mp h).1)⟩

end Place

end
end YanPengSparsePerfection.Turan
