import Conjectures.YanPengBalanceMin
import Conjectures.YanPengCoreScale
import Conjectures.YanPengSparsePerfection.Lagrange

namespace YanPengSparsePerfection.Turan
open Finset Filter Topology

variable {q r : ℕ}

theorem level_choose (r : ℕ) (hq : 0 < q) :
    level r q = (q.choose r : ℝ) * (1/(q:ℝ))^r := by
  have a : 0 < (q:ℝ) := by positivity
  have b : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [level,dval,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,div_pow,one_pow]
  field_simp

private theorem lower_eventually (q k : ℕ) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (b * (1/(q:ℝ))^k - η)*(n:ℝ)^k ≤ b*((n:ℝ)/q - 1)^k := by
  have h : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ => b * (1/(q:ℝ) - 1/(n:ℝ))^k)
      atTop (𝓝 (b * (1/(q:ℝ))^k)) := by
    simpa using (((tendsto_const_nhds (x := 1/(q:ℝ))).sub h).pow k).const_mul b
  filter_upwards [h'.eventually (Ioi_mem_nhds (sub_lt_self _ hη)),eventually_ge_atTop 1]
    with n hn hn'
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he : ((1/(q:ℝ) - 1/(n:ℝ)) * n) = (n:ℝ)/q - 1 := by
    rw [sub_mul,div_mul_cancel₀ _ hn₀,div_mul_eq_mul_div,one_mul]
  have hlt : b * (1/(q:ℝ))^k - η < b * (1/(q:ℝ) - 1/(n:ℝ))^k := hn
  rw [← he,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hlt.le (by positivity)

theorem balanced_minimum (hr : 3 ≤ r) (hq : r ≤ q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [DecidableEq V] {U : Finset V} {c : V → Fin q},
      U.card = n → Balanced c U →
      MinDegree (completeParts r c U) U (((r:ℝ)*level r q - η)*(n:ℝ)^(r-1)) := by
  filter_upwards [lower_eventually q (r-1) ((q-1).choose (r-1)) hη,eventually_ge_atTop q]
    with n hn hs
  intro V _ U c size hc x hx
  subst n
  rw [level_mul (by omega) (by omega)]
  exact hn.trans (hc.degree_lower (by omega) hs x hx)

theorem balanced_edges (hr : 3 ≤ r) (hq : r ≤ q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} {U : Finset V} {c : V → Fin q}, U.card = n →
      Balanced c U → (level r q - η)*(n:ℝ)^r ≤ (completeParts r c U).card := by
  filter_upwards [lower_eventually q r (q.choose r) hη,eventually_ge_atTop q]
    with n hn hs
  intro V U c size hc
  subst n
  rw [level_choose r (by omega)]
  exact hn.trans (hc.edges_lower (by omega) hs r)

end YanPengSparsePerfection.Turan
