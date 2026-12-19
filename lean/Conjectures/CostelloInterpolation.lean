import Conjectures.CostelloSteps

namespace Costello
open Finset
noncomputable section

open Filter
open scoped Topology
variable {r s D k : ℕ} {A B : ℝ}

def density (D k : ℕ) (C : ℕ → ℕ) (n : ℕ) :=
  (C n:ℝ) / (modulus D n:ℝ)^k

theorem density_bound {C : ℕ → ℕ} (hc : Monotone C)
    (hA : 0 ≤ A) {m n : ℕ} (hn : n ≤ m) (hm : m ≤ n+s)
    (h : density D k C m ≤ A) :
    density D k C n ≤ A * ((modulus D (n+s):ℝ) / modulus D n)^k := by
  have hp (j : ℕ) : 0 < (modulus D j:ℝ)^k := pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
  unfold density at *
  rw [div_pow,← mul_div_assoc,div_le_div_iff_of_pos_right (hp n)]
  refine (Nat.cast_le.mpr (hc hn)).trans (((div_le_iff₀ (hp m)).mp h).trans ?_)
  have hq : modulus D m ≤ modulus D (n+s) := Nat.succ_le_succ (Nat.mul_le_mul_left D hm)
  gcongr

theorem interpolate (hD : 0 < D) (h : r < s) {C : ℕ → ℕ} (hc : Monotone C)
    (hA : 0 ≤ A) (hB : A < B)
    (hline : ∀ᶠ t in atTop, density D k C (nextN r s t) ≤ A) :
    ∀ᶠ n in atTop, density D k C n < B := by
  have ht := (ratio_tendsto hD s k).const_mul A
  rw [mul_one] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 hline
  filter_upwards [ht.eventually (gt_mem_nhds hB),eventually_ge_atTop (N*(s-r))] with n hu hn
  obtain ⟨t,ht',hm,hp⟩ := later h N n hn
  exact (density_bound hc hA hm hp (hN t ht')).trans_lt hu

def Replicates (D k : ℕ) (C : ℕ → ℕ) :=
  ∀ (u : ℕ → ℕ), StrictMono u → ∀ ε : ℝ, 0 < ε → ∃ i j, i < j ∧
  ∀ᶠ t in atTop, density D k C (nextN (u i) (u j) t) ≤ density D k C (u i) + ε

theorem convergence (hD : 0 < D) {C : ℕ → ℕ} (hc : Monotone C)
    (hC : ∀ n, C n ≤ n^k) (hr : Replicates D k C) :
    ∃ L, Tendsto (density D k C) atTop (𝓝 L) := by
  have hq (n : ℕ) : n ≤ modulus D n := (Nat.le_mul_of_pos_left _ hD).trans (Nat.le_succ _)
  have h0 (n : ℕ) : 0 ≤ density D k C n := by unfold density;positivity
  have h1 (n : ℕ) : density D k C n ≤ 1 := by
    have hp : 0 < (modulus D n:ℝ)^k := pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
    rw [density,div_le_one hp]
    exact_mod_cast (hC n).trans (Nat.pow_le_pow_left (hq n) k)
  refine tendsto_of_no_upcrossings dense_univ ?_
    (isBoundedUnder_of_eventually_le (Eventually.of_forall h1))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall h0))
  rintro x _ y _ hxy ⟨hx,hy⟩
  obtain ⟨u,hu,hl⟩ := extraction_of_frequently_atTop hx
  obtain ⟨i,j,hij,hline⟩ := hr u hu ((y-x)/2) (by linarith)
  have ht := interpolate (B:=y) hD (hu hij) hc
    (add_nonneg (h0 (u i)) (by linarith)) (by linarith [hl i]) hline
  exact hy (ht.mono fun _ hn => hn.not_gt)

end
end Costello
