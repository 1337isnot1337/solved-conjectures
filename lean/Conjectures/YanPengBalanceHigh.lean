import Conjectures.YanPengBalanceLimit
import Conjectures.YanPengBalanceExcess

namespace YanPengSparsePerfection.Turan
open Finset Filter

/-- A partite criterion at high minimum degree implies that every
sufficiently large free graph attaining the balanced count is partite. -/
theorem extremal_partite {t q r n₀ : ℕ} {F : Graph (Fin t)} {ζ : ℝ}
    (hr : 3 ≤ r) (hq : r ≤ q) (hz : 0 < ζ)
    (high : ∀ {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {U : Finset V},
      n₀ ≤ U.card → IsUniform r G → On G U → Free F G →
      MinDegree G U (((r:ℝ)*level r q - ζ)*(U.card:ℝ)^(r-1)) → Partite q G) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] {G : Graph V}
      {U : Finset V} {c : V → Fin q}, U.card = n → IsUniform r G → On G U →
      Free F G → Balanced c U → (completeParts r c U).card ≤ G.card → Partite q G := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (balanced_minimum hr hq (half_pos hz))
  let N := max q (max n₀ m)
  have hqN : q ≤ N := le_max_left _ _
  have hnN : n₀ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hmN : m ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have high' : ForcesPartite F r q N ζ := by
    intro V _ _ G U hn
    exact high (hnN.trans hn)
  have big : BalancedDegree r q N ζ := by
    intro V _ U c hn
    exact hm _ (hmN.trans hn) rfl
  obtain ⟨L,hL⟩ := exists_nat_ge ((N:ℝ)^r/(ζ/2))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop L] with n hn hl
  intro V _ _ G U c size hu onU hf hc count
  subst n
  refine large_partite hr hq hz hqN high' big hn ?_ hu onU hf hc count
  apply (div_le_iff₀' (half_pos hz)).mp
  have a : 1 ≤ (U.card:ℝ) := by exact_mod_cast (by omega : 1 ≤ U.card)
  have b : (U.card:ℝ) ≤ (U.card:ℝ)^(r-1) := by
    simpa only [pow_one] using pow_le_pow_right₀ a (by omega : 1 ≤ r-1)
  exact (hL.trans (Nat.cast_le.mpr hl)).trans b

end YanPengSparsePerfection.Turan
