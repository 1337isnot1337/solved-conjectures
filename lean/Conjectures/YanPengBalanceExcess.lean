import Conjectures.YanPengBalanceDelete

namespace YanPengSparsePerfection.Turan
open Finset

variable {t q r N : ℕ} {F : Graph (Fin t)} {ζ : ℝ}
  {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {U : Finset V}
  {c : V → Fin q}

/-- All exceptional small orders are absorbed by a single additive
constant, independently of the order of the host. -/
theorem bounded_excess (hr : 3 ≤ r) (hq : r ≤ q) (hz : 0 < ζ)
    (hN : q ≤ N) (high : ForcesPartite F r q N ζ) (big : BalancedDegree r q N ζ)
    (hu : IsUniform r G) (onU : On G U) (hf : Free F G) (hc : Balanced c U) :
    (G.card : ℝ) ≤ (completeParts r c U).card + (N:ℝ)^r := by
  induction U using Finset.strongInductionOn generalizing G c with
  | _ U ih =>
    by_cases hn : N ≤ U.card
    · by_cases hp : Partite q G
      · have h := (partite_bound hr hq (hN.trans hn) hc hu onU hp).1
        exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right (by positivity))
      obtain ⟨x,hx,d,hd,h⟩ := peel hr hq high big hn hu onU hf hc hp
      have h' := ih _ (erase_ssubset hx) (restrict_uniform hu (U.erase x))
        (restrict_on G _) (hf.mono (restrict_sub G _)) hd
      linarith only [h,h',show (0:ℝ) ≤ ζ/2*(U.card:ℝ)^(r-1) by positivity]
    · have h : G ⊆ powersetCard r U := fun e he =>
        mem_powersetCard.mpr ⟨onU e he,hu e he⟩
      have ub := card_le_card h
      rw [card_powersetCard] at ub
      have hb := (ub.trans (Nat.choose_le_pow _ _)).trans
        (Nat.pow_le_pow_left (le_of_not_ge hn) r)
      apply le_trans _ (le_add_of_nonneg_left (Nat.cast_nonneg _))
      exact_mod_cast hb

theorem large_partite (hr : 3 ≤ r) (hq : r ≤ q) (hz : 0 < ζ)
    (hN : q ≤ N) (high : ForcesPartite F r q N ζ) (big : BalancedDegree r q N ζ)
    (hn : N ≤ U.card) (cost : (N:ℝ)^r ≤ ζ/2*(U.card:ℝ)^(r-1))
    (hu : IsUniform r G) (onU : On G U) (hf : Free F G) (hc : Balanced c U)
    (hcount : (completeParts r c U).card ≤ G.card) : Partite q G := by
  by_contra bad
  obtain ⟨x,_,d,hd,h⟩ := peel hr hq high big hn hu onU hf hc bad
  have h' := bounded_excess hr hq hz hN high big (restrict_uniform hu (U.erase x))
    (restrict_on G _) (hf.mono (restrict_sub G _)) hd
  have h₀ : ((completeParts r c U).card:ℝ) ≤ G.card := by exact_mod_cast hcount
  linarith only [h,h',h₀,cost]

end YanPengSparsePerfection.Turan
