import Definitions.Def_Prove2MeZengUnscaled

open Prove2MeZengUnscaled

open scoped BigOperators

theorem Prove2MeZengUnscaled.unscaled_root_separation (q θ : ℝ) (hq : 0 < q) (hq' : q < 1) (hθ : -1 < θ) :
    let c := q ^ (θ+1)
    ∃ r : (n : ℕ) → Fin n → ℝ,
      (∀ n, StrictMono (r n) ∧ (∀ i, 0 < r n i) ∧ (row q c n).leadingCoeff ≠ 0 ∧
        row q c n = Polynomial.C (row q c n).leadingCoeff *
          ∏ i, (Polynomial.X + Polynomial.C (r n i))) ∧
      ∀ (n : ℕ) (i : Fin n),
        r (n+1) ⟨i.val, by omega⟩ < r n i ∧
        r n i < q^2 * r (n+1) ⟨i.val+1, by omega⟩ := by sorry
