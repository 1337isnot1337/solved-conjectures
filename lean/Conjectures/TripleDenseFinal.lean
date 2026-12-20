import Conjectures.TripleDenseScale

open Finset

namespace PackingBoundedCodegree
open scoped Classical
noncomputable section



open Filter Real

/-- The large first-degree regime of the bounded triple-codegree packing theorem.
High-degree vertices are placed at pairwise distance at least three. -/
theorem dense {t : ℕ} (ht : 1 ≤ t) :
    ∀ᶠ D : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (F H : SimpleGraph V)
      [DecidableRel F.Adj] [DecidableRel H.Adj] (d : ℕ), 1 ≤ d →
      (∀ v, F.degree v ≤ D) → (∀ v, H.degree v ≤ d) → TripleCodegreeLE F t →
      (D:ℝ)+1+(D:ℝ)*d/log ((D:ℝ)+2) ≤ Fintype.card V →
      (Fintype.card V:ℝ) < (D:ℝ)^(1.45:ℝ) → Packs F H := by
  filter_upwards [dense_growth t] with D growth
  intro V _ _ F H _ _ d hd hf hh hc size high
  obtain ⟨base,tall,price⟩ := growth
  have pd : (1:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨low,bound⟩ := dense_power base (zero_lt_one.trans_le pd) price size high
  have full := tall.trans (rpow_le_rpow (Nat.cast_nonneg _) low
    (by norm_num : (0:ℝ) ≤ 0.005))
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hn : ((Fintype.card V:ℝ)^(0.005:ℝ))^200 = Fintype.card V := by
    rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have room := DenseRoom.numeric (by linarith only [ht',full]) hn
    (by exact_mod_cast low : D ≤ Fintype.card V)
    (by linarith only [ht',full] : (t:ℝ) ≤ _) pd bound
  exact room.packs F H hd hf hh hc
end
end PackingBoundedCodegree
