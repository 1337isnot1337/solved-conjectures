import Conjectures.UlamManyPair
import Conjectures.UlamManyPower
import Conjectures.UlamColorSplit

/-! Two concentrated hosts gain n^b over the ambient permutation bound. The small vertex sets may have different sizes. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


open Duo

theorem once_large (q : Triple A) (focus : Concentrated k n m A) :
    ∃ T : Finset (Fin n), T.card ≤ min n ⌈(n:ℝ)^(1-b k)⌉₊ ∧
      m ≤ 108*(A.filter fun e => (e ∩ T).card = 1).card := by
  obtain ⟨U,few,good⟩ := focus
  obtain ⟨T,sub,high⟩ := once q U
  have cap : T.card ≤ n := by simpa using card_le_univ T
  refine ⟨T,le_min cap ((card_le_card sub).trans few),?_⟩
  refine good.trans ?_
  rw [show 108 = 4*27 by rfl,mul_assoc]
  have alter {A : System (Fin n)} {P : Finset (Fin n) → Prop} {d d' : DecidablePred P} :
      (@Finset.filter _ P d A).card ≤ (@Finset.filter _ P d' A).card :=
    by rw [Subsingleton.elim d d']
  exact Nat.mul_le_mul_left _ (le_trans alter high)

theorem boost (hk : 4 ≤ k) (hn : 1 < (n:ℝ))
    (q : Triple A) (r : Triple B') (fq : Concentrated k n m A) (fr : Concentrated k n m B') :
    ∃ D ⊆ A, (∃ σ, Carries σ D B') ∧ (m:ℝ)*p n m*(n:ℝ)^b k ≤ 23328*D.card := by
  obtain ⟨T,ht,first⟩ := once_large q fq
  obtain ⟨U,hu,second⟩ := once_large r fr
  have pn : 0 < (n:ℝ) := by linarith
  let h := min n ⌈(n:ℝ)^(1-b k)⌉₊
  have hpos : 0 < h := lt_min (by exact_mod_cast pn) (Nat.ceil_pos.mpr (by positivity))
  let _ : NeZero h := ⟨hpos.ne'⟩
  have hcap : h ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact min_le_left _ _
  obtain ⟨D,ds,into,large⟩ := align_small q r ht hu hcap
  rw [Fintype.card_fin] at large
  refine ⟨D,ds,into,?_⟩
  have bp : b k ≤ 1 := by
    have pk : (4:ℝ) ≤ k := by exact_mod_cast hk
    have pp : 0 < (k:ℝ) := by linarith
    rw [b,a,div_div,div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num) pk 3]
  have hsize : (h:ℝ)*(n:ℝ)^b k ≤ 2*n := by
    have top : (n:ℝ)^b k ≤ n := by
      exact (rpow_le_rpow_of_exponent_le hn.le bp).trans_eq (rpow_one _)
    have ceil : (h:ℝ) ≤ (n:ℝ)^(1-b k)+1 :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.ceil_lt_add_one (by positivity)).le
    refine (mul_le_mul_of_nonneg_right ceil (by positivity)).trans ?_
    rw [add_mul,← rpow_add pn,sub_add_cancel,rpow_one,one_mul]
    linarith
  have bound : m^2 ≤ 11664*(h*(D.card*n^2)) := by
    have w := Nat.mul_le_mul first second
    rw [mul_mul_mul_comm] at w
    rw [sq]
    exact w.trans (Nat.mul_le_mul_left (108*108) large)
  have cnt : (m:ℝ)^2 ≤ 11664*((h:ℝ)*(D.card*(n:ℝ)^2)) := by exact_mod_cast bound
  rw [p,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right cnt
      (show 0 ≤ (n:ℝ)^b k by positivity),
    mul_le_mul_of_nonneg_right hsize (show 0 ≤ (D.card:ℝ)*(n:ℝ)^2 by positivity)]

end
end Ulam.Many
