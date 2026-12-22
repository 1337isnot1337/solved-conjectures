import Conjectures.UlamExamplesHigh
import Conjectures.UlamWideExample
import Conjectures.UlamRange

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem high_range {g : ℕ} {x : ℝ} (hn : 16 ≤ n) (hl : 1 ≤ log n)
    (hm : 0 < m) (fit : m ≤ (n/8)^3) (size : (n-1).choose 2 < 2*m)
    (he : x = max 1 (sqrt ((m:ℝ)/n)))
    (room : 3*g*a ≤ n) (enough : m ≤ g*a^3) (ha : (a:ℝ) ≤ 4*x) :
    ∃ u : ℕ, Witness n m u ∧ (u:ℝ) ≤ 200000*twoRate n (sqrt ((m:ℝ)/n)) := by
  obtain ⟨h,hb,m',z⟩ := centers hn hm fit size (by omega)
  refine ⟨_,wide (by omega) hb m' room enough,?_⟩
  rw [he] at ha
  push_cast
  exact (high_cost hn size rfl ha z).trans
    (mul_le_mul_of_nonneg_left (rate_bounds hl (sqrt_nonneg _)).2.1 (by norm_num))

theorem top_range (hn : 16 ≤ n) (hl : 1 ≤ log n)
    (fit : (n/8)^3 < m) (size : m ≤ n.choose 3) :
    Witness n m m ∧ (m:ℝ) ≤ 200000*twoRate n (sqrt ((m:ℝ)/n)) := by
  constructor
  · let T := (univ : Finset (Fin n)).powersetCard 3
    have ht : m ≤ T.card := by
      unfold T
      rwa [card_powersetCard,card_univ,Fintype.card_fin]
    obtain ⟨A,hA,c⟩ := exists_subset_card_eq ht
    have tr : Triple A := fun _ he => (mem_powersetCard.mp (hA he)).2
    exact ⟨fun _ => A,fun _ => ⟨tr,c⟩,fun _ h => (h.card_le 0).trans_eq c⟩
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have f : (n:ℝ)^3 ≤ 4096*m := by
    have h : n ≤ 16*(n/8) := by omega
    have i := Nat.pow_le_pow_left h 3
    rw [mul_pow] at i
    exact_mod_cast (show n^3 ≤ 4096*m by omega)
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (rate_bounds hl (sqrt_nonneg _)).2.1 (by norm_num))
  have eq : (sqrt ((m:ℝ)/n))^4 / n = (m:ℝ)^2/n^3 := by
    rw [show (4:ℕ) = 2*2 by omega,pow_mul,sq_sqrt (by positivity)]
    field_simp
  rw [eq,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg m),sq_nonneg (m:ℝ)]

end Examples
end
end Ulam
