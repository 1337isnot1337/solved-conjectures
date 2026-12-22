import Conjectures.EightCyclePathCase

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

theorem sparse_lower : ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ, 0 < m → Forces n m (c*sparseRate n m) := by
  refine ⟨1/1024,by positivity,?_⟩
  intro n m hm X fi G hn he
  subst n m
  exact Path.sparse_prize G hm

theorem sparse_lower_cubic {C : ℝ} (h : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ, 0 < m → ((m:ℝ)/n)^3 ≤ C*n →
      Forces n m (c*(1+((m:ℝ)/n)^4/n)) := by
  obtain ⟨c,hc,low⟩ := sparse_lower
  have hp : 0 < C := by linarith
  refine ⟨c/C,by positivity,?_⟩
  intro n m hm scale X fi G hn he
  obtain ⟨H,hl,o,bound⟩ := low n m hm X G hn he
  refine ⟨H,hl,o,le_trans ?_ bound⟩
  let d := (m:ℝ)/n
  have dp : 0 ≤ d := by unfold d; positivity
  have c1 : d^4/n ≤ C*d := by
    rcases eq_or_ne n 0 with rfl|ne
    · simp [d]
    apply (div_le_iff₀ (by positivity)).mpr
    change d^3 ≤ C*n at scale
    linarith only [mul_le_mul_of_nonneg_right scale dp]
  have c2 : d^4/n ≤ C*(d^4/n) := by
    simpa using mul_le_mul_of_nonneg_right h (show 0 ≤ d^4/n by positivity)
  have le : 1+d^4/n ≤ C*sparseRate n m := by
    change 1+d^4/n ≤ C*(1+min d (d^4/n))
    rcases le_total d (d^4/n) with hd|hd
    · rw [min_eq_left hd]
      linarith only [h,c1]
    rw [min_eq_right hd]
    linarith only [h,c2]
  apply le_trans (mul_le_mul_of_nonneg_left le (show 0 ≤ c/C by positivity))
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']

end
end EightCycle
