import Conjectures.UlamOddAlignClean

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {A R : System (Fin n)}
    {U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}
variable {T e : Finset (Fin n)}

theorem label_risk [NeZero n] (r : Spread d n C t z N E R U l)
    (a : Row d n t N A) (w : Fin n) (he : e ∈ A) :
    prob (fun f => ∃ b ∈ A.erase e, hit R {w} e f ∧ conflict R l {w} e {w} b f) ≤
      (A.card*N^2/n)*prob (hit R {w} e) := by
  let M (b : Finset (Fin n)) (f) := hit R {w} e f ∧ conflict R l {w} e {w} b f
  have one (b) (m : b ∈ A.erase e) : prob (M b) ≤ N^2/n*prob (hit R {w} e) := by
    obtain ⟨ne,hb⟩ := mem_erase.mp m
    have ns : ¬ b ⊆ e := fun h => ne (eq_of_subset_of_card_le h
      ((a.uniform _ he).trans (a.uniform _ hb).symm).le)
    obtain ⟨x,hx,out⟩ := not_subset.mp ns
    simpa only [Fintype.card_fin] using conflict_bound (S:={w}) (T:={w}) r.uniform r.labels
      (by rw [card_singleton,a.uniform _ hb,Nat.add_comm]) out hx
  refine (prob_exists (A.erase e) M).trans ((sum_le_sum one).trans ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
      (sq_nonneg _)) (Nat.cast_nonneg _)) (prob_nonneg _)

theorem risk_scale (s : Scale d K n C t z N) (a : Row d n t N A)
    (small : (T.card:ℝ) ≤ N^4*t^(d+1)) :
    (d:ℝ)*T.card/n + A.card*N^2/n ≤ 1/N^100 := by
  have pn := s.npos
  have ht := s.tpos
  have hn := s.pos
  have pd : (d:ℝ) ≤ N := by linarith only [s.dcap]
  have hi : (d:ℝ)*T.card ≤ N^5*t^(d+2) := calc
    _ ≤ N*(N^4*t^(d+1)) := mul_le_mul pd small (by positivity) hn.le
    _ = N^5*t^(d+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.tge (by omega)) (by positivity)
  have hi' : A.card*N^2 ≤ N^5*t^(d+2) := by
    rw [mul_comm]
    exact mul_le_mul (s.pow (by decide)) (a.high.trans (pow_le_pow_right₀ s.tge (by omega)))
      (by positivity) (by positivity)
  rw [← add_div,div_le_div_iff₀ pn (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add hi hi') (by positivity)) ?_
  rw [show (N^5*t^(d+2)+N^5*t^(d+2))*N^100 = t^(d+2)*(2*N^105) by ring]
  exact (mul_le_mul_of_nonneg_left
    (by linarith only [s.room (i:=105) (j:=9999) (by decide),pow_pos hn 105])
    (pow_nonneg ht.le _)).trans s.short

theorem risk [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A)
    (small : (T.card:ℝ) ≤ N^4*t^(d+1)) (w : Fin n) (he : e ∈ A) :
    prob (fun f => hit R {w} e f ∧ e ∉ clean T A R l w f) ≤
      1/N^100*prob (hit R {w} e) := by
  let B (f) := hit R {w} e f ∧ ¬CleanAt T e f
  let D (f) := ∃ b ∈ A.erase e, hit R {w} e f ∧ conflict R l {w} e {w} b f
  have sub (f) (h : hit R {w} e f ∧ e ∉ clean T A R l w f) : B f ∨ D f := by
    by_cases m : CleanAt T e f
    · right
      by_contra z
      exact h.2 (mem_filter.mpr ⟨mem_filter.mpr ⟨he,h.1⟩,m,
        fun b hb u => z ⟨b,hb,h.1,u⟩⟩)
    exact Or.inl ⟨h.1,m⟩
  have u := unique_bound (S:={w}) (e:=e) r.uniform
    (by rw [card_singleton,a.uniform _ he,Nat.add_comm]) T
  rw [Fintype.card_fin,a.uniform _ he] at u
  refine (prob_mono sub).trans ((prob_or B D).trans
    ((add_le_add u (label_risk r a w he)).trans ?_))
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (risk_scale s a small) (prob_nonneg _)

end
end Ulam.Odd.Align
