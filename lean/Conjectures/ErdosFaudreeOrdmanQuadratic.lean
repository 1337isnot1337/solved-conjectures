import Conjectures.ErdosFaudreeOrdmanDual

/-! A clique supports no positive quadratic form of a feasible dual
on nonnegative vectors. Average over repeated draws from the normalized
vector. The induction conditions on an arbitrary prefix of fixed labels. -/

namespace ErdosFaudreeOrdmanRectangle.Dual
open Finset
noncomputable section

variable {I C : Type} [Fintype I] {S : C → Finset I} {Y : I → I → ℝ}
  {p : I → ℝ} {c : C}

private def profileScore (Y : I → I → ℝ) {V : Type} [Fintype V] (f : V → I) :=
  ∑ i, ((∑ j, Y (f i) (f j)) - Y (f i) (f i))

private def row (Y : I → I → ℝ) (p : I → ℝ) (i : I) := ∑ j, p j * Y i j

omit [Fintype I] in
private theorem append (h : Dual S Y) {V : Type} [Fintype V] (f : V → I) (i : I) :
    profileScore Y (fun j : Option V => j.elim i f) =
      profileScore Y f + 2 * ∑ j, Y (f j) i := by
  have eq (j : V) : Y (f j) i + (∑ k, Y (f j) (f k)) - Y (f j) (f j) =
      Y (f j) i + ((∑ k, Y (f j) (f k)) - Y (f j) (f j)) := by ring
  simp only [profileScore,Fintype.sum_option,Option.elim_none,Option.elim_some,
    add_sub_cancel_left,eq,sum_add_distrib]
  rw [show (∑ j, Y i (f j)) = ∑ j, Y (f j) i from
    sum_congr rfl fun j _ => h.sym _ _]
  ring

private theorem draws (h : Dual S Y) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hc : ∀ i, 0 < p i → i ∈ S c) (k : ℕ)
    {V : Type} [Fintype V] (f : V → I) (hf : ∀ j, f j ∈ S c) :
    profileScore Y f + 2*k*(∑ j, row Y p (f j)) +
      k*((k:ℝ)-1)*bilinear p Y p ≤ 2 := by
  induction k generalizing V with
  | zero =>
    simpa only [profileScore,Nat.cast_zero,mul_zero,zero_mul,add_zero] using
      h.profile V f (fun i j _ => ⟨c,hf i,hf j⟩)
  | succ k ih =>
    let a := profileScore Y f
    let b := ∑ j, row Y p (f j)
    let d := bilinear p Y p
    let g (i : I) := ∑ j, Y (f j) i
    have each (i : I) : p i * (a + 2*g i + 2*k*(row Y p i + b) + k*((k:ℝ)-1)*d) ≤
        p i * 2 := by
      rcases (hp i).eq_or_lt with hz|hi
      · rw [← hz,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ hi.le
      have ht := ih (fun j : Option V => j.elim i f)
        (by rintro (_|j); exact hc i hi; exact hf j)
      rw [append h f i,Fintype.sum_option] at ht
      exact ht
    have hg : (∑ i, p i * g i) = b := by
      simp only [g,mul_sum]
      exact sum_comm
    have hd : (∑ i, p i * row Y p i) = d := rfl
    rw [Nat.cast_succ]
    change a + 2*((k:ℝ)+1)*b + ((k:ℝ)+1)*((k:ℝ)+1-1)*d ≤ 2
    calc
      _ = (∑ i, p i) * (a + 2*k*b + k*((k:ℝ)-1)*d) +
          2 * (∑ i, p i * g i) + 2*k*(∑ i, p i * row Y p i) := by
            rw [hs,hg,hd]
            ring
      _ = ∑ i, p i * (a + 2*g i + 2*k*(row Y p i + b) + k*((k:ℝ)-1)*d) := by
            simp only [mul_sum,sum_mul,← sum_add_distrib]
            exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i, p i * 2 := sum_le_sum fun i _ => each i
      _ = 2 := by rw [← sum_mul,hs,one_mul]

theorem nonpositive (h : Dual S Y) (hp : ∀ i, 0 ≤ p i)
    (hc : ∀ i, 0 < p i → i ∈ S c) : bilinear p Y p ≤ 0 := by
  by_cases hz : p = 0
  · simp [hz,bilinear]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  let z := ∑ i, p i
  have hz' : 0 < z := lt_of_lt_of_le (lt_of_le_of_ne (hp i) (Ne.symm hi))
    (single_le_sum (fun j _ => hp j) (mem_univ i))
  let b (i : I) := p i / z
  have eq : bilinear p Y p = z * (z * bilinear b Y b) := by
    simp only [bilinear,b,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by field_simp
  suffices hn : bilinear b Y b ≤ 0 by
    rw [eq]
    exact mul_nonpos_of_nonneg_of_nonpos hz'.le (mul_nonpos_of_nonneg_of_nonpos hz'.le hn)
  by_contra! hd
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / bilinear b Y b)
  have hh := draws (c:=c) (p:=b) h (fun i => div_nonneg (hp i) hz'.le)
    (by unfold b; rw [← sum_div]; exact div_self hz'.ne')
    (fun i ht => hc i ((div_pos_iff_of_pos_right hz').mp ht)) (k+1) (fun j : Empty => j.elim)
    (fun j => j.elim)
  simp [profileScore] at hh
  nlinarith [(div_lt_iff₀ hd).mp hk, mul_nonneg (sq_nonneg (k:ℝ)) hd.le]

end
end ErdosFaudreeOrdmanRectangle.Dual
