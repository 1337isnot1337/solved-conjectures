import Conjectures.BksSkewNormality.Trace
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The variance of the content sum of the random shape

`C(V)` denotes the content sum of the random straight shape of a skew diagram.  Its first two
moments are traces, and a sign argument for the matrix `M` gives
`Var C(V) ≤ C(n,2) - E C(V) ≤ n (n - 1)`.
-/

open scoped Classical
open Finset Matrix

namespace BksSkewNormality

variable {h : ℕ}

/-- The sum of column index minus row index. -/
def content (s : Diagram) : ℝ := ∑ p ∈ s, ((p.2 : ℝ) - p.1)

/-- The average over the standard tableaux. -/
noncomputable def Ex (s : Diagram) (g : Filling s → ℝ) : ℝ := (∑ f ∈ tabs s, g f) / (tabs s).card

theorem Prof.Fd_pos {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l) (hh : ∀ i, h ≤ i → l i = 0) :
    0 < Fd l (tv h m) := by
  have h1 := hp.card_RW_eq hh
  have h2 : 0 < (RW s).card := by rw [hp.card_RW]; exact card_tabs_pos s
  have h3 : (0 : ℝ) < (s.card.factorial : ℝ) * Fd l (tv h m) := by rw [← h1]; exact_mod_cast h2
  exact pos_of_mul_pos_right h3 (by positivity)

theorem Prof.Ex_eq {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l) (hh : ∀ i, h ≤ i → l i = 0)
    (g : List Bool → ℝ) : Ex s (fun f => g (des f)) * (s.card.factorial * Fd l (tv h m)) =
      ∑ w ∈ RW s, g (dsc w) := by
  rw [hp.sum_RW fun w => g (dsc w), ← hp.card_RW_eq hh, hp.card_RW, Ex, div_mul_cancel₀]
  exact_mod_cast (card_tabs_pos s).ne'

theorem Prof.move_zero {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l) (hh : ∀ i, h ≤ i → l i = 0)
    {u : Fin h → ℤ} (hu : (s.card : ℤ) < ∑ a, u a) : Fd l (tv h m + u) = 0 := by
  refine Fd_sum l ?_
  have := hp.card_eq hh
  simp only [Pi.add_apply, sum_add_distrib]; omega

theorem Prof.first_moment {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l)
    (hh : ∀ i, h ≤ i → l i = 0) : Ex s (fun f => sg (des f)) * (s.card * (s.card - 1)) =
      (TT l (tv h m) 2).trace := by
  have hF := hp.Fd_pos hh
  have h0 : Fd l (tv h m) * (TT l (tv h m) 2).trace = ∑ a, Fd l (tv h m + Pi.single a 2) := by
    simp only [Fd_single_eq hF.ne', ← mul_sum]; rfl
  by_cases hn : 2 ≤ s.card
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hn
    have h1 := hp.sum_sg hh (by omega) (fun _ => 1) ((alt_Fd l).smul (n.factorial : ℝ))
      fun s' m' h' hc => by
        rw [sum_const, nsmul_one, h'.card_RW_eq hh, hc, hn, Nat.add_sub_cancel_left]
    simp only [mul_one, ← mul_sum] at h1
    rw [← hp.Ex_eq hh sg, ← h0] at h1
    have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [hn, Nat.add_comm, Nat.factorial_succ, Nat.factorial_succ] at h1
    rw [hn]; push_cast at h1 ⊢
    refine mul_left_cancel₀ (mul_ne_zero h2 hF.ne') ?_
    linear_combination h1
  · have h1 : ∑ a, Fd l (tv h m + Pi.single a 2) = 0 := sum_eq_zero fun a _ =>
      hp.move_zero hh (by rw [Finset.sum_pi_single']; simp; omega)
    rw [h1] at h0
    rw [(mul_eq_zero.1 h0).resolve_left hF.ne']
    have : s.card = 0 ∨ s.card = 1 := by omega
    rcases this with h | h <;> simp [h]

theorem Prof.third_move {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l)
    (hh : ∀ i, h ≤ i → l i = 0) :
    Ex s (fun f => rib (des f)) * (s.card * (s.card - 1) * (s.card - 2)) =
      (TT l (tv h m) 3).trace := by
  have hF := hp.Fd_pos hh
  have h0 : Fd l (tv h m) * (TT l (tv h m) 3).trace = ∑ a, Fd l (tv h m + Pi.single a 3) := by
    simp only [Fd_single_eq hF.ne', ← mul_sum]; rfl
  by_cases hn : 3 ≤ s.card
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hn
    have h1 := hp.sum_rib hh (by omega) ((alt_Fd l).smul (n.factorial : ℝ))
      fun s' m' h' hc => by
        rw [h'.card_RW_eq hh, hc, hn, Nat.add_sub_cancel_left]
    simp only [← mul_sum] at h1
    rw [← hp.Ex_eq hh rib, ← h0] at h1
    have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [hn, Nat.add_comm, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ] at h1
    rw [hn]; push_cast at h1 ⊢
    refine mul_left_cancel₀ (mul_ne_zero h2 hF.ne') ?_
    linear_combination h1
  · have h1 : ∑ a, Fd l (tv h m + Pi.single a 3) = 0 := sum_eq_zero fun a _ =>
      hp.move_zero hh (by rw [Finset.sum_pi_single']; simp; omega)
    rw [h1] at h0
    rw [(mul_eq_zero.1 h0).resolve_left hF.ne']
    have : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases this with h | h | h <;> simp [h]

theorem dsc_drop_two : ∀ w : List ℕ, dsc (w.drop 2) = (dsc w).drop 2
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: _ :: _ :: _ => by simp [dsc]

theorem sum_Fd_two {l : ℕ → ℕ} {v : Fin h → ℤ} (hF : Fd l v ≠ 0) :
    ∑ a, ∑ b, Fd l (v + Pi.single a 2 + Pi.single b 2) =
      Fd l v * ((TT l v 2).trace ^ 2 - (TT l v 2 * TT l v 2).trace + (TT l v 4).trace) := by
  have h1 : ∀ a b, Fd l (v + Pi.single a 2 + Pi.single b 2) = Fd l v *
      (TT l v 2 a a * TT l v 2 b b - TT l v 2 a b * TT l v 2 b a +
        if b = a then TT l v 4 a a else 0) := by
    intro a b
    by_cases hab : b = a
    · subst hab
      rw [add_assoc, ← Pi.single_add, Fd_single_eq hF, ite_eq_left rfl]; norm_num
    · rw [Fd_two hF (Ne.symm hab), ite_eq_right hab, add_zero]
  simp only [h1, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [sq, Matrix.trace, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, ← sum_mul]

theorem Prof.fourth_move {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l)
    (hh : ∀ i, h ≤ i → l i = 0) :
    Ex s (fun f => sg (des f) * sg ((des f).drop 2)) *
        (s.card * (s.card - 1) * (s.card - 2) * (s.card - 3)) =
      (TT l (tv h m) 2).trace ^ 2 - (TT l (tv h m) 2 * TT l (tv h m) 2).trace +
        (TT l (tv h m) 4).trace := by
  have hF := hp.Fd_pos hh
  have h0 := sum_Fd_two (l := l) (v := tv h m) hF.ne'
  by_cases hn : 4 ≤ s.card
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hn
    have H := (alt_Fd (h := h) l).smul (n.factorial : ℝ)
    have h1 := hp.sum_sg hh (by omega) (fun w => sg (dsc w)) (H.sum_single 2)
      fun s' m' h' hc => by
        have h2 := h'.sum_sg hh (by omega) (fun _ => 1) H fun s₂ m₂ h₂ hc₂ => by
          rw [sum_const, nsmul_one, h₂.card_RW_eq hh, hc₂, hc, hn]
          congr 3; omega
        simpa using h2
    simp only [← mul_sum, dsc_drop_two] at h1
    rw [← hp.Ex_eq hh fun d => sg d * sg (d.drop 2)] at h1
    norm_num at h1
    rw [h0] at h1
    have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [hn, Nat.add_comm, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ] at h1
    rw [hn]; push_cast at h1 ⊢
    refine mul_left_cancel₀ (mul_ne_zero h2 hF.ne') ?_
    linear_combination h1
  · have h1 : ∑ a, ∑ b, Fd l (tv h m + Pi.single a 2 + Pi.single b 2) = 0 :=
      sum_eq_zero fun a _ => sum_eq_zero fun b _ => by
        rw [add_assoc]
        refine hp.move_zero hh ?_
        simp only [Pi.add_apply, sum_add_distrib, Finset.sum_pi_single']
        simp; omega
    rw [h1] at h0
    rw [(mul_eq_zero.1 h0.symm).resolve_left hF.ne']
    have : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]

/-! ## The matrix `M` -/

theorem Prof.trace_one {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l)
    (hh : ∀ i, h ≤ i → l i = 0) : (TT l (tv h m) 1).trace = s.card := by
  rw [trace_M (hp.Fd_pos hh).ne']
  have := congrArg (Int.cast : ℤ → ℝ) (hp.card_eq hh)
  push_cast at this ⊢; linarith

/-- For a straight shape the content sum is given by the trace of `M²`. -/
theorem Prof.content_eq {ν : Diagram} {l : ℕ → ℕ} (hp : Prof ν 0 l)
    (hh : ∀ i, h ≤ i → l i = 0) :
    2 * content ν = (TT l (tv h 0) 1 * TT l (tv h 0) 1).trace - ν.card ∧
      (Bd l (tv h 0) * Bd l (tv h 0)).trace =
        (ν.card : ℝ) ^ 2 - (TT l (tv h 0) 1 * TT l (tv h 0) 1).trace := by
  have hF := (hp.Fd_pos hh).ne'
  have hM : ∀ i j : Fin h, 0 < j.val → TT l (tv h 0) 1 i j = if i.val + 1 = j.val then 1 else 0 := by
    intro i j hj
    have h1 := Fd_update hF i j 1
    obtain ⟨j', hj'⟩ : ∃ j' : Fin h, j'.val + 1 = j.val := ⟨⟨j.val - 1, by omega⟩, by simp; omega⟩
    have h2 : tv h 0 j + 1 = tv h 0 j' := by simp only [tv, Pi.zero_apply]; omega
    rw [h2] at h1
    split_ifs with hi
    · have : i = j' := Fin.ext (by omega)
      subst this
      rw [Function.update_eq_self] at h1
      exact mul_left_cancel₀ hF (by rw [mul_one, ← h1])
    · have hne : i ≠ j' := by rintro rfl; exact hi hj'
      rw [Fd_tie l hne (by rw [Function.update_self, Function.update_of_ne hne.symm])] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hF
  have hS : ∀ i : Fin h, tv h 0 i = -(i.val : ℤ) := fun i => by simp [tv]
  have hdiag : ∀ i : Fin h, (tv h 0 i : ℝ) * TT l (tv h 0) 1 i i = 0 := by
    intro i
    by_cases hi : i.val = 0
    · rw [hS, hi]; simp
    · rw [hM i i (by omega), ite_eq_right (by omega), mul_zero]
  have hMS : (TT l (tv h 0) 1 * Sd (tv h 0)).trace = 0 := by
    rw [Matrix.trace]
    refine sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply, Sd, Matrix.mul_diagonal, mul_comm]; exact hdiag i
  have h1 := trace_MS hF
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_mul_comm (Sd _) (TT _ _ _), hMS] at h1
  have h2 : (Sd (tv h 0) * Sd (tv h 0)).trace = ∑ i : Fin h, (i.val : ℝ) ^ 2 := by
    rw [Sd, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact sum_congr rfl fun i _ => by rw [hS]; push_cast; ring
  rw [h2] at h1
  have h3 : 2 * content ν = ∑ i : Fin h, ((l i : ℝ) * (l i - 1) - 2 * i * l i) := by
    have hν : ν = (univ : Finset (Fin h)).biUnion fun i => (range (l i)).image fun j => (i.val, j) := by
      ext ⟨i, j⟩
      simp only [hp.mem, mem_biUnion, mem_univ, true_and, mem_image, mem_range, Prod.mk.injEq,
        Pi.zero_apply, Nat.zero_le]
      constructor
      · intro hj
        have : i < h := by by_contra hc; have := hh i (by omega); omega
        exact ⟨⟨i, this⟩, j, hj, rfl, rfl⟩
      · rintro ⟨i', j', hj, rfl, rfl⟩; exact hj
    rw [content, hν, sum_biUnion]
    · rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_image fun a _ b _ e => (Prod.mk.inj e).2]
      dsimp only
      rw [sum_sub_distrib, sum_const, card_range,
        nsmul_eq_mul]
      have : ∀ n : ℕ, 2 * ∑ j ∈ range n, (j : ℝ) = n * (n - 1) := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
      rw [mul_sub, this]; ring
    · intro a _ b _ hab
      simp only [Function.onFun, disjoint_left, mem_image]
      rintro x ⟨j, _, rfl⟩ ⟨j', _, e⟩
      exact hab (Fin.ext (Prod.mk.inj e).1.symm)
  have h4 : (ν.card : ℝ) = ∑ i : Fin h, (l i : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (hp.card_eq hh)
    push_cast at this
    rw [this, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [hS]; push_cast; ring
  have h5 : ∑ i : Fin h, ((l i : ℝ) - i) ^ 2 = ∑ i : Fin h, ((l i : ℝ) * (l i - 1) - 2 * i * l i) +
      ∑ i : Fin h, (i.val : ℝ) ^ 2 + ∑ i : Fin h, (l i : ℝ) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨by rw [h3, h4]; linarith, ?_⟩
  -- the commutator
  have h6 := hp.trace_one hh
  set M := TT l (tv h 0) 1 with hMdef
  have h7 : ∀ i j : Fin h, Bd l (tv h 0) i j = (tv h 0 i - tv h 0 j : ℝ) * M i j := fun i j => by
    rw [Bd, Matrix.sub_apply, Sd, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  have h9 : ∀ i : Fin h, 0 < i.val → M i i = 0 := fun i hi => by
    rw [hM i i hi, ite_eq_right (by omega)]
  rw [← h6, sq]
  have h8 : (Bd l (tv h 0) * Bd l (tv h 0)).trace =
      ∑ i, ∑ j, (M i i * M j j - M i j * M j i) := by
    rw [Matrix.trace]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [h7, h7, hS, hS]
    push_cast
    rcases Nat.eq_zero_or_pos i.val with hi | hi <;> rcases Nat.eq_zero_or_pos j.val with hj | hj
    · have : i = j := Fin.ext (by omega)
      subst this; ring
    · rw [h9 j hj, hM i j hj, hi]
      split_ifs with h
      · have : (j.val : ℝ) = 1 := by exact_mod_cast (by omega : j.val = 1)
        rw [this]; push_cast; ring
      · ring
    · rw [h9 i hi, hM j i hi, hj]
      split_ifs with h
      · have : (i.val : ℝ) = 1 := by exact_mod_cast (by omega : i.val = 1)
        rw [this]; push_cast; ring
      · ring
    · rw [h9 i hi, hM j i hi, hM i j hj]
      split_ifs with h h' <;> first | omega | ring
  rw [h8]
  simp only [sum_sub_distrib]
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [sum_mul_sum]

end BksSkewNormality
