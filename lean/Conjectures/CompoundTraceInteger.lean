import Conjectures.CompoundTraceAmplification

/-! Columnwise clearing of denominators in the ordinary permanent
requests. The same integer scale works for every permutation term,
including the empty product in order zero. -/

namespace CompoundTrace.IntegerQuery
open Finset Amplification
noncomputable section

variable {J : Type} [Fintype J]

def column (M : J → J → ℚ) (j : J) : ℕ := ∏ i, (M i j).den

def scale (M : J → J → ℚ) : ℕ := ∏ j, column M j

theorem scale_pos (M : J → J → ℚ) : 0 < scale M :=
  prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _

private theorem digits_le (M : J → J → ℚ) (i j : J) :
    max (M i j).num.natAbs.size (M i j).den.size ≤ digits M :=
  le_trans (le_sup (f:=fun j => max (M i j).num.natAbs.size (M i j).den.size) (mem_univ j))
    (le_sup (f:=fun i => univ.sup fun j => max (M i j).num.natAbs.size (M i j).den.size) (mem_univ i))

private theorem product_width {b : ℕ} {f : J → ℕ} (hf : ∀ j, (f j).size ≤ b) :
    (∏ j, f j).size ≤ Fintype.card J * b + 1 := by
  have h : (∏ j, f j) ≤ ∏ _ : J, 2^b :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun j _ => (Nat.size_le.mp (hf j)).le
  rw [prod_const,card_univ, ← pow_mul,mul_comm b] at h
  simpa only [Nat.size_pow] using Nat.size_le_size h

theorem scale_width (M : J → J → ℚ) :
    (scale M).size ≤ Fintype.card J * (Fintype.card J * digits M + 1) + 1 :=
  product_width fun j => product_width fun i =>
    (le_max_right _ _).trans (digits_le M i j)

variable [DecidableEq J]

def integer (M : J → J → ℚ) (i j : J) : ℕ :=
  ∏ t, if t = i then (M t j).num.natAbs else (M t j).den

theorem entry_width (M : J → J → ℚ) (i j : J) :
    (integer M i j).size ≤ Fintype.card J * digits M + 1 := by
  apply product_width
  intro t
  split
  · exact (le_max_left _ _).trans (digits_le M t j)
  · exact (le_max_right _ _).trans (digits_le M t j)

theorem exact_entry {M : J → J → ℚ} (hm : ∀ i j, 0 ≤ M i j) (i j : J) :
    (integer M i j:ℚ) = (column M j:ℚ) * M i j := by
  have hnum : ((M i j).num.natAbs : ℚ) = ((M i j).num : ℚ) := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hm i j))]
  have he : (∏ t ∈ univ.erase i, if t = i then (M t j).num.natAbs else (M t j).den) =
      ∏ t ∈ univ.erase i, (M t j).den :=
    prod_congr rfl fun t ht => ite_eq_right (mem_erase.mp ht).1
  unfold integer column
  rw [← mul_prod_erase _ _ (mem_univ i),ite_eq_left rfl,he,
    ← mul_prod_erase univ (fun t => (M t j).den) (mem_univ i),Nat.cast_mul,Nat.cast_mul,hnum]
  have h : (M i j).num = (M i j : ℚ) * (M i j).den := by
    exact (div_eq_iff (by exact_mod_cast (M i j).den_ne_zero)).mp (Rat.num_div_den _)
  rw [h]
  ring

theorem exact_permanent {M : J → J → ℚ} (hm : ∀ i j, 0 ≤ M i j) :
    ((Matrix.of (integer M)).permanent:ℚ) = (scale M:ℚ) * (Matrix.of M).permanent := by
  simp only [Matrix.permanent,Matrix.of_apply,Nat.cast_sum,Nat.cast_prod,exact_entry hm,
    prod_mul_distrib,scale,mul_sum]

def Good (M : J → J → ℕ) (z : ℚ) :=
  3/4 * ((Matrix.of M).permanent:ℚ) ≤ z ∧ z ≤ 5/4 * ((Matrix.of M).permanent:ℚ)

theorem relative_iff {M : J → J → ℚ} (hm : ∀ i j, 0 ≤ M i j) (z : ℚ) :
    Good (integer M) z ↔
      3/4 * (Matrix.of M).permanent ≤ z / scale M ∧
      z / scale M ≤ 5/4 * (Matrix.of M).permanent := by
  have hs : 0 < (scale M:ℚ) := by exact_mod_cast scale_pos M
  rw [Good, exact_permanent hm, le_div_iff₀ hs, div_le_iff₀ hs]
  ring_nf

variable {I : Type} [LinearOrder I] [Fintype I] {Q : I → I → ℚ} {ε : ℚ} {δ : ℝ}

theorem request_width (hQ : ∀ i j, 0 ≤ Q i j) (ε : ℚ) (a : Schedule Q ε) :
    let n := Fintype.card I
    let t := duration n ε
    let D := closed (request Q ε a)
    let B := t*n*(digits Q + 3 * steps n (digits Q) t * (t+1).size + 2) + 1
    (∀ i j, (integer D i j).size ≤ B) ∧ (scale D).size ≤ t*n*B + 1 := by
  have hd := request_digits hQ ε a
  dsimp only at hd
  have hh := (requests hQ ε a).1
  have h := Nat.succ_le_succ (Nat.mul_le_mul_left (Fintype.card (request Q ε a).V) hd)
  dsimp only
  rw [← hh]
  exact ⟨fun i j => (entry_width _ i j).trans h, (scale_width _).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ h))⟩

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

/-- It suffices to estimate the ordinary permanent of integer matrices
to relative error 1/4 with success probability at least 3/4. The same
randomness may be used across all queries of one trial. -/
theorem integer_reduction (hQ : ∀ i j, 0 ≤ Q i j) (k : Degree I)
    (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ) (hp : Law p)
    (z : Ω → Schedule Q ε → ℚ)
    (hz : ∀ a : Schedule Q ε, 3/4 ≤ chance p (fun x =>
      Good (integer (closed (request Q ε a))) (z x a))) :
    let r := confidenceExponent (Fintype.card (Schedule Q ε)) δ
    let e := (AssignmentSolver.solve Q).e
    let reply := fun x a => z x a / scale (closed (request Q ε a))
    let out := fun ω => approximation Q ε k e (Amplification.estimates r reply ω)
    (∀ ω, 0 ≤ out ω) ∧
    (rho (lift Q) k = 0 → ∀ ω, out ω = 0) ∧
    1-δ ≤ chance (independent p (3*r)) (fun ω => Close ε (rho (lift Q) k) (out ω)) := by
  apply fixed_error_reduction hQ k he h1 hd hp
    (fun x a => z x a / scale (closed (request Q ε a)))
  intro a
  have heq : (fun x => Good (integer (closed (request Q ε a))) (z x a)) =
      (fun x => Succeeds (request Q ε a) (z x a / scale (closed (request Q ε a)))) :=
    funext fun x => propext (relative_iff (requests hQ ε a).2 (z x a))
  rw [← heq]
  exact hz a

/-- Rescaling a signed oracle answer cannot increase its numerator.
The denominator needs at most the additional bits of the integral scale. -/
theorem rescale_width (z : ℚ) {d B W : ℕ} (hd : 0 < d) (hw : d.size ≤ W)
    (hz : z.num.natAbs.size ≤ B ∧ z.den.size ≤ B) :
    (z / d).num.natAbs.size ≤ B ∧ (z / d).den.size ≤ B + W := by
  have hD := Nat.mul_pos z.den_pos hd
  have he : z / d = Rat.divInt z.num (↑(z.den*d)) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast,Nat.cast_mul, ← div_div, Rat.num_div_den]
  obtain ⟨c,hc,hden⟩ := Rat.num_den_mk (by exact_mod_cast hD.ne') he
  have hn := congrArg Int.natAbs hc
  have hm := congrArg Int.natAbs hden
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hn hm
  have hp : 0 < c.natAbs := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hm; omega)
  constructor
  · exact (Nat.size_le_size ((Nat.le_mul_of_pos_left _ hp).trans hn.ge)).trans hz.1
  · refine (Nat.size_le_size ((Nat.le_mul_of_pos_left _ hp).trans hm.ge)).trans ?_
    rw [Nat.size_le,pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.size_le.mp hz.2).le)
      (Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp hw) (by positivity))

theorem replies {B : ℕ} (hQ : ∀ i j, 0 ≤ Q i j) (z : Schedule Q ε → ℚ) (hz : ReplyBits z B) :
    let n := Fintype.card I
    let t := duration n ε
    let W := t*n*(digits Q + 3 * steps n (digits Q) t * (t+1).size + 2) + 1
    ReplyBits (fun a => z a / scale (closed (request Q ε a))) (B + (t*n*W + 1)) := by
  intro n t W a
  have h := rescale_width (z a) (scale_pos _) (request_width hQ ε a).2 (hz a)
  exact ⟨h.1.trans (Nat.le_add_right _ _),h.2⟩

end
end CompoundTrace.IntegerQuery
