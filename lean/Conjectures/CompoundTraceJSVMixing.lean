import Conjectures.CompoundTraceJSVKernel

/-! The variance of a bounded test function halves in each block
of 2 D |F| steps. Evaluation at the start costs its reciprocal mass. -/

namespace CompoundTrace.RandomTape.JSV.Chain
open Finset
noncomputable section

variable {Ω F : Type} [Fintype Ω] [Fintype F] [Nonempty F] (c : Chain Ω F)

def variance (g : Ω → ℝ) := c.average (fun x => (g x)^2) - c.average g ^ 2

def walk : ℕ → (Ω → ℝ) → Ω → ℝ
  | 0, g => g
  | n+1, g => c.step (walk n g)

theorem walk_add (s t : ℕ) (g : Ω → ℝ) : c.walk (s+t) g = c.walk t (c.walk s g) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg c.step ih

theorem walk_range {g : Ω → ℝ} (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (t : ℕ) :
    ∀ x, 0 ≤ c.walk t g x ∧ c.walk t g x ≤ 1 := by
  induction t with
  | zero => exact hg
  | succ t ih => exact c.step_range ih

theorem walk_average (t : ℕ) (g : Ω → ℝ) : c.average (c.walk t g) = c.average g := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk,c.stationary,ih]

private theorem centered (g : Ω → ℝ) (a : ℝ) :
    (∑ x, c.μ x*(a-g x)^2) = a^2 - 2*a*c.average g + c.average (fun x => (g x)^2) := by
  calc
    _ = ∑ x, (c.μ x*a^2 - 2*a*(c.μ x*g x) + c.μ x*(g x)^2) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← sum_mul,c.one,one_mul,← mul_sum]; rfl

theorem variance_eq (g : Ω → ℝ) :
    c.variance g = ∑ x, c.μ x*(c.average g - g x)^2 := by
  rw [c.centered,variance]
  ring

theorem variance_nn (g : Ω → ℝ) : 0 ≤ c.variance g := by
  rw [c.variance_eq]
  exact sum_nonneg fun x _ => mul_nonneg (c.pos x).le (sq_nonneg _)

theorem variance_le {g : Ω → ℝ} (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) : c.variance g ≤ 1 := by
  refine (sub_le_self _ (sq_nonneg _)).trans (le_trans ?_ c.one.le)
  exact sum_le_sum fun x _ => mul_le_of_le_one_right (c.pos x).le
    ((pow_le_pow_left₀ (hg x).1 (hg x).2 2).trans_eq (one_pow _))

theorem variance_pair (g : Ω → ℝ) :
    (∑ x, ∑ y, c.μ x*c.μ y*(g x-g y)^2) = 2*c.variance g := by
  have eq (x : Ω) : (∑ y, c.μ x*c.μ y*(g x-g y)^2) =
      c.μ x*(g x)^2 - (c.μ x*g x)*(2*c.average g) +
        c.μ x*c.average (fun y => (g y)^2) := by
    simp only [mul_assoc,← mul_sum,c.centered]
    ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← sum_mul,c.one,variance,average]
  ring

private theorem pointwise (g : Ω → ℝ) (x : Ω) :
    ∑ j, c.jump x j * (g x - g (c.flip j x))^2 ≤
      2 * (c.step (fun y => g y ^ 2) x - c.step g x ^ 2) := by
  let d (j : F) := g (c.flip j x) - g x
  let m := c.step g x - g x
  have avg : ∑ j, c.jump x j * d j = m := by
    unfold m
    rw [c.step_change,add_sub_cancel_left]
  have spread : 0 ≤ ∑ j, c.jump x j*(d j-2*m)^2 :=
    sum_nonneg fun j _ => mul_nonneg (c.jump_pos x j).le (sq_nonneg _)
  have expand (j : F) : c.jump x j*(d j-2*m)^2 =
      c.jump x j * (g x-g (c.flip j x))^2 - 4*m*(c.jump x j*d j) + c.jump x j*(4*m^2) := by
    unfold d
    ring
  simp only [expand,sum_add_distrib,sum_sub_distrib,← mul_sum,avg,← sum_mul] at spread
  have second : c.step (fun y => g y ^ 2) x = (g x)^2 +
      ∑ j, (c.jump x j * (g x-g (c.flip j x))^2 + 2*g x*(c.jump x j*d j)) := by
    rw [c.step_change]
    exact congrArg ((g x)^2 + ·) (sum_congr rfl fun _ _ => by unfold d; ring)
  rw [sum_add_distrib,← mul_sum,avg] at second
  have cost := mul_le_mul_of_nonneg_right (c.lazy x) (sq_nonneg m)
  unfold m at spread second cost
  linarith only [spread,second,cost]

theorem energy_drop (g : Ω → ℝ) :
    ∑ x, ∑ j, min (c.μ x) (c.μ (c.flip j x))*(g x-g (c.flip j x))^2 ≤
      4*(Fintype.card F : ℝ)*(c.variance g - c.variance (c.step g)) := by
  have h (x : Ω) : (∑ j, min (c.μ x) (c.μ (c.flip j x))*(g x-g (c.flip j x))^2) ≤
      4*(Fintype.card F : ℝ)*(c.μ x*c.step (fun y => g y ^ 2) x - c.μ x*c.step g x ^ 2) := by
    have hf := labels_pos (F:=F)
    have hx := c.pos x
    have le := mul_le_mul_of_nonneg_left (c.pointwise g x)
      (show 0 ≤ (2*(Fintype.card F:ℝ))*c.μ x by positivity)
    refine le_trans (le_of_eq ?_) (le.trans_eq (by ring))
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold jump
    field_simp
  refine (sum_le_sum fun x _ => h x).trans_eq ?_
  rw [← mul_sum,sum_sub_distrib]
  change _ * (c.average (c.step (fun y => g y ^ 2)) - c.average (fun y => c.step g y ^ 2)) = _
  rw [variance,variance,c.stationary,c.stationary]
  ring

def block (m D : ℕ) := 2*D*m

def steps (m D B p : ℕ) := block m D * (B+2*(p+1))

variable {c} {D : ℕ}

theorem Poincare.drop (h : c.Poincare D) (g : Ω → ℝ) :
    c.variance g ≤ (block (Fintype.card F) D:ℝ) * (c.variance g - c.variance (c.step g)) := by
  have le := (h g).trans (mul_le_mul_of_nonneg_left (c.energy_drop g) (Nat.cast_nonneg D))
  rw [c.variance_pair] at le
  unfold block
  push_cast
  linarith only [le]

private theorem block_pos (hd : 1 ≤ D) : 0 < (block (Fintype.card F) D : ℝ) := by
  have hf := labels_pos (F:=F)
  have : 0 < D := hd
  unfold block
  positivity

private theorem decays {q : ℝ} {V : ℕ → ℝ} (hp : 0 < q)
    (hn : ∀ n, 0 ≤ V n) (hd : ∀ n, V n ≤ q*(V n-V (n+1))) (n : ℕ) :
    (q+n)*V n ≤ q*V 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le : V (n+1) ≤ V n :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_right ((hn n).trans (hd n)) hp)
    push_cast
    linarith only [ih,hd n,le,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)]

theorem Poincare.halve (h : c.Poincare D) (hd : 1 ≤ D) (g : Ω → ℝ) :
    2 * c.variance (c.walk (block (Fintype.card F) D) g) ≤ c.variance g := by
  have hp := block_pos (F:=F) hd
  have hh := decays (V:=fun n => c.variance (c.walk n g)) hp
    (fun _ => c.variance_nn _) (fun _ => h.drop _) (block (Fintype.card F) D)
  apply le_of_mul_le_mul_left _ hp
  rw [walk] at hh
  linarith only [hh]

theorem Poincare.blocks (h : c.Poincare D) (hd : 1 ≤ D) (g : Ω → ℝ) (r : ℕ) :
    (2:ℝ)^r * c.variance (c.walk (block (Fintype.card F) D * r) g) ≤ c.variance g := by
  induction r with
  | zero => simp [walk]
  | succ r ih =>
    rw [Nat.mul_succ,c.walk_add,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h.halve hd _) (by positivity)).trans ih

theorem Poincare.mix (h : c.Poincare D) (hd : 1 ≤ D) {g : Ω → ℝ}
    (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) {x : Ω} {B : ℕ}
    (hx : 1 / (2:ℝ)^B ≤ c.μ x) (p : ℕ) :
    |c.walk (steps (Fintype.card F) D B p) g x - c.average g| ≤ 1 / (2:ℝ)^(p+1) := by
  let t := steps (Fintype.card F) D B p
  have hm : (c.average g - c.walk t g x)^2 / 2^B ≤ c.variance (c.walk t g) := by
    rw [c.variance_eq,c.walk_average,div_eq_mul_one_div,mul_comm]
    exact (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans
      (single_le_sum (f:=fun y => c.μ y*(c.average g-c.walk t g y)^2)
        (fun y _ => mul_nonneg (c.pos y).le (sq_nonneg _)) (mem_univ x))
  have hq := (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (2:ℝ)^(B+2*(p+1)) by positivity)).trans
      ((h.blocks hd g (B+2*(p+1))).trans (c.variance_le hg))
  rw [pow_add,mul_comm 2 (p+1),pow_mul] at hq
  have hz : (2:ℝ)^B ≠ 0 := by positivity
  rw [mul_comm ((2:ℝ)^B),mul_assoc,mul_div_cancel₀ _ hz] at hq
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,sub_sq_comm,div_pow,one_pow]
  exact (le_div_iff₀' (by positivity)).mpr hq

end
end CompoundTrace.RandomTape.JSV.Chain
