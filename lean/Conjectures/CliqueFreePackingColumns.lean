import Conjectures.CliqueFreePackingDual

/-!
# Operation columns and dual budgets

A column has one multiplier operation and a nonnegative vector
of drop rates. A zero multiplier rate permits pure drops.
The support price y here includes the vertex weight.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {I B : Type} [Fintype I] [DecidableEq I] {H : SimpleGraph I}
    {w : I → ℝ} {part : I → B} {A g Λ : ℝ}

structure Atom (H : SimpleGraph I) (part : I → B) (w : I → ℝ) (A Λ : ℝ) where
  support : Finset I
  scope : Scope H part Λ support
  nonempty : support.Nonempty
  weight : (∑ i ∈ support, w i) ≤ supportCap Λ
  mult : I → ℝ
  off : ∀ i, i ∉ support → mult i = 1
  bounds : ∀ i, 0 ≤ mult i ∧ mult i ≤ upper A Λ
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  drop : I → ℝ
  drop_nonneg : ∀ i, 0 ≤ drop i

def multiplier (H : SimpleGraph I) (w m : I → ℝ) (i : I) :=
  w i * charge (m i) +
    w i * ∑ j ∈ neighbors H i, w j * ((m i - 1)*(m j - 1))

def Atom.cost (a : Atom H part w A Λ) (i : I) :=
  a.rate * multiplier H w a.mult i + a.drop i * w i * (Λ - load (neighbors H) w i) -
    w i * ∑ j ∈ neighbors H i, a.drop j * w j

def Atom.usage (a : Atom H part w A Λ) (i : I) :=
  a.drop i + if i ∈ a.support then a.rate else 0

def column (a : Atom H part w A Λ) : I ⊕ I → ℝ := Sum.elim a.cost a.usage

def Valid (H : SimpleGraph I) (part : I → B) (w : I → ℝ) (A Λ : ℝ) (x y : I → ℝ) :=
  ∀ a : Atom H part w A Λ, 0 ≤ (∑ i, x i*a.cost i) + ∑ i, y i*a.usage i

def Objective (H : SimpleGraph I) (w x y : I → ℝ) (g Λ : ℝ) :=
  ∑ i, x i*triangles (neighbors H) w i ≤
    g*(∑ i, x i*w i*load (neighbors H) w i) + Λ^4/2 * ∑ i, y i

def Bound (H : SimpleGraph I) (part : I → B) (w : I → ℝ) (A g Λ : ℝ) :=
  ∀ x y, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
    Valid H part w A Λ x y → Objective H w x y g Λ

def live (H : SimpleGraph I) (i : I) := (neighbors H i).Nonempty

def slack (H : SimpleGraph I) (w : I → ℝ) (i : I) :=
  if live H i then w i*load (neighbors H) w i else 1

def target (H : SimpleGraph I) (w : I → ℝ) (g Λ : ℝ) : I ⊕ I → ℝ :=
  Sum.elim (fun i =>
    g*w i*load (neighbors H) w i - triangles (neighbors H) w i + slack H w i)
    (fun _ => Λ^4)

omit [DecidableEq I] in
theorem slack_pos (hw : ∀ i, 0 < w i) (H : SimpleGraph I) (i : I) :
    0 < slack H w i := by
  unfold slack
  split
  next h => exact mul_pos (hw i) (sum_pos (fun j _ => hw j) h)
  exact zero_lt_one

omit [DecidableEq I] in
theorem target_price (H : SimpleGraph I) (w : I → ℝ) (g Λ : ℝ) (v : I ⊕ I → ℝ) :
    (∑ i, v i * target H w g Λ i) =
      g*(∑ i, v (.inl i)*w i*load (neighbors H) w i) -
      (∑ i, v (.inl i)*triangles (neighbors H) w i) +
      (∑ i, v (.inl i)*slack H w i) + Λ^4*(∑ i, v (.inr i)) := by
  rw [Fintype.sum_sum_type]
  simp only [target,Sum.elim_inl,Sum.elim_inr,mul_add,mul_sub,sum_add_distrib,
    sum_sub_distrib,mul_sum]
  congr 3
  · exact sum_congr rfl fun _ _ => by ring
  funext i
  ring

private theorem vanish {T : Type} [Fintype T] {x z : T → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hz : ∀ i, 0 < z i) (small : ∑ i, x i*z i ≤ 0) (i : T) : x i = 0 := by
  refine (hx i).eq_or_lt.elim Eq.symm (fun hp => False.elim ?_)
  have h := single_le_sum (f:=fun i => x i*z i)
    (fun j _ => mul_nonneg (hx j) (hz j).le) (mem_univ i)
  exact (not_lt_of_ge (h.trans small)) (mul_pos hp (hz i))

theorem Bound.realize (bound : Bound H part w A g Λ) (hw : ∀ i, 0 < w i)
    (hl : 0 < Λ) : target H w g Λ ∈ achievable (column (H:=H) (part:=part) (w:=w) (A:=A) (Λ:=Λ)) := by
  apply of_dual
  intro v hv hc nonpos
  have hx (i) := hv (.inl i)
  have hy (i) := hv (.inr i)
  have valid : Valid H part w A Λ (fun i => v (.inl i)) (fun i => v (.inr i)) := by
    intro a
    have h := hc a
    rw [Fintype.sum_sum_type] at h
    exact h
  have pay := bound _ _ hx hy valid
  unfold Objective at pay
  rw [target_price] at nonpos
  have s0 := sum_nonneg (s:=univ) fun i _ => mul_nonneg (hx i) (slack_pos hw H i).le
  have y0 := sum_nonneg (s:=univ) fun i _ => hy i
  have e : 0 ≤ Λ^4/2 := by positivity
  ext i
  cases i with
  | inl j =>
    exact vanish hx (slack_pos hw H)
      (by linarith only [pay,nonpos,mul_nonneg e y0]) j
  | inr j =>
    refine vanish hy (fun _ => (by positivity : 0 < Λ^4/2)) ?_ j
    rw [← sum_mul]
    linarith only [pay,nonpos,s0]

end Dual

end
end CliqueFreePacking.Drift
