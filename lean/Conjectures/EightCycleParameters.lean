import Conjectures.EightCyclePrime

/-! The dimensions of the copy design and the two matrix coordinates.
The identity N·Q=D keeps every available shift in the design. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

def columns (k : ℕ) := k*k + (2*k+2)
def width (k : ℕ) := (16*k^2-1)*columns k
def E (k : ℕ) := (k+2)*columns k
def B (k : ℕ) := 16*E k
def J (k : ℕ) := (k+2)*width k
def P (k U : ℕ) := (k+2)*U
def row (k : ℕ) := B k * (k+1)^2
def colors (k : ℕ) := 3*E k
def escape (k : ℕ) := 2*(k+1)^2
def one (k : ℕ) := colors k + J k
def area (k U : ℕ) := U*(k*k*width k)
def box (k : ℕ) := colors k * 64 + row k * 2 + E k
def vertices (k U : ℕ) := P k U * box k + area k U + 2
def numerator (k U : ℕ) := P k U * one k + area k U
def density (k U : ℕ) := numerator k U - 2
def rectangle (k U : ℕ) := 4*(P k U * row k + 1) + 2

theorem E_pos (k : ℕ) : 0 < E k := by unfold E columns; positivity

theorem width_pos {k : ℕ} (hk : 0 < k) : 0 < width k := by
  unfold width columns
  have : 0 < 16*k^2-1 := by
    have : 0 < k^2 := by positivity
    omega
  positivity

theorem budget_eq {k : ℕ} (hk : 0 < k) : J k + E k = B k * k^2 := by
  have hp : 0 < k^2 := by positivity
  unfold J B E width
  rw [← mul_add,← add_one_mul,show 16*k^2-1+1 = 16*k^2 by omega]
  ring

theorem budget_power {k : ℕ} (hk : 0 < k) (p : ℕ) :
    p^J k * p^E k = (p^B k)^(k^2) := by
  rw [← pow_add,budget_eq hk,pow_mul]

theorem lower_degree {k U : ℕ} (hu : 0 < U) :
    2*U*k^2*width k + 2 ≤ numerator k U := by
  have hc := E_pos k
  have A : 0 < U*E k := by positivity
  unfold numerator P one colors J area
  nlinarith only [A,Nat.zero_le (k*U*E k),Nat.zero_le (k*U*width k),Nat.zero_le (U*width k)]

theorem degree_eq {k U : ℕ} (hu : 0 < U) :
    density k U + 2 = numerator k U := by
  have h := lower_degree (k:=k) hu
  unfold density
  omega

theorem degree_pos {k U : ℕ} (hk : 0 < k) (hu : 0 < U) : 0 < density k U := by
  have hw := width_pos hk
  have h : 0 < 2*U*k^2*width k := by positivity
  have le := lower_degree (k:=k) hu
  unfold density
  omega

end
end EightCycle.Power
