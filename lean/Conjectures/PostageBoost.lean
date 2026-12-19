import Conjectures.PostageScale

namespace Postage
open Finset
noncomputable section

open Filter
open scoped Topology
variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {D d Q u v : ℕ} {C L : ℝ}

/-- One fixed basis can be used on an unbounded polynomial sequence of
scales. The integer Q controls the overhead. -/
def Boost (pos : Bool) (h n k Q : ℕ) :=
  ∃ D d : ℕ, 0 < D ∧ 0 < d ∧ ∀ᶠ u in atTop,
    Q * F pos h (n*(scale D d u)^h) ≤ (Q+2*h+4)*k*scale D d u

def inflation (h Q : ℕ) : ℝ := (1 + ((2*h+4:ℕ):ℝ)/Q)*(1 + 1/(Q:ℝ))

theorem inflation_pos (h Q : ℕ) : 0 < inflation h Q := by unfold inflation; positivity

theorem inflation_limit (h : ℕ) :
    Tendsto (fun Q : ℕ => (inflation h Q)^h) atTop (𝓝 1) := by
  simpa only [inflation,one_mul,one_pow] using ((small ((2*h+4:ℕ):ℝ)).mul (small 1)).pow h

theorem convert_bound (hq : 0 < Q) (hf : Q ≤ F pos h n)
    (hk : k ≤ F pos h n+1) (hu : Q * F pos h m ≤ (Q+2*h+4)*k*u) :
    (F pos h m:ℝ) ≤ inflation h Q * F pos h n * u := by
  have hq' : 0 < (Q:ℝ) := by exact_mod_cast hq
  have hk' : (k:ℝ) ≤ (1 + 1/(Q:ℝ)) * F pos h n := by
    have hz : (1:ℝ) ≤ F pos h n / (Q:ℝ) := (one_le_div hq').mpr (by exact_mod_cast hf)
    have hv : (k:ℝ) ≤ F pos h n + (1:ℝ) := by exact_mod_cast hk
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith
  have he : (Q:ℝ) * (1+((2*h+4:ℕ):ℝ)/Q) = (↑(Q+2*h+4:ℕ):ℝ) := by
    rw [add_assoc,Nat.cast_add]
    field_simp
    push_cast
    ring
  apply le_of_mul_le_mul_left _ hq'
  rw [inflation,← mul_assoc,← mul_assoc,← mul_assoc,he,mul_assoc (↑(Q+2*h+4:ℕ):ℝ)]
  calc
    _ ≤ (↑(Q+2*h+4:ℕ):ℝ) * k * u := by exact_mod_cast hu
    _ ≤ _ := by gcongr

theorem via_larger (hh : 0 < h) (hn : 0 < n) (hs : 0 < u)
    (hl : n*u^h ≤ m) (hu : m ≤ n*v^h)
    (hb : (F pos h (n*v^h):ℝ) ≤ inflation h Q * F pos h n * v) :
    ratio pos h m ≤ (inflation h Q)^h * ratio pos h n * ((v:ℝ) / u)^h := by
  have hf : (F pos h m:ℝ) ≤ inflation h Q * F pos h n * v :=
    (Nat.cast_le.mpr (monotone pos hh hu)).trans hb
  have hpos : 0 ≤ inflation h Q := (inflation_pos _ _).le
  have hv : (n:ℝ)*u^h ≤ (m:ℝ) := by exact_mod_cast hl
  calc
    _ ≤ (inflation h Q * F pos h n * v)^h / ((n:ℝ) * u^h) := by
      unfold ratio
      gcongr
    _ = _ := by
      unfold ratio
      rw [mul_pow,mul_pow,div_pow]
      ring

end
end Postage
