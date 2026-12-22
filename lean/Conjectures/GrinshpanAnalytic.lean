import Conjectures.GrinshpanRemoval

namespace Grinshpan.Flow
open Finset
noncomputable section


open MeasureTheory Filter PowerSeries
open scoped Topology

/-- A coefficient trajectory after factoring out one power of f/z.
The Loewner equations and the classical coefficient bounds are inputs. -/
structure Analytic (p m : ℕ) (hp : 3 ≤ p) (R : ℝ → ℕ → ℂ)
    (T : ℝ → ℕ → ℝ) : Prop where
  ac : ∀ x ≤ 0, AbsolutelyContinuousOnInterval (potential (data hp) m R T) x 0
  initial : Tendsto (potential (data hp) m R T) atBot (𝓝 0)
  terminal : ∀ j ≤ m, T 0 j + T 0 (j+1) = ((m-j:ℕ):ℝ) + 1
  steps : ∀ᵐ x ∂volume, x ≤ (0:ℝ) → ∃ z v l c e A u B,
    Equations (data hp) m R T x z ∧ Recurs (data hp) (R x) z v l ∧
      Weights (T x) m ∧ Root.Hyp c e A ∧ Root.Normal c (2*p-3) u ∧
      Source p l B A ∧ ∀ j, v j = B*u j

variable {p m : ℕ} {R : ℝ → ℕ → ℂ} {T : ℝ → ℕ → ℝ} {hp : 3 ≤ p}

theorem trajectory (hw : Window p m) (h : Analytic p m hp R T) :
    Trajectory (data hp) m R T := by
  refine ⟨h.ac,h.initial,h.terminal,?_⟩
  filter_upwards [h.steps] with x hx h0
  obtain ⟨z,v,l,c,e,A,u,B,he,hr,ht,hc,hu,hs,hv⟩ := hx h0
  exact ⟨z,v,l,_,he,hr,ht,allocation hp hw hc hu hs hv hr⟩

def OnePower (p m : ℕ) (f : PowerSeries ℂ) (F : PowerSeries ℝ) :=
  ∃ (hp : 3 ≤ p) (R : ℝ → ℕ → ℂ) (T : ℝ → ℕ → ℝ) (s : ℝ), 0 < s ∧ Analytic p m hp R T ∧
    (∀ j, coeff j F = s * (data hp).h j) ∧
    (∀ j, coeff j f = (coeff (R:=ℝ) j F : ℂ) * R 0 j)

theorem estimate {f : PowerSeries ℂ} {F : PowerSeries ℝ}
    (hw : Window p m) (h : OnePower p m f F) : Squares f F m := by
  obtain ⟨hp,R,T,s,hs,ha,hF,hf⟩ := h
  have ht := trajectory hw ha
  refine ⟨R 0,fun j => by rw [hF]; exact (mul_pos hs ((data hp).hp _)).le,hf,?_⟩
  rw [← Finset.Nat.sum_antidiagonal_swap,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  convert mul_nonneg hs.le (nonnegative ht) using 1
  rw [potential,mul_sum]
  apply sum_congr rfl
  intro j hj
  dsimp only [Prod.swap,deficit]
  rw [hF,ht.terminal j (Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

end
end Grinshpan.Flow
