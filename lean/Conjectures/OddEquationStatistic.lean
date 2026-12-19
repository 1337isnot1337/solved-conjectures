import Conjectures.OddEquationWeights
import Conjectures.OddEquationDegrees
import Mathlib.Algebra.BigOperators.Field

namespace OddEquation.Law
open Finset
noncomputable section

open scoped Classical
variable (e : Law) {r n : ℕ} {p q : Paint r n}

def ticket (x : e.Tuple n) (c : Fin r) (p : Paint r n) := ∏ i, p c (x i)

theorem ticket_pin (hp : Distribution p) {x : e.Tuple n} (hx : Function.Injective x)
    (j : Fin n) (c : Fin r) :
    ∑ d, p d j * e.ticket x c (pin p j d) = e.ticket x c p := by
  by_cases h : ∃ i, x i = j
  · obtain ⟨i,rfl⟩ := h
    let a := ∏ k ∈ univ.erase i, p c (x k)
    have he (d : Fin r) : e.ticket x c (pin p (x i) d) = pin p (x i) d c (x i) * a := by
      rw [ticket,← mul_prod_erase _ _ (mem_univ i)]
      congr 1
      exact prod_congr rfl fun k hk => pin_off _ _ _ _ _ (hx.ne (mem_erase.mp hk).1)
    simp_rw [he,← mul_assoc]
    rw [← sum_mul,hp.average_pin,ticket,← mul_prod_erase _ _ (mem_univ i)]
  · push Not at h
    have he (d : Fin r) : e.ticket x c (pin p j d) = e.ticket x c p :=
      prod_congr rfl fun i _ => pin_off _ _ _ _ _ (h i)
    simp_rw [he,hp.average_const]

def tally (s : Finset (e.Tuple n)) (p : Paint r n) := ∑ c, ∑ x ∈ s, e.ticket x c p

def stat (p : Paint r n) := e.tally (e.simple n) p / (n:ℝ)^(e.d-1)

theorem stat_pin (hp : Distribution p) (j : Fin n) :
    ∑ d, p d j * e.stat (pin p j d) = e.stat p := by
  simp only [stat,tally,← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x hx => e.ticket_pin hp (mem_filter.mp hx).2 j c

theorem ticket_unit (hp : Distribution p) (x : e.Tuple n) (c : Fin r) :
    0 ≤ e.ticket x c p ∧ e.ticket x c p ≤ 1 :=
  ⟨prod_nonneg fun _ _ => hp.positive _ _,
    prod_le_one₀ (fun _ _ => hp.positive _ _) fun _ _ => hp.le _ _⟩

theorem ticket_change (hp : Distribution p) (hq : Distribution q) {j : Fin n}
    (ho : Off j p q) (x : e.Tuple n) (c : Fin r) :
    |e.ticket x c p-e.ticket x c q| ≤ if ∃ i, x i = j then (1:ℝ) else 0 := by
  split
  · obtain ⟨ha,hb⟩ := e.ticket_unit hp x c
    obtain ⟨hc,hd⟩ := e.ticket_unit hq x c
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rename_i hn
    push Not at hn
    rw [show e.ticket x c p = e.ticket x c q from prod_congr rfl fun i _ => ho _ _ (hn i)]
    simp

end
end OddEquation.Law
