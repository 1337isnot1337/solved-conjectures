import Conjectures.CliqueFreePackingSharpFreedman
import Conjectures.CliqueFreePackingLocal

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

section
variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

def avg (p : Ω → ℝ) (f : Ω → ℝ) := ∑ s, p s * f s

def chance (p : Ω → ℝ) (E : Ω → Prop) := ∑ s ∈ univ.filter E, p s

theorem chance_eq (p : Ω → ℝ) (E : Ω → Prop) :
    chance p E = avg p (fun s => if E s then 1 else 0) := by
  rw [chance,sum_filter,avg]
  simp only [mul_ite,mul_one,mul_zero]

end

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] {p : V → S → ℝ}

def law (p : V → S → ℝ) (ω : V → S) := ∏ z, p z (ω z)

omit [DecidableEq V] [Fintype S] in
theorem law_nonneg (hp : ∀ z s, 0 ≤ p z s) (ω : V → S) : 0 ≤ law p ω :=
  prod_nonneg fun z _ => hp z _

theorem law_sum (hs : ∀ z, ∑ s, p z s = 1) : ∑ ω, law p ω = 1 := by
  unfold law
  rw [← Fintype.prod_sum p]
  simp [hs]

theorem law_product (p : V → S → ℝ) (f : V → S → ℝ) :
    avg (law p) (fun ω => ∏ z, f z (ω z)) = ∏ z, avg (p z) (f z) := by
  simp only [avg,law,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun z s => p z s * f z s)).symm

theorem law_at (hs : ∀ z, ∑ s, p z s = 1) (z : V) (f : S → ℝ) :
    avg (law p) (fun ω => f (ω z)) = avg (p z) f := by
  let g (i : V) (s : S) := if i = z then f s else 1
  have e (ω : V → S) : (∏ i, g i (ω i)) = f (ω z) := by simp [g]
  have e' (i : V) : avg (p i) (g i) = if i = z then avg (p z) f else 1 := by
    by_cases hi : i = z <;> simp [g,hi,avg,hs]
  simpa only [e,e',prod_ite_eq',mem_univ,ite_true] using law_product p g

theorem law_coord (hs : ∀ z, ∑ s, p z s = 1) (z : V) (E : S → Prop) :
    chance (law p) (fun ω => E (ω z)) = chance (p z) E := by
  rw [chance_eq,chance_eq]
  exact law_at hs z (fun s => if E s then 1 else 0)

end
end ABSS
