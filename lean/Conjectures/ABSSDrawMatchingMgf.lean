import Conjectures.ABSSDrawMatchingLaw

namespace ABSS.Draw
open Finset Real
open scoped Classical
noncomputable section

section
variable {V Ω : Type} [DecidableEq V] [Fintype Ω] {p : Ω → ℝ}
variable {X T : Finset V} {F : Ω → V → ℝ}

theorem Exchange.mgf (h : Exchange X p F) (sub : T ⊆ X) {μ : ℝ}
    (bound : ∀ ω, p ω ≠ 0 → ∀ z ∈ X, 0 ≤ F ω z ∧ F ω z ≤ 1)
    (mean : ∀ ω, p ω ≠ 0 → ∑ z ∈ X, F ω z ≤ μ*X.card) :
    avg p (fun ω => exp (∑ z ∈ T, F ω z)) ≤ exp (2*μ*T.card) := by
  refine h.exponential sub fun ω hω => ?_
  have one (z) (hz : z ∈ X) : exp (F ω z) ≤ 1 + 2 * F ω z := by
    obtain ⟨lo,hi⟩ := bound ω hω z hz
    have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le
      (show |F ω z| ≤ 1 by rwa [abs_of_nonneg lo]))).2
    nlinarith only [hh,lo,hi]
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  linarith only [mean ω hω,mul_le_mul_of_nonneg_right (add_one_le_exp (2*μ))
    (Nat.cast_nonneg X.card)]

end

variable {V : Type} [Fintype V] [DecidableEq V]
variable {X I T A : Finset V} {p : (V → V) → ℝ}

theorem Matching.mgf (h : Matching X I p) (sub : T ⊆ X) (a : V → ℝ) {μ : ℝ}
    (_nn : 0 ≤ μ) (bound : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1)
    (mean : ∑ i ∈ I, a i ≤ μ*I.card) :
    avg p (fun f => exp (∑ x ∈ T, a (f x))) ≤ exp (2*μ*T.card) := by
  refine (h.exchange a).mgf sub (fun f hf _ hx => bound _ ((h.bij f hf).mapsTo hx)) ?_
  intro f hf
  rw [h.total a f hf,h.size]
  exact mean

theorem Matching.mgf_cond (h : Matching X I p) (sub : T ⊆ X) (asub : A ⊆ X)
    (dis : Disjoint T A) (size : 2*A.card ≤ X.card)
    (a : (V → V) → V → ℝ) {μ : ℝ} (nn : 0 ≤ μ)
    (locality : ∀ f g, (∀ x ∈ A, f x = g x) → a f = a g)
    (bound : ∀ f, p f ≠ 0 → ∀ i ∈ I, 0 ≤ a f i ∧ a f i ≤ 1)
    (mean : ∀ f, p f ≠ 0 → ∑ i ∈ I, a f i ≤ μ*I.card) :
    avg p (fun f => exp (∑ x ∈ T, a f (f x))) ≤ exp (4*μ*T.card) := by
  have ts : T ⊆ X \ A := fun x hx =>
    mem_sdiff.mpr ⟨sub hx,fun ha => disjoint_left.mp dis hx ha⟩
  have n : I.card ≤ 2*(X \ A).card := by
    rw [← h.size,card_sdiff_of_subset asub]
    omega
  rw [show 4*μ = 2*(2*μ) by ring]
  refine (h.conditional A a locality).mgf ts
    (fun f hf _ hx => bound f hf _ ((h.bij f hf).mapsTo (mem_sdiff.mp hx).1)) ?_
  intro f hf
  refine (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=X) (t:=A))
    (fun x hx _ => (bound f hf _ ((h.bij f hf).mapsTo hx)).1)).trans ?_
  rw [h.total (a f) f hf]
  refine (mean f hf).trans ?_
  have n' : (I.card:ℝ) ≤ 2*(X \ A).card := by exact_mod_cast n
  exact (mul_le_mul_of_nonneg_left n' nn).trans_eq (by ring)

end
end ABSS.Draw
