import Conjectures.GrinshpanInitial

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {R : Type} [CommRing R]
  {P p j k l m n a b : ℕ} {f g u v : PowerSeries R}

theorem triangle {S : Type} [AddCommMonoid S] (P : ℕ) (A : ℕ → ℕ → S) :
    (∑ n ∈ range (P+1), ∑ ij ∈ antidiagonal n, A ij.1 ij.2) =
      ∑ i ∈ range (P+1), ∑ j ∈ range (P-i+1), A i j := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij'
    (fun x _ => ⟨x.2.1,x.2.2⟩)
    (fun y _ => ⟨y.1+y.2,(y.1,y.2)⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨n,i,j⟩ hx
    simp only [mem_sigma,mem_range,mem_antidiagonal] at hx ⊢
    omega
  · rintro ⟨i,j⟩ hx
    obtain ⟨hi,hj⟩ := mem_sigma.mp hx
    have hi' : i < P+1 := mem_range.mp hi
    have hj' : j < P-i+1 := mem_range.mp hj
    exact mem_sigma.mpr ⟨mem_range.mpr (show i+j < P+1 by omega),mem_antidiagonal.mpr rfl⟩
  · rintro ⟨n,i,j⟩ hx
    have he : i+j=n := mem_antidiagonal.mp (mem_sigma.mp hx).2
    subst n
    rfl
  exact fun _ _ => rfl

theorem initial_mul (f g u : PowerSeries R) (P : ℕ) :
    initial f (g*u) P =
      ∑ i ∈ range (P+1), C (coeff i g) * f^i * initial f u (P-i) := by
  simp only [initial,coeff_mul,map_sum,sum_mul,mul_sum]
  refine Eq.trans ?_ ((triangle P (fun i j => C (coeff i g * coeff j u) * f^(i+j))).trans ?_)
  · refine sum_congr rfl fun n _ => sum_congr rfl fun ij hij => ?_
    rw [mem_antidiagonal.mp hij]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [map_mul,pow_add]
  ring

theorem initial_step (hg : constantCoeff g = 0) (hp : k ≤ P) :
    initial f (g^(k+1)) P =
      ∑ i ∈ range (P-k+1), C (coeff i g) * f^i * initial f (g^k) (P-i) := by
  rw [pow_succ',initial_mul]
  symm
  apply sum_subset (range_mono (by omega))
  intro i hi hn
  rw [initial_vanish hg (by have := mem_range.mp hi; simp only [mem_range] at hn; omega),
    mul_zero]

end
end Grinshpan
