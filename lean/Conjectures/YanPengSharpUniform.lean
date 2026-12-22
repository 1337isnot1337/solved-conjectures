import Conjectures.YanPengSharpCount

namespace YanPengSparsePerfection
namespace Sharp
open Finset

variable {r t h m n : ℕ} {U K : Finset (Fin t)}

theorem uniform_lower {G : Finset (Finset (Fin n))} (hn : 0 < n) (hG : IsUniform r G) :
    (r.factorial:ℝ)*G.card/(n:ℝ)^r ≤ lagrangian r G := by
  let x : Fin n → ℝ := fun _ => (n:ℝ)⁻¹
  have pos : (n:ℝ) ≠ 0 := by positivity
  have hx : x ∈ simplex (Fin n) := by
    refine ⟨fun _ => by unfold x; positivity,?_⟩
    simp [x,pos]
  refine le_trans (le_of_eq ?_) (lagPoly_le_lagrangian _ _ hx)
  have prod (e : Finset (Fin n)) (he : e ∈ G) :
      ∏ i ∈ e, x i = ((n:ℝ)⁻¹)^r := by rw [← hG e he]; exact prod_const _
  rw [lagPoly,sum_congr rfl prod,sum_const,nsmul_eq_mul,inv_pow,div_eq_mul_inv,mul_assoc]

theorem host_lower (hr : 1 ≤ r) (hh : 0 < h) (hm : 0 < m) :
    dval r (h*m) ≤ lagrangian r (host r h m) + 1/(h:ℝ)^(r-1) := by
  refine le_trans ?_ (add_le_add_left
    (uniform_lower (Nat.mul_pos hh hm) (host_uniform r h m)) _)
  rw [dval,Nat.cast_mul]
  have eq : 1/(h:ℝ)^(r-1) = (h:ℝ)*m^r/((h:ℝ)*m)^r := by
    rw [mul_pow,show (h:ℝ)^r = h^(r-1)*h from by
      rw [← pow_succ,Nat.sub_add_cancel hr]]
    field_simp
  rw [eq,← add_div]
  exact div_le_div_of_nonneg_right (host_count_real _ _ _) (by positivity)

end Sharp
end YanPengSparsePerfection
