import Conjectures.CostelloCoordinate

namespace Costello
open Finset
noncomputable section

variable {q : ℕ} [NeZero q]

theorem near_avg (a : ℝ) {δ : ℝ} (hd : 0 < δ) :
    avg (near (q:=q) a δ) ≤ 2*δ + 1/(q:ℝ) := by
  let s := univ.filter fun x : ZMod q => |coordinate x-a| ≤ δ
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  rw [avg,show (∑ x : ZMod q, near a δ x) = (s.card:ℝ) from sum_boole _ _,
    div_le_iff₀ hq,add_mul,div_mul_cancel₀ _ hq.ne']
  by_cases hs : s.Nonempty
  · obtain ⟨u,hu,hmin⟩ := exists_min_image s ZMod.val hs
    obtain ⟨v,hv,hmax⟩ := exists_max_image s ZMod.val hs
    have he : s.card ≤ v.val + 1 - u.val := by
      rw [← Nat.card_Icc]
      exact card_le_card_of_injOn ZMod.val
        (fun x hx => mem_Icc.mpr ⟨hmin x hx,hmax x hx⟩)
        (fun _ _ _ _ h => ZMod.val_injective _ h)
    have hu' := (abs_le.mp (mem_filter.mp hu).2).1
    have hv' := (abs_le.mp (mem_filter.mp hv).2).2
    have hh : coordinate v - coordinate u ≤ 2*δ := by linarith
    rw [coordinate,coordinate,← sub_div,div_le_iff₀ hq] at hh
    have ht : (s.card:ℝ) ≤ ((v.val+1-u.val:ℕ):ℝ) := by exact_mod_cast he
    rw [Nat.cast_sub ((hmin v hv).trans (Nat.le_succ _)),Nat.cast_succ] at ht
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero];positivity

def band (D : ℕ) (δ : ℝ) (x : ZMod q) : ℝ := near 0 δ x + near 1 δ x + near (radius D) δ x

theorem band_avg (D : ℕ) {δ : ℝ} (hd : 0 < δ) :
    avg (band (q:=q) D δ) ≤ 6*δ + 3/(q:ℝ) := by
  unfold band
  rw [avg_add,avg_add]
  rw [show 3/(q:ℝ)=3*(1/q) by ring]
  linarith [near_avg (q:=q) 0 hd,near_avg (q:=q) 1 hd,near_avg (q:=q) (radius D) hd]

end
end Costello
