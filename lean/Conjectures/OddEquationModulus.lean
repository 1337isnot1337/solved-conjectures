import Conjectures.OddEquationJumps

/-! The endpoint residues can be chosen independently of the grid size. -/
namespace OddEquation
open Finset
noncomputable section

namespace Step
variable {a M : ℤ} (p : Step a M)

theorem loc_mod (c : Fin p.d) (t : ℤ) : M ∣ p.loc c t - a*c.val := by
  rw [loc,← mul_sub,add_sub_right_comm]
  have hd : (p.d:ℤ) ∣ p.last c t - c.val + p.shift := by
    apply dvd_add (p.mod_last c t)
    unfold shift; split <;> simp
  have he := mul_dvd_mul_left a hd
  rcases p.relate with h|h <;> rw [h] at he
  · exact he
  · exact neg_dvd.mp he

theorem orient_value (hM : 0 < M) : p.orient = if 0 < a then 1 else -1 := by
  have hd := p.hdZ
  unfold orient
  split
  · rename_i h
    have := pos_of_mul_pos_left (h.symm ▸ hM : 0 < a * (p.d:ℤ)) hd.le
    rw [ite_eq_left this]
  · rename_i h
    have he := p.relate.resolve_left h
    rw [ite_eq_right (show ¬0 < a by intro ha; have := mul_pos ha hd; omega)]

theorem loc_approx (c : Fin p.d) {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    |(p.loc c (grid n z) : ℝ) - a*z*n| ≤ |(a:ℝ)| * (2*p.d+1) := by
  let t : ℤ := grid n z
  have he : (t:ℝ) ≤ z*n ∧ z*n < (t:ℝ)+1 := by
    simpa [t] using grid_bounds hz n
  have h := p.range_last c t
  have hc : (t:ℝ) - p.d < (p.last c t:ℝ) ∧ (p.last c t:ℝ) ≤ t := by exact_mod_cast h
  have hs : 0 ≤ (p.shift:ℝ) ∧ (p.shift:ℝ) ≤ p.d := by
    unfold shift; split <;> simp
  change |((a * (p.last c t + p.shift):ℤ):ℝ) - _| ≤ _
  rw [Int.cast_mul,Int.cast_add,mul_assoc,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)

end Step

variable {I : Type} [Fintype I] {a : I → ℤ} {M : ℤ}

theorem common_step (ha : ∀ i, a i ≠ 0) :
    ∃ M : ℤ, 0 < M ∧ Nonempty (∀ i, Step (a i) M) := by
  let N := ∏ i, (a i).natAbs
  have hn : 0 < N := prod_pos fun i _ => Int.natAbs_pos.mpr (ha i)
  refine ⟨N,by exact_mod_cast hn,?_⟩
  have h : ∀ i, Nonempty (Step (a i) N) := by
    intro i
    obtain ⟨d,hd⟩ := dvd_prod_of_mem (fun i => (a i).natAbs) (mem_univ i)
    change N = (a i).natAbs*d at hd
    have hd' : 0 < d := Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at hd; omega
    have hh : (N:ℤ) = |a i| * (d:ℤ) := by rw [hd,Nat.cast_mul,Int.natCast_natAbs]
    refine ⟨⟨d,hd',?_⟩⟩
    rcases le_total 0 (a i) with hi|hi
    · rw [abs_of_nonneg hi] at hh; exact Or.inl hh.symm
    · rw [abs_of_nonpos hi,neg_mul] at hh
      exact Or.inr (by omega)
  exact ⟨fun i => Classical.choice (h i)⟩

def compatible (a : I → ℤ) (M : ℤ) {p : ∀ i, Step (a i) M}
    (c : ∀ i, Fin (p i).d) : Prop := M ∣ ∑ i, a i * (c i).val

variable (p : ∀ i, Step (a i) M)
def edgeSum (c : ∀ i, Fin (p i).d) (t : I → ℤ) : ℤ := ∑ i, (p i).loc (c i) (t i)

theorem compatible_iff (c : ∀ i, Fin (p i).d) (t : I → ℤ) :
    M ∣ edgeSum p c t ↔ compatible a M (p:=p) c := by
  have h : M ∣ edgeSum p c t - ∑ i, a i * (c i).val := by
    rw [edgeSum,← sum_sub_distrib]
    exact dvd_sum fun i _ => (p i).loc_mod _ _
  unfold compatible
  exact ⟨fun hs => by simpa only [sub_sub_cancel] using dvd_sub hs h,
    fun hs => by simpa only [sub_add_cancel] using dvd_add h hs⟩

end
end OddEquation
