import Conjectures.FastJLChoose

/-! Wires are grouped by a label at each of their two ends. -/
namespace FastJL
open Real Equiv Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B u r N : ℕ}

def fiber (g : I → J) (s : Finset I) (j : J) := s.filter fun i => g i = j
def slots (g : I → J) (a : Finset J) := univ.filter fun i => g i ∈ a
def Gates (g : I → J) (B : ℕ) := ∀ j, (fiber g univ j).card ≤ B
def Thin (g : I → J) (s : Finset I) := ∀ j, (fiber g s j).card ≤ 8

omit [Fintype I] in
theorem fiber_sum (g : I → J) (s : Finset I) (f : I → ℝ) :
    ∑ j, ∑ i ∈ fiber g s j, f i = ∑ i ∈ s, f i :=
  sum_fiberwise _ _ _

omit [Fintype J] in
theorem Gates.total {g : I → J} (h : Gates g B) (a : Finset J) :
    (slots g a).card ≤ B*a.card := by
  have hs : slots g a ⊆ a.biUnion (fiber g univ) := by
    intro i hi
    exact mem_biUnion.mpr ⟨g i,(mem_filter.mp hi).2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simpa [mul_comm] using sum_le_sum (s:=a) (fun j _ => h j)

theorem sparse_arithmetic {b n z : ℝ} (hb : 2 ≤ b) (hz : 0 < z)
    (hn : b^8*z ≤ n) :
    (4*n/z)^2 * (b^2*z/n)^8 ≤ 1/4 := by
  have hb₀ : 0 < b := by linarith
  have hn₀ : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h₁ : (2:ℝ)^32 ≤ b^32 := pow_le_pow_left₀ (by norm_num) hb _
  have h₂ : 64*b^16*z^6 ≤ (b^8*z)^6 := by
    calc
      _ ≤ b^32*b^16*z^6 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (by positivity)) (by positivity)
      _ = _ := by ring
  have h₃ := h₂.trans (pow_le_pow_left₀ (by positivity) hn 6)
  field_simp
  linarith

theorem sparse_eight (hB : 2 ≤ B) : 16 ≤ B^8 :=
  le_trans (by decide : 16 ≤ 2^8) (Nat.pow_le_pow_left hB _)

omit [Fintype J] in
theorem gate_bound {g : I → J} (hg : Gates g B) (hB : 2 ≤ B)
    (hu : 0 < u) (hn : B^8*u ≤ Fintype.card I) {a b : Finset J}
    (ha : a.card = u) (hb : b.card = u) :
    avg (fun e : Perm I => hit (8*u ≤ ((slots g a).filter fun i => e i ∈ slots g b).card)) ≤
      ((B:ℝ)^2*u/Fintype.card I)^(8*u) := by
  have ht : 2*(8*u) ≤ Fintype.card I := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (sparse_eight hB)).trans hn
  have h₁ : ((slots g a).card:ℝ) ≤ (B:ℝ)*u := by
    exact_mod_cast (hg.total a).trans_eq (congrArg (B*·) ha)
  have h₂ : ((slots g b).card:ℝ) ≤ (B:ℝ)*u := by
    exact_mod_cast (hg.total b).trans_eq (congrArg (B*·) hb)
  have hN : 0 < Fintype.card I := by omega
  refine (many_crossings _ _ (by positivity) ht).trans ?_
  rw [← mul_pow,Nat.cast_mul,Nat.cast_ofNat]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (4*((B:ℝ)*u)/(8*u)) * (2*((B:ℝ)*u)/Fintype.card I) := by gcongr
    _ = _ := by field_simp; norm_num

end
end FastJL
