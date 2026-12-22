import Conjectures.CliqueFreePackingSharpStart

/-! The uniform weights on the full boards begin a successful run. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift Iteration
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {parts : B → Finset V} {C η α d r X U μ θ : ℝ} {n : ℕ}

theorem Level.begin_run (s : Level C η α n d r X U μ θ k)
    (unique : ∀ v, ∃! b, v ∈ parts b) (degree : Degree G d)
    (size : ∀ b, (parts b).card = k) :
    ∃ D f, Run (k:=k) G parts D f (design d r X η α θ k) U η 0 := by
  let D := full parts size
  have hp : ∀ v, ∃! b, v ∈ (D b).part := unique
  have hk : 0 < k := by exact_mod_cast s.order_pos
  have hK : 1 ≤ (design d r X η α θ k).K := by
    dsimp [design]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have card (b) : (D b).rows.card = k := by simp [D,full]
  have eq (b i) (hi : i ∈ (D b).rows) (j) (hj : j ∈ (D b).cols) :
      raw D 1 (uniform D) b i j = 1/(k:ℝ) := by
    have ha : (b,i,j) ∈ support D b := active_iff.mpr ⟨hi,hj,trivial⟩
    rw [raw,ite_eq_left (show (D b).retained i j from trivial),one_pow,one_mul,
      uniform,ite_eq_left ha]
  have one : (k:ℝ)*(1/(k:ℝ)) = 1 := by field_simp
  refine ⟨D,Sharp.initial D,fun _ => rfl,full_safe _ size,fun i => (uniform_bounds D i).1,
    uniform_active hk D,?_,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ support D i.1
    · rw [trimmed,ite_eq_left hi]
      exact (uniform_load hp degree i).trans s.valid.start
    simpa [trimmed,hi,mass] using s.valid.load.le
  · intro i _
    simpa only [Sharp.initial,Nat.cast_zero,zero_add] using hK
  · intro i hi
    rw [initial_w,uniform,ite_eq_left hi]
    simpa only [Sharp.initial,Nat.cast_zero,survival,pow_zero] using
      controlled_start k U η (design d r X η α θ k).R s.order_pos
  · intro b z hz
    refine initial_trace hp degree rfl hK ?_
    cases z with
    | inl i =>
      have hi := inl_mem_disjSum.mp hz
      rw [← matrix_row (uniform D) hi,sum_congr rfl (eq b i hi),sum_const,nsmul_eq_mul,
        (D b).square,card,one]
    | inr j =>
      have hj := inr_mem_disjSum.mp hz
      rw [← matrix_col (uniform D) hj,sum_congr rfl (fun i hi => eq b i hi j hj),
        sum_const,nsmul_eq_mul,card,one]
  · intro b
    simp only [Sharp.initial,mul_one,sum_const,nsmul_eq_mul,card,one,sub_self,abs_zero,
      Nat.cast_zero,zero_mul,le_refl]
  intro b X hx Y hy
  rw [initial_w,matrix_box (uniform D) hx hy,CliqueFreePacking.mass]
  simp only [Nat.cast_zero,zero_mul,add_zero]
  apply le_of_eq
  calc
    _ = ∑ _i ∈ X, ∑ _j ∈ Y, 1/(k:ℝ) :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => eq b i (hx hi) j (hy hj)
    _ = _ := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul];ring

end
end CliqueFreePacking.Sharp
