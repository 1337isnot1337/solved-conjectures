import Conjectures.FastJLBlocks

/-! Zero padding is free and preserves the input energy exactly. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem can_embed (h : Fintype.card I ≤ Fintype.card J) : Nonempty (I ↪ J) :=
  ⟨(Fintype.equivFin I).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin J).symm.toEmbedding)⟩

def pad (e : I ↪ J) : V I → V J := wires (fun j =>
  if h : j ∈ Set.range e then some h.choose else none)

omit [Fintype J] in
theorem pad_ops (e : I ↪ J) : Ops (pad e) 0 := Ops.wires _

theorem pad_en (e : I ↪ J) (x : V I) : en (pad e x) = en x := by
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro j hj
    simp [pad,wires,hj]
  intro i
  have h : e i ∈ Set.range e := ⟨i,rfl⟩
  simp [pad,wires,h]

theorem padding_size {d k : ℕ} (hk : 0 < k) (h : k ≤ d) :
    ∃ m : ℕ, d ≤ m*k ∧ m*k ≤ 2*d := by
  refine ⟨d/k+1,?_,?_⟩
  · rw [mul_comm]
    exact (Nat.lt_mul_div_succ d hk).le
  rw [add_mul,one_mul]
  have := Nat.div_mul_le_self d k
  omega

theorem log_half {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ log x := by
  refine le_trans ?_ (log_le_log (by norm_num) hx)
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem padding_cost {d k m : ℕ} {D : ℝ} (hD : 0 ≤ D) (hk : 0 < k) (h : m*k ≤ 2*d) :
    (m:ℝ) * (D*k*log (2*k)+k) ≤ (2*D+4)*d*log (2*k) := by
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hl : 1/2 ≤ log (2*k) := log_half (by linarith)
  have hp : 0 ≤ log (2*k) := by linarith
  have h₂ : (m:ℝ)*k ≤ 2*d := by exact_mod_cast h
  calc
    _ = (m:ℝ)*k * (D*log (2*k)+1) := by ring
    _ ≤ 2*d * (D*log (2*k)+1) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ ≤ 2*d * (D*log (2*k)+2*log (2*k)) := by gcongr; linarith
    _ = _ := by ring

end
end FastJL
