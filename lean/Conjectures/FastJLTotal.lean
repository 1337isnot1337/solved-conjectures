import Conjectures.FastJLInduct

/-! The sum of the phase lengths is at most twice the order exponent. -/
namespace FastJL
open Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {a b p l : ℕ}

def work (a p l N : ℕ) := unitCost a 64 * ↑(2*p+1-l : ℕ) * N

theorem work_nn (a p l N : ℕ) : 0 ≤ work a p l N := by
  have := unitCost_pos a 64
  unfold work
  positivity
theorem work_step (a N : ℕ) (hl : l ≤ p) :
    unitCost a 64*l*N + work a p (2*l) N = work a p l N := by
  rw [work,work,show 2*p+1-l = l + (2*p+1-2*l) by omega,Nat.cast_add]
  ring

theorem work_log {B : ℕ} (hB : 1 < B) (a p : ℕ) :
    work a p 1 (B^p) + work a p 1 (B^p) ≤
      8*unitCost a 64 * ↑(B^p:ℕ)*log (2*↑(B^p:ℕ)) := by
  have hb : 2 ≤ (B:ℝ) := by exact_mod_cast hB
  have h₁ : (p:ℝ)/2 ≤ log (2*↑(B^p:ℕ)) := by
    rw [Nat.cast_pow,log_mul (by norm_num) (by positivity),log_pow]
    linarith [mul_le_mul_of_nonneg_left (log_half hb) (Nat.cast_nonneg p),log_half (x:=2) le_rfl]
  have hu := unitCost_pos a 64
  rw [work,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left h₁ (by positivity))

namespace Ensemble

attribute [local irreducible] attach Layer.chain

theorem build (ha : 2^a = b) (hb : 1 < b) (hf : floorSize 64 ≤ (b:ℝ))
    (hI : Fintype.card I = (b^1024)^p) (hp : 0 < l) (fuel : ℕ) (ht : p < l + fuel) :
    ∃ F : Ensemble I, F.meets b p l ∧ F.fits (work a p l (Fintype.card I)) := by
  induction fuel generalizing l with
  | zero =>
    exact ⟨idle _,idle_meets hb (by omega),fun _ => ⟨work_nn ..,work_nn ..⟩⟩
  | succ n ih =>
    by_cases hl : l ≤ p
    · obtain ⟨F,hF,hc⟩ := ih (l:=2*l) (by omega) (by omega)
      obtain ⟨L,hL⟩ := scale_layer ha hb hI hp hl
      refine ⟨attach L 64 F,hF.attach hb hf hI hp hl L,?_⟩
      rw [← work_step a _ hl]
      exact hc.attach (scale_cost hp hL)
    exact ⟨idle _,idle_meets hb (by omega),fun _ => ⟨work_nn ..,work_nn ..⟩⟩

theorem choose (ha : 2^a = b) (hb : 1 < b) (hf : floorSize 64 ≤ (b:ℝ))
    (hI : Fintype.card I = (b^1024)^p) :
    ∃ Q : Rotation I, Profile (b^1024) p (allowance 64) (rate b 8) Q ∧
      Q.cost ≤ 8*unitCost a 64 * Fintype.card I*log (2*Fintype.card I) := by
  obtain ⟨F,hF,hc⟩ := build ha hb hf hI (l:=1) (by decide) p (by omega)
  have hd : damping b 1 < 1 := by
    have hs := damp_small (l:=1) hb (by decide) hf
    have hm := mul_le_mul_of_nonneg_right (floorSize_ge 64) (damp_pos hb 1).le
    linarith
  obtain ⟨w,hw⟩ := risk.good ((hF (Rotation.ident I) (Rotation.ident I)).trans_lt hd)
  have h : Demand b p 1 (F.left w) (F.right w) :=
    hw.transfer (fun _ => rfl) (fun _ => rfl)
  refine ⟨_,h.finish,(add_le_add (hc w).1 (hc w).2).trans ?_⟩
  rw [hI]
  exact work_log (grid_big hb) a p

end Ensemble
end
end FastJL
