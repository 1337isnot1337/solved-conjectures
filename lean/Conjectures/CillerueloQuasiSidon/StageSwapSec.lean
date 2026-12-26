import Conjectures.CillerueloQuasiSidon.StageSwapGen
import Mathlib.Tactic

/-!
# Exchanging the secondary position with another position

`Stage.swapSec s k₀` exchanges the secondary position `jS` with a position `k₀` that is neither the
label nor the active plane position: the secondary position becomes `k₀`, with the radix that it had
at `jS`, and the position `jS` gets the radix, number of choices and digits that `k₀` had. It is
used to put the secondary label (position of the line of `𝔽_L^2`) behind a position of radix `1`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

lemma prod_swap_gen {T a b : ℕ} (ha : a < T) (hb : b < T) {α : Type*} [CommMonoid α] (f : ℕ → α) :
    ∏ k ∈ range T, f (Equiv.swap a b k) = ∏ k ∈ range T, f k := by
  refine Finset.prod_nbij' (Equiv.swap a b) (Equiv.swap a b) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk ⊢
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  · intro k hk; rw [mem_range] at hk ⊢
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  · intro k _; exact Equiv.swap_apply_self _ _ _
  · intro k _; exact Equiv.swap_apply_self _ _ _
  · intro k _; rfl

/-- **Exchanging the secondary position with the position `k₀`.** -/
def swapSec (s : Stage) (k₀ : ℕ) (hk₀ : k₀ < s.T) (hL : k₀ ≠ s.jL) (hA : k₀ ≠ s.jA) : Stage :=
  let σ : ℕ → ℕ := Equiv.swap s.jS k₀
  have hσL : σ s.jL = s.jL := Equiv.swap_apply_of_ne_of_ne s.hLS (Ne.symm hL)
  have hσA : σ s.jA = s.jA := Equiv.swap_apply_of_ne_of_ne s.hAS (Ne.symm hA)
  have hσk : σ k₀ = s.jS := Equiv.swap_apply_right _ _
  have hσS : σ s.jS = k₀ := Equiv.swap_apply_left _ _
  have hσlt : ∀ k < s.T, σ k < s.T := fun k hk => by
    show Equiv.swap s.jS k₀ k < s.T
    rw [Equiv.swap_apply_def]; have := s.hjS; split_ifs <;> omega
  have hσσ : ∀ k, σ (σ k) = k := fun k => Equiv.swap_apply_self _ _ _
  have hinv : ∀ k m, σ k = m → k = σ m := fun k m h => by rw [← h, hσσ]
  { s with
    jS := k₀
    rad := fun k => s.rad (σ k)
    b := fun k => s.b (σ k)
    dg := fun k => s.dg (σ k)
    hjS := hk₀
    hLS := hL.symm
    hAS := hA.symm
    hU := by
      rw [s.hU]
      exact (prod_swap_gen s.hjS hk₀ s.rad).symm
    hlab := fun i hi => by
      show 2 * s.labDig i < s.rad (σ s.jL)
      rw [hσL]
      exact s.hlab i hi
    hsec := fun i hi => by
      show 2 * s.secDig i < s.rad (σ k₀)
      rw [hσk]
      exact s.hsec i hi
    hradA := by
      show s.rad (σ s.jA) = 4 * s.P ^ 2
      rw [hσA]
      exact s.hradA
    hb := fun k => s.hb _
    hb_spec := by
      refine ⟨?_, ?_, ?_⟩
      · show s.b (σ s.jL) = 1
        rw [hσL]; exact s.hb_spec.1
      · show s.b (σ s.jA) = 1
        rw [hσA]; exact s.hb_spec.2.1
      · show s.b (σ k₀) = 1
        rw [hσk]; exact s.hb_spec.2.2
    hdg := fun k hk h1 h2 h3 i hi c hc => by
      have hk' : σ k ≠ s.jL := fun h => h1 ((hinv _ _ h).trans hσL)
      have hk'' : σ k ≠ s.jA := fun h => h2 ((hinv _ _ h).trans hσA)
      have hk''' : σ k ≠ s.jS := fun h => h3 ((hinv _ _ h).trans hσS)
      exact s.hdg (σ k) (hσlt k hk) hk' hk'' hk''' i hi c hc
    hdg_inj := fun k hk h1 h2 h3 i hi c hc c' hc' h => by
      have hk' : σ k ≠ s.jL := fun h => h1 ((hinv _ _ h).trans hσL)
      have hk'' : σ k ≠ s.jA := fun h => h2 ((hinv _ _ h).trans hσA)
      have hk''' : σ k ≠ s.jS := fun h => h3 ((hinv _ _ h).trans hσS)
      exact s.hdg_inj (σ k) (hσlt k hk) hk' hk'' hk''' i hi c hc c' hc' h
    hincompat := fun i hi => by
      refine le_trans (le_of_eq ?_) (s.hincompat i hi)
      refine congrArg (fun q : ℕ → Prop => (Nat.card {j : ℕ // j < s.n ∧ q j} : ℝ)) ?_
      funext j
      refine congrArg Not (propext ⟨fun h k hk h1 h2 h3 => ?_, fun h k hk h1 h2 h3 => ?_⟩)
      · have e1 : σ k ≠ s.jL := fun e => h1 ((hinv _ _ e).trans hσL)
        have e2 : σ k ≠ s.jA := fun e => h2 ((hinv _ _ e).trans hσA)
        have e3 : σ k ≠ k₀ := fun e => h3 ((hinv _ _ e).trans hσk)
        have := h (σ k) (hσlt k hk) e1 e2 e3
        simpa only [hσσ] using this
      · have e1 : σ k ≠ s.jL := fun e => h1 ((hinv _ _ e).trans hσL)
        have e2 : σ k ≠ s.jA := fun e => h2 ((hinv _ _ e).trans hσA)
        have e3 : σ k ≠ s.jS := fun e => h3 ((hinv _ _ e).trans hσS)
        exact h (σ k) (hσlt k hk) e1 e2 e3
    hvol_ge := by
      rw [prod_swap_gen s.hjS hk₀ fun k => (s.b k : ℝ)]
      exact s.hvol_ge
    hvol_le := by
      rw [prod_swap_gen s.hjS hk₀ fun k => (s.b k : ℝ)]
      exact s.hvol_le }

end Stage

end CillerueloQuasiSidon
