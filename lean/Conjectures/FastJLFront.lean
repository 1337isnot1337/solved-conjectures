import Conjectures.FastJLMidpoint

/-! Recursion over the first half of a phase. Light pieces only
depend on earlier signs. The entire remaining sequence is random
under each fixed choice of the first sign vector. -/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {s r m n : ℕ} {θ ρ : ℝ} {x y : V I}

namespace Layer
variable (L : Layer I r ρ)

theorem small_cross (s m n : ℕ) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hx : len x ≤ ρ) (hy : len y ≤ 1) :
    risk (L.Cross s m n x y θ) ≤ frontCost m n * leak r ρ := by
  have hf := front_ge m n
  have h : ∀ w, L.Cross s m n x y θ w := by
    intro w _
    exact (Test.small hx hy).mono ((le_add_of_nonneg_left hθ).trans
      (le_mul_of_one_le_left (by positivity) hf))
  have hl := leak_pos r ρ
  have hf' : 0 < frontCost m n := by linarith
  exact avg_le fun w => (hit_false (not_not.mpr (h w))).le.trans (by positivity)

theorem front (hr : 0 < r) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    (hm : ρ^m*√(r:ℝ) ≤ ρ*denom s) (hx : len x ≤ 1) (hy : len y ≤ 1)
    (hs : L.State s n x) :
    risk (L.Cross s m n x y θ) ≤ frontCost m n * leak r ρ := by
  induction n generalizing x with
  | zero => exact L.halfway hr hρ hθ hm hx hy hs
  | succ n ih =>
    apply risk.cons
    intro a
    let v := L.A.act ((flip a).act x)
    have hv : len v ≤ 1 := L.advance_len a hx
    obtain ⟨l,t,hl,ht,he⟩ := L.cut hr hv
    have h₁ : risk (L.Cross s m n (part l v) y θ) ≤ frontCost m n * leak r ρ := by
      rcases hs with h|h
      · exact L.small_cross s m n hρ hθ (L.corner_len hρ a hx h hl) hy
      apply ih ((part_len _ _).trans hv)
      refine Or.inr ?_
      have hh : l1 (part l v) ≤ ρ * l1 x := by
        simpa only [flip_l1] using L.left hρ hl ((flip a).act x)
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
        (by rwa [pow_succ,mul_assoc (ρ^n)] at h)
    have h₂ := ih ((part_len t v).trans hv) (Or.inl ⟨t,ht,part_on _ _⟩)
    have hh := risk.both (risk.both h₁ h₂) (L.light (m+n) hr hρ v hy)
    have hf := front_ge m n
    refine (risk.slant hh ?_).trans ?_
    · intro w hw
      simp only [Cross,suffix_step]
      intro hp
      have h₃ := ((hw.1.1 hp).add (hw.1.2 hp)).add hw.2
      rw [he] at h₃
      change Test (L.chain (m+n+1) (Fin.cons a w)) x y _
      rw [Test,chain_step]
      exact h₃.mono (by rw [front_step]; nlinarith)
    rw [front_step]
    nlinarith [leak_pos r ρ]

end Layer
end
end FastJL
