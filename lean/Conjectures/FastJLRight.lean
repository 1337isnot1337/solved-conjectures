import Conjectures.FastJLChain

/-!
In the second half a right branch keeps contracting the maximum
coordinate. A left branch following it already has small length.
-/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

def backCost (n : ℕ) : ℝ := 2*n+2
theorem backCost_ge (n : ℕ) : 1 ≤ backCost n := by
  unfold backCost
  linarith [Nat.cast_nonneg (α:=ℝ) n]
@[simp] theorem backCost_step (n : ℕ) : backCost (n+1) = backCost n + 2 := by
  simp only [backCost,Nat.cast_succ]
  ring

variable {I : Type} [Fintype I] {r n : ℕ} {ρ z : ℝ} {x y : V I}

namespace Layer
variable (L : Layer I r ρ)

theorem cut (hr : 0 < r) (hx : len x ≤ 1) :
    ∃ l t : Finset I, Thin L.g l ∧ Thin L.f t ∧
      part l x + part t x + trim r 1 x = x := by
  obtain ⟨l,t,hd,he,hl,ht⟩ := L.split _ ((cap_all r hx).high hr)
  exact ⟨l,t,hl,ht,by rw [← part_union hd,he]; exact top_trim ..⟩

theorem advance_len (a : Signs I) (h : len x ≤ 1) :
    len (L.A.act ((flip a).act x)) ≤ 1 := by simpa using h

theorem corner_len (hρ : 0 ≤ ρ) (a : Signs I) (hx : len x ≤ 1)
    (ht : Through L.f x) {s : Finset I} (hs : Thin L.g s) :
    len (part s (L.A.act ((flip a).act x))) ≤ ρ :=
  (L.corner hρ (ht.flip a) hs).trans (mul_le_of_le_one_right hρ
    (((flip a).lengths x).le.trans hx))

theorem right_exit (hr : 0 < r) (hρ : 0 ≤ ρ) (hx : len x ≤ 1) (hy : len y ≤ 1)
    (hz : 0 ≤ z) (h : ∀ i, |x i| ≤ z) (hh : z*√(r:ℝ) ≤ ρ) :
    risk (fun w => Test (L.chain 0 w) x y (backCost 0 * ρ)) ≤ backCost 0 * leak r ρ := by
  have hu : len (topPart r 1 x) ≤ ρ := (max_sparse ((cap_all r hx).sparse hr)
    (fun i => (part_abs _ _ _).trans (h i)) hz).trans hh
  refine (risk.slant (L.light 0 hr hρ x hy) ?_).trans
    (le_mul_of_one_le_left (leak_pos _ _).le (backCost_ge _))
  intro w hw
  have he := (Test.small (A:=L.chain 0 w) hu hy).add hw
  rw [top_trim] at he
  exact he.mono (by unfold backCost; push_cast; linarith)

theorem right_path (hr : 0 < r) (hρ : 0 ≤ ρ) (hx : len x ≤ 1) (hy : len y ≤ 1)
    (ht : Through L.f x) (hz : 0 ≤ z) (h : ∀ i, |x i| ≤ z) (hh : ρ^n*z*√(r:ℝ) ≤ ρ) :
    risk (fun w => Test (L.chain n w) x y (backCost n * ρ)) ≤ backCost n * leak r ρ := by
  induction n generalizing x z with
  | zero =>
    rw [pow_zero,one_mul] at hh
    exact L.right_exit hr hρ hx hy hz h hh
  | succ n ih =>
    apply risk.cons
    intro a
    let v := L.A.act ((flip a).act x)
    have hv : len v ≤ 1 := L.advance_len a hx
    obtain ⟨l,t,hl,ht',he⟩ := L.cut hr hv
    have h₁ : len (part l v) ≤ ρ := L.corner_len hρ a hx ht hl
    have h₂ (i : I) : |part t v i| ≤ ρ*z :=
      (part_abs _ _ i).trans (L.right hρ (ht.flip a) hz (fun j => by simpa using h j) i)
    have hi := ih ((part_len t v).trans hv) ⟨t,ht',part_on _ _⟩ (by positivity) h₂
      (by rwa [pow_succ,mul_assoc (ρ^n) ρ z] at hh)
    refine (risk.slant (risk.both hi (L.light n hr hρ v hy)) ?_).trans ?_
    · intro w hw
      have ht₁ := ((Test.small (A:=L.chain n w) h₁ hy).add hw.1).add hw.2
      rw [he] at ht₁
      rw [Test,chain_step]
      exact ht₁.mono (by rw [backCost_step]; linarith)
    rw [backCost_step]
    linarith [leak_pos r ρ]

end Layer
end
end FastJL
