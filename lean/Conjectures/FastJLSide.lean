import Conjectures.FastJLFront

/-! One side of a phase, tested against an arbitrary fixed vector. -/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

def sideCost (m : ℕ) := frontCost m m + 1
theorem side_ge (m : ℕ) : 1 ≤ sideCost m := by unfold sideCost; linarith [front_ge m m]

variable {I : Type} [Fintype I] {s r m : ℕ} {θ ρ : ℝ} {x y : V I}
abbrev Dice (I : Type) (m : ℕ) := Rolls I (m+m)

def Aligned (k : ℕ) (P Q : Rotation I) (u : ℝ) :=
  ∀ x y : V I, Ball k x → Ball k y → |ip (P.act x) (Q.act y)| ≤ u

theorem Aligned.mono {k l : ℕ} {P Q : Rotation I} {u v : ℝ} (h : Aligned k P Q u)
    (hl : l ≤ k) (hu : u ≤ v) : Aligned l P Q v :=
  fun _ _ hx hy => (h _ _ (hx.mono hl) (hy.mono hl)).trans hu

namespace Layer
variable (L : Layer I r ρ)

def whole (m : ℕ) (P U : Rotation I) (w : Dice I m) := (P.seq (L.chain (m+m) w)).seq U
def middle (m : ℕ) (U : Rotation I) (w : Dice I m) := (L.suffix m m w).seq U

def Side (s m : ℕ) (P U : Rotation I) (x y : V I) (θ : ℝ) (w : Dice I m) :=
  Pays (L.middle m U w) s y θ → Test (L.whole m P U w) x y (sideCost m * (θ+ρ))

theorem side (hr : 0 < r) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    (hm : ρ^m*√(r:ℝ) ≤ ρ*denom s) (P U : Rotation I) (hx : len x ≤ 1) (hy : len y ≤ 1) :
    risk (L.Side s m P U x y θ) ≤ sideCost m * leak r ρ := by
  let v := P.act x
  let z := U.rev y
  have hz : len z ≤ 1 := (U.tr.lengths y).le.trans hy
  have hv : len v ≤ 1 := (P.lengths x).le.trans hx
  have ht := cap_all r hv
  have hl : l1 (topPart r 1 v) ≤ √(r:ℝ) :=
    (l1_sparse (ht.sparse hr)).trans (mul_le_of_le_one_right (by positivity) (ht.top hr))
  have hs : L.State s m (topPart r 1 v) :=
    Or.inr ((mul_le_mul_of_nonneg_left hl (by positivity)).trans hm)
  have hh := L.front hr hρ hθ hm (ht.top hr) hz hs
  refine (risk.slant (risk.both hh (L.light (m+m) hr hρ v hz)) ?_).trans_eq
    (by unfold sideCost; ring)
  intro w hw hp
  have hp' : Pays (L.suffix m m w) s z θ := by
    intro u hu
    have h := hp u hu
    change |ip (U.act ((L.suffix m m w).act u)) y| ≤ θ at h
    rw [U.adj] at h
    exact h
  have h := (hw.1 hp').add hw.2
  rw [top_trim] at h
  change |ip (U.act ((L.chain (m+m) w).act v)) y| ≤ _
  rw [U.adj]
  exact h.mono (by unfold sideCost; linarith)

end Layer
end
end FastJL
