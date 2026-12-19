import Conjectures.RectangularKneserHoles

/-! Square windows in the set and between consecutive scales of the sumset. -/

namespace RectangularKneser
open Finset
noncomputable section

theorem clear_between {n x : ℕ} (h : 512 * scale n ≤ x) (k : x < 256 * scale (n+1))
    (y : ℕ) : ¬ Vacant x y := by
  rintro ⟨m,i,c⟩
  have := bounds c
  rcases le_or_gt m n with h'|h'
  · have := increasing.monotone h'
    omega
  · have := increasing.monotone (show n+1 ≤ m from h')
    omega

theorem full_patch (n : ℕ) {p : Point}
    (hx : 528 * scale n < p.1) (hu : p.1 ≤ 544 * scale n)
    (hy : 1008 * scale n < p.2) (hv : p.2 ≤ 1024 * scale n) : p ∈ A := by
  let a := (p.1-1)/2
  let b := p.2-1
  have ha : 264 * scale n ≤ a ∧ a < 272 * scale n := by unfold a; omega
  refine ⟨a,b,by unfold b; omega,?_⟩
  rcases (show p.1 = 2*a+2 ∨ p.1 = 2*a+1 from by unfold a; omega) with e|e
  · refine Or.inl ⟨e,?_⟩
    rintro ⟨m,i,c⟩
    have := bounds c
    have he : n = m := same_scale (x := a) (by omega) (by omega) (by omega) (by omega)
    subst m
    unfold Cell at c
    unfold b at c
    by_cases h : i = 0
    · subst i
      rw [Nat.zero_mul] at c
      omega
    · have := Nat.mul_le_mul_right (scale n) (show 1 ≤ i by omega)
      omega
  · refine Or.inr ⟨e,n,0,a - 8*scale n,?_,by omega⟩
    unfold Cell b
    rw [Nat.zero_mul]
    omega

theorem thick (d : ℕ) : ∃ x y : ℕ,
    ∀ i j : ℕ, i < d → j < d → (x+i,y+j) ∈ A := by
  have := large d
  exact ⟨528*scale d + 1,1008*scale d + 1,fun i j hi hj =>
    full_patch d (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩

theorem origin_even : (2,1) ∈ A := by
  refine ⟨0,0,rfl,Or.inl ⟨rfl,?_⟩⟩
  rintro ⟨m,i,c⟩
  have := bounds c
  have := scale_pos m
  omega

theorem origin_odd : (529,1009) ∈ A :=
  full_patch 0 (by decide) (by decide) (by decide) (by decide)

theorem between {n : ℕ} {p : Point} (hx : 2048 * scale n < p.1)
    (hu : p.1 ≤ 256 * scale (n+1)) (hy : 2048 * scale n < p.2) : p ∈ sums A A := by
  have hp := scale_pos n
  obtain ⟨q,hq,h1,h2,e⟩ : ∃ q : Point, q ∈ A ∧ q.1 ≤ 529 ∧ q.2 ≤ 1009 ∧
      p.1 % 2 = q.1 % 2 := by
    by_cases h : p.1 % 2 = 0
    · exact ⟨(2,1),origin_even,by decide,by decide,h⟩
    · exact ⟨(529,1009),origin_odd,by decide,by decide,by dsimp; omega⟩
  let x := (p.1-q.1)/2 - 1
  let y := p.2-q.2-1
  have c : ¬ Vacant x y := clear_between (n := n) (by unfold x; omega) (by unfold x; omega) _
  refine ⟨q,hq,(2*x+2,y+1),⟨x,y,rfl,Or.inl ⟨rfl,c⟩⟩,?_⟩
  exact Prod.ext (by change q.1 + (2*x+2) = _; unfold x; omega)
    (by change q.2 + (y+1) = _; unfold y; omega)

theorem big_gaps (N : ℕ) :
    ∃ b u : ℕ, N ≤ u ∧ b ≤ u ∧ N*b ≤ u ∧
      ∀ p : Point, b < p.1 → p.1 ≤ u → b < p.2 → p ∈ sums A A := by
  have := large N
  have h : (N+1) * (2048 * scale N) ≤ 256 * scale (N+1) := by
    rw [scale]
    nlinarith [Nat.zero_le (N * scale N)]
  rw [Nat.succ_mul] at h
  exact ⟨2048*scale N,256*scale (N+1),by omega,by omega,by omega,
    fun _ hx hu hy => between hx hu hy⟩

end
end RectangularKneser
