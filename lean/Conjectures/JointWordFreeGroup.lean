import Conjectures.JointWordFreeLimit
import Conjectures.JointWordCircular

/-! Féray's joint cycle laws for an arbitrary finite family of nonidentity
free-group words evaluated in one tuple of independent uniform permutations.
The degree is N+1. No root data are required as input. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {α K : Type} [Fintype α] [Fintype K]

/-- One finite set of shortest blocks works for all tests, cutoffs,
thresholds and common positive moduli. Each output selects one block.
Its marks are shared by all outputs selecting that block. -/
theorem joint_cycles (w : K → FreeGroup α) (hw : ∀ k, w k ≠ 1) :
    ∃ (J : Type) (_ : Fintype J) (r : WordRoots w J),
      (∀ i j, r.pick i = r.pick j ↔
        ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ SameRoot (w i ^ p) (w j ^ q)) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ k, r.exponent k ∣ m) ∧
      (∀ F : (K → UnitRanks) → ℝ, (∃ C : ℝ, ∀ z, |F z| ≤ C) → SumContinuous F →
        ShortSeparation w F ∧
        ∀ (m : ℕ) [NeZero m], (∀ k, r.exponent k ∣ m) →
          Tendsto (fun N => uniformMean fun g => F (wordRanks w N g)) atTop
            (𝓝 (∫ t, F (fun k => subdivide (r.positive k) (t (r.pick k)))
              ∂independentRoots J m))) ∧
      ∀ (k : K) (j : (N : ℕ) → Fin (N+1)) (t : ℝ),
        Tendsto (fun N => fixedWord (w k) (atMost t) N (j N)) atTop
          (𝓝 (@powerCDF (r.exponent k) ⟨(r.positive k).ne'⟩ t)) := by
  obtain ⟨J,inst,⟨r⟩⟩ := word_roots hw
  refine ⟨J,inst,r,r.share_iff,r.common_multiple,?_,r.fixed_limit⟩
  intro F hb hc
  exact ⟨r.short hb hc,fun _ _ hm => r.l1 hm hb hc⟩

omit [Fintype α] in
theorem exponent_one {x y : FreeGroup α} {d : ℕ} (hd : 0 < d)
    (hx : ∀ (z : FreeGroup α) (n : ℕ), x = z ^ n → n ≤ 1)
    (h : SameRoot x (y ^ d)) : d = 1 := by
  have aux {z : FreeGroup α} (hc : IsConj x (z ^ d)) : d = 1 := by
    obtain ⟨g,hg⟩ := isConj_iff.mp hc.symm
    exact le_antisymm (hx (g*z*g⁻¹) d (by rw [conj_pow,hg])) hd
  rcases h with h | h
  · exact aux h
  exact aux (z := y⁻¹) (by rw [inv_pow]; exact h)

/-- For the square of a non-power, a prescribed label sees a normalized
cycle longer than three quarters with limiting probability one eighth. -/
theorem square_word_tail (x : FreeGroup α) (hx : x ≠ 1)
    (hn : ∀ (z : FreeGroup α) (n : ℕ), x = z ^ n → n ≤ 1)
    (j : (N : ℕ) → Fin (N+1)) :
    Tendsto (fun N => uniformMean fun g : α → Perm (Fin (N+1)) =>
      ticket (3/4 < localMass (FreeGroup.lift g (x^2)) (j N))) atTop (𝓝 (1/8 : ℝ)) := by
  obtain ⟨J,inst,⟨r⟩⟩ := word_roots (w := fun _ : Unit => x) (fun _ => hx)
  have he (k : Unit) : SameRoot x (FreeGroup.mk (r.block (r.pick k))) := by
    have h := r.represents k
    rw [exponent_one (r.positive k) hn h,pow_one] at h
    exact h
  let s : WordRoots (fun _ : Unit => x^2) J :=
    ⟨r.block,r.pick,fun _ => 2,r.used,fun _ => by decide,
      fun k => (he k).power 2,r.nonempty,r.reduced,r.minimal,r.distinct⟩
  exact s.square_tail () rfl j

end
end FerayNonpower.Joint
