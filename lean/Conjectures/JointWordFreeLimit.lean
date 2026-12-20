import Conjectures.JointWordResidueLaw
import Conjectures.JointWordCircuitRoots

/-! Joint laws for word maps. The same input tuple is used for the
rank and count observables, even for words sharing generators. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

open BlockCircuit
attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond

variable {α J K : Type} [Fintype α] [Fintype J] [Fintype K]
  {w : K → FreeGroup α} {F : (K → UnitRanks) → ℝ}

/-- Uniformity over every event on the counts of cycles of lengths 1 through D.
In particular the event may vary with the degree. -/
def ShortSeparation (w : K → FreeGroup α) (F : (K → UnitRanks) → ℝ) : Prop :=
  ∀ (D : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ N in atTop, ∀ B : (K → Fin D → ℕ) → Prop,
      |(uniformMean fun g => ticket (B (wordCounts w D g)) * F (wordRanks w N g)) -
        (uniformMean fun g : α → Perm (Fin (N+1)) => ticket (B (wordCounts w D g))) *
          (uniformMean fun g => F (wordRanks w N g))| < ε

namespace WordRoots

variable (r : WordRoots w J)

omit [Fintype α] [Fintype J] [Fintype K] in
theorem circuits : (circuit r.block r.reduced).Roots (len r.block) :=
  BlockCircuit.roots r.block r.nonempty r.reduced r.minimal r.distinct

/-- Any common positive modulus works. Repeated uses of a root read
exactly the same marked partition. -/
theorem l1 {m : ℕ} [NeZero m] (hm : ∀ k, r.exponent k ∣ m)
    (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C) (hc : SumContinuous F) :
    Tendsto (fun N => uniformMean fun g => F (wordRanks w N g)) atTop
      (𝓝 (∫ t, F (fun k => subdivide (r.positive k) (t (r.pick k))) ∂independentRoots J m)) := by
  have h := r.circuits.powers_l1 (target := Prod.snd) r.sign r.base
    (at_start r.block r.nonempty r.reduced) r.pick r.positive hm hb hc
  refine h.congr fun N => ?_
  -- Use the equality decision from the abstract signed alphabet in the circuit law.
  let : DecidableEq (α × Bool) := fun a b => Classical.propDecidable (a = b)
  rw [← mean_equiv (inputTuple α (Fin (N+1))) (fun g => F (wordRanks w N g))]
  simp only [r.ranks]

include r in
theorem short (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C) (hc : SumContinuous F) :
    ShortSeparation w F := by
  intro D ε hε
  obtain ⟨m,hp,hm⟩ := r.common_multiple
  let : NeZero m := ⟨hp.ne'⟩
  have h := r.circuits.powers_short (target := Prod.snd) r.sign r.base
    (at_start r.block r.nonempty r.reduced) r.pick r.positive hm D hb hc hε
  filter_upwards [h] with N hN
  intro B
  -- Use the equality decision from the abstract signed alphabet in the circuit law.
  let : DecidableEq (α × Bool) := fun a b => Classical.propDecidable (a = b)
  let e := inputTuple α (Fin (N+1))
  rw [← mean_equiv e, ← mean_equiv e (fun g => ticket (B (wordCounts w D g))),
    ← mean_equiv e (fun g => F (wordRanks w N g))]
  simp only [e,r.counts,r.ranks]
  exact hN (fun bins => B (binCounts bins))

omit [Fintype K] in
theorem fixed_limit (k : K) (j : (N : ℕ) → Fin (N+1)) (t : ℝ) :
    Tendsto (fun N => fixedWord (w k) (atMost t) N (j N)) atTop
      (𝓝 (@powerCDF (r.exponent k) ⟨(r.positive k).ne'⟩ t)) := by
  let : NeZero (r.exponent k) := ⟨(r.positive k).ne'⟩
  have h := r.circuits.power_fixed_limit (target := Prod.snd) r.sign
    (at_start r.block r.nonempty r.reduced (r.pick k)) j (r.exponent k) t
  exact h.congr fun N => (r.fixed k (atMost t) N (j N)).symm

omit [Fintype K] in
theorem square_tail (k : K) (hk : r.exponent k = 2) (j : (N : ℕ) → Fin (N+1)) :
    Tendsto (fun N => uniformMean fun g : α → Perm (Fin (N+1)) =>
      ticket (3/4 < localMass (FreeGroup.lift g (w k)) (j N))) atTop (𝓝 (1/8 : ℝ)) := by
  have h := (r.fixed_limit k j (3/4)).const_sub 1
  have hval : @powerCDF (r.exponent k) ⟨(r.positive k).ne'⟩ (3/4) = 7/8 := by
    generalize_proofs hn
    revert hn
    rw [hk]
    exact fun _ => square_CDF
  rw [hval, show (1 : ℝ) - 7/8 = 1/8 by norm_num] at h
  exact h.congr fun N => (fixedWord_above _ _ N _).symm

end WordRoots

end
end FerayNonpower.Joint
