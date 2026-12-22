import Conjectures.JointWordDyed

/-! Compare the partition and residues seen by a finite sample
of vertices. The error is paid only for probes in a touched block. -/

namespace FerayNonpower.Joint

open Finset Equiv Equiv.Perm FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {J C D : Type*} {n N m : ℕ}

def RefinedStable (c : Fin (N+1) → C) (d : Fin (N+1) → D)
    (F : (Fin n → Fin (N+1)) → (Fin n → Fin (N+1)) → ℝ) (ρ : ℝ) :=
  ∀ x y u v, d ∘ x = d ∘ u → d ∘ y = d ∘ v →
    Function.Injective (bothRows (c ∘ x) (c ∘ y)) → |F x y - F u v| ≤ ρ

abbrev Reading (J : Type*) (m : ℕ) := (J → J → Prop) × (J → ZMod m)

def readSample (m : ℕ) (W : Perm (Fin (N+1))) (p : J → Fin (N+1)) : Reading J m :=
  (sampleRelation W p,fun j => cycleLength W (p j))

variable [Fintype J] [DecidableEq J]

def markedSample (H : Reading J m → ℝ) (W : Perm (Fin (N+1))) :=
  uniformMean fun p => H (readSample m W p)

variable {H : Reading J m → ℝ} {M β : ℝ}

theorem marked_bound (hH : ∀ r, |H r| ≤ M) (W : Perm (Fin (N+1))) :
    |markedSample H W| ≤ M := mean_bound fun _ => hH _

variable [NeZero n] {W : Perm (Fin (N+1))} {c : Fin (N+1) → C} {f : Fin (N+1) → ZMod m}

theorem Tracks.sample (h : Tracks W c f) (w : Fin n → Bool) (b : Bool)
    (hM : 0 ≤ M) (hH : ∀ r, |H r| ≤ M) (hc : Thin c β) :
    RefinedStable c (dyed W c f)
      (fun x y => markedSample H (W * switches w b x y n))
      (2 * M * (Fintype.card J * (2 * (n : ℝ)) * β)) := by
  intro x y u v hx' hy' hi
  obtain ⟨hx,he⟩ := dyed_match hx'
  obtain ⟨hy,hg⟩ := dyed_match hy'
  let E := fun p : J → Fin (N+1) => ¬ ∀ j, Avoids c x y (p j)
  let P := W * switches w b x y n
  let Q := W * switches w b u v n
  have point (p : J → Fin (N+1)) :
      |H (readSample m P p) - H (readSample m Q p)| ≤
        2 * M * (if E p then 1 else 0) := by
    by_cases hbad : E p
    · rw [ite_eq_left hbad, mul_one, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hH _) (hH _))
    · have ha : ∀ j, Avoids c x y (p j) := not_not.mp hbad
      have hobs : readSample m P p = readSample m Q p := by
        refine Prod.ext ?_ ?_
        · funext i j
          exact propext (probe_preserved h.regions w b hx hy hi (ha i) (ha j))
        · exact funext fun i => h.switches_residue w b hx hy hi he hg (ha i)
      rw [hobs, sub_self, abs_zero, ite_eq_right hbad, mul_zero]
  have h := mean_mono point
  have hev : uniformMean (fun p => if E p then 1 else 0) = fraction E := by
    convert mean_event E using 1
    congr!
  rw [mean_smul, hev] at h
  have ht := (mean_abs _).trans h
  rw [mean_sub] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [Fintype.card_fin, E] using probe_exception (J := J) hc x y


end
end FerayNonpower.Joint
