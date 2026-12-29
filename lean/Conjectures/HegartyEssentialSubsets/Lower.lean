import Conjectures.HegartyEssentialSubsets.Upper
import Mathlib.Data.Nat.Prime.Infinite

/-!
# The lower construction at every exact order

`proof.md`, section "Lower bound at every exact order".  Given distinct prime coordinates
`Q j` with residue sets `T j` of exact directed diameters `e j` adding up to `h - 1`,
the set consisting of all positive multiples of `P = ∏ Q j` together with one lift of each
chosen residue (`lift`) has exact order `h`, and the lifts of each `T j` form an
essential set (`construction`).
-/

namespace HegartyEssentialSubsets

open Multiset

theorem prod_dvd_of_coprime_nat {J : Type*} (t : Finset J) (Q : J → ℕ)
    (hc : (↑t : Set J).Pairwise (Function.onFun Nat.Coprime Q)) {z : ℕ}
    (hz : ∀ j ∈ t, Q j ∣ z) : (∏ j ∈ t, Q j) ∣ z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have hcop : Nat.Coprime (Q a) (∏ j ∈ t, Q j) :=
      Nat.Coprime.prod_right (fun j hj => hc (by simp) (by simp [hj])
        (fun h => hat (h ▸ hj)))
    exact hcop.mul_dvd_of_dvd_of_dvd (hz a (by simp))
      (ih (hc.mono (by simp)) (fun j hj => hz j (by simp [hj])))

section Construction

variable {J : Type*} [Fintype J] [DecidableEq J] {Q : J → ℕ}

omit [DecidableEq J] in
theorem pairwise_coprime_of_primes (hQ : ∀ j, (Q j).Prime) (hinj : Function.Injective Q) :
    (↑(Finset.univ : Finset J) : Set J).Pairwise (Function.onFun Nat.Coprime Q) := by
  intro i _ j _ hij
  exact (Nat.coprime_primes (hQ i) (hQ j)).2 (fun h => hij (hinj h))

/-- The lift of a residue `τ` in coordinate `j`: congruent to `τ` modulo `Q j` and to `0`
modulo every other `Q j'`. -/
noncomputable def lift (hQ : ∀ j, (Q j).Prime) (hinj : Function.Injective Q) (j : J)
    (τ : ZMod (Q j)) : ℕ :=
  Nat.chineseRemainderOfFinset (fun j' => if j' = j then τ.val else 0) Q Finset.univ
    (fun j' _ => (hQ j').ne_zero) (pairwise_coprime_of_primes hQ hinj)

variable (hQ : ∀ j, (Q j).Prime) (hinj : Function.Injective Q)

include hQ hinj in
theorem lift_cast_self (j : J) (τ : ZMod (Q j)) : ((lift hQ hinj j τ : ℕ) : ZMod (Q j)) = τ := by
  have : NeZero (Q j) := ⟨(hQ j).ne_zero⟩
  have h := (Nat.chineseRemainderOfFinset (fun j' => if j' = j then τ.val else 0) Q
    Finset.univ (fun j' _ => (hQ j').ne_zero) (pairwise_coprime_of_primes hQ hinj)).2 j
    (Finset.mem_univ j)
  simp only [ite_true] at h
  rw [lift, (ZMod.natCast_eq_natCast_iff _ _ _).2 h, ZMod.natCast_zmod_val]

include hQ hinj in
theorem lift_cast_other {j j' : J} (hne : j' ≠ j) (τ : ZMod (Q j)) :
    ((lift hQ hinj j τ : ℕ) : ZMod (Q j')) = 0 := by
  have h := (Nat.chineseRemainderOfFinset (fun j' => if j' = j then τ.val else 0) Q
    Finset.univ (fun j' _ => (hQ j').ne_zero) (pairwise_coprime_of_primes hQ hinj)).2 j'
    (Finset.mem_univ j')
  simp only [hne, ite_false] at h
  rw [lift, (ZMod.natCast_eq_natCast_iff _ _ _).2 h, Nat.cast_zero]

variable (T : (j : J) → Finset (ZMod (Q j)))

/-- The lifts of the residues in `T j`. -/
noncomputable def lifts (j : J) : Finset ℕ := (T j).image (lift hQ hinj j)

/-- The constructed set: all positive multiples of `∏ Q j` and all lifts. -/
def basisSet : Set ℕ :=
  {a | 0 < a ∧ (∏ j, Q j) ∣ a} ∪ {a | ∃ j, a ∈ lifts hQ hinj T j}

variable {T}
variable (hT0 : ∀ j, (0 : ZMod (Q j)) ∉ T j)

include hT0 in
theorem cast_lifts_self {j : J} {a : ℕ} (ha : a ∈ lifts hQ hinj T j) :
    (a : ZMod (Q j)) ∈ T j ∧ (a : ZMod (Q j)) ≠ 0 := by
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 ha
  rw [lift_cast_self]
  exact ⟨hτ, fun h => hT0 j (h ▸ hτ)⟩

include hQ hinj hT0 in
theorem lifts_disjoint {j j' : J} (hne : j ≠ j') :
    Disjoint (lifts hQ hinj T j) (lifts hQ hinj T j') := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 ha'
  exact (cast_lifts_self hQ hinj hT0 ha).2 (lift_cast_other hQ hinj hne τ)

include hQ hinj in
theorem card_lifts (j : J) : (lifts hQ hinj T j).card = (T j).card := by
  apply Finset.card_image_of_injOn
  intro τ _ τ' _ h
  have := congrArg (fun a : ℕ => (a : ZMod (Q j))) h
  simpa [lift_cast_self] using this

include hQ in
/-- Every member of the constructed set outside `lifts j` is `0` modulo `Q j`. -/
theorem cast_eq_zero_of_not_mem {j : J} {a : ℕ} (ha : a ∈ basisSet hQ hinj T)
    (haj : a ∉ lifts hQ hinj T j) : (a : ZMod (Q j)) = 0 := by
  rcases ha with ⟨-, hP⟩ | ⟨j', hj'⟩
  · exact (ZMod.natCast_eq_zero_iff _ _).2
      ((Finset.dvd_prod_of_mem Q (Finset.mem_univ j)).trans hP)
  · have hne : j' ≠ j := fun h => haj (h ▸ hj')
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hj'
    exact lift_cast_other hQ hinj (Ne.symm hne) τ

include hT0 in
theorem pos_of_mem_basisSet {a : ℕ} (ha : a ∈ basisSet hQ hinj T) : 0 < a := by
  rcases ha with ⟨h, -⟩ | ⟨j, hj⟩
  · exact h
  · rcases Nat.eq_zero_or_pos a with rfl | h
    · exact absurd (by simp) (cast_lifts_self hQ hinj hT0 hj).2
    · exact h

/-- `P * w` with `w ≥ u ≥ 1` is a sum of exactly `u` positive multiples of `P`. -/
theorem isSumOf_multiples {P u w : ℕ} (hP : 0 < P) (hu : 1 ≤ u) (huw : u ≤ w) :
    IsSumOf {a | 0 < a ∧ P ∣ a} u (P * w) := by
  refine ⟨replicate (u - 1) P + {P * (w - (u - 1))}, by simp; omega, ?_, ?_⟩
  · intro x hx
    rcases Multiset.mem_add.1 hx with hx | hx
    · rw [Multiset.eq_of_mem_replicate hx]; exact ⟨hP, dvd_rfl⟩
    · rw [Multiset.mem_singleton.1 hx]
      exact ⟨Nat.mul_pos hP (by omega), dvd_mul_right _ _⟩
  · simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
    rw [mul_comm (u - 1) P, ← Nat.mul_add, show u - 1 + (w - (u - 1)) = w by omega]

end Construction

end HegartyEssentialSubsets
