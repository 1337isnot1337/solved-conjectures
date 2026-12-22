import Mathlib.Tactic

/-!
# Erdős #1194: finite counting in place of probability

The random choices of the written proof (counts.md) are replaced by counting over a finite
box `ι → Fin R`.  This file proves the generic tools:

* `card_and_le`: if `Q` ignores the coordinates in `g` and, with the coordinates outside `g`
  fixed, at most `c` fillings of `g` satisfy `P`, then `#{P ∧ Q} · R^{|g|} ≤ c · #{Q}`;
* `card_forall_le`: the same for several conditions `P s` with coordinate groups `g s` and
  fiber bounds `c s`, where `P t` ignores the coordinates in `g s` for `s ≠ t` and `Q` ignores
  the coordinates in every `g s`;
* `card_gt_mul_le`: Markov's inequality for counts;
* `exists_good_of_sum_lt`: the union bound.
-/

set_option linter.unusedSectionVars false

open Finset

namespace Erdos1194PerfectDifferences

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℕ}

/-- `ω` and `ω'` agree outside the coordinates `g`. -/
def AgreeOff (g : Finset ι) (ω ω' : ι → Fin R) : Prop := ∀ i, i ∉ g → ω i = ω' i

/-- `P` ignores the coordinates in `g`. -/
def IndepOf (g : Finset ι) (P : (ι → Fin R) → Prop) : Prop :=
  ∀ ω ω', AgreeOff g ω ω' → (P ω ↔ P ω')

instance (g : Finset ι) (ω : ι → Fin R) : DecidablePred (AgreeOff g ω) := fun ω' => by
  unfold AgreeOff; infer_instance

theorem AgreeOff.symm {g : Finset ι} {ω ω' : ι → Fin R} (h : AgreeOff g ω ω') :
    AgreeOff g ω' ω := fun i hi => (h i hi).symm

theorem AgreeOff.trans {g : Finset ι} {ω ω' ω'' : ι → Fin R} (h : AgreeOff g ω ω')
    (h' : AgreeOff g ω' ω'') : AgreeOff g ω ω'' := fun i hi => (h i hi).trans (h' i hi)

theorem AgreeOff.mono {g g' : Finset ι} (hg : g ⊆ g') {ω ω' : ι → Fin R}
    (h : AgreeOff g ω ω') : AgreeOff g' ω ω' := fun i hi => h i (fun h' => hi (hg h'))

theorem IndepOf.mono {g g' : Finset ι} (hg : g' ⊆ g) {P : (ι → Fin R) → Prop}
    (h : IndepOf g P) : IndepOf g' P := fun ω ω' h' => h ω ω' (h'.mono hg)

theorem IndepOf.and {g : Finset ι} {P Q : (ι → Fin R) → Prop} (hP : IndepOf g P)
    (hQ : IndepOf g Q) : IndepOf g (fun ω => P ω ∧ Q ω) := fun ω ω' h => by
  show (P ω ∧ Q ω) ↔ (P ω' ∧ Q ω')
  rw [hP ω ω' h, hQ ω ω' h]

theorem indepOf_const (g : Finset ι) (P : Prop) : IndepOf (R := R) g (fun _ => P) :=
  fun _ _ _ => Iff.rfl

variable [NeZero R]

/-- Reset the coordinates of `g` to zero. -/
def cut (g : Finset ι) (ω : ι → Fin R) : ι → Fin R := fun i => if i ∈ g then 0 else ω i

theorem cut_eq_iff {g : Finset ι} {ω ω' : ι → Fin R} : cut g ω = cut g ω' ↔ AgreeOff g ω ω' := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [cut, hi] using this
  · intro h
    funext i
    by_cases hi : i ∈ g
    · simp [cut, hi]
    · simp [cut, hi, h i hi]

/-- Replace the coordinates of `g` by `a`. -/
def fill (g : Finset ι) (a : g → Fin R) (ω : ι → Fin R) : ι → Fin R :=
  fun i => if h : i ∈ g then a ⟨i, h⟩ else ω i

theorem agreeOff_fill (g : Finset ι) (a : g → Fin R) (ω : ι → Fin R) :
    AgreeOff g ω (fill g a ω) := fun i hi => by simp [fill, hi]

theorem fill_injective (g : Finset ι) (ω : ι → Fin R) : Function.Injective (fun a => fill g a ω) := by
  intro a b h
  funext ⟨i, hi⟩
  have := congrFun h i
  simpa [fill, hi] using this

/-- A full fiber of `cut g` inside an `g`-independent set has at least `R^{|g|}` elements. -/
theorem card_fiber_ge {g : Finset ι} {Q : (ι → Fin R) → Prop} [DecidablePred Q] (hQ : IndepOf g Q)
    {ω₀ : ι → Fin R} (h₀ : Q ω₀) :
    R ^ g.card ≤ ((univ.filter Q).filter (fun ω => cut g ω = cut g ω₀)).card := by
  have hcard : Fintype.card (g → Fin R) = R ^ g.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [← hcard, ← card_univ]
  refine card_le_card_of_injOn (fun a => fill g a ω₀) ?_ ?_
  · intro a _
    have hA := agreeOff_fill g a ω₀
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨(hQ _ _ hA).mp h₀, cut_eq_iff.mpr hA.symm⟩
  · intro a _ b _ h
    exact fill_injective g ω₀ h

/-- **One group of coordinates.** -/
theorem card_and_le {g : Finset ι} {P Q : (ι → Fin R) → Prop} [DecidablePred P] [DecidablePred Q]
    (hQ : IndepOf g Q) (c : ℕ)
    (hc : ∀ ω, (univ.filter (fun ω' => AgreeOff g ω ω' ∧ P ω')).card ≤ c) :
    (univ.filter (fun ω => P ω ∧ Q ω)).card * R ^ g.card ≤ c * (univ.filter Q).card := by
  set A := univ.filter (fun ω => P ω ∧ Q ω)
  set B := univ.filter Q
  set Z := B.image (cut g)
  have hA : A.card = ∑ z ∈ Z, (A.filter (fun ω => cut g ω = z)).card := by
    refine card_eq_sum_card_fiberwise fun ω hω => ?_
    have hω' : ω ∈ A := hω
    simp only [A, mem_filter, mem_univ, true_and] at hω'
    exact mem_image.mpr ⟨ω, by simp [B, hω'.2], rfl⟩
  have hB : B.card = ∑ z ∈ Z, (B.filter (fun ω => cut g ω = z)).card :=
    card_eq_sum_card_fiberwise fun ω hω => mem_image.mpr ⟨ω, hω, rfl⟩
  have h1 : ∀ z ∈ Z, (A.filter (fun ω => cut g ω = z)).card ≤ c := by
    intro z hz
    obtain ⟨ω₀, _, rfl⟩ := mem_image.mp hz
    refine le_trans (card_le_card ?_) (hc ω₀)
    intro ω hω
    simp only [A, mem_filter, mem_univ, true_and] at hω ⊢
    exact ⟨(cut_eq_iff.mp hω.2.symm), hω.1.1⟩
  have h2 : ∀ z ∈ Z, R ^ g.card ≤ (B.filter (fun ω => cut g ω = z)).card := by
    intro z hz
    obtain ⟨ω₀, hω₀, rfl⟩ := mem_image.mp hz
    simp only [B, mem_filter, mem_univ, true_and] at hω₀
    exact card_fiber_ge hQ hω₀
  calc A.card * R ^ g.card ≤ (∑ _z ∈ Z, c) * R ^ g.card := by
        rw [hA]; exact Nat.mul_le_mul_right _ (sum_le_sum h1)
    _ = c * ∑ _z ∈ Z, R ^ g.card := by rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul]; ring
    _ ≤ c * B.card := by rw [hB]; exact Nat.mul_le_mul_left _ (sum_le_sum h2)

/-- **Several conditions.**  `P t` ignores the coordinates in `g s` for `s ≠ t`, `Q` ignores
the coordinates in every `g s`, and for fixed coordinates outside `g s` at most `c s` fillings
of `g s` satisfy `P s`.  The groups `g s` are not assumed to be disjoint. -/
theorem card_forall_le {κ : Type*} [DecidableEq κ] (S : Finset κ) (g : κ → Finset ι)
    (P : κ → (ι → Fin R) → Prop) [∀ s, DecidablePred (P s)] (Q : (ι → Fin R) → Prop)
    [DecidablePred Q] (c : κ → ℕ)
    (hQ : ∀ s ∈ S, IndepOf (g s) Q)
    (hP : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → IndepOf (g s) (P t))
    (hc : ∀ s ∈ S, ∀ ω, (univ.filter (fun ω' => AgreeOff (g s) ω ω' ∧ P s ω')).card ≤ c s) :
    (univ.filter (fun ω => (∀ s ∈ S, P s ω) ∧ Q ω)).card * ∏ s ∈ S, R ^ (g s).card ≤
      (∏ s ∈ S, c s) * (univ.filter Q).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert s₀ S hs₀ ih =>
    rw [prod_insert hs₀, prod_insert hs₀]
    have ih' := ih (fun s hs => hQ s (mem_insert_of_mem hs))
      (fun s hs t ht hst => hP s (mem_insert_of_mem hs) t (mem_insert_of_mem ht) hst)
      (fun s hs => hc s (mem_insert_of_mem hs))
    have hind : IndepOf (g s₀) (fun ω => (∀ s ∈ S, P s ω) ∧ Q ω) := by
      refine IndepOf.and ?_ (hQ s₀ (mem_insert_self _ _))
      intro ω ω' h
      constructor
      · intro H s hs
        have hne : s₀ ≠ s := fun h' => hs₀ (h' ▸ hs)
        exact (hP s₀ (mem_insert_self _ _) s (mem_insert_of_mem hs) hne ω ω' h).mp (H s hs)
      · intro H s hs
        have hne : s₀ ≠ s := fun h' => hs₀ (h' ▸ hs)
        exact (hP s₀ (mem_insert_self _ _) s (mem_insert_of_mem hs) hne ω ω' h).mpr (H s hs)
    have step := card_and_le (P := P s₀) hind (c s₀) (hc s₀ (mem_insert_self _ _))
    have heq : univ.filter (fun ω => (∀ s ∈ insert s₀ S, P s ω) ∧ Q ω) =
        univ.filter (fun ω => P s₀ ω ∧ ((∀ s ∈ S, P s ω) ∧ Q ω)) := by
      ext ω; simp [and_assoc]
    rw [heq]
    calc (univ.filter (fun ω => P s₀ ω ∧ ((∀ s ∈ S, P s ω) ∧ Q ω))).card *
          (R ^ (g s₀).card * ∏ s ∈ S, R ^ (g s).card)
        = ((univ.filter (fun ω => P s₀ ω ∧ ((∀ s ∈ S, P s ω) ∧ Q ω))).card * R ^ (g s₀).card) *
          ∏ s ∈ S, R ^ (g s).card := by ring
      _ ≤ (c s₀ * (univ.filter (fun ω => (∀ s ∈ S, P s ω) ∧ Q ω)).card) *
          ∏ s ∈ S, R ^ (g s).card := Nat.mul_le_mul_right _ step
      _ = c s₀ * ((univ.filter (fun ω => (∀ s ∈ S, P s ω) ∧ Q ω)).card *
          ∏ s ∈ S, R ^ (g s).card) := by ring
      _ ≤ c s₀ * ((∏ s ∈ S, c s) * (univ.filter Q).card) := Nat.mul_le_mul_left _ ih'
      _ = (c s₀ * ∏ s ∈ S, c s) * (univ.filter Q).card := by ring

end Count

section Markov

variable {Ω : Type*} [Fintype Ω]

/-- Markov's inequality for counts. -/
theorem card_gt_mul_le (X : Ω → ℕ) (T : ℕ) :
    (univ.filter (fun ω => T < X ω)).card * T ≤ ∑ ω, X ω := by
  classical
  calc (univ.filter (fun ω => T < X ω)).card * T = ∑ ω ∈ univ.filter (fun ω => T < X ω), T := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ ω ∈ univ.filter (fun ω => T < X ω), X ω := sum_le_sum fun ω hω => by
        simp only [mem_filter] at hω; omega
    _ ≤ ∑ ω, X ω := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

/-- A sum of counts of finitely many sets, each counted by a finset, interchanges with the
count over the box. -/
theorem sum_card_filter_comm {β : Type*} (S : Finset β) (E : β → Ω → Prop)
    [∀ b, DecidablePred (E b)] :
    ∑ ω, (S.filter (fun b => E b ω)).card = ∑ b ∈ S, (univ.filter (E b)).card := by
  classical
  simp only [card_filter]
  rw [sum_comm]

/-- **Union bound**: if the bad sets have total size below the size of the box, a good
point exists. -/
theorem exists_good_of_sum_lt {κ : Type*} (S : Finset κ) (B : κ → Ω → Prop)
    [∀ s, DecidablePred (B s)] (h : ∑ s ∈ S, (univ.filter (B s)).card < Fintype.card Ω) :
    ∃ ω, ∀ s ∈ S, ¬ B s ω := by
  classical
  by_contra hne
  push Not at hne
  have hsub : (univ : Finset Ω) ⊆ S.biUnion (fun s => univ.filter (B s)) := by
    intro ω _
    obtain ⟨s, hs, hb⟩ := hne ω
    exact mem_biUnion.mpr ⟨s, hs, by simp [hb]⟩
  have := (card_le_card hsub).trans card_biUnion_le
  rw [card_univ] at this
  omega

end Markov

end Erdos1194PerfectDifferences
