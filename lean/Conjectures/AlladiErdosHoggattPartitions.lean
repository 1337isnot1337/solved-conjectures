import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Nth
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-!
# Unique additive partitions for saturated sets (Alladi–Erdős–Hoggatt)

Formalization of `results/alladi-erdos-hoggatt-additive-partitions/PROOF.md`.

A two-colouring `c : ℕ+ → Bool` *avoids* `S` if distinct positive integers whose sum is in
`S` get different colours.  `Len S` is the set `T` of closed lengths of the written proof:
the least set containing `0`, `1` and `s - 1` (`s ∈ S`), closed under `a, b ↦ 2a - b`
for `a < b < 2a`.

* `unique_iff_length_gaps` (Theorem 1, for every avoidable `S`);
* `isComponentMin_iff_intervals`, `card_components` (Theorem 2);
* `avoidable_iff_no_conflict`, `saturated_iff_conflicts` (Theorem 3);
* `card_partitions`, `mk_partitions_of_infinite`, `SaturatedForSums.infinite`,
  `unique_iff_sum_gaps`, `unique_iff_enumeration_gaps` and the periodic example
  (`saturated_exampleSet`, `hasUniquePartition_exampleSet`).

The route differs from the written proof of Theorems 2 and 3: instead of extending words
length by length, each position `n` is reflected down to a smaller one while some closed
length lies in `[n, 2n - 2]`, and the terminal position (with the accumulated colour
difference) is shown to be independent of all choices.  This is the "independent check by
descent" of the review page.
-/

namespace AlladiErdosHoggattPartitions

open SimpleGraph Cardinal
open scoped ENNReal

/-! ## Definitions -/

/-- Distinct positive integers with sum in `S` get different colours. -/
def Avoids (S : Set ℕ+) (c : ℕ+ → Bool) : Prop :=
  ∀ x y : ℕ+, x ≠ y → x + y ∈ S → c x ≠ c y

/-- Some two-colouring avoids `S`. -/
def Avoidable (S : Set ℕ+) : Prop :=
  ∃ c : ℕ+ → Bool, Avoids S c

/-- `S` is avoidable and no missing sum `m ≥ 3` can be added. -/
def SaturatedForSums (S : Set ℕ+) : Prop :=
  Avoidable S ∧ ∀ m : ℕ+, 2 < m → m ∉ S → ¬ Avoidable (insert m S)

/-- There is exactly one avoiding colouring up to interchanging the colours. -/
def HasUniquePartition (S : Set ℕ+) : Prop :=
  ∃ c : ℕ+ → Bool, Avoids S c ∧
    ∀ d : ℕ+ → Bool, Avoids S d → d = c ∨ d = (fun n => Bool.not (c n))

/-- The closed lengths `T` of the written proof. -/
inductive Len (S : Set ℕ+) : ℕ → Prop
  | zero : Len S 0
  | one : Len S 1
  | sub (s : ℕ+) : s ∈ S → Len S ((s : ℕ) - 1)
  | refl (a b : ℕ) : Len S a → Len S b → a < b → b < 2 * a → Len S (2 * a - b)

/-- The additive graph `G(S)`. -/
def additiveGraph (S : Set ℕ+) : SimpleGraph ℕ+ where
  Adj x y := x ≠ y ∧ x + y ∈ S
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- `n` is the least vertex of its component of `G(S)`. -/
def IsComponentMin (S : Set ℕ+) (n : ℕ+) : Prop :=
  ∀ m : ℕ+, (additiveGraph S).Reachable n m → n ≤ m

/-! ## Reflections stay inside a component -/

theorem reachable_reflect (S : Set ℕ+) {t : ℕ} (ht : Len S t) :
    ∀ i j : ℕ+, (i : ℕ) + j = t + 1 → (additiveGraph S).Reachable i j := by
  induction ht with
  | zero =>
    intro i j h
    have := i.pos; have := j.pos; omega
  | one =>
    intro i j h
    have := i.pos; have := j.pos
    have : i = j := PNat.coe_injective (by omega)
    subst this; rfl
  | sub s hs =>
    intro i j h
    by_cases hij : i = j
    · subst hij; rfl
    · refine Adj.reachable ⟨hij, ?_⟩
      have : i + j = s := PNat.coe_injective (by
        have := s.pos; rw [PNat.add_coe]; omega)
      rw [this]; exact hs
  | refl a b _ _ hab hb2 iha ihb =>
    intro i j h
    have := i.pos; have := j.pos
    have hp : 0 < a + 1 - (i : ℕ) := by omega
    have hq : 0 < b - a + (i : ℕ) := by omega
    have h1 := iha i ⟨_, hp⟩ (show (i : ℕ) + (a + 1 - i) = a + 1 by omega)
    have h2 := ihb ⟨_, hp⟩ ⟨_, hq⟩ (show (a + 1 - (i : ℕ)) + (b - a + i) = b + 1 by omega)
    have h3 := iha ⟨_, hq⟩ j (show (b - a + (i : ℕ)) + j = a + 1 by omega)
    exact h1.trans (h2.trans h3)

/-! ## Descent with colour differences -/

/-- What the descent needs of a family of colour differences `H t i`. -/
structure Profiles (S : Set ℕ+) (H : ℕ → ℕ → Bool) : Prop where
  symm : ∀ t, Len S t → ∀ i j, 1 ≤ i → 1 ≤ j → i + j = t + 1 → H t i = H t j
  mid : ∀ t, Len S t → ∀ i, 2 * i = t + 1 → H t i = false
  rule : ∀ a b, Len S a → Len S b → a < b → b < 2 * a → ∀ i, 1 ≤ i → i ≤ 2 * a - b →
    H (2 * a - b) i = Bool.xor (Bool.xor (H a i) (H b (a + 1 - i))) (H a (2 * a - b + 1 - i))

theorem profiles_false (S : Set ℕ+) : Profiles S (fun _ _ => false) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩

/-- A decreasing reflection is available at `n` through the length `t`. -/
def Move (S : Set ℕ+) (n t : ℕ) : Prop :=
  Len S t ∧ n ≤ t ∧ t + 2 ≤ 2 * n

open Classical in
/-- The terminal position reached from `n`, and the accumulated colour difference. -/
noncomputable def root (S : Set ℕ+) (H : ℕ → ℕ → Bool) (n : ℕ) : ℕ × Bool :=
  if h : ∃ t, Move S n t then
    have : Nat.find h + 1 - n < n := by
      obtain ⟨_, h1, h2⟩ := Nat.find_spec h
      omega
    ((root S H (Nat.find h + 1 - n)).1,
      Bool.xor (H (Nat.find h) n) (root S H (Nat.find h + 1 - n)).2)
  else (n, false)
termination_by n

theorem root_of_not_move (S : Set ℕ+) (H : ℕ → ℕ → Bool) {n : ℕ} (h : ¬ ∃ t, Move S n t) :
    root S H n = (n, false) := by
  rw [root, dite_eq_right h]

theorem root_of_move (S : Set ℕ+) (H : ℕ → ℕ → Bool) {n : ℕ} (h : ∃ t, Move S n t) :
    ∃ t, Move S n t ∧ root S H n =
      ((root S H (t + 1 - n)).1, Bool.xor (H t n) (root S H (t + 1 - n)).2) := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  rw [root, dite_eq_left h]

/-- The terminal position and the colour difference respect every reflection. -/
theorem root_reflect {S : Set ℕ+} {H : ℕ → ℕ → Bool} (hH : Profiles S H) :
    ∀ n t i j : ℕ, Len S t → 1 ≤ i → 1 ≤ j → i + j = t + 1 → max i j = n →
      (root S H i).1 = (root S H j).1 ∧
        Bool.xor (root S H i).2 (root S H j).2 = H t i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t i j ht hi hj hij hn
    -- It suffices to treat the case where `i` is the larger position.
    suffices key : ∀ j, 1 ≤ j → j < n → n + j = t + 1 →
        (root S H n).1 = (root S H j).1 ∧
          Bool.xor (root S H n).2 (root S H j).2 = H t n by
      rcases lt_trichotomy i j with h | h | h
      · have hjn : j = n := by omega
        subst hjn
        obtain ⟨h1, h2⟩ := key i hi h (by omega)
        refine ⟨h1.symm, ?_⟩
        rw [Bool.xor_comm, h2]
        exact hH.symm t ht _ _ hj hi (by omega)
      · subst h
        refine ⟨rfl, ?_⟩
        rw [Bool.xor_self, hH.mid t ht i (by omega)]
      · have hin : i = n := by omega
        subst hin
        exact key j hj h (by omega)
    clear hij hn hi hj i j
    intro j hj hjn hnj
    have hmove : ∃ u, Move S n u := ⟨t, ht, by omega, by omega⟩
    obtain ⟨u, hu, hroot⟩ := root_of_move S H hmove
    -- Two moves from `n` through lengths `a < b` lead to the same result.
    have two : ∀ a b, Move S n a → Move S n b → a < b →
        (root S H (a + 1 - n)).1 = (root S H (b + 1 - n)).1 ∧
        Bool.xor (H a n) (root S H (a + 1 - n)).2 =
          Bool.xor (H b n) (root S H (b + 1 - n)).2 := by
      rintro a b ⟨ha, han, ha2⟩ ⟨hb, hbn, hb2⟩ hab
      have hab2 : b < 2 * a := by omega
      have hr : Len S (2 * a - b) := Len.refl a b ha hb hab hab2
      set x := a + 1 - n with hx
      set y := b + 1 - n with hy
      set z := n + a - b with hz
      obtain ⟨h1, h2⟩ := ih (max x z) (by omega) (2 * a - b) x z hr (by omega) (by omega)
        (by omega) rfl
      obtain ⟨h3, h4⟩ := ih (max z y) (by omega) a z y ha (by omega) (by omega) (by omega) rfl
      refine ⟨h1.trans h3, ?_⟩
      have hrule := hH.rule a b ha hb hab hab2 x (by omega) (by omega)
      rw [show a + 1 - x = n by omega, show 2 * a - b + 1 - x = z by omega] at hrule
      have e1 : H a x = H a n := hH.symm a ha _ _ (by omega) (by omega) (by omega)
      have e2 : H a z = H a y := hH.symm a ha _ _ (by omega) (by omega) (by omega)
      rw [hrule, e1, e2] at h2
      rw [e2] at h4
      revert h2 h4
      cases H a n <;> cases H b n <;> cases H a y <;> cases (root S H x).2 <;>
        cases (root S H z).2 <;> cases (root S H y).2 <;> simp
    have htm : Move S n t := ⟨ht, by omega, by omega⟩
    have htj : t + 1 - n = j := by omega
    have same : (root S H (u + 1 - n)).1 = (root S H (t + 1 - n)).1 ∧
        Bool.xor (H u n) (root S H (u + 1 - n)).2 =
          Bool.xor (H t n) (root S H (t + 1 - n)).2 := by
      rcases lt_trichotomy u t with h | h | h
      · exact two u t hu htm h
      · rw [h]; exact ⟨rfl, rfl⟩
      · obtain ⟨p, q⟩ := two t u htm hu h
        exact ⟨p.symm, q.symm⟩
    rw [htj] at same
    rw [hroot]
    refine ⟨same.1, ?_⟩
    simp only [same.2]
    cases H t n <;> cases (root S H j).2 <;> rfl

/-- The terminal position of `n` is positive, at most `n`, and in the component of `n`. -/
theorem root_spec (S : Set ℕ+) (H : ℕ → ℕ → Bool) (n : ℕ+) :
    ∃ r : ℕ+, (r : ℕ) = (root S H n).1 ∧ r ≤ n ∧ (additiveGraph S).Reachable n r := by
  induction n using PNat.strongInductionOn with
  | _ n ih =>
    by_cases h : ∃ t, Move S n t
    · obtain ⟨t, ⟨ht, hnt, h2⟩, hr⟩ := root_of_move S H h
      have hpos : 0 < t + 1 - (n : ℕ) := by omega
      let m : ℕ+ := ⟨_, hpos⟩
      have hm : (m : ℕ) = t + 1 - n := rfl
      have hmn : m < n := by
        rw [← PNat.coe_lt_coe]; omega
      obtain ⟨r, hr1, hr2, hr3⟩ := ih m hmn
      refine ⟨r, ?_, hr2.trans hmn.le, ?_⟩
      · rw [hr, hr1, hm]
      · exact (reachable_reflect S ht n m (by omega)).trans hr3
    · exact ⟨n, by rw [root_of_not_move S H h], le_rfl, Reachable.refl _⟩

theorem root_adj {S : Set ℕ+} {H : ℕ → ℕ → Bool} (hH : Profiles S H) {x y : ℕ+}
    (h : (additiveGraph S).Adj x y) :
    (root S H x).1 = (root S H y).1 ∧
      Bool.xor (root S H x).2 (root S H y).2 = H (((x + y : ℕ+) : ℕ) - 1) x := by
  have hx := x.pos
  have hy := y.pos
  exact root_reflect hH _ (((x + y : ℕ+) : ℕ) - 1) x y (Len.sub _ h.2) hx hy
    (by rw [PNat.add_coe]; omega) rfl

theorem root_reachable {S : Set ℕ+} {x y : ℕ+} (h : (additiveGraph S).Reachable x y) :
    (root S (fun _ _ => false) x).1 = (root S (fun _ _ => false) y).1 := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hadj ih => exact ih.trans (root_adj (profiles_false S) hadj).1

/-- A position is the least of its component exactly when no decreasing reflection exists. -/
theorem isComponentMin_iff_no_move (S : Set ℕ+) (n : ℕ+) :
    IsComponentMin S n ↔ ¬ ∃ t, Move S n t := by
  constructor
  · rintro hmin ⟨t, ht, hnt, h2⟩
    have hn := n.pos
    have hpos : 0 < t + 1 - (n : ℕ) := by omega
    have := hmin ⟨_, hpos⟩ (reachable_reflect S ht n ⟨_, hpos⟩
      (show (n : ℕ) + (t + 1 - n) = t + 1 by omega))
    have : (n : ℕ) ≤ t + 1 - n := this
    omega
  · intro h m hm
    obtain ⟨r, hr, hrm, _⟩ := root_spec S (fun _ _ => false) m
    have e := root_reachable hm
    rw [root_of_not_move S _ h] at e
    have : r = n := PNat.coe_injective (hr.trans e.symm)
    exact this ▸ hrm

/-- Component minima are the `n` such that every closed length `t ≥ n` has `t ≥ 2n - 1`. -/
theorem isComponentMin_iff (S : Set ℕ+) (n : ℕ+) :
    IsComponentMin S n ↔ ∀ t, Len S t → (n : ℕ) ≤ t → 2 * (n : ℕ) ≤ t + 1 := by
  rw [isComponentMin_iff_no_move]
  constructor
  · intro h t ht hnt
    by_contra hc
    exact h ⟨t, ht, hnt, by omega⟩
  · rintro h ⟨t, ht, hnt, h2⟩
    have := h t ht hnt
    omega

theorem isComponentMin_one (S : Set ℕ+) : IsComponentMin S 1 :=
  fun _ _ => one_le

/-! ## Theorem 3: avoidability and saturation -/

/-- The colour-difference profiles: `Prof S a h` says that the profile `h` (read on
positions `1, …, a`) is derivable at length `a`. -/
inductive Prof (S : Set ℕ+) : ℕ → (ℕ → Bool) → Prop
  | base (a : ℕ) : a = 0 ∨ a = 1 ∨ (∃ s ∈ S, (s : ℕ) = a + 1) →
      Prof S a (fun i => decide (2 * i ≠ a + 1))
  | refl (a b : ℕ) (f g : ℕ → Bool) : Prof S a f → Prof S b g → a < b → b < 2 * a →
      Prof S (2 * a - b)
        (fun i => Bool.xor (Bool.xor (f i) (g (a + 1 - i))) (f (2 * a - b + 1 - i)))

/-- Two derivations of the same length disagree somewhere. -/
def Conflict (S : Set ℕ+) : Prop :=
  ∃ a f g, Prof S a f ∧ Prof S a g ∧ ∃ i, 1 ≤ i ∧ i ≤ a ∧ f i ≠ g i

theorem Prof.len {S : Set ℕ+} {a : ℕ} {f : ℕ → Bool} (h : Prof S a f) : Len S a := by
  induction h with
  | base a ha =>
    rcases ha with rfl | rfl | ⟨s, hs, e⟩
    · exact Len.zero
    · exact Len.one
    · have := Len.sub s hs
      rwa [e, Nat.add_sub_cancel] at this
  | refl a b _ _ _ _ hab hb iha ihb => exact Len.refl a b iha ihb hab hb

theorem Len.exists_prof {S : Set ℕ+} {a : ℕ} (h : Len S a) : ∃ f, Prof S a f := by
  induction h with
  | zero => exact ⟨_, Prof.base 0 (Or.inl rfl)⟩
  | one => exact ⟨_, Prof.base 1 (Or.inr (Or.inl rfl))⟩
  | sub s hs =>
    have := s.pos
    exact ⟨_, Prof.base _ (Or.inr (Or.inr ⟨s, hs, by omega⟩))⟩
  | refl a b _ _ hab hb iha ihb =>
    obtain ⟨f, hf⟩ := iha
    obtain ⟨g, hg⟩ := ihb
    exact ⟨_, Prof.refl a b f g hf hg hab hb⟩

/-- Every derived profile is symmetric and vanishes at a fixed middle position. -/
theorem Prof.symm_mid {S : Set ℕ+} {a : ℕ} {f : ℕ → Bool} (h : Prof S a f) :
    (∀ i j, 1 ≤ i → 1 ≤ j → i + j = a + 1 → f i = f j) ∧
      (∀ i, 2 * i = a + 1 → f i = false) := by
  induction h with
  | base a ha =>
    refine ⟨fun i j _ _ hij => ?_, fun i hi => by simp [hi]⟩
    exact decide_eq_decide.mpr (by omega)
  | refl a b f g _ _ hab hb iha ihb =>
    constructor
    · intro i j hi hj hij
      have hg : g (a + 1 - i) = g (a + 1 - j) :=
        ihb.1 _ _ (by omega) (by omega) (by omega)
      simp only [show 2 * a - b + 1 - i = j by omega, show 2 * a - b + 1 - j = i by omega, hg]
      cases f i <;> cases f j <;> cases g (a + 1 - j) <;> rfl
    · intro i hi
      have hg : g (a + 1 - i) = false := ihb.2 _ (by omega)
      simp only [show 2 * a - b + 1 - i = i by omega, hg]
      cases f i <;> rfl

/-- An avoiding colouring realizes every derived profile. -/
theorem Prof.realized {S : Set ℕ+} {c : ℕ+ → Bool} (hc : Avoids S c) {a : ℕ}
    {f : ℕ → Bool} (h : Prof S a f) :
    ∀ x y : ℕ+, (x : ℕ) + y = a + 1 → Bool.xor (c x) (c y) = f x := by
  induction h with
  | base a ha =>
    intro x y hxy
    have := x.pos; have := y.pos
    by_cases e : x = y
    · subst e
      simp [show 2 * (x : ℕ) = a + 1 by omega]
    · have hne : (x : ℕ) ≠ y := fun q => e (PNat.coe_injective q)
      rcases ha with rfl | rfl | ⟨s, hs, es⟩
      · omega
      · omega
      · have hsum : x + y = s := PNat.coe_injective (by rw [PNat.add_coe]; omega)
        have := hc x y e (hsum ▸ hs)
        change _ = decide (2 * (x : ℕ) ≠ a + 1)
        rw [decide_eq_true (show 2 * (x : ℕ) ≠ a + 1 by omega)]
        revert this
        cases c x <;> cases c y <;> simp
  | refl a b f g _ _ hab hb iha ihb =>
    intro x y hxy
    have := x.pos; have := y.pos
    have hp : 0 < a + 1 - (x : ℕ) := by omega
    have hq : 0 < b - a + (x : ℕ) := by omega
    have h1 := iha x ⟨_, hp⟩ (show (x : ℕ) + (a + 1 - x) = a + 1 by omega)
    have h2 := ihb ⟨_, hp⟩ ⟨_, hq⟩ (show (a + 1 - (x : ℕ)) + (b - a + x) = b + 1 by omega)
    have h3 := iha y ⟨_, hq⟩ (show (y : ℕ) + (b - a + x) = a + 1 by omega)
    change Bool.xor _ _ = g (a + 1 - x) at h2
    change _ = Bool.xor (Bool.xor (f x) (g (a + 1 - x))) (f (2 * a - b + 1 - x))
    rw [show 2 * a - b + 1 - (x : ℕ) = y by omega, ← h1, ← h2, ← h3]
    cases c x <;> cases c y <;> cases c ⟨_, hp⟩ <;> cases c ⟨_, hq⟩ <;> rfl

theorem exists_profiles {S : Set ℕ+} (h : ¬ Conflict S) :
    ∃ H : ℕ → ℕ → Bool, Profiles S H ∧
      ∀ s ∈ S, ∀ i : ℕ, 2 * i ≠ s → H ((s : ℕ) - 1) i = true ∨ ¬ (1 ≤ i ∧ i < s) := by
  classical
  let H : ℕ → ℕ → Bool := fun t =>
    if h : ∃ f, Prof S t f then h.choose else fun _ => false
  have hP : ∀ t, Len S t → Prof S t (H t) := by
    intro t ht
    have e := ht.exists_prof
    simp only [H, dite_eq_left e]
    exact e.choose_spec
  have agree : ∀ t f, Prof S t f → ∀ i, 1 ≤ i → i ≤ t → H t i = f i := by
    intro t f hf i h1 h2
    by_contra hne
    exact h ⟨t, H t, f, hP t hf.len, hf, i, h1, h2, hne⟩
  refine ⟨H, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun t ht => (hP t ht).symm_mid.1
  · exact fun t ht => (hP t ht).symm_mid.2
  · intro a b ha hb hab hb2 i hi hir
    exact agree _ _ (Prof.refl a b _ _ (hP a ha) (hP b hb) hab hb2) i hi hir
  · intro s hs i hi
    by_cases hr : 1 ≤ i ∧ i < s
    · left
      have := s.pos
      have hb : Prof S ((s : ℕ) - 1) (fun i => decide (2 * i ≠ (s : ℕ) - 1 + 1)) :=
        Prof.base _ (Or.inr (Or.inr ⟨s, hs, by omega⟩))
      rw [agree _ _ hb i hr.1 (by omega)]
      exact decide_eq_true (by omega)
    · exact Or.inr hr

/-- The colouring obtained from colours `β` of the terminal positions. -/
theorem avoids_descent {S : Set ℕ+} {H : ℕ → ℕ → Bool} (hH : Profiles S H)
    (hS : ∀ s ∈ S, ∀ i : ℕ, 2 * i ≠ s → H ((s : ℕ) - 1) i = true ∨ ¬ (1 ≤ i ∧ i < s))
    (β : ℕ → Bool) :
    Avoids S (fun x => Bool.xor (β (root S H x).1) (root S H x).2) := by
  intro x y hxy hs
  obtain ⟨h1, h2⟩ := root_adj hH (show (additiveGraph S).Adj x y from ⟨hxy, hs⟩)
  have hne : (x : ℕ) ≠ y := fun q => hxy (PNat.coe_injective q)
  have := x.pos
  have := y.pos
  have htrue : H (((x + y : ℕ+) : ℕ) - 1) x = true := by
    refine (hS _ hs x (by rw [PNat.add_coe]; omega)).resolve_right (not_not_intro ?_)
    rw [PNat.add_coe]; omega
  rw [htrue] at h2
  simp only [h1]
  revert h2
  cases β (root S H y).1 <;> cases (root S H x).2 <;> cases (root S H y).2 <;> simp

/-- **Theorem 3, first part.** `S` is avoidable exactly when there is no conflict. -/
theorem avoidable_iff_no_conflict (S : Set ℕ+) : Avoidable S ↔ ¬ Conflict S := by
  constructor
  · rintro ⟨c, hc⟩ ⟨a, f, g, hf, hg, i, hi, hia, hne⟩
    have hy : 0 < a + 1 - i := by omega
    have e : ((⟨i, hi⟩ : ℕ+) : ℕ) + ((⟨_, hy⟩ : ℕ+) : ℕ) = a + 1 := by
      change i + (a + 1 - i) = a + 1
      omega
    exact hne ((hf.realized hc _ _ e).symm.trans (hg.realized hc _ _ e))
  · intro h
    obtain ⟨H, hH, hS⟩ := exists_profiles h
    exact ⟨_, avoids_descent hH hS (fun _ => false)⟩

/-- **Theorem 3, second part.** -/
theorem saturated_iff_conflicts (S : Set ℕ+) :
    SaturatedForSums S ↔
      ¬ Conflict S ∧ ∀ m : ℕ+, 2 < m → m ∉ S → Conflict (insert m S) := by
  simp only [SaturatedForSums, avoidable_iff_no_conflict, not_not]

/-! ## Counting the partitions -/

/-- Two avoiding colourings differ by a function constant on components. -/
theorem xor_reachable {S : Set ℕ+} {c d : ℕ+ → Bool} (hc : Avoids S c) (hd : Avoids S d)
    {x y : ℕ+} (h : (additiveGraph S).Reachable x y) :
    Bool.xor (c x) (d x) = Bool.xor (c y) (d y) := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | @tail u v _ hadj ih =>
    refine ih.trans ?_
    have h1 := hc u v hadj.1 hadj.2
    have h2 := hd u v hadj.1 hadj.2
    revert h1 h2
    cases c u <;> cases c v <;> cases d u <;> cases d v <;> simp

open Classical in
/-- Avoiding colourings with colour `false` at `1` correspond to independent swaps on the
components not containing `1`. -/
theorem nonempty_partitions_equiv {S : Set ℕ+} (hS : Avoidable S) :
    Nonempty ({c : ℕ+ → Bool // Avoids S c ∧ c 1 = false} ≃
      ({C : (additiveGraph S).ConnectedComponent //
        C ≠ (additiveGraph S).connectedComponentMk 1} → Bool)) := by
  obtain ⟨c0', hc0'⟩ := hS
  obtain ⟨c0, hc0, h01⟩ : ∃ c0, Avoids S c0 ∧ c0 1 = false := by
    refine ⟨fun x => Bool.xor (c0' x) (c0' 1), fun x y hxy hs => ?_, by simp⟩
    have := hc0' x y hxy hs
    change Bool.xor (c0' x) (c0' 1) ≠ Bool.xor (c0' y) (c0' 1)
    revert this
    cases c0' x <;> cases c0' y <;> cases c0' 1 <;> simp_all
  let G := additiveGraph S
  let rep : G.ConnectedComponent → ℕ+ := fun C => C.nonempty_supp.some
  have hrep : ∀ C, G.connectedComponentMk (rep C) = C := fun C => C.nonempty_supp.some_mem
  have hreach : ∀ x, G.Reachable x (rep (G.connectedComponentMk x)) := fun x =>
    ConnectedComponent.exact (hrep _).symm
  let flip : ({C : G.ConnectedComponent // C ≠ G.connectedComponentMk 1} → Bool) →
      G.ConnectedComponent → Bool := fun β C =>
    if h : C ≠ G.connectedComponentMk 1 then β ⟨C, h⟩ else false
  have hflip : ∀ β, Avoids S (fun x => Bool.xor (c0 x) (flip β (G.connectedComponentMk x))) := by
    intro β x y hxy hs
    have hadj : G.Adj x y := ⟨hxy, hs⟩
    have := hc0 x y hxy hs
    simp only [ConnectedComponent.sound hadj.reachable]
    revert this
    cases c0 x <;> cases c0 y <;> cases flip β (G.connectedComponentMk y) <;> simp
  refine ⟨{
    toFun := fun c C => Bool.xor (c0 (rep C.1)) (c.1 (rep C.1))
    invFun := fun β => ⟨_, hflip β, by simp [flip, h01]⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rintro ⟨c, hc, h1⟩
    apply Subtype.ext
    funext x
    have e := xor_reachable hc0 hc (hreach x)
    by_cases h : G.connectedComponentMk x ≠ G.connectedComponentMk 1
    · simp only [flip, dite_eq_left h, ← e]
      cases c0 x <;> cases c x <;> rfl
    · have e1 := xor_reachable hc0 hc (ConnectedComponent.exact (not_not.mp h))
      rw [h01, h1] at e1
      simp only [flip, dite_eq_right h, Bool.xor_false]
      revert e1
      cases c0 x <;> cases c x <;> simp
  · intro β
    funext C
    have hC : flip β C.1 = β C := dite_eq_left C.2
    simp only [hrep, hC]
    cases c0 (rep C.1) <;> cases β C <;> rfl

/-- With `k` components there are `2 ^ (k - 1)` unordered partitions. -/
theorem card_partitions {S : Set ℕ+} (hS : Avoidable S)
    [Finite (additiveGraph S).ConnectedComponent] :
    Nat.card {c : ℕ+ → Bool // Avoids S c ∧ c 1 = false} =
      2 ^ (Nat.card (additiveGraph S).ConnectedComponent - 1) := by
  classical
  obtain ⟨e⟩ := nonempty_partitions_equiv hS
  have := Fintype.ofFinite (additiveGraph S).ConnectedComponent
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

/-- With infinitely many components there are continuum many unordered partitions. -/
theorem mk_partitions_of_infinite {S : Set ℕ+} (hS : Avoidable S)
    [Infinite (additiveGraph S).ConnectedComponent] :
    #{c : ℕ+ → Bool // Avoids S c ∧ c 1 = false} = 𝔠 := by
  classical
  obtain ⟨e⟩ := nonempty_partitions_equiv hS
  have : Countable (additiveGraph S).ConnectedComponent :=
    Function.Surjective.countable (f := (additiveGraph S).connectedComponentMk)
      (fun C => C.nonempty_supp)
  have : Infinite {C : (additiveGraph S).ConnectedComponent //
      C ≠ (additiveGraph S).connectedComponentMk 1} :=
    (Set.finite_singleton ((additiveGraph S).connectedComponentMk 1)).infinite_compl.to_subtype
  rw [mk_congr e, mk_arrow, mk_bool, mk_eq_aleph0]
  simp [two_power_aleph0]

/-! ## Theorem 1 -/

/-- **Theorem 1**, for every avoidable set: the partition is unique exactly when every
positive closed length `a` is followed by a closed length in `(a, 2a]`. -/
theorem unique_iff_length_gaps_of_avoidable {S : Set ℕ+} (hS : Avoidable S) :
    HasUniquePartition S ↔
      ∀ a : ℕ, 0 < a → Len S a → ∃ b : ℕ, Len S b ∧ a < b ∧ b ≤ 2 * a := by
  classical
  constructor
  · rintro ⟨c, hc, huniq⟩ a ha hLa
    by_contra hcon
    let n : ℕ+ := ⟨a + 1, a.succ_pos⟩
    have hn : (n : ℕ) = a + 1 := rfl
    have hmin : IsComponentMin S n := by
      rw [isComponentMin_iff]
      intro t ht hnt
      by_contra h
      exact hcon ⟨t, ht, by omega, by omega⟩
    -- swap the colours on the component of `n`
    let d : ℕ+ → Bool := fun x =>
      Bool.xor (c x) (decide ((additiveGraph S).Reachable n x))
    have hd : Avoids S d := by
      intro x y hxy hs
      have hadj : (additiveGraph S).Adj x y := ⟨hxy, hs⟩
      have e : decide ((additiveGraph S).Reachable n x) =
          decide ((additiveGraph S).Reachable n y) :=
        decide_eq_decide.mpr
          ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
      have := hc x y hxy hs
      simp only [d, e]
      revert this
      cases c x <;> cases c y <;> cases decide ((additiveGraph S).Reachable n y) <;> simp
    have h1 : ¬ (additiveGraph S).Reachable n 1 := by
      intro h
      have := hmin 1 h
      rw [← PNat.coe_le_coe, hn, PNat.one_coe] at this
      omega
    have hd1 : d 1 = c 1 := by simp [d, h1]
    have hdn : d n = !c n := by simp [d]
    rcases huniq d hd with h | h
    · rw [h] at hdn
      cases hcn : c n <;> simp [hcn] at hdn
    · rw [h] at hd1
      cases hcn : c 1 <;> simp [hcn] at hd1
  · intro gaps
    have conn : ∀ n : ℕ+, (additiveGraph S).Reachable n 1 := by
      intro n
      induction n using PNat.strongInductionOn with
      | _ n ih =>
        by_cases hn1 : n = 1
        · subst hn1; rfl
        have hn2 : 2 ≤ (n : ℕ) := by
          have := n.pos
          have : (n : ℕ) ≠ 1 := fun h => hn1 (PNat.coe_injective h)
          omega
        have hnmin : ¬ IsComponentMin S n := by
          rw [isComponentMin_iff]
          intro h
          -- the largest closed length below `n`
          let a := Nat.findGreatest (Len S) ((n : ℕ) - 1)
          have ha1 : 1 ≤ a := Nat.le_findGreatest (by omega) Len.one
          have haL : Len S a :=
            Nat.findGreatest_spec (m := 1) (P := Len S) (by omega) Len.one
          have han : a ≤ (n : ℕ) - 1 := Nat.findGreatest_le _
          obtain ⟨b, hbL, hab, hb2⟩ := gaps a ha1 haL
          have hnb : (n : ℕ) ≤ b := by
            by_contra hc
            exact Nat.findGreatest_is_greatest hab (show b ≤ (n : ℕ) - 1 by omega) hbL
          have := h b hbL hnb
          omega
        simp only [IsComponentMin, not_forall] at hnmin
        obtain ⟨m, hm, hlt⟩ := hnmin
        exact hm.trans (ih m (not_le.mp hlt))
    obtain ⟨c, hc⟩ := hS
    refine ⟨c, hc, fun d hd => ?_⟩
    have e : ∀ x, Bool.xor (c x) (d x) = Bool.xor (c 1) (d 1) :=
      fun x => xor_reachable hc hd (conn x)
    cases h : Bool.xor (c 1) (d 1)
    · left
      funext x
      have := (e x).trans h
      revert this
      cases c x <;> cases d x <;> simp
    · right
      funext x
      have := (e x).trans h
      revert this
      cases c x <;> cases d x <;> simp

/-- **Theorem 1** as written, for saturated sets. -/
theorem unique_iff_length_gaps (S : Set ℕ+) (hS : SaturatedForSums S) :
    HasUniquePartition S ↔
      ∀ a : ℕ, 0 < a → Len S a → ∃ b : ℕ, Len S b ∧ a < b ∧ b ≤ 2 * a :=
  unique_iff_length_gaps_of_avoidable hS.1

/-! ## Saturated sets are infinite -/

theorem SaturatedForSums.infinite {S : Set ℕ+} (hS : SaturatedForSums S) : S.Infinite := by
  intro hfin
  obtain ⟨⟨c, hc⟩, hsat⟩ := hS
  obtain ⟨M, hM⟩ := (hfin.image (fun s : ℕ+ => (s : ℕ))).bddAbove
  have hM' : ∀ s ∈ S, (s : ℕ) ≤ M := fun s hs => hM ⟨s, hs, rfl⟩
  let m : ℕ+ := ⟨2 * M + 3, by omega⟩
  have hm : (m : ℕ) = 2 * M + 3 := rfl
  have h2 : (2 : ℕ+) < m := by
    rw [← PNat.coe_lt_coe, hm, show ((2 : ℕ+) : ℕ) = 2 from rfl]; omega
  have hmS : m ∉ S := fun h => by
    have := hM' m h; omega
  refine hsat m h2 hmS
    ⟨fun x => if (m : ℕ) < 2 * (x : ℕ) ∧ (x : ℕ) < m then !c (m - x) else c x, ?_⟩
  intro x y hxy hs
  have hne : (x : ℕ) ≠ y := fun q => hxy (PNat.coe_injective q)
  have hx := x.pos
  have hy := y.pos
  rcases Set.mem_insert_iff.mp hs with e | hsS
  · have e' : (x : ℕ) + y = m := by rw [← PNat.add_coe, e]
    have key : ∀ u v : ℕ+, (u : ℕ) + v = m → (u : ℕ) < v →
        (if (m : ℕ) < 2 * (u : ℕ) ∧ (u : ℕ) < m then !c (m - u) else c u) ≠
        (if (m : ℕ) < 2 * (v : ℕ) ∧ (v : ℕ) < m then !c (m - v) else c v) := by
      intro u v huv hlt
      have := u.pos
      have hsub : m - v = u := by
        have hvm : v < m := by rw [← PNat.coe_lt_coe]; omega
        apply PNat.coe_injective
        rw [PNat.sub_coe, ite_eq_left hvm]; omega
      rw [ite_eq_right (by omega), ite_eq_left (by omega), hsub]
      cases c u <;> simp
    rcases lt_or_gt_of_ne hne with h | h
    · exact key x y e' h
    · exact (key y x (by omega) h).symm
  · have hle := hM' _ hsS
    rw [PNat.add_coe] at hle
    change (if _ then _ else _) ≠ (if _ then _ else _)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hc x y hxy hsS

/-! ## Theorem 2 in terms of the increasing enumeration -/

theorem infinite_len {S : Set ℕ+} (hS : S.Infinite) : (Set.ofPred (Len S)).Infinite := by
  have h : ((fun s : ℕ+ => (s : ℕ) - 1) '' S).Infinite := by
    refine hS.image (fun x _ y _ e => PNat.coe_injective ?_)
    have := x.pos; have := y.pos
    change (x : ℕ) - 1 = (y : ℕ) - 1 at e
    omega
  exact h.mono (by rintro _ ⟨s, hs, rfl⟩; exact Len.sub s hs)

/-- The increasing enumeration `t 0 < t 1 < ⋯` of the closed lengths. -/
noncomputable def t (S : Set ℕ+) (i : ℕ) : ℕ := Nat.nth (Len S) i

theorem t_strictMono {S : Set ℕ+} (hS : S.Infinite) : StrictMono (t S) :=
  Nat.nth_strictMono (infinite_len hS)

theorem t_zero (S : Set ℕ+) : t S 0 = 0 := Nat.nth_zero_of_zero Len.zero

open Classical in
theorem t_one (S : Set ℕ+) : t S 1 = 1 := by
  have h : Nat.count (Len S) 1 = 1 := by
    rw [Nat.count_succ, Nat.count_zero, ite_eq_left Len.zero]
  have := Nat.nth_count (p := Len S) Len.one
  rwa [h] at this

theorem len_t {S : Set ℕ+} (hS : S.Infinite) (i : ℕ) : Len S (t S i) :=
  Nat.nth_mem_of_infinite (infinite_len hS) i

/-- **Theorem 2, component minima.** They are the integers in the intervals
`t i < n ≤ ⌈t (i+1) / 2⌉`. -/
theorem isComponentMin_iff_intervals {S : Set ℕ+} (hS : S.Infinite) (n : ℕ+) :
    IsComponentMin S n ↔ ∃ i, t S i < n ∧ (n : ℕ) ≤ (t S (i + 1) + 1) / 2 := by
  classical
  have hmono := t_strictMono hS
  rw [isComponentMin_iff]
  constructor
  · intro h
    have hc : 0 < Nat.count (Len S) n :=
      Nat.pos_of_ne_zero (Nat.count_ne_iff_exists.mpr ⟨0, n.pos, Len.zero⟩)
    obtain ⟨i, hi⟩ : ∃ i, Nat.count (Len S) n = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
    have h1 : t S i < n := Nat.nth_lt_of_lt_count (by omega)
    have h2 : (n : ℕ) ≤ t S (i + 1) := by
      rw [t, ← hi]
      exact (Nat.count_le_iff_le_nth (infinite_len hS)).mp le_rfl
    have := h _ (len_t hS (i + 1)) h2
    exact ⟨i, h1, by omega⟩
  · rintro ⟨i, h1, h2⟩ u hu hnu
    have hk : t S (Nat.count (Len S) u) = u := Nat.nth_count hu
    have : i < Nat.count (Len S) u := hmono.lt_iff_lt.mp (by omega)
    have := hmono.monotone (show i + 1 ≤ Nat.count (Len S) u by omega)
    omega

/-- **Theorem 2, number of components** (a divergent sum means infinitely many). The `i`-th
term is `max 0 ⌈(t (i+1) - 2 t i) / 2⌉`, written with truncated subtraction. -/
theorem card_components {S : Set ℕ+} (hS : S.Infinite) :
    (ENat.card (additiveGraph S).ConnectedComponent : ℝ≥0∞) =
      ∑' i, (((t S (i + 1) + 1) / 2 - t S i : ℕ) : ℝ≥0∞) := by
  classical
  let G := additiveGraph S
  have hmono := t_strictMono hS
  -- the `k`-th minimum in the `i`-th interval
  have pos : ∀ (i : ℕ) (k : Fin ((t S (i + 1) + 1) / 2 - t S i)), 0 < t S i + 1 + (k : ℕ) :=
    fun i k => by omega
  let f : (Σ i, Fin ((t S (i + 1) + 1) / 2 - t S i)) → G.ConnectedComponent :=
    fun p => G.connectedComponentMk ⟨_, pos p.1 p.2⟩
  have hmin : ∀ i (k : Fin ((t S (i + 1) + 1) / 2 - t S i)),
      IsComponentMin S ⟨_, pos i k⟩ := by
    intro i k
    have := k.2
    refine (isComponentMin_iff_intervals hS _).mpr ⟨i, ?_, ?_⟩
    · change t S i < t S i + 1 + (k : ℕ); omega
    · change t S i + 1 + (k : ℕ) ≤ _; omega
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, k⟩ ⟨j, l⟩ h
      have r := ConnectedComponent.exact h
      have e : t S i + 1 + (k : ℕ) = t S j + 1 + (l : ℕ) := by
        have h1 := hmin i k _ r
        have h2 := hmin j l _ r.symm
        exact congrArg PNat.val (le_antisymm h1 h2)
      have hk := k.2
      have hl := l.2
      have no : ∀ i j : ℕ, i < j → (t S (i + 1) + 1) / 2 ≤ t S j := by
        intro i j h
        have := hmono.monotone (show i + 1 ≤ j by omega)
        have := hmono (show i < i + 1 by omega)
        omega
      have hij : i = j := by
        rcases lt_trichotomy i j with h | h | h
        · have := no i j h; omega
        · exact h
        · have := no j i h; omega
      subst hij
      have : k = l := Fin.ext (by omega)
      rw [this]
    · intro C
      -- the least vertex of `C`
      obtain ⟨r, hrC, hleast⟩ : ∃ r ∈ C.supp, ∀ m ∈ C.supp, r ≤ m :=
        ⟨_, Function.argminOn_mem id C.supp C.nonempty_supp,
          fun m hm => Function.argminOn_le id C.supp hm⟩
      have hrC' : G.connectedComponentMk r = C := hrC
      have hrmin : IsComponentMin S r := fun m hm =>
        hleast m ((ConnectedComponent.sound hm).symm.trans hrC')
      obtain ⟨i, h1, h2⟩ := (isComponentMin_iff_intervals hS r).mp hrmin
      refine ⟨⟨i, ⟨(r : ℕ) - t S i - 1, by omega⟩⟩, ?_⟩
      have e : (⟨_, pos i ⟨(r : ℕ) - t S i - 1, by omega⟩⟩ : ℕ+) = r :=
        PNat.coe_injective (by change t S i + 1 + ((r : ℕ) - t S i - 1) = r; omega)
      change G.connectedComponentMk _ = C
      rw [e, hrC']
  rw [← ENNReal.tsum_one, ← (Equiv.ofBijective f hf).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun i => ?_
  rw [ENNReal.tsum_one]
  simp

/-! ## Remarks on the statement of the question -/

/-- The sums `1` and `2` impose no condition. -/
theorem avoids_union_one_two (S : Set ℕ+) (c : ℕ+ → Bool) :
    Avoids (S ∪ {1, 2}) c ↔ Avoids S c := by
  constructor
  · exact fun h x y hxy hs => h x y hxy (Or.inl hs)
  · intro h x y hxy hs
    rcases hs with hs | hs
    · exact h x y hxy hs
    · exfalso
      have hne : (x : ℕ) ≠ y := fun q => hxy (PNat.coe_injective q)
      have := x.pos
      have := y.pos
      rcases hs with e | e
      · have : (x : ℕ) + y = 1 := by rw [← PNat.add_coe, e]; rfl
        omega
      · rw [Set.mem_singleton_iff] at e
        have : (x : ℕ) + y = 2 := by rw [← PNat.add_coe, e]; rfl
        omega

/-- `Len S` is the intersection of all sets containing `0`, `1`, the `s - 1`, and closed
under the reflection rule. -/
theorem len_iff_mem_all_closed (S : Set ℕ+) (n : ℕ) :
    Len S n ↔ ∀ T : Set ℕ, 0 ∈ T → 1 ∈ T →
      (∀ s : ℕ+, s ∈ S → (s : ℕ) - 1 ∈ T) →
      (∀ a b : ℕ, a ∈ T → b ∈ T → a < b → b < 2 * a → 2 * a - b ∈ T) → n ∈ T := by
  constructor
  · intro h T h0 h1 hs hr
    induction h with
    | zero => exact h0
    | one => exact h1
    | sub s h => exact hs s h
    | refl a b _ _ hab hb iha ihb => exact hr a b iha ihb hab hb
  · intro h
    exact h {n | Len S n} Len.zero Len.one Len.sub Len.refl

/-- The same closure performed on sums: start from `S ∪ {1, 2}` and insert `2u - v`
whenever `u < v < 2u`. -/
inductive Sums (S : Set ℕ+) : ℕ → Prop
  | one : Sums S 1
  | two : Sums S 2
  | mem (s : ℕ+) : s ∈ S → Sums S s
  | refl (u v : ℕ) : Sums S u → Sums S v → u < v → v < 2 * u → Sums S (2 * u - v)

/-- The closure on sums is `T + 1`. -/
theorem sums_iff (S : Set ℕ+) (n : ℕ) : Sums S n ↔ 1 ≤ n ∧ Len S (n - 1) := by
  constructor
  · intro h
    induction h with
    | one => exact ⟨le_rfl, Len.zero⟩
    | two => exact ⟨by omega, Len.one⟩
    | mem s hs => exact ⟨s.pos, Len.sub s hs⟩
    | refl u v _ _ huv hv ihu ihv =>
      refine ⟨by omega, ?_⟩
      by_cases h : v = 2 * u - 1
      · rw [show 2 * u - v - 1 = 0 by omega]; exact Len.zero
      · rw [show 2 * u - v - 1 = 2 * (u - 1) - (v - 1) by omega]
        exact Len.refl _ _ ihu.2 ihv.2 (by omega) (by omega)
  · rintro ⟨hn, h⟩
    have key : ∀ m, Len S m → Sums S (m + 1) := by
      intro m hm
      induction hm with
      | zero => exact Sums.one
      | one => exact Sums.two
      | sub s hs =>
        have := s.pos
        rw [show (s : ℕ) - 1 + 1 = s by omega]; exact Sums.mem s hs
      | refl a b _ _ hab hb iha ihb =>
        rw [show 2 * a - b + 1 = 2 * (a + 1) - (b + 1) by omega]
        exact Sums.refl _ _ iha ihb (by omega) (by omega)
    have := key _ h
    rwa [show n - 1 + 1 = n by omega] at this

/-- The criterion on successive sums: every `u ≥ 2` in the closed list of sums is followed
by some `v` of the list with `u < v < 2u`. -/
theorem unique_iff_sum_gaps (S : Set ℕ+) (hS : SaturatedForSums S) :
    HasUniquePartition S ↔
      ∀ u : ℕ, 2 ≤ u → Sums S u → ∃ v : ℕ, Sums S v ∧ u < v ∧ v < 2 * u := by
  rw [unique_iff_length_gaps S hS]
  constructor
  · intro h u hu hsu
    obtain ⟨b, hb, h1, h2⟩ := h (u - 1) (by omega) ((sums_iff S u).mp hsu).2
    exact ⟨b + 1, (sums_iff S _).mpr ⟨by omega, hb⟩, by omega, by omega⟩
  · intro h a ha hLa
    obtain ⟨v, hv, h1, h2⟩ := h (a + 1) (by omega)
      ((sums_iff S _).mpr ⟨by omega, hLa⟩)
    exact ⟨v - 1, ((sums_iff S v).mp hv).2, by omega, by omega⟩

/-- Theorem 1 on the increasing enumeration of the closed lengths. -/
theorem unique_iff_enumeration_gaps (S : Set ℕ+) (hS : SaturatedForSums S) :
    HasUniquePartition S ↔ ∀ i, 1 ≤ i → t S (i + 1) ≤ 2 * t S i := by
  classical
  have hinf := hS.infinite
  have hmono := t_strictMono hinf
  rw [unique_iff_length_gaps S hS]
  constructor
  · intro h i hi
    have h1 : 1 ≤ t S i := t_one S ▸ hmono.monotone hi
    obtain ⟨b, hb, hab, hb2⟩ := h _ h1 (len_t hinf i)
    have hk : t S (Nat.count (Len S) b) = b := Nat.nth_count hb
    have : i < Nat.count (Len S) b := hmono.lt_iff_lt.mp (by omega)
    have := hmono.monotone (show i + 1 ≤ Nat.count (Len S) b by omega)
    omega
  · intro h a ha hLa
    have hk : t S (Nat.count (Len S) a) = a := Nat.nth_count hLa
    have hi : 1 ≤ Nat.count (Len S) a := by
      refine Nat.pos_of_ne_zero fun e => ?_
      rw [e, t_zero] at hk
      omega
    have h1 := h _ hi
    have h2 := hmono (Nat.lt_succ_self (Nat.count (Len S) a))
    rw [Nat.succ_eq_add_one] at h2
    exact ⟨_, len_t hinf (Nat.count (Len S) a + 1), by omega, by omega⟩

/-! ## The example `{1, 2, 6, 7, 13, 19, 25, …}` -/

/-- The set `{1, 2, 6} ∪ {6j + 1 : j ≥ 1}`. -/
def exampleSet : Set ℕ+ :=
  {s | (s : ℕ) = 1 ∨ (s : ℕ) = 2 ∨ (s : ℕ) = 6 ∨ (7 ≤ (s : ℕ) ∧ (s : ℕ) % 6 = 1)}

/-- The colouring repeating `000111` from position `1`. -/
def exampleColoring (n : ℕ+) : Bool := decide (3 ≤ ((n : ℕ) - 1) % 6)

theorem avoids_exampleColoring : Avoids exampleSet exampleColoring := by
  intro x y hxy hs
  have hne : (x : ℕ) ≠ y := fun q => hxy (PNat.coe_injective q)
  have := x.pos
  have := y.pos
  simp only [exampleSet, Set.mem_ofPred_eq, PNat.add_coe] at hs
  simp only [exampleColoring, ne_eq, decide_eq_decide]
  omega

theorem len_exampleSet_unbounded (a : ℕ) : Len exampleSet (6 * (a + 1)) := by
  have := Len.sub (S := exampleSet) ⟨6 * (a + 1) + 1, by omega⟩
    (Or.inr (Or.inr (Or.inr ⟨by change 7 ≤ 6 * (a + 1) + 1; omega,
      by change (6 * (a + 1) + 1) % 6 = 1; omega⟩)))
  exact this

theorem hasUniquePartition_exampleSet : HasUniquePartition exampleSet := by
  refine (unique_iff_length_gaps_of_avoidable ⟨_, avoids_exampleColoring⟩).mpr ?_
  have l6 : Len exampleSet 6 := len_exampleSet_unbounded 0
  have l5 : Len exampleSet 5 :=
    Len.sub (S := exampleSet) 6 (Or.inr (Or.inr (Or.inl rfl)))
  have l4 : Len exampleSet 4 := Len.refl 5 6 l5 l6 (by omega) (by omega)
  have l3 : Len exampleSet 3 := Len.refl 4 5 l4 l5 (by omega) (by omega)
  have l2 : Len exampleSet 2 := Len.refl 3 4 l3 l4 (by omega) (by omega)
  have large : ∀ n, Len exampleSet n → 7 ≤ n → n % 6 = 0 := by
    have H : ∀ n, Len exampleSet n → n ≤ 6 ∨ n % 6 = 0 := by
      intro n hn
      induction hn with
      | zero => omega
      | one => omega
      | sub s hs =>
        simp only [exampleSet, Set.mem_ofPred_eq] at hs
        omega
      | refl a b _ _ hab hb iha ihb => omega
    intro n hn h7
    have := H n hn
    omega
  intro a ha _
  by_cases h6 : a < 6
  · rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, l2, by omega, by omega⟩
    · exact ⟨3, l3, by omega, by omega⟩
    · exact ⟨4, l4, by omega, by omega⟩
    · exact ⟨5, l5, by omega, by omega⟩
    · exact ⟨6, l6, by omega, by omega⟩
  · exact ⟨_, len_exampleSet_unbounded (a / 6), by omega, by omega⟩

theorem saturated_exampleSet : SaturatedForSums exampleSet := by
  refine ⟨⟨_, avoids_exampleColoring⟩, fun m hm hmS ⟨d, hd⟩ => ?_⟩
  have hd' : Avoids exampleSet d := fun x y hxy hs => hd x y hxy (Set.mem_insert_of_mem _ hs)
  obtain ⟨c, _, huniq⟩ := hasUniquePartition_exampleSet
  -- `d` is the periodic colouring or its complement
  have same : ∀ x y : ℕ+, exampleColoring x = exampleColoring y → d x = d y := by
    intro x y h
    rcases huniq _ avoids_exampleColoring with e | e <;>
      rcases huniq d hd' with f | f <;> rw [e] at h <;> rw [f]
    · exact h
    · exact congrArg Bool.not h
    · exact Bool.not_inj h
    · exact h
  have hm' : 2 < (m : ℕ) := by
    rw [← PNat.coe_lt_coe] at hm
    exact hm
  simp only [exampleSet, Set.mem_ofPred_eq] at hmS
  -- write `m` as a sum of two distinct positions of the first colour
  obtain ⟨u, v, hu, hv, huv, hne, cu, cv⟩ : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u + v = m ∧
      u ≠ v ∧ (u - 1) % 6 < 3 ∧ (v - 1) % 6 < 3 := by
    by_cases h5 : (m : ℕ) ≤ 5
    · by_cases h3 : (m : ℕ) = 3
      · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega, by omega⟩
      by_cases h4 : (m : ℕ) = 4
      · exact ⟨1, 3, by omega, by omega, by omega, by omega, by omega, by omega⟩
      exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have : (m : ℕ) % 6 = 0 ∨ (m : ℕ) % 6 = 2 ∨ (m : ℕ) % 6 = 3 ∨ (m : ℕ) % 6 = 4 ∨
          (m : ℕ) % 6 = 5 := by omega
      rcases this with h | h | h | h | h
      · exact ⟨3, (m : ℕ) - 3, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨1, (m : ℕ) - 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨1, (m : ℕ) - 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨1, (m : ℕ) - 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨2, (m : ℕ) - 2, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p : ℕ+, (p : ℕ) = u := ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ+, (q : ℕ) = v := ⟨⟨v, hv⟩, rfl⟩
  have hsum : p + q = m := PNat.coe_injective (by rw [PNat.add_coe]; exact huv)
  refine hd p q (fun e => hne (congrArg _ e)) (hsum ▸ Set.mem_insert _ _) (same _ _ ?_)
  change decide (3 ≤ ((p : ℕ) - 1) % 6) = decide (3 ≤ ((q : ℕ) - 1) % 6)
  rw [decide_eq_false (by omega), decide_eq_false (by omega)]

/-- "Equivalently, `S ∪ {1,2}` is maximal among avoidable sets." -/
theorem saturated_iff_maximal (S : Set ℕ+) :
    SaturatedForSums S ↔ Maximal Avoidable (S ∪ {1, 2}) := by
  have key : ∀ T : Set ℕ+, Avoidable (T ∪ {1, 2}) ↔ Avoidable T :=
    fun T => exists_congr fun c => avoids_union_one_two T c
  have mono : ∀ {A B : Set ℕ+}, A ⊆ B → Avoidable B → Avoidable A :=
    fun h ⟨c, hc⟩ => ⟨c, fun x y hxy hs => hc x y hxy (h hs)⟩
  have small : ∀ m : ℕ+, ¬ 2 < m → m = 1 ∨ m = 2 := by
    intro m hm
    have := m.pos
    have h2 : (m : ℕ) ≤ 2 := by
      by_contra h
      exact hm (show ((2 : ℕ+) : ℕ) < (m : ℕ) by change 2 < (m : ℕ); omega)
    rcases (by omega : (m : ℕ) = 1 ∨ (m : ℕ) = 2) with h | h
    · exact Or.inl (PNat.coe_injective h)
    · exact Or.inr (PNat.coe_injective h)
  constructor
  · rintro ⟨hS, hsat⟩
    refine ⟨(key S).mpr hS, fun T hT hsub m hmT => ?_⟩
    by_contra hm
    have hm2 : 2 < m := by
      by_contra h
      exact hm (Or.inr (small m h))
    refine hsat m hm2 (fun h => hm (Or.inl h)) (mono ?_ hT)
    exact Set.insert_subset hmT (Set.subset_union_left.trans hsub)
  · rintro ⟨hS, hmax⟩
    refine ⟨(key S).mp hS, fun m hm hmS h => ?_⟩
    have hsub : S ∪ {1, 2} ⊆ insert m S ∪ {1, 2} :=
      Set.union_subset_union_left _ (Set.subset_insert _ _)
    have := hmax ((key _).mpr h) hsub (Or.inl (Set.mem_insert m S))
    rcases this with h | h | h
    · exact hmS h
    · subst h; exact absurd hm (by decide)
    · rw [Set.mem_singleton_iff] at h; subst h; exact lt_irrefl _ hm

/-- "No new length exceeds the original maximum." -/
theorem len_le_of_bound {S : Set ℕ+} {M a : ℕ} (hM : 1 ≤ M) (hS : ∀ s ∈ S, (s : ℕ) - 1 ≤ M)
    (h : Len S a) : a ≤ M := by
  induction h with
  | zero => exact Nat.zero_le _
  | one => exact hM
  | sub s hs => exact hS s hs
  | refl a b _ _ _ _ _ _ => omega

theorem Prof.mono {S T : Set ℕ+} (hST : S ⊆ T) {a : ℕ} {f : ℕ → Bool} (h : Prof S a f) :
    Prof T a f := by
  induction h with
  | base a ha =>
    exact Prof.base a (ha.imp_right (Or.imp_right fun ⟨s, hs, e⟩ => ⟨s, hST hs, e⟩))
  | refl a b f g _ _ hab hb iha ihb => exact Prof.refl a b f g iha ihb hab hb

theorem Prof.finite_support {S : Set ℕ+} {a : ℕ} {f : ℕ → Bool} (h : Prof S a f) :
    ∃ F : Finset ℕ+, ↑F ⊆ S ∧ Prof (↑F) a f := by
  classical
  induction h with
  | base a ha =>
    rcases ha with h | h | ⟨s, hs, e⟩
    · exact ⟨∅, by simp, Prof.base a (Or.inl h)⟩
    · exact ⟨∅, by simp, Prof.base a (Or.inr (Or.inl h))⟩
    · exact ⟨{s}, by simpa using hs, Prof.base a (Or.inr (Or.inr ⟨s, by simp, e⟩))⟩
  | refl a b f g _ _ hab hb iha ihb =>
    obtain ⟨F, hF, hf⟩ := iha
    obtain ⟨G, hG, hg⟩ := ihb
    refine ⟨F ∪ G, by rw [Finset.coe_union]; exact Set.union_subset hF hG, ?_⟩
    exact Prof.refl a b f g (hf.mono (by simp)) (hg.mono (by simp)) hab hb

/-- "Each conflict uses only finitely many original sums." -/
theorem Conflict.finite_support {S : Set ℕ+} (h : Conflict S) :
    ∃ F : Finset ℕ+, ↑F ⊆ S ∧ Conflict (↑F) := by
  classical
  obtain ⟨a, f, g, hf, hg, i, hi⟩ := h
  obtain ⟨F, hF, hf'⟩ := hf.finite_support
  obtain ⟨G, hG, hg'⟩ := hg.finite_support
  refine ⟨F ∪ G, by rw [Finset.coe_union]; exact Set.union_subset hF hG, ?_⟩
  exact ⟨a, f, g, hf'.mono (by simp), hg'.mono (by simp), i, hi⟩


/-- Enumeration form for every infinite avoidable set. -/
theorem unique_iff_enumeration_gaps_of_infinite {S : Set ℕ+} (hS : Avoidable S) (hinf : S.Infinite) :
    HasUniquePartition S ↔ ∀ i, 1 ≤ i → t S (i + 1) ≤ 2 * t S i := by
  classical
  have hmono := t_strictMono hinf
  rw [unique_iff_length_gaps_of_avoidable hS]
  constructor
  · intro h i hi
    have h1 : 1 ≤ t S i := t_one S ▸ hmono.monotone hi
    obtain ⟨b, hb, hab, hb2⟩ := h _ h1 (len_t hinf i)
    have hk : t S (Nat.count (Len S) b) = b := Nat.nth_count hb
    have : i < Nat.count (Len S) b := hmono.lt_iff_lt.mp (by omega)
    have := hmono.monotone (show i + 1 ≤ Nat.count (Len S) b by omega)
    omega
  · intro h a ha hLa
    have hk : t S (Nat.count (Len S) a) = a := Nat.nth_count hLa
    have hi : 1 ≤ Nat.count (Len S) a := by
      refine Nat.pos_of_ne_zero fun e => ?_
      rw [e, t_zero] at hk
      omega
    have h1 := h _ hi
    have h2 := hmono (Nat.lt_succ_self (Nat.count (Len S) a))
    rw [Nat.succ_eq_add_one] at h2
    exact ⟨_, len_t hinf (Nat.count (Len S) a + 1), by omega, by omega⟩

end AlladiErdosHoggattPartitions
