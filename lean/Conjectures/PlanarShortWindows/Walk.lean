import Conjectures.PlanarShortWindows.LocalTime
import Conjectures.PlanarShortWindows.Range

/-! # The counts for a single walk

The quantities of the theorem are defined for one walk, and their joint law is identified with that of
the quantities for two independent walks. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- The set of sites `{S_i, …, S_j}`. -/
def sites (i j : ℕ) (ω : Steps) : Finset Site := (Finset.Icc i j).image (pos ω)

/-- The number `R = |S[n, n+m]|` of sites in the window. -/
def R (n m : ℕ) (ω : Steps) : ℕ := (sites n (n + m) ω).card

/-- The number `F = |S[n+1, n+m] \ S[0, n]|` of new sites in the window. -/
def F (n m : ℕ) (ω : Steps) : ℕ := (sites (n + 1) (n + m) ω \ sites 0 n ω).card

/-- The number `ℓ_n` of visits to `S_n` at the times `0, …, n`. -/
def loc (n : ℕ) (ω : Steps) : ℕ := ((Finset.range (n + 1)).filter fun i => pos ω i = pos ω n).card

/-- The normalised local time `E_n = π ℓ_n / log n`. -/
noncomputable def En' (n : ℕ) (ω : Steps) : ℝ := π * loc n ω / Real.log n

lemma mem_sites {i j : ℕ} {ω : Steps} {y : Site} : y ∈ sites i j ω ↔ ∃ k, i ≤ k ∧ k ≤ j ∧ pos ω k = y := by
  simp [sites, and_assoc]

lemma R_eq (n m : ℕ) (ω : Steps) : R n m ω = (rng m (shift n ω)).card := by
  have : sites n (n + m) ω = (rng m (shift n ω)).image (pos ω n + ·) := by
    ext y
    simp only [mem_sites, Finset.mem_image, mem_rng]
    constructor
    · rintro ⟨k, h1, h2, rfl⟩
      exact ⟨_, ⟨k - n, by omega, rfl⟩, by rw [← pos_shift, Nat.add_sub_cancel' h1]⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨n + j, by omega, by omega, pos_shift ω n j⟩
  rw [R, this, Finset.card_image_of_injective _ (add_right_injective _)]

lemma F_eq (n m : ℕ) (ω : Steps) : F n m ω = (unv (rng m (shift n ω)) n (rev n ω)).card := by
  have : sites (n + 1) (n + m) ω \ sites 0 n ω =
      (unv (rng m (shift n ω)) n (rev n ω)).image (pos ω n + ·) := by
    ext y
    simp only [Finset.mem_sdiff, mem_sites, Finset.mem_image, unv, Finset.mem_filter, mem_rng, Nat.zero_le,
      true_and]
    constructor
    · rintro ⟨⟨k, h1, h2, rfl⟩, h3⟩
      refine ⟨_, ⟨⟨k - n, by omega, rfl⟩, fun j hj h4 => h3 ⟨n - j, by omega, ?_⟩⟩,
        by rw [← pos_shift, Nat.add_sub_cancel' (by omega)]⟩
      rw [pos_rev hj, sub_eq_iff_eq_add', ← pos_shift, Nat.add_sub_cancel' (by omega)] at h4
      exact h4
    · rintro ⟨_, ⟨⟨j, hj, rfl⟩, h3⟩, rfl⟩
      have h5 : j ≠ 0 := fun h => h3 0 (Nat.zero_le _) (by rw [h, pos_zero, pos_zero])
      refine ⟨⟨n + j, by omega, by omega, pos_shift ω n j⟩, ?_⟩
      rintro ⟨k, hk, h6⟩
      refine h3 (n - k) (by omega) ?_
      rw [pos_rev (by omega), Nat.sub_sub_self hk, h6]; abel
  rw [F, this, Finset.card_image_of_injective _ (add_right_injective _)]

lemma loc_eq (n : ℕ) (ω : Steps) : loc n ω = ell n (rev n ω) := by
  unfold loc ell
  refine Finset.card_bij' (fun i _ => n - i) (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨by omega, ?_⟩
    rw [pos_rev (by omega), Nat.sub_sub_self (by omega), hi.2, sub_self]
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨by omega, ?_⟩
    rw [pos_rev (by omega), sub_eq_zero] at hi; exact hi.2
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi; exact Nat.sub_sub_self (by omega)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi; exact Nat.sub_sub_self (by omega)

lemma dep_sites (i j : ℕ) : Dep j (sites i j) := by
  intro ω ω' h
  exact Finset.image_congr fun k hk => (dep_pos k).mono (Finset.mem_Icc.1 hk).2 ω ω' h

lemma dep_R (n m : ℕ) : Dep (n + m) (R n m) := (dep_sites n (n + m)).comp _
lemma dep_F (n m : ℕ) : Dep (n + m) (F n m) := fun ω ω' h => by
  unfold F; rw [dep_sites _ _ ω ω' h, ((dep_sites 0 n).mono (Nat.le_add_right n m)) ω ω' h]
lemma dep_loc (n : ℕ) : Dep n (loc n) := fun ω ω' h => by
  unfold loc
  refine congrArg _ (Finset.filter_congr fun i hi => ?_)
  rw [show pos ω i = pos ω' i from (dep_pos i).mono (by rw [Finset.mem_range] at hi; omega) ω ω' h,
    show pos ω n = pos ω' n from dep_pos n ω ω' h]

lemma measurable_En' (n : ℕ) : Measurable (En' n) := ((dep_loc n).comp fun k : ℕ => π * k / Real.log n).measurable

/-- The joint law for one walk is that for two independent walks. -/
lemma one_walk (n m : ℕ) (Q : ℕ → ℕ → ℕ → Prop) : Pr {ω | Q (R n m ω) (F n m ω) (loc n ω)} =
    PP {p | Q (rng m p.1).card (unv (rng m p.1) n p.2).card (ell n p.2)} := by
  have := transfer n m (Q := fun V ω => Q V.card (unv V n ω).card (ell n ω)) fun V ω ω' h => by
    beta_reduce; rw [dep_unv V n ω ω' h, dep_ell n ω ω' h]
  rw [← this]; simp only [R_eq, F_eq, loc_eq]

/-- The same identity for laws of random variables. -/
lemma one_walk_map (n m : ℕ) {α : Type*} [MeasurableSpace α] (f : ℕ → ℕ → ℕ → α) :
    Measure.map (fun ω => f (R n m ω) (F n m ω) (loc n ω)) W =
      Measure.map (fun p : Steps × Steps => f (rng m p.1).card (unv (rng m p.1) n p.2).card (ell n p.2)) W2 := by
  have := transfer_map n m (f := fun V ω => f V.card (unv V n ω).card (ell n ω)) fun V ω ω' h => by
    beta_reduce; rw [dep_unv V n ω ω' h, dep_ell n ω ω' h]
  rw [← this]; simp only [R_eq, F_eq, loc_eq]

lemma PP_two {A B : Set (Steps × Steps)} {C : Set Steps}
    (h : ∀ p ∈ A, p ∈ B ∨ p.2 ∈ C) : PP A ≤ PP B + Pr C :=
  (PP_mono (D' := B ∪ {p | p.2 ∈ C}) h).trans ((PP_union _ _).trans (add_le_add_right (PP_snd_le _) _))

lemma PP_three {A B : Set (Steps × Steps)} {C D : Set Steps}
    (h : ∀ p ∈ A, p ∈ B ∨ p.2 ∈ C ∨ p.2 ∈ D) : PP A ≤ PP B + (Pr C + Pr D) :=
  (PP_mono (D' := B ∪ ({p | p.2 ∈ C} ∪ {p | p.2 ∈ D})) h).trans ((PP_union _ _).trans
    (add_le_add_right ((PP_union _ _).trans (add_le_add (PP_snd_le _) (PP_snd_le _))) _))

lemma Pr_loc (n : ℕ) (Q : ℕ → Prop) : Pr {ω | Q (loc n ω)} = Pr {ω | Q (ell n ω)} := by
  rw [one_walk n 0 fun _ _ k => Q k]
  exact PP_snd ((dep_ell n).comp Q).measurableSet

open Classical in
/-- The new sites of the window are discovered at the times `j` with `S_j ∉ S[0, j-1]`. -/
lemma F_times (n m : ℕ) (ω : Steps) :
    F n m ω = ((Finset.Ioc n (n + m)).filter fun j => New j ω).card := by
  symm
  refine Finset.card_bij (fun j _ => pos ω j) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Ioc] at hj
    rw [Finset.mem_sdiff, mem_sites, mem_sites]
    exact ⟨⟨j, hj.1.1, hj.1.2, rfl⟩, fun ⟨k, _, hk, h⟩ => hj.2 k (by omega) h⟩
  · intro i hi j hj h
    rw [Finset.mem_filter] at hi hj
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact (hj.2 i h1 h).elim
    · exact h1
    · exact (hi.2 j h1 h.symm).elim
  · intro y hy
    rw [Finset.mem_sdiff, mem_sites, mem_sites] at hy
    have hex : ∃ k, pos ω k = y := let ⟨k, _, _, h⟩ := hy.1; ⟨k, h⟩
    obtain ⟨k, h1, h2, h3⟩ := hy.1
    have h4 := Nat.find_spec hex
    refine ⟨Nat.find hex, ?_, h4⟩
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, (Nat.find_min' hex h3).trans h2⟩, fun j hj => by rw [h4]; exact Nat.find_min hex hj⟩
    by_contra h5
    exact hy.2 ⟨_, Nat.zero_le _, not_lt.1 h5, h4⟩

end PlanarShortWindows
