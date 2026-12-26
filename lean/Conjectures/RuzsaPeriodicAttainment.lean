import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Ruzsa's finite attainment problem for `x + y = k z`: bounded partial component

Residues modulo `m` are represented by `Finset.range m`. A set `A` is free when
the congruence `x + y ≡ k * z [MOD m]` has no solution with `x y z ∈ A`
(repetitions allowed). `rk k m` is the maximum size of a free subset and
`ratioSet k` is the set of densities `rk k m / m` over `m ≥ 2`; its supremum is `R_k`.

Proved here: the universal density bound `1/2`, attainment of `1/2` for odd `k`
(modulus 2), `rk 2 m = 0`, and the finite value `rk 4 5 = 2`. Not proved: the exact
values of `R_k` for other `k`, and the upper bound `R_4 = 2/5`.
-/

namespace RuzsaPeriodicAttainment

/-- `A` is a set of residues modulo `m` with no solution of `x + y ≡ k z`. -/
def Free (k m : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.range m ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ (x + y ≡ k * z [MOD m])

instance (k m : ℕ) (A : Finset ℕ) : Decidable (Free k m A) := by
  unfold Free; infer_instance

/-- Maximum size of a free set of residues modulo `m`. -/
def rk (k m : ℕ) : ℕ :=
  ((Finset.range m).powerset.filter (Free k m)).sup Finset.card

/-- The set of densities `r_k(m)/m` for `m ≥ 2`; `R_k` is its supremum. -/
def ratioSet (k : ℕ) : Set ℚ := {q | ∃ m : ℕ, 2 ≤ m ∧ q = (rk k m : ℚ) / m}

lemma card_le_rk {k m : ℕ} {A : Finset ℕ} (h : Free k m A) : A.card ≤ rk k m :=
  Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h.1, h⟩)

lemma exists_free_card_eq (k m : ℕ) : ∃ A, Free k m A ∧ A.card = rk k m := by
  obtain ⟨A, hA, hc⟩ := Finset.exists_mem_eq_sup
    ((Finset.range m).powerset.filter (Free k m)) ⟨∅, by simp [Free]⟩ Finset.card
  exact ⟨A, (Finset.mem_filter.1 hA).2, hc.symm⟩

/-- Universal bound: a free set has at most half of the residues. -/
theorem free_density_le_half {k m : ℕ} {A : Finset ℕ} (h : Free k m A) :
    2 * A.card ≤ m := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le z) (Finset.mem_range.1 (h.1 hz))
  have : NeZero m := ⟨hm.ne'⟩
  let B : Finset (ZMod m) := A.image (Nat.cast : ℕ → ZMod m)
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod m) (A : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_range.1 (h.1 hx)
    have hy' := Finset.mem_range.1 (h.1 hy)
    have := (ZMod.natCast_eq_natCast_iff' x y m).1 hxy
    rwa [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at this
  have hBc : B.card = A.card := Finset.card_image_of_injOn hinj
  let c : ZMod m := (k : ZMod m) * (z : ZMod m)
  let C : Finset (ZMod m) := B.image (fun x => c - x)
  have hCc : C.card = B.card :=
    Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)
  have hdisj : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro u hu huC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨v, hv, hvu⟩ := Finset.mem_image.1 huC
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    apply h.2 x hx y hy z hz
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have : (x : ZMod m) + (y : ZMod m) = c := by
      have := hvu; simp only [c] at this ⊢; linear_combination -this
    simpa [c] using this
  have := Finset.card_union_of_disjoint hdisj
  have hle : (B ∪ C).card ≤ Fintype.card (ZMod m) := Finset.card_le_univ _
  rw [ZMod.card] at hle
  omega

theorem rk_le_half (k m : ℕ) : 2 * rk k m ≤ m := by
  obtain ⟨A, hA, hc⟩ := exists_free_card_eq k m
  rw [← hc]; exact free_density_le_half hA

/-- `R_k ≤ 1/2` for every `k`: every density is at most `1/2`. -/
theorem density_le_half (k : ℕ) : ∀ q ∈ ratioSet k, q ≤ 1 / 2 := by
  rintro q ⟨m, hm, rfl⟩
  have h := rk_le_half k m
  have hm' : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [div_le_div_iff₀ hm' (by norm_num)]
  exact_mod_cast (by omega : rk k m * 2 ≤ 1 * m)

/-- Odd `k`: the odd residue `{1}` modulo 2 is free. -/
lemma free_one_two {k : ℕ} (hk : Odd k) : Free k 2 {1} := by
  refine ⟨by simp, ?_⟩
  obtain ⟨j, rfl⟩ := hk
  intro x hx y hy z hz
  simp only [Finset.mem_singleton] at hx hy hz
  subst hx hy hz
  unfold Nat.ModEq
  omega

/-- For odd `k`, `r_k(2) = 1`. -/
theorem rk_two_of_odd {k : ℕ} (hk : Odd k) : rk k 2 = 1 := by
  have h1 : 1 ≤ rk k 2 := by simpa using card_le_rk (free_one_two hk)
  have h2 := rk_le_half k 2
  omega

/-- For odd `k`, the supremum `R_k = 1/2` is attained, at modulus 2. -/
theorem R_odd {k : ℕ} (hk : Odd k) : IsGreatest (ratioSet k) (1 / 2) := by
  refine ⟨⟨2, le_refl _, ?_⟩, density_le_half k⟩
  rw [rk_two_of_odd hk]; norm_num

/-- For `k = 2`, every nonempty set contains the solution `x = y = z`. -/
theorem rk_k_two (m : ℕ) : rk 2 m = 0 := by
  obtain ⟨A, hA, hc⟩ := exists_free_card_eq 2 m
  rw [← hc]
  rcases A.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  · exact absurd (Nat.ModEq.refl (z + z)) (by simpa [two_mul] using hA.2 z hz z hz z hz)

/-- For `k = 2`, `R_2 = 0` and it is attained at every modulus. -/
theorem R_two : IsGreatest (ratioSet 2) 0 := by
  refine ⟨⟨2, le_refl _, by simp [rk_k_two]⟩, ?_⟩
  rintro q ⟨m, -, rfl⟩
  simp [rk_k_two]

/-- Finite check for `k = 4`: `{1, 4}` is free modulo 5, and `r_4(5) = 2`. -/
theorem free_four_five : Free 4 5 {1, 4} := by decide

theorem rk_four_five : rk 4 5 = 2 := by decide

/-- Lower bound `R_4 ≥ 2/5` (the matching upper bound is not proved here). -/
theorem two_fifths_mem_ratioSet_four : (2 / 5 : ℚ) ∈ ratioSet 4 :=
  ⟨5, by norm_num, by rw [rk_four_five]; norm_num⟩

end RuzsaPeriodicAttainment
