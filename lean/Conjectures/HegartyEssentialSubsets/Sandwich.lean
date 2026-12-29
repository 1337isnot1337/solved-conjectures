import Conjectures.HegartyEssentialSubsets.Crowded
import Conjectures.HegartyEssentialSubsets.LowerMain

/-!
# Reduction of `E(h,k)` to a prime budget problem

Combining the two finite cores of `proof.md`: with `S(h,k)` the largest number of
distinct primes `q > k` whose minimum diameters `D_k(q)` add up to at most `h - 1`
(`primeBudget`), every basis of order at most `h` has at most
`S(h,k) + k + K h^((2k-1)/(2k+1))` essential sets of size at most `k`, and some basis of
exact order `h` has `S(h,k)` essential sets of size exactly `k` (`essential_sandwich`).
The asymptotics of `S(h,k)` (the diameter estimate and the prime number theorem) are not
formalized.
-/

namespace HegartyEssentialSubsets

/-- `S(h,k)`: the largest `s` such that some `s` distinct primes `q > k` satisfy
`∑ D_k(q) ≤ h - 1`. -/
noncomputable def primeBudget (h k : ℕ) : ℕ :=
  sSup {s | ∃ q : Fin s → ℕ, Function.Injective q ∧ (∀ i, (q i).Prime ∧ k < q i) ∧
    ∑ i, minDiam k (q i) ≤ h - 1}

theorem one_le_minDiam {k q : ℕ} (hk : 1 ≤ k) (hkq : k < q) : 1 ≤ minDiam k q := by
  obtain ⟨S, -, -, hcov, -⟩ := exists_optimal_set hk hkq
  by_contra h0
  push Not at h0
  have h0' : minDiam k q = 0 := by omega
  obtain ⟨m, hm, -, hsum⟩ := hcov 1
  rw [h0'] at hm
  rw [Multiset.card_eq_zero.1 (Nat.le_zero.1 hm), Multiset.sum_zero] at hsum
  have := (ZMod.natCast_eq_zero_iff 1 q).1 (by simpa using hsum.symm)
  have := Nat.le_of_dvd one_pos this
  omega

theorem primeBudget_set_bdd (h k : ℕ) (hk : 1 ≤ k) :
    BddAbove {s | ∃ q : Fin s → ℕ, Function.Injective q ∧ (∀ i, (q i).Prime ∧ k < q i) ∧
      ∑ i, minDiam k (q i) ≤ h - 1} := by
  refine ⟨h - 1, fun s ⟨q, _, hq, hsum⟩ => ?_⟩
  have : ∑ _i : Fin s, 1 ≤ ∑ i, minDiam k (q i) :=
    Finset.sum_le_sum (fun i _ => one_le_minDiam hk (hq i).2)
  simp at this
  omega

theorem primeBudget_spec (h k : ℕ) (hk : 1 ≤ k) :
    ∃ q : Fin (primeBudget h k) → ℕ, Function.Injective q ∧ (∀ i, (q i).Prime ∧ k < q i) ∧
      ∑ i, minDiam k (q i) ≤ h - 1 :=
  Nat.sSup_mem (s := {s | ∃ q : Fin s → ℕ, Function.Injective q ∧
      (∀ i, (q i).Prime ∧ k < q i) ∧ ∑ i, minDiam k (q i) ≤ h - 1})
    ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
    (primeBudget_set_bdd h k hk)

/-- A finite family of distinct primes `q > k` with `∑ D_k(q) ≤ h - 1` has at most
`S(h,k)` members. -/
theorem card_le_primeBudget {h k : ℕ} (hk : 1 ≤ k) (R : Finset (Finset ℕ))
    (q : Finset ℕ → ℕ) (hq : ∀ Y ∈ R, (q Y).Prime ∧ k < q Y) (hinj : Set.InjOn q R)
    (hsum : ∑ Y ∈ R, minDiam k (q Y) ≤ h - 1) : R.card ≤ primeBudget h k := by
  classical
  let e := R.equivFin
  refine le_csSup (primeBudget_set_bdd h k hk)
    ⟨fun i => q (e.symm i), fun i j hij => e.symm.injective (Subtype.ext (hinj
      (e.symm i).2 (e.symm j).2 hij)), fun i => hq _ (e.symm i).2, ?_⟩
  calc ∑ i, minDiam k (q (e.symm i)) = ∑ Y : R, minDiam k (q Y) :=
        Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    _ = ∑ Y ∈ R, minDiam k (q Y) := Finset.sum_coe_sort R (fun Y => minDiam k (q Y))
    _ ≤ h - 1 := hsum

/-- **Sandwich** (`proof.md`).  Fix `k ≥ 2`.  There is `K` such that for every `h ≥ 1`:
some set of positive integers of exact order `h` has `S(h,k)` distinct essential sets of
size exactly `k`; and for every `A` with `h A` cofinite, every finite family of essential
sets of size at most `k` has at most `S(h,k) + k + K h^((2k-1)/(2k+1))` members. -/
theorem essential_sandwich {k : ℕ} (hk : 2 ≤ k) : ∃ K : ℝ, 0 < K ∧ ∀ h : ℕ, 1 ≤ h →
    (∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ HasExactOrder A h ∧
      ∃ F : Finset (Finset ℕ), F.card = primeBudget h k ∧
        ∀ Y ∈ F, IsEssential A Y ∧ Y.card = k) ∧
    ∀ A : Set ℕ, OrderAtMost A h → ∀ F : Finset (Finset ℕ),
      (∀ Y ∈ F, IsEssential A Y ∧ Y.card ≤ k) →
      (F.card : ℝ) ≤ primeBudget h k + k + K * (h : ℝ) ^ ((2 * k - 1 : ℝ) / (2 * k + 1)) := by
  obtain ⟨K, hK, hbound⟩ := essential_family_bound_power hk
  refine ⟨K, hK, fun h hh => ⟨?_, fun A hA F hF => ?_⟩⟩
  · obtain ⟨q, hinj, hq, hsum⟩ := primeBudget_spec h k (by omega)
    exact lower_construction (by omega) hh q hq hinj hsum
  · obtain ⟨R, q, hcard, -, -, hq, hinj, hsum⟩ := hbound A h hA F hF
    have := card_le_primeBudget (by omega) R q hq hinj hsum
    have : (R.card : ℝ) ≤ primeBudget h k := by exact_mod_cast this
    linarith

/-- The essential sets of size exactly `k` of `A`. -/
def essentialSets (A : Set ℕ) (k : ℕ) : Set (Finset ℕ) := {Y | IsEssential A Y ∧ Y.card = k}

/-- `E(h,k)`: the largest number of essential sets of size exactly `k` of a set of positive
integers of exact order `h` (an integer basis of order `h`). -/
noncomputable def E (h k : ℕ) : ℕ :=
  sSup {n | ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ HasExactOrder A h ∧ (essentialSets A k).ncard = n}

/-- **`E(h,k)` is pinned between the prime budget and the prime budget plus a lower-order
term** (`proof.md`).  For fixed `k ≥ 2` there is `K` such that for every `h ≥ 1`, every
basis of order at most `h` has only finitely many essential sets of size `k`, and
`S(h,k) ≤ E(h,k) ≤ S(h,k) + k + K h^((2k-1)/(2k+1))`. -/
theorem E_bounds {k : ℕ} (hk : 2 ≤ k) : ∃ K : ℝ, 0 < K ∧ ∀ h : ℕ, 1 ≤ h →
    (∀ A : Set ℕ, OrderAtMost A h → (essentialSets A k).Finite) ∧
    primeBudget h k ≤ E h k ∧
    (E h k : ℝ) ≤ primeBudget h k + k + K * (h : ℝ) ^ ((2 * k - 1 : ℝ) / (2 * k + 1)) := by
  classical
  obtain ⟨K, hK, hsand⟩ := essential_sandwich hk
  refine ⟨K, hK, fun h hh => ?_⟩
  obtain ⟨⟨A₀, hA₀pos, hA₀, F₀, hF₀c, hF₀⟩, hup⟩ := hsand h hh
  set B : ℝ := primeBudget h k + k + K * (h : ℝ) ^ ((2 * k - 1 : ℝ) / (2 * k + 1))
  have hB0 : 0 ≤ B := by positivity
  have hfin : ∀ A : Set ℕ, OrderAtMost A h → (essentialSets A k).Finite := by
    intro A hA
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊B⌋₊ + 1)
    have := hup A hA t (fun Y hY => ⟨(ht hY).1, (ht hY).2.le⟩)
    rw [htc] at this
    push_cast at this
    linarith [Nat.lt_floor_add_one B]
  have hle : ∀ A : Set ℕ, OrderAtMost A h → (essentialSets A k).ncard ≤ ⌊B⌋₊ := by
    intro A hA
    have hf := hfin A hA
    rw [Set.ncard_eq_toFinset_card _ hf]
    apply Nat.le_floor
    exact hup A hA hf.toFinset (fun Y hY => by
      have := (Set.Finite.mem_toFinset hf).1 hY
      exact ⟨this.1, this.2.le⟩)
  have hbdd : BddAbove {n | ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ HasExactOrder A h ∧
      (essentialSets A k).ncard = n} := by
    refine ⟨⌊B⌋₊, fun n ⟨A, _, hA, hn⟩ => hn ▸ hle A hA.1⟩
  refine ⟨hfin, ?_, ?_⟩
  · have h1 : primeBudget h k ≤ (essentialSets A₀ k).ncard := by
      rw [← hF₀c, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun Y hY => hF₀ Y hY) (hfin A₀ hA₀.1)
    exact h1.trans (le_csSup hbdd ⟨A₀, hA₀pos, hA₀, rfl⟩)
  · have h2 : E h k ≤ ⌊B⌋₊ :=
      csSup_le ⟨_, A₀, hA₀pos, hA₀, rfl⟩ (fun n ⟨A, _, hA, hn⟩ => hn ▸ hle A hA.1)
    calc (E h k : ℝ) ≤ ⌊B⌋₊ := by exact_mod_cast h2
      _ ≤ B := Nat.floor_le hB0

end HegartyEssentialSubsets
