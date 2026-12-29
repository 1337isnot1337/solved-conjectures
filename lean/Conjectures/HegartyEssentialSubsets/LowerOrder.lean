import Conjectures.HegartyEssentialSubsets.Lower
import Mathlib.Algebra.BigOperators.Associated

/-!
# Exact order and essential sets of the lower construction

The order of `basisSet` is at most `h` (`basisSet_orderAtMost`), it is not at most any
smaller `h'` (`basisSet_not_orderAtMost`), and the lifts of each coordinate form an
essential set (`lifts_essential`).
-/

namespace HegartyEssentialSubsets

open Multiset

section Construction

variable {J : Type*} [Fintype J] [DecidableEq J] {Q : J → ℕ}
variable (hQ : ∀ j, (Q j).Prime) (hinj : Function.Injective Q)
variable {T : (j : J) → Finset (ZMod (Q j))} (hT0 : ∀ j, (0 : ZMod (Q j)) ∉ T j)

omit [DecidableEq J] in
include hQ in
theorem prodQ_pos : 0 < ∏ j, Q j := Finset.prod_pos (fun j _ => (hQ j).pos)

theorem lifts_mem_basisSet {j : J} {a : ℕ} (ha : a ∈ lifts hQ hinj T j) :
    a ∈ basisSet hQ hinj T := Or.inr ⟨j, ha⟩

/-- A bound for all lifts. -/
noncomputable def liftBound : ℕ := Finset.univ.sup (fun j => (lifts hQ hinj T j).sup id)

theorem le_liftBound {j : J} {a : ℕ} (ha : a ∈ lifts hQ hinj T j) :
    a ≤ liftBound hQ hinj (T := T) :=
  le_trans (Finset.le_sup (f := id) ha)
    (Finset.le_sup (f := fun j => (lifts hQ hinj T j).sup id) (Finset.mem_univ j))

include hT0 in
theorem lifts_pairwiseDisjoint :
    (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint (lifts hQ hinj T) :=
  fun _ _ _ _ hne => lifts_disjoint hQ hinj hT0 hne

theorem basisSet_orderAtMost {e : J → ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hcov : ∀ j, CoversWithin (T j) (e j)) (hsum : ∑ j, e j ≤ h - 1) :
    OrderAtMost (basisSet hQ hinj T) h := by
  classical
  set P := ∏ j, Q j
  have hP := prodQ_pos hQ
  set M := liftBound hQ hinj (T := T)
  refine ⟨(h - 1) * M + h * P, fun n hn => ?_⟩
  choose m hmc hmT hms using fun j => hcov j (n : ZMod (Q j))
  set Lm : Multiset ℕ := (Finset.univ : Finset J).val.bind (fun j => (m j).map (lift hQ hinj j))
  have hLmc : card Lm ≤ h - 1 := by
    have : card Lm = ∑ j, card (m j) := by
      rw [Multiset.card_bind, Finset.sum_eq_multiset_sum]
      congr 1
      apply Multiset.map_congr rfl
      intro j _
      simp
    rw [this]
    exact (Finset.sum_le_sum (fun j _ => hmc j)).trans hsum
  have hLmL : ∀ a ∈ Lm, ∃ j, a ∈ lifts hQ hinj T j := by
    intro a ha
    obtain ⟨j, -, hj⟩ := Multiset.mem_bind.1 ha
    obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.1 hj
    exact ⟨j, Finset.mem_image_of_mem _ (hmT j τ hτ)⟩
  have hLms : Lm.sum ≤ (h - 1) * M := by
    have := Multiset.sum_le_card_nsmul Lm M (fun a ha => by
      obtain ⟨j, hj⟩ := hLmL a ha
      exact le_liftBound hQ hinj hj)
    rw [smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ hLmc)
  have hcast : ∀ j, ((Lm.sum : ℕ) : ZMod (Q j)) = n := by
    intro j
    rw [Nat.cast_multiset_sum, Multiset.map_bind, Multiset.sum_bind]
    rw [← Finset.sum_eq_multiset_sum]
    rw [Finset.sum_eq_single j]
    · rw [Multiset.map_map]
      have : ((Nat.cast : ℕ → ZMod (Q j)) ∘ lift hQ hinj j) = id := by
        funext τ; exact lift_cast_self hQ hinj j τ
      rw [this, Multiset.map_id, hms]
    · intro j' _ hj'
      rw [Multiset.map_map]
      apply Multiset.sum_eq_zero
      intro z hz
      obtain ⟨τ, -, rfl⟩ := Multiset.mem_map.1 hz
      exact lift_cast_other hQ hinj (Ne.symm hj') τ
    · intro h; exact absurd (Finset.mem_univ j) h
  have hle : Lm.sum ≤ n := by
    have : (h - 1) * M ≤ n := by
      have := Nat.mul_le_mul_right P hh
      omega
    exact hLms.trans this
  have hdvd : P ∣ n - Lm.sum := by
    apply prod_dvd_of_coprime_nat _ Q (pairwise_coprime_of_primes hQ hinj)
    intro j _
    exact (Nat.modEq_iff_dvd' hle).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 (hcast j))
  obtain ⟨w, hw⟩ := hdvd
  have hw' : h ≤ w := by
    by_contra hlt
    push Not at hlt
    have : P * w + P ≤ P * h := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
    have e1 : P * h = h * P := mul_comm _ _
    omega
  have hmul := isSumOf_multiples (u := h - card Lm) hP (by omega) (by omega : h - card Lm ≤ w)
  have hLm : IsSumOf (basisSet hQ hinj T) (card Lm) Lm.sum :=
    ⟨Lm, rfl, fun a ha => by
      obtain ⟨j, hj⟩ := hLmL a ha
      exact Or.inr ⟨j, hj⟩, rfl⟩
  have := hLm.add (hmul.mono (fun a ha => Or.inl ha))
  rw [← hw, Nat.add_sub_cancel' hle, Nat.add_sub_cancel' (by omega)] at this
  exact this


include hT0 in
theorem basisSet_not_orderAtMost {e : J → ℕ} {h : ℕ}
    (hfar : ∀ j, ∃ x : ZMod (Q j), ∀ m : Multiset (ZMod (Q j)), (∀ a ∈ m, a ∈ T j) →
      m.sum = x → e j ≤ card m)
    (hsum : h - 1 ≤ ∑ j, e j) {h' : ℕ} (hh' : h' < h) :
    ¬ OrderAtMost (basisSet hQ hinj T) h' := by
  classical
  rintro ⟨N, hN⟩
  choose x hx using hfar
  set P := ∏ j, Q j
  have hP : 0 < P := prodQ_pos hQ
  set M := liftBound hQ hinj (T := T)
  set c := Nat.chineseRemainderOfFinset (fun j => (x j).val) Q Finset.univ
    (fun j _ => (hQ j).ne_zero) (pairwise_coprime_of_primes hQ hinj)
  set n := (c : ℕ) + P * (N + h' * M + 1)
  have hnN : N + h' * M + 1 ≤ n := by
    have := Nat.le_mul_of_pos_left (N + h' * M + 1) hP
    omega
  obtain ⟨s, hs, hsA, hsum'⟩ := hN n (by omega)
  have hncast : ∀ j, (n : ZMod (Q j)) = x j := by
    intro j
    have : NeZero (Q j) := ⟨(hQ j).ne_zero⟩
    have h1 := c.2 j (Finset.mem_univ j)
    have h2 : P * (N + h' * M + 1) ≡ 0 [MOD Q j] :=
      Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right
        (Finset.dvd_prod_of_mem Q (Finset.mem_univ j)) _)
    have h3 := h1.add h2
    rw [add_zero] at h3
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h3, ZMod.natCast_zmod_val]
  set U := Finset.univ.biUnion (lifts hQ hinj T)
  have hpart : ∀ j, e j ≤ card (s.filter (· ∈ lifts hQ hinj T j)) := by
    intro j
    have hsplit := Multiset.filter_add_not (· ∈ lifts hQ hinj T j) s
    have hrest : ((s.filter (fun y => ¬ y ∈ lifts hQ hinj T j)).map
        (fun y : ℕ => (y : ZMod (Q j)))).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨hy1, hy2⟩ := Multiset.mem_filter.1 hy
      exact cast_eq_zero_of_not_mem hQ hinj (hsA y hy1) hy2
    have htot : (s.map (fun y : ℕ => (y : ZMod (Q j)))).sum = x j := by
      rw [← hncast j, ← hsum', Nat.cast_multiset_sum]
    rw [← hsplit, Multiset.map_add, Multiset.sum_add, hrest, add_zero] at htot
    have := hx j ((s.filter (· ∈ lifts hQ hinj T j)).map (fun y : ℕ => (y : ZMod (Q j))))
      (fun a ha => by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
        exact (cast_lifts_self hQ hinj hT0 (Multiset.mem_filter.1 hy).2).1) htot
    simpa using this
  have hU := sum_card_filter_eq Finset.univ (lifts hQ hinj T)
    (lifts_pairwiseDisjoint hQ hinj hT0) s
  have h1 : h - 1 ≤ card (s.filter (· ∈ U)) :=
    hsum.trans (hU ▸ Finset.sum_le_sum (fun j _ => hpart j))
  have h2 : card (s.filter (· ∈ U)) ≤ card s := Multiset.card_le_card (Multiset.filter_le _ _)
  have hall : s.filter (· ∈ U) = s :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) (by omega)
  have hb : s.sum ≤ card s • M := Multiset.sum_le_card_nsmul s M (fun y hy => by
    rw [← hall] at hy
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Multiset.mem_filter.1 hy).2
    exact le_liftBound hQ hinj hj)
  rw [hs, smul_eq_mul, hsum'] at hb
  omega

include hT0 in
/-- The lifts of each coordinate form an essential set. -/
theorem lifts_essential {h : ℕ} (hA : OrderAtMost (basisSet hQ hinj T) h)
    (hTne : ∀ j, (T j).Nonempty) (j : J) :
    IsEssential (basisSet hQ hinj T) (lifts hQ hinj T j) := by
  classical
  set P := ∏ j, Q j
  have hP : 0 < P := prodQ_pos hQ
  have hPz : ∀ (i : J) {a : ℕ}, P ∣ a → (a : ZMod (Q i)) = 0 := fun i a ha =>
    (ZMod.natCast_eq_zero_iff _ _).2 ((Finset.dvd_prod_of_mem Q (Finset.mem_univ i)).trans ha)
  have hPnot : ∀ (i : J) {a : ℕ}, P ∣ a → a ∉ lifts hQ hinj T i := fun i a ha hai =>
    (cast_lifts_self hQ hinj hT0 hai).2 (hPz i ha)
  refine ⟨fun a ha => lifts_mem_basisSet hQ hinj ha, ?_, ?_⟩
  · apply not_isBasis_of_modEq (hQ j).two_le (r := 0)
    intro b ⟨hbA, hbL⟩
    exact Nat.modEq_zero_iff_dvd.2
      ((ZMod.natCast_eq_zero_iff _ _).1 (cast_eq_zero_of_not_mem hQ hinj hbA hbL))
  · intro Z hZ
    have hZsub : Z ⊆ lifts hQ hinj T j := hZ.1
    have hPmem : ∀ {a : ℕ}, 0 < a → P ∣ a → a ∈ basisSet hQ hinj T \ ↑Z :=
      fun ha hPa => ⟨Or.inl ⟨ha, hPa⟩, fun hz => hPnot j hPa (hZsub hz)⟩
    refine (isBasis_diff_iff hA Z).2 (fun p hp r => ?_)
    by_cases hpP : p ∣ P
    · obtain ⟨j', -, hj'⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) Q).1 hpP
      have hpj : p = Q j' := (Nat.prime_dvd_prime_iff_eq hp (hQ j')).1 hj'
      subst hpj
      -- a lift on coordinate `j'` that survives
      obtain ⟨ℓ, hℓL, hℓZ⟩ : ∃ ℓ ∈ lifts hQ hinj T j', ℓ ∉ Z := by
        by_cases hjj : j' = j
        · subst hjj; exact Finset.exists_of_ssubset hZ
        · obtain ⟨τ, hτ⟩ := hTne j'
          refine ⟨lift hQ hinj j' τ, Finset.mem_image_of_mem _ hτ, fun hz => ?_⟩
          exact Finset.disjoint_left.1 (lifts_disjoint hQ hinj hT0 hjj)
            (Finset.mem_image_of_mem _ hτ) (hZsub hz)
      by_contra hcon
      push Not at hcon
      have h1 := hcon P (hPmem hP dvd_rfl)
      have h2 := hcon ℓ ⟨lifts_mem_basisSet hQ hinj hℓL, hℓZ⟩
      have h3 : (ℓ : ZMod (Q j')) = (P : ZMod (Q j')) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).2 (h2.trans h1.symm)
      rw [hPz j' dvd_rfl] at h3
      exact (cast_lifts_self hQ hinj hT0 hℓL).2 h3
    · by_contra hcon
      push Not at hcon
      have h1 := hcon P (hPmem hP dvd_rfl)
      have h2 := hcon (2 * P) (hPmem (by omega) (dvd_mul_left _ _))
      have h3 := (Nat.modEq_iff_dvd' (by omega : P ≤ 2 * P)).1 (h1.trans h2.symm)
      rw [show 2 * P - P = P by omega] at h3
      exact hpP h3

include hT0 in
/-- **The construction.**  For distinct prime coordinates `Q j` and residue sets `T j`
(nonempty, without `0`) of exact directed diameters `e j` with `∑ e j = h - 1`, the set
`basisSet` of positive integers has exact order `h`, and the lifts of each `T j` are an
essential set with `|T j|` members, pairwise disjoint across coordinates. -/
theorem construction {e : J → ℕ} {h : ℕ} (hh : 1 ≤ h) (hTne : ∀ j, (T j).Nonempty)
    (hcov : ∀ j, CoversWithin (T j) (e j))
    (hfar : ∀ j, ∃ x : ZMod (Q j), ∀ m : Multiset (ZMod (Q j)), (∀ a ∈ m, a ∈ T j) →
      m.sum = x → e j ≤ card m)
    (hsum : ∑ j, e j = h - 1) :
    (∀ a ∈ basisSet hQ hinj T, 0 < a) ∧ HasExactOrder (basisSet hQ hinj T) h ∧
      (∀ j, IsEssential (basisSet hQ hinj T) (lifts hQ hinj T j) ∧
        (lifts hQ hinj T j).card = (T j).card) ∧
      ∀ j j', j ≠ j' → Disjoint (lifts hQ hinj T j) (lifts hQ hinj T j') := by
  have hA := basisSet_orderAtMost hQ hinj hh hcov hsum.le
  exact ⟨fun a ha => pos_of_mem_basisSet hQ hinj hT0 ha,
    ⟨hA, fun h' hh' => basisSet_not_orderAtMost hQ hinj hT0 hfar hsum.ge hh'⟩,
    fun j => ⟨lifts_essential hQ hinj hT0 hA hTne j, card_lifts hQ hinj j⟩,
    fun j j' hne => lifts_disjoint hQ hinj hT0 hne⟩

end Construction

end HegartyEssentialSubsets
