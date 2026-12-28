import Conjectures.ZanelloLevelInterval.Counting
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cubic monomials with all quadratic divisors in a given set

A set of at most `N_2(k) + u` quadratic monomials, `u ≤ k + 1`, contains all quadratic divisors of
at most `N_3(k) + N_2(u)` cubic monomials, and this is attained. This is the case of degree two of
Macaulay's growth theorem.
-/

namespace ZanelloLevelInterval

open Finset

variable {τ : Type*} [Fintype τ] [LinearOrder τ]

/-- The cubic monomials with all quadratic divisors in `E`. -/
noncomputable def cubics (E : Finset (τ →₀ ℕ)) : Finset (τ →₀ ℕ) :=
  (monos τ 3).filter fun m => ∀ i, m i ≠ 0 → m - Finsupp.single i 1 ∈ E

theorem mem_cubics {E : Finset (τ →₀ ℕ)} {m : τ →₀ ℕ} :
    m ∈ cubics E ↔ m.degree = 3 ∧ ∀ i, m i ≠ 0 → m - Finsupp.single i 1 ∈ E := by
  rw [cubics, mem_filter, mem_monos]

/-- The variables `x` for which `v x` belongs to `E`. -/
noncomputable def link (E : Finset (τ →₀ ℕ)) (v : τ) : Finset τ :=
  univ.filter fun x => Finsupp.single v 1 + Finsupp.single x 1 ∈ E

theorem mem_link {E : Finset (τ →₀ ℕ)} {v x : τ} :
    x ∈ link E v ↔ Finsupp.single v 1 + Finsupp.single x 1 ∈ E := by simp [link]

theorem mem_link_comm {E : Finset (τ →₀ ℕ)} {v x : τ} : x ∈ link E v ↔ v ∈ link E x := by
  rw [mem_link, mem_link, add_comm]

omit [Fintype τ] [LinearOrder τ] in
theorem single_le {m : τ →₀ ℕ} {v : τ} (h : m v ≠ 0) : Finsupp.single v 1 ≤ m :=
  Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h)

omit [Fintype τ] [LinearOrder τ] in
theorem degree_sub_single {m : τ →₀ ℕ} {v : τ} (h : m v ≠ 0) :
    (m - Finsupp.single v 1).degree + 1 = m.degree := by
  have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le (single_le h))
  rwa [map_add, Finsupp.degree_single] at h1

omit [LinearOrder τ] in
theorem exists_ne_zero_of_degree {m : τ →₀ ℕ} (h : m.degree ≠ 0) : ∃ x, m x ≠ 0 := by
  by_contra! h0
  exact h ((Finsupp.degree_eq_zero_iff _).2 (Finsupp.ext h0))

omit [Fintype τ] [LinearOrder τ] in
/-- A monomial of degree one is a variable. -/
theorem eq_single_of_degree {m : τ →₀ ℕ} (h : m.degree = 1) {x : τ} (hx : m x ≠ 0) :
    m = Finsupp.single x 1 := by
  have h1 := degree_sub_single hx
  have h2 : m - Finsupp.single x 1 = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
  have h3 := tsub_add_cancel_of_le (single_le hx)
  rw [h2, zero_add] at h3
  exact h3.symm

omit [LinearOrder τ] in
/-- A quadratic monomial containing `v` is `v x`. -/
theorem exists_eq_of_degree_two {m : τ →₀ ℕ} (h : m.degree = 2) {v : τ} (hv : m v ≠ 0) :
    ∃ x, m = Finsupp.single v 1 + Finsupp.single x 1 := by
  have h1 := degree_sub_single hv
  obtain ⟨x, hx⟩ := exists_ne_zero_of_degree (m := m - Finsupp.single v 1) (by omega)
  refine ⟨x, ?_⟩
  rw [← eq_single_of_degree (by omega) hx, add_tsub_cancel_of_le (single_le hv)]

theorem card_link {E : Finset (τ →₀ ℕ)} (hE : ∀ m ∈ E, m.degree = 2) (v : τ) :
    (link E v).card = (E.filter fun m => m v ≠ 0).card := by
  refine card_bij (fun x _ => Finsupp.single v 1 + Finsupp.single x 1) ?_ ?_ ?_
  · intro x hx
    refine mem_filter.2 ⟨mem_link.1 hx, ?_⟩
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · intro x _ y _ h
    exact Finsupp.single_left_injective one_ne_zero (add_left_cancel h)
  · intro m hm
    obtain ⟨hm, hv⟩ := mem_filter.1 hm
    obtain ⟨x, rfl⟩ := exists_eq_of_degree_two (hE m hm) hv
    exact ⟨x, mem_link.2 hm, rfl⟩

omit [LinearOrder τ] in
theorem card_support_le {m : τ →₀ ℕ} : (univ.filter fun v => m v ≠ 0).card ≤ m.degree := by
  rw [Finsupp.degree_eq_sum, card_eq_sum_ones]
  calc ∑ _v ∈ univ.filter (fun v => m v ≠ 0), 1 ≤ ∑ v ∈ univ.filter (fun v => m v ≠ 0), m v :=
        sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.2 (mem_filter.1 hv).2
    _ ≤ ∑ v, m v := sum_le_sum_of_subset (filter_subset _ _)

/-- In a small nonempty set of quadratic monomials some variable has small positive degree. -/
theorem exists_small_link {E : Finset (τ →₀ ℕ)} (hE : ∀ m ∈ E, m.degree = 2) (h0 : E.Nonempty)
    {k : ℕ} (hk : E.card < Nat.multichoose k 2) :
    ∃ v, 0 < (link E v).card ∧ (link E v).card < k := by
  by_contra! h
  have e2 := two_mul_multichoose k
  let S : Finset τ := univ.filter fun v => 0 < (link E v).card
  have hS : ∀ v ∈ S, k ≤ (link E v).card := fun v hv => h v (mem_filter.1 hv).2
  have hsub : ∀ v, link E v ⊆ S := fun v x hx =>
    mem_filter.2 ⟨mem_univ x, card_pos.2 ⟨v, mem_link_comm.1 hx⟩⟩
  have hsum : ∑ v ∈ S, (link E v).card ≤ 2 * E.card := by
    calc ∑ v ∈ S, (link E v).card ≤ ∑ v, (link E v).card :=
          sum_le_sum_of_subset (subset_univ S)
      _ = ∑ v, (E.filter fun m => m v ≠ 0).card := sum_congr rfl fun v _ => card_link hE v
      _ = ∑ m ∈ E, (univ.filter fun v => m v ≠ 0).card := by
        simp only [card_filter]
        exact sum_comm
      _ ≤ ∑ _m ∈ E, 2 := sum_le_sum fun m hm => card_support_le.trans (hE m hm).le
      _ = 2 * E.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum' : S.card * k ≤ ∑ v ∈ S, (link E v).card := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hS
  obtain ⟨m, hm⟩ := h0
  obtain ⟨v, hv⟩ := exists_ne_zero_of_degree (m := m) (by rw [hE m hm]; omega)
  have hvS : v ∈ S := by
    refine mem_filter.2 ⟨mem_univ v, ?_⟩
    rw [card_link hE]
    exact card_pos.2 ⟨m, mem_filter.2 ⟨hm, hv⟩⟩
  have h1 := (hS v hvS).trans (card_le_card (hsub v))
  rcases Nat.lt_or_ge k S.card with h2 | h2
  · have h3 : (k + 1) * k ≤ S.card * k := Nat.mul_le_mul_right _ h2
    have h4 : (k + 1) * k = k * (k + 1) := mul_comm _ _
    omega
  · have h3 : ∀ w ∈ S, link E w = S := fun w hw =>
      eq_of_subset_of_card_le (hsub w) (h2.trans (hS w hw))
    have h4 : finsuppAntidiag S 2 ⊆ E := by
      intro m' hm'
      obtain ⟨h5, h6⟩ := mem_finsuppAntidiag'.1 hm'
      have h7 : m'.degree = 2 := h5
      obtain ⟨w, hw⟩ := exists_ne_zero_of_degree (m := m') (by omega)
      obtain ⟨x, hx⟩ := exists_eq_of_degree_two h7 hw
      have hxS : x ∈ S := h6 (Finsupp.mem_support_iff.2 (by
        rw [hx, Finsupp.add_apply, Finsupp.single_eq_same]; omega))
      rw [← h3 w (h6 (Finsupp.mem_support_iff.2 hw)), mem_link, ← hx] at hxS
      exact hxS
    have h5 := card_le_card h4
    rw [card_finsuppAntidiag_nat_eq_multichoose, le_antisymm h2 h1] at h5
    omega

theorem card_cubics_containing {E : Finset (τ →₀ ℕ)} (v : τ) :
    ((cubics E).filter fun m => m v ≠ 0).card ≤ Nat.multichoose (link E v).card 2 := by
  rw [← card_finsuppAntidiag_nat_eq_multichoose]
  refine card_le_card_of_injOn (fun m => m - Finsupp.single v 1) ?_ ?_
  · intro m hm
    obtain ⟨hm, hv⟩ := mem_filter.1 hm
    obtain ⟨hm, hE⟩ := mem_filter.1 hm
    have hd := degree_sub_single hv
    rw [mem_monos.1 hm] at hd
    have hd' : (m - Finsupp.single v 1).degree = 2 := by omega
    refine mem_finsuppAntidiag'.2 ⟨hd', ?_⟩
    intro x hx
    have hx := Finsupp.mem_support_iff.1 hx
    obtain ⟨y, hy⟩ := exists_eq_of_degree_two hd' hx
    have h1 : m = Finsupp.single v 1 + Finsupp.single x 1 + Finsupp.single y 1 := by
      rw [add_assoc, ← hy, add_tsub_cancel_of_le (single_le hv)]
    have h2 := hE y (by rw [h1, Finsupp.add_apply, Finsupp.single_eq_same]; omega)
    rw [h1, add_tsub_cancel_right] at h2
    exact mem_link.2 h2
  · intro m hm m' hm' h
    have h1 := tsub_add_cancel_of_le (single_le (mem_filter.1 hm).2)
    have h2 := tsub_add_cancel_of_le (single_le (mem_filter.1 hm').2)
    rw [← h1, ← h2]
    exact congrArg (· + Finsupp.single v 1) h

theorem cubics_avoiding {E : Finset (τ →₀ ℕ)} (v : τ) :
    ((cubics E).filter fun m => m v = 0) ⊆ cubics (E.filter fun m => m v = 0) := by
  intro m hm
  obtain ⟨hm, hv⟩ := mem_filter.1 hm
  obtain ⟨hm, hE⟩ := mem_filter.1 hm
  refine mem_filter.2 ⟨hm, fun i hi => mem_filter.2 ⟨hE i hi, ?_⟩⟩
  rw [Finsupp.tsub_apply, hv, Nat.zero_sub]

/-- **Growth of cubics.** -/
theorem card_cubics_le (n : ℕ) : ∀ (E : Finset (τ →₀ ℕ)) (k u : ℕ), E.card = n →
    (∀ m ∈ E, m.degree = 2) → u ≤ k + 1 → E.card ≤ Nat.multichoose k 2 + u →
    (cubics E).card ≤ Nat.multichoose k 3 + Nat.multichoose u 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro E k u rfl hE hu hc
    rcases E.eq_empty_or_nonempty with rfl | h0
    · have h1 : cubics (∅ : Finset (τ →₀ ℕ)) = ∅ := by
        refine filter_eq_empty_iff.2 fun m hm h => ?_
        obtain ⟨x, hx⟩ := exists_ne_zero_of_degree (m := m) (by rw [mem_monos.1 hm]; omega)
        exact absurd (h x hx) (notMem_empty _)
      rw [h1, card_empty]
      exact Nat.zero_le _
    have s1 : Nat.multichoose (k + 1) 2 = Nat.multichoose k 2 + (k + 1) := by
      rw [Nat.multichoose_succ_succ, Nat.multichoose_one_right]
    have s2 : Nat.multichoose (k + 2) 2 = Nat.multichoose (k + 1) 2 + (k + 2) := by
      rw [Nat.multichoose_succ_succ, Nat.multichoose_one_right]
    obtain ⟨v, hv0, hv⟩ : ∃ v, 0 < (link E v).card ∧
        ((link E v).card ≤ u ∨ (link E v).card ≤ k) := by
      rcases Nat.lt_or_ge k u with h | h
      · obtain ⟨v, h1, h2⟩ := exists_small_link hE h0 (k := k + 2) (by omega)
        exact ⟨v, h1, Or.inl (by omega)⟩
      · obtain ⟨v, h1, h2⟩ := exists_small_link hE h0 (k := k + 1) (by omega)
        exact ⟨v, h1, Or.inr (by omega)⟩
    have h1 := card_link hE v
    have h2 := card_filter_add_card_filter_not (s := E) (fun m => m v = 0)
    have h3 := card_filter_add_card_filter_not (s := cubics E) (fun m => m v = 0)
    have h4 := card_cubics_containing (E := E) v
    have h5 := card_le_card (cubics_avoiding (E := E) v)
    have hE' : ∀ m ∈ E.filter (fun m => m v = 0), m.degree = 2 :=
      fun m hm => hE m (mem_filter.1 hm).1
    set d := (link E v).card
    change d = (E.filter fun m => ¬ m v = 0).card at h1
    change ((cubics E).filter fun m => ¬ m v = 0).card ≤ _ at h4
    by_cases hdu : d ≤ u
    · have h6 := ih _ (by omega) _ k (u - d) rfl hE' (by omega) (by omega)
      have h7 : Nat.multichoose (u - d) 2 + Nat.multichoose d 2 ≤ Nat.multichoose u 2 := by
        obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hdu
        have e1 := two_mul_multichoose (d + w)
        have e2 := two_mul_multichoose d
        have e3 := two_mul_multichoose w
        rw [Nat.add_sub_cancel_left]
        nlinarith [Nat.zero_le (d * w)]
      omega
    · have hdk : d ≤ k := by omega
      obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
      have s3 : Nat.multichoose (κ + 1) 2 = Nat.multichoose κ 2 + (κ + 1) := by
        rw [Nat.multichoose_succ_succ, Nat.multichoose_one_right]
      have s4 : Nat.multichoose (κ + 1) 3 = Nat.multichoose κ 3 + Nat.multichoose (κ + 1) 2 :=
        Nat.multichoose_succ_succ κ 2
      have h6 := ih _ (by omega) _ κ (κ + 1 - d + u) rfl hE' (by omega) (by omega)
      have h7 : Nat.multichoose (κ + 1 - d + u) 2 + Nat.multichoose d 2 ≤
          Nat.multichoose (κ + 1) 2 + Nat.multichoose u 2 := by
        obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hdk
        obtain ⟨w', hw'⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hdu)
        rw [hw, Nat.add_sub_cancel_left]
        have e1 := two_mul_multichoose (d + w)
        have e2 := two_mul_multichoose d
        have e3 := two_mul_multichoose (w + u)
        have e4 := two_mul_multichoose u
        rw [hw'] at e1 e2 ⊢
        nlinarith [Nat.zero_le (w * w')]
      omega

/-- **Sets of quadrics with many cubics.** The quadratic monomials in the variables `S`, and the
products of a further variable `l` with the members of `U`. -/
theorem exists_many_cubics {S U : Finset τ} {l : τ} (hl : l ∉ S) (hU : U ⊆ insert l S) :
    ∃ E : Finset (τ →₀ ℕ), (∀ m ∈ E, m.degree = 2 ∧ ∀ x, m x ≠ 0 → x ∈ insert l S) ∧
      E.card = Nat.multichoose S.card 2 + U.card ∧
      Nat.multichoose S.card 3 + Nat.multichoose U.card 2 ≤ (cubics E).card ∧
      (∀ m : τ →₀ ℕ, m.degree = 2 → (∀ x, m x ≠ 0 → x ∈ S) → m ∈ E) ∧
      ∀ x ∈ U, Finsupp.single l 1 + Finsupp.single x 1 ∈ E := by
  have hdisj : ∀ (j : ℕ) (T : Finset (τ →₀ ℕ)), (∀ m ∈ T, m l ≠ 0) →
      Disjoint (finsuppAntidiag S j) T := by
    intro j T hT
    rw [disjoint_left]
    intro m hm hm'
    exact hl ((mem_finsuppAntidiag'.1 hm).2 (Finsupp.mem_support_iff.2 (hT m hm')))
  have hinj : Function.Injective fun m : τ →₀ ℕ => Finsupp.single l 1 + m :=
    fun _ _ h => add_left_cancel h
  have hadd : ∀ m : τ →₀ ℕ, (Finsupp.single l 1 + m : τ →₀ ℕ) l ≠ 0 := fun m => by
    rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega
  let E₂ : Finset (τ →₀ ℕ) := U.image fun x => Finsupp.single l 1 + Finsupp.single x 1
  let E := finsuppAntidiag S 2 ∪ E₂
  have hE₂ : ∀ x ∈ U, Finsupp.single l 1 + Finsupp.single x 1 ∈ E := fun x hx =>
    mem_union_right _ (mem_image_of_mem _ hx)
  have hE₁ : ∀ m : τ →₀ ℕ, m.degree = 2 → (∀ x, m x ≠ 0 → x ∈ S) → m ∈ E := fun m h1 h2 =>
    mem_union_left _ (mem_finsuppAntidiag'.2 ⟨h1, fun x hx => h2 x (Finsupp.mem_support_iff.1 hx)⟩)
  refine ⟨E, ?_, ?_, ?_, hE₁, hE₂⟩
  · intro m hm
    rcases mem_union.1 hm with hm | hm
    · obtain ⟨h1, h2⟩ := mem_finsuppAntidiag'.1 hm
      exact ⟨h1, fun x hx => mem_insert_of_mem (h2 (Finsupp.mem_support_iff.2 hx))⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hm
      refine ⟨by rw [map_add, Finsupp.degree_single, Finsupp.degree_single], fun x hx => ?_⟩
      by_cases h1 : x = l
      · exact h1 ▸ mem_insert_self l S
      · by_cases h2 : x = y
        · exact h2 ▸ hU hy
        · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2] at hx
          exact absurd rfl hx
  · rw [card_union_of_disjoint (hdisj 2 E₂ fun m hm => by
        obtain ⟨y, _, rfl⟩ := mem_image.1 hm
        exact hadd _), card_finsuppAntidiag_nat_eq_multichoose, card_image_of_injective]
    exact fun x y h => Finsupp.single_left_injective one_ne_zero (add_left_cancel h)
  · have h1 : Disjoint (finsuppAntidiag S 3)
        ((finsuppAntidiag U 2).image fun m => Finsupp.single l 1 + m) :=
      hdisj 3 _ fun m hm => by
        obtain ⟨y, _, rfl⟩ := mem_image.1 hm
        exact hadd _
    rw [← card_finsuppAntidiag_nat_eq_multichoose, ← card_finsuppAntidiag_nat_eq_multichoose,
      ← card_image_of_injective (finsuppAntidiag U 2) hinj, ← card_union_of_disjoint h1]
    refine card_le_card (union_subset ?_ ?_)
    · intro m hm
      obtain ⟨h2, h3⟩ := mem_finsuppAntidiag'.1 hm
      have h2 : m.degree = 3 := h2
      refine mem_filter.2 ⟨mem_monos.2 h2, fun i hi => ?_⟩
      have h4 := degree_sub_single hi
      refine hE₁ _ (by omega) fun x hx => h3 (Finsupp.mem_support_iff.2 fun h => hx ?_)
      rw [Finsupp.tsub_apply, h, Nat.zero_sub]
    · intro m hm
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hm
      obtain ⟨h2, h3⟩ := mem_finsuppAntidiag'.1 hq
      have h2 : q.degree = 2 := h2
      refine mem_filter.2 ⟨mem_monos.2 (by rw [map_add, Finsupp.degree_single, h2]), ?_⟩
      intro i hi
      have hqE : q ∈ E := by
        by_cases hql : q l = 0
        · refine hE₁ q h2 fun x hx => ?_
          refine (mem_insert.1 (hU (h3 (Finsupp.mem_support_iff.2 hx)))).resolve_left ?_
          rintro rfl
          exact hx hql
        · obtain ⟨x, rfl⟩ := exists_eq_of_degree_two h2 hql
          refine hE₂ x (h3 (Finsupp.mem_support_iff.2 ?_))
          rw [Finsupp.add_apply, Finsupp.single_eq_same]
          omega
      by_cases hqi : q i = 0
      · have h4 : i = l := by
          by_contra h4
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h4, hqi] at hi
          exact hi rfl
        rwa [h4, add_tsub_cancel_left]
      · obtain ⟨x, hx⟩ := exists_eq_of_degree_two h2 hqi
        rw [hx, ← add_assoc, add_right_comm, add_tsub_cancel_right]
        refine hE₂ x (h3 (Finsupp.mem_support_iff.2 ?_))
        rw [hx, Finsupp.add_apply, Finsupp.single_eq_same]
        omega

/-- The same sets for given numbers of variables and quadrics. -/
theorem exists_quadric_set {S' : Finset τ} {k u : ℕ} (hS : S'.card = k + 1) (hu : 1 ≤ u)
    (huk : u ≤ k + 1) :
    ∃ E : Finset (τ →₀ ℕ), (∀ m ∈ E, m.degree = 2 ∧ ∀ x, m x ≠ 0 → x ∈ S') ∧
      E.card = Nat.multichoose k 2 + u ∧
      Nat.multichoose k 3 + Nat.multichoose u 2 ≤ (cubics E).card ∧
      (∃ S ⊆ S', S.card = k ∧
        ∀ m : τ →₀ ℕ, m.degree = 2 → (∀ x, m x ≠ 0 → x ∈ S) → m ∈ E) ∧
      ∀ x ∈ S', ∃ y, Finsupp.single x 1 + Finsupp.single y 1 ∈ E := by
  obtain ⟨l, hl⟩ : S'.Nonempty := card_pos.1 (by omega)
  obtain ⟨U, hUS, hU⟩ := exists_subset_card_eq (s := S') (n := u) (by omega)
  have hS' : insert l (S'.erase l) = S' := insert_erase hl
  have hc : (S'.erase l).card = k := by rw [card_erase_of_mem hl, hS, Nat.add_sub_cancel]
  obtain ⟨E, h1, h2, h3, h4, h5⟩ := exists_many_cubics (S := S'.erase l) (U := U) (l := l)
    (notMem_erase l S') (by rwa [hS'])
  rw [hS'] at h1
  rw [hc, hU] at h2 h3
  refine ⟨E, h1, h2, h3, ⟨_, erase_subset l S', hc, h4⟩, fun x hx => ?_⟩
  by_cases hxl : x = l
  · obtain ⟨y, hy⟩ : U.Nonempty := card_pos.1 (by omega)
    exact ⟨y, hxl ▸ h5 y hy⟩
  · refine ⟨x, h4 _ (by rw [map_add, Finsupp.degree_single]) fun y hy => ?_⟩
    have : y = x := by
      by_contra h
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h] at hy
      exact hy rfl
    rw [this]
    exact mem_erase.2 ⟨hxl, hx⟩

/-- Multiples of a variable `y` together with a set of quadrics without `y`. -/
theorem exists_cone {y : τ} {E : Finset (τ →₀ ℕ)}
    (hE : ∀ m ∈ E, m.degree = 2 ∧ m y = 0) :
    ∃ Q T : Finset (τ →₀ ℕ), Q.card = Fintype.card τ + E.card ∧
      T.card = Q.card + (cubics E).card ∧ (∀ m ∈ T, m.degree = 3) ∧
      (∀ m ∈ T, ∀ i, m i ≠ 0 → m - Finsupp.single i 1 ∈ Q) ∧
      ∀ x, Finsupp.single y 2 + Finsupp.single x 1 ∈ T := by
  have hinj : Function.Injective fun m : τ →₀ ℕ => Finsupp.single y 1 + m :=
    fun _ _ h => add_left_cancel h
  have hadd : ∀ m : τ →₀ ℕ, (Finsupp.single y 1 + m : τ →₀ ℕ) y ≠ 0 := fun m => by
    rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega
  let Q₁ : Finset (τ →₀ ℕ) := univ.image fun x : τ => Finsupp.single y 1 + Finsupp.single x 1
  let Q := Q₁ ∪ E
  have hQ₁ : ∀ m : τ →₀ ℕ, m.degree = 1 → Finsupp.single y 1 + m ∈ Q := fun m hm => by
    obtain ⟨x, hx⟩ := exists_ne_zero_of_degree (m := m) (by omega)
    rw [eq_single_of_degree hm hx]
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  have hQ2 : ∀ m ∈ Q, m.degree = 2 := by
    intro m hm
    rcases mem_union.1 hm with hm | hm
    · obtain ⟨x, _, rfl⟩ := mem_image.1 hm
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    · exact (hE m hm).1
  have hcub : ∀ m ∈ cubics E, m y = 0 := by
    intro m hm
    obtain ⟨hm, h⟩ := mem_filter.1 hm
    by_contra hy
    have h1 := degree_sub_single hy
    rw [mem_monos.1 hm] at h1
    obtain ⟨x, hx⟩ := exists_ne_zero_of_degree (m := m - Finsupp.single y 1) (by omega)
    obtain ⟨z, hz⟩ := exists_eq_of_degree_two (by omega) hx
    have h2 : m = Finsupp.single y 1 + Finsupp.single z 1 + Finsupp.single x 1 := by
      rw [← add_tsub_cancel_of_le (single_le hy), hz]
      abel
    have h3 := h x (by rw [h2, Finsupp.add_apply _ _ x, Finsupp.single_eq_same]; omega)
    rw [h2, add_tsub_cancel_right] at h3
    exact hadd _ (hE _ h3).2
  refine ⟨Q, Q.image (fun m => Finsupp.single y 1 + m) ∪ cubics E, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint, card_image_of_injective, card_univ]
    · exact fun x x' h => Finsupp.single_left_injective one_ne_zero (add_left_cancel h)
    · rw [disjoint_left]
      intro m hm hm'
      obtain ⟨x, _, rfl⟩ := mem_image.1 hm
      exact hadd _ (hE _ hm').2
  · rw [card_union_of_disjoint, card_image_of_injective _ hinj]
    rw [disjoint_left]
    intro m hm hm'
    obtain ⟨x, _, rfl⟩ := mem_image.1 hm
    exact hadd _ (hcub _ hm')
  · intro m hm
    rcases mem_union.1 hm with hm | hm
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hm
      rw [map_add, Finsupp.degree_single, hQ2 q hq]
    · exact mem_monos.1 (mem_filter.1 hm).1
  · intro m hm i hi
    rcases mem_union.1 hm with hm | hm
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hm
      by_cases hqi : q i = 0
      · have h1 : i = y := by
          by_contra h1
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h1, hqi] at hi
          exact hi rfl
        rwa [h1, add_tsub_cancel_left]
      · have h1 := degree_sub_single hqi
        rw [hQ2 q hq] at h1
        rw [add_tsub_assoc_of_le (single_le hqi)]
        exact hQ₁ _ (by omega)
    · exact mem_union_right _ ((mem_filter.1 hm).2 i hi)
  · intro x
    refine mem_union_left _ (mem_image.2 ⟨Finsupp.single y 1 + Finsupp.single x 1,
      hQ₁ _ (Finsupp.degree_single _ _), ?_⟩)
    rw [← add_assoc, ← Finsupp.single_add]

end ZanelloLevelInterval
