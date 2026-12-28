/-
The minimum of `W 3 A / W 2 A` over sets of `n` integers tends to `5 / 4`.
-/
import Conjectures.PetrovPairTripleSums.Main
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Order.Basic

namespace PetrovPairTripleSums

open Finset Filter Topology

/-- The `t` largest elements of a finite set. -/
lemma exists_top (s : Finset ℤ) (t : ℕ) (h : t ≤ s.card) :
    ∃ X ⊆ s, X.card = t ∧ ∀ x ∈ X, ∀ z ∈ s, z ∉ X → z ≤ x := by
  induction t with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ t ih =>
    obtain ⟨X, hX, hc, hup⟩ := ih (by omega)
    have hne : (s \ X).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hX]; omega
    set m := (s \ X).max' hne with hm
    have hmem : m ∈ s \ X := max'_mem _ _
    rw [Finset.mem_sdiff] at hmem
    refine ⟨insert m X, insert_subset hmem.1 hX, by rw [card_insert_of_notMem hmem.2, hc], ?_⟩
    intro x hx z hz hzX
    rw [mem_insert, not_or] at hzX
    have hzm : z ≤ m := le_max' _ _ (Finset.mem_sdiff.2 ⟨hz, hzX.2⟩)
    rcases mem_insert.1 hx with rfl | hx
    · exact hzm
    · exact hup x hx z hz hzX.2

/-- The `t` smallest elements of a finite set. -/
lemma exists_bottom (s : Finset ℤ) (t : ℕ) (h : t ≤ s.card) :
    ∃ X ⊆ s, X.card = t ∧ ∀ x ∈ X, ∀ z ∈ s, z ∉ X → x ≤ z := by
  obtain ⟨X, hX, hc, hup⟩ := exists_top (s.image (- ·)) t
    (by rwa [card_image_of_injective _ neg_injective])
  refine ⟨X.image (- ·), ?_, by rwa [card_image_of_injective _ neg_injective], ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (hX hy)
    rwa [neg_neg]
  · intro x hx z hz hzX
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have h1 : -z ∉ X := fun h => hzX (mem_image.2 ⟨-z, h, neg_neg z⟩)
    have := hup y hy (-z) (mem_image_of_mem _ hz) h1
    omega

/-- A closed interval of length `s` contains at most one more element of `U` than `U + s`
adds to `U`. -/
lemma card_interval_add_le (U : Finset ℤ) (s lo : ℤ) (hs : 0 < s) :
    (U.filter (fun p => lo ≤ p ∧ p ≤ lo + s)).card + U.card
      ≤ (U ∪ U.image (· + s)).card + 1 := by
  set I := U.filter (fun p => lo < p ∧ p ≤ lo + s) with hI
  have h1 : (U.filter (fun p => lo ≤ p ∧ p ≤ lo + s)).card ≤ I.card + 1 := by
    refine (card_le_card (t := insert lo I) fun p hp => ?_).trans (card_insert_le _ _)
    rw [mem_filter] at hp
    rw [mem_insert, hI, mem_filter]
    rcases eq_or_lt_of_le hp.2.1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨hp.1, h, hp.2.2⟩
  -- the largest member of the class of `z`
  have hcls : ∀ z ∈ I, ∃ m ∈ U, m % s = z % s ∧ ∀ w ∈ U, w % s = z % s → w ≤ m := by
    intro z hz
    rw [hI, mem_filter] at hz
    have hne : (U.filter (fun w => w % s = z % s)).Nonempty := ⟨z, mem_filter.2 ⟨hz.1, rfl⟩⟩
    have hm := max'_mem _ hne
    rw [mem_filter] at hm
    exact ⟨_, hm.1, hm.2, fun w hw h => le_max' _ _ (mem_filter.2 ⟨hw, h⟩)⟩
  choose! f hfU hfm hfmax using hcls
  have h2 : I.card ≤ (U.image (· + s) \ U).card := by
    refine card_le_card_of_injOn (fun z => f z + s) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · rw [mem_coe] at hz ⊢
      refine Finset.mem_sdiff.2 ⟨mem_image_of_mem _ (hfU z hz), fun h => ?_⟩
      have := hfmax z hz (f z + s) h (by rw [Int.add_emod_right, hfm z hz])
      omega
    · rw [mem_coe] at hz hz'
      have h' : f z = f z' := add_right_cancel h
      have h3 : z % s = z' % s := by rw [← hfm z hz, ← hfm z' hz', h']
      rw [hI, mem_filter] at hz hz'
      have h4 : s ∣ z' - z := Int.ModEq.dvd h3
      have := Int.eq_zero_of_abs_lt_dvd h4 (abs_lt.2 ⟨by omega, by omega⟩)
      omega
  have h3 := card_sdiff_add_card (U.image (· + s)) U
  rw [union_comm] at h3
  omega

/-- **Inequality (1).** `4 W₃ ≥ (5 - 6/t) W₂ - 2 binom(2t, 2) - 3`. -/
theorem pair_triple_bound (A : Finset ℤ) (t : ℕ) (ht : 0 < t) (hA : 2 * t + 2 ≤ A.card) :
    (5 - 6 / (t : ℝ)) * W 2 A - 2 * (Nat.choose (2 * t) 2) - 3 ≤ 4 * W 3 A := by
  have hne : A.Nonempty := card_pos.1 (by omega)
  -- a representation of every pair sum
  have hrep : ∀ p ∈ S 2 A, ∃ T ⊆ A, T.card = 2 ∧ ∑ x ∈ T, x = p := fun p hp => mem_S.1 hp
  choose! T hTA hT2 hTs using hrep
  set h : ℤ → ℕ := fun v => ((S 2 A).filter (fun p => v ∈ T p)).card with hh
  have hsum : ∑ v ∈ A, h v = 2 * W 2 A := by
    have e : ∀ v ∈ A, h v = ∑ p ∈ S 2 A, if v ∈ T p then 1 else 0 := fun v _ => by
      rw [hh]; exact card_filter _ _
    rw [sum_congr rfl e, sum_comm, W, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hTA p hp), hT2 p hp]
  set a := A.min' hne with ha
  set d := A.max' hne with hd
  have haA : a ∈ A := min'_mem _ _
  have hdA : d ∈ A := max'_mem _ _
  have hlo : ∀ u ∈ A, a ≤ u := fun u hu => min'_le _ _ hu
  have hhi : ∀ u ∈ A, u ≤ d := fun u hu => le_max' _ _ hu
  have had : a < d := min'_lt_max'_of_card _ (by omega)
  set A' := (A.erase a).erase d with hA'
  have hA'c : A'.card = A.card - 2 := by
    rw [hA', card_erase_of_mem (mem_erase.2 ⟨had.ne', hdA⟩), card_erase_of_mem haA]
    omega
  have hA'm : ∀ u, u ∈ A' ↔ u ∈ A ∧ a < u ∧ u < d := by
    intro u
    rw [hA', mem_erase, mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, lt_of_le_of_ne (hlo u h3) h2.symm, lt_of_le_of_ne (hhi u h3) h1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3.ne, h2.ne', h1⟩
  obtain ⟨X, hXA, hXc, hXlow⟩ := exists_bottom A' t (by omega)
  obtain ⟨Y, hYA, hYc, hYup⟩ := exists_top (A' \ X) t (by
    rw [card_sdiff_of_subset hXA]; omega)
  have hYA' : Y ⊆ A' := hYA.trans sdiff_subset
  have hXY : Disjoint X Y := Finset.disjoint_sdiff.mono_right hYA
  obtain ⟨x, hxX, hxmin⟩ := exists_min_image X h (card_pos.1 (by omega))
  obtain ⟨y, hyY, hymin⟩ := exists_min_image Y h (card_pos.1 (by omega))
  have hhxy : t * (h x + h y) ≤ 2 * W 2 A := by
    have h1 := card_nsmul_le_sum X h (h x) hxmin
    have h2 := card_nsmul_le_sum Y h (h y) hymin
    rw [hXc, smul_eq_mul] at h1
    rw [hYc, smul_eq_mul] at h2
    have h1' : t * h x ≤ ∑ v ∈ X, h v := h1
    have h2' : t * h y ≤ ∑ v ∈ Y, h v := h2
    have h3 : ∑ v ∈ X, h v + ∑ v ∈ Y, h v ≤ ∑ v ∈ A, h v := by
      rw [← sum_union hXY]
      refine sum_le_sum_of_subset (union_subset ?_ ?_)
      · exact fun u hu => ((hA'm u).1 (hXA hu)).1
      · exact fun u hu => ((hA'm u).1 (hYA' hu)).1
    rw [mul_add]
    omega
  have hxA' := (hA'm x).1 (hXA hxX)
  have hyA' := (hA'm y).1 (hYA' hyY)
  have hxy : x < y := by
    have hy := Finset.mem_sdiff.1 (hYA hyY)
    exact lt_of_le_of_ne (hXlow x hxX y hy.1 hy.2) (fun e => hy.2 (e ▸ hxX))
  -- the short intervals
  have hshift : ∀ v ∈ A, ((S 2 A).image (· + v) \ S 3 A).card ≤ h v := by
    intro v hv
    have : (S 2 A).image (· + v) \ S 3 A
        ⊆ ((S 2 A).filter (fun p => v ∈ T p)).image (· + v) := by
      intro q hq
      rw [Finset.mem_sdiff, mem_image] at hq
      obtain ⟨⟨p, hp, rfl⟩, hq⟩ := hq
      refine mem_image_of_mem _ (mem_filter.2 ⟨hp, ?_⟩)
      by_contra hv'
      apply hq
      refine mem_S.2 ⟨insert v (T p), insert_subset hv (hTA p hp),
        by rw [card_insert_of_notMem hv', hT2 p hp], ?_⟩
      rw [sum_insert hv', hTs p hp, add_comm]
    exact (card_le_card this).trans card_image_le
  have hinterval : ∀ lo : ℤ, ((S 2 A).filter (fun p => lo ≤ p ∧ p ≤ lo + (y - x))).card + W 2 A
      ≤ W 3 A + h x + h y + 1 := by
    intro lo
    have h1 := card_interval_add_le (S 2 A) (y - x) lo (by omega)
    have e : ((S 2 A) ∪ (S 2 A).image (· + (y - x))).image (· + x)
        = (S 2 A).image (· + x) ∪ (S 2 A).image (· + y) := by
      rw [image_union, image_image]
      congr 1
      apply image_congr
      intro p _
      simp only [Function.comp]
      ring
    have h2 : ((S 2 A) ∪ (S 2 A).image (· + (y - x))).card
        ≤ W 3 A + h x + h y := by
      rw [← card_image_of_injective _ (add_left_injective x), e]
      have : (S 2 A).image (· + x) ∪ (S 2 A).image (· + y) ⊆ S 3 A ∪
          (((S 2 A).image (· + x) \ S 3 A) ∪ ((S 2 A).image (· + y) \ S 3 A)) := by
        intro q hq
        simp only [mem_union, Finset.mem_sdiff] at hq ⊢
        tauto
      have h3 := (card_le_card this).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _))
      have := hshift x hxA'.1
      have := hshift y hyA'.1
      unfold W
      omega
    unfold W at h2 ⊢
    omega
  -- the middle and the two ends
  set P := (S 2 A).filter (fun p => ∃ u ∈ A, ∃ w ∈ A, u ≠ w ∧ u + w = p ∧ x ≤ u ∧ u ≤ y)
    with hP
  have hv : W 2 A ≤ P.card + Nat.choose (2 * t) 2 := by
    set F := A.filter (fun u => u < x) ∪ A.filter (fun u => y < u) with hF
    have h1 : (A.filter (fun u => u < x)).card ≤ t := by
      have : A.filter (fun u => u < x) ⊆ insert a (X.erase x) := by
        intro u hu
        rw [mem_filter] at hu
        rw [mem_insert, mem_erase]
        by_cases hua : u = a
        · exact Or.inl hua
        right
        refine ⟨hu.2.ne, ?_⟩
        have huA' : u ∈ A' := (hA'm u).2 ⟨hu.1, lt_of_le_of_ne (hlo u hu.1) (Ne.symm hua),
          by omega⟩
        by_contra huX
        have := hXlow x hxX u huA' huX
        omega
      refine (card_le_card this).trans ((card_insert_le _ _).trans ?_)
      rw [card_erase_of_mem hxX]
      omega
    have h2 : (A.filter (fun u => y < u)).card ≤ t := by
      have : A.filter (fun u => y < u) ⊆ insert d (Y.erase y) := by
        intro u hu
        rw [mem_filter] at hu
        rw [mem_insert, mem_erase]
        by_cases hud : u = d
        · exact Or.inl hud
        right
        refine ⟨hu.2.ne', ?_⟩
        have huA' : u ∈ A' := (hA'm u).2 ⟨hu.1, by omega,
          lt_of_le_of_ne (hhi u hu.1) hud⟩
        by_contra huY
        have huX : u ∉ X := fun h' => by
          have hy := Finset.mem_sdiff.1 (hYA hyY)
          have := hXlow u h' y hy.1 hy.2
          omega
        have := hYup y hyY u (Finset.mem_sdiff.2 ⟨huA', huX⟩) huY
        omega
      refine (card_le_card this).trans ((card_insert_le _ _).trans ?_)
      rw [card_erase_of_mem hyY]
      omega
    have h3 : F.card ≤ 2 * t := by
      have := card_union_le (A.filter (fun u => u < x)) (A.filter (fun u => y < u))
      rw [hF]; omega
    have h4 : S 2 A \ P ⊆ S 2 F := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      obtain ⟨u, hu, w, hw, huw, rfl⟩ := mem_S_two.1 hp.1
      have out : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → u + w ∉ P → u ∈ F := by
        intro u hu w hw huw hnP
        rw [hF, mem_union, mem_filter, mem_filter]
        by_contra hcon
        refine hnP (mem_filter.2 ⟨mem_S_two.2 ⟨u, hu, w, hw, huw, rfl⟩, u, hu, w, hw, huw, rfl,
          ?_, ?_⟩)
        · by_contra h'; exact hcon (Or.inl ⟨hu, by omega⟩)
        · by_contra h'; exact hcon (Or.inr ⟨hu, by omega⟩)
      exact mem_S_two.2 ⟨u, out u hu w hw huw hp.2, w,
        out w hw u hu huw.symm (by rw [add_comm]; exact hp.2), huw, rfl⟩
    have h5 : (S 2 F).card ≤ Nat.choose (2 * t) 2 := by
      refine card_image_le.trans ?_
      rw [card_powersetCard]
      exact Nat.choose_le_choose 2 h3
    have h6 := card_sdiff_add_card_eq_card (show P ⊆ S 2 A from filter_subset _ _)
    have := card_le_card h4
    unfold W
    omega
  set L' := P.filter (fun p => p ≤ a + y) with hL
  set C := P.filter (fun p => a + y < p ∧ p < d + x) with hC
  set R' := P.filter (fun p => d + x ≤ p) with hR
  have hsep : a + y < d + x := by omega
  have hPmem : ∀ p ∈ P, ∃ u ∈ A, ∃ w ∈ A, u ≠ w ∧ u + w = p ∧ x ≤ u ∧ u ≤ y :=
    fun p hp => (mem_filter.1 hp).2
  have hPb : ∀ p ∈ P, a + x ≤ p ∧ p ≤ d + y := by
    intro p hp
    obtain ⟨u, _, w, hw, _, rfl, h1, h2⟩ := hPmem p hp
    have := hlo w hw
    have := hhi w hw
    omega
  have hPc : P.card = L'.card + C.card + R'.card := by
    have d1 : Disjoint L' C := by
      rw [disjoint_left]; intro p h1 h2
      rw [hL, mem_filter] at h1; rw [hC, mem_filter] at h2; omega
    have d2 : Disjoint (L' ∪ C) R' := by
      rw [disjoint_left]; intro p h1 h2
      rw [hR, mem_filter] at h2
      rcases mem_union.1 h1 with h1 | h1
      · rw [hL, mem_filter] at h1; omega
      · rw [hC, mem_filter] at h1; omega
    rw [← card_union_of_disjoint d1, ← card_union_of_disjoint d2]
    congr 1
    ext p
    simp only [mem_union, hL, hC, hR, mem_filter]
    constructor
    · intro hp
      rcases lt_or_ge (a + y) p with h1 | h1
      · rcases lt_or_ge p (d + x) with h2 | h2
        · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
        · exact Or.inr ⟨hp, h2⟩
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
    · rintro ((h1 | h1) | h1) <;> exact h1.1
  -- adding an endpoint to a representation that avoids it
  have hext : ∀ e ∈ A, (e = a ∨ e = d) → ∀ p ∈ P, (e = a → a + y < p) → (e = d → p < d + x) →
      p + e ∈ S 3 A := by
    intro e he hee p hp h1 h2
    obtain ⟨u, hu, w, hw, huw, rfl, hxu, huy⟩ := hPmem p hp
    have hue : u ≠ e := by rcases hee with rfl | rfl <;> omega
    have hwe : w ≠ e := by
      intro h'
      rcases hee with h'' | h''
      · have := h1 h''; omega
      · have := h2 h''; omega
    exact mem_S_three.2 ⟨u, hu, w, hw, e, he, huw, hue, hwe, rfl⟩
  have h3low : ∀ Q : Finset ℤ, (Q = L' ∨ Q = R') →
      2 * C.card + Q.card ≤ W 3 A := by
    intro Q hQ
    set M := L'.image (· + d) ∪ R'.image (· + a) with hM
    have hMc : Q.card ≤ M.card := by
      rcases hQ with rfl | rfl
      · rw [← card_image_of_injective L' (add_left_injective d)]
        exact card_le_card subset_union_left
      · rw [← card_image_of_injective R' (add_left_injective a)]
        exact card_le_card subset_union_right
    have hMb : ∀ q ∈ M, a + d + x ≤ q ∧ q ≤ a + d + y := by
      intro q hq
      rcases mem_union.1 hq with hq | hq <;> obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      · rw [hL, mem_filter] at hp
        have := hPb p hp.1
        omega
      · rw [hR, mem_filter] at hp
        have := hPb p hp.1
        omega
    have d1 : Disjoint (C.image (· + a)) M := by
      rw [disjoint_left]
      intro q hq hq'
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      rw [hC, mem_filter] at hp
      have := hMb _ hq'
      omega
    have d2 : Disjoint (C.image (· + a) ∪ M) (C.image (· + d)) := by
      rw [disjoint_right]
      intro q hq hq'
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      rw [hC, mem_filter] at hp
      rcases mem_union.1 hq' with h' | h'
      · obtain ⟨p', hp', e⟩ := mem_image.1 h'
        rw [hC, mem_filter] at hp'
        omega
      · have := hMb _ h'
        omega
    have hsub : C.image (· + a) ∪ M ∪ C.image (· + d) ⊆ S 3 A := by
      refine union_subset (union_subset ?_ (union_subset ?_ ?_)) ?_ <;>
        intro q hq <;> obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      · rw [hC, mem_filter] at hp
        exact hext a haA (Or.inl rfl) p hp.1 (fun _ => hp.2.1) (fun h' => absurd h' had.ne)
      · rw [hL, mem_filter] at hp
        exact hext d hdA (Or.inr rfl) p hp.1 (fun h' => absurd h' had.ne') (fun _ => by omega)
      · rw [hR, mem_filter] at hp
        exact hext a haA (Or.inl rfl) p hp.1 (fun _ => by omega) (fun h' => absurd h' had.ne)
      · rw [hC, mem_filter] at hp
        exact hext d hdA (Or.inr rfl) p hp.1 (fun h' => absurd h' had.ne') (fun _ => hp.2.2)
    have := card_le_card hsub
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1,
      card_image_of_injective _ (add_left_injective a),
      card_image_of_injective _ (add_left_injective d)] at this
    unfold W
    omega
  have hLi : L'.card + W 2 A ≤ W 3 A + h x + h y + 1 := by
    refine le_trans (Nat.add_le_add_right (card_le_card fun p hp => ?_) _) (hinterval (a + x))
    rw [hL, mem_filter] at hp
    have := hPb p hp.1
    exact mem_filter.2 ⟨(mem_filter.1 hp.1).1, by omega, by omega⟩
  have hRi : R'.card + W 2 A ≤ W 3 A + h x + h y + 1 := by
    refine le_trans (Nat.add_le_add_right (card_le_card fun p hp => ?_) _) (hinterval (d + x))
    rw [hR, mem_filter] at hp
    have := hPb p hp.1
    exact mem_filter.2 ⟨(mem_filter.1 hp.1).1, by omega, by omega⟩
  have key : 5 * W 2 A ≤ 4 * W 3 A + 3 * (h x + h y) + 3 + 2 * Nat.choose (2 * t) 2 := by
    have h1 := h3low L' (Or.inl rfl)
    have h2 := h3low R' (Or.inr rfl)
    have h3 : P.card ≤ W 2 A := card_le_card (filter_subset _ _)
    omega
  have keyR : (5 : ℝ) * W 2 A ≤ 4 * W 3 A + 3 * ((h x : ℝ) + h y) + 3
      + 2 * Nat.choose (2 * t) 2 := by exact_mod_cast key
  have hhR : (h x : ℝ) + h y ≤ 2 * W 2 A / t := by
    rw [le_div_iff₀ (by exact_mod_cast ht), mul_comm]
    exact_mod_cast hhxy
  have e : (5 - 6 / (t : ℝ)) * W 2 A = 5 * W 2 A - 3 * (2 * W 2 A / t) := by ring
  rw [e]
  linarith

/-! ### The minimal ratio -/

/-- The minimum of `W (k+1) A / W k A` over sets of `n` integers. -/
noncomputable def minRatio (k n : ℕ) : ℝ :=
  sInf (Set.range fun A : {A : Finset ℤ // A.card = n} => (W (k + 1) A.1 : ℝ) / W k A.1)

lemma W_le_choose (k : ℕ) (A : Finset ℤ) : W k A ≤ A.card.choose k := by
  rw [W, S]
  exact card_image_le.trans_eq (card_powersetCard _ _)

lemma nonempty_card (n : ℕ) : Nonempty {A : Finset ℤ // A.card = n} :=
  ⟨⟨Ico (0 : ℤ) n, by simp⟩⟩

/-- The infimum defining `minRatio` is attained. -/
theorem exists_minRatio (k n : ℕ) :
    ∃ A : Finset ℤ, A.card = n ∧ (W (k + 1) A : ℝ) / W k A = minRatio k n := by
  have := nonempty_card n
  have hfin : (Set.range fun A : {A : Finset ℤ // A.card = n} =>
      (W (k + 1) A.1 : ℝ) / W k A.1).Finite := by
    refine Set.Finite.subset (((range (n.choose (k + 1) + 1) ×ˢ range (n.choose k + 1)).image
      (fun q : ℕ × ℕ => (q.1 : ℝ) / q.2)).finite_toSet) ?_
    rintro _ ⟨⟨A, hA⟩, rfl⟩
    rw [mem_coe, mem_image]
    refine ⟨(W (k + 1) A, W k A), mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩, rfl⟩
    · exact Nat.lt_succ_of_le (hA ▸ W_le_choose _ _)
    · exact Nat.lt_succ_of_le (hA ▸ W_le_choose _ _)
  obtain ⟨⟨A, hA⟩, h⟩ := (Set.range_nonempty _).csInf_mem hfin
  exact ⟨A, hA, h⟩

lemma minRatio_le (k : ℕ) (A : Finset ℤ) : minRatio k A.card ≤ (W (k + 1) A : ℝ) / W k A := by
  refine csInf_le ⟨0, ?_⟩ ⟨⟨A, rfl⟩, rfl⟩
  rintro _ ⟨B, rfl⟩
  positivity

lemma minRatio_nonneg (k n : ℕ) : 0 ≤ minRatio k n := by
  obtain ⟨A, _, h⟩ := exists_minRatio k n
  rw [← h]
  positivity

/-! ### The extremal examples -/

/-- The set `{-b} ∪ [0, b] ∪ {2b}`. -/
def sharp (b : ℤ) : Finset ℤ := insert (-b) (insert (2 * b) (Icc 0 b))

lemma mem_sharp {b u : ℤ} : u ∈ sharp b ↔ u = -b ∨ u = 2 * b ∨ (0 ≤ u ∧ u ≤ b) := by
  simp [sharp]

theorem sharp_counts {b : ℕ} (hb : 3 ≤ b) :
    (sharp b).card = b + 3 ∧ W 2 (sharp b) = 4 * b + 1 ∧ W 3 (sharp b) = 5 * b - 1 := by
  have h2 : S 2 (sharp b) = Icc (-(b : ℤ)) (3 * b) := by
    ext v
    rw [mem_S_two, mem_Icc]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      rw [mem_sharp] at hx hy
      omega
    · intro hv
      have pair : ∀ x y : ℤ, x ∈ sharp b → y ∈ sharp b → x ≠ y → x + y = v →
          ∃ x ∈ sharp b, ∃ y ∈ sharp b, x ≠ y ∧ x + y = v :=
        fun x y hx hy h1 h2 => ⟨x, hx, y, hy, h1, h2⟩
      rcases (show v ≤ 0 ∨ (1 ≤ v ∧ v ≤ b) ∨ (b < v ∧ v < 2 * b) ∨ 2 * (b : ℤ) ≤ v by omega)
        with h | h | h | h
      · exact pair (-b) (v + b) (mem_sharp.2 (by omega)) (mem_sharp.2 (by omega)) (by omega)
          (by ring)
      · exact pair 0 v (mem_sharp.2 (by omega)) (mem_sharp.2 (by omega)) (by omega) (by ring)
      · exact pair (v - b) b (mem_sharp.2 (by omega)) (mem_sharp.2 (by omega)) (by omega) (by ring)
      · exact pair (2 * b) (v - 2 * b) (mem_sharp.2 (by omega)) (mem_sharp.2 (by omega))
          (by omega) (by ring)
  have h3 : S 3 (sharp b) = Icc (1 - (b : ℤ)) (4 * b - 1) := by
    ext v
    rw [mem_S_three, mem_Icc]
    constructor
    · rintro ⟨x, hx, y, hy, z, hz, h1, h2, h3, rfl⟩
      rw [mem_sharp] at hx hy hz
      omega
    · intro hv
      have triple : ∀ x y z : ℤ, x ∈ sharp b → y ∈ sharp b → z ∈ sharp b → x ≠ y → x ≠ z →
          y ≠ z → x + y + z = v → ∃ x ∈ sharp b, ∃ y ∈ sharp b, ∃ z ∈ sharp b,
            x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x + y + z = v :=
        fun x y z hx hy hz h1 h2 h3 h4 => ⟨x, hx, y, hy, z, hz, h1, h2, h3, h4⟩
      -- two different elements of `[0, b]` with a given sum
      have two : ∀ s : ℤ, 1 ≤ s → s ≤ 2 * b - 1 → ∃ y z : ℤ, 0 ≤ y ∧ y < z ∧ z ≤ b ∧ y + z = s := by
        intro s h1 h2
        rcases le_or_gt s b with h | h
        · exact ⟨0, s, le_rfl, by omega, h, by ring⟩
        · exact ⟨s - b, b, by omega, by omega, le_rfl, by ring⟩
      rcases (show v ≤ b - 1 ∨ ((b : ℤ) ≤ v ∧ v ≤ 2 * b) ∨ 2 * (b : ℤ) + 1 ≤ v by omega)
        with h | h | h
      · obtain ⟨y, z, h1, h2, h3, h4⟩ := two (v + b) (by omega) (by omega)
        exact triple (-b) y z (mem_sharp.2 (by omega)) (mem_sharp.2 (by omega))
          (mem_sharp.2 (by omega)) (by omega) (by omega) (by omega) (by omega)
      · exact triple (-b) (2 * b) (v - b) (mem_sharp.2 (by omega)) (mem_sharp.2 (by omega))
          (mem_sharp.2 (by omega)) (by omega) (by omega) (by omega) (by ring)
      · obtain ⟨y, z, h1, h2, h3, h4⟩ := two (v - 2 * b) (by omega) (by omega)
        exact triple (2 * b) y z (mem_sharp.2 (by omega)) (mem_sharp.2 (by omega))
          (mem_sharp.2 (by omega)) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [sharp, card_insert_of_notMem, card_insert_of_notMem, Int.card_Icc]
    · omega
    · simp only [mem_Icc]; omega
    · simp only [mem_insert, mem_Icc]; omega
  · rw [W, h2, Int.card_Icc]; omega
  · rw [W, h3, Int.card_Icc]; omega

/-- Above, the minimum is at most `5/4` from six elements on. -/
lemma minRatio_two_le {n : ℕ} (hn : 6 ≤ n) : minRatio 2 n ≤ 5 / 4 := by
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 3 := ⟨n - 3, by omega⟩
  obtain ⟨h1, h2, h3⟩ := sharp_counts (b := b) (by omega)
  have := minRatio_le 2 (sharp b)
  rw [h1, h2, h3] at this
  refine this.trans ?_
  rw [div_le_iff₀ (by positivity), Nat.cast_sub (by omega)]
  push_cast
  linarith

lemma le_W_two (A : Finset ℤ) : A.card - 1 ≤ W 2 A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  rw [← card_erase_of_mem ha, W, ← card_image_of_injective _ (add_right_injective a)]
  refine card_le_card fun p hp => ?_
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
  rw [mem_erase] at hu
  exact mem_S_two.2 ⟨a, ha, u, hu.2, hu.1.symm, rfl⟩

/-- Below: the bound obtained from inequality (1). -/
lemma le_minRatio_two {n t : ℕ} (ht : 0 < t) (hn : 2 * t + 2 ≤ n) :
    5 / 4 - 3 / (2 * t) - (2 * (Nat.choose (2 * t) 2 : ℝ) + 3) / (4 * ((n : ℝ) - 1))
      ≤ minRatio 2 n := by
  obtain ⟨A, hA, h⟩ := exists_minRatio 2 n
  rw [← h]
  have h1 := pair_triple_bound A t ht (by omega)
  have h2 : (n : ℝ) - 1 ≤ W 2 A := by
    have h3 := le_W_two A
    have : n ≤ W 2 A + 1 := by omega
    have : (n : ℝ) ≤ W 2 A + 1 := by exact_mod_cast this
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hW : (0 : ℝ) < W 2 A := lt_of_lt_of_le hn1 h2
  set c : ℝ := 2 * (Nat.choose (2 * t) 2 : ℝ) + 3 with hc
  have hc0 : 0 ≤ c := by positivity
  have h3 : c / (4 * (W 2 A : ℝ)) ≤ c / (4 * ((n : ℝ) - 1)) := by gcongr
  have h4 : 5 / 4 - 3 / (2 * (t : ℝ)) - c / (4 * (W 2 A : ℝ)) ≤ (W 3 A : ℝ) / W 2 A := by
    rw [le_div_iff₀ hW]
    have e : (5 / 4 - 3 / (2 * (t : ℝ)) - c / (4 * (W 2 A : ℝ))) * W 2 A
        = ((5 - 6 / (t : ℝ)) * W 2 A - c) / 4 := by
      field_simp
      ring
    rw [e, hc]
    linarith
  linarith

/-- **The sharp asymptotic ratio.** The minimum of `W 3 A / W 2 A` over sets of `n` integers
tends to `5/4`. -/
theorem tendsto_min_ratio : Tendsto (fun n => minRatio 2 n) atTop (𝓝 (5 / 4)) := by
  rw [tendsto_order]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨t, ht⟩ := exists_nat_gt (3 / (5 / 4 - c))
    have hd : (0 : ℝ) < 5 / 4 - c := by linarith
    have ht0 : (0 : ℝ) < t := lt_trans (by positivity) ht
    have h1 : 3 / (2 * (t : ℝ)) < (5 / 4 - c) / 2 := by
      rw [div_lt_iff₀ hd] at ht
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have h2 : Tendsto (fun n : ℕ => (2 * (Nat.choose (2 * t) 2 : ℝ) + 3) / (4 * ((n : ℝ) - 1)))
        atTop (𝓝 0) := by
      refine Tendsto.const_div_atTop ?_ _
      refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) ?_
      exact tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
    filter_upwards [h2.eventually (gt_mem_nhds (half_pos hd)), eventually_ge_atTop (2 * t + 2)]
      with n hn hn'
    have := le_minRatio_two (n := n) (t := t) (by exact_mod_cast ht0) hn'
    linarith
  · filter_upwards [eventually_ge_atTop 6] with n hn
    exact lt_of_le_of_lt (minRatio_two_le hn) hc

/-- The error in the limit is `O(n^(-1/3))`, written without fractional powers. -/
theorem min_ratio_error {n : ℕ} (hn : 8 ≤ n) :
    0 ≤ 5 / 4 - minRatio 2 n ∧ (5 / 4 - minRatio 2 n) ^ 3 * n ≤ 512 := by
  have h0 : 0 ≤ 5 / 4 - minRatio 2 n := by
    have := minRatio_two_le (n := n) (by omega)
    linarith
  refine ⟨h0, ?_⟩
  set t := Nat.findGreatest (fun t => t ^ 3 ≤ n) n with ht
  have ht2 : 2 ≤ t := Nat.le_findGreatest (by omega) (by omega)
  have ht3 : t ^ 3 ≤ n :=
    Nat.findGreatest_spec (P := fun t => t ^ 3 ≤ n) (m := 2) (by omega) (by omega)
  have hlt : n < (t + 1) ^ 3 := by
    by_contra hcon
    have h1 : t + 1 ≤ n :=
      le_trans (Nat.le_self_pow (by norm_num) _) (not_lt.1 hcon)
    have := Nat.findGreatest_is_greatest (P := fun t => t ^ 3 ≤ n) (n := n) (k := t + 1)
      (by omega) h1
    omega
  have htn : 2 * t + 2 ≤ n := by
    have : 2 * t + 2 ≤ t ^ 3 := by
      have : 4 * t ≤ t ^ 3 := by
        rw [pow_succ]; exact Nat.mul_le_mul_right _ (by nlinarith)
      omega
    omega
  have hchoose : Nat.choose (2 * t) 2 ≤ 2 * t ^ 2 := by
    rw [Nat.choose_two_right]
    have : 2 * t * (2 * t - 1) ≤ 2 * t * (2 * t) := Nat.mul_le_mul_left _ (by omega)
    have e : 2 * t * (2 * t) = 4 * t ^ 2 := by ring
    omega
  have h1 := le_minRatio_two (n := n) (t := t) (by omega) htn
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have ht3R : (t : ℝ) ^ 3 ≤ n := by exact_mod_cast ht3
  have hcR : (Nat.choose (2 * t) 2 : ℝ) ≤ 2 * t ^ 2 := by exact_mod_cast hchoose
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2 * (Nat.choose (2 * t) 2 : ℝ) + 3) / (4 * ((n : ℝ) - 1)) ≤ 5 / (2 * t) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have h3 : (t : ℝ) ^ 3 ≤ 8 / 7 * ((n : ℝ) - 1) := by linarith
    have h4 : (6 : ℝ) * t ≤ 3 / 2 * t ^ 3 := by
      have : (4 : ℝ) ≤ t ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have h3 : 5 / 4 - minRatio 2 n ≤ 4 / t := by
    have e : 3 / (2 * (t : ℝ)) + 5 / (2 * t) = 4 / t := by field_simp; ring
    linarith
  have h4 : (n : ℝ) ≤ 8 * t ^ 3 := by
    have : n ≤ 8 * t ^ 3 := by
      have h1 : (t + 1) ^ 3 ≤ (2 * t) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have e : (2 * t) ^ 3 = 8 * t ^ 3 := by ring
      omega
    exact_mod_cast this
  calc (5 / 4 - minRatio 2 n) ^ 3 * n ≤ (4 / t) ^ 3 * (8 * t ^ 3) := by
        gcongr
    _ = 512 := by
        have : (t : ℝ) ≠ 0 := by positivity
        field_simp
        ring

end PetrovPairTripleSums
