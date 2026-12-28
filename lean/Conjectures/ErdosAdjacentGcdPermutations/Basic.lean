import Conjectures.ErdosAdjacentGcdPermutations.Join
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.SuccPred.PNat
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The liminf of adjacent gcds and the realization of labelled partitions

This file defines `L a`, the liminf of `gcd (a i) (a (i + 1)) / i`, and the supremum `gam` of `L`
over all permutations of the positive integers.  It turns cost bounds for a labelled partition into
bounds for `L` (Appendix B.2 of the written proof).
-/

namespace ErdosAdjacentGcdPermutations

open Finset Filter Topology
open scoped ENNReal

/-- The gcd of the values at positions `i` and `i + 1`. -/
def g (a : Equiv.Perm ℕ+) (i : ℕ+) : ℕ := Nat.gcd (a i : ℕ) (a (i + 1) : ℕ)

/-- `L a = liminf gcd (a i) (a (i + 1)) / i`, as an extended nonnegative real. -/
noncomputable def L (a : Equiv.Perm ℕ+) : ℝ≥0∞ :=
  liminf (fun i : ℕ+ => (g a i : ℝ≥0∞) / ((i : ℕ) : ℝ≥0∞)) atTop

/-- The best possible constant, `sup L a` over all permutations of the positive integers. -/
noncomputable def gam : ℝ≥0∞ := ⨆ a : Equiv.Perm ℕ+, L a

lemma ratio_eq (a : Equiv.Perm ℕ+) (i : ℕ+) :
    (g a i : ℝ≥0∞) / ((i : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((g a i : ℝ) / ((i : ℕ) : ℝ)) := by
  have hi : (0 : ℝ) < ((i : ℕ) : ℝ) := by exact_mod_cast i.pos
  rw [ENNReal.ofReal_div_of_pos hi, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

lemma le_L {a : Equiv.Perm ℕ+} {l : ℝ}
    (h : ∀ c : ℝ, 0 < c → c < l → ∀ᶠ i : ℕ+ in atTop, c * ((i : ℕ) : ℝ) ≤ g a i) :
    ENNReal.ofReal l ≤ L a := by
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨y, hxy, hy⟩ := exists_between hx
  have hyt : y ≠ ∞ := ne_top_of_lt hy
  have hy0 : 0 < y := lt_of_le_of_lt (zero_le) hxy
  have h1 : y.toReal < l := (ENNReal.lt_ofReal_iff_toReal_lt hyt).1 hy
  refine lt_of_lt_of_le hxy (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [h _ (ENNReal.toReal_pos hy0.ne' hyt) h1] with i hi
  have hi0 : (0 : ℝ) < ((i : ℕ) : ℝ) := by exact_mod_cast i.pos
  rw [ratio_eq, ← ENNReal.ofReal_toReal hyt]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hi0).2 hi)

lemma eventually_of_lt_L {a : Equiv.Perm ℕ+} {c : ℝ} (h : ENNReal.ofReal c < L a) :
    ∀ᶠ i : ℕ+ in atTop, c * ((i : ℕ) : ℝ) < g a i := by
  filter_upwards [eventually_lt_of_lt_liminf h] with i hi
  have hi0 : (0 : ℝ) < ((i : ℕ) : ℝ) := by exact_mod_cast i.pos
  rw [ratio_eq] at hi
  exact (lt_div_iff₀ hi0).1 (ENNReal.ofReal_lt_ofReal_iff'.1 hi).1

lemma L_le {a : Equiv.Perm ℕ+} {l : ℝ}
    (h : ∀ c : ℝ, l < c → ∃ᶠ i : ℕ+ in atTop, (g a i : ℝ) ≤ c * ((i : ℕ) : ℝ)) (hl : 0 ≤ l) :
    L a ≤ ENNReal.ofReal l := by
  refine le_of_forall_gt fun x hx => ?_
  obtain ⟨y, hy, hyx⟩ := exists_between hx
  have hyt : y ≠ ∞ := ne_top_of_lt hyx
  have h1 : l < y.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hl hyt).1 hy
  refine lt_of_le_of_lt (liminf_le_of_frequently_le' ?_) hyx
  refine (h _ h1).mono fun i hi => ?_
  have hi0 : (0 : ℝ) < ((i : ℕ) : ℝ) := by exact_mod_cast i.pos
  rw [ratio_eq, ← ENNReal.ofReal_toReal hyt]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hi0).2 hi)

namespace Part

variable {P : Part} {Z : Set ℕ} {a : ℕ → ℕ}

/-- The permutation of the positive integers given by a listing. -/
lemma Spec.exists_perm (h : P.Spec Z a) :
    ∃ π : Equiv.Perm ℕ+, (∀ i : ℕ+, (π i : ℕ) = a ((i : ℕ) - 1)) ∧
      ∀ i : ℕ+, g π i = Nat.gcd (a ((i : ℕ) - 1)) (a ((i : ℕ) - 1 + 1)) := by
  let f : ℕ+ → ℕ+ := fun i => ⟨a ((i : ℕ) - 1), h.pos _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have := h.inj (congrArg PNat.val hij)
      have h1 := i.pos
      have h2 := j.pos
      exact PNat.eq (by omega)
    · intro n
      obtain ⟨i, hi⟩ := h.surj n n.pos
      exact ⟨⟨i + 1, by omega⟩, PNat.eq (by simpa [f] using hi)⟩
  refine ⟨Equiv.ofBijective f hf, fun i => rfl, fun i => ?_⟩
  have h1 := i.pos
  change Nat.gcd (a ((i : ℕ) - 1)) (a (((i + 1 : ℕ+) : ℕ) - 1)) = _
  rw [PNat.add_coe, PNat.one_coe, Nat.sub_add_cancel h1, Nat.add_sub_cancel]

lemma H_mono (P : Part) {u v : ℕ} (h : u ≤ v) : P.H u ≤ P.H v := by
  refine Finset.sum_le_sum_of_subset fun n hn => ?_
  rw [mem_low] at hn ⊢
  exact ⟨hn.1, hn.2.trans h⟩

/-- A cost bound `H u ≤ (D + ε) u` for large `u` gives `L ≥ 1 / D`. -/
lemma Spec.le_L (h : P.Spec Z a) {π : Equiv.Perm ℕ+}
    (hπ : ∀ i : ℕ+, g π i = Nat.gcd (a ((i : ℕ) - 1)) (a ((i : ℕ) - 1 + 1))) {D : ℝ} (hD : 0 < D)
    (hH : ∀ D' > D, ∀ᶠ u : ℕ in atTop, (P.H u : ℝ) ≤ D' * u) :
    ENNReal.ofReal (1 / D) ≤ L π := by
  refine ErdosAdjacentGcdPermutations.le_L fun c hc hcl => ?_
  have h1 : D < 1 / c := (lt_div_iff₀ hc).2 (by
    have := (lt_div_iff₀ hD).1 hcl
    linarith)
  obtain ⟨u₀, hu⟩ := eventually_atTop.1 (hH _ h1)
  have h2 : ∀ᶠ i : ℕ+ in atTop, P.H u₀ < (i : ℕ) := by
    filter_upwards [eventually_ge_atTop (⟨P.H u₀ + 1, by omega⟩ : ℕ+)] with i hi
    have : P.H u₀ + 1 ≤ (i : ℕ) := hi
    omega
  filter_upwards [h2] with i hi
  obtain ⟨t, ht, hit⟩ := h.edge ((i : ℕ) - 1)
  rw [Nat.sub_add_cancel i.pos] at hit
  have h3 : u₀ ≤ t := by
    by_contra hlt
    have := P.H_mono (u := t) (v := u₀) (by omega)
    omega
  have h4 := hu t h3
  have h5 : ((i : ℕ) : ℝ) ≤ 1 / c * t := le_trans (by exact_mod_cast hit) h4
  have h6 : c * ((i : ℕ) : ℝ) ≤ t := by
    calc c * ((i : ℕ) : ℝ) ≤ c * (1 / c * t) := by gcongr
      _ = t := by field_simp
  rw [hπ i]
  exact h6.trans (by exact_mod_cast ht)

/-- The reserve used below: the factorials `n!` with `n ≥ 10`. -/
def Zf : Set ℕ := {z | ∃ n, 10 ≤ n ∧ z = n.factorial}

lemma sq_le_factorial {n : ℕ} (hn : 4 ≤ n) : n * n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    nlinarith

lemma Zf_pos : ∀ z ∈ Zf, 0 < z := by
  rintro _ ⟨n, -, rfl⟩
  exact n.factorial_pos

lemma Zf_supply (m N : ℕ) (hm : 0 < m) : ∃ z ∈ Zf, N < z ∧ m ∣ z := by
  refine ⟨(m + N + 10).factorial, ⟨_, by omega, rfl⟩, ?_, Nat.dvd_factorial hm (by omega)⟩
  have := Nat.self_le_factorial (m + N + 10)
  omega

/-- There are at most `√u` reserved factorials up to `u`. -/
lemma card_Zf (S : Finset ℕ) (u : ℕ) (hS : ∀ z ∈ S, z ∈ Zf ∧ z ≤ u) : #S ≤ Nat.sqrt u := by
  have : S ⊆ (Icc 1 (Nat.sqrt u)).image Nat.factorial := by
    intro z hz
    obtain ⟨⟨n, hn, rfl⟩, hu⟩ := hS z hz
    refine mem_image_of_mem _ (mem_Icc.2 ⟨by omega, Nat.le_sqrt.2 ?_⟩)
    exact (sq_le_factorial (by omega)).trans hu
  calc #S ≤ #((Icc 1 (Nat.sqrt u)).image Nat.factorial) := card_le_card this
    _ ≤ #(Icc 1 (Nat.sqrt u)) := card_image_le
    _ = Nat.sqrt u := by simp

lemma sqrt_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ u : ℕ in atTop, (Nat.sqrt u : ℝ) ≤ ε * u := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop (K * K)] with u hu
  have h1 : K ≤ Nat.sqrt u := Nat.le_sqrt.2 hu
  have h2 : ((Nat.sqrt u : ℕ) : ℝ) * Nat.sqrt u ≤ u := by exact_mod_cast Nat.sqrt_le u
  have h3 : (1 / ε : ℝ) ≤ Nat.sqrt u := hK.le.trans (by exact_mod_cast h1)
  have h4 : 1 ≤ ε * Nat.sqrt u := by
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ ≤ _ := by gcongr
  calc (Nat.sqrt u : ℝ) = 1 * Nat.sqrt u := (one_mul _).symm
    _ ≤ (ε * Nat.sqrt u) * Nat.sqrt u := by gcongr
    _ ≤ ε * u := by rw [mul_assoc]; gcongr

/-- If the cost has the exact density `α` and infinitely many edges inside blocks have gcd equal
to the label, then the lower bound of `Spec.le_L` is attained. -/
lemma Spec.L_le (h : P.Spec Zf a) (hZ : P.Reserve Zf) {π : Equiv.Perm ℕ+}
    (hπ : ∀ i : ℕ+, g π i = Nat.gcd (a ((i : ℕ) - 1)) (a ((i : ℕ) - 1 + 1))) {α : ℝ} (hα : 0 < α)
    (hH : ∀ α' < α, ∀ᶠ u : ℕ in atTop, α' * u ≤ (P.H u : ℝ))
    (hT : ∀ N, ∃ n, N < P.lab n ∧ 0 < n ∧ n ∉ Zf ∧ P.nxt n ≠ 0 ∧ Nat.gcd n (P.nxt n) = P.lab n) :
    L π ≤ ENNReal.ofReal (1 / α) := by
  refine ErdosAdjacentGcdPermutations.L_le (fun c hcl => ?_) (by positivity)
  have hc : 0 < c := lt_trans (by positivity) hcl
  have h1 : 1 / c < α := (div_lt_iff₀ hc).2 (by
    have := (div_lt_iff₀ hα).1 hcl
    linarith)
  obtain ⟨β, hβ1, hβ2⟩ := exists_between h1
  have hβ : 0 < β := lt_trans (by positivity) hβ1
  set ε := (β - 1 / c) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨u₀, hu⟩ := eventually_atTop.1 ((hH _ hβ2).and (sqrt_small hε0))
  obtain ⟨K, hK⟩ := exists_nat_gt ((β + 1) / ε)
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨n, hn, hn0, hnZ, hnx, hng⟩ := hT (u₀ + K + ⌈c * ((N : ℕ) : ℝ)⌉₊ + 1)
  obtain ⟨i, rfl⟩ := h.surj n hn0
  obtain ⟨V, C, -, hC, hV, hlow, -, -, hnext, hcost⟩ := h.before i hnZ
  set t := P.lab (a i) with ht
  rw [ite_eq_right hnx] at hcost
  -- compare with the cost of all smaller labels
  have h2 : P.H (t - 1) ≤ i + 1 + 2 * Nat.sqrt t := by
    have hsub : P.low (t - 1) ⊆ V ∪ (P.low (t - 1)).filter (· ∈ C) := by
      intro v hv
      have hv' := P.mem_low.1 hv
      rcases mem_union.1 (hlow v hv'.1 (by omega)) with h' | h'
      · exact mem_union_left _ h'
      · exact mem_union_right _ (mem_filter.2 ⟨hv, h'⟩)
    have h3 : #((P.low (t - 1)).filter (· ∈ C)) ≤ Nat.sqrt t := by
      refine card_Zf _ _ fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      have := P.mem_low.1 hz1
      rw [hZ.lab z (hC z hz2)] at this
      exact ⟨hC z hz2, by omega⟩
    calc P.H (t - 1) ≤ ∑ v ∈ V ∪ (P.low (t - 1)).filter (· ∈ C), P.w v :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ v ∈ V, P.w v + ∑ v ∈ (P.low (t - 1)).filter (· ∈ C), P.w v := by
          rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
      _ ≤ (i + 1) + 2 * Nat.sqrt t := by
          have h4 : ∑ v ∈ (P.low (t - 1)).filter (· ∈ C), P.w v ≤ Nat.sqrt t * 2 :=
            (Finset.sum_le_card_nsmul _ _ 2 fun v _ => P.w_le v).trans
              (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h3)
          omega
  have h3 := (hu (t - 1) (by omega)).1
  have h4 := (hu t (by omega)).2
  have h5 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h6 : (P.H (t - 1) : ℝ) ≤ (i + 1 : ℕ) + 2 * Nat.sqrt t := by exact_mod_cast h2
  have h7 : (β + 1) ≤ ε * t := by
    have h8 : (K : ℝ) ≤ t := by exact_mod_cast (by omega : K ≤ t)
    have := (div_lt_iff₀ hε0).1 (hK.trans_le h8)
    linarith
  rw [h5] at h3
  have h8 : 1 / c * t ≤ ((i + 1 : ℕ) : ℝ) := by
    have : 1 / c = β - 4 * ε := by rw [hε]; ring
    rw [this]
    nlinarith
  have h9 : (t : ℝ) ≤ c * ((i + 1 : ℕ) : ℝ) := by
    calc (t : ℝ) = c * (1 / c * t) := by field_simp
      _ ≤ _ := by gcongr
  refine ⟨Nat.succPNat i, ?_, ?_⟩
  · have h10 : c * ((N : ℕ) : ℝ) ≤ c * ((i + 1 : ℕ) : ℝ) := by
      refine le_trans ((Nat.le_ceil _).trans ?_) h9
      exact_mod_cast (by omega : ⌈c * ((N : ℕ) : ℝ)⌉₊ ≤ t)
    have h11 := le_of_mul_le_mul_left h10 hc
    have h12 : (N : ℕ) ≤ i + 1 := by exact_mod_cast h11
    exact h12
  · rw [hπ]
    simp only [Nat.succPNat_coe, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [hnext hnx, hng]
    exact h9

/-- Cut every block at the reserved factorials, which become singletons. -/
noncomputable def split (P : Part) : Part := by
  classical
  exact
  { nxt := fun n => if n ∈ Zf ∨ P.nxt n ∈ Zf then 0 else P.nxt n
    lab := fun n => if n ∈ Zf then n else P.lab n
    rk := P.rk
    zero := by simp [P.zero]
    inj := by
      intro m n h1 h2
      split_ifs at h1 h2
      · exact absurd rfl h1
      · exact absurd rfl h1
      · exact absurd h2 h1
      · exact P.inj m n h1 h2
    rk_nxt := by
      intro n h
      split_ifs at h ⊢
      · exact absurd rfl h
      · exact P.rk_nxt n h
    lab_nxt := by
      intro n h
      by_cases hc : n ∈ Zf ∨ P.nxt n ∈ Zf
      · exact absurd (ite_eq_left hc) h
      · rw [ite_eq_right hc] at h ⊢
        rw [not_or] at hc
        rw [ite_eq_right hc.1, ite_eq_right hc.2]
        exact P.lab_nxt n h
    gcd_ge := by
      intro n hn h
      by_cases hc : n ∈ Zf ∨ P.nxt n ∈ Zf
      · exact absurd (ite_eq_left hc) h
      · rw [ite_eq_right hc] at h ⊢
        rw [not_or] at hc
        rw [ite_eq_right hc.1]
        exact P.gcd_ge n hn h
    lab_le := by
      intro n hn
      split_ifs
      · exact le_rfl
      · exact P.lab_le n hn
    fin := by
      intro u
      refine ((P.fin u).union (Set.finite_Iic u)).subset fun n hn => ?_
      obtain ⟨h0, h1⟩ := hn
      split_ifs at h1
      · exact Or.inr h1
      · exact Or.inl ⟨h0, h1⟩ }

lemma split_reserve (P : Part) : P.split.Reserve Zf where
  pos := Zf_pos
  last z hz := ite_eq_left (Or.inl hz)
  first z hz n h := by
    simp only [split] at h
    split_ifs at h with hc
    · exact absurd (Zf_pos z hz) (by omega)
    · exact hc (Or.inr (h ▸ hz))
  lab z hz := ite_eq_left hz
  supply := fun m N hm => Zf_supply m N hm

lemma split_H (P : Part) (u : ℕ) : P.split.H u ≤ P.H u + 2 * Nat.sqrt u := by
  classical
  have h1 : P.split.low u ⊆
      (P.low u).filter (· ∉ Zf) ∪ (P.split.low u).filter (· ∈ Zf) := by
    intro n hn
    by_cases hz : n ∈ Zf
    · exact mem_union_right _ (mem_filter.2 ⟨hn, hz⟩)
    · refine mem_union_left _ (mem_filter.2 ⟨?_, hz⟩)
      rw [mem_low] at hn ⊢
      simpa [split, hz] using hn
  have h2 : ∑ n ∈ (P.split.low u).filter (· ∈ Zf), P.split.w n ≤ 2 * Nat.sqrt u := by
    refine (Finset.sum_le_card_nsmul _ _ 2 fun v _ => P.split.w_le v).trans ?_
    rw [smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left _ (card_Zf _ _ fun z hz => ?_)
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    have := (P.split.mem_low.1 hz1).2
    rw [P.split_reserve.lab z hz2] at this
    exact ⟨hz2, this⟩
  have h3 : ∀ n ∈ (P.low u).filter (· ∉ Zf),
      P.split.w n ≤ P.w n + (if P.nxt n ∈ Zf then 1 else 0) := by
    intro n hn
    have hz := (mem_filter.1 hn).2
    simp only [w, split, hz, false_or]
    split_ifs <;> omega
  have h4 : ∑ n ∈ (P.low u).filter (· ∉ Zf), (if P.nxt n ∈ Zf then 1 else 0) ≤
      ∑ n ∈ (P.low u).filter (¬ · ∉ Zf), P.w n := by
    rw [← Finset.card_filter]
    calc _ ≤ #((P.low u).filter (¬ · ∉ Zf)) := by
          refine Finset.card_le_card_of_injOn P.nxt (fun n hn => ?_) fun m hm n hn hmn => ?_
          · obtain ⟨hn1, hn2⟩ := mem_filter.1 hn
            have hn3 := P.mem_low.1 (mem_filter.1 hn1).1
            have hn4 := Zf_pos _ hn2
            refine mem_filter.2 ⟨P.mem_low.2 ⟨hn4, ?_⟩, not_not.2 hn2⟩
            rw [P.lab_nxt n (by omega)]
            exact hn3.2
          · have := Zf_pos _ (mem_filter.1 hm).2
            exact P.inj m n (by omega) hmn
      _ = ∑ n ∈ (P.low u).filter (¬ · ∉ Zf), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun n _ => P.w_pos n
  calc P.split.H u ≤ _ := Finset.sum_le_sum_of_subset h1
    _ ≤ ∑ n ∈ (P.low u).filter (· ∉ Zf), P.split.w n
        + ∑ n ∈ (P.split.low u).filter (· ∈ Zf), P.split.w n := by
          rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
    _ ≤ (∑ n ∈ (P.low u).filter (· ∉ Zf), P.w n
          + ∑ n ∈ (P.low u).filter (¬ · ∉ Zf), P.w n) + 2 * Nat.sqrt u := by
          have := Finset.sum_le_sum h3
          rw [Finset.sum_add_distrib] at this
          omega
    _ = P.H u + 2 * Nat.sqrt u := by rw [Finset.sum_filter_add_sum_filter_not]; rfl

/-- **Appendix B.2.**  A labelled partition of the positive integers whose cost satisfies
`limsup H u / u ≤ D` can be realized by a permutation with `L ≥ 1 / D`. -/
theorem realize (P : Part) {D : ℝ} (hD : 0 < D)
    (hH : ∀ D' > D, ∀ᶠ u : ℕ in atTop, (P.H u : ℝ) ≤ D' * u) :
    ∃ π : Equiv.Perm ℕ+, ENNReal.ofReal (1 / D) ≤ L π := by
  obtain ⟨a, ha⟩ := join P.split_reserve
  obtain ⟨π, -, hπ⟩ := ha.exists_perm
  refine ⟨π, ha.le_L hπ hD fun D' hD' => ?_⟩
  obtain ⟨β, hβ1, hβ2⟩ := exists_between hD'
  filter_upwards [hH β hβ1, sqrt_small (show 0 < (D' - β) / 2 by linarith)] with u h1 h2
  have h3 : (P.split.H u : ℝ) ≤ P.H u + 2 * Nat.sqrt u := by exact_mod_cast P.split_H u
  nlinarith

end Part

end ErdosAdjacentGcdPermutations
