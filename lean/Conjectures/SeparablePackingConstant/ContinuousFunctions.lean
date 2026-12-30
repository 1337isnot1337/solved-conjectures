import Conjectures.SeparablePackingConstant.Engine
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.Pairing

/-!
# The metrisable case of Problem 7.3

Proposition 6.1 of `PROOF.md`: `γ*(C(K)) = 1` for every nonempty compact metrisable space `K`.
-/

namespace SeparablePackingConstant

open Set L1SumsPackingConstant

/-- A maximal `r`-separated subset of a compact set. -/
theorem exists_net {K : Type*} [MetricSpace K] {A : Set K} (hA : IsCompact A) {r : ℝ}
    (hr : 0 < r) : ∃ Q : Finset K, (∀ q ∈ Q, q ∈ A) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → r ≤ dist p q) ∧ ∀ a ∈ A, ∃ q ∈ Q, dist a q < r := by
  classical
  by_contra! h
  have hbig : ∀ n : ℕ, ∃ Q : Finset K, Q.card = n ∧ (∀ q ∈ Q, q ∈ A) ∧
      ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → r ≤ dist p q := by
    intro n
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨Q, hn, hQA, hQ⟩ := ih
      obtain ⟨a, ha, hfar⟩ := h Q hQA hQ
      have haQ : a ∉ Q := fun h' => by have := hfar a h'; rw [dist_self] at this; linarith
      refine ⟨insert a Q, by rw [Finset.card_insert_of_notMem haQ, hn], ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        exacts [ha, hQA q hq]
      · intro p hp q hq hne
        rcases Finset.mem_insert.1 hp with h1 | h1 <;> rcases Finset.mem_insert.1 hq with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1]; exact hfar q h2
        · rw [h2, dist_comm]; exact hfar p h1
        · exact hQ p h1 q h2 hne
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact hA (half_pos hr)
  obtain ⟨Q, hcard, hQA, hQ⟩ := hbig (ht.toFinset.card + 1)
  have hf : ∀ q ∈ Q, ∃ c ∈ ht.toFinset, dist q c < r / 2 := fun q hq => by
    obtain ⟨c, hc, hqc⟩ := mem_iUnion₂.1 (hcov (hQA q hq))
    exact ⟨c, ht.mem_toFinset.2 hc, hqc⟩
  choose! f hft hfd using hf
  obtain ⟨p, hp, q, hq, hne, hpq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by omega : ht.toFinset.card < Q.card) hft
  have h1 := hfd p hp
  have h2 := hfd q hq
  rw [← hpq] at h2
  linarith [hQ p hp q hq hne, dist_triangle_right p q (f p)]

theorem exists_even (a : ℝ) : ∃ n : ℤ, |a - 2 * n| ≤ 1 := by
  refine ⟨round (a / 2), ?_⟩
  have := abs_sub_round (a / 2)
  rw [abs_le] at this ⊢
  constructor <;> linarith

variable {K : Type*} [TopologicalSpace K]

/-- The invariant of the construction. Nonzero members of `G` are large at some point of `P`, and
members of `G` approximate every function up to `1` on `P`. -/
def Good (P : Set K) (G : AddSubgroup C(K, ℝ)) : Prop :=
  (∀ g ∈ G, g ≠ 0 → ∃ p ∈ P, 2 ≤ |g p|) ∧ ∀ y : C(K, ℝ), ∃ g ∈ G, ∀ p ∈ P, |y p - g p| ≤ 1

theorem good_empty : Good (∅ : Set K) ⊥ :=
  ⟨fun g hg h => absurd (AddSubgroup.mem_bot.1 hg) h, fun _ => ⟨0, zero_mem _, by simp⟩⟩

/-- Adding functions `ψ q`, for `q` in a finite set `Q`, that vanish on `P` and satisfy
`ψ q q' = δ_{qq'}` on `Q`, with even integer coefficients. -/
theorem Good.extend [DecidableEq K] {P : Set K} {G : AddSubgroup C(K, ℝ)} (h : Good P G)
    (Q : Finset K) (ψ : K → C(K, ℝ)) (hP : ∀ q ∈ Q, ∀ p ∈ P, ψ q p = 0)
    (hQ : ∀ q ∈ Q, ∀ q' ∈ Q, ψ q q' = if q = q' then 1 else 0) :
    ∃ G' : AddSubgroup C(K, ℝ), G ≤ G' ∧ Good (P ∪ Q) G' ∧
      ∀ g ∈ G, ∀ n : K → ℤ, g + ∑ q ∈ Q, (2 * (n q) : ℝ) • ψ q ∈ G' := by
  have hsum : ∀ (n : K → ℤ) x, (∑ q ∈ Q, (2 * (n q) : ℝ) • ψ q : C(K, ℝ)) x =
      ∑ q ∈ Q, (2 * (n q) : ℝ) * ψ q x := fun n x => by
    simp [ContinuousMap.sum_apply]
  have hsP : ∀ (n : K → ℤ), ∀ p ∈ P, (∑ q ∈ Q, (2 * (n q) : ℝ) • ψ q : C(K, ℝ)) p = 0 := by
    intro n p hp
    rw [hsum]; exact Finset.sum_eq_zero fun q hq => by rw [hP q hq p hp, mul_zero]
  have hsQ : ∀ (n : K → ℤ), ∀ q ∈ Q, (∑ q ∈ Q, (2 * (n q) : ℝ) • ψ q : C(K, ℝ)) q = 2 * n q := by
    intro n q hq
    rw [hsum, Finset.sum_eq_single_of_mem q hq fun q' hq' hne => by
      rw [hQ q' hq' q hq, ite_eq_right hne, mul_zero], hQ q hq q hq, ite_eq_left rfl, mul_one]
  refine ⟨{ carrier := {f | ∃ g ∈ G, ∃ n : K → ℤ, f = g + ∑ q ∈ Q, (2 * (n q) : ℝ) • ψ q}
            zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
            add_mem' := ?_
            neg_mem' := ?_ }, ?_, ⟨?_, ?_⟩, ?_⟩
  · rintro _ _ ⟨g, hg, n, rfl⟩ ⟨g', hg', n', rfl⟩
    refine ⟨g + g', add_mem hg hg', n + n', ?_⟩
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← add_smul]; congr 1; push_cast [Pi.add_apply]; ring
  · rintro _ ⟨g, hg, n, rfl⟩
    refine ⟨-g, neg_mem hg, -n, ?_⟩
    rw [neg_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← neg_smul]; congr 1; push_cast [Pi.neg_apply]; ring
  · exact fun g hg => ⟨g, hg, 0, by simp⟩
  · rintro _ ⟨g, hg, n, rfl⟩ hne
    by_cases hg0 : g = 0
    · subst hg0
      obtain ⟨q, hq, hn⟩ : ∃ q ∈ Q, n q ≠ 0 := by
        by_contra! hz
        exact hne (by rw [zero_add]; exact Finset.sum_eq_zero fun q hq => by simp [hz q hq])
      refine ⟨q, Or.inr hq, ?_⟩
      rw [zero_add, hsQ n q hq, abs_mul, abs_two]
      have : (1 : ℝ) ≤ |(n q : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      linarith
    · obtain ⟨p, hp, h2⟩ := h.1 g hg hg0
      refine ⟨p, Or.inl hp, ?_⟩
      rwa [ContinuousMap.add_apply, hsP n p hp, add_zero]
  · intro y
    obtain ⟨g, hg, hgP⟩ := h.2 y
    choose n hn using fun q => exists_even (y q - g q)
    refine ⟨_, ⟨g, hg, n, rfl⟩, ?_⟩
    rintro p (hp | hp)
    · rw [ContinuousMap.add_apply, hsP n p hp, add_zero]; exact hgP p hp
    · rw [ContinuousMap.add_apply, hsQ n p hp, ← sub_sub]; exact hn p
  · exact fun g hg n => ⟨g, hg, n, rfl⟩

variable [CompactSpace K]

/-- One stage of the construction. -/
theorem Good.step [TopologicalSpace.MetrizableSpace K] {P : Set K} {G : AddSubgroup C(K, ℝ)}
    (h : Good P G) (x : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P' G', P ⊆ P' ∧ G ≤ G' ∧ Good P' G' ∧ ∃ g ∈ G', ‖x - g‖ ≤ 1 + ε := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric K
  obtain ⟨g, hg, hgP⟩ := h.2 x
  set y := x - g with hy
  have hyP : ∀ p ∈ P, |y p| ≤ 1 := hgP
  set A := {q | 1 + ε ≤ |y q|} with hA
  have hAc : IsCompact A := (isClosed_le continuous_const (by fun_prop)).isCompact
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · refine ⟨P, G, Subset.rfl, le_rfl, h, g, hg, ?_⟩
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro q
    by_contra! hq
    exact (hAe ▸ (show q ∈ A from hq.le) : q ∈ (∅ : Set K))
  obtain ⟨r, hr, hyr⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous y.continuous) ε hε
  obtain ⟨Q, hQA, hQsep, hQcov⟩ := exists_net hAc hr
  let β : K → C(K, ℝ) := fun q => ⟨fun p => max 0 (1 - dist p q / r), by fun_prop⟩
  have hβ0 : ∀ q p, 0 ≤ β q p := fun q p => le_max_left _ _
  have hβfar : ∀ q p, r ≤ dist p q → β q p = 0 := fun q p hpq => by
    refine max_eq_left ?_
    have : 1 ≤ dist p q / r := by rwa [le_div_iff₀ hr, one_mul]
    linarith
  have hβnear : ∀ q p, dist p q < r → 0 < β q p := fun q p hpq => by
    refine lt_max_of_lt_right ?_
    have : dist p q / r < 1 := by rwa [div_lt_one hr]
    linarith
  have hβself : ∀ q, β q q = 1 := fun q => by simp [β]
  let S : C(K, ℝ) := ∑ q ∈ Q, β q
  have hS : ∀ p, S p = ∑ q ∈ Q, β q p := fun p => by simp [S, ContinuousMap.sum_apply]
  have hS0 : ∀ p, 0 ≤ S p := fun p => by rw [hS]; exact Finset.sum_nonneg fun q _ => hβ0 q p
  obtain ⟨a, ha, hamin⟩ := hAc.exists_isMinOn hAne S.continuous.continuousOn
  set μ := S a with hμ
  have hμ0 : 0 < μ := by
    obtain ⟨q, hq, hqa⟩ := hQcov a ha
    rw [hμ, hS]
    exact Finset.sum_pos' (fun q _ => hβ0 q a) ⟨q, hq, hβnear q a hqa⟩
  have hSQ : ∀ q ∈ Q, S q = 1 := fun q hq => by
    rw [hS, Finset.sum_eq_single_of_mem q hq fun q' hq' hne =>
      hβfar q' q (hQsep q hq q' hq' hne.symm), hβself]
  have hμ1 : μ ≤ 1 := by
    obtain ⟨q, hq, -⟩ := hQcov a ha
    rw [← hSQ q hq]; exact hamin (hQA q hq)
  have hmax : ∀ p, 0 < max (S p) μ := fun p => lt_max_of_lt_right hμ0
  let ψ : K → C(K, ℝ) := fun q => ⟨fun p => β q p / max (S p) μ, by
    refine Continuous.div (β q).continuous (S.continuous.max continuous_const)
      fun p => (hmax p).ne'⟩
  have hψ : ∀ q p, ψ q p = β q p / max (S p) μ := fun _ _ => rfl
  obtain ⟨G', hGG', hG', hmem⟩ := h.extend Q ψ (by
    intro q hq p hp
    have hfar : r ≤ dist p q := by
      by_contra! hlt
      have h1 := hyr hlt
      rw [Real.dist_eq] at h1
      have h2 : 1 + ε ≤ |y q| := hQA q hq
      have h3 := abs_sub_abs_le_abs_sub (y q) (y p)
      rw [abs_sub_comm] at h3
      linarith [hyP p hp]
    rw [hψ, hβfar q p hfar, zero_div]) (by
    intro q hq q' hq'
    rw [hψ, hSQ q' hq', max_eq_left hμ1, div_one]
    split_ifs with hqq
    · rw [hqq, hβself]
    · exact hβfar q q' (hQsep q' hq' q hq (Ne.symm hqq)))
  choose n hn using fun q => exists_even (y q)
  refine ⟨P ∪ Q, G', subset_union_left, hGG', hG', _, hmem g hg n, ?_⟩
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro p
  have hψ0 : ∀ q, 0 ≤ ψ q p := fun q => div_nonneg (hβ0 q p) (hmax p).le
  have hψs : ∑ q ∈ Q, ψ q p = S p / max (S p) μ := by
    simp only [hψ, ← Finset.sum_div, ← hS]
  have hψ1 : ∑ q ∈ Q, ψ q p ≤ 1 := by
    rw [hψs, div_le_one (hmax p)]; exact le_max_left _ _
  have e : (x - (g + ∑ q ∈ Q, (2 * (n q) : ℝ) • ψ q)) p =
      ∑ q ∈ Q, ψ q p * (y p - 2 * n q) + (1 - ∑ q ∈ Q, ψ q p) * y p := by
    have : (∑ q ∈ Q, (2 * (n q) : ℝ) • ψ q : C(K, ℝ)) p = ∑ q ∈ Q, ψ q p * (2 * n q) := by
      simp [ContinuousMap.sum_apply, mul_comm]
    rw [ContinuousMap.sub_apply, ContinuousMap.add_apply, this]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy, ContinuousMap.sub_apply]
    ring
  rw [e, Real.norm_eq_abs]
  have h1 : |∑ q ∈ Q, ψ q p * (y p - 2 * n q)| ≤ ∑ q ∈ Q, ψ q p * (1 + ε) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    rw [abs_mul, abs_of_nonneg (hψ0 q)]
    by_cases hd : dist p q < r
    · have h1 := hyr hd
      rw [Real.dist_eq] at h1
      have h2 := abs_add_le (y p - y q) (y q - 2 * n q)
      rw [sub_add_sub_cancel] at h2
      have := hψ0 q
      gcongr
      linarith [hn q]
    · rw [hψ, hβfar q p (not_lt.1 hd)]; simp
  have h2 : |(1 - ∑ q ∈ Q, ψ q p) * y p| ≤ (1 - ∑ q ∈ Q, ψ q p) * (1 + ε) := by
    by_cases hp : p ∈ A
    · have : ∑ q ∈ Q, ψ q p = 1 := by
        rw [hψs, max_eq_left (hamin hp), div_self (hμ0.trans_le (hamin hp)).ne']
      simp [this]
    · rw [abs_mul, abs_of_nonneg (by linarith)]
      have : |y p| ≤ 1 + ε := (not_le.1 hp).le
      have h0 : 0 ≤ 1 - ∑ q ∈ Q, ψ q p := by linarith
      gcongr
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [← Finset.sum_mul]; ring

/-- **Proposition 6.1.** `γ*(C(K)) = 1` for every nonempty compact metrisable space `K`. -/
theorem gammaStar_continuousMap [TopologicalSpace.MetrizableSpace K] [Nonempty K] :
    gammaStar C(K, ℝ) = 1 := by
  refine le_antisymm ?_ (one_le_gamma.trans gamma_le_gammaStar)
  let _ := TopologicalSpace.metrizableSpaceMetric K
  let x := TopologicalSpace.denseSeq C(K, ℝ)
  -- the sequence of stages; the pair `(i, k)` treats the function `x i` with error `1 / (k + 1)`
  have hstep : ∀ (n : ℕ) (s : {s : Set K × AddSubgroup C(K, ℝ) // Good s.1 s.2}),
      ∃ s' : {s : Set K × AddSubgroup C(K, ℝ) // Good s.1 s.2}, s.1.1 ⊆ s'.1.1 ∧
        s.1.2 ≤ s'.1.2 ∧
        ∃ g ∈ s'.1.2, ‖x n.unpair.1 - g‖ ≤ 1 + 1 / ((n.unpair.2 : ℝ) + 1) := by
    rintro n ⟨⟨P, G⟩, h⟩
    obtain ⟨P', G', h1, h2, h3, h4⟩ := h.step (x n.unpair.1)
      (show 0 < 1 / ((n.unpair.2 : ℝ) + 1) by positivity)
    exact ⟨⟨(P', G'), h3⟩, h1, h2, h4⟩
  choose nxt h1 h2 h3 using hstep
  let st : ℕ → {s : Set K × AddSubgroup C(K, ℝ) // Good s.1 s.2} :=
    fun n => Nat.rec ⟨(∅, ⊥), good_empty⟩ nxt n
  have hmono : Monotone fun n => (st n).1.2 := monotone_nat_of_le_succ fun n => h2 n (st n)
  have hmem : ∀ {f}, f ∈ (⨆ n, (st n).1.2) ↔ ∃ n, f ∈ (st n).1.2 :=
    AddSubgroup.mem_iSup_of_directed hmono.directed_le
  rw [← ENNReal.ofReal_one]
  refine gammaStar_le one_pos (⨆ n, (st n).1.2) (twoSeparated_subgroup fun f hf hf0 => ?_) ?_
  · obtain ⟨n, hn⟩ := hmem.1 hf
    obtain ⟨p, -, hp⟩ := (st n).2.1 f hn hf0
    exact hp.trans (f.norm_coe_le_norm p)
  · intro ε hε y
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq C(K, ℝ)).exists_dist_lt y (half_pos hε)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨g, hg, hgx⟩ := h3 (Nat.pair i k) (st (Nat.pair i k))
    rw [Nat.unpair_pair] at hgx
    refine ⟨g, hmem.2 ⟨Nat.pair i k + 1, hg⟩, ?_⟩
    rw [dist_eq_norm] at hi
    have := norm_sub_le_norm_sub_add_norm_sub y (x i) g
    linarith

end SeparablePackingConstant
