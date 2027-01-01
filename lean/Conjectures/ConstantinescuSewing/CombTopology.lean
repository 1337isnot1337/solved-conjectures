import Conjectures.ConstantinescuSewing.Comb
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Algebra.Order.Field

/-!
# Topology of the combinatorial model

Local descriptions of the region `Reg p q J` and of its boundary curve `st p q J`.
-/

open Set Filter Topology

namespace ConstantinescuSewing

variable {p q : ℤ → ℝ} {J : Set ℤ}

/-- The interval of parameters around the gap of the cell `k` that meets no other gap. -/
def Iz (p : ℤ → ℝ) (k : ℤ) : Set ℝ := Ioo (p (2 * k - 1)) (p (2 * k + 2))

/-- The open zone around the cell `k` that meets no other cell. -/
def zone (p q : ℤ → ℝ) (k : ℤ) : Set (ℝ × ℝ) :=
  {x | ln p q (2 * k - 1) x.2 < x.1 ∧ x.1 < ln p q (2 * k + 2) x.2}

lemma isOpen_zone (k : ℤ) : IsOpen (zone p q k) :=
  (isOpen_lt ((ln_cont _).comp continuous_snd) continuous_fst).inter
    (isOpen_lt continuous_fst ((ln_cont _).comp continuous_snd))

lemma exists_zone (hp : Exh p) (hq : Exh q) {t δ : ℝ} (ht : 0 < t) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ k, (t, δ) ∈ zone p q k := by
  obtain ⟨j, hj, hj'⟩ := exists_line hp hq ht h0 h1
  have hm := ln_strictMono hp hq h0 h1
  rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩
  · exact ⟨k, (hm (by omega : 2 * k - 1 < 2 * k)).trans_le hj,
      hj'.trans (hm (by omega : 2 * k + 1 < 2 * k + 2))⟩
  · refine ⟨k, (hm (by omega : 2 * k - 1 < 2 * k + 1)).trans_le hj, ?_⟩
    rw [show 2 * k + 2 = 2 * k + 1 + 1 by ring]; exact hj'

lemma exists_Iz (hp : Exh p) {τ : ℝ} (hτ : 0 < τ) : ∃ k, τ ∈ Iz p k := by
  obtain ⟨k, hk⟩ := exists_zone hp hp hτ le_rfl zero_le_one
  exact ⟨k, by simpa [zone, Iz] using hk⟩

/-- In the zone of the cell `k` the region is given by this cell only. -/
lemma reg_zone (hp : Exh p) (hq : Exh q) {k : ℤ} {x : ℝ × ℝ} (hx : x ∈ zone p q k) :
    x ∈ Reg p q J ↔ x.2 < 0 ∨ (0 ≤ x.2 ∧ x.2 < 1 ∧ k ∈ J ∧
      ln p q (2 * k) x.2 < x.1 ∧ x.1 < ln p q (2 * k + 1) x.2) := by
  constructor
  · rintro (h | ⟨h0, h1, i, hi, h2, h3⟩)
    · exact Or.inl h
    · have hm := ln_strictMono hp hq h0 h1.le
      have e1 := hm.lt_iff_lt.1 (hx.1.trans h3)
      have e2 := hm.lt_iff_lt.1 (h2.trans hx.2)
      obtain rfl : i = k := by omega
      exact Or.inr ⟨h0, h1, hi, h2, h3⟩
  · rintro (h | ⟨h0, h1, hk, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h0, h1, k, hk, h2⟩

/-- The half-plane `δ < 0` with one cell. -/
def one (p q : ℤ → ℝ) (k : ℤ) : Set (ℝ × ℝ) :=
  {x | x.2 < 0 ∨ (x.2 < 1 ∧ ln p q (2 * k) (max 0 x.2) < x.1 ∧
    x.1 < ln p q (2 * k + 1) (max 0 x.2))}

lemma isOpen_one (k : ℤ) : IsOpen (one p q k) := by
  have hc : ∀ j, Continuous fun x : ℝ × ℝ => ln p q j (max 0 x.2) := fun j =>
    (ln_cont j).comp (by fun_prop)
  exact (isOpen_lt continuous_snd continuous_const).union
    ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt (hc _) continuous_fst).inter (isOpen_lt continuous_fst (hc _))))

lemma one_subset {k : ℤ} (hk : k ∈ J) : one p q k ⊆ Reg p q J := by
  rintro x (h | ⟨h1, h2, h3⟩)
  · exact Or.inl h
  · rcases lt_or_ge x.2 0 with h | h
    · exact Or.inl h
    · rw [max_eq_right h] at h2 h3
      exact Or.inr ⟨h, h1, k, hk, h2, h3⟩

lemma mem_one {x : ℝ × ℝ} (hx : x ∈ Reg p q J) (h : 0 ≤ x.2) : ∃ k ∈ J, x ∈ one p q k := by
  rcases hx with h' | ⟨h0, h1, k, hk, h2, h3⟩
  · exact absurd h' (not_lt.2 h)
  · exact ⟨k, hk, Or.inr ⟨h1, by rwa [max_eq_right h], by rwa [max_eq_right h]⟩⟩

lemma isOpen_Reg : IsOpen (Reg p q J) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases lt_or_ge x.2 0 with h | h
  · exact mem_of_superset ((isOpen_lt continuous_snd continuous_const).mem_nhds h)
      fun y hy => Or.inl hy
  · obtain ⟨k, hk, h2⟩ := mem_one hx h
    exact mem_of_superset ((isOpen_one k).mem_nhds h2) (one_subset hk)

/-- The boundary of the region. -/
lemma closure_Reg (hp : Exh p) (hq : Exh q) {x : ℝ × ℝ} (hx : x ∈ closure (Reg p q J))
    (h0 : 0 < x.1) : x ∈ Reg p q J ∨ x ∈ Bd p q J := by
  rcases lt_or_ge x.2 0 with h1 | h1
  · exact Or.inl (Or.inl h1)
  have h2 : x.2 ≤ 1 := by
    have : closure (Reg p q J) ⊆ {x | x.2 ≤ 1} :=
      closure_minimal (by
        rintro y (h | h)
        · exact (h.trans one_pos).le
        · exact h.2.1.le) (isClosed_le continuous_snd continuous_const)
    exact this hx
  obtain ⟨k, hk⟩ := exists_zone hp hq h0 h1 h2
  have hc : IsClosed ({x : ℝ × ℝ | x.2 ≤ 0} ∪ {x | k ∈ J ∧ ln p q (2 * k) x.2 ≤ x.1 ∧
      x.1 ≤ ln p q (2 * k + 1) x.2}) := by
    refine (isClosed_le continuous_snd continuous_const).union ?_
    by_cases hkJ : k ∈ J
    · simp only [hkJ, true_and]
      exact (isClosed_le ((ln_cont _).comp continuous_snd) continuous_fst).inter
        (isClosed_le continuous_fst ((ln_cont _).comp continuous_snd))
    · simp [hkJ]
  have h3 : x ∈ closure (zone p q k ∩ Reg p q J) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro t ht
    obtain ⟨y, hy1, hy2⟩ := hx _ (inter_mem ht ((isOpen_zone k).mem_nhds hk))
    exact ⟨y, hy1.1, hy1.2, hy2⟩
  have h4 := closure_minimal (fun y hy => by
    rcases (reg_zone hp hq hy.1).1 hy.2 with h | h
    · exact Or.inl h.le
    · exact Or.inr ⟨h.2.2.1, h.2.2.2.1.le, h.2.2.2.2.le⟩) hc h3
  have h5 : k ∈ J → ln p q (2 * k) x.2 ≤ x.1 → x.1 ≤ ln p q (2 * k + 1) x.2 →
      x ∈ Reg p q J ∨ x ∈ Bd p q J := by
    intro hkJ e1 e2
    rcases e1.eq_or_lt with e1 | e1
    · exact Or.inr ⟨h0, h1, h2, Or.inl ⟨k, hkJ, Or.inl e1.symm⟩⟩
    rcases e2.eq_or_lt with e2 | e2
    · exact Or.inr ⟨h0, h1, h2, Or.inl ⟨k, hkJ, Or.inr (Or.inl e2)⟩⟩
    rcases h2.eq_or_lt with e3 | e3
    · rw [e3, ln_one] at e1 e2
      exact Or.inr ⟨h0, h1, h2, Or.inl ⟨k, hkJ, Or.inr (Or.inr ⟨e3, e1, e2⟩)⟩⟩
    · exact Or.inl (Or.inr ⟨h1, e3, k, hkJ, e1, e2⟩)
  rcases h4 with h4 | h4
  · have h6 : x.2 = 0 := le_antisymm h4 h1
    by_cases h7 : ∀ k ∈ J, x.1 ∉ Ioo (p (2 * k)) (p (2 * k + 1))
    · exact Or.inr ⟨h0, h1, h2, Or.inr ⟨h6, h7⟩⟩
    · push Not at h7
      obtain ⟨i, hi, h8, h9⟩ := h7
      exact Or.inl (Or.inr ⟨h1, by rw [h6]; exact one_pos, i, hi, by rw [h6, ln_zero]; exact h8,
        by rw [h6, ln_zero]; exact h9⟩)
  · exact h5 h4.1 h4.2.1 h4.2.2

lemma st_flat (hp : Exh p) {k : ℤ} (hk : k ∉ J) {τ : ℝ} (hτ : τ ∈ Iz p k) :
    st p q J τ = (τ, 0) := by
  refine st_of_notMem fun i hi h => hk ?_
  have e1 := hp.mono.lt_iff_lt.1 (hτ.1.trans h.2)
  have e2 := hp.mono.lt_iff_lt.1 (h.1.trans hτ.2)
  obtain rfl : i = k := by omega
  exact hi

lemma st_contOn (hp : Exh p) : ContinuousOn (st p q J) (Ioi 0) := by
  intro τ hτ
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨k, hk⟩ := exists_Iz hp hτ
  have hn : Iz p k ∈ 𝓝 τ := isOpen_Ioo.mem_nhds hk
  by_cases hkJ : k ∈ J
  · refine ContinuousAt.congr (f := detour (p (2 * k)) (p (2 * k + 1)) (q (2 * k)) (q (2 * k + 1)))
      detour_cont.continuousAt ?_
    filter_upwards [hn] with s hs using (st_eq_detour hp hkJ hs.1.le hs.2.le).symm
  · refine ContinuousAt.congr (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop) ?_
    filter_upwards [hn] with s hs using (st_flat hp hkJ hs).symm

/-- The boundary curve stays in the zone of the cell. -/
lemma st_zone (hp : Exh p) (hq : Exh q) {k : ℤ} {τ : ℝ} (hτ : τ ∈ Iz p k) :
    st p q J τ ∈ zone p q k := by
  have flat : ((τ, 0) : ℝ × ℝ) ∈ zone p q k := by simpa [zone, Iz] using hτ
  by_cases hkJ : k ∈ J
  · by_cases h : τ ∈ Ioo (p (2 * k)) (p (2 * k + 1))
    · rw [st_gap hp hkJ h.1.le h.2.le]
      rcases hz : detour (p (2 * k)) (p (2 * k + 1)) (q (2 * k)) (q (2 * k + 1)) τ with ⟨t, δ⟩
      obtain ⟨a1, a2, a3, a4⟩ := detour_mem hp hq h hz
      have hm := ln_strictMono hp hq a1.le a2
      exact ⟨(hm (by omega : 2 * k - 1 < 2 * k)).trans_le a3,
        a4.trans_lt (hm (by omega : 2 * k + 1 < 2 * k + 2))⟩
    · rw [st_of_notMem]
      · exact flat
      · intro i hi hi'
        have e1 := hp.mono.lt_iff_lt.1 (hτ.1.trans hi'.2)
        have e2 := hp.mono.lt_iff_lt.1 (hi'.1.trans hτ.2)
        obtain rfl : i = k := by omega
        exact h hi'
  · rw [st_flat hp hkJ hτ]; exact flat

lemma ln_le_max {j : ℤ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : ln p q j δ ≤ max (p j) (q j) := by
  have e1 := le_max_left (p j) (q j)
  have e2 := le_max_right (p j) (q j)
  simp only [ln]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 e2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e1)]

lemma min_le_ln {j : ℤ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : min (p j) (q j) ≤ ln p q j δ := by
  have e1 := min_le_left (p j) (q j)
  have e2 := min_le_right (p j) (q j)
  simp only [ln]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 e2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e1)]

lemma st_top (hp : Exh p) (hq : Exh q) : Tendsto (fun τ => (st p q J τ).1) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨i, hi⟩ := eventually_atTop.1 ((hp.top.eventually_ge_atTop M).and
    (hq.top.eventually_ge_atTop M))
  filter_upwards [eventually_gt_atTop (max 0 (p (i + 2)))] with τ hτ
  have h0 := (le_max_left _ _).trans_lt hτ
  have h1 := (le_max_right _ _).trans_lt hτ
  obtain ⟨k, hk⟩ := exists_Iz hp h0
  have e := hp.mono.lt_iff_lt.1 (h1.trans hk.2)
  have hm := st_mem (q := q) (J := J) hp hq h0
  have := hi (2 * k - 1) (by omega)
  exact (le_min this.1 this.2).trans
    ((min_le_ln hm.2.1 hm.2.2.1).trans (st_zone hp hq hk).1.le)

lemma st_bot (hp : Exh p) (hq : Exh q) :
    Tendsto (fun τ => (st p q J τ).1) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with τ hτ using ha.trans (st_mem hp hq hτ).1
  · intro a ha
    obtain ⟨i, hi⟩ := eventually_atBot.1 ((hp.bot.eventually (gt_mem_nhds ha)).and
      (hq.bot.eventually (gt_mem_nhds ha)))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (hp.pos (i - 3)))] with τ h0 h1
    obtain ⟨k, hk⟩ := exists_Iz hp h0
    have e := hp.mono.lt_iff_lt.1 (hk.1.trans h1)
    have hm := st_mem (q := q) (J := J) hp hq h0
    have := hi (2 * k + 2) (by omega)
    exact ((st_zone hp hq hk).2.trans_le (ln_le_max hm.2.1 hm.2.2.1)).trans (max_lt this.1 this.2)

/-- The parameters of the vertices of the boundary curve. -/
def Vx (p : ℤ → ℝ) : Set ℝ :=
  ⋃ k : ℤ, {p (2 * k), p (2 * k + 1), p (2 * k) + (p (2 * k + 1) - p (2 * k)) * (1 / 3),
    p (2 * k) + (p (2 * k + 1) - p (2 * k)) * (2 / 3)}

lemma countable_Vx : (Vx p).Countable :=
  countable_iUnion fun _ => (toFinite _).countable

/-- Near a parameter that is not a vertex, the boundary curve is affine, and the region lies on one
side of it. -/
lemma st_local (hp : Exh p) (hq : Exh q) {τ : ℝ} (h0 : 0 < τ) (hτ : τ ∉ Vx p) :
    ∃ d : ℝ × ℝ, d ≠ 0 ∧
      (∀ᶠ s in 𝓝 τ, st p q J s = ((st p q J τ).1 + (s - τ) * d.1, (st p q J τ).2 + (s - τ) * d.2)) ∧
      ∀ᶠ x in 𝓝 (st p q J τ), (x ∈ Reg p q J ↔
        d.1 * (x.2 - (st p q J τ).2) - d.2 * (x.1 - (st p q J τ).1) < 0) := by
  obtain ⟨k, hk⟩ := exists_Iz hp h0
  have hn : Iz p k ∈ 𝓝 τ := isOpen_Ioo.mem_nhds hk
  have hz := (isOpen_zone k).mem_nhds (st_zone (J := J) hp hq hk)
  have m3 := hp.mono (by omega : 2 * k < 2 * k + 1)
  have hv : ∀ y ∈ ({p (2 * k), p (2 * k + 1), p (2 * k) + (p (2 * k + 1) - p (2 * k)) * (1 / 3),
      p (2 * k) + (p (2 * k + 1) - p (2 * k)) * (2 / 3)} : Set ℝ), τ ≠ y := by
    rintro y hy rfl
    exact hτ (mem_iUnion.2 ⟨k, hy⟩)
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨v1, v2, v3, v4⟩ := hv
  have hln : ∀ (j : ℤ) (x : ℝ × ℝ), ContinuousAt (fun y : ℝ × ℝ => ln p q j y.2) x := fun j x =>
    ((ln_cont j).comp continuous_snd).continuousAt
  -- the flat part
  have flat : (∀ᶠ s in 𝓝 τ, st p q J s = (s, 0)) →
      (∀ᶠ x in 𝓝 ((τ, 0) : ℝ × ℝ), x ∈ Reg p q J → x.2 < 0) →
      ∃ d : ℝ × ℝ, d ≠ 0 ∧
      (∀ᶠ s in 𝓝 τ, st p q J s = ((st p q J τ).1 + (s - τ) * d.1, (st p q J τ).2 + (s - τ) * d.2)) ∧
      ∀ᶠ x in 𝓝 (st p q J τ), (x ∈ Reg p q J ↔
        d.1 * (x.2 - (st p q J τ).2) - d.2 * (x.1 - (st p q J τ).1) < 0) := by
    intro h1 h2
    have e := h1.self_of_nhds
    refine ⟨(1, 0), by simp, ?_, ?_⟩
    · filter_upwards [h1] with s hs
      rw [e, hs]; simp
    · rw [e]
      filter_upwards [h2] with x hx
      simp only [sub_zero, one_mul, zero_mul]
      exact ⟨hx, fun h => Or.inl h⟩
  by_cases hkJ : k ∈ J
  swap
  · refine flat ?_ ?_
    · filter_upwards [hn] with s hs using st_flat hp hkJ hs
    · rw [st_flat hp hkJ hk] at hz
      filter_upwards [hz] with x hx hx2
      exact ((reg_zone hp hq hx).1 hx2).resolve_right fun h => hkJ h.2.2.1
  have hst : ∀ᶠ s in 𝓝 τ, st p q J s =
      detour (p (2 * k)) (p (2 * k + 1)) (q (2 * k)) (q (2 * k + 1)) s := by
    filter_upwards [hn] with s hs using st_eq_detour hp hkJ hs.1.le hs.2.le
  rcases lt_or_gt_of_ne v1 with h1 | h1
  · have e1 : ∀ᶠ s in 𝓝 τ, st p q J s = (s, 0) := by
      filter_upwards [hst, gt_mem_nhds h1] with s hs hs2
      rw [hs, detour_left m3 hs2.le]
    refine flat e1 ?_
    rw [e1.self_of_nhds] at hz
    have h2 : ∀ᶠ x in 𝓝 ((τ, 0) : ℝ × ℝ), x.1 < ln p q (2 * k) x.2 :=
      continuous_fst.continuousAt.eventually_lt (hln _ _) (by simpa using h1)
    filter_upwards [hz, h2] with x hx h2 hx2
    exact ((reg_zone hp hq hx).1 hx2).resolve_right fun h => absurd h.2.2.2.1 (not_lt.2 h2.le)
  rcases lt_or_gt_of_ne v2.symm with h2 | h2
  · have e1 : ∀ᶠ s in 𝓝 τ, st p q J s = (s, 0) := by
      filter_upwards [hst, lt_mem_nhds h2] with s hs hs2
      rw [hs, detour_right m3 hs2.le]
    refine flat e1 ?_
    rw [e1.self_of_nhds] at hz
    have h2 : ∀ᶠ x in 𝓝 ((τ, 0) : ℝ × ℝ), ln p q (2 * k + 1) x.2 < x.1 :=
      (hln _ _).eventually_lt continuous_fst.continuousAt (by simpa using h2)
    filter_upwards [hz, h2] with x hx h2 hx2
    exact ((reg_zone hp hq hx).1 hx2).resolve_right fun h => absurd h.2.2.2.2 (not_lt.2 h2.le)
  -- the three sides of the cell
  have hd : 0 < p (2 * k + 1) - p (2 * k) := by linarith
  have cS : ∀ (A B : ℝ), ContinuousAt (fun s => A + B * ((s - p (2 * k)) / (p (2 * k + 1) - p (2 * k)))) τ :=
    fun A B => by fun_prop
  have hs' : ∀ s, p (2 * k) + (p (2 * k + 1) - p (2 * k)) *
      ((s - p (2 * k)) / (p (2 * k + 1) - p (2 * k))) = s := fun s => by field_simp; ring
  obtain ⟨s, s0, s1, hs | hs | hs⟩ := gap_cases m3 h1.le h2.le
  · have s0' : 0 < s := lt_of_le_of_ne s0 fun h => v1 (by rw [hs, ← h]; ring)
    have s1' : s < 1 := lt_of_le_of_ne s1 fun h => v3 (by rw [hs, h])
    have hxs : 3 * ((τ - p (2 * k)) / (p (2 * k + 1) - p (2 * k))) = s := by
      rw [hs]; field_simp; ring
    have e1 : ∀ᶠ r in 𝓝 τ, st p q J r =
        (p (2 * k) + (q (2 * k) - p (2 * k)) * (3 * ((r - p (2 * k)) / (p (2 * k + 1) - p (2 * k)))),
          3 * ((r - p (2 * k)) / (p (2 * k + 1) - p (2 * k)))) := by
      have c := cS 0 3
      simp only [zero_add] at c
      filter_upwards [hst, c.eventually_mem (isOpen_Ioo.mem_nhds (⟨by rw [hxs]; exact s0',
        by rw [hxs]; exact s1'⟩ : _ ∈ Ioo (0 : ℝ) 1))] with r hr hr2
      rw [hr, ← detour_one m3 hr2.1.le hr2.2.le]
      congr 1
      rw [mul_div_cancel_left₀ _ three_ne_zero, hs']
    have e0 := e1.self_of_nhds
    rw [hxs] at e0
    refine ⟨((q (2 * k) - p (2 * k)) * (3 / (p (2 * k + 1) - p (2 * k))),
      3 / (p (2 * k + 1) - p (2 * k))), ?_, ?_, ?_⟩
    · intro h
      have := congrArg Prod.snd h
      simp only [Prod.snd_zero] at this
      have h3 : 0 < 3 / (p (2 * k + 1) - p (2 * k)) := by positivity
      linarith
    · filter_upwards [e1] with r hr
      rw [hr, e0, ← hxs]
      ext <;> · simp only; field_simp; ring
    · rw [e0] at hz ⊢
      have g1 : ∀ᶠ x in 𝓝 ((p (2 * k) + (q (2 * k) - p (2 * k)) * s, s) : ℝ × ℝ),
          x.1 < ln p q (2 * k + 1) x.2 := continuous_fst.continuousAt.eventually_lt (hln _ _)
        (ln_strictMono hp hq s0 s1 (by omega : 2 * k < 2 * k + 1))
      filter_upwards [hz, g1, continuous_snd.continuousAt.eventually_mem
        (isOpen_Ioo.mem_nhds (⟨s0', s1'⟩ : s ∈ Ioo (0 : ℝ) 1))] with x hx g1 g2
      rw [reg_zone hp hq hx]
      have h3 : 0 < 3 / (p (2 * k + 1) - p (2 * k)) := by positivity
      have h4 : (q (2 * k) - p (2 * k)) * (3 / (p (2 * k + 1) - p (2 * k))) * (x.2 - s) -
          3 / (p (2 * k + 1) - p (2 * k)) * (x.1 - (p (2 * k) + (q (2 * k) - p (2 * k)) * s)) =
          3 / (p (2 * k + 1) - p (2 * k)) * (ln p q (2 * k) x.2 - x.1) := by
        simp only [ln]; ring
      rw [h4]
      constructor
      · rintro (h | h)
        · exact absurd h (not_lt.2 g2.1.le)
        · exact mul_neg_of_pos_of_neg h3 (by linarith [h.2.2.2.1])
      · intro h
        have : ln p q (2 * k) x.2 - x.1 < 0 := by
          by_contra hc
          exact absurd h (not_lt.2 (mul_nonneg h3.le (not_lt.1 hc)))
        exact Or.inr ⟨g2.1.le, g2.2, hkJ, by linarith, g1⟩
  · have s0' : 0 < s := lt_of_le_of_ne s0 fun h => v3 (by rw [hs, ← h]; ring)
    have s1' : s < 1 := lt_of_le_of_ne s1 fun h => v4 (by rw [hs, h]; ring)
    have m4 := hq.mono (by omega : 2 * k < 2 * k + 1)
    have hxs : -1 + 3 * ((τ - p (2 * k)) / (p (2 * k + 1) - p (2 * k))) = s := by
      rw [hs]; field_simp; ring
    have e1 : ∀ᶠ r in 𝓝 τ, st p q J r =
        (q (2 * k) + (q (2 * k + 1) - q (2 * k)) *
          (-1 + 3 * ((r - p (2 * k)) / (p (2 * k + 1) - p (2 * k)))), 1) := by
      filter_upwards [hst, (cS (-1) 3).eventually_mem (isOpen_Ioo.mem_nhds (⟨by rw [hxs]; exact s0',
        by rw [hxs]; exact s1'⟩ : _ ∈ Ioo (0 : ℝ) 1))] with r hr hr2
      rw [hr, ← detour_two m3 hr2.1.le hr2.2.le]
      congr 1
      rw [add_neg_cancel_left, mul_div_cancel_left₀ _ three_ne_zero, hs']
    have e0 := e1.self_of_nhds
    rw [hxs] at e0
    have h3 : 0 < (q (2 * k + 1) - q (2 * k)) * (3 / (p (2 * k + 1) - p (2 * k))) :=
      mul_pos (by linarith) (by positivity)
    refine ⟨((q (2 * k + 1) - q (2 * k)) * (3 / (p (2 * k + 1) - p (2 * k))), 0), ?_, ?_, ?_⟩
    · intro h
      have := congrArg Prod.fst h
      simp only [Prod.fst_zero] at this
      linarith
    · filter_upwards [e1] with r hr
      rw [hr, e0, ← hxs]
      ext
      · simp only; field_simp; ring
      · simp
    · rw [e0] at hz ⊢
      have g1 : ∀ᶠ x in 𝓝 ((q (2 * k) + (q (2 * k + 1) - q (2 * k)) * s, 1) : ℝ × ℝ),
          x.1 < ln p q (2 * k + 1) x.2 := continuous_fst.continuousAt.eventually_lt (hln _ _)
        (by simp only [ln_one]; nlinarith)
      have g2 : ∀ᶠ x in 𝓝 ((q (2 * k) + (q (2 * k + 1) - q (2 * k)) * s, 1) : ℝ × ℝ),
          ln p q (2 * k) x.2 < x.1 := (hln _ _).eventually_lt continuous_fst.continuousAt
        (by simp only [ln_one]; nlinarith)
      filter_upwards [hz, g1, g2, continuous_snd.continuousAt.eventually_mem
        (lt_mem_nhds (zero_lt_one' ℝ))] with x hx g1 g2 g3
      rw [reg_zone hp hq hx, zero_mul, sub_zero]
      constructor
      · rintro (h | h)
        · exact absurd h (not_lt.2 (le_of_lt g3))
        · exact mul_neg_of_pos_of_neg h3 (by linarith [h.2.1])
      · intro h
        have : x.2 - 1 < 0 := by
          by_contra hc
          exact absurd h (not_lt.2 (mul_nonneg h3.le (not_lt.1 hc)))
        exact Or.inr ⟨le_of_lt g3, by linarith, hkJ, g2, g1⟩
  · have s0' : 0 < s := lt_of_le_of_ne s0 fun h => v2 (by rw [hs, ← h]; ring)
    have s1' : s < 1 := lt_of_le_of_ne s1 fun h => v4 (by rw [hs, h]; ring)
    have hxs : 3 + -3 * ((τ - p (2 * k)) / (p (2 * k + 1) - p (2 * k))) = s := by
      rw [hs]; field_simp; ring
    have e1 : ∀ᶠ r in 𝓝 τ, st p q J r =
        (p (2 * k + 1) + (q (2 * k + 1) - p (2 * k + 1)) *
          (3 + -3 * ((r - p (2 * k)) / (p (2 * k + 1) - p (2 * k)))),
          3 + -3 * ((r - p (2 * k)) / (p (2 * k + 1) - p (2 * k)))) := by
      filter_upwards [hst, (cS 3 (-3)).eventually_mem (isOpen_Ioo.mem_nhds (⟨by rw [hxs]; exact s0',
        by rw [hxs]; exact s1'⟩ : _ ∈ Ioo (0 : ℝ) 1))] with r hr hr2
      rw [hr, ← detour_three m3 hr2.1.le hr2.2.le]
      congr 1
      nth_rewrite 1 [← hs' r]
      ring
    have e0 := e1.self_of_nhds
    rw [hxs] at e0
    have h3 : 0 < 3 / (p (2 * k + 1) - p (2 * k)) := by positivity
    refine ⟨(-((q (2 * k + 1) - p (2 * k + 1)) * (3 / (p (2 * k + 1) - p (2 * k)))),
      -(3 / (p (2 * k + 1) - p (2 * k)))), ?_, ?_, ?_⟩
    · intro h
      have := congrArg Prod.snd h
      simp only [Prod.snd_zero] at this
      linarith
    · filter_upwards [e1] with r hr
      rw [hr, e0, ← hxs]
      ext <;> · simp only; field_simp; ring
    · rw [e0] at hz ⊢
      have g1 : ∀ᶠ x in 𝓝 ((p (2 * k + 1) + (q (2 * k + 1) - p (2 * k + 1)) * s, s) : ℝ × ℝ),
          ln p q (2 * k) x.2 < x.1 := (hln _ _).eventually_lt continuous_fst.continuousAt
        (ln_strictMono hp hq s0 s1 (by omega : 2 * k < 2 * k + 1))
      filter_upwards [hz, g1, continuous_snd.continuousAt.eventually_mem
        (isOpen_Ioo.mem_nhds (⟨s0', s1'⟩ : s ∈ Ioo (0 : ℝ) 1))] with x hx g1 g2
      rw [reg_zone hp hq hx]
      have h4 : -((q (2 * k + 1) - p (2 * k + 1)) * (3 / (p (2 * k + 1) - p (2 * k)))) * (x.2 - s) -
          -(3 / (p (2 * k + 1) - p (2 * k))) *
            (x.1 - (p (2 * k + 1) + (q (2 * k + 1) - p (2 * k + 1)) * s)) =
          3 / (p (2 * k + 1) - p (2 * k)) * (x.1 - ln p q (2 * k + 1) x.2) := by
        simp only [ln]; ring
      rw [h4]
      constructor
      · rintro (h | h)
        · exact absurd h (not_lt.2 g2.1.le)
        · exact mul_neg_of_pos_of_neg h3 (by linarith [h.2.2.2.2])
      · intro h
        have : x.1 - ln p q (2 * k + 1) x.2 < 0 := by
          by_contra hc
          exact absurd h (not_lt.2 (mul_nonneg h3.le (not_lt.1 hc)))
        exact Or.inr ⟨g2.1.le, g2.2, hkJ, g1, by linarith⟩

end ConstantinescuSewing
