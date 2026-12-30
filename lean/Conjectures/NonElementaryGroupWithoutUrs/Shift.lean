import Conjectures.NonElementaryGroupWithoutUrs.FiniteIndex
import Conjectures.SimpleElementaryGroupsRank.ThompsonPerfect
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# The commutator subgroup of Thompson's group

`GoodShift τ` lists the properties of the action of `Q` on `Λ` that are used in the written proof.  The
commutator subgroup of Thompson's group `F` with its action on the dyadic rationals in `(0, 1)` has these
properties, and it is simple.
-/

namespace NonElementaryGroupWithoutUrs

open Set SimpleElementaryGroupsRank
open scoped commutatorElement

/-- The properties of the group `Q` and of its action on the ordered set `Λ` of the levels. -/
structure GoodShift {Λ Q : Type} [LinearOrder Λ] [Group Q] (τ : Q →* (Λ ≃o Λ)) : Prop where
  injective : Function.Injective τ
  perfect : Group.IsPerfect Q
  noFin : NoFin Q
  infinite : Infinite Q
  countable : Countable Q
  low : ∀ q, ∃ μ, ∀ κ ≤ μ, τ q κ = κ
  move : ∀ κ l : Λ, ∀ F : Set Λ, F.Finite → (∀ x ∈ F, κ < x ∧ l < x) →
    ∃ q, τ q κ = l ∧ ∀ x ∈ F, τ q x = x

/-- An element of `F` that is the identity near 0 and near 1 agrees with an element of `Q` below any given
number less than 1. -/
theorem exists_mem_thompsonQ {h : thompsonF} (hh : h ∈ thompsonC) {v : ℝ} (hv : v < 1) :
    ∃ q ∈ thompsonQ, ∀ x ≤ v, q.1 x = h.1 x := by
  obtain ⟨a, b, ha, hb, hs⟩ := hh
  have hc : 0 < min a (1 / 2) := lt_min ha (by norm_num)
  obtain ⟨t, -, ht⟩ := exists_displace hc (b := max v (h.1 v)) (max_lt hv (by
    rw [← map_one_of h]; exact h.1.lt_iff_lt.2 hv))
  refine ⟨⁅h, t⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
    fun x hx => ?_⟩
  change h.1 (t.1 (h.1.symm (t.1.symm x))) = h.1 x
  have h1 : h.1.symm (t.1.symm x) = t.1.symm x := by
    refine h.1.symm_apply_eq.2 (hs _ (.inl ?_)).symm
    rw [t.1.symm_apply_le]
    exact (hx.trans (le_max_left _ _)).trans (ht.trans (t.1.monotone (min_le_left _ _)))
  rw [h1, t.1.apply_symm_apply]

theorem thompsonQ_le : thompsonQ ≤ thompsonC := by
  change commutator thompsonF ≤ thompsonC
  rw [commutator_eq_commC]
  exact Subgroup.commutator_le_right _ _

/-- Two elements of `Q` have a common support `[c, d]`. -/
theorem exists_support (a b : thompsonQ) : ∃ c d : ℝ, 0 < c ∧ c ≤ d ∧ d < 1 ∧
    (∀ x, x ≤ c ∨ d ≤ x → a.1.1 x = x) ∧ ∀ x, x ≤ c ∨ d ≤ x → b.1.1 x = x := by
  obtain ⟨a₁, b₁, h1, h2, h3⟩ := thompsonQ_le a.2
  obtain ⟨a₂, b₂, h4, h5, h6⟩ := thompsonQ_le b.2
  refine ⟨min (1 / 2) (min a₁ a₂), max (1 / 2) (max b₁ b₂), by positivity,
    (min_le_left _ _).trans (le_max_left _ _), max_lt (by norm_num) (max_lt h2 h5),
    fun x hx => h3 x ?_, fun x hx => h6 x ?_⟩
  · simp only [le_min_iff, max_le_iff] at hx; tauto
  · simp only [le_min_iff, max_le_iff] at hx; tauto

theorem conj_fix' {q a : thompsonF} {x : ℝ} (h : a.1 (q.1.symm x) = q.1.symm x) :
    (q * a * q⁻¹).1 x = x := conj_fix q.1 a.1 h

/-- `Q` has no proper subgroup of finite index. -/
theorem noFin_thompsonQ : NoFin thompsonQ := by
  refine noFin_of_displace fun a b => ?_
  obtain ⟨c, d, hc, hcd, hd, ha, hb⟩ := exists_support a b
  obtain ⟨h, hh, hh'⟩ := exists_displace hc hd
  obtain ⟨q, hq, hqh⟩ := exists_mem_thompsonQ hh hd
  let p : ℕ → thompsonF := fun k => q ^ k
  have hstep : ∀ k, (p k).1 d ≤ (p (k + 1)).1 c := fun k => by
    have : (p (k + 1)).1 c = (p k).1 (q.1 c) := by
      change (q ^ (k + 1)).1 c = _
      rw [pow_succ]; rfl
    rw [this, hqh c hcd]
    exact (p k).1.monotone hh'
  have hmono : Monotone fun k => (p k).1 c := monotone_nat_of_le_succ fun k =>
    ((p k).1.monotone hcd).trans (hstep k)
  have key : ∀ (x y : thompsonF), (∀ t, t ≤ c ∨ d ≤ t → x.1 t = t) → (∀ t, t ≤ c ∨ d ≤ t → y.1 t = t) →
      ∀ r s, r < s → Commute (p r * x * (p r)⁻¹) (p s * y * (p s)⁻¹) := by
    intro x y hx hy r s hrs
    refine commute_of_split (c := (p r).1 d) (fun t ht => conj_fix' (hx _ (.inr ?_)))
      fun t ht => conj_fix' (hy _ (.inl ?_))
    · rwa [(p r).1.le_symm_apply]
    · rw [(p s).1.symm_apply_le]
      exact ht.trans ((hstep r).trans (hmono hrs))
  refine ⟨fun k => ⟨q, hq⟩ ^ k, fun r s hrs => ?_⟩
  suffices h : Commute (p r * a.1 * (p r)⁻¹) (p s * b.1 * (p s)⁻¹) from Subtype.ext h
  rcases lt_or_gt_of_ne hrs with h | h
  · exact key _ _ ha hb r s h
  · exact (key _ _ hb ha s r h).symm

/-- `Q` maps every interval `[c, d]` in `(0, 1)` into any other interval. -/
theorem exists_squeeze {c d c' d' : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hd : d < 1) (hc' : 0 < c')
    (hcd' : c' < d') (hd' : d' < 1) : ∃ q ∈ thompsonQ, c' < q.1 c ∧ q.1 d < d' := by
  -- dyadic numbers `c' < p₁ < p₂ < d'` and `u < c₀ < c`, `d < d₀ < v`
  obtain ⟨p₁, hp₁, h1, h2⟩ := exists_dy_btwn hcd'
  obtain ⟨p₂, hp₂, h3, h4⟩ := exists_dy_btwn h2
  obtain ⟨c₀, hc₀, h5, h6⟩ := exists_dy_btwn hc
  obtain ⟨d₀, hd₀, h7, h8⟩ := exists_dy_btwn hd
  obtain ⟨u, -, h9, h10⟩ := exists_dy_btwn (lt_min h5 (hc'.trans h1))
  rw [lt_min_iff] at h10
  have h12 : p₁ < 1 := h2.trans hd'
  obtain ⟨g, hg, hgs, hgp⟩ := exists_map_eq le_rfl h9.le hc₀ hp₁ h10.1 h10.2
    (h6.trans (hcd.trans_lt hd)) h12
  let g : thompsonF := ⟨g, hg⟩
  have hgd : g.1 d₀ ∈ dy ∧ 0 < g.1 d₀ ∧ g.1 d₀ < 1 :=
    mem_dy01 g ⟨hd₀, hc.trans_le (hcd.trans h7.le), h8⟩
  have h13 : p₁ < g.1 d₀ := by
    rw [← hgp]; exact g.1.lt_iff_lt.2 (h6.trans_le (hcd.trans h7.le))
  obtain ⟨f, hf, hfs, hfp⟩ := exists_map_eq le_rfl (hc'.trans h1).le hgd.1 hp₂ h13 h3 hgd.2.2
    (h4.trans hd')
  let f : thompsonF := ⟨f, hf⟩
  -- the product `f * g` agrees below `d` with an element of `F` with support in `(0, 1)`
  obtain ⟨v, -, h14, h15⟩ := exists_dy_btwn (max_lt h8 (by
    rw [← map_one_of (f * g)]; exact (f * g).1.lt_iff_lt.2 h8 : (f * g).1 d₀ < 1))
  rw [max_lt_iff] at h14
  obtain ⟨t, ht, ht'⟩ := exists_displace (lt_min h9 (by norm_num : (0 : ℝ) < 1 / 2)) h15
  have h16 : ∀ x ≤ v, (⁅f * g, t⁆ : thompsonF).1 x = (f * g).1 x := by
    intro x hx
    change (f * g).1 (t.1 ((f * g).1.symm (t.1.symm x))) = (f * g).1 x
    have h17 : (f * g).1.symm (t.1.symm x) = t.1.symm x := by
      have h18 : t.1.symm x ≤ u := by
        rw [t.1.symm_apply_le]
        exact hx.trans (ht'.trans (t.1.monotone (min_le_left _ _)))
      refine (f * g).1.symm_apply_eq.2 ?_
      change _ = f.1 (g.1 _)
      rw [show g.1 (t.1.symm x) = _ from hgs _ (.inl h18)]
      exact (hfs _ (.inl (h18.trans h10.2.le))).symm
    rw [h17, t.1.apply_symm_apply]
  refine ⟨⁅f * g, t⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
    ?_, ?_⟩
  · rw [h16 c (hcd.trans (h7.le.trans h14.1.le))]
    have : (f * g).1 c₀ = p₁ := by
      change f.1 (g.1 c₀) = p₁
      rw [show g.1 c₀ = p₁ from hgp]
      exact hfs _ (.inl le_rfl)
    calc c' < p₁ := h1
      _ = (f * g).1 c₀ := this.symm
      _ < _ := (f * g).1.lt_iff_lt.2 h6
  · rw [h16 d (h7.le.trans h14.1.le)]
    calc (f * g).1 d < (f * g).1 d₀ := (f * g).1.lt_iff_lt.2 h7
      _ = p₂ := hfp
      _ < d' := h4

/-- `Q` is infinite. -/
instance : Infinite thompsonQ := by
  have : Infinite Dy01 := NoMinOrder.infinite
  obtain ⟨o⟩ := (inferInstance : Nonempty Dy01)
  exact Infinite.of_surjective (fun q : thompsonQ => dyAct q o) fun l => thompsonQ_transitive o l

/-- `Q` is simple. -/
instance : IsSimpleGroup thompsonQ := by
  refine { exists_pair_ne := exists_pair_ne _, eq_bot_or_eq_top_of_normal := fun M hM => ?_ }
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨⟨m, hm⟩, hm1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
  -- `m` moves a point, up or down; we may assume that it moves the point `x` up
  obtain ⟨m, hmM, x, hx⟩ : ∃ m : thompsonQ, m ∈ M ∧ ∃ x, x < m.1.1 x := by
    by_contra hcon
    push Not at hcon
    refine hm1 (Subtype.ext (Subtype.ext (Subtype.ext (RelIso.ext fun x => ?_))))
    refine le_antisymm (hcon m hm x) ?_
    have := hcon m⁻¹ (M.inv_mem hm) (m.1.1 x)
    change m.1.1.symm (m.1.1 x) ≤ m.1.1 x at this
    rwa [m.1.1.symm_apply_apply] at this
  have hx01 : 0 < x ∧ x < 1 := by
    constructor
    · by_contra h
      exact absurd (m.1.2.1 x (.inl (not_lt.1 h))) hx.ne'
    · by_contra h
      exact absurd (m.1.2.1 x (.inr (not_lt.1 h))) hx.ne'
  -- an interval `(x', x)` with `m x' > x`
  obtain ⟨x', hx', hx'0, hx'x⟩ : ∃ x', x ≤ m.1.1 x' ∧ 0 < x' ∧ x' < x := by
    refine ⟨m.1.1.symm x, (m.1.1.apply_symm_apply x).ge, ?_, ?_⟩
    · rw [m.1.1.lt_symm_apply, map_zero_of]; exact hx01.1
    · rwa [m.1.1.symm_apply_lt]
  have h1 : commutator thompsonQ ≤ M := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨c, d, hc, hcd, hd, ha, hb⟩ := exists_support a b
    obtain ⟨q, hq, hqc, hqd⟩ := exists_squeeze hc hcd hd hx'0 hx'x hx01.2
    let q : thompsonQ := ⟨q, hq⟩
    let a' := q * a * q⁻¹
    let b' := q * b * q⁻¹
    -- `b'` commutes with the conjugate of `a'` by `m`
    have h2 : Commute b' (m * a' * m⁻¹) := by
      refine Subtype.ext (commute_of_split (c := x) (f := b'.1) (g := (m * a' * m⁻¹).1)
        (fun t ht => conj_fix' (hb _ (.inr ?_)))
        fun t ht => conj_fix' (conj_fix' (ha _ (.inl ?_))))
      · rw [q.1.1.le_symm_apply]; exact hqd.le.trans ht
      · rw [q.1.1.symm_apply_le, m.1.1.symm_apply_le]
        exact ht.trans (hx'.trans (m.1.1.monotone hqc.le))
    have h3 : ⁅⁅a', m⁆, b'⁆ ∈ M := by
      have h6 : ⁅a', m⁆ ∈ M := M.mul_mem (hM.conj_mem _ hmM a') (M.inv_mem hmM)
      have h7 := M.mul_mem h6 (hM.conj_mem _ (M.inv_mem h6) b')
      simpa only [commutatorElement_def ⁅a', m⁆, mul_assoc] using h7
    have h4 : ⁅⁅a', m⁆, b'⁆ = a' * (b' * a'⁻¹ * b'⁻¹) := by
      have e1 : ⁅a', m⁆ = a' * (m * a' * m⁻¹)⁻¹ := by simp only [commutatorElement_def]; group
      have e2 : (m * a' * m⁻¹)⁻¹ * b' = b' * (m * a' * m⁻¹)⁻¹ := h2.inv_right.symm.eq
      rw [e1, commutatorElement_def]
      generalize m * a' * m⁻¹ = y at e2
      calc a' * y⁻¹ * b' * (a' * y⁻¹)⁻¹ * b'⁻¹ = a' * (y⁻¹ * b') * y * a'⁻¹ * b'⁻¹ := by group
        _ = _ := by rw [e2]; group
    have h5 : ⁅a, b⁆ = q⁻¹ * ⁅⁅a', m⁆, b'⁆ * q⁻¹⁻¹ := by
      rw [h4, commutatorElement_def]; simp only [a', b']; group
    rw [h5]
    exact hM.conj_mem _ h3 _
  rw [Group.IsPerfect.commutator_eq_top] at h1
  exact eq_top_iff.2 h1

/-- The action of `Q` on the dyadic rationals between 0 and 1. -/
def tauQ : thompsonQ →* (Dy01 ≃o Dy01) := dyAct.comp thompsonQ.subtype

instance : DenselyOrdered Dy01 := ⟨fun a b h => by
  obtain ⟨d, hd, h1, h2⟩ := exists_dy_btwn (show a.1 < b.1 from h)
  exact ⟨⟨d, hd, a.2.2.1.trans h1, h2.trans b.2.2.2⟩, h1, h2⟩⟩

theorem goodShift_tauQ : GoodShift tauQ where
  injective := dyAct_injective.comp Subtype.val_injective
  perfect := inferInstance
  noFin := noFin_thompsonQ
  infinite := inferInstance
  countable := inferInstance
  low q := by
    obtain ⟨a, b, ha, -, h⟩ := thompsonQ_le q.2
    obtain ⟨μ, hμ, h1, h2⟩ := exists_dy_btwn (lt_min ha one_pos)
    rw [lt_min_iff] at h2
    exact ⟨⟨μ, hμ, h1, h2.2⟩, fun κ hκ =>
      Subtype.ext (h _ (.inl ((show κ.1 ≤ μ from hκ).trans h2.1.le)))⟩
  move κ l F hF h := by
    obtain ⟨v, hv, hvF, hv1⟩ : ∃ v : ℝ, (max κ.1 l.1 < v) ∧ (∀ x ∈ F, v ≤ x.1) ∧ v < 1 := by
      rcases F.eq_empty_or_nonempty with rfl | hne
      · obtain ⟨v, -, h1, h2⟩ := exists_dy_btwn (max_lt κ.2.2.2 l.2.2.2)
        exact ⟨v, h1, by simp, h2⟩
      · obtain ⟨x, hx, hx'⟩ := exists_min_image F id hF hne
        exact ⟨x.1, max_lt (h x hx).1 (h x hx).2, fun y hy => hx' y hy, x.2.2.2⟩
    obtain ⟨w, hw, hwF, hw1⟩ : ∃ w : ℝ, κ.1 ≤ w ∧ (∀ x ∈ F, x.1 ≤ w) ∧ w < 1 := by
      rcases F.eq_empty_or_nonempty with rfl | hne
      · exact ⟨κ.1, le_rfl, by simp, κ.2.2.2⟩
      · obtain ⟨x, hx, hx'⟩ := exists_max_image F id hF hne
        exact ⟨x.1, (h x hx).1.le, fun y hy => hx' y hy, x.2.2.2⟩
    obtain ⟨u, -, hu, hu'⟩ := exists_dy_btwn (lt_min κ.2.2.1 l.2.2.1)
    rw [lt_min_iff] at hu'
    rw [max_lt_iff] at hv
    obtain ⟨g, hg, hs, hkl⟩ := exists_map_eq hv1.le hu.le κ.2.1 l.2.1 hu'.1 hu'.2 hv.1 hv.2
    obtain ⟨q, hq, hq'⟩ := exists_mem_thompsonQ (h := ⟨g, hg⟩) ⟨u, v, hu, hv1, hs⟩ hw1
    exact ⟨⟨q, hq⟩, Subtype.ext ((hq' _ hw).trans hkl), fun x hx =>
      Subtype.ext ((hq' _ (hwF x hx)).trans (hs _ (.inr (hvF x hx))))⟩

end NonElementaryGroupWithoutUrs
