import Conjectures.SimpleElementaryGroupsRank.Thompson

/-!
# The commutator subgroup of Thompson's group `F` is perfect

Let `F_c` be the group of the elements of `F` that are the identity near 0 and near 1.  We show that
`[F, F] = [F_c, F_c]` and that every commutator of elements of `F_c` is a commutator of elements of
`[F, F]`.  Then we define the order-preserving action of `Q = [F, F]` on the dyadic rationals in `(0, 1)`.
-/

namespace SimpleElementaryGroupsRank

open Set Filter Topology
open scoped commutatorElement

/-- `F_c`: the elements of `F` that are the identity near 0 and near 1. -/
def thompsonC : Subgroup thompsonF where
  carrier := {f | ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ ∀ x, x ≤ a ∨ b ≤ x → f.1 x = x}
  one_mem' := ⟨1, 0, one_pos, one_pos, fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨a, b, ha, hb, h⟩ ⟨a', b', ha', hb', h'⟩
    refine ⟨min a a', max b b', lt_min ha ha', max_lt hb hb', fun x hx => ?_⟩
    change f.1 (g.1 x) = x
    rw [h' x (hx.imp (fun h => (le_min_iff.1 h).2) fun h => (max_le_iff.1 h).2),
      h x (hx.imp (fun h => (le_min_iff.1 h).1) fun h => (max_le_iff.1 h).1)]
  inv_mem' := by
    rintro f ⟨a, b, ha, hb, h⟩
    exact ⟨a, b, ha, hb, fun x hx => f.1.symm_apply_eq.2 (h x hx).symm⟩

theorem map_zero_of (f : thompsonF) : f.1 0 = 0 := f.2.1 0 (.inl le_rfl)

theorem map_one_of (f : thompsonF) : f.1 1 = 1 := f.2.1 1 (.inr le_rfl)

theorem conj_fix (g f : ℝ ≃o ℝ) {x : ℝ} (h : f (g.symm x) = g.symm x) : (g * f * g⁻¹) x = x := by
  change g (f (g.symm x)) = x
  rw [h, g.apply_symm_apply]

instance : thompsonC.Normal := by
  refine ⟨?_⟩
  rintro f ⟨a, b, ha, hb, h⟩ g
  refine ⟨g.1 a, g.1 b, ?_, ?_, fun x hx => conj_fix g.1 f.1 (h _ ?_)⟩
  · rw [← map_zero_of g]; exact g.1.lt_iff_lt.2 ha
  · rw [← map_one_of g]; exact g.1.lt_iff_lt.2 hb
  · rwa [g.1.symm_apply_le, g.1.le_symm_apply]

/-- Two maps commute if one fixes all points above `c` and the other one all points below `c`. -/
theorem commute_of_split {f g : thompsonF} {c : ℝ} (hf : ∀ x, c ≤ x → f.1 x = x)
    (hg : ∀ x, x ≤ c → g.1 x = x) : Commute f g := by
  refine Subtype.ext (RelIso.ext fun x => ?_)
  change f.1 (g.1 x) = g.1 (f.1 x)
  rcases le_total x c with h | h
  · have h1 : f.1 x ≤ c := by
      have := f.1.monotone h
      rwa [hf c le_rfl] at this
    rw [hg x h, hg _ h1]
  · have h1 : c ≤ g.1 x := by
      have := g.1.monotone h
      rwa [hg c le_rfl] at this
    rw [hf x h, hf _ h1]

/-! ### Germs at the end points -/

/-- `f x = 2 ^ k x` for small `x ≥ 0`. -/
def Germ (f : ℝ → ℝ) (k : ℤ) : Prop := ∀ᶠ x in 𝓝[≥] (0 : ℝ), f x = 2 ^ k * x

theorem tendsto_mul_zero (k : ℤ) : Tendsto (fun x : ℝ => (2 : ℝ) ^ k * x) (𝓝[≥] 0) (𝓝[≥] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun x : ℝ => (2 : ℝ) ^ k * x := continuous_const.mul continuous_id
    exact (this.tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : (0 : ℝ) ≤ x := hx
    exact mul_nonneg (zpow_nonneg zero_le_two _) hx

theorem Germ.comp {f g : ℝ → ℝ} {k m : ℤ} (hf : Germ f k) (hg : Germ g m) :
    Germ (fun x => f (g x)) (k + m) := by
  filter_upwards [hg, (tendsto_mul_zero m).eventually hf] with x h1 h2
  rw [h1, h2, zpow_add₀ two_ne_zero, mul_assoc]

theorem Germ.inv {f g : ℝ → ℝ} {k : ℤ} (hf : Germ f k) (h : ∀ x, g (f x) = x) : Germ g (-k) := by
  filter_upwards [(tendsto_mul_zero (-k)).eventually hf] with x h1
  rw [← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul] at h1
  rw [← h1, h, h1]

/-- The slope of `f` at 0 is `2 ^ k`. -/
def Germ0 (f : thompsonF) (k : ℤ) : Prop := Germ f.1 k

/-- The slope of `f` at 1 is `2 ^ k`. -/
def Germ1 (f : thompsonF) (k : ℤ) : Prop := Germ (fun x => 1 - f.1 (1 - x)) k

theorem Germ0.mul {f g : thompsonF} {k m : ℤ} (hf : Germ0 f k) (hg : Germ0 g m) :
    Germ0 (f * g) (k + m) := Germ.comp (f := f.1) (g := g.1) hf hg

theorem Germ1.mul {f g : thompsonF} {k m : ℤ} (hf : Germ1 f k) (hg : Germ1 g m) :
    Germ1 (f * g) (k + m) := by
  have := Germ.comp hf hg
  simp only [sub_sub_cancel] at this
  exact this

theorem Germ0.inv {f : thompsonF} {k : ℤ} (hf : Germ0 f k) : Germ0 f⁻¹ (-k) :=
  Germ.inv hf fun x => f.1.symm_apply_apply x

theorem Germ1.inv {f : thompsonF} {k : ℤ} (hf : Germ1 f k) : Germ1 f⁻¹ (-k) :=
  Germ.inv hf fun x => by
    change 1 - f.1.symm (1 - (1 - f.1 (1 - x))) = x
    rw [sub_sub_cancel, f.1.symm_apply_apply, sub_sub_cancel]

theorem germ0_one : Germ0 1 0 := .of_forall fun x => by
  change x = _
  simp

theorem germ1_one : Germ1 1 0 := .of_forall fun x => by
  change 1 - (1 - x) = _
  simp

theorem Germ0.zpow {f : thompsonF} {k : ℤ} (hf : Germ0 f k) (n : ℤ) : Germ0 (f ^ n) (n * k) := by
  have h : ∀ n : ℕ, Germ0 (f ^ n) (n * k) := by
    intro n
    induction n with
    | zero => simpa using germ0_one
    | succ n ih =>
      rw [pow_succ]
      convert ih.mul hf using 1
      push_cast; ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact h m
  · rw [zpow_neg, zpow_natCast, neg_mul]; exact (h m).inv

theorem Germ1.zpow {f : thompsonF} {k : ℤ} (hf : Germ1 f k) (n : ℤ) : Germ1 (f ^ n) (n * k) := by
  have h : ∀ n : ℕ, Germ1 (f ^ n) (n * k) := by
    intro n
    induction n with
    | zero => simpa using germ1_one
    | succ n ih =>
      rw [pow_succ]
      convert ih.mul hf using 1
      push_cast; ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact h m
  · rw [zpow_neg, zpow_natCast, neg_mul]; exact (h m).inv

theorem eventually_iff_ge {p : ℝ → Prop} :
    (∀ᶠ x in 𝓝[≥] (0 : ℝ), p x) ↔ ∃ e > 0, ∀ x, 0 ≤ x → x < e → p x := by
  rw [(nhdsGE_basis (0 : ℝ)).eventually_iff]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, fun x h0 hx => h ⟨h0, hx⟩⟩,
    fun ⟨e, he, h⟩ => ⟨e, he, fun x hx => h x hx.1 hx.2⟩⟩

theorem exists_germ0 (f : thompsonF) : ∃ k, Germ0 f k := by
  obtain ⟨-, S, -, h⟩ := f.2
  obtain ⟨m, hm, hmin⟩ := (insert 1 (S.filter (0 < ·))).exists_min_image id ⟨1, by simp⟩
  have hm0 : 0 < m := by
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact one_pos
    · exact (Finset.mem_filter.1 hm).2
  obtain ⟨k, hk⟩ := h 0 m hm0 fun s hs => by
    by_contra hc
    push Not at hc
    exact absurd (hmin s (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hs, hc.1⟩))) (not_le.2 hc.2)
  refine ⟨k, eventually_iff_ge.2 ⟨m, hm0, fun x h0 hx => ?_⟩⟩
  rw [hk x ⟨h0, hx.le⟩, map_zero_of]
  ring

theorem exists_germ1 (f : thompsonF) : ∃ k, Germ1 f k := by
  obtain ⟨-, S, -, h⟩ := f.2
  obtain ⟨m, hm, hmax⟩ := (insert 0 (S.filter (· < 1))).exists_max_image id ⟨0, by simp⟩
  have hm1 : m < 1 := by
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact one_pos
    · exact (Finset.mem_filter.1 hm).2
  obtain ⟨k, hk⟩ := h m 1 hm1 fun s hs => by
    by_contra hc
    push Not at hc
    exact absurd (hmax s (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hs, hc.2⟩))) (not_le.2 hc.1)
  refine ⟨k, eventually_iff_ge.2 ⟨1 - m, sub_pos.2 hm1, fun x h0 hx => ?_⟩⟩
  have h1 := hk 1 ⟨hm1.le, le_rfl⟩
  rw [map_one_of] at h1
  have h2 := hk (1 - x) ⟨by linarith, by linarith⟩
  change 1 - f.1 (1 - x) = _
  rw [h2]
  linarith

theorem mem_thompsonC_of_germ {f : thompsonF} (h0 : Germ0 f 0) (h1 : Germ1 f 0) :
    f ∈ thompsonC := by
  obtain ⟨a, ha, ha'⟩ := eventually_iff_ge.1 h0
  obtain ⟨b, hb, hb'⟩ := eventually_iff_ge.1 h1
  refine ⟨a / 2, 1 - b / 2, by linarith, by linarith, fun x hx => ?_⟩
  by_cases hx' : x ≤ 0 ∨ 1 ≤ x
  · exact f.2.1 x hx'
  push Not at hx'
  rcases hx with hx | hx
  · simpa using ha' x hx'.1.le (by linarith)
  · have : 1 - f.1 (1 - (1 - x)) = _ := hb' (1 - x) (by linarith) (by linarith)
    rw [sub_sub_cancel, zpow_zero, one_mul] at this
    linarith

/-! ### Two commuting elements with nontrivial germs -/

/-- An element with slope 2 at 0 that is the identity on `[1/2, 1]`. -/
noncomputable def elX : thompsonF := ⟨bas 0 (1 / 8) (by norm_num), bas_mem _ dy.zero_mem
  ⟨1, 3, by norm_num⟩ le_rfl (by norm_num)⟩

/-- An element with slope 1/2 at 1 that is the identity on `[0, 1/2]`. -/
noncomputable def elY : thompsonF := ⟨bas (1 / 2) (1 / 8) (by norm_num), bas_mem _
  ⟨1, 1, by norm_num⟩ ⟨1, 3, by norm_num⟩ (by norm_num) (by norm_num)⟩

theorem elX_fix {x : ℝ} (h : 1 / 2 ≤ x) : elX.1 x = x := bas_of_out (by norm_num) (.inr (by linarith))

theorem elY_fix {x : ℝ} (h : x ≤ 1 / 2) : elY.1 x = x := bas_of_out (by norm_num) (.inl h)

theorem commute_elX_elY : Commute elX elY := commute_of_split (fun _ => elX_fix) fun _ => elY_fix

theorem germ0_elX : Germ0 elX 1 := eventually_iff_ge.2 ⟨1 / 8, by norm_num, fun x h0 hx => by
  change bas 0 (1 / 8) (by norm_num) x = _
  rw [bas_apply, zpow_one]
  split_ifs <;> linarith⟩

theorem germ1_elX : Germ1 elX 0 := eventually_iff_ge.2 ⟨1 / 2, by norm_num, fun x h0 hx => by
  change 1 - elX.1 (1 - x) = _
  rw [elX_fix (by linarith)]; simp⟩

theorem germ0_elY : Germ0 elY 0 := eventually_iff_ge.2 ⟨1 / 2, by norm_num, fun x h0 hx => by
  rw [elY_fix hx.le]; simp⟩

theorem germ1_elY : Germ1 elY (-1) := eventually_iff_ge.2 ⟨1 / 8, by norm_num, fun x h0 hx => by
  change 1 - bas (1 / 2) (1 / 8) (by norm_num) (1 - x) = _
  rw [bas_apply, zpow_neg_one]
  split_ifs <;> linarith⟩

/-- `F` is generated by the two elements and `F_c`. -/
theorem exists_decomp (f : thompsonF) : ∃ m n : ℤ, ∃ c ∈ thompsonC, f = elX ^ m * elY ^ n * c := by
  obtain ⟨k, hk⟩ := exists_germ0 f
  obtain ⟨l, hl⟩ := exists_germ1 f
  refine ⟨k, -l, (elX ^ k * elY ^ (-l))⁻¹ * f, mem_thompsonC_of_germ ?_ ?_, by group⟩
  · have := ((germ0_elX.zpow k).mul (germ0_elY.zpow (-l))).inv.mul hk
    convert this using 1; ring
  · have := ((germ1_elX.zpow k).mul (germ1_elY.zpow (-l))).inv.mul hl
    convert this using 1; ring

/-- The group `[F_c, F_c]`. -/
abbrev commC : Subgroup thompsonF := ⁅thompsonC, thompsonC⁆

/-- If `s` commutes with `e` and `t s ∈ F_c`, then `[t, e] ∈ [F_c, F_c]`. -/
theorem commutator_mem_commC {t s e : thompsonF} (he : e ∈ thompsonC) (hs : Commute s e)
    (hts : t * s ∈ thompsonC) : ⁅t, e⁆ ∈ commC := by
  have h := Subgroup.commutator_mem_commutator hts he
  have h1 : ⁅t * s, e⁆ = ⁅t, e⁆ := by
    rw [commutatorElement_def, commutatorElement_def]
    calc t * s * e * (t * s)⁻¹ * e⁻¹ = t * (s * e) * s⁻¹ * t⁻¹ * e⁻¹ := by group
      _ = t * e * t⁻¹ * e⁻¹ := by rw [hs.eq]; group
  rwa [h1] at h

theorem elX_commutator {e : thompsonF} (he : e ∈ thompsonC) : ⁅elX, e⁆ ∈ commC := by
  obtain ⟨a, b, ha, hb, h⟩ := id he
  obtain ⟨q, hq, hq0, hqa⟩ := exists_dy_btwn (lt_min ha one_pos)
  rw [lt_min_iff] at hqa
  obtain ⟨g, hg, -, hgq⟩ := exists_map_eq le_rfl le_rfl (p := 1 / 2) ⟨1, 1, by norm_num⟩ hq
    (by norm_num) hq0 (by norm_num) hqa.2
  let g' : thompsonF := ⟨g, hg⟩
  have hfix : ∀ x, a ≤ x → (g' * elX⁻¹ * g'⁻¹).1 x = x := fun x hx => by
    refine conj_fix g elX.1⁻¹ ?_
    refine elX.1.symm_apply_eq.2 (elX_fix ?_).symm
    rw [g.le_symm_apply, hgq]
    exact hqa.1.le.trans hx
  refine commutator_mem_commC he (commute_of_split (c := a) hfix fun x hx => h x (.inl hx)) ?_
  obtain ⟨k, hk⟩ := exists_germ0 g'
  obtain ⟨l, hl⟩ := exists_germ1 g'
  refine mem_thompsonC_of_germ ?_ ?_
  · have := germ0_elX.mul ((hk.mul germ0_elX.inv).mul hk.inv)
    convert this using 1; ring
  · have := germ1_elX.mul ((hl.mul germ1_elX.inv).mul hl.inv)
    convert this using 1; ring

theorem elY_commutator {e : thompsonF} (he : e ∈ thompsonC) : ⁅elY, e⁆ ∈ commC := by
  obtain ⟨a, b, ha, hb, h⟩ := id he
  obtain ⟨q, hq, hqb, hq1⟩ := exists_dy_btwn (max_lt hb one_pos)
  rw [max_lt_iff] at hqb
  obtain ⟨g, hg, -, hgq⟩ := exists_map_eq le_rfl le_rfl (p := 1 / 2) ⟨1, 1, by norm_num⟩ hq
    (by norm_num) hqb.2 (by norm_num) hq1
  let g' : thompsonF := ⟨g, hg⟩
  have hfix : ∀ x, x ≤ b → (g' * elY⁻¹ * g'⁻¹).1 x = x := fun x hx => by
    refine conj_fix g elY.1⁻¹ ?_
    refine elY.1.symm_apply_eq.2 (elY_fix ?_).symm
    rw [g.symm_apply_le, hgq]
    exact hx.trans hqb.1.le
  refine commutator_mem_commC he (commute_of_split (c := b) (fun x hx => h x (.inr hx)) hfix).symm ?_
  obtain ⟨k, hk⟩ := exists_germ0 g'
  obtain ⟨l, hl⟩ := exists_germ1 g'
  refine mem_thompsonC_of_germ ?_ ?_
  · have := germ0_elY.mul ((hk.mul germ0_elY.inv).mul hk.inv)
    convert this using 1; ring
  · have := germ1_elY.mul ((hl.mul germ1_elY.inv).mul hl.inv)
    convert this using 1; ring

/-- `[F, F] = [F_c, F_c]` -/
theorem commutator_eq_commC : commutator thompsonF = commC := by
  refine le_antisymm ?_ (Subgroup.commutator_mono le_top le_top)
  let π := QuotientGroup.mk' commC
  have hπ : ∀ x y, ⁅x, y⁆ ∈ commC → Commute (π x) (π y) := fun x y h => by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 h
  have hc : ∀ c ∈ thompsonC, ∀ f, Commute (π f) (π c) := by
    intro c hc f
    obtain ⟨m, n, d, hd, rfl⟩ := exists_decomp f
    rw [map_mul, map_mul, map_zpow, map_zpow]
    exact (((hπ _ _ (elX_commutator hc)).zpow_left m).mul_left
      ((hπ _ _ (elY_commutator hc)).zpow_left n)).mul_left
        (hπ _ _ (Subgroup.commutator_mem_commutator hd hc))
  rw [commutator_def, Subgroup.commutator_le]
  intro f _ g _
  obtain ⟨m, n, d, hd, rfl⟩ := exists_decomp f
  obtain ⟨m', n', d', hd', rfl⟩ := exists_decomp g
  have h1 : Commute (elX ^ m * elY ^ n) (elX ^ m' * elY ^ n') :=
    (((Commute.refl elX).zpow_zpow m m').mul_right (commute_elX_elY.zpow_zpow m n')).mul_left
      ((commute_elX_elY.symm.zpow_zpow n m').mul_right ((Commute.refl elY).zpow_zpow n n'))
  have h2 : Commute (π (elX ^ m * elY ^ n * d)) (π (elX ^ m' * elY ^ n' * d')) := by
    rw [map_mul π (elX ^ m' * elY ^ n')]
    refine .mul_right ?_ (hc d' hd' _)
    rw [map_mul π (elX ^ m * elY ^ n)]
    exact (h1.map π).mul_left (hc d hd _).symm
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement] at h2
  exact (QuotientGroup.eq_one_iff _).1 h2

/-- `Q`, the commutator subgroup of `F`. -/
abbrev thompsonQ : Subgroup thompsonF := commutator thompsonF

/-- For `0 < a` and `b < 1` some element of `F_c` maps `a` above `b`. -/
theorem exists_displace {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ∃ h ∈ thompsonC, b ≤ h.1 a := by
  obtain ⟨u, -, hu, hu'⟩ := exists_dy_btwn (lt_min ha one_pos)
  rw [lt_min_iff] at hu'
  obtain ⟨p, hp, hup, hp'⟩ := exists_dy_btwn (lt_min hu'.1 hu'.2)
  rw [lt_min_iff] at hp'
  obtain ⟨q, hq, hbq, hq1⟩ := exists_dy_btwn (max_lt hb hp'.2)
  rw [max_lt_iff] at hbq
  obtain ⟨v, -, hqv, hv1⟩ := exists_dy_btwn hq1
  obtain ⟨h, hh, hs, hhp⟩ := exists_map_eq hv1.le hu.le hp hq hup (hup.trans hbq.2)
    (hbq.2.trans hqv) hqv
  refine ⟨⟨h, hh⟩, ⟨u, v, hu, hv1, hs⟩, ?_⟩
  change b ≤ h a
  calc b ≤ q := hbq.1.le
    _ = h p := hhp.symm
    _ ≤ h a := h.monotone hp'.1.le

/-- `Q` is perfect. -/
instance : Group.IsPerfect thompsonQ := by
  rw [Subgroup.isPerfect_iff]
  refine le_antisymm (Subgroup.commutator_le_left _ _) ?_
  conv_lhs => rw [thompsonQ, commutator_eq_commC]
  rw [Subgroup.commutator_le]
  intro f hf g hg
  obtain ⟨a, b, ha, hb, h⟩ := hf
  obtain ⟨a', b', ha', hb', h'⟩ := hg
  -- a common support `[c, d]`
  let c := min a a'
  let d := max b b'
  have hc : 0 < c := lt_min ha ha'
  have hd : d < 1 := max_lt hb hb'
  have hfL : ∀ x, x ≤ c → f.1 x = x := fun x hx => h x (.inl (hx.trans (min_le_left _ _)))
  have hfR : ∀ x, d ≤ x → f.1 x = x := fun x hx => h x (.inr ((le_max_left _ _).trans hx))
  have hgL : ∀ x, x ≤ c → g.1 x = x := fun x hx => h' x (.inl (hx.trans (min_le_right _ _)))
  have hgR : ∀ x, d ≤ x → g.1 x = x := fun x hx => h' x (.inr ((le_max_right _ _).trans hx))
  obtain ⟨s, -, hs⟩ := exists_displace hc hd
  have hd' : max d (s.1 d) < 1 := max_lt hd (by
    rw [← map_one_of s]; exact s.1.lt_iff_lt.2 hd)
  obtain ⟨t, -, ht⟩ := exists_displace hc hd'
  rw [max_le_iff] at ht
  let f₁ := s * f⁻¹ * s⁻¹
  let g₁ := t * g⁻¹ * t⁻¹
  have h1 : ∀ x, x ≤ d → f₁.1 x = x := fun x hx => conj_fix s.1 f.1⁻¹
    (f.1.symm_apply_eq.2 (hfL _ (s.1.symm_apply_le.2 (hx.trans hs))).symm)
  have h2 : ∀ x, s.1 d ≤ x → f₁.1 x = x := fun x hx => conj_fix s.1 f.1⁻¹
    (f.1.symm_apply_eq.2 (hfR _ (s.1.le_symm_apply.2 hx)).symm)
  have h3 : ∀ x, x ≤ t.1 c → g₁.1 x = x := fun x hx => conj_fix t.1 g.1⁻¹
    (g.1.symm_apply_eq.2 (hgL _ (t.1.symm_apply_le.2 hx)).symm)
  have c1 : Commute g f₁ := commute_of_split hgR h1
  have c2 : Commute f₁ g₁ := commute_of_split h2 fun x hx => h3 x (hx.trans ht.2)
  have c3 : Commute f g₁ := commute_of_split hfR fun x hx => h3 x (hx.trans ht.1)
  have h4 : ⁅⁅f, s⁆, ⁅g, t⁆⁆ ∈ ⁅thompsonQ, thompsonQ⁆ :=
    Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top f) (Subgroup.mem_top s))
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top t))
  have h5 : ⁅⁅f, s⁆, ⁅g, t⁆⁆ = ⁅f, g⁆ := by
    have e1 : ⁅f, s⁆ = f * f₁ := by simp only [commutatorElement_def, f₁]; group
    have e2 : ⁅g, t⁆ = g * g₁ := by simp only [commutatorElement_def, g₁]; group
    have e3 : f₁ * (g * g₁) = g * g₁ * f₁ := (c1.symm.mul_right c2).eq
    have e4 : g₁ * f⁻¹ = f⁻¹ * g₁ := (c3.inv_left).symm.eq
    rw [e1, e2, commutatorElement_def, commutatorElement_def]
    calc f * f₁ * (g * g₁) * (f * f₁)⁻¹ * (g * g₁)⁻¹
        = f * (f₁ * (g * g₁)) * f₁⁻¹ * f⁻¹ * g₁⁻¹ * g⁻¹ := by group
      _ = f * g * (g₁ * f⁻¹) * g₁⁻¹ * g⁻¹ := by rw [e3]; group
      _ = f * g * f⁻¹ * g⁻¹ := by rw [e4]; group
  rwa [h5] at h4

/-! ### The action on the dyadic rationals -/

/-- The set `Λ` of the dyadic rationals in `(0, 1)`. -/
abbrev Dy01 : Type := {x : ℝ // x ∈ dy ∧ 0 < x ∧ x < 1}

instance : Countable Dy01 :=
  Function.Injective.countable (f := fun x : Dy01 => (⟨x.1, x.2.1⟩ : dy)) fun _ _ h =>
    Subtype.ext (congrArg (fun z : dy => (z : ℝ)) h)

instance : Nonempty Dy01 := ⟨⟨2⁻¹, half_mem, by norm_num, by norm_num⟩⟩

instance : NoMinOrder Dy01 := ⟨fun x => ⟨⟨x.1 * 2⁻¹, dy.mul_mem x.2.1 half_mem, by
  have := x.2.2.1; linarith, by have := x.2.2.1; have := x.2.2.2; linarith⟩, by
  have := x.2.2.1
  change x.1 * 2⁻¹ < x.1
  linarith⟩⟩

theorem mem_dy01 (f : thompsonF) {x : ℝ} (hx : x ∈ dy ∧ 0 < x ∧ x < 1) :
    f.1 x ∈ dy ∧ 0 < f.1 x ∧ f.1 x < 1 := by
  refine ⟨map_dy_of_mem f.2 hx.1, ?_, ?_⟩
  · rw [← map_zero_of f]; exact f.1.lt_iff_lt.2 hx.2.1
  · rw [← map_one_of f]; exact f.1.lt_iff_lt.2 hx.2.2

/-- The action of `F` on `Λ` by order automorphisms. -/
def dyAct : thompsonF →* (Dy01 ≃o Dy01) where
  toFun f :=
    { toFun := fun x => ⟨f.1 x.1, mem_dy01 f x.2⟩
      invFun := fun x => ⟨f.1.symm x.1, mem_dy01 f⁻¹ x.2⟩
      left_inv := fun x => Subtype.ext (f.1.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (f.1.apply_symm_apply x.1)
      map_rel_iff' := f.1.le_iff_le }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem dyAct_apply (f : thompsonF) (x : Dy01) : (dyAct f x).1 = f.1 x.1 := rfl

theorem dyAct_injective : Function.Injective dyAct := by
  have key : ∀ f : thompsonF, dyAct f = 1 → ∀ x, ¬ x < f.1 x := by
    intro f hf x hx
    obtain ⟨d, hd, h1, h2⟩ := exists_dy_btwn hx
    have h3 : f.1 d = d := by
      by_cases h : d ≤ 0 ∨ 1 ≤ d
      · exact f.2.1 d h
      · push Not at h
        have := dyAct_apply f ⟨d, hd, h.1, h.2⟩
        rw [hf] at this
        exact this.symm
    have h4 := f.1.lt_iff_lt.2 h1
    rw [h3] at h4
    exact lt_asymm h2 h4
  refine (injective_iff_map_eq_one _).2 fun f hf => Subtype.ext (RelIso.ext fun x => ?_)
  refine le_antisymm (not_lt.1 (key f hf x)) (not_lt.1 fun h => ?_)
  refine key f⁻¹ (by rw [map_inv, hf, inv_one]) (f.1 x) ?_
  change f.1 x < f.1.symm (f.1 x)
  rwa [f.1.symm_apply_apply]

/-- `Q` acts transitively on `Λ`. -/
theorem thompsonQ_transitive (k l : Dy01) : ∃ q : thompsonQ, dyAct q k = l := by
  obtain ⟨u, -, hu, hu'⟩ := exists_dy_btwn (lt_min k.2.2.1 l.2.2.1)
  obtain ⟨v, -, hv, hv'⟩ := exists_dy_btwn (max_lt k.2.2.2 l.2.2.2)
  rw [lt_min_iff] at hu'
  rw [max_lt_iff] at hv
  obtain ⟨h, hh, hs, hkl⟩ := exists_map_eq hv'.le hu.le k.2.1 l.2.1 hu'.1 hu'.2 hv.1 hv.2
  obtain ⟨t, -, ht⟩ := exists_displace hu hv'
  refine ⟨⟨⁅⟨h, hh⟩, t⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
    (Subgroup.mem_top t)⟩, Subtype.ext ?_⟩
  change h (t.1 (h.symm (t.1.symm k.1))) = l.1
  have h1 : h.symm (t.1.symm k.1) = t.1.symm k.1 := by
    refine h.symm_apply_eq.2 (hs _ (.inl ?_)).symm
    rw [t.1.symm_apply_le]
    exact hv.1.le.trans ht
  rw [h1, t.1.apply_symm_apply, hkl]

/-- `F` is countable: an element is determined by its values at the break points. -/
instance : Countable thompsonF := by
  classical
  choose S hS hPL using fun f : thompsonF => f.2.2
  let T : thompsonF → Finset ℝ := fun f => insert 0 (insert 1 (S f))
  have hT : ∀ f, ∀ s ∈ T f, s ∈ dy := by
    intro f s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact dy.zero_mem
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact dy.one_mem
    · exact hS f s hs
  let Φ : thompsonF → Finset (dy × dy) := fun f =>
    (T f).attach.image fun s => (⟨s.1, hT f _ s.2⟩, ⟨f.1 s.1, map_dy_of_mem f.2 (hT f _ s.2)⟩)
  have hΦ : ∀ f, ∀ p : dy × dy, p ∈ Φ f ↔ p.1.1 ∈ T f ∧ f.1 p.1.1 = p.2.1 := by
    intro f p
    simp only [Φ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hs, rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨p.1.1, h1, Prod.ext rfl (Subtype.ext h2)⟩
  refine Function.Injective.countable (f := Φ) fun f g hfg => Subtype.ext (RelIso.ext fun x => ?_)
  have hTT : ∀ s ∈ T f, s ∈ T g ∧ f.1 s = g.1 s := by
    intro s hs
    have h1 := (hΦ f (⟨s, hT f s hs⟩, ⟨f.1 s, map_dy_of_mem f.2 (hT f s hs)⟩)).2 ⟨hs, rfl⟩
    rw [hfg] at h1
    have h2 := (hΦ g _).1 h1
    exact ⟨h2.1, h2.2.symm⟩
  have hTT' : ∀ s ∈ T g, s ∈ T f := by
    intro s hs
    have h1 := (hΦ g (⟨s, hT g s hs⟩, ⟨g.1 s, map_dy_of_mem g.2 (hT g s hs)⟩)).2 ⟨hs, rfl⟩
    rw [← hfg] at h1
    exact ((hΦ f _).1 h1).1
  by_cases hx : x ≤ 0 ∨ 1 ≤ x
  · rw [f.2.1 x hx, g.2.1 x hx]
  push Not at hx
  by_cases hxT : x ∈ T f
  · exact (hTT x hxT).2
  -- the two neighbours of `x` among the break points
  obtain ⟨a, ha, hamax⟩ := ((T f).filter (· < x)).exists_max_image id
    ⟨0, Finset.mem_filter.2 ⟨by simp [T], hx.1⟩⟩
  obtain ⟨b, hb, hbmin⟩ := ((T f).filter (x < ·)).exists_min_image id
    ⟨1, Finset.mem_filter.2 ⟨by simp [T], hx.2⟩⟩
  rw [Finset.mem_filter] at ha hb
  have hsep : ∀ s ∈ T f, s ≤ a ∨ b ≤ s := by
    intro s hs
    rcases lt_trichotomy s x with h | rfl | h
    · exact .inl (hamax s (Finset.mem_filter.2 ⟨hs, h⟩))
    · exact absurd hs hxT
    · exact .inr (hbmin s (Finset.mem_filter.2 ⟨hs, h⟩))
  have hab := ha.2.trans hb.2
  obtain ⟨m, hm⟩ := hPL f a b hab fun s hs => hsep s
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs))
  obtain ⟨n, hn⟩ := hPL g a b hab fun s hs => hsep s (hTT' s
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)))
  have h1 := hm b ⟨hab.le, le_rfl⟩
  have h2 := hn b ⟨hab.le, le_rfl⟩
  rw [(hTT b hb.1).2, h2, (hTT a ha.1).2, add_right_inj,
    mul_left_inj' (sub_pos.2 hab).ne'] at h1
  rw [hm x ⟨ha.2.le, hb.2.le⟩, hn x ⟨ha.2.le, hb.2.le⟩, (hTT a ha.1).2, h1]

end SimpleElementaryGroupsRank
