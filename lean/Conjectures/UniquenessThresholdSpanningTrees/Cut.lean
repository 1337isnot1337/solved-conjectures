import Conjectures.UniquenessThresholdSpanningTrees.Cells
import Conjectures.MinimalSpanningForests.Uniqueness
import Mathlib.Data.Fintype.Sets

/-!
# Separating the two ends of an edge

`HH E O` is the graph on the vertices of the complex `X` in which the two ends of an edge are joined
if `O` holds for one of the bridges of this edge that belong to `E`. The lemma `cut` is the
deterministic step in the proof of Lemma 6 (b): if in each polygon at the edge `⟨η⟩` some other side is
closed, and its two ends are not joined beyond it, then the two ends of `⟨η⟩` are not joined.
-/

open Set
open scoped Pointwise
open MinimalSpanningForests (FP reach_induction ltr idx len len_cons idx_ltr fp_cases relabel_idx_len idx_cons)

namespace UniquenessThresholdSpanningTrees

/-- The graph on the vertices of `X` that is given by the bridges in `E` for which `O` holds. -/
def HH (E : Set L) (O : L → Prop) : SimpleGraph Ver where
  Adj v w := v ≠ w ∧ ∃ y ∈ E, O y ∧
    ((v = ve y ∧ w = ve (y * om 1)) ∨ (w = ve y ∧ v = ve (y * om 1)))
  symm := ⟨fun _ _ ⟨h, y, h1, h2, h3⟩ ↦ ⟨h.symm, y, h1, h2, h3.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma HH_mono {E E' : Set L} (h : E ⊆ E') (O : L → Prop) : HH E O ≤ HH E' O :=
  fun _ _ ⟨h1, y, h2, h3⟩ ↦ ⟨h1, y, h h2, h3⟩

lemma HH_adj {E : Set L} {O : L → Prop} {y : L} (h : y ∈ E) (hO : O y) :
    (HH E O).Adj (ve y) (ve (y * om 1)) := ⟨ve_ne_om y, y, h, hO, Or.inl ⟨rfl, rfl⟩⟩

/-- The translation by `z`. -/
lemma HH_smul_reachable (z : L) (E : Set L) (O : L → Prop) (v w : Ver) :
    (HH (z • E) O).Reachable (z • v) (z • w) ↔ (HH E fun y ↦ O (z * y)).Reachable v w := by
  let e : HH E (fun y ↦ O (z * y)) ≃g HH (z • E) O := ⟨MulAction.toPerm z, fun {a b} ↦ by
    change (z • a ≠ z • b ∧ _) ↔ (a ≠ b ∧ _)
    rw [Ne, smul_left_cancel_iff]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hO, h⟩
      refine ⟨y, hy, hO, ?_⟩
      change (z • a = ve (z * y) ∧ z • b = ve (z * y * om 1)) ∨
        (z • b = ve (z * y) ∧ z • a = ve (z * y * om 1)) at h
      rw [mul_assoc, ← smul_ve, ← smul_ve] at h
      simpa only [smul_left_cancel_iff] using h
    · rintro ⟨y, hy, hO, h⟩
      refine ⟨_, ⟨y, hy, rfl⟩, hO, ?_⟩
      change (z • a = ve (z * y) ∧ z • b = ve (z * y * om 1)) ∨
        (z • b = ve (z * y) ∧ z • a = ve (z * y * om 1))
      rw [mul_assoc, ← smul_ve, ← smul_ve]
      simpa only [smul_left_cancel_iff] using h⟩
  exact e.reachable_iff

/-! ## The regions beyond the sides -/

/-- The corner number `j` of the polygon `η^i ⟨ω⟩`. -/
noncomputable def cor (i : Z3) (j : ZMod nn) : Ver := ve (et i * om j)

/-- The vertices beyond the side number `j` of the polygon `η^i ⟨ω⟩`, with the ends of this side. -/
def Rg (i : Z3) (j : ZMod nn) : Set Ver := (et i * om j) • BV

lemma cor_zero (i : Z3) : cor i 0 = ve 1 := by
  have := ve_mul_et 1 i
  rwa [one_mul, ← mul_one (et i), ← om_zero] at this

lemma cor_one (i : Z3) : cor i 1 = ve (om 1) := by
  have := ve_mul_et_om 1 i
  rwa [one_mul, one_mul] at this

lemma cor_inj {i : Z3} {j k : ZMod nn} (h : cor i j = cor i k) : j = k := by
  simpa using ix_of_ve h

lemma off_side (i : Z3) {j : ZMod nn} (hj : j ≠ 0) : Off (et i * om j) := by
  refine ⟨?_, fun v h ↦ hj (by simpa using congrArg ix h)⟩
  rw [mul_inv_rev, ← om_neg]
  by_cases hi : i = 1
  · rw [hi, map_one, inv_one, mul_one, qq_om]
  · exact qq_om_mul (neg_ne_zero.2 hj) (by rw [← map_inv, qq_et]; exact inv_ne_one.2 hi)

lemma Rg_rep {i : Z3} {j : ZMod nn} (hj : j ≠ 0) {v : Ver} (h : v ∈ Rg i j) :
    ∃ y, qq y = i ∧ ve y = v := by
  obtain ⟨b, hb, rfl⟩ := h
  have h1 : ∀ k, qq (et i * om j * om k) = i := fun k ↦ by rw [qq_mul_om, qq_mul_om, qq_et]
  rcases hb with rfl | rfl | ⟨x, hx, rfl⟩
  · exact ⟨_, h1 0, by change _ = _ • ve 1; rw [smul_ve, om_zero]⟩
  · exact ⟨_, h1 1, (smul_ve _ _).symm⟩
  · exact ⟨_, by rw [(off_side i hj).qq_mul hx, qq_mul_om, qq_et], (smul_ve _ _).symm⟩

/-- Regions in different parts have only the ends of the edge in common. -/
lemma Rg_inter_ne {i i' : Z3} (hi : i ≠ i') {j j' : ZMod nn} (hj : j ≠ 0) (hj' : j' ≠ 0) {v : Ver}
    (h : v ∈ Rg i j) (h' : v ∈ Rg i' j') : v = ve 1 ∨ v = ve (om 1) := by
  obtain ⟨y, hy, rfl⟩ := Rg_rep hj h
  obtain ⟨y', hy', e⟩ := Rg_rep hj' h'
  exact ve_of_qq_ne e.symm (by rwa [hy, hy'])

/-- Regions beyond different sides of a polygon have only corners in common. -/
lemma Rg_inter {i : Z3} {j j' : ZMod nn} (hj : j ≠ j') {v : Ver} (h : v ∈ Rg i j)
    (h' : v ∈ Rg i j') : v = cor i j ∨ v = cor i (j + 1) := by
  obtain ⟨b, hb, rfl⟩ := h'
  have hs : -j + j' ≠ 0 := fun e ↦ hj (by rw [← sub_eq_zero, ← neg_eq_zero, ← e]; ring)
  have key : ∀ x, ve x = b → qq (om (-j + j') * x) = 1 →
      (et i * om j') • b = cor i j ∨ (et i * om j') • b = cor i (j + 1) := by
    rintro x rfl hx
    have h1 : ve (om (-j + j') * x) ∈ BV := by
      have := mem_smul_BV.1 (show ve (et i * om j' * x) ∈ (et i * om j) • BV by rw [← smul_ve]; exact h)
      have e : (et i * om j)⁻¹ * (et i * om j' * x) = om (-j + j') * x := by rw [om_add, om_neg]; group
      rwa [e] at this
    have e : et i * om j' * x = et i * om j * (om (-j + j') * x) := by rw [om_add, om_neg]; group
    rw [smul_ve, e]
    by_cases h2 : ve (om (-j + j') * x) = ve 1
    · left; rw [cor, ve_mul_left.2 h2, mul_one]
    · right
      by_contra h3
      refine ve_notMem_BV hx h2 (fun h4 ↦ h3 ?_) h1
      rw [ve_mul_left.2 h4, cor, om_add, mul_assoc]
  rcases hb with rfl | rfl | ⟨x, hx, rfl⟩
  · exact key 1 rfl (by rw [mul_one, qq_om])
  · exact key (om 1) rfl (by rw [← om_add, qq_om])
  · exact key x rfl (qq_om_mul hs hx)

lemma end0 {i : Z3} {j : ZMod nn} (hj : j ≠ 0) (h : ve 1 ∈ Rg i j) : j + 1 = 0 := by
  rw [← cor_zero i, cor, Rg, mem_smul_BV] at h
  have e : (et i * om j)⁻¹ * (et i * om 0) = om (-j) := by rw [om_zero, om_neg]; group
  rw [e] at h
  by_contra hcon
  exact om_notMem_BV (neg_ne_zero.2 hj) (fun h1 ↦ hcon (by rw [← h1]; ring)) h

lemma end1 {i : Z3} {j : ZMod nn} (hj : j ≠ 0) (h : ve (om 1) ∈ Rg i j) : j = 1 := by
  rw [← cor_one i, cor, Rg, mem_smul_BV] at h
  have e : (et i * om j)⁻¹ * (et i * om 1) = om (1 - j) := by
    rw [sub_eq_neg_add, om_add, om_neg]; group
  rw [e] at h
  by_contra hcon
  exact om_notMem_BV (sub_ne_zero.2 (Ne.symm hcon)) (fun h1 ↦ hj (by
    have : j = 1 - (1 - j) := by ring
    rw [this, h1, sub_self])) h

/-- The bridges of the side number `j` of the polygon `η^i ⟨ω⟩`, and a set of bridges beyond it. -/
def Sd (E : Set L) (i : Z3) (j : ZMod nn) : Set L := (et i * om j) • (range et ∪ E)

lemma Sd_ends {E : Set L} (hE : E ⊆ Bs) {i : Z3} {j : ZMod nn} {y : L} (h : y ∈ Sd E i j) :
    ve y ∈ Rg i j ∧ ve (y * om 1) ∈ Rg i j := by
  obtain ⟨μ, hμ, rfl⟩ := h
  change ve (et i * om j * μ) ∈ _ ∧ ve (et i * om j * μ * om 1) ∈ _
  rw [mul_assoc _ μ, ← smul_ve, ← smul_ve]
  refine ⟨smul_mem_smul_set ?_, smul_mem_smul_set ?_⟩
  · rcases hμ with ⟨u, rfl⟩ | hμ
    · left; have := ve_mul_et 1 u; rwa [one_mul] at this
    · exact ve_mem_BV (hE hμ).1
  · rcases hμ with ⟨u, rfl⟩ | hμ
    · right; left; have := ve_mul_et_om 1 u; rwa [one_mul, one_mul] at this
    · exact ve_mem_BV (by rw [qq_mul_om]; exact (hE hμ).1)

lemma val_succ : ∀ k : ZMod nn, k + 1 ≠ 0 → (k + 1).val = k.val + 1 := by decide

lemma val_last : ∀ k : ZMod nn, k + 1 = 0 → k.val = 99 := by decide

lemma val_le (k : ZMod nn) : k.val ≤ 99 := Nat.le_of_lt_succ (ZMod.val_lt k)

lemma val_pos {k : ZMod nn} (h : k ≠ 0) : 0 < k.val := Nat.pos_of_ne_zero fun h' ↦
  h ((ZMod.val_eq_zero k).1 h')

/-- **The deterministic step in Lemma 6 (b).** In each polygon `η^i ⟨ω⟩`, `i ∈ I`, the side number `J i`
is closed, and its two ends are not joined beyond it. Then the ends of the edge `⟨η⟩` are not
joined. -/
theorem cut {I : Set Z3} {E : Set L} (hE : E ⊆ Bs) {O : L → Prop} {J : Z3 → ZMod nn}
    (hJ : ∀ i ∈ I, J i ≠ 0) (hc : ∀ i ∈ I, ∀ u, ¬ O (et i * om (J i) * et u))
    (hs : ∀ i ∈ I, ¬ (HH ((et i * om (J i)) • E) O).Reachable (cor i (J i)) (cor i (J i + 1))) :
    ¬ (HH (⋃ i ∈ I, ⋃ j ∈ {j : ZMod nn | j ≠ 0}, Sd E i j) O).Reachable (ve 1) (ve (om 1)) := by
  let Q : Z3 → Ver → Prop := fun i v ↦
    (HH ((et i * om (J i)) • E) O).Reachable (cor i (J i + 1)) v
  let F : Ver → Prop := fun v ↦ v = ve 1 ∨ ∃ i ∈ I,
    (∃ j, (J i).val < j.val ∧ v ∈ Rg i j) ∨ (v ∈ Rg i (J i) ∧ Q i v)
  have hQ : ∀ i ∈ I, ¬ Q i (cor i (J i)) := fun i hi h ↦ hs i hi h.symm
  have hne : ∀ {j k : ZMod nn}, k.val < j.val → j ≠ 0 := fun h e ↦ by
    rw [e, ZMod.val_zero] at h; omega
  have h10 : ve 1 ≠ ve (om 1) := fun h ↦ ve_om_ne (s := 0) (by decide) (by rw [om_zero]; exact h)
  have hone : ∀ i ∈ I, ∀ v, v = ve 1 → ∀ j ≠ 0, v ∈ Rg i j →
      (J i).val < j.val ∨ (j = J i ∧ Q i v) := by
    rintro i hi v rfl j hj hv
    have h1 := end0 hj hv
    have h2 := val_last j h1
    rcases (val_le (J i)).lt_or_eq with h3 | h3
    · left; omega
    · right
      have h4 : j = J i := ZMod.val_injective _ (h2.trans h3.symm)
      refine ⟨h4, ?_⟩
      change (HH _ O).Reachable _ _
      rw [← h4, h1, cor_zero]
  have hend1 : ∀ i ∈ I, ve (om 1) ∈ Rg i (J i) → ¬ Q i (ve (om 1)) := by
    intro i hi h h'
    have := end1 (hJ i hi) h
    rw [← cor_one i, ← this] at h'
    exact hQ i hi h'
  -- two different sides with a common corner
  have hadj : ∀ i, ∀ j k : ZMod nn, j ≠ 0 → k ≠ 0 → j ≠ k → ∀ v, v ∈ Rg i j → v ∈ Rg i k →
      (k.val = j.val + 1 ∧ v = cor i k) ∨ (j.val = k.val + 1 ∧ v = cor i j) := by
    intro i j k hj hk hjk v h1 h2
    rcases Rg_inter hjk h1 h2 with h3 | h3 <;> rcases Rg_inter hjk.symm h2 h1 with h4 | h4
    · exact (hjk (cor_inj (h3.symm.trans h4))).elim
    · have := cor_inj (h3.symm.trans h4)
      right; exact ⟨by rw [this, val_succ k (this ▸ hj)], h3⟩
    · have := cor_inj (h4.symm.trans h3)
      left; exact ⟨by rw [this, val_succ j (this ▸ hk)], h4⟩
    · exact (hjk (add_right_cancel (cor_inj (h3.symm.trans h4)))).elim
  have key : ∀ i ∈ I, ∀ j ≠ 0, ∀ v, F v → v ∈ Rg i j → (J i).val < j.val ∨ (j = J i ∧ Q i v) := by
    intro i hi j hj v hF hv
    rcases hF with h | ⟨i', hi', ⟨k, hk, h⟩ | ⟨h, hq⟩⟩
    · exact hone i hi v h j hj hv
    · by_cases hii : i' = i
      · subst hii
        by_cases hjk : j = k
        · subst hjk; exact Or.inl hk
        · rcases hadj i' j k hj (hne hk) hjk v hv h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases (show (J i').val ≤ j.val by omega).lt_or_eq with h3 | h3
            · exact Or.inl h3
            · have h4 : j = J i' := ZMod.val_injective _ h3.symm
              refine Or.inr ⟨h4, ?_⟩
              have h5 : k = J i' + 1 := by
                refine ZMod.val_injective _ ?_
                rw [h1, ← h4]
                refine (val_succ j fun h6 ↦ ?_).symm
                have := val_last j h6; have := val_le k; omega
              rw [h2, h5]
          · left; omega
      · rcases Rg_inter_ne hii (hne hk) hj h hv with h1 | h1
        · exact hone i hi v h1 j hj hv
        · rw [h1] at h
          have h2 := end1 (hne hk) h
          have h3 := val_pos (hJ i' hi')
          rw [h2] at hk
          have : (1 : ZMod nn).val = 1 := by decide
          omega
    · by_cases hii : i' = i
      · subst hii
        by_cases hjk : j = J i'
        · exact Or.inr ⟨hjk, hq⟩
        · rcases hadj i' j (J i') hj (hJ i' hi') hjk v hv h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h2] at hq; exact (hQ i' hi' hq).elim
          · left; omega
      · rcases Rg_inter_ne hii (hJ i' hi') hj h hv with h1 | h1
        · exact hone i hi v h1 j hj hv
        · rw [h1] at h hq; exact (hend1 i' hi' h hq).elim
  have hstep : ∀ v w, (HH (⋃ i ∈ I, ⋃ j ∈ {j : ZMod nn | j ≠ 0}, Sd E i j) O).Adj v w →
      F v → F w := by
    rintro v w ⟨hvw, y, hy, hO, hend⟩ hF
    obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    have h1 := Sd_ends hE hy
    have h2 : v ∈ Rg i j ∧ w ∈ Rg i j := by
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h1, h1.symm]
    rcases key i hi j hj v hF h2.1 with h3 | ⟨rfl, h3⟩
    · exact Or.inr ⟨i, hi, Or.inl ⟨j, h3, h2.2⟩⟩
    · refine Or.inr ⟨i, hi, Or.inr ⟨h2.2, h3.trans (SimpleGraph.Adj.reachable ?_)⟩⟩
      obtain ⟨μ, hμ, rfl⟩ := hy
      rcases hμ with ⟨u, rfl⟩ | hμ
      · exact (hc i hi u hO).elim
      · exact ⟨hvw, _, ⟨μ, hμ, rfl⟩, hO, hend⟩
  intro hr
  rcases reach_induction (P := F) hstep hr (Or.inl rfl) with h | ⟨i, hi, ⟨j, hj, h⟩ | ⟨h, hq⟩⟩
  · exact h10 h.symm
  · have h2 := end1 (hne hj) h
    have h3 := val_pos (hJ i hi)
    rw [h2] at hj
    have : (1 : ZMod nn).val = 1 := by decide
    omega
  · exact hend1 i hi h hq

/-! ## Exhaustion -/

/-- The bridges beyond the edge `⟨η⟩` up to the depth `d`. -/
def Ed : ℕ → Set L
  | 0 => ∅
  | d + 1 => ⋃ i ∈ {i : Z3 | i ≠ 1}, ⋃ j ∈ {j : ZMod nn | j ≠ 0}, Sd (Ed d) i j

lemma side_ne {i : Z3} {j : ZMod nn} (hj : j ≠ 0) (u v : Z3) : et i * om j * et u ≠ et v := fun h ↦
  hj (by simpa using congrArg ix h)

lemma Ed_subset (d : ℕ) : Ed d ⊆ Bs := by
  induction d with
  | zero => exact empty_subset _
  | succ d ih =>
    refine iUnion₂_subset fun i hi ↦ iUnion₂_subset fun j hj ↦ ?_
    have hq : qq (et i * om j) ≠ 1 := by rw [qq_mul_om, qq_et]; exact hi
    rintro _ ⟨μ, ⟨u, rfl⟩ | hμ, rfl⟩
    · exact ⟨by change qq (et i * om j * et u) ≠ 1; rwa [qq_mul_et (off_side i hj).ne],
        side_ne hj u⟩
    · exact (off_side i hj).mul_mem hq (ih hμ)

lemma Ed_mono {d d' : ℕ} (h : d ≤ d') : Ed d ⊆ Ed d' := by
  have : ∀ d, Ed d ⊆ Ed (d + 1) := by
    intro d
    induction d with
    | zero => exact empty_subset _
    | succ d ih =>
      exact iUnion₂_mono fun i _ ↦ iUnion₂_mono fun j _ ↦
        smul_set_mono (union_subset_union_right _ ih)
  exact monotone_nat_of_le_succ this h

lemma rot_idx_len (s : ZMod nn) (w : FP (ZMod nn) Z3) :
    idx (rot (Multiplicative.ofAdd s) w) = (idx w).map (s + ·) ∧
      len (rot (Multiplicative.ofAdd s) w) = len w :=
  relabel_idx_len (M := Z3) (add_right_injective s) w

/-- Every element that is not a power of `η` belongs to one side of one polygon at `⟨η⟩`. -/
lemma exists_Sd (x : L) (hx : ∀ v, x ≠ et v) : ∃ j : ZMod nn, j ≠ 0 ∧ ∃ μ, x = et (qq x) * om j * μ ∧
    (qq x ≠ 1 → len μ.left < len x.left) ∧ (μ ∈ range et ∨ μ ∈ Bs) := by
  set i := qq x with hi
  obtain ⟨w, hw⟩ : ∃ w, w = (et i)⁻¹ * x := ⟨_, rfl⟩
  have hxw : x = et i * w := by rw [hw, mul_inv_cancel_left]
  have hqw : qq w = 1 := by rw [hw, ← map_inv, qq_et_mul, ← hi, inv_mul_cancel]
  have hleft : x.left = ltr 0 i * w.left := by
    have h1 : (et i).right = 1 := rfl
    rw [hxw, SemidirectProduct.mul_left, et_left, h1, map_one]; rfl
  have hidx : idx w.left ≠ some 0 := fun h ↦ (pt_ne_one_iff.2 h) hqw
  have hlen : i ≠ 1 → len x.left = len w.left + 1 := fun h ↦ by rw [hleft, len_cons h hidx]
  rcases fp_cases w.left with h1 | ⟨k, m, w', h1, h2, h3⟩
  · have h4 : w = om (Multiplicative.toAdd w.right) := lam_ext (by rw [h1, om_left]) rfl
    refine ⟨Multiplicative.toAdd w.right, fun h ↦ hx i ?_, 1, ?_, fun h ↦ ?_, Or.inl ⟨1, map_one _⟩⟩
    · rw [hxw, h4, h, om_zero, mul_one]
    · rw [mul_one, ← h4, ← hxw]
    · rw [hlen h]; change len (1 : FP (ZMod nn) Z3) < _; rw [len_one]; omega
  · have h4 : idx w.left = some k := by rw [h3, idx_cons h1 h2]
    have hk : k ≠ 0 := fun h ↦ hidx (by rw [h4, h])
    have h5 : (om (-k) * w).left = rot (Multiplicative.ofAdd (-k)) w.left := by
      rw [SemidirectProduct.mul_left, om_left, one_mul]; rfl
    refine ⟨k, hk, om (-k) * w, ?_, fun h ↦ ?_, ?_⟩
    · rw [hxw, om_neg]; group
    · rw [hlen h, h5, (rot_idx_len _ _).2]; omega
    · by_cases h6 : ∃ v, om (-k) * w = et v
      · exact Or.inl (h6.imp fun _ h ↦ h.symm)
      · right
        push Not at h6
        refine ⟨pt_ne_one_iff.2 ?_, h6⟩
        rw [h5, (rot_idx_len _ _).1, h4, Option.map_some, neg_add_cancel]

/-- The sets `Ed d` exhaust the bridges beyond the edge. -/
lemma exists_mem_Ed {x : L} (hx : x ∈ Bs) : ∃ d, x ∈ Ed d := by
  obtain ⟨n, hn⟩ : ∃ n, len x.left = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨j, hj, μ, h1, h2, h3⟩ := exists_Sd x hx.2
    obtain ⟨d, hd⟩ : ∃ d, μ ∈ range et ∪ Ed d := by
      rcases h3 with h3 | h3
      · exact ⟨0, Or.inl h3⟩
      · obtain ⟨d, hd⟩ := ih _ (hn ▸ h2 hx.1) h3 rfl
        exact ⟨d, Or.inr hd⟩
    exact ⟨d + 1, mem_iUnion₂.2 ⟨qq x, hx.1, mem_iUnion₂.2 ⟨j, hj, μ, hd, h1.symm⟩⟩⟩

/-- All bridges up to the depth `d`, except those of the edge `⟨η⟩`. -/
def Ef (d : ℕ) : Set L := ⋃ i ∈ (univ : Set Z3), ⋃ j ∈ {j : ZMod nn | j ≠ 0}, Sd (Ed d) i j

lemma Ef_mono {d d' : ℕ} (h : d ≤ d') : Ef d ⊆ Ef d' :=
  iUnion₂_mono fun _ _ ↦ iUnion₂_mono fun _ _ ↦ smul_set_mono (union_subset_union_right _ (Ed_mono h))

lemma exists_mem_Ef {x : L} (hx : ∀ v, x ≠ et v) : ∃ d, x ∈ Ef d := by
  obtain ⟨j, hj, μ, h1, -, h3⟩ := exists_Sd x hx
  obtain ⟨d, hd⟩ : ∃ d, μ ∈ range et ∪ Ed d := by
    rcases h3 with h3 | h3
    · exact ⟨0, Or.inl h3⟩
    · obtain ⟨d, hd⟩ := exists_mem_Ed h3
      exact ⟨d, Or.inr hd⟩
  exact ⟨d, mem_iUnion₂.2 ⟨qq x, trivial, mem_iUnion₂.2 ⟨j, hj, μ, hd, h1.symm⟩⟩⟩

/-- A path in the union of an increasing sequence of graphs lies in one of them. -/
lemma HH_exhaust {E : ℕ → Set L} (hE : Monotone E) {E' : Set L} {O : L → Prop}
    (h : ∀ x ∈ E', O x → ∃ d, x ∈ E d) {v w : Ver} (hr : (HH E' O).Reachable v w) :
    ∃ d, (HH (E d) O).Reachable v w := by
  refine reach_induction (P := fun w ↦ ∃ d, (HH (E d) O).Reachable v w) ?_ hr ⟨0, .rfl⟩
  rintro a b ⟨hab, y, hy, hO, hend⟩ ⟨d, hd⟩
  obtain ⟨d', hd'⟩ := h y hy hO
  refine ⟨max d d', (hd.mono (HH_mono (hE (le_max_left _ _)) O)).trans
    (SimpleGraph.Adj.reachable ⟨hab, y, hE (le_max_right _ _) hd', hO, hend⟩)⟩

/-- Different sides have different bridges, also beyond them. -/
lemma Sd_disjoint {E : Set L} (hE : E ⊆ Bs) {i i' : Z3} {j j' : ZMod nn} (hj : j ≠ 0) (hj' : j' ≠ 0)
    (h : i ≠ i' ∨ j ≠ j') : Disjoint (Sd E i j) (Sd E i' j') := by
  have hq : ∀ i, ∀ j : ZMod nn, j ≠ 0 → ∀ x ∈ Sd E i j, qq x = i := by
    rintro i j hj _ ⟨μ, ⟨u, rfl⟩ | hμ, rfl⟩
    · change qq (et i * om j * et u) = i; rw [qq_mul_et (off_side i hj).ne, qq_mul_om, qq_et]
    · change qq (et i * om j * μ) = i; rw [(off_side i hj).qq_mul (hE hμ).1, qq_mul_om, qq_et]
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  have h1 := (hq i j hj x hx).symm.trans (hq i' j' hj' x hx')
  subst h1
  have hjj := h.resolve_left fun h ↦ h rfl
  obtain ⟨μ, hμ, rfl⟩ := hx
  obtain ⟨ν, hν, e⟩ := hx'
  have e : et i * om j' * ν = et i * om j * μ := e
  have hs : -j' + j ≠ 0 := fun h ↦ hjj (by rw [← sub_eq_zero, ← h]; ring)
  have e1 : ν = om (-j' + j) * μ := by
    rw [om_add, om_neg, mul_assoc, ← mul_right_inj (et i * om j'), e]; group
  have h2 : ∀ {μ : L} {s : ZMod nn}, s ≠ 0 → μ ∈ range et ∪ E → qq (om s * μ) = 1 := by
    rintro μ s hs (⟨u, rfl⟩ | hμ)
    · by_cases hu : u = 1
      · rw [hu, map_one, mul_one, qq_om]
      · exact qq_om_mul hs (by rwa [qq_et])
    · exact qq_om_mul hs (hE hμ).1
  have h3 := h2 hs hμ
  rw [← e1] at h3
  rcases hν with ⟨v, rfl⟩ | hν
  · rw [qq_et] at h3
    rw [h3, map_one] at e1
    have e2 : μ = om (-(-j' + j)) := by rw [om_neg]; exact (inv_eq_of_mul_eq_one_right e1.symm).symm
    rcases hμ with ⟨u, rfl⟩ | hμ
    · have := congrArg ix e2
      rw [ix_et, ix_om] at this
      exact hs (neg_eq_zero.1 this.symm)
    · exact (hE hμ).1 (by rw [e2, qq_om])
  · exact (hE hν).1 h3

end UniquenessThresholdSpanningTrees
