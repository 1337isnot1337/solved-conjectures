import Conjectures.SimpleElementaryGroupsRank.Extension

/-!
# Closed normal subgroups of the wreath power

`N = NN Λ D` is the wreath power along `Λ` of a topologically perfect group `H`.

* `exists_sg_mem` is the fact (S5): every nontrivial closed normal subgroup of `N` contains some `H^[i]`.
* `sg_mem_of_le`: it then contains `H^[k]` for all indices `k` whose level is at most the level of `i`.
* `not_commute`: two nontrivial closed normal subgroups do not commute.  In particular the centre of `N` is
  trivial, which is Lemma 3 (1).
* `LL l X` is the group of all elements with labels 1 above the level `l` and with labels in `X` at the
  level `l`.
* `no_component` is the part of the proof of the Theorem which shows that `N` has no closed subgroup with the
  properties of a component.
-/

namespace ElementarySelfChiefFactor

open Set Topology Filter SimpleElementaryGroupsRank
open AmenableNonElementaryGroup

universe u

section Algebra

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H}

/-- Elements of `H^[i]` and `H^[j]` commute if `i ≠ j` are indices of the same level. -/
theorem sg_comm {i j : Idx Λ D} (hij : i ≠ j) (hl : i.lev = j.lev) (a b : H) :
    NN.sg i a * NN.sg j b = NN.sg j b * NN.sg i a := by
  refine NN.ext fun m => ?_
  rw [NN.mul_apply, NN.mul_apply]
  rcases lt_or_ge m.lev i.lev with hm | hm
  · have h1 : ∀ m' : Idx Λ D, m'.lev < i.lev → NN.sg i a m' = 1 ∧ NN.sg j b m' = 1 := fun m' h =>
      ⟨NN.sg_ne (Idx.ne_of_lev h.ne) a, NN.sg_ne (Idx.ne_of_lev (h.trans_eq hl).ne) b⟩
    rw [(h1 _ hm).1, (h1 _ hm).2, (h1 _ (by rwa [NN.smul_lev])).1, (h1 _ (by rwa [NN.smul_lev])).2]
  · rw [NN.smul_eq_self fun k hk => NN.sg_ne (Idx.ne_of_lev (hl.symm.trans_lt (hm.trans_lt hk)).ne') b,
      NN.smul_eq_self fun k hk => NN.sg_ne (Idx.ne_of_lev (hm.trans_lt hk).ne') a]
    by_cases h : m = i
    · subst h
      rw [NN.sg_ne hij, mul_one, one_mul]
    · rw [NN.sg_ne h, mul_one, one_mul]

/-- Below the level of `i`, the group `H^[i]` moves an index of every level. -/
theorem exists_sg_smul_ne (i : Idx Λ D) {l : Λ} (hl : l < i.lev) :
    ∃ (h : H) (k : Idx Λ D), k.lev = l ∧ NN.sg i h • k ≠ k := by
  obtain ⟨h, hh⟩ := NN.mem_cone_iff.1 (show i.s ∈ i.cone from Idx.mk'_self i)
  refine ⟨h, .mk' l i.s, rfl, fun h' => hh (Om.ext fun m => ?_)⟩
  rw [NN.smul_mk', Idx.mk'_eq] at h'
  by_cases hm : m = i.lev
  · exact h' m (hm ▸ hl)
  · rw [NN.smul_apply, NN.sg_ne (Idx.ne_of_lev hm), one_smul]

theorem exists_moves {m : NN Λ D} (hm : m ≠ 1) : ∃ (z : Om Λ D) (l : Λ), (m • z) l ≠ z l := by
  by_contra hc
  push Not at hc
  exact hm (FaithfulSMul.eq_of_smul_eq_smul (α := Om Λ D) fun z => by rw [Om.ext (hc z), one_smul])

/-- The second step of the proof of Proposition 5 (2) of the companion proof: if `m` moves `z` at the level `l`
and `i = (k, z|k)` with `k < l`, then `[[m, a], b] = [a⁻¹, b]` for `a, b ∈ H^[i]`. -/
theorem commutator_eq {m : NN Λ D} {z : Om Λ D} {k l : Λ} (hl : (m • z) l ≠ z l) (hk : k < l) (a b : H) :
    m * NN.sg (.mk' k z) a * m⁻¹ * (NN.sg (.mk' k z) a)⁻¹ * (NN.sg (.mk' k z) b *
      (m * NN.sg (.mk' k z) a * m⁻¹ * (NN.sg (.mk' k z) a)⁻¹)⁻¹ * (NN.sg (.mk' k z) b)⁻¹) =
    NN.sg (.mk' k z) (a⁻¹ * b * a * b⁻¹) := by
  set i : Idx Λ D := .mk' k z with hi
  have hmi : m • i ≠ i := fun h => hl (by
    rw [hi, NN.smul_mk'] at h
    exact Idx.mk'_eq.1 h l hk)
  have hd : Disjoint (m • i).cone i.cone := Idx.disjoint_cone hmi rfl
  obtain ⟨x, hxd⟩ : ∃ x, x = m * NN.sg i a * m⁻¹ := ⟨_, rfl⟩
  have hx : ∀ z ∉ (m • i).cone, x • z = z := fun z hz => by
    rw [hxd, mul_smul, mul_smul, NN.sg_smul_of_notMem, smul_inv_smul]
    rwa [← NN.smul_mem_cone m, smul_inv_smul]
  have hxi : x • m • i = m • i := by
    rw [hxd, mul_smul, inv_smul_smul, mul_smul, NN.sg_smul_self]
  have hc : ∀ b, x * NN.sg i b = NN.sg i b * x := by
    intro b
    refine FaithfulSMul.eq_of_smul_eq_smul (α := Om Λ D) fun z => ?_
    rw [mul_smul, mul_smul]
    by_cases hz : z ∈ i.cone
    · have h1 : NN.sg i b • z ∈ i.cone := by
        have := (NN.smul_mem_cone (NN.sg i b) i z).2 hz
        rwa [NN.sg_smul_self] at this
      rw [hx _ (hd.notMem_of_mem_right h1), hx _ (hd.notMem_of_mem_right hz)]
    · rw [NN.sg_smul_of_notMem hz, NN.sg_smul_of_notMem]
      by_cases hz' : z ∈ (m • i).cone
      · have h1 := (NN.smul_mem_cone x (m • i) z).2 hz'
        rw [hxi] at h1
        exact hd.notMem_of_mem_left h1
      · rwa [hx z hz']
  rw [← hxd]
  have h4 : x * NN.sg i (a⁻¹ * b * a) = NN.sg i (a⁻¹ * b * a) * x := hc _
  have h5 : x * (NN.sg i a)⁻¹ * (NN.sg i b * (x * (NN.sg i a)⁻¹)⁻¹ * (NN.sg i b)⁻¹) =
      x * NN.sg i (a⁻¹ * b * a) * x⁻¹ * (NN.sg i b)⁻¹ := by
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]
  rw [h5, h4, mul_inv_cancel_right, ← map_inv, ← map_mul]

/-! ### Level subgroups -/

/-- The elements with labels 1 at the levels above `l` and labels in `X` at the level `l`. -/
def LL (l : Λ) (X : Subgroup H) : Subgroup (NN Λ D) :=
  NN.lv fun m => if l < m then ⊥ else if m = l then X else ⊤

theorem mem_LL {l : Λ} {X : Subgroup H} {g : NN Λ D} :
    g ∈ LL l X ↔ (∀ i : Idx Λ D, l < i.lev → g i = 1) ∧ ∀ i : Idx Λ D, i.lev = l → g i ∈ X := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h1 : g i ∈ if l < i.lev then ⊥ else if i.lev = l then X else ⊤ := h i
      rwa [ite_eq_left hi] at h1
    · have h1 : g i ∈ if l < i.lev then ⊥ else if i.lev = l then X else ⊤ := h i
      rwa [ite_eq_right hi.le.not_gt, ite_eq_left hi] at h1
  · rintro ⟨h1, h2⟩ i
    change g i ∈ if l < i.lev then ⊥ else if i.lev = l then X else ⊤
    split_ifs with h h'
    exacts [h1 i h, h2 i h', trivial]

theorem LL_smul {l : Λ} {X : Subgroup H} {w : NN Λ D} (hw : w ∈ LL l X) {i : Idx Λ D} (hi : l ≤ i.lev) :
    w • i = i := NN.smul_eq_self fun _ hk => (mem_LL.1 hw).1 _ (hi.trans_lt hk)

/-- Formula (2). -/
theorem LL_conj {l : Λ} {X : Subgroup H} {w : NN Λ D} (hw : w ∈ LL l X) (g : NN Λ D) {i : Idx Λ D}
    (hi : l ≤ i.lev) : (g * w * g⁻¹) (g • i) = g i * w i * (g i)⁻¹ := by
  rw [NN.conj_apply, LL_smul hw hi]

theorem LL_normal {l : Λ} {X : Subgroup H} (hX : X.Normal) : (LL l X : Subgroup (NN Λ D)).Normal := by
  refine ⟨fun w hw g => mem_LL.2 ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := MulAction.surjective g i
    change (g * w * g⁻¹) (g • i) = 1
    rw [LL_conj hw g (show l ≤ i.lev from le_of_lt hi), (mem_LL.1 hw).1 i hi, mul_one, mul_inv_cancel]
  · obtain ⟨i, rfl⟩ := MulAction.surjective g i
    change (g * w * g⁻¹) (g • i) ∈ X
    rw [LL_conj hw g (show l ≤ i.lev from le_of_eq hi.symm)]
    exact hX.conj_mem _ ((mem_LL.1 hw).2 i hi) _

theorem LL_mono {l : Λ} {X Y : Subgroup H} (h : X ≤ Y) : (LL l X : Subgroup (NN Λ D)) ≤ LL l Y :=
  fun _ hg => mem_LL.2 ⟨(mem_LL.1 hg).1, fun i hi => h ((mem_LL.1 hg).2 i hi)⟩

theorem sg_mem_LL {l : Λ} {X : Subgroup H} {i : Idx Λ D} (hi : i.lev = l) {h : H} (hh : h ∈ X) :
    NN.sg i h ∈ LL l X := by
  refine mem_LL.2 ⟨fun j hj => NN.sg_ne (Idx.ne_of_lev (hi.trans_lt hj).ne') h, fun j _ => ?_⟩
  by_cases h' : j = i
  · rw [h', NN.sg_same]; exact hh
  · rw [NN.sg_ne h']; exact X.one_mem

theorem sg_mem_LL_of_lt {l : Λ} {X : Subgroup H} {i : Idx Λ D} (hi : i.lev < l) (h : H) :
    NN.sg i h ∈ LL l X := by
  refine mem_LL.2 ⟨fun j hj => NN.sg_ne (Idx.ne_of_lev (hi.trans hj).ne') h, fun j hj => ?_⟩
  rw [NN.sg_ne (Idx.ne_of_lev (hi.trans_eq hj.symm).ne') h]
  exact X.one_mem

end Algebra

variable {H : Type u} [Group H] [TopologicalSpace H] [TDLCSC H] {Λ : Type} [LinearOrder Λ]
  {D : Base H}

omit [TDLCSC H] in
/-- A nontrivial topologically perfect Hausdorff group is not abelian. -/
theorem exists_ne_comm [T2Space H] [Nontrivial H] (hp : TopPerfect H) : ∃ a b : H, a * b ≠ b * a := by
  by_contra hc
  push Not at hc
  have h1 : commutator H = ⊥ := by
    rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact fun x _ => Subgroup.mem_centralizer_iff.2 fun y _ => hc y x
  have h2 : Dense ({1} : Set H) := by
    rw [TopPerfect, h1] at hp
    exact hp
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  have h3 := h2 a
  rw [closure_singleton] at h3
  exact ha h3

omit [TopologicalSpace H] [TDLCSC H] in
theorem nontrivial_of_base (D : Base H) : Nontrivial H := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne D.Z
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H a b
  exact ⟨g, 1, by rintro rfl; exact hab (by simpa using hg)⟩

variable [D.CompactOpen] [Countable Λ]

/-- The labels depend continuously on the element of `N`. -/
theorem continuous_label (i : Idx Λ D) : Continuous fun g : NN Λ D => g i := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  have h1 : ContinuousAt (fun g : NN Λ D => g₀⁻¹ * g) g₀ := by fun_prop
  have h2 : ContinuousAt (fun g : NN Λ D => g₀ i * (g₀⁻¹ * g) i) g₀ := by
    refine continuousAt_const.mul (ContinuousAt.comp (g := fun g : NN Λ D => g i) ?_ h1)
    rw [inv_mul_cancel]
    exact continuousAt_label i
  refine h2.congr ?_
  have h3 : (MulAction.stabilizer (NN Λ D) i : Set (NN Λ D)) ∈ 𝓝 (g₀⁻¹ * g₀) :=
    (NN.isOpen_stabilizer_idx i).mem_nhds (by rw [inv_mul_cancel]; exact one_mem _)
  filter_upwards [h1.preimage_mem_nhds h3] with g hg
  have hg : (g₀⁻¹ * g) • i = i := hg
  conv_rhs => rw [← mul_inv_cancel_left g₀ g, NN.mul_apply, hg]

theorem isClosed_LL {l : Λ} {X : Subgroup H} (hX : IsClosed (X : Set H)) :
    IsClosed ((LL l X : Subgroup (NN Λ D)) : Set (NN Λ D)) := by
  have : ((LL l X : Subgroup (NN Λ D)) : Set (NN Λ D)) =
      (⋂ (i : Idx Λ D) (_ : l < i.lev), {g | g i = 1}) ∩ ⋂ (i : Idx Λ D) (_ : i.lev = l), {g | g i ∈ X} := by
    ext g
    simp only [SetLike.mem_coe, mem_LL, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [this]
  exact (isClosed_biInter fun i _ => isClosed_singleton.preimage (continuous_label i)).inter
    (isClosed_biInter fun i _ => hX.preimage (continuous_label i))

variable (hp : TopPerfect H)
include hp

/-- If `m ∈ M` moves `z` at the level `l` and `H^[i]` normalises the closed subgroup `M`, where `i = (k, z|k)`
with `k < l`, then `M` contains `H^[i]`. -/
theorem sg_mem_of_moves {M : Subgroup (NN Λ D)} (hM : IsClosed (M : Set (NN Λ D))) {m : NN Λ D} (hm : m ∈ M)
    {z : Om Λ D} {k l : Λ} (hl : (m • z) l ≠ z l) (hk : k < l)
    (hn : ∀ x ∈ M, ∀ h, NN.sg (.mk' k z) h * x * (NN.sg (.mk' k z) h)⁻¹ ∈ M) (h : H) :
    NN.sg (.mk' k z) h ∈ M := by
  refine hp.map_mem_of_commutators (NN.sg (.mk' k z)) (NN.isClosedEmbedding_sg _).continuous hM
    (fun a b => ?_) h
  have h1 := commutator_eq hl hk a⁻¹ b
  rw [inv_inv] at h1
  rw [← h1]
  have h2 : m * NN.sg (.mk' k z) a⁻¹ * m⁻¹ * (NN.sg (.mk' k z) a⁻¹)⁻¹ ∈ M := by
    have := M.mul_mem hm (hn _ (M.inv_mem hm) a⁻¹)
    simpa only [mul_assoc] using this
  exact M.mul_mem h2 (hn _ (M.inv_mem h2) b)

/-- **(S5)** Every nontrivial closed normal subgroup of `N` contains `H^[i]` for some index `i`. -/
theorem exists_sg_mem [NoMinOrder Λ] {R : Subgroup (NN Λ D)} (hn : R.Normal)
    (hR : IsClosed (R : Set (NN Λ D))) (hR1 : R ≠ ⊥) : ∃ i, ∀ h, NN.sg i h ∈ R := by
  obtain ⟨m, hm, hm1⟩ := R.bot_or_exists_ne_one.resolve_left hR1
  obtain ⟨z, l, hl⟩ := exists_moves hm1
  obtain ⟨k, hk⟩ := exists_lt l
  exact ⟨_, sg_mem_of_moves hp hR hm hl hk fun x hx h => hn.conj_mem x hx _⟩

/-- A closed normal subgroup of `N` that contains `H^[i]` contains `H^[k]` for all indices `k` whose level is at
most the level of `i`. -/
theorem sg_mem_of_le {R : Subgroup (NN Λ D)} (hn : R.Normal) (hR : IsClosed (R : Set (NN Λ D)))
    {i : Idx Λ D} (hi : ∀ h, NN.sg i h ∈ R) {k : Idx Λ D} (hk : k.lev ≤ i.lev) (h : H) : NN.sg k h ∈ R := by
  have htr : ∀ {j k : Idx Λ D}, j.lev = k.lev → (∀ h, NN.sg j h ∈ R) → ∀ h, NN.sg k h ∈ R := by
    intro j k hjk hj h
    obtain ⟨g, hg, hg'⟩ := NN.exists_smul_idx hjk
    rw [← hg, ← NN.conj_sg hg']
    exact hn.conj_mem _ (hj h) g
  rcases hk.eq_or_lt with hk | hk
  · exact htr hk.symm hi h
  obtain ⟨h₀, k₀, hk₀, hne⟩ := exists_sg_smul_ne i hk
  refine htr hk₀ (hp.map_mem_of_commutators (NN.sg k₀) (NN.isClosedEmbedding_sg _).continuous hR
    fun a b => ?_) h
  have hconj : NN.sg i h₀ * NN.sg k₀ a⁻¹ * (NN.sg i h₀)⁻¹ = NN.sg (NN.sg i h₀ • k₀) a⁻¹ :=
    NN.conj_sg (fun j hj => NN.sg_ne (Idx.ne_of_lev ((hj.trans_eq hk₀).trans_lt hk).ne) h₀) _
  have h1 : NN.sg (NN.sg i h₀ • k₀) a⁻¹ * (NN.sg k₀ a⁻¹)⁻¹ ∈ R := by
    rw [← hconj]
    have := R.mul_mem (hi h₀) (hn.conj_mem _ (R.inv_mem (hi h₀)) (NN.sg k₀ a⁻¹))
    simpa only [mul_assoc] using this
  have h2 := R.mul_mem h1 (hn.conj_mem _ (R.inv_mem h1) (NN.sg k₀ b))
  convert h2 using 1
  have h3 : NN.sg (NN.sg i h₀ • k₀) a⁻¹ * NN.sg k₀ (a * b * a⁻¹) =
      NN.sg k₀ (a * b * a⁻¹) * NN.sg (NN.sg i h₀ • k₀) a⁻¹ := sg_comm hne rfl _ _
  have h4 : NN.sg k₀ (a * b * a⁻¹ * b⁻¹) = NN.sg (NN.sg i h₀ • k₀) a⁻¹ * NN.sg k₀ (a * b * a⁻¹) *
      (NN.sg (NN.sg i h₀ • k₀) a⁻¹)⁻¹ * (NN.sg k₀ b)⁻¹ := by
    rw [h3, mul_inv_cancel_right, ← map_inv, ← map_mul]
  rw [h4]
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]

/-- Two nontrivial closed normal subgroups of `N` do not commute. -/
theorem not_commute [NoMinOrder Λ] {R S : Subgroup (NN Λ D)} (hn : R.Normal)
    (hR : IsClosed (R : Set (NN Λ D))) (hR1 : R ≠ ⊥) (hn' : S.Normal)
    (hS : IsClosed (S : Set (NN Λ D))) (hS1 : S ≠ ⊥) : ∃ x ∈ R, ∃ y ∈ S, x * y ≠ y * x := by
  have := nontrivial_of_base D
  obtain ⟨a, b, hab⟩ := exists_ne_comm hp
  obtain ⟨i, hi⟩ := exists_sg_mem hp hn hR hR1
  obtain ⟨j, hj⟩ := exists_sg_mem hp hn' hS hS1
  have key : ∀ k : Idx Λ D, NN.sg k a * NN.sg k b ≠ NN.sg k b * NN.sg k a := fun k h => hab (by
    rw [← map_mul, ← map_mul] at h
    exact NN.sg_injective k h)
  rcases le_total i.lev j.lev with h | h
  · exact ⟨_, hi a, _, sg_mem_of_le hp hn' hS hj h b, key i⟩
  · exact ⟨_, sg_mem_of_le hp hn hR hi h a, _, hj b, key j⟩

/-- An element that commutes with a nontrivial closed normal subgroup of `N` is trivial. -/
theorem eq_one_of_commute [NoMinOrder Λ] {R : Subgroup (NN Λ D)} (hn : R.Normal)
    (hR : IsClosed (R : Set (NN Λ D))) (hR1 : R ≠ ⊥) {x : NN Λ D} (hx : ∀ y ∈ R, x * y = y * x) : x = 1 := by
  by_contra hx1
  let C : Subgroup (NN Λ D) := Subgroup.centralizer (R : Set (NN Λ D))
  have hxC : x ∈ C := Subgroup.mem_centralizer_iff.2 fun y hy => (hx y hy).symm
  obtain ⟨y, hy, z, hz, h⟩ := not_commute hp hn hR hR1 (S := C) inferInstance
    (Set.isClosed_centralizer _) (fun h => hx1 (by rwa [h, Subgroup.mem_bot] at hxC))
  exact h (Subgroup.mem_centralizer_iff.1 hz y hy)

/-- **Lemma 3 (1).** The centre of `N` is trivial. -/
theorem center_eq_bot [NoMinOrder Λ] [Nonempty Λ] : Subgroup.center (NN Λ D) = ⊥ := by
  have := nontrivial_of_base D
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  refine eq_bot_iff.2 fun x hx => ?_
  refine eq_one_of_commute hp (R := ⊤) inferInstance isClosed_univ (fun h => ha ?_)
    fun y _ => (Subgroup.mem_center_iff.1 hx y).symm
  let i : Idx Λ D := .mk' (Classical.arbitrary Λ) 0
  have h1 : NN.sg i a ∈ (⊤ : Subgroup (NN Λ D)) := trivial
  rw [h, Subgroup.mem_bot] at h1
  exact NN.sg_injective i (h1.trans (map_one _).symm)

/-- The last part of the proof of the Theorem.  Let `M ≤ S` be closed subgroups of `N` such that `S` is normal in
`N`, `M` is nontrivial and normalised by `S`.  Then `S` normalises a closed proper subgroup of `M` that is not
central in `S`. -/
theorem no_component [NoMinOrder Λ] {M S : Subgroup (NN Λ D)} (hS : S.Normal) (hSc : IsClosed (S : Set (NN Λ D)))
    (hMS : M ≤ S) (hM : IsClosed (M : Set (NN Λ D))) (hM1 : M ≠ ⊥)
    (hn : ∀ x ∈ M, ∀ y ∈ S, y * x * y⁻¹ ∈ M) :
    ∃ K : Subgroup (NN Λ D), IsClosed (K : Set (NN Λ D)) ∧ K < M ∧ (∀ x ∈ K, ∀ y ∈ S, y * x * y⁻¹ ∈ K) ∧
      ∃ x ∈ K, ∃ y ∈ S, x * y ≠ y * x := by
  have := nontrivial_of_base D
  obtain ⟨a, b, hab⟩ := exists_ne_comm hp
  obtain ⟨m, hm, hm1⟩ := M.bot_or_exists_ne_one.resolve_left hM1
  obtain ⟨j, hj⟩ := exists_sg_mem hp hS hSc fun h => hM1 (eq_bot_iff.2 (hMS.trans h.le))
  obtain ⟨z, l, hl⟩ := exists_moves hm1
  obtain ⟨k, hk⟩ := exists_lt (min l j.lev)
  have hSk : ∀ (i : Idx Λ D), i.lev ≤ k → ∀ h, NN.sg i h ∈ S := fun i hi =>
    sg_mem_of_le hp hS hSc hj (hi.trans (hk.le.trans (min_le_right _ _)))
  let i : Idx Λ D := .mk' k z
  have hiM : ∀ h, NN.sg i h ∈ M := sg_mem_of_moves hp hM hm hl (hk.trans_le (min_le_left _ _))
    fun x hx h => hn x hx _ (hSk i le_rfl h)
  have hLn : (LL k ⊥ : Subgroup (NN Λ D)).Normal := LL_normal inferInstance
  refine ⟨M ⊓ LL k ⊥, hM.inter (isClosed_LL isClosed_singleton), lt_of_le_of_ne inf_le_left fun h => ?_,
    fun x hx y hy => ⟨hn x hx.1 y hy, hLn.conj_mem x hx.2 y⟩, ?_⟩
  · obtain ⟨c, hc⟩ := exists_ne (1 : H)
    have h1 : NN.sg i c ∈ M ⊓ LL k ⊥ := h.ge (hiM c)
    have h2 := (mem_LL.1 h1.2).2 i rfl
    rw [NN.sg_same, Subgroup.mem_bot] at h2
    exact hc h2
  · obtain ⟨k', hk'⟩ := exists_lt k
    obtain ⟨h₀, k₀, hk₀, hne⟩ := exists_sg_smul_ne i (l := k') hk'
    have hconj : NN.sg i h₀ * NN.sg k₀ a⁻¹ * (NN.sg i h₀)⁻¹ = NN.sg (NN.sg i h₀ • k₀) a⁻¹ :=
      NN.conj_sg (fun j hj => NN.sg_ne (Idx.ne_of_lev ((hj.trans_eq hk₀).trans_lt hk').ne) h₀) _
    have hlt : k₀.lev < k := hk₀.trans_lt hk'
    refine ⟨NN.sg (NN.sg i h₀ • k₀) a⁻¹ * (NN.sg k₀ a⁻¹)⁻¹, Subgroup.mem_inf.2 ⟨?_, ?_⟩, NN.sg k₀ b, hSk _ hlt.le b, fun h => ?_⟩
    · rw [← hconj]
      have := M.mul_mem (hiM h₀) (hn _ (M.inv_mem (hiM h₀)) _ (hSk k₀ hlt.le a⁻¹))
      simpa only [mul_assoc] using this
    · exact mul_mem (sg_mem_LL_of_lt (by rwa [NN.smul_lev]) _) (inv_mem (sg_mem_LL_of_lt hlt _))
    · rw [← map_inv, inv_inv, mul_assoc, ← mul_assoc _ (NN.sg (NN.sg i h₀ • k₀) a⁻¹),
        ← sg_comm hne rfl, mul_assoc, mul_right_inj, ← map_mul, ← map_mul] at h
      exact hab (NN.sg_injective _ h)

end ElementarySelfChiefFactor
