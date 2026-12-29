import Conjectures.JustInfiniteCommensuratorTypes.LemmaFour

/-!
# Theorem 2 and Question 4

`G = B_0` is the profinite group of the tower with coordinates and `C = Comm G`.  `C₀` and `Cz z`
are the subgroups `C_0` and `C_{z+1}` of Section 5 of the written proof.  The three steps of that
section are `eq_one_of_forall_mem_Cz`, `im_le_Onc` and `Onc_Onc`.  `theorem_two` is Theorem 2, the
positive answer to Question 4 of Barnea, Ershov and Weigel.
-/

namespace JustInfiniteCommensuratorTypes

open SemidirectProduct Topology FreeProPPerfectAutomorphisms FreeProPCommensuratorRank
  JustInfiniteDenseNormalSubgroup

/-! ### Subgroups of the wreath products -/

namespace StageTwo

variable (Z : StageTwo) (j : ℕ)

/-- The elements of `P` with trivial permutation part. -/
def base : Subgroup (Z.P j) where
  carrier := {p | p.right = 1}
  one_mem' := rfl
  mul_mem' := fun {p q} (hp : p.right = 1) (hq : q.right = 1) => by
    change p.right * q.right = 1
    rw [hp, hq, one_mul]
  inv_mem' := fun {p} (hp : p.right = 1) => by
    change p.right⁻¹ = 1
    rw [hp, inv_one]

theorem mem_base {p : Z.P j} : p ∈ Z.base j ↔ p.right = 1 := Iff.rfl

theorem base_conj (g : Z.P j) {p : Z.P j} (hp : p ∈ Z.base j) : g * p * g⁻¹ ∈ Z.base j := by
  change g.right * p.right * g.right⁻¹ = 1
  rw [(Z.mem_base j).1 hp, mul_one, mul_inv_cancel]

theorem left_mul_of_base {p : Z.P j} (hp : p ∈ Z.base j) (q : Z.P j) (x : Fin (j + 1)) :
    (p * q).left x = p.left x * q.left x := by
  rw [Wr.mul_left_apply, (Z.mem_base j).1 hp, inv_one, one_smul]

/-- The elements of `P` with trivial permutation part whose coordinate with number `z` is trivial,
if there is such a coordinate. -/
def coord (z : ℕ) : Subgroup (Z.P j) where
  carrier := {p | p ∈ Z.base j ∧ ∀ x : Fin (j + 1), (x : ℕ) = z → p.left x = 1}
  one_mem' := ⟨one_mem _, fun _ _ => rfl⟩
  mul_mem' := fun {p q} hp hq => ⟨mul_mem hp.1 hq.1, fun x hx => by
    rw [Z.left_mul_of_base j hp.1, hp.2 x hx, hq.2 x hx, one_mul]⟩
  inv_mem' := fun {p} hp => ⟨inv_mem hp.1, fun x hx => by
    have h := Z.left_mul_of_base j hp.1 p⁻¹ x
    rw [mul_inv_cancel, hp.2 x hx, one_mul] at h
    exact h.symm⟩

theorem mem_coord {z : ℕ} {p : Z.P j} : p ∈ Z.coord j z ↔
    p ∈ Z.base j ∧ ∀ x : Fin (j + 1), (x : ℕ) = z → p.left x = 1 := Iff.rfl

theorem coord_conj {z : ℕ} {g p : Z.P j} (hg : g ∈ Z.base j) (hp : p ∈ Z.coord j z) :
    g * p * g⁻¹ ∈ Z.coord j z := by
  refine ⟨Z.base_conj j g hp.1, fun x hx => ?_⟩
  rw [Z.left_mul_of_base j (mul_mem hg hp.1), Z.left_mul_of_base j hg, hp.2 x hx, mul_one,
    ← Z.left_mul_of_base j hg, mul_inv_cancel]
  rfl

/-- The old coordinates of `ι(e)` are trivial if and only if the coordinates of the image of `e` in
`P` are. -/
theorem ι_mem_coord {z : ℕ} (hz : z ≤ j) {e : Z.E j} :
    Z.ι j e ∈ (Z.next j).coord (j + 1) z ↔ e.right ∈ Z.coord j z := by
  have h1 : Z.ι j e ∈ (Z.next j).base (j + 1) ↔ e.right ∈ Z.base j := by
    rw [mem_base, mem_base, ι_right]
    refine ⟨fun h => Equiv.ext fun x => Fin.castSucc_injective _ ?_, fun h => by rw [h, map_one]⟩
    rw [← extP_castSucc, h]
    rfl
  rw [mem_coord, mem_coord, h1]
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have h2 := h x.castSucc hx
    rw [ι_castSucc] at h2
    exact Z.ηD_injective j (h2.trans (map_one _).symm)
  · obtain ⟨y, rfl⟩ : ∃ y : Fin (j + 1), y.castSucc = x := ⟨⟨x, by omega⟩, rfl⟩
    rw [ι_castSucc, h y hx]
    exact map_one (Z.ηD j)

theorem ι_inl_mem_coord {z : ℕ} (hz : z ≤ j) (t : Z.Y j → Z.S j) :
    Z.ι j (inl t) ∈ (Z.next j).coord (j + 1) z := (Z.ι_mem_coord j hz).2 (one_mem _)

/-- The new coordinate of `ι(t)` determines `t`. -/
theorem eq_one_of_ι_inl_mem {t : Z.Y j → Z.S j}
    (h : Z.ι j (inl t) ∈ (Z.next j).coord (j + 1) (j + 1)) : t = 1 := by
  have h1 := h.2 (Fin.last (j + 1)) rfl
  rw [ι_last] at h1
  exact inl_injective ((Z.η_injective j (h1.trans (map_one _).symm)).trans (map_one _).symm)

/-- A normal subgroup of `P` that contains a nontrivial element of `D ^ (j + 1)` contains
`D ^ (j + 1)`. -/
theorem base_le {N : Subgroup (Z.P j)} (hN : N.Normal) {p : Z.P j} (hp : p ∈ Z.base j)
    (hpN : p ∈ N) (h1 : p ≠ 1) : Z.base j ≤ N := by
  have hD : ∃ a b : Z.D, a * b ≠ b * a := alt_nonabelian (by have := Z.card; omega)
  have hpl : p = inl p.left := Wr.eq_inl hp
  obtain ⟨x, hx⟩ : ∃ x, p.left x ≠ 1 := by
    by_contra! h
    exact h1 (by rw [hpl, show p.left = 1 from funext h, map_one])
  have h2 : ∀ v : Fin (j + 1) → Z.D, Supp x v → inl v ∈ N := fun v hv =>
    Wr.mem_of_inl_mem hD (fun t n hn => hN.conj_mem n hn _) hx (hpl ▸ hpN) hv
  intro q hq
  rw [Wr.eq_inl hq]
  refine Wr.inl_mem (fun y v hv => ?_) _
  -- a transposition maps the coordinate `y` to the coordinate `x`
  let g : Z.P j := inr (Equiv.swap x y)
  have hg : g.right • y = x := Equiv.swap_apply_right x y
  obtain ⟨w, hw, h3⟩ := Wr.conj_supp g hv
  have h4 := hN.conj_mem _ (h2 w (hg ▸ hw)) g⁻¹
  rw [← h3] at h4
  convert h4 using 1
  group

end StageTwo

/-! ### The subgroups of the commensurator given by the actions on the factors -/

namespace Tower

variable {𝒯 : Tower}

/-- For subgroups `Q_j ≤ P_j`, the elements of `Comm G` that act on the factors of `T_j` like an
element of `Q_j` for all large `j`. -/
def eventually (Q : ∀ j, Subgroup (𝒯.P j)) : Subgroup (Comm 𝒯.G) where
  carrier := {θ | ∃ m, ∀ j ≥ m, ∃ p ∈ Q j, 𝒯.Acts j θ p}
  one_mem' := ⟨0, fun j _ => ⟨1, one_mem _, Acts.one j⟩⟩
  mul_mem' := by
    rintro θ θ' ⟨m, h⟩ ⟨m', h'⟩
    refine ⟨max m m', fun j hj => ?_⟩
    obtain ⟨p, hp, h1⟩ := h j (le_trans (le_max_left _ _) hj)
    obtain ⟨q, hq, h2⟩ := h' j (le_trans (le_max_right _ _) hj)
    exact ⟨p * q, mul_mem hp hq, h1.mul h2⟩
  inv_mem' := by
    rintro θ ⟨m, h⟩
    refine ⟨m, fun j hj => ?_⟩
    obtain ⟨p, hp, h1⟩ := h j hj
    exact ⟨p⁻¹, inv_mem hp, h1.inv⟩

theorem conj_mem_eventually {Q Q' : ∀ j, Subgroup (𝒯.P j)}
    (h : ∀ j, ∀ g ∈ Q j, ∀ p ∈ Q' j, g * p * g⁻¹ ∈ Q' j) {θ x : Comm 𝒯.G}
    (hθ : θ ∈ eventually Q) (hx : x ∈ eventually Q') : θ * x * θ⁻¹ ∈ eventually Q' := by
  obtain ⟨m, hm⟩ := hθ
  obtain ⟨m', hm'⟩ := hx
  refine ⟨max m m', fun j hj => ?_⟩
  obtain ⟨g, hg, h1⟩ := hm j (le_trans (le_max_left _ _) hj)
  obtain ⟨p, hp, h2⟩ := hm' j (le_trans (le_max_right _ _) hj)
  exact ⟨_, h j g hg p hp, (h1.mul h2).mul h1.inv⟩

end Tower

/-! ### Proof of Theorem 2 -/

/-- The profinite group `G = B_0` of Theorem 2. -/
abbrev GTwo : Type := towerTwo.G

/-- The normal subgroup `C_0` of `Comm G`. -/
noncomputable def C₀ : Subgroup (Comm GTwo) := Tower.eventually fun j => (stageTwo j).base j

/-- The normal subgroups `C_{z+1}` of `C_0`. -/
noncomputable def Cz (z : ℕ) : Subgroup (Comm GTwo) := Tower.eventually fun j => (stageTwo j).coord j z

theorem Cz_le (z : ℕ) : Cz z ≤ C₀ := by
  rintro θ ⟨m, h⟩
  refine ⟨m, fun j hj => ?_⟩
  obtain ⟨p, hp, h1⟩ := h j hj
  exact ⟨p, hp.1, h1⟩

theorem C₀_normal : C₀.Normal := by
  refine ⟨fun x hx θ => Tower.conj_mem_eventually (Q := fun _ => ⊤)
    (fun j g _ p hp => (stageTwo j).base_conj j g hp) ?_ hx⟩
  obtain ⟨m, hm⟩ := exists_acts θ
  exact ⟨m, fun j hj => (hm j hj).imp fun p hp => ⟨Subgroup.mem_top p, hp⟩⟩

theorem Cz_conj {z : ℕ} {θ x : Comm GTwo} (hθ : θ ∈ C₀) (hx : x ∈ Cz z) : θ * x * θ⁻¹ ∈ Cz z :=
  Tower.conj_mem_eventually (fun j _ hg _ hp => (stageTwo j).coord_conj j hg hp) hθ hx

/-- Property (B). -/
theorem mem_coord_of_mem_B {m z j : ℕ} (hz : z ≤ m) (hj : m ≤ j) {b : towerTwo.M}
    (hb : b ∈ towerTwo.B m) {a : towerTwo.P j} (h : towerTwo.Val b j a) :
    a ∈ (stageTwo j).coord j z := by
  induction j, hj using Nat.le_induction with
  | base => exact (Tower.Val.unique h hb) ▸ one_mem _
  | succ j hj ih =>
    obtain ⟨a', ha'⟩ := Tower.Val.mono (Tower.mem_B.1 hb) hj
    obtain ⟨e, rfl, he⟩ := ha'.succ
    rw [h.unique he]
    exact ((stageTwo j).ι_mem_coord j (hz.trans hj)).2 (ih ha')

/-- Property (C), in the form that is used: if `b ∈ B_l` and the coordinate of `σ_j(b)` with number
`l + 1` (which is `l + 2` in the written proof) is trivial for some `j > l`, then
`b ∈ B_{l+1}`. -/
theorem mem_B_of_mem_coord {l j : ℕ} (hj : l + 1 ≤ j) {b : towerTwo.M} (hb : b ∈ towerTwo.B l)
    {a : towerTwo.P j} (h : towerTwo.Val b j a) (ha : a ∈ (stageTwo j).coord j (l + 1)) :
    b ∈ towerTwo.B (l + 1) := by
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨t, ht⟩ := Tower.exists_vec hb
    rw [h.unique ht] at ha
    have h1 : t = 1 := (stageTwo l).eq_one_of_ι_inl_mem l ha
    exact ht.eq_of (by rw [h1, map_one, map_one])
  | succ j hj ih =>
    obtain ⟨a', ha'⟩ := Tower.Val.mono (Tower.mem_B.1 hb) ((Nat.le_succ l).trans hj)
    obtain ⟨e, rfl, he⟩ := ha'.succ
    rw [h.unique he] at ha
    exact ih ha' (((stageTwo j).ι_mem_coord j hj).1 ha)

theorem toComm_mem_Cz {z : ℕ} {b : towerTwo.M} (hb : b ∈ towerTwo.B z) :
    towerTwo.toComm b ∈ Cz z := by
  refine ⟨z, fun j hj => ?_⟩
  obtain ⟨a, ha⟩ := Tower.Val.mono (Tower.mem_B.1 hb) hj
  exact ⟨a, mem_coord_of_mem_B le_rfl hj hb ha, ha.acts⟩

theorem isOpen_Cz (z : ℕ) : IsOpen (Cz z : Set (Comm GTwo)) :=
  Tower.isOpen_of_im_le fun _ hb => toComm_mem_Cz hb

theorem isOpen_C₀ : IsOpen (C₀ : Set (Comm GTwo)) := Subgroup.isOpen_mono (Cz_le 0) (isOpen_Cz 0)

/-- An element of `B_m` whose image lies in all groups `C_z` is trivial. -/
theorem eq_one_of_toComm_mem {m : ℕ} {b : towerTwo.M} (hb : b ∈ towerTwo.B m)
    (h : ∀ z, towerTwo.toComm b ∈ Cz z) : b = 1 := by
  refine Tower.eq_one_of_val (m := m) fun l hl => Tower.mem_B.1 ?_
  induction l, hl using Nat.le_induction with
  | base => exact hb
  | succ l _ ih =>
    obtain ⟨m', hm'⟩ := h (l + 1)
    obtain ⟨p, hp, h1⟩ := hm' (max m' (l + 1)) (le_max_left _ _)
    obtain ⟨a, ha⟩ := Tower.Val.mono (Tower.mem_B.1 ih)
      ((Nat.le_succ l).trans (le_max_right m' (l + 1)))
    exact mem_B_of_mem_coord (le_max_right _ _) ih ha (ha.acts.unique h1 ▸ hp)

/-- **Step 1**: the intersection of the groups `C_z` is trivial. -/
theorem eq_one_of_forall_mem_Cz {θ : Comm GTwo} (h : ∀ z, θ ∈ Cz z) : θ = 1 := by
  obtain ⟨m, hm⟩ := Tower.exists_normalizes (fun _ _ => card_P_lt_card_S) θ
  refine Tower.eq_one_of_commute_im (m := m) fun b hb => ?_
  obtain ⟨b', hb', hbb⟩ := Tower.exists_conj (hm m le_rfl) hb
  -- the commutator of `θ` and `b` lies in all groups `C_z`
  have hbC : towerTwo.toComm b ∈ C₀ := Cz_le 0 (toComm_mem_Cz (Tower.B_anti (Nat.zero_le m) hb))
  have h1 : b' * b⁻¹ = 1 := by
    refine eq_one_of_toComm_mem (mul_mem hb' (inv_mem hb)) fun z => ?_
    have h2 := mul_mem (h z) (Cz_conj hbC (inv_mem (h z)))
    convert h2 using 1
    rw [map_mul, map_inv, ← show _ = towerTwo.toComm b' from hbb]
    group
  rw [mul_inv_eq_one.1 h1] at hbb
  exact mul_inv_eq_iff_eq_mul.1 hbb

/-- A normal subgroup of `M` that contains some `B_m` contains `B_0`. -/
theorem B_zero_le {N : Subgroup towerTwo.M} (hN : N.Normal) {m : ℕ} (hm : towerTwo.B m ≤ N) :
    towerTwo.B 0 ≤ N := by
  -- the projection of `N ∩ M_{m+1}` to `P_{m+1}`
  let N' : Subgroup (towerTwo.P (m + 1)) :=
    { carrier := {p | ∃ n ∈ N, towerTwo.Val n (m + 1) p}
      one_mem' := ⟨1, one_mem _, Tower.Val.one _⟩
      mul_mem' := fun ⟨n, hn, h⟩ ⟨n', hn', h'⟩ => ⟨n * n', mul_mem hn hn', h.mul h'⟩
      inv_mem' := fun ⟨n, hn, h⟩ => ⟨n⁻¹, inv_mem hn, h.inv⟩ }
  have hN' : N'.Normal := ⟨fun p ⟨n, hn, h⟩ g => by
    obtain ⟨x, hx⟩ := Tower.val_surjective (m + 1) g
    exact ⟨_, hN.conj_mem n hn x, hx.conj h⟩⟩
  obtain ⟨t, ht⟩ : ∃ t : (stageTwo m).Y m → (stageTwo m).S m, t ≠ 1 := exists_ne 1
  obtain ⟨b, hb, hbt⟩ := Tower.exists_of_vec (𝒯 := towerTwo) m t
  have h1 : (stageTwo (m + 1)).base (m + 1) ≤ N' :=
    (stageTwo (m + 1)).base_le (m + 1) hN'
      ((stageTwo m).ι_inl_mem_coord m (Nat.zero_le m) t).1 ⟨b, hm hb, hbt⟩ fun h =>
        ht (inl_injective (((stageTwo m).ι_injective m (h.trans (map_one _).symm)).trans
          (map_one _).symm))
  intro g hg
  obtain ⟨a, ha⟩ := Tower.Val.mono (Tower.mem_B.1 hg) (Nat.zero_le (m + 1))
  obtain ⟨n, hn, h⟩ := h1 (mem_coord_of_mem_B le_rfl (Nat.zero_le _) hg ha).1
  have h2 := mul_mem hn (hm (Tower.B_anti (Nat.le_succ m) (h.inv_mul_mem ha)))
  rwa [mul_inv_cancel_left] at h2

/-- **Step 2**: `Onc (Comm G)` contains `G`. -/
theorem emb_mem_Onc (g : GTwo) : emb g ∈ Onc (Comm GTwo) := by
  refine Subgroup.mem_sInf.2 fun N hN => ?_
  obtain ⟨m, hm⟩ := Tower.exists_im_le hN.2
  have hn : (N.comap towerTwo.toComm).Normal := hN.1.comap _
  have := B_zero_le hn hm g.2
  rwa [Subgroup.mem_comap, Tower.toComm_coe] at this

/-- **Step 3**: the intersection of the open normal subgroups of `Onc (Comm G)` is trivial. -/
theorem Onc_Onc : Onc (Onc (Comm GTwo)) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext (eq_one_of_forall_mem_Cz ?_)
  intro z
  have h1 : ((Cz z).subgroupOf (Onc (Comm GTwo))).Normal :=
    ⟨fun y hy k => Cz_conj (Onc_le C₀_normal isOpen_C₀ k.2) hy⟩
  exact Onc_le h1 ((isOpen_Cz z).preimage continuous_subtype_val) hx

theorem hereditarilyJustInfinite_GTwo : HereditarilyJustInfinite GTwo :=
  Tower.hereditarilyJustInfinite (towerTwo.isOpen_B 0) (towerTwo.isCompact_B 0)

theorem virtualCenter_GTwo : virtualCenter GTwo = ⊥ :=
  Tower.virtualCenter_sub (towerTwo.isOpen_B 0)

theorem mysteriousType_GTwo : MysteriousType GTwo := by
  refine ⟨virtualCenter_GTwo, fun h => ?_, Onc_Onc⟩
  have : Infinite GTwo := hereditarilyJustInfinite_GTwo.justInfinite.1
  obtain ⟨g, hg⟩ := exists_ne (1 : GTwo)
  have h1 := emb_mem_Onc g
  rw [h, Subgroup.mem_bot] at h1
  exact hg (emb_injective' virtualCenter_GTwo (h1.trans (map_one _).symm))

/-- **Theorem 2**, the positive answer to Question 4 of Barnea, Ershov and Weigel: there is a
hereditarily just infinite profinite group of mysterious type.  It is not virtually procyclic. -/
theorem theorem_two : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : Profin G),
    HereditarilyJustInfinite G ∧ ¬ VirtuallyProcyclic G ∧ MysteriousType G := by
  refine ⟨GTwo, inferInstance, inferInstance, inferInstance, hereditarilyJustInfinite_GTwo, ?_,
    mysteriousType_GTwo⟩
  rw [virtuallyProcyclic_iff hereditarilyJustInfinite_GTwo, not_not]
  exact virtualCenter_GTwo

/-- The version of Question 4 that Reid noted as open: there is a totally disconnected locally
compact group `L` with trivial virtual centre and with a hereditarily just infinite profinite group
`G` as an open subgroup, such that `Onc L ≠ 1` and `Onc (Onc L) = 1`. -/
theorem question_four_envelope : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : Profin G)
    (L : Type) (_ : Group L) (_ : TopologicalSpace L) (_ : IsTopologicalGroup L) (η : G →* L),
    HereditarilyJustInfinite G ∧ IsOpenEmbedding η ∧
    T2Space L ∧ LocallyCompactSpace L ∧ TotallyDisconnectedSpace L ∧
    virtualCenter L = ⊥ ∧ Onc L ≠ ⊥ ∧ Onc (Onc L) = ⊥ :=
  have h := isOpenEmbedding_emb' virtualCenter_GTwo
  ⟨GTwo, inferInstance, inferInstance, inferInstance, Comm GTwo, inferInstance, inferInstance,
    inferInstance, emb, hereditarilyJustInfinite_GTwo, h, t2Space_of_envelope h,
    locallyCompactSpace_of_envelope h, totallyDisconnectedSpace_of_envelope h,
    virtualCenter_comm virtualCenter_GTwo, mysteriousType_GTwo.2.1, Onc_Onc⟩

end JustInfiniteCommensuratorTypes
