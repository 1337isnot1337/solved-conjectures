import Conjectures.JustInfiniteCommensuratorTypes.Basic
import Conjectures.JustInfiniteCommensuratorTypes.Tower

/-!
# Lemmas 1 and 2

* `Tower.exists_B_le_of_normalized`, `Tower.hereditarilyJustInfinite` and
  `Tower.eq_one_of_commute_B` are the three statements of Lemma 1.
* `Tower.topologicallySimple` is Lemma 2.  `Tower.topologicallySimple_sub` is a version for the
  subgroup `𝒯.sub Q hQ` of `M` that is given by simple subgroups `Q_j` of `P_j`.
-/

namespace JustInfiniteCommensuratorTypes

open SemidirectProduct Topology FreeProPPerfectAutomorphisms JustInfiniteDenseNormalSubgroup

namespace Tower

variable {𝒯 : Tower}

theorem nonempty_Y (j : ℕ) : Nonempty (𝒯.Y j) := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨a, ha⟩ := exists_ne (1 : 𝒯.P j)
  exact ha (FaithfulSMul.eq_of_smul_eq_smul (α := 𝒯.Y j) fun y => isEmptyElim y)

theorem exists_moved {j : ℕ} {a : 𝒯.P j} (ha : a ≠ 1) : ∃ y : 𝒯.Y j, a • y ≠ y := by
  by_contra! h
  exact ha (FaithfulSMul.eq_of_smul_eq_smul (α := 𝒯.Y j) fun y => by rw [h y, one_smul])

/-- Every element of `T_j` is the coordinate vector of an element of `B_j`. -/
theorem exists_of_vec (j : ℕ) (u : 𝒯.Y j → 𝒯.S j) :
    ∃ b ∈ 𝒯.B j, 𝒯.Val b (j + 1) (𝒯.ι j (inl u)) := by
  obtain ⟨b, hb⟩ := val_surjective (j + 1) (𝒯.ι j (inl u))
  exact ⟨b, mem_B_of_vec hb, hb⟩

theorem inl_ne_one {j : ℕ} {u : 𝒯.Y j → 𝒯.S j} (hu : u ≠ 1) : 𝒯.ι j (inl u) ≠ 1 := fun h =>
  hu (inl_injective (𝒯.ι_injective j (h.trans (map_one _).symm)))

theorem exists_vec_ne (j : ℕ) : ∃ u : 𝒯.Y j → 𝒯.S j, u ≠ 1 := by
  classical
  obtain ⟨y⟩ := 𝒯.nonempty_Y j
  obtain ⟨s, hs⟩ := exists_ne (1 : 𝒯.S j)
  exact ⟨Pi.mulSingle y s, fun h => hs (by simpa using congrFun h y)⟩

variable (𝒯) in
theorem B_ne_bot (j : ℕ) : 𝒯.B j ≠ ⊥ := by
  intro h
  obtain ⟨u, hu⟩ := 𝒯.exists_vec_ne j
  obtain ⟨b, hb, hb'⟩ := exists_of_vec j u
  rw [h, Subgroup.mem_bot] at hb
  subst hb
  exact inl_ne_one hu (hb'.unique (Val.one _))

/-! ### Lemma 1 -/

variable (𝒯) in
/-- The group `N_j`: the image of `N ∩ M_{j+1}`, as far as it lies in `E_j`. -/
def img (N : Subgroup 𝒯.M) (j : ℕ) : Subgroup (𝒯.E j) where
  carrier := {e | ∃ n ∈ N, 𝒯.Val n (j + 1) (𝒯.ι j e)}
  one_mem' := ⟨1, N.one_mem, (Val.one _).eq_of (map_one _).symm⟩
  mul_mem' := by
    rintro e f ⟨n, hn, h⟩ ⟨n', hn', h'⟩
    exact ⟨n * n', N.mul_mem hn hn', (h.mul h').eq_of (map_mul _ _ _).symm⟩
  inv_mem' := by
    rintro e ⟨n, hn, h⟩
    exact ⟨n⁻¹, N.inv_mem hn, h.inv.eq_of (map_inv _ _).symm⟩

/-- **Lemma 1**, main part: a nontrivial closed subgroup of `M` that is normalized by an open
subgroup contains some `B_m`. -/
theorem exists_B_le_of_normalized {O N : Subgroup 𝒯.M} (hO : IsOpen (O : Set 𝒯.M))
    (hN : IsClosed (N : Set 𝒯.M)) (h1 : N ≠ ⊥) (hn : ∀ o ∈ O, ∀ n ∈ N, o * n * o⁻¹ ∈ N) :
    ∃ m, 𝒯.B m ≤ N := by
  obtain ⟨m₁, hm₁⟩ := exists_B_le hO
  obtain ⟨g, hg, hg1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.1 h1).elim
    fun a ha => (⟨a.1, a.2, fun h => ha (Subtype.ext h)⟩ : ∃ d ∈ N, d ≠ 1)
  -- some projection of `g` is nontrivial
  obtain ⟨m, hm, a, ha, ha1⟩ : ∃ m ≥ m₁, ∃ a, 𝒯.Val g m a ∧ a ≠ 1 := by
    by_contra! h
    obtain ⟨i, a, ha⟩ := exists_val g
    refine hg1 (eq_one_of_val (m := max m₁ i) fun k hk => ?_)
    obtain ⟨b, hb⟩ := ha.mono (le_of_max_le_right hk)
    exact h k (le_of_max_le_left hk) b hb ▸ hb
  have hnorm : ∀ j ≥ m, ∀ t, ∀ e ∈ 𝒯.img N j, inl t * e * (inl t)⁻¹ ∈ 𝒯.img N j := by
    rintro j hj t e ⟨n, hnN, hne⟩
    obtain ⟨b, hb, hb'⟩ := exists_of_vec j t
    exact ⟨b * n * b⁻¹, hn b (hm₁ (B_anti (hm.trans hj) hb)) n hnN,
      (hb'.conj hne).eq_of (by rw [map_mul, map_mul, map_inv])⟩
  -- the step from one factor of `T_j` to all factors of `T_{j+1}`
  have hstep : ∀ j ≥ m, (∃ y, ∀ v, Supp y v → inl v ∈ 𝒯.img N j) →
      ∀ y v, Supp y v → inl v ∈ 𝒯.img N (j + 1) := by
    rintro j hj ⟨y, hy⟩ y' v hv
    obtain ⟨u, hu, huy⟩ := 𝒯.condA j y y'
    obtain ⟨n, hnN, hnu⟩ := hy u hu
    obtain ⟨e, he, hne⟩ := hnu.succ
    exact Wr.mem_of_moved (𝒯.nonabelian _) (hnorm (j + 1) (by omega)) ⟨n, hnN, hne⟩
      (by rwa [he]) hv
  have h0 : ∃ y, ∀ v, Supp y v → inl v ∈ 𝒯.img N m := by
    obtain ⟨y, hy⟩ := exists_moved ha1
    obtain ⟨e, he, hge⟩ := ha.succ
    exact ⟨y, fun v hv => Wr.mem_of_moved (𝒯.nonabelian _) (hnorm m le_rfl) ⟨g, hg, hge⟩
      (by rwa [he]) hv⟩
  have hall : ∀ j ≥ m + 1, ∀ y v, Supp y v → inl v ∈ 𝒯.img N j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hstep m le_rfl h0
    | succ j hj ih =>
      obtain ⟨y⟩ := 𝒯.nonempty_Y j
      exact hstep j (by omega) ⟨y, ih y⟩
  refine ⟨m + 1, fun x hx => mem_of_approx hN fun k => ?_⟩
  induction k with
  | zero => exact ⟨1, N.one_mem, by
      rw [mul_one]; exact B_anti (Nat.zero_le _) ((𝒯.B _).inv_mem hx)⟩
  | succ k ih =>
    obtain ⟨n, hnN, hnk⟩ := ih
    by_cases hk : k + 1 ≤ m + 1
    · exact ⟨1, N.one_mem, by rw [mul_one]; exact B_anti hk ((𝒯.B _).inv_mem hx)⟩
    obtain ⟨u, hu⟩ := exists_vec hnk
    obtain ⟨n', hn', hu'⟩ := Wr.inl_mem (hall k (by omega)) u
    refine ⟨n * n'⁻¹, N.mul_mem hnN (N.inv_mem hn'), ?_⟩
    rw [← mul_assoc]
    exact (hu.mul hu'.inv).eq_of (mul_inv_cancel _)

/-- **Lemma 1**, last part: only the trivial element centralizes some `B_j`. -/
theorem eq_one_of_commute_B {g : 𝒯.M} {j : ℕ} (h : ∀ b ∈ 𝒯.B j, g * b = b * g) : g = 1 := by
  classical
  obtain ⟨i, a₀, ha₀⟩ := exists_val g
  refine eq_one_of_val (m := max i j) fun l hl => ?_
  obtain ⟨a, ha⟩ := ha₀.mono (le_of_max_le_left hl)
  suffices a = 1 from this ▸ ha
  by_contra ha1
  obtain ⟨y, hy⟩ := exists_moved ha1
  obtain ⟨e, rfl, he⟩ := ha.succ
  obtain ⟨s, hs⟩ := exists_ne (1 : 𝒯.S l)
  obtain ⟨b, hb, hb'⟩ := exists_of_vec l (Pi.mulSingle y s)
  have h1 := h b (B_anti (le_of_max_le_right hl) hb)
  have h2 := he.conj hb'
  rw [h1, mul_inv_cancel_right] at h2
  have h3 := 𝒯.ι_injective l (a₁ := inl (Pi.mulSingle y s))
    (a₂ := e * inl (Pi.mulSingle y s) * e⁻¹) (by
      rw [hb'.unique h2, map_mul, map_mul, map_inv])
  obtain ⟨v, hv, h4⟩ := Wr.conj_supp e (supp_mulSingle y s)
  rw [h4] at h3
  have h5 := congrFun (inl_injective h3) y
  rw [hv y hy.symm, Pi.mulSingle_eq_same] at h5
  exact hs h5

variable (𝒯) in
/-- `M` has trivial virtual centre. -/
theorem virtualCenter_M : virtualCenter 𝒯.M = ⊥ :=
  virtualCenter_eq_bot_iff.2 fun g U hU h => by
    obtain ⟨j, hj⟩ := exists_B_le hU
    exact eq_one_of_commute_B fun b hb => h b (hj hb)

/-- The open subgroups of `M` have trivial virtual centre. -/
theorem virtualCenter_sub {K : Subgroup 𝒯.M} (hK : IsOpen (K : Set 𝒯.M)) :
    virtualCenter K = ⊥ :=
  virtualCenter_eq_bot_iff.2 fun g U hU h => by
    obtain ⟨j, hj⟩ := exists_B_le (O := U.map K.subtype) (hK.isOpenMap_subtype_val _ hU)
    refine Subtype.ext (eq_one_of_commute_B (j := j) fun b hb => ?_)
    obtain ⟨u, hu, rfl⟩ := hj hb
    exact congrArg Subtype.val (h u hu)

instance : TotallyDisconnectedSpace 𝒯.M := by
  suffices TotallySeparatedSpace 𝒯.M from inferInstance
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy => ?_
  obtain ⟨m, -, hm⟩ := 𝒯.hasBasis_nhds_one.mem_iff.1
    ((isOpen_compl_singleton (x := x⁻¹ * y)).mem_nhds (by
      simpa [eq_comm, inv_mul_eq_one] using hxy))
  have hV := 𝒯.isOpen_B m
  exact ⟨(x⁻¹ * ·) ⁻¹' (𝒯.B m), ⟨((𝒯.B m).isClosed_of_isOpen hV).preimage (continuous_const_mul _),
    hV.preimage (continuous_const_mul _)⟩, by simp [(𝒯.B m).one_mem], fun h => hm h rfl⟩

theorem profin {K : Subgroup 𝒯.M} (hK : IsCompact (K : Set 𝒯.M)) : Profin K :=
  { toCompactSpace := isCompact_iff_compactSpace.1 hK }

instance (i : ℕ) : Profin (𝒯.B i) := profin (𝒯.isCompact_B i)

instance (i : ℕ) : Profin (𝒯.level i) := profin (𝒯.isCompact_level i)

instance : LocallyCompactSpace 𝒯.M :=
  (𝒯.isCompact_B 0).locallyCompactSpace_of_mem_nhds_of_group (x := 1)
    ((𝒯.isOpen_B 0).mem_nhds (𝒯.B 0).one_mem)

theorem infinite_of_isOpen {K : Subgroup 𝒯.M} (hK : IsOpen (K : Set 𝒯.M)) : Infinite K := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  obtain ⟨m, hm⟩ := exists_B_le (O := (⊥ : Subgroup K).map K.subtype)
    (hK.isOpenMap_subtype_val _ (isOpen_discrete _))
  rw [Subgroup.map_bot] at hm
  exact 𝒯.B_ne_bot m (le_bot_iff.1 hm)

/-- **Lemma 1**, second part: the compact open subgroups of `M` are hereditarily just infinite. -/
theorem hereditarilyJustInfinite {K : Subgroup 𝒯.M} (hK : IsOpen (K : Set 𝒯.M))
    (hKc : IsCompact (K : Set 𝒯.M)) : HereditarilyJustInfinite K := by
  have := infinite_of_isOpen hK
  have := profin hKc
  refine hereditarilyJustInfinite_of fun O N hO hN hN1 _ hON => ?_
  obtain ⟨m, hm⟩ := exists_B_le_of_normalized (O := O.map K.subtype) (N := N.map K.subtype)
    (hK.isOpenMap_subtype_val _ hO) (hKc.isClosed.isClosedMap_subtype_val _ hN)
    (by rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective]) (by
      rintro _ ⟨o, ho, rfl⟩ _ ⟨n, hn, rfl⟩
      exact ⟨o * n * o⁻¹, hON o ho n hn, rfl⟩)
  refine Subgroup.isOpen_mono (H₁ := (𝒯.B m).subgroupOf K) (fun x hx => ?_)
    ((𝒯.isOpen_B m).preimage continuous_subtype_val)
  obtain ⟨y, hy, hyx⟩ := hm hx
  exact (Subtype.ext hyx : y = x) ▸ hy

/-! ### Primes -/

theorem not_isPGroup (p : ℕ) [Fact p.Prime] (j : ℕ) : ¬ IsPGroup p (𝒯.S j) := by
  intro h
  have h1 := h.center_nontrivial
  have h2 : Subgroup.center (𝒯.S j) = ⊤ :=
    (inferInstance : (Subgroup.center (𝒯.S j)).Normal).eq_bot_or_eq_top.resolve_left
      ((Subgroup.nontrivial_iff_ne_bot _).1 h1)
  obtain ⟨a, b, hab⟩ := 𝒯.nonabelian j
  exact hab (Subgroup.mem_center_iff.1 (h2 ▸ Subgroup.mem_top b) a)

/-- For every prime `p` an open subgroup of `M` contains an element whose `p`-power powers stay
outside some neighbourhood of 1. -/
theorem exists_pow_notMem (p : ℕ) [Fact p.Prime] {U : Subgroup 𝒯.M} (hU : IsOpen (U : Set 𝒯.M)) :
    ∃ x ∈ U, ∃ m, ∀ k : ℕ, x ^ p ^ k ∉ 𝒯.B m := by
  classical
  obtain ⟨j, hj⟩ := exists_B_le hU
  obtain ⟨s, hs⟩ : ∃ s : 𝒯.S j, ∀ k : ℕ, s ^ p ^ k ≠ 1 := by
    by_contra! h
    exact not_isPGroup p j h
  obtain ⟨y⟩ := 𝒯.nonempty_Y j
  obtain ⟨b, hb, hb'⟩ := exists_of_vec j (Pi.mulSingle y s)
  have hpow : ∀ n : ℕ, 𝒯.Val (b ^ n) (j + 1) (𝒯.ι j (inl (Pi.mulSingle y s)) ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact Val.one _
    | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hb'
  refine ⟨b, hj hb, j + 1, fun k hk => hs k ?_⟩
  have h1 := (hpow _).unique hk
  rw [← map_pow, ← map_pow] at h1
  by_contra h2
  refine inl_ne_one (fun h3 => h2 ?_) h1
  simpa using congrFun h3 y

/-- The open subgroups of `M` are not virtually pro-`p`. -/
theorem not_virtually_proP {K : Subgroup 𝒯.M} (hK : IsOpen (K : Set 𝒯.M)) (p : ℕ) [Fact p.Prime]
    (U : Subgroup K) (hU : IsOpen (U : Set K)) : ¬ ProP p U := by
  intro h
  obtain ⟨_, ⟨x, hx, rfl⟩, m, hm⟩ := exists_pow_notMem p (U := U.map K.subtype)
    (hK.isOpenMap_subtype_val _ hU)
  obtain ⟨k, hk⟩ := h.exists_pow_mem (N := ((𝒯.B m).subgroupOf K).subgroupOf U)
    (((𝒯.isOpen_B m).preimage continuous_subtype_val).preimage continuous_subtype_val) ⟨x, hx⟩
  exact hm k hk

/-! ### Lemma 2 -/

section Sub

variable (𝒯) in
/-- The subgroup of all `g` in `M` whose projection to `P_j` lies in `Q_j` for some `j` (then for
all larger `j`). -/
def sub (Q : ∀ j, Subgroup (𝒯.P j)) (hQ : ∀ j (e : 𝒯.E j), e.right ∈ Q j → 𝒯.ι j e ∈ Q (j + 1)) :
    Subgroup 𝒯.M :=
  have key : ∀ {g : 𝒯.M} {i : ℕ} {a : 𝒯.P i}, a ∈ Q i → 𝒯.Val g i a → ∀ j ≥ i,
      ∃ b ∈ Q j, 𝒯.Val g j b := by
    intro g i a ha h j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨a, ha, h⟩
    | succ j _ ih =>
      obtain ⟨b, hb, h⟩ := ih
      obtain ⟨e, rfl, he⟩ := h.succ
      exact ⟨_, hQ j e hb, he⟩
  { carrier := {g | ∃ i, ∀ j ≥ i, ∃ a ∈ Q j, 𝒯.Val g j a}
    one_mem' := ⟨0, fun j _ => ⟨1, (Q j).one_mem, Val.one j⟩⟩
    mul_mem' := by
      rintro g h ⟨i, hi⟩ ⟨k, hk⟩
      refine ⟨max i k, fun j hj => ?_⟩
      obtain ⟨a, ha, ha'⟩ := hi j (le_of_max_le_left hj)
      obtain ⟨b, hb, hb'⟩ := hk j (le_of_max_le_right hj)
      exact ⟨a * b, (Q j).mul_mem ha hb, ha'.mul hb'⟩
    inv_mem' := by
      rintro g ⟨i, hi⟩
      refine ⟨i, fun j hj => ?_⟩
      obtain ⟨a, ha, ha'⟩ := hi j hj
      exact ⟨a⁻¹, (Q j).inv_mem ha, ha'.inv⟩ }

variable {Q : ∀ j, Subgroup (𝒯.P j)}
  {hQ : ∀ j (e : 𝒯.E j), e.right ∈ Q j → 𝒯.ι j e ∈ Q (j + 1)}

theorem mem_sub_of_val {g : 𝒯.M} {i : ℕ} {a : 𝒯.P i} (ha : a ∈ Q i) (h : 𝒯.Val g i a) :
    g ∈ 𝒯.sub Q hQ := by
  refine ⟨i, fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact ⟨a, ha, h⟩
  | succ j _ ih =>
    obtain ⟨b, hb, h⟩ := ih
    obtain ⟨e, rfl, he⟩ := h.succ
    exact ⟨_, hQ j e hb, he⟩

theorem B_le_sub (i : ℕ) : 𝒯.B i ≤ 𝒯.sub Q hQ := fun _ hb => mem_sub_of_val (Q i).one_mem hb

theorem isOpen_sub : IsOpen (𝒯.sub Q hQ : Set 𝒯.M) :=
  Subgroup.isOpen_mono (B_le_sub 0) (𝒯.isOpen_B 0)

/-- A nontrivial closed normal subgroup of `𝒯.sub Q` is the whole group, if all `Q_j` are simple. -/
theorem eq_sub_of_normalized (hs : ∀ j, IsSimpleGroup (Q j)) {N : Subgroup 𝒯.M}
    (hN : IsClosed (N : Set 𝒯.M)) (h1 : N ≠ ⊥) (hle : N ≤ 𝒯.sub Q hQ)
    (hn : ∀ g ∈ 𝒯.sub Q hQ, ∀ n ∈ N, g * n * g⁻¹ ∈ N) : N = 𝒯.sub Q hQ := by
  obtain ⟨m, hm⟩ := exists_B_le_of_normalized isOpen_sub hN h1 hn
  refine le_antisymm hle fun g hg => ?_
  obtain ⟨i, hi⟩ := hg
  let k := max i m
  obtain ⟨a, ha, hga⟩ := hi (k + 1) (by omega)
  -- the projection of `N` to `Q_{k+1}`
  let R : Subgroup (Q (k + 1)) :=
    { carrier := {q | ∃ n ∈ N, 𝒯.Val n (k + 1) q}
      one_mem' := ⟨1, N.one_mem, Val.one _⟩
      mul_mem' := by
        rintro a b ⟨n, hn, h⟩ ⟨n', hn', h'⟩
        exact ⟨_, N.mul_mem hn hn', h.mul h'⟩
      inv_mem' := by
        rintro a ⟨n, hn, h⟩
        exact ⟨_, N.inv_mem hn, h.inv⟩ }
  have hR : R.Normal := ⟨by
    rintro a ⟨n, hnN, h⟩ q
    obtain ⟨x, hx⟩ := val_surjective (k + 1) (q : 𝒯.P (k + 1))
    exact ⟨_, hn x (mem_sub_of_val q.2 hx) n hnN, hx.conj h⟩⟩
  have hR1 : R = ⊤ := by
    have := hs (k + 1)
    refine hR.eq_bot_or_eq_top.resolve_left fun hb => ?_
    obtain ⟨u, hu⟩ := 𝒯.exists_vec_ne k
    obtain ⟨b, hb', hbu⟩ := exists_of_vec k u
    have h2 : (⟨𝒯.ι k (inl u), hQ k _ (Q k).one_mem⟩ : Q (k + 1)) ∈ R :=
      ⟨b, hm (B_anti (le_max_right i m) hb'), hbu⟩
    rw [hb, Subgroup.mem_bot] at h2
    exact inl_ne_one hu (congrArg Subtype.val h2)
  obtain ⟨n, hnN, hna⟩ := (hR1 ▸ Subgroup.mem_top (⟨a, ha⟩ : Q (k + 1)) : _ ∈ R)
  have h3 := N.mul_mem hnN (hm (B_anti (by omega) (hna.inv_mul_mem hga)))
  rwa [mul_inv_cancel_left] at h3

/-- **Lemma 2**, for the open subgroup given by simple subgroups `Q_j` of `P_j`. -/
theorem topologicallySimple_sub (hs : ∀ j, IsSimpleGroup (Q j)) :
    TopologicallySimple (𝒯.sub Q hQ) := by
  have ho : IsOpen (𝒯.sub Q hQ : Set 𝒯.M) := isOpen_sub
  have hinf := infinite_of_isOpen ho
  refine ⟨inferInstance, fun N hN hNc => or_iff_not_imp_left.2 fun h1 => ?_⟩
  have h2 := eq_sub_of_normalized (hQ := hQ) hs (N := N.map (𝒯.sub Q hQ).subtype)
    ((Subgroup.isClosed_of_isOpen _ ho).isClosedMap_subtype_val _ hNc)
    (by rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.subtype_injective _)])
    (Subgroup.map_subtype_le _) (by
      rintro g hg _ ⟨n, hn, rfl⟩
      exact ⟨⟨g, hg⟩ * n * ⟨g, hg⟩⁻¹, hN.conj_mem n hn _, rfl⟩)
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, hyx⟩ := h2.ge x.2
  exact (Subtype.ext hyx : y = x) ▸ hy

theorem exists_level_of_isCompact {K : Set 𝒯.M} (hK : IsCompact K) :
    ∃ i, K ⊆ (𝒯.level i : Set 𝒯.M) := by
  refine hK.elim_directed_cover _ (fun i => 𝒯.isOpen_level i) (fun x _ => ?_) fun i j =>
    ⟨max i j, level_mono (le_max_left i j), level_mono (le_max_right i j)⟩
  obtain ⟨i, a, h⟩ := exists_val x
  exact Set.mem_iUnion.2 ⟨i, a, h⟩

theorem not_sub_le_level (hs : ∀ j, IsSimpleGroup (Q j)) (i : ℕ) :
    ¬ 𝒯.sub Q hQ ≤ 𝒯.level i := by
  intro h1
  have h2 := eq_sub_of_normalized (hQ := hQ) hs ((𝒯.B i).isClosed_of_isOpen (𝒯.isOpen_B i))
    (𝒯.B_ne_bot i) (B_le_sub i) fun g hg n hn => B_conj (h1 hg) hn
  have := hs i
  obtain ⟨q, hq⟩ := exists_ne (1 : Q i)
  obtain ⟨x, hx⟩ := val_surjective i (q : 𝒯.P i)
  have h3 : x ∈ 𝒯.B i := h2 ▸ mem_sub_of_val q.2 hx
  exact hq (Subtype.ext (hx.unique h3))

/-- If all `Q_j` are simple, no compact subset of `𝒯.sub Q` generates this group. -/
theorem not_compactlyGenerated_sub (hs : ∀ j, IsSimpleGroup (Q j)) (K : Set (𝒯.sub Q hQ))
    (hK : IsCompact K) : Subgroup.closure K ≠ ⊤ := by
  intro htop
  obtain ⟨i, hi⟩ := exists_level_of_isCompact (hK.image continuous_subtype_val)
  refine not_sub_le_level (hQ := hQ) hs i fun g hg => ?_
  exact (Subgroup.closure_le ((𝒯.level i).subgroupOf (𝒯.sub Q hQ))).2
    (fun x hx => hi ⟨x, hx, rfl⟩) (htop ▸ Subgroup.mem_top (⟨g, hg⟩ : 𝒯.sub Q hQ))

end Sub

theorem sub_top : 𝒯.sub (fun _ => ⊤) (fun _ _ _ => trivial) = ⊤ := eq_top_iff.2 fun g _ => by
  obtain ⟨i, a, h⟩ := exists_val g
  exact mem_sub_of_val (Q := fun _ => ⊤) trivial h

/-- **Lemma 2**: if all groups `P_j` are simple, then `M` is topologically simple. -/
theorem topologicallySimple (hs : ∀ j, IsSimpleGroup (𝒯.P j)) : TopologicallySimple 𝒯.M := by
  have hs' : ∀ j, IsSimpleGroup (⊤ : Subgroup (𝒯.P j)) := fun j =>
    Subgroup.topEquiv.isSimpleGroup
  refine ⟨?_, fun N hN hNc => or_iff_not_imp_left.2 fun h1 => ?_⟩
  · obtain ⟨b, hb, h⟩ := (Subgroup.ne_bot_iff_exists_ne_one.1 (𝒯.B_ne_bot 0)).elim
      fun a ha => (⟨a.1, a.2, fun h => ha (Subtype.ext h)⟩ : ∃ d ∈ 𝒯.B 0, d ≠ 1)
    exact ⟨b, 1, h⟩
  · rw [← sub_top]
    exact eq_sub_of_normalized hs' hNc h1 (sub_top ▸ le_top) fun g _ n hn => hN.conj_mem n hn g

/-- Under the hypothesis of Lemma 2 no compact subset generates `M`. -/
theorem not_compactlyGenerated (hs : ∀ j, IsSimpleGroup (𝒯.P j)) {K : Set 𝒯.M}
    (hK : IsCompact K) : Subgroup.closure K ≠ ⊤ := by
  intro htop
  obtain ⟨i, hi⟩ := exists_level_of_isCompact hK
  refine not_sub_le_level (𝒯 := 𝒯) (Q := fun _ => ⊤) (hQ := fun _ _ _ => trivial)
    (fun j => Subgroup.topEquiv.isSimpleGroup) i ?_
  rw [sub_top, ← htop]
  exact (Subgroup.closure_le _).2 hi

end Tower

end JustInfiniteCommensuratorTypes
