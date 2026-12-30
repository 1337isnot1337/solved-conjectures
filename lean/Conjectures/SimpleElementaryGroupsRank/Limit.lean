import Conjectures.AmenableNonElementaryGroup
import Conjectures.SimpleElementaryGroupsRank.Semidirect
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The simple group as a limit

`Tower` is a sequence of elementary groups `H 0, H 1, …` with open subgroups `L n ≤ N n ≤ H (n + 1)` and
continuous open surjections `π n : L n → H n` with compact kernels such that every nontrivial closed normal
subgroup of `H (n + 1)` contains `N n`.  The group `S n` consists of the sequences `(x m)` for `m ≥ n` with
`π m (x (m + 1)) = x m`; we put `x m = 1` for `m < n`.  Section 4 of the written proof shows that the union
of the groups `S n` is a topologically simple elementary group.
-/

namespace SimpleElementaryGroupsRank

open Set Topology Filter
open AmenableNonElementaryGroup hiding map_mul
open AmenableNonElementaryGroup.Completion (Germs mk_eq_mk eventually_eq)

universe u

/-- An increasing union of t.d.l.c.s.c. groups with open inclusions is a t.d.l.c.s.c. group. -/
theorem exists_open_union {S : Type*} [Group S] {G : ℕ → Type*} [∀ n, Group (G n)]
    [∀ n, TopologicalSpace (G n)] [∀ n, TDLCSC (G n)] (e : ∀ n, G n →* S)
    (he : ∀ n, Function.Injective (e n)) (d : ∀ n, G n →* G (n + 1))
    (hd : ∀ n, IsOpenEmbedding (d n)) (hed : ∀ n x, e (n + 1) (d n x) = e n x)
    (hu : ∀ s, ∃ n x, e n x = s) :
    ∃ _ : TopologicalSpace S, TDLCSC S ∧ ∀ n, IsOpenEmbedding (e n) := by
  obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : univ ∈ 𝓝 (1 : G 0))
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc
  have := TDLCSC.of_isOpen hU
  have hD : ∀ n, ∃ D : U →* G n, IsOpenEmbedding D ∧ ∀ x, e n (D x) = e 0 x := by
    intro n
    induction n with
    | zero => exact ⟨U.subtype, hU.isOpenEmbedding_subtypeVal, fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨D, hD, hD'⟩ := ih
      exact ⟨(d n).comp D, (hd n).comp hD, fun x => (hed n (D x)).trans (hD' x)⟩
  choose D hD hD' using hD
  let κ : U →* S := (e 0).comp U.subtype
  choose A hA hAd using fun n => TopologicalSpace.exists_countable_dense (G n)
  have hconj : ∀ n x, ConjNear κ (e n x) := by
    intro n x W hW
    have h1 : D n '' W ∈ 𝓝 (1 : G n) := by
      have := (hD n).isOpenMap.image_mem_nhds hW
      rwa [map_one] at this
    have h2 : Continuous fun y : U => x * D n y * x⁻¹ :=
      (continuous_const.mul (hD n).continuous).mul continuous_const
    have h3 := (h2.tendsto' 1 1 (by simp)).eventually h1
    filter_upwards [h3] with y ⟨w, hw, hwy⟩
    refine ⟨w, hw, ?_⟩
    change e 0 w = _ * e 0 y * _
    rw [← hD' n, ← hD' n, hwy, map_mul, map_mul, map_inv]
  obtain ⟨τ, h1, h2⟩ := exists_glue κ ((he 0).comp Subtype.val_injective)
    (C := ⋃ n, e n '' A n) (countable_iUnion fun n => (hA n).image _) (by
      refine eq_top_iff.2 fun s _ => ?_
      obtain ⟨n, x, rfl⟩ := hu s
      have h3 : (fun y => y⁻¹ * x) ⁻¹' range (D n) ∈ 𝓝 x :=
        ((hD n).isOpen_range.preimage (by fun_prop)).mem_nhds ⟨1, by simp⟩
      obtain ⟨a, ⟨y, hy⟩, ha⟩ := mem_closure_iff_nhds.1 (hAd n x) _ h3
      have h4 : e n x = e n a * κ y := by
        change _ = _ * e 0 y
        rw [← hD' n, ← map_mul, hy, mul_inv_cancel_left]
      rw [h4]
      exact mul_mem (Subgroup.subset_closure (.inr (mem_iUnion.2 ⟨n, a, ha, rfl⟩)))
        (Subgroup.subset_closure (.inl ⟨y, rfl⟩)))
    (by
      rintro s hs
      obtain ⟨n, a, -, rfl⟩ := mem_iUnion.1 hs
      exact ⟨hconj n a, by rw [← map_inv]; exact hconj n _⟩)
  refine ⟨τ, h1, fun n => isOpenEmbedding_of_comp (e n) (he n) (D n) (hD n) ?_⟩
  convert h2
  ext x
  exact hD' n x

/-- A continuous open surjection with compact kernel is proper. -/
theorem isCompact_preimage_of_ker {G Q : Type*} [Group G] [TopologicalSpace G] [TDLC G] [Group Q]
    [TopologicalSpace Q] [T2Space Q] (q : G →* Q) (hq : IsOpenQuotientMap q)
    (hk : IsCompact (q.ker : Set G)) {X : Set Q} (hX : IsCompact X) : IsCompact (q ⁻¹' X) := by
  obtain ⟨V, hV, hVc, -⟩ := exists_compactOpen (Filter.univ_mem : univ ∈ 𝓝 (1 : G))
  obtain ⟨F, hF⟩ := hX.elim_finite_subcover (fun g : G => q '' ((fun x => g⁻¹ * x) ⁻¹' V))
    (fun g => hq.isOpenMap _ (hV.preimage (by fun_prop))) fun x _ => by
      obtain ⟨g, rfl⟩ := hq.surjective x
      exact mem_iUnion.2 ⟨g, g, by simp [V.one_mem], rfl⟩
  have h1 : IsCompact (⋃ g ∈ F, (fun x => g⁻¹ * x) ⁻¹' (V : Set G)) :=
    F.isCompact_biUnion fun g _ => (Homeomorph.mulLeft g⁻¹).isCompact_preimage.2 hVc
  refine ((h1.prod hk).image continuous_mul).of_isClosed_subset
    (hX.isClosed.preimage hq.continuous) fun x hx => ?_
  obtain ⟨g, hg, y, hy, hyx⟩ : ∃ g ∈ F, ∃ y, g⁻¹ * y ∈ V ∧ q y = q x := by
    simpa using hF hx
  refine ⟨(y, y⁻¹ * x), ⟨mem_iUnion₂.2 ⟨g, hg, hy⟩, ?_⟩, by simp⟩
  change q (y⁻¹ * x) = 1
  rw [map_mul, map_inv, hyx, inv_mul_cancel]

/-- The input of the limit construction. -/
structure Tower where
  H : ℕ → Type u
  [group : ∀ n, Group (H n)]
  [top : ∀ n, TopologicalSpace (H n)]
  elementary : ∀ n, Elementary (H n)
  nontrivial : Nontrivial (H 0)
  L : ∀ n, Subgroup (H (n + 1))
  isOpen_L : ∀ n, IsOpen (L n : Set (H (n + 1)))
  p : ∀ n, L n →* H n
  hp : ∀ n, IsOpenQuotientMap (p n)
  isCompact_ker : ∀ n, IsCompact ((p n).ker : Set (L n))
  N : ∀ n, Subgroup (H (n + 1))
  L_le : ∀ n, L n ≤ N n
  N_le : ∀ n (R : Subgroup (H (n + 1))), R.Normal → IsClosed (R : Set (H (n + 1))) → R ≠ ⊥ → N n ≤ R

namespace Tower

attribute [instance] Tower.group Tower.top

variable (T : Tower.{u})

instance (n : ℕ) : TDLCSC (T.H n) := (T.elementary n).tdlcsc

/-- The relation `x (m + 1) ∈ L m` and `π m (x (m + 1)) = x m`. -/
def Rel (m : ℕ) (a : T.H (m + 1)) (b : T.H m) : Prop := ∃ h : a ∈ T.L m, T.p m ⟨a, h⟩ = b

/-- The group `S n`. -/
def S (n : ℕ) : Subgroup (∀ m, T.H m) where
  carrier := {x | (∀ m < n, x m = 1) ∧ ∀ m ≥ n, T.Rel m (x (m + 1)) (x m)}
  one_mem' := ⟨fun _ _ => rfl, fun m _ => ⟨one_mem _, map_one (T.p m)⟩⟩
  mul_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun m hm => by rw [Pi.mul_apply, h1 m hm, h3 m hm, one_mul], fun m hm => ?_⟩
    obtain ⟨a, ha⟩ := h2 m hm
    obtain ⟨b, hb⟩ := h4 m hm
    exact ⟨mul_mem a b, (map_mul (T.p m) ⟨_, a⟩ ⟨_, b⟩).trans (congrArg₂ (· * ·) ha hb)⟩
  inv_mem' := by
    rintro x ⟨h1, h2⟩
    refine ⟨fun m hm => by rw [Pi.inv_apply, h1 m hm, inv_one], fun m hm => ?_⟩
    obtain ⟨a, ha⟩ := h2 m hm
    exact ⟨inv_mem a, (map_inv (T.p m) ⟨_, a⟩).trans (congrArg (·⁻¹) ha)⟩

variable {T}

theorem Rel.eq {m : ℕ} {a : T.H (m + 1)} {b b' : T.H m} (h : T.Rel m a b) (h' : T.Rel m a b') :
    b = b' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

theorem rel_one (m : ℕ) : T.Rel m 1 1 := ⟨one_mem _, map_one (T.p m)⟩

/-- The coordinates above determine those below. -/
theorem eq_below {n : ℕ} {x y : ∀ m, T.H m} (hx : x ∈ T.S n) (hy : y ∈ T.S n) {k : ℕ}
    (h : x k = y k) : ∀ m ≤ k, x m = y m := by
  induction k with
  | zero => intro m hm; obtain rfl := Nat.le_zero.1 hm; exact h
  | succ k ih =>
    intro m hm
    rcases Nat.lt_or_ge k n with hk | hk
    · rcases Nat.le_succ_iff.1 hm with hm | rfl
      · rw [hx.1 m (hm.trans_lt hk), hy.1 m (hm.trans_lt hk)]
      · exact h
    · rcases Nat.le_succ_iff.1 hm with hm | rfl
      · exact ih ((hx.2 k hk).eq (h ▸ hy.2 k hk)) m hm
      · exact h

variable (T)

/-- The projection `ρ n : S n → H n`. -/
def rho (n : ℕ) : T.S n →* T.H n := (Pi.evalMonoidHom T.H n).comp (T.S n).subtype

theorem continuous_coord (n m : ℕ) : Continuous fun x : T.S n => x.1 m :=
  (continuous_apply m).comp continuous_subtype_val

instance (n : ℕ) : TDLCSC (T.L n) := .of_isOpen (T.isOpen_L n)

theorem isClosed_rel (m : ℕ) : IsClosed {q : T.H (m + 1) × T.H m | T.Rel m q.1 q.2} := by
  have h1 : IsClosed {q : T.L m × T.H m | T.p m q.1 = q.2} :=
    isClosed_eq ((T.hp m).continuous.comp continuous_fst) continuous_snd
  have h2 : IsClosedEmbedding (Prod.map ((↑) : T.L m → T.H (m + 1)) (id : T.H m → T.H m)) :=
    ((T.L m).isClosed_of_isOpen (T.isOpen_L m)).isClosedEmbedding_subtypeVal.prodMap .id
  convert h2.isClosedMap _ h1
  ext ⟨a, b⟩
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨(⟨a, h⟩, b), h', rfl⟩
  · rintro ⟨⟨a', b'⟩, h', h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨a'.2, h'⟩

theorem isClosed_S (n : ℕ) : IsClosed (T.S n : Set (∀ m, T.H m)) := by
  have : (T.S n : Set (∀ m, T.H m)) = (⋂ m, ⋂ _ : m < n, {x | x m = 1}) ∩
      ⋂ m, ⋂ _ : m ≥ n, {x | T.Rel m (x (m + 1)) (x m)} := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rfl
  rw [this]
  refine .inter (isClosed_iInter fun m => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply m) continuous_const) ?_
  exact isClosed_iInter fun m => isClosed_iInter fun _ =>
    (T.isClosed_rel m).preimage ((continuous_apply (m + 1)).prodMk (continuous_apply m))

/-- `ρ n` is proper. -/
theorem isCompact_preimage_rho (n : ℕ) {X : Set (T.H n)} (hX : IsCompact X) :
    IsCompact (T.rho n ⁻¹' X) := by
  have h1 : ∀ m, ∃ K : Set (T.H m), IsCompact K ∧ ∀ x ∈ T.S n, x n ∈ X → x m ∈ K := by
    intro m
    rcases Nat.lt_or_ge m n with hm | hm
    · exact ⟨{1}, isCompact_singleton, fun x hx _ => hx.1 m hm⟩
    induction m, hm using Nat.le_induction with
    | base => exact ⟨X, hX, fun _ _ h => h⟩
    | succ m hm ih =>
      obtain ⟨K, hK, h⟩ := ih
      refine ⟨_, (isCompact_preimage_of_ker (T.p m) (T.hp m) (T.isCompact_ker m) hK).image
        continuous_subtype_val, fun x hx hxX => ?_⟩
      obtain ⟨h3, h4⟩ := hx.2 m hm
      exact ⟨⟨_, h3⟩, by rw [mem_preimage, h4]; exact h x hx hxX, rfl⟩
  choose K hK hK' using h1
  rw [IsInducing.subtypeVal.isCompact_iff]
  refine (isCompact_univ_pi hK).of_isClosed_subset ((T.isClosed_S n).isClosedEmbedding_subtypeVal
    |>.isClosedMap _ (hX.isClosed.preimage (T.continuous_coord n n))) ?_
  rintro _ ⟨x, hx, rfl⟩ m -
  exact hK' m x.1 x.2 hx

instance (n : ℕ) : TDLCSC (T.S n) := by
  obtain ⟨V, hV, hVc, -⟩ := exists_compactOpen (Filter.univ_mem : univ ∈ 𝓝 (1 : T.H n))
  have : LocallyCompactSpace (T.S n) :=
    (T.isCompact_preimage_rho n hVc).locallyCompactSpace_of_mem_nhds_of_group (x := 1)
      ((hV.preimage (T.continuous_coord n n)).mem_nhds V.one_mem)
  have : ∀ m, SecondCountableTopology (T.H m) := fun _ => inferInstance
  have : SecondCountableTopology (T.S n) := IsEmbedding.subtypeVal.secondCountableTopology
  exact { toTDLC := { } }

theorem isClosedMap_rho (n : ℕ) : IsClosedMap (T.rho n) :=
  (isProperMap_iff_isCompact_preimage.2 ⟨T.continuous_coord n n,
    fun _ hK => T.isCompact_preimage_rho n hK⟩).isClosedMap

theorem rho_surjective (n : ℕ) : Function.Surjective (T.rho n) := by
  classical
  intro a
  choose σ hσ using fun m => (T.hp m).surjective
  let y : ∀ m, T.H m := fun m => if h : n ≤ m then
    Nat.leRec (motive := fun m _ => T.H m) a (fun k _ b => (σ k b : T.H (k + 1))) h else 1
  have h1 : ∀ m < n, y m = 1 := fun m hm => dite_eq_right (not_le.2 hm)
  have h2 : y n = a := (dite_eq_left le_rfl).trans (Nat.leRec_self ..)
  have h3 : ∀ m ≥ n, y (m + 1) = σ m (y m) := fun m hm => by
    have h4 : y m = Nat.leRec (motive := fun m _ => T.H m) a
      (fun k _ b => (σ k b : T.H (k + 1))) hm := dite_eq_left hm
    rw [h4]
    exact (dite_eq_left (Nat.le_succ_of_le hm)).trans (Nat.leRec_succ ..)
  refine ⟨⟨y, h1, fun m hm => ?_⟩, h2⟩
  rw [h3 m hm]
  exact ⟨(σ m (y m)).2, hσ m (y m)⟩

theorem isOpenQuotientMap_rho (n : ℕ) : IsOpenQuotientMap (T.rho n) :=
  ⟨T.rho_surjective n, T.continuous_coord n n,
    MonoidHom.isOpenMap_of_sigmaCompact _ (T.rho_surjective n) (T.continuous_coord n n)⟩

theorem elementary_S (n : ℕ) : Elementary (T.S n) := by
  have : CompactSpace (T.rho n).ker :=
    isCompact_iff_compactSpace.1 (T.isCompact_preimage_rho n isCompact_singleton)
  have : TDLC (T.rho n).ker :=
    .of_isClosed (isClosed_singleton.preimage (T.continuous_coord n n))
  exact (Ranked.of_ker (T.rho n) (T.continuous_coord n n) (T.elementary n).ranked
    ranked_of_compact).elementary

/-! ### The union of the groups `S n` -/

theorem update_mem (n : ℕ) {x : ∀ m, T.H m} (hx : x ∈ T.S n) : Function.update x n 1 ∈ T.S (n + 1) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · by_cases h : m = n
    · subst h; exact Function.update_self ..
    · rw [Function.update_of_ne h, hx.1 m (by omega)]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hx.2 m (by omega)

/-- The inclusion `S n → S (n + 1)` that omits `x n`. -/
def incl (n : ℕ) : T.S n →* T.S (n + 1) where
  toFun x := ⟨Function.update x.1 n 1, T.update_mem n x.2⟩
  map_one' := Subtype.ext (Function.update_eq_self n (1 : ∀ m, T.H m))
  map_mul' x y := by
    refine Subtype.ext (funext fun m => ?_)
    change Function.update (x.1 * y.1) n 1 m = Function.update x.1 n 1 m * Function.update y.1 n 1 m
    by_cases h : m = n
    · subst h; simp
    · simp [Function.update_of_ne h]

theorem incl_apply {n m : ℕ} (h : m ≠ n) (x : T.S n) : (T.incl n x).1 m = x.1 m :=
  Function.update_of_ne h ..

theorem incl_injective (n : ℕ) : Function.Injective (T.incl n) := by
  intro x y h
  have h1 : ∀ m ≠ n, x.1 m = y.1 m := fun m hm => by
    rw [← T.incl_apply hm, h, T.incl_apply hm]
  refine Subtype.ext (funext fun m => ?_)
  by_cases hm : m = n
  · subst hm
    exact eq_below x.2 y.2 (h1 (m + 1) (by omega)) m (by omega)
  · exact h1 m hm

/-- The image of `S n` in `S (n + 1)` is the preimage of `L n`. -/
theorem range_incl (n : ℕ) : (T.incl n).range = (T.L n).comap (T.rho (n + 1)) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change (T.incl n y).1 (n + 1) ∈ T.L n
    rw [T.incl_apply (by omega)]
    exact (y.2.2 n le_rfl).1
  · intro hx
    have hx : x.1 (n + 1) ∈ T.L n := hx
    refine ⟨⟨Function.update x.1 n (T.p n ⟨_, hx⟩), fun m hm => ?_, fun m hm => ?_⟩, ?_⟩
    · rw [Function.update_of_ne hm.ne, x.2.1 m (by omega)]
    · by_cases h : m = n
      · subst h
        rw [Function.update_of_ne (by omega), Function.update_self]
        exact ⟨hx, rfl⟩
      · rw [Function.update_of_ne h, Function.update_of_ne (by omega)]
        exact x.2.2 m (by omega)
    · refine Subtype.ext (funext fun m => ?_)
      by_cases h : m = n
      · subst h
        exact (Function.update_self ..).trans (x.2.1 m (by omega)).symm
      · rw [T.incl_apply h]
        exact Function.update_of_ne h ..

theorem isOpenEmbedding_incl (n : ℕ) : IsOpenEmbedding (T.incl n) := by
  have hc : Continuous (T.incl n) := by
    refine (continuous_pi fun m => ?_).subtype_mk _
    by_cases h : m = n
    · subst h
      simp only [Function.update_self]
      exact continuous_const
    · simp only [Function.update_of_ne h]
      exact T.continuous_coord n m
  have ho : IsOpen ((T.incl n).range : Set (T.S (n + 1))) := by
    rw [T.range_incl]
    exact (T.isOpen_L n).preimage (T.continuous_coord (n + 1) (n + 1))
  have := TDLCSC.of_isOpen ho
  refine .of_continuous_injective_isOpenMap hc (T.incl_injective n) ?_
  have h1 : IsOpenMap (T.incl n).rangeRestrict := MonoidHom.isOpenMap_of_sigmaCompact _
    (T.incl n).rangeRestrict_surjective (hc.subtype_mk _)
  exact ho.isOpenMap_subtype_val.comp h1

/-- The homomorphism from `S n` to the group of germs of sequences. -/
def germ (n : ℕ) : T.S n →* Germs T.H := (QuotientGroup.mk' _).comp (T.S n).subtype

theorem germ_incl (n : ℕ) (x : T.S n) : T.germ (n + 1) (T.incl n x) = T.germ n x := by
  refine mk_eq_mk ?_
  filter_upwards [eventually_gt_atTop n] with m hm
  exact T.incl_apply hm.ne' x

theorem germ_injective (n : ℕ) : Function.Injective (T.germ n) := by
  intro x y h
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_eq h)
  refine Subtype.ext (funext fun m => ?_)
  exact eq_below x.2 y.2 (hM (max m M) (le_max_right _ _)) m (le_max_left _ _)

theorem range_germ_mono : Monotone fun n => (T.germ n).range :=
  monotone_nat_of_le_succ fun n => by
    rintro _ ⟨x, rfl⟩
    exact ⟨T.incl n x, T.germ_incl n x⟩

/-- The union `S` of the groups `S n`. -/
def Lim : Subgroup (Germs T.H) := ⨆ n, (T.germ n).range

theorem mem_lim {s : Germs T.H} : s ∈ T.Lim ↔ ∃ n x, T.germ n x = s :=
  Subgroup.mem_iSup_of_directed T.range_germ_mono.directed_le

/-- The inclusion `S n → S`. -/
def emb (n : ℕ) : T.S n →* T.Lim := (T.germ n).codRestrict _ fun x => T.mem_lim.2 ⟨n, x, rfl⟩

theorem emb_incl (n : ℕ) (x : T.S n) : T.emb (n + 1) (T.incl n x) = T.emb n x :=
  Subtype.ext (T.germ_incl n x)

theorem emb_injective (n : ℕ) : Function.Injective (T.emb n) := fun _ _ h =>
  T.germ_injective n (congrArg Subtype.val h)

theorem emb_surjective (s : T.Lim) : ∃ n x, T.emb n x = s := by
  obtain ⟨n, x, h⟩ := T.mem_lim.1 s.2
  exact ⟨n, x, Subtype.ext h⟩

theorem exists_emb_eq {n : ℕ} (x : T.S n) {k : ℕ} (hk : n ≤ k) :
    ∃ y : T.S k, T.emb k y = T.emb n x ∧ ∀ m ≥ k, y.1 m = x.1 m := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨x, rfl, fun _ _ => rfl⟩
  | succ k _ ih =>
    obtain ⟨y, h1, h2⟩ := ih
    exact ⟨T.incl k y, by rw [T.emb_incl, h1], fun m hm => by
      rw [T.incl_apply (by omega), h2 m (by omega)]⟩

/-- An element of `S n` with `x n = 1` lies in `S 0`. -/
theorem exists_emb_zero {n : ℕ} (x : T.S n) (hx : x.1 n = 1) :
    ∃ y : T.S 0, T.emb 0 y = T.emb n x ∧ ∀ m ≤ n, y.1 m = 1 := by
  have h1 : ∀ m ≤ n, x.1 m = 1 := fun m hm => by
    rcases hm.lt_or_eq with h | rfl
    exacts [x.2.1 m h, hx]
  refine ⟨⟨x.1, fun m hm => absurd hm (by omega), fun m _ => ?_⟩, rfl, h1⟩
  rcases Nat.lt_or_ge m n with hm | hm
  · rw [h1 m hm.le, h1 (m + 1) hm]; exact rel_one m
  · exact x.2.2 m hm

/-- The group `S` is a topologically simple elementary group, and it has an open subgroup with a continuous
open surjection to `H 0`. -/
theorem exists_simple : ∃ (S : Type u) (_ : Group S) (_ : TopologicalSpace S) (K : Subgroup S)
    (q : K →* T.H 0), Elementary S ∧ TopologicallySimple S ∧ IsOpen (K : Set S) ∧
      IsOpenQuotientMap q := by
  obtain ⟨τ, h1, he⟩ := exists_open_union T.emb T.emb_injective T.incl T.isOpenEmbedding_incl
    T.emb_incl T.emb_surjective
  have hinv : ∀ n, ∃ g : (T.emb n).range →* T.S n, Continuous g ∧ ∀ x, T.emb n (g x) = x := fun n =>
    exists_lift (T.emb n) (he n).isInducing (T.emb_injective n) (T.emb n).range.subtype
      continuous_subtype_val fun x => x.2
  have ho : ∀ n, IsOpen ((T.emb n).range : Set T.Lim) := fun n => (he n).isOpen_range
  have hmono : Monotone fun n => (T.emb n).range := monotone_nat_of_le_succ fun n => by
    rintro _ ⟨x, rfl⟩
    exact ⟨T.incl n x, T.emb_incl n x⟩
  have hS : Elementary T.Lim := by
    refine (Ranked.of_directed (fun n => (T.emb n).range) ho hmono.directed_le
      T.emb_surjective fun n => ?_).elementary
    obtain ⟨g, hg, hg'⟩ := hinv n
    exact (T.elementary_S n).ranked.of_injective g hg fun x y h =>
      Subtype.ext ((hg' x).symm.trans ((congrArg _ h).trans (hg' y)))
  have hnt : Nontrivial T.Lim := by
    have := T.nontrivial
    have := (T.rho_surjective 0).nontrivial
    exact (T.emb_injective 0).nontrivial
  obtain ⟨g, hg, hg'⟩ := hinv 0
  have hgs : Function.Surjective g := fun x =>
    ⟨⟨T.emb 0 x, x, rfl⟩, T.emb_injective 0 (hg' _)⟩
  have := TDLCSC.of_isOpen (ho 0)
  refine ⟨T.Lim, _, τ, (T.emb 0).range, (T.rho 0).comp g, hS, ⟨hnt, fun R hRn hR => ?_⟩, ho 0,
    (T.rho_surjective 0).comp hgs, (T.continuous_coord 0 0).comp hg,
    MonoidHom.isOpenMap_of_sigmaCompact _ ((T.rho_surjective 0).comp hgs)
      ((T.continuous_coord 0 0).comp hg)⟩
  refine or_iff_not_imp_left.2 fun hR1 => eq_top_iff.2 fun x _ => ?_
  -- a nontrivial element of `R`
  obtain ⟨⟨t, ht⟩, ht1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hR1
  have ht1 : t ≠ 1 := fun h => ht1 (Subtype.ext h)
  obtain ⟨n₁, t', ht'⟩ := T.emb_surjective t
  obtain ⟨m₀, hm₀⟩ : ∃ m, t'.1 m ≠ 1 := by
    by_contra hc
    push Not at hc
    refine ht1 ?_
    rw [← ht', show t' = 1 from Subtype.ext (funext hc), map_one]
  have hm₁ : ∀ m ≥ m₀, t'.1 m ≠ 1 := fun m hm h =>
    hm₀ (eq_below t'.2 (T.S n₁).one_mem (y := 1) h m₀ hm)
  obtain ⟨n₂, x', hx'⟩ := T.emb_surjective x
  -- the step `S n ⊆ (R ∩ S (n + 1)) C (n + 1)`
  have key : ∀ n ≥ max m₀ (max n₁ n₂), ∃ c : T.S (n + 1), c.1 (n + 1) = 1 ∧
      x * (T.emb (n + 1) c)⁻¹ ∈ R := by
    intro n hn
    simp only [ge_iff_le, max_le_iff] at hn
    let P : Subgroup (T.H (n + 1)) := (R.comap (T.emb (n + 1))).map (T.rho (n + 1))
    have hP : IsClosed (P : Set (T.H (n + 1))) :=
      T.isClosedMap_rho (n + 1) _ (hR.preimage (he (n + 1)).continuous)
    have hPn : P.Normal := (hRn.comap _).map _ (T.rho_surjective (n + 1))
    have hP1 : P ≠ ⊥ := by
      intro h
      obtain ⟨y, h2, h3⟩ := T.exists_emb_eq t' (k := n + 1) (by omega)
      have h4 : T.rho (n + 1) y ∈ P := ⟨y, by
        change T.emb (n + 1) y ∈ R
        rw [h2, ht']; exact ht, rfl⟩
      rw [h, Subgroup.mem_bot] at h4
      exact hm₁ (n + 1) (by omega) ((h3 _ le_rfl).symm.trans h4)
    obtain ⟨y, h2, -⟩ := T.exists_emb_eq x' (k := n) (by omega)
    have h3 : T.rho (n + 1) (T.incl n y) ∈ T.L n := by
      have : T.incl n y ∈ (T.incl n).range := ⟨y, rfl⟩
      rwa [T.range_incl] at this
    obtain ⟨r, hr, hr'⟩ := T.N_le n P hPn hP hP1 (T.L_le n h3)
    refine ⟨r⁻¹ * T.incl n y, ?_, ?_⟩
    · change T.rho (n + 1) (r⁻¹ * T.incl n y) = 1
      rw [map_mul, map_inv, hr', inv_mul_cancel]
    · rw [map_mul, T.emb_incl, h2, hx', mul_inv_rev, map_inv, inv_inv, mul_inv_cancel_left]
      exact hr
  rw [← SetLike.mem_coe, ← hR.closure_eq, mem_closure_iff_nhds]
  intro W hW
  have hW1 : (fun c => x * c⁻¹) ⁻¹' W ∈ 𝓝 (1 : T.Lim) :=
    (by fun_prop : ContinuousAt (fun c : T.Lim => x * c⁻¹) 1).preimage_mem_nhds (by simpa using hW)
  have hW2 : T.emb 0 ⁻¹' ((fun c => x * c⁻¹) ⁻¹' W) ∈ 𝓝 (1 : T.S 0) :=
    (he 0).continuous.continuousAt.preimage_mem_nhds (by rwa [map_one])
  rw [nhds_subtype_eq_comap, mem_comap] at hW2
  obtain ⟨V, hV, hVW⟩ := hW2
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI, V', hV', hVI⟩ := hV
  obtain ⟨M, hM⟩ := hI.bddAbove
  obtain ⟨c, hc, hcR⟩ := key (max M (max m₀ (max n₁ n₂))) (le_max_right _ _)
  obtain ⟨y, hy, hy'⟩ := T.exists_emb_zero c hc
  refine ⟨_, ?_, hcR⟩
  rw [← hy]
  refine hVW (hVI fun m hm => ?_)
  have : m ≤ max M (max m₀ (max n₁ n₂)) + 1 :=
    ((hM hm).trans (le_max_left M (max m₀ (max n₁ n₂)))).trans (Nat.le_succ _)
  rw [hy' m this]
  exact mem_of_mem_nhds (hV' m)

end Tower

end SimpleElementaryGroupsRank
