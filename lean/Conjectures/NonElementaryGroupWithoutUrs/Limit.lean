import Conjectures.NonElementaryGroupWithoutUrs.Chabauty
import Conjectures.SimpleElementaryGroupsRank.Limit

/-!
# The limit of a sequence of groups

`Tower` is a sequence of t.d.l.c.s.c. groups `H 0, H 1, …` with open subgroups `L n ≤ H (n + 1)` and continuous
open surjections `p n : L n → H n` with compact kernels.  The group `S n` consists of the sequences `(x m)` for
`m ≥ n` with `p m (x (m + 1)) = x m`; we put `x m = 1` for `m < n`.  This is the construction of
`SimpleElementaryGroupsRank.Tower`, but the groups `H n` need not be elementary here.  The union of the groups
`S n` is a t.d.l.c.s.c. group.  If the conclusion of Proposition 3 holds for the groups `H (n + 1)` with
`n ≥ 1`, then the union has no uniformly recurrent subgroups other than the two trivial ones.
-/

namespace NonElementaryGroupWithoutUrs

open Set Topology Filter
open SimpleElementaryGroupsRank (exists_open_union isCompact_preimage_of_ker)
open AmenableNonElementaryGroup hiding map_mul
open AmenableNonElementaryGroup.Completion (Germs mk_eq_mk eventually_eq)

universe u

/-- The input of the limit construction. -/
structure Tower where
  H : ℕ → Type u
  [group : ∀ n, Group (H n)]
  [top : ∀ n, TopologicalSpace (H n)]
  [tdlcsc : ∀ n, TDLCSC (H n)]
  L : ∀ n, Subgroup (H (n + 1))
  isOpen_L : ∀ n, IsOpen (L n : Set (H (n + 1)))
  p : ∀ n, L n →* H n
  hp : ∀ n, IsOpenQuotientMap (p n)
  isCompact_ker : ∀ n, IsCompact ((p n).ker : Set (L n))

namespace Tower

attribute [instance] Tower.group Tower.top Tower.tdlcsc

variable (T : Tower.{u})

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

end Tower

/-- What the proof of the Theorem uses about the group `S`. -/
structure IsLimit (T : Tower.{u}) {S : Type u} [Group S] [TopologicalSpace S]
    (e : ∀ n, T.S n →* S) : Prop where
  isOpenEmbedding : ∀ n, IsOpenEmbedding (e n)
  incl : ∀ n x, e (n + 1) (T.incl n x) = e n x
  surj : ∀ s, ∃ n x, e n x = s
  kernels : ∀ W ∈ 𝓝 (1 : S), ∃ M, ∀ n ≥ M, ∀ c : T.S n, T.rho n c = 1 → e n c ∈ W

namespace Tower

variable (T : Tower.{u})

/-- The union `S` of the groups `S n` is a t.d.l.c.s.c. group, and every neighbourhood of 1 contains the
kernel of `ρ n` for all large `n`. -/
theorem exists_isLimit : ∃ (S : Type u) (_ : Group S) (_ : TopologicalSpace S) (e : ∀ n, T.S n →* S),
    TDLCSC S ∧ IsLimit T e := by
  obtain ⟨τ, h1, he⟩ := exists_open_union T.emb T.emb_injective T.incl T.isOpenEmbedding_incl
    T.emb_incl T.emb_surjective
  refine ⟨T.Lim, _, τ, T.emb, h1, he, T.emb_incl, T.emb_surjective, fun W hW => ?_⟩
  have hW2 : T.emb 0 ⁻¹' W ∈ 𝓝 (1 : T.S 0) :=
    (he 0).continuous.continuousAt.preimage_mem_nhds (by rwa [map_one])
  rw [nhds_subtype_eq_comap, mem_comap] at hW2
  obtain ⟨V, hV, hVW⟩ := hW2
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI, V', hV', hVI⟩ := hV
  obtain ⟨M, hM⟩ := hI.bddAbove
  refine ⟨M, fun n hn c hc => ?_⟩
  obtain ⟨y, hy, hy'⟩ := T.exists_emb_zero c hc
  rw [← hy]
  refine hVW (hVI fun m hm => ?_)
  rw [hy' m ((hM hm).trans hn)]
  exact mem_of_mem_nhds (hV' m)

end Tower

namespace IsLimit

variable {T : Tower.{u}} {S : Type u} [Group S] [TopologicalSpace S] {e : ∀ n, T.S n →* S}
  (h : IsLimit T e)

include h

theorem range_mono : Monotone fun n => (e n).range := monotone_nat_of_le_succ fun n => by
  rintro _ ⟨x, rfl⟩
  exact ⟨T.incl n x, h.incl n x⟩

theorem eventually_mem (s : S) : ∃ M, ∀ n ≥ M, s ∈ (e n).range := by
  obtain ⟨M, x, rfl⟩ := h.surj s
  exact ⟨M, fun n hn => h.range_mono hn ⟨x, rfl⟩⟩

theorem eventually_subset {P : Set S} (hP : IsCompact P) : ∃ M, ∀ n ≥ M, P ⊆ (e n).range := by
  obtain ⟨M, hM⟩ := hP.elim_directed_cover (fun n => ((e n).range : Set S))
    (fun n => (h.isOpenEmbedding n).isOpen_range)
    (fun s _ => mem_iUnion.2 ((h.eventually_mem s).imp fun M h => h M le_rfl))
    (directed_of_isDirected_le fun _ _ hmn => h.range_mono hmn)
  exact ⟨M, fun n hn => hM.trans (h.range_mono hn)⟩

/-- The conclusion of Proposition 3 for the pair `H (n + 1)`, `H n`. -/
def _root_.NonElementaryGroupWithoutUrs.Tower.Full (T : Tower.{u}) (n : ℕ) : Prop :=
  ∀ 𝒳 : Set (ClosedSubgroup (T.H (n + 1))), 𝒳.Nonempty → IsClosed 𝒳 → Invt 𝒳 →
    botC (T.H (n + 1)) ∉ 𝒳 → ∃ X ∈ 𝒳, ∀ a : T.H n, ∃ g : T.L n, g.1 ∈ X ∧ T.p n g = a

/-- One step of the proof of the Theorem: there is `X ∈ 𝒳` with `ρ n (X ∩ S n) = H n`. -/
theorem exists_full [TDLCSC S] {𝒳 : Set (ClosedSubgroup S)} (hne : 𝒳.Nonempty) (hcl : IsClosed 𝒳)
    (hinv : Invt 𝒳) {P : Set S} (hP : IsCompact P) (hPX : ∀ X ∈ 𝒳, ∃ x ∈ X, x ∈ P) {n : ℕ}
    (hPn : P ⊆ (e (n + 1)).range) (hP1 : ∀ c : T.S (n + 1), T.rho (n + 1) c = 1 → e (n + 1) c ∉ P)
    (hfull : T.Full n) : ∃ X ∈ 𝒳, ∀ a : T.H n, ∃ x : T.S n, e n x ∈ X ∧ T.rho n x = a := by
  let ρ := T.rho (n + 1)
  let ε := e (n + 1)
  have hρ : Continuous ρ := T.continuous_coord _ _
  have hε : Continuous ε := (h.isOpenEmbedding _).continuous
  let P' : Set (T.H (n + 1)) := ρ '' (ε ⁻¹' P)
  have hP' : IsCompact P' :=
    ((h.isOpenEmbedding (n + 1)).isInducing.isCompact_preimage' hP hPn).image hρ
  let im : ClosedSubgroup S → Set (T.H (n + 1)) := fun X => ρ '' (ε ⁻¹' (X : Set S))
  have him : ∀ X, IsClosed (im X) := fun X =>
    T.isClosedMap_rho (n + 1) _ (X.isClosed'.preimage hε)
  let 𝒴 : Set (ClosedSubgroup (T.H (n + 1))) := {Y | (∃ X ∈ 𝒳, (Y : Set (T.H (n + 1))) ⊆ im X) ∧
    ∀ g, ∃ y ∈ Y, y ∈ (fun x => g⁻¹ * x * g) '' P'}
  have h1 : 𝒴.Nonempty := by
    obtain ⟨X, hX⟩ := hne
    refine ⟨⟨(X.toSubgroup.comap ε).map ρ, him X⟩, ⟨X, hX, subset_rfl⟩, fun g => ?_⟩
    obtain ⟨k, rfl⟩ := T.rho_surjective (n + 1) g
    obtain ⟨x, hx, hxP⟩ := hPX _ (hinv (ε k) X hX)
    obtain ⟨y, rfl⟩ := hPn hxP
    refine ⟨ρ (k⁻¹ * y * k), ⟨k⁻¹ * y * k, ?_, rfl⟩, ρ y, ⟨y, hxP, rfl⟩, ?_⟩
    · change ε _ ∈ X
      rw [map_mul, map_mul, map_inv]
      exact hx
    · change (ρ k)⁻¹ * ρ y * ρ k = _
      rw [map_mul, map_mul, map_inv]
  have h2 : IsClosed 𝒴 := by
    change IsClosed ({Y : ClosedSubgroup (T.H (n + 1)) | ∃ X ∈ 𝒳, (Y : Set (T.H (n + 1))) ⊆ im X} ∩
      {Y | ∀ g, ∃ y ∈ Y, y ∈ (fun x => g⁻¹ * x * g) '' P'})
    refine IsClosed.inter ?_ ?_
    · have h3 : IsClosed {q : ClosedSubgroup S × ClosedSubgroup (T.H (n + 1)) |
          (q.2 : Set (T.H (n + 1))) ⊆ im q.1} := by
        refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 ?_)
        rintro ⟨X, Y⟩ hXY
        obtain ⟨y, hy, hyX⟩ := not_subset.1 (show ¬ (Y : Set (T.H (n + 1))) ⊆ im X from hXY)
        obtain ⟨C, hC, hyC, hCX⟩ := exists_compact_subset (him X).isOpen_compl hyX
        have h4 := (isOpen_avoid ((T.isCompact_preimage_rho (n + 1) hC).image hε)).prod
          (isOpen_meet (isOpen_interior (s := C)))
        refine Filter.mem_of_superset (h4.mem_nhds ⟨?_, y, hy, hyC⟩) ?_
        · rintro _ hx ⟨x, hxC, rfl⟩
          exact hCX hxC ⟨x, hx, rfl⟩
        · rintro ⟨X', Y'⟩ ⟨h5, y', hy', hyC'⟩ h6
          obtain ⟨x, hx, rfl⟩ := h6 hy'
          exact h5 _ hx ⟨x, interior_subset (s := C) hyC', rfl⟩
      convert isClosedMap_snd_of_compactSpace _ (h3.inter (hcl.preimage continuous_fst))
      ext Y
      constructor
      · rintro ⟨X, hX, h⟩; exact ⟨(X, Y), ⟨h, hX⟩, rfl⟩
      · rintro ⟨⟨X, Y⟩, ⟨h, hX⟩, rfl⟩; exact ⟨X, hX, h⟩
    · have h3 : {Y : ClosedSubgroup (T.H (n + 1)) | ∀ g, ∃ y ∈ Y, y ∈ (fun x => g⁻¹ * x * g) '' P'} =
          ⋂ g, {Y | ∃ y ∈ Y, y ∈ (fun x => g⁻¹ * x * g) '' P'} := by ext; simp
      rw [h3]
      exact isClosed_iInter fun g => isClosed_meet (hP'.image (by fun_prop))
  have h3 : Invt 𝒴 := by
    rintro g Y ⟨⟨X, hX, hYX⟩, hY⟩
    constructor
    · obtain ⟨k, rfl⟩ := T.rho_surjective (n + 1) g
      refine ⟨_, hinv (ε k) X hX, fun y hy => ?_⟩
      obtain ⟨x, hx, hxy⟩ := hYX hy
      refine ⟨k * x * k⁻¹, ?_, ?_⟩
      · change ε _ ∈ conjC (ε k) X
        rw [map_mul, map_mul, map_inv]
        exact conj_mem_conjC _ hx
      · rw [map_mul, map_mul, map_inv, hxy]
        simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one, ρ]
    · intro k
      obtain ⟨_, hy, p, hp, rfl⟩ := hY (k * g)
      refine ⟨_, conj_mem_conjC g hy, p, hp, ?_⟩
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  have h4 : botC (T.H (n + 1)) ∉ 𝒴 := by
    rintro ⟨-, h⟩
    obtain ⟨y, hy, p, ⟨c, hc, rfl⟩, hcy⟩ := h 1
    rw [mem_botC.1 hy] at hcy
    simp only [inv_one, one_mul, mul_one] at hcy
    exact hP1 c hcy hc
  obtain ⟨Y, ⟨⟨X, hX, hYX⟩, -⟩, hY⟩ := hfull 𝒴 h1 h2 h3 h4
  refine ⟨X, hX, fun a => ?_⟩
  obtain ⟨g, hg, rfl⟩ := hY a
  obtain ⟨x, hx, hxg⟩ := hYX hg
  have hxr : x ∈ (T.incl n).range := by
    rw [T.range_incl]
    change ρ x ∈ T.L n
    rw [hxg]; exact g.2
  obtain ⟨y, rfl⟩ := hxr
  refine ⟨y, ?_, ?_⟩
  · have hx : e (n + 1) (T.incl n y) ∈ X := hx
    rwa [h.incl] at hx
  · obtain ⟨h5, h6⟩ := y.2.2 n le_rfl
    change y.1 n = _
    rw [← h6]
    congr 1
    refine Subtype.ext ?_
    rw [← hxg]
    exact (T.incl_apply (by omega) y).symm

/-- If the conclusion of Proposition 3 holds for all `n ≥ 1`, then every closed invariant set of closed
subgroups of `S` that is nonempty and does not contain the trivial subgroup contains `S`. -/
theorem topC_mem [TDLCSC S] (hT : ∀ n ≥ 1, T.Full n) {𝒳 : Set (ClosedSubgroup S)} (hne : 𝒳.Nonempty)
    (hcl : IsClosed 𝒳) (hinv : Invt 𝒳) (h1 : botC S ∉ 𝒳) : topC S ∈ 𝒳 := by
  obtain ⟨P₀, hP₀, h1P, hPX⟩ := exists_compact_meet hcl h1
  by_contra hcon
  obtain ⟨P, 𝒱, -, h𝒱, h𝒱o, hP, hV, hW⟩ := exists_basic (hcl.isOpen_compl.mem_nhds hcon)
  obtain ⟨M₁, hM₁⟩ := h.eventually_subset hP₀
  obtain ⟨M₂, hM₂⟩ := h.kernels P₀ᶜ (hP₀.isClosed.isOpen_compl.mem_nhds h1P)
  have h2 : ∀ V ∈ 𝒱, ∃ M, ∀ n ≥ M, ∃ v : T.S n, ∀ c : T.S n, T.rho n c = 1 → e n (v * c) ∈ V := by
    intro V hV𝒱
    obtain ⟨v, -, hvV⟩ := hV V hV𝒱
    obtain ⟨M, hM⟩ := h.eventually_mem v
    obtain ⟨M', hM'⟩ := h.kernels ((fun x => v * x) ⁻¹' V)
      (((h𝒱o V hV𝒱).preimage (by fun_prop)).mem_nhds (by simpa using hvV))
    refine ⟨max M M', fun n hn => ?_⟩
    obtain ⟨w, rfl⟩ := hM n ((le_max_left _ _).trans hn)
    refine ⟨w, fun c hc => ?_⟩
    rw [map_mul]
    exact hM' n ((le_max_right _ _).trans hn) c hc
  choose! M hM using h2
  obtain ⟨M₃, hM₃⟩ := (h𝒱.image M).bddAbove
  let n := max (max M₁ M₂) (max M₃ 1)
  have hn1 : M₁ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn2 : M₂ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn3 : M₃ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn4 : 1 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨X, hX, hXn⟩ := h.exists_full hne hcl hinv hP₀ hPX (hM₁ (n + 1) (by omega))
    (hM₂ (n + 1) (by omega)) (hT n hn4)
  refine hW X (fun x _ => hP x trivial) (fun V hV𝒱 => ?_) hX
  obtain ⟨v, hv⟩ := hM V hV𝒱 n ((hM₃ ⟨V, hV𝒱, rfl⟩).trans hn3)
  obtain ⟨x, hxX, hx⟩ := hXn (T.rho n v)
  refine ⟨e n x, hxX, ?_⟩
  have h3 := hv (v⁻¹ * x) (by rw [map_mul, map_inv, hx, inv_mul_cancel])
  rwa [mul_inv_cancel_left] at h3

end IsLimit

/-- The union of the groups `S n` is not compactly generated if `L n ≠ H (n + 1)` for all `n`. -/
theorem IsLimit.closure_ne_top {T : Tower.{u}} {S : Type u} [Group S] [TopologicalSpace S]
    {e : ∀ n, T.S n →* S} (h : IsLimit T e) (hL : ∀ n, T.L n ≠ ⊤) {C : Set S} (hC : IsCompact C) :
    Subgroup.closure C ≠ ⊤ := by
  intro hcon
  obtain ⟨n, hn⟩ := h.eventually_subset hC
  have h1 : (e n).range = ⊤ := top_le_iff.1 (hcon ▸ (Subgroup.closure_le _).2 (hn n le_rfl))
  refine hL n (eq_top_iff.2 fun g _ => ?_)
  obtain ⟨x, rfl⟩ := T.rho_surjective (n + 1) g
  obtain ⟨y, hy⟩ : e (n + 1) x ∈ (e n).range := by rw [h1]; trivial
  rw [← h.incl] at hy
  have h2 : x ∈ (T.incl n).range := ⟨y, (h.isOpenEmbedding (n + 1)).injective hy⟩
  rwa [T.range_incl] at h2

/-- A group in which every nonempty closed invariant set of closed subgroups contains `{1}` or `G` has only
the trivial uniformly recurrent subgroups. -/
theorem IsURS.eq_or_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
    (h : ∀ 𝒳 : Set (ClosedSubgroup G), 𝒳.Nonempty → IsClosed 𝒳 → Invt 𝒳 → botC G ∉ 𝒳 → topC G ∈ 𝒳)
    {𝒳 : Set (ClosedSubgroup G)} (h𝒳 : IsURS 𝒳) : 𝒳 = {botC G} ∨ 𝒳 = {topC G} := by
  by_cases h1 : botC G ∈ 𝒳
  · exact .inl (h𝒳.minimal _ (singleton_subset_iff.2 h1) (singleton_nonempty _) isClosed_botC
      invt_botC).symm
  · exact .inr (h𝒳.minimal _ (singleton_subset_iff.2 (h 𝒳 h𝒳.nonempty h𝒳.isClosed h𝒳.invt h1))
      (singleton_nonempty _) isClosed_topC invt_topC).symm

/-- A nontrivial group whose uniformly recurrent subgroups are trivial is topologically simple, because
a closed normal subgroup is a fixed point of the conjugation action. -/
theorem topologicallySimple_of_urs {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [Nontrivial G]
    (h : ∀ 𝒳 : Set (ClosedSubgroup G), IsURS 𝒳 → 𝒳 = {botC G} ∨ 𝒳 = {topC G}) :
    TopologicallySimple G := by
  refine ⟨inferInstance, fun R hRn hR => ?_⟩
  let X : ClosedSubgroup G := ⟨R, hR⟩
  have h1 : Invt {X} := by
    rintro g _ rfl
    refine SetLike.ext fun x => ?_
    rw [mem_conjC]
    change g⁻¹ * x * g ∈ R ↔ x ∈ R
    rw [mul_assoc, hRn.mem_comm_iff, mul_inv_cancel_right]
  rcases h {X} (.singleton isClosed_singleton h1) with h2 | h2
  · exact .inl (congrArg ClosedSubgroup.toSubgroup (singleton_injective h2))
  · exact .inr (congrArg ClosedSubgroup.toSubgroup (singleton_injective h2))

end NonElementaryGroupWithoutUrs
