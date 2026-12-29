import Conjectures.BohrSuitableSets.Countable
import Conjectures.FreeGroupsSuitableSets.Hausdorff
import Mathlib.Topology.Separation.Regular

/-!
# Closed sets in free topological groups, and suitable sets from convergent pieces

`isClosed_of_inter_words` is a theorem of Graev: for compact `X`, a subset of `F(X)` or `A(X)` is
closed if its intersection with the set of words of length at most `n` is closed for every `n`.

`exists_isSuitable_of_pieces` is the last step in the proof of Theorem 4. If countably many sets
which converge to the neutral element generate a dense subgroup, there is a suitable set.
-/

universe u v

open Set Filter Topology Pointwise

namespace FreeGroupsSuitableSets

export BohrSuitableSets (IsSuitable)

/-! ## Graev's theorem -/

section Graev

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `O` is relatively open in every set `K n`. -/
def RelOpen (K : ℕ → Set G) (O : Set G) : Prop := ∀ n, ∃ U, IsOpen U ∧ O ∩ K n = U ∩ K n

omit [Group G] [IsTopologicalGroup G] in
theorem relOpen_iff {K : ℕ → Set G} {O : Set G} :
    RelOpen K O ↔ ∀ n, ∀ x ∈ O ∩ K n, ∃ U, IsOpen U ∧ x ∈ U ∧ U ∩ K n ⊆ O := by
  constructor
  · intro h n x hx
    obtain ⟨U, hU, hUO⟩ := h n
    exact ⟨U, hU, (hUO ▸ hx : x ∈ U ∩ K n).1, fun y hy => (hUO.symm ▸ hy : y ∈ O ∩ K n).1⟩
  · intro h n
    refine ⟨⋃₀ {U | IsOpen U ∧ U ∩ K n ⊆ O}, isOpen_sUnion fun U hU => hU.1, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨U, hU, hxU, hUO⟩ := h n x hx
      exact ⟨⟨U, ⟨hU, hUO⟩, hxU⟩, hx.2⟩
    · rintro ⟨⟨U, ⟨-, hU⟩, hxU⟩, hx⟩
      exact ⟨hU ⟨hxU, hx⟩, hx⟩

/-- The topology of the relatively open sets. -/
@[instance_reducible] def relTopology (K : ℕ → Set G) : TopologicalSpace G where
  IsOpen := RelOpen K
  isOpen_univ := fun _ => ⟨univ, isOpen_univ, rfl⟩
  isOpen_inter := fun s t hs ht n => by
    obtain ⟨U, hU, h1⟩ := hs n
    obtain ⟨V, hV, h2⟩ := ht n
    refine ⟨U ∩ V, hU.inter hV, ?_⟩
    rw [inter_inter_distrib_right s t, h1, h2, ← inter_inter_distrib_right]
  isOpen_sUnion := fun S hS => relOpen_iff.2 fun n x hx => by
    obtain ⟨⟨s, hs, hxs⟩, hx⟩ := hx
    obtain ⟨U, hU, hxU, h⟩ := relOpen_iff.1 (hS s hs) n x ⟨hxs, hx⟩
    exact ⟨U, hU, hxU, h.trans (subset_sUnion_of_mem hs)⟩

variable {K : ℕ → Set G}

/-- The step in the construction of the two neighborhoods. -/
theorem exists_step (hK : ∀ n, IsCompact (K n)) (hmul : ∀ m n, K m * K n ⊆ K (m + n))
    {O : Set G} (hO : RelOpen K O) (m : ℕ) (hm : K m ⊆ K (m + 1)) (A B : Set G)
    (hA : IsCompact A) (hB : IsCompact B) (hAK : A ⊆ K m) (hBK : B ⊆ K m) (hAB : A * B ⊆ O) :
    ∃ A' B' V W : Set G, IsCompact A' ∧ IsCompact B' ∧ A' ⊆ K (m + 1) ∧ B' ⊆ K (m + 1) ∧
      A' * B' ⊆ O ∧ IsOpen V ∧ IsOpen W ∧ A ⊆ V ∧ B ⊆ W ∧ V ∩ K (m + 1) ⊆ A' ∧
      W ∩ K (m + 1) ⊆ B' := by
  obtain ⟨U, hU, hUO⟩ := hO (m + 1 + (m + 1))
  have h1 : A * B ⊆ U := fun x hx => by
    have : x ∈ O ∩ K (m + 1 + (m + 1)) :=
      ⟨hAB hx, hmul _ _ (mul_subset_mul (hAK.trans hm) (hBK.trans hm) hx)⟩
    exact (hUO ▸ this : x ∈ U ∩ _).1
  obtain ⟨V, W, hV, hW, hAV, hBW, hVW⟩ := generalized_tube_lemma hA hB
    (hU.preimage continuous_mul) (fun p hp => h1 (mul_mem_mul hp.1 hp.2))
  obtain ⟨V', hV', hAV', hV'V⟩ := hA.exists_isOpen_closure_subset (hV.mem_nhdsSet.2 hAV)
  obtain ⟨W', hW', hBW', hW'W⟩ := hB.exists_isOpen_closure_subset (hW.mem_nhdsSet.2 hBW)
  refine ⟨closure V' ∩ K (m + 1), closure W' ∩ K (m + 1), V', W',
    (hK _).inter_left isClosed_closure, (hK _).inter_left isClosed_closure, inter_subset_right,
    inter_subset_right, ?_, hV', hW', hAV', hBW', inter_subset_inter_left _ subset_closure,
    inter_subset_inter_left _ subset_closure⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h2 : x * y ∈ U := hVW (mk_mem_prod (hV'V hx.1) (hW'W hy.1))
  have h3 : x * y ∈ U ∩ K (m + 1 + (m + 1)) := ⟨h2, hmul _ _ (mul_mem_mul hx.2 hy.2)⟩
  exact (hUO.symm ▸ h3 : x * y ∈ O ∩ _).1

omit [Group G] [IsTopologicalGroup G] in
/-- The union of an increasing sequence of sets, each a relative neighborhood of the previous one,
is relatively open. -/
theorem relOpen_iUnion (hmono : Monotone K) (k : ℕ) {A V : ℕ → Set G} (hV : ∀ n, IsOpen (V n))
    (hAV : ∀ n, A n ⊆ V n) (hVA : ∀ n, V n ∩ K (k + n + 1) ⊆ A (n + 1))
    (hA : Monotone A) : RelOpen K (⋃ n, A n) := by
  refine relOpen_iff.2 fun n x hx => ?_
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx.1
  refine ⟨V (max m n), hV _, hAV _ (hA (le_max_left _ _) hm), fun y hy => ?_⟩
  exact mem_iUnion.2 ⟨_, hVA _ ⟨hy.1, hmono (by have := le_max_right m n; omega) hy.2⟩⟩

/-- Multiplication is continuous for the topology of the relatively open sets. -/
theorem exists_relOpen_mul (hK : ∀ n, IsCompact (K n)) (hmono : Monotone K)
    (hmul : ∀ m n, K m * K n ⊆ K (m + n)) (huniv : ⋃ n, K n = univ) {O : Set G}
    (hO : RelOpen K O) {a b : G} (hab : a * b ∈ O) :
    ∃ A B : Set G, RelOpen K A ∧ RelOpen K B ∧ a ∈ A ∧ b ∈ B ∧ A * B ⊆ O := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (huniv.symm ▸ mem_univ a : a ∈ ⋃ n, K n)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (huniv.symm ▸ mem_univ b : b ∈ ⋃ n, K n)
  let k := max i j
  let Q : ℕ → Set G × Set G → Prop := fun n p => IsCompact p.1 ∧ IsCompact p.2 ∧
    p.1 ⊆ K (k + n) ∧ p.2 ⊆ K (k + n) ∧ p.1 * p.2 ⊆ O
  have hstep (n : ℕ) (p : {p // Q n p}) : ∃ q : {p // Q (n + 1) p}, ∃ V W : Set G, IsOpen V ∧
      IsOpen W ∧ p.1.1 ⊆ V ∧ p.1.2 ⊆ W ∧ V ∩ K (k + n + 1) ⊆ q.1.1 ∧
      W ∩ K (k + n + 1) ⊆ q.1.2 := by
    obtain ⟨⟨A, B⟩, hA, hB, hAK, hBK, hAB⟩ := p
    obtain ⟨A', B', V, W, h1, h2, h3, h4, h5, h6⟩ :=
      exists_step hK hmul hO (k + n) (hmono (Nat.le_succ _)) A B hA hB hAK hBK hAB
    exact ⟨⟨(A', B'), h1, h2, h3, h4, h5⟩, V, W, h6⟩
  choose q V W hV hW hAV hBW hVA hWB using hstep
  let p0 : {p // Q 0 p} := ⟨({a}, {b}), isCompact_singleton, isCompact_singleton,
    singleton_subset_iff.2 (hmono (le_max_left i j) hi),
    singleton_subset_iff.2 (hmono (le_max_right i j) hj), by simpa using hab⟩
  let s : (n : ℕ) → {p // Q n p} := fun n => Nat.rec p0 (fun n p => q n p) n
  have hA : Monotone fun n => (s n).1.1 := monotone_nat_of_le_succ fun n x hx =>
    hVA n (s n) ⟨hAV n (s n) hx, hmono (Nat.le_succ _) ((s n).2.2.2.1 hx)⟩
  have hB : Monotone fun n => (s n).1.2 := monotone_nat_of_le_succ fun n x hx =>
    hWB n (s n) ⟨hBW n (s n) hx, hmono (Nat.le_succ _) ((s n).2.2.2.2.1 hx)⟩
  refine ⟨⋃ n, (s n).1.1, ⋃ n, (s n).1.2,
    relOpen_iUnion hmono k (fun n => hV n (s n)) (fun n => hAV n (s n)) (fun n => hVA n (s n)) hA,
    relOpen_iUnion hmono k (fun n => hW n (s n)) (fun n => hBW n (s n)) (fun n => hWB n (s n)) hB,
    mem_iUnion.2 ⟨0, rfl⟩, mem_iUnion.2 ⟨0, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 hy
  exact (s (max m n)).2.2.2.2.2
    (mul_mem_mul (hA (le_max_left m n) hm) (hB (le_max_right m n) hn))

theorem isTopologicalGroup_relTopology (hK : ∀ n, IsCompact (K n)) (hmono : Monotone K)
    (hmul : ∀ m n, K m * K n ⊆ K (m + n)) (hinv : ∀ n, (K n)⁻¹ = K n)
    (huniv : ⋃ n, K n = univ) : @IsTopologicalGroup G (relTopology K) _ := by
  refine @IsTopologicalGroup.mk G (relTopology K) _ (@ContinuousMul.mk G (relTopology K) _ ?_)
    (@ContinuousInv.mk G (relTopology K) _ ?_)
  · refine (@continuous_def _ _ (@instTopologicalSpaceProd _ _ (relTopology K) (relTopology K))
      (relTopology K) _).2 fun O hO =>
        (@isOpen_prod_iff _ _ (relTopology K) (relTopology K) _).2 fun a b hab => ?_
    obtain ⟨A, B, hA, hB, ha, hb, hAB⟩ := exists_relOpen_mul hK hmono hmul huniv hO hab
    exact ⟨A, B, hA, hB, ha, hb, fun p hp => hAB (mul_mem_mul hp.1 hp.2)⟩
  · refine (@continuous_def _ _ (relTopology K) (relTopology K) _).2 fun O hO n => ?_
    obtain ⟨U, hU, h⟩ := hO n
    refine ⟨U⁻¹, hU.inv, ?_⟩
    change O⁻¹ ∩ K n = U⁻¹ ∩ K n
    rw [← hinv n, ← inter_inv, h, inter_inv]

end Graev

section Closed

variable {X : Type u} {G : Type v} [TopologicalSpace X] [CompactSpace X] [Group G]

/-- **Graev's theorem**, for a group with the finest group topology for which `ι : X → G` is
continuous. -/
theorem isClosed_of_inter_words {ι : X → G} (hι : Subgroup.closure (range ι) = ⊤) {R : Set G}
    (h : ∀ n, IsClosed[(GroupTopology.coinduced ι).toTopologicalSpace] (R ∩ words ι n)) :
    IsClosed[(GroupTopology.coinduced ι).toTopologicalSpace] R := by
  let t : TopologicalSpace G := (GroupTopology.coinduced ι).toTopologicalSpace
  have ht : IsTopologicalGroup G := (GroupTopology.coinduced ι).toIsTopologicalGroup
  have hc : Continuous ι := GroupTopology.coinduced_continuous ι
  let b : GroupTopology G :=
    { toTopologicalSpace := relTopology (words ι)
      toIsTopologicalGroup := isTopologicalGroup_relTopology (isCompact_words hc) (words_mono ι)
        (fun m n => (words_mul ι m n).subset) (words_inv ι) (iUnion_words hι) }
  have hb : Continuous[_, b.toTopologicalSpace] ι := by
    refine @Continuous.mk _ _ _ b.toTopologicalSpace _ fun O hO => ?_
    obtain ⟨U, hU, h1⟩ := (hO : RelOpen (words ι) O) 1
    have : ι ⁻¹' O = ι ⁻¹' U := by
      ext x
      have := congrArg (ι x ∈ ·) h1
      simpa [mem_words_one] using this
    rw [this]
    exact hU.preimage hc
  refine ⟨isOpen_of_groupTopology ι b hb (U := Rᶜ) fun n => ⟨(R ∩ words ι n)ᶜ,
    (h n).isOpen_compl, ?_⟩⟩
  ext x
  by_cases hx : x ∈ words ι n <;> simp [hx]

end Closed

/-! ## Suitable sets from convergent pieces -/

section Pieces

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- `T` converges to the neutral element: every neighborhood of `1` contains all but finitely many
elements of `T`. -/
def Converges (T : Set G) : Prop := ∀ V ∈ 𝓝 (1 : G), (T \ V).Finite

theorem Converges.of_finite {T : Set G} (h : T.Finite) : Converges T :=
  fun _ _ => h.subset sdiff_subset

theorem Converges.image {H : Type*} [Group H] [TopologicalSpace H] {T : Set G}
    (hT : Converges T) {φ : G → H} (hφ : Continuous φ) (h1 : φ 1 = 1) : Converges (φ '' T) := by
  intro V hV
  refine ((hT _ (hφ.continuousAt.preimage_mem_nhds (by rwa [h1]))).image φ).subset ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hxV⟩
  exact ⟨x, ⟨hx, hxV⟩, rfl⟩

omit [Group G] [TopologicalSpace G] in
/-- Countable families of pieces can be numbered by `ℕ`. -/
theorem exists_nat_family {ι : Type*} [Countable ι] [Nonempty ι] (S : ι → Set G) :
    ∃ T : ℕ → Set G, (∀ n, ∃ i, T n = S i) ∧ ⋃ n, T n = ⋃ i, S i := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  exact ⟨fun n => S (e n), fun n => ⟨e n, rfl⟩, he.iUnion_comp S⟩

variable [IsTopologicalGroup G] [T2Space G]

/-- If the topology of `G` is determined by the sets `K m`, the length of `s ^ n` is at least `n`
for `s ≠ 1`, and countably many sets that converge to `1` generate a dense subgroup, then `G` has a
suitable set. -/
theorem exists_isSuitable_of_length {K : ℕ → Set G}
    (hK : ∀ R : Set G, (∀ m, IsClosed (R ∩ K m)) → IsClosed R) (hK1 : ∀ m, 1 ∈ K m)
    {ℓ : G → ℕ} (h1 : ℓ 1 = 0)
    (hℓ : ∀ m, ∀ g ∈ K m, ℓ g ≤ m) (hpow : ∀ s ≠ 1, ∀ n, n ≤ ℓ (s ^ n)) (S : ℕ → Set G)
    (hS : ∀ n, Converges (S n)) (hd : Dense (Subgroup.closure (⋃ n, S n) : Set G)) :
    ∃ T : Set G, IsSuitable T := by
  let T : Set G := ⋃ n, {g | ∃ s ∈ S n, s ≠ 1 ∧ (g = s ^ (n + 1) ∨ g = s ^ (n + 2))}
  have hT1 : (1 : G) ∉ T := by
    intro h
    obtain ⟨n, s, -, hs, h | h⟩ := mem_iUnion.1 h
    · have := hpow s hs (n + 1); rw [← h, h1] at this; omega
    · have := hpow s hs (n + 2); rw [← h, h1] at this; omega
  have hfin (m : ℕ) (V : Set G) (hV : V ∈ 𝓝 (1 : G)) : ((T ∩ K m) \ V).Finite := by
    have hp (n k : ℕ) : ((fun s : G => s ^ k) '' S n \ V).Finite :=
      (hS n).image (continuous_pow k) (one_pow k) V hV
    refine ((finite_Iio m).biUnion fun n _ => (hp n (n + 1)).union (hp n (n + 2))).subset ?_
    rintro g ⟨⟨hg, hgm⟩, hgV⟩
    obtain ⟨n, s, hsn, hs, h⟩ := mem_iUnion.1 hg
    have h2 := hℓ m g hgm
    refine mem_biUnion (x := n) ?_ ?_
    · rcases h with rfl | rfl
      · have := hpow s hs (n + 1); exact mem_Iio.2 (by omega)
      · have := hpow s hs (n + 2); exact mem_Iio.2 (by omega)
    · rcases h with rfl | rfl
      · exact .inl ⟨⟨s, hsn, rfl⟩, hgV⟩
      · exact .inr ⟨⟨s, hsn, rfl⟩, hgV⟩
  have hclosed (R : Set G) (hR : R ⊆ T) : IsClosed (insert 1 R) := by
    refine hK _ fun m => isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun g hg => ?_)
    have hg1 : g ≠ 1 := fun h => hg (h.symm ▸ ⟨mem_insert (1 : G) R, hK1 m⟩)
    obtain ⟨A, B, hA, hB, hgA, h1B, hAB⟩ := t2_separation hg1
    have hF : ((R ∩ K m) \ B).Finite := (hfin m B (hB.mem_nhds h1B)).subset
      (sdiff_subset_sdiff_left (inter_subset_inter_left _ hR))
    filter_upwards [hA.mem_nhds hgA, hF.isClosed.isOpen_compl.mem_nhds
      fun h => hg ⟨.inr h.1.1, h.1.2⟩] with x hxA hxF hx
    have hxB : x ∉ B := fun h => hAB.le_bot ⟨hxA, h⟩
    rcases hx.1 with rfl | h
    · exact hxB h1B
    · exact hxF ⟨⟨h, hx.2⟩, hxB⟩
  refine ⟨T, BohrSuitableSets.isSuitable_of_locally_finite hT1 (fun g hg => ?_) ?_⟩
  · refine ⟨_, (hclosed (T \ {g}) sdiff_subset).isOpen_compl.mem_nhds (by simp [hg]),
      (finite_singleton g).subset ?_⟩
    rintro x ⟨hx, hxT⟩
    by_contra hxg
    exact hx (.inr ⟨hxT, hxg⟩)
  · refine hd.mono ((Subgroup.closure_le _).2 fun s hs => ?_)
    obtain ⟨n, hsn⟩ := mem_iUnion.1 hs
    by_cases h : s = 1
    · exact h ▸ Subgroup.one_mem _
    have h2 : s = s ^ (n + 2) * (s ^ (n + 1))⁻¹ := by rw [pow_succ' s (n + 1)]; group
    rw [h2]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (mem_iUnion.2 ⟨n, s, hsn, h, .inr rfl⟩))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (mem_iUnion.2 ⟨n, s, hsn, h, .inl rfl⟩)))

end Pieces

/-! ## Lengths in `F(X)` and `A(X)` -/

section Length

variable {X : Type u}

/-- The length of a reduced word is at least `n` for an `n`-th power. -/
theorem le_norm_pow [DecidableEq X] (s : FreeGroup X) (hs : s ≠ 1) (n : ℕ) :
    n ≤ (s ^ n).norm := by
  rcases n with _ | n
  · exact Nat.zero_le _
  have h1 : s ^ (n + 1) = FreeGroup.mk (List.replicate (n + 1) s.toWord).flatten := by
    rw [← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  rw [h1, FreeGroup.norm, FreeGroup.toWord_mk,
    FreeGroup.reduceCyclically.reduce_flatten_replicate_succ FreeGroup.isReduced_toWord]
  have h2 : 0 < (FreeGroup.reduceCyclically s.toWord).length := by
    refine List.length_pos_iff.2 fun h => hs ?_
    have := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically s.toWord
    rw [h, List.append_nil] at this
    rw [← FreeGroup.mk_toWord (x := s), ← this, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
      mul_inv_cancel]
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul]
  nlinarith

theorem norm_le_of_mem_words [DecidableEq X] (m : ℕ) :
    ∀ g ∈ words (FreeTopGroup.of (X := X)) m, FreeGroup.norm (α := X) g ≤ m := by
  induction m with
  | zero =>
    intro g hg
    rw [words, pow_zero, Set.mem_one] at hg
    subst hg
    exact FreeGroup.norm_one.le
  | succ m ih =>
    intro g hg
    rw [words, pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    refine (FreeGroup.norm_mul_le (α := X) a b).trans (Nat.add_le_add (ih a ha) ?_)
    rcases hb with rfl | ⟨x, rfl⟩ | ⟨x, hx⟩
    · exact FreeGroup.norm_one.le.trans zero_le_one
    · exact (FreeGroup.norm_of x).le
    · refine (FreeGroup.norm_inv_eq (α := X) (x := b)).symm.trans_le ?_
      exact (congrArg (FreeGroup.norm (α := X)) hx).symm.trans_le (FreeGroup.norm_of x).le

/-- The number `∑ |s(x)|`. -/
noncomputable def abLength (s : FreeTopAbGroup X) : ℕ := s.coeff.sum fun _ k => k.natAbs

theorem abLength_mul_le (s t : FreeTopAbGroup X) :
    abLength (s * t) ≤ abLength s + abLength t := by
  classical
  have h (u : FreeTopAbGroup X) (hu : u.coeff.support ⊆ s.coeff.support ∪ t.coeff.support) :
      abLength u = ∑ x ∈ s.coeff.support ∪ t.coeff.support, (u.coeff x).natAbs :=
    Finsupp.sum_of_support_subset _ hu _ (by simp)
  rw [h s Finset.subset_union_left, h t Finset.subset_union_right,
    h (s * t) (by rw [FreeTopAbGroup.coeff_mul]; exact Finsupp.support_add),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [FreeTopAbGroup.coeff_mul, Finsupp.add_apply]
  exact Int.natAbs_add_le _ _

theorem abLength_le_of_mem_words (m : ℕ) :
    ∀ s ∈ words (FreeTopAbGroup.of (X := X)) m, abLength s ≤ m := by
  induction m with
  | zero =>
    intro g hg
    rw [words, pow_zero, Set.mem_one] at hg
    simp [hg, abLength]
  | succ m ih =>
    intro g hg
    rw [words, pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    refine (abLength_mul_le a b).trans (Nat.add_le_add (ih a ha) ?_)
    rcases hb with rfl | ⟨x, rfl⟩ | ⟨x, hx⟩
    · simp [abLength]
    · simp [abLength]
    · rw [← inv_inv b, ← hx]
      simp [abLength, Finsupp.sum_neg_index]

theorem le_abLength_pow (s : FreeTopAbGroup X) (hs : s ≠ 1) (n : ℕ) :
    n ≤ abLength (s ^ n) := by
  have h0 : s.coeff ≠ 0 := fun h => hs (FreeTopAbGroup.coeff_injective (by simpa using h))
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 h0
  by_cases hn : n = 0
  · exact hn ▸ Nat.zero_le _
  have h1 : ((s ^ n).coeff x).natAbs = n * (s.coeff x).natAbs := by
    rw [FreeTopAbGroup.coeff_pow, Finsupp.smul_apply, nsmul_eq_mul, Int.natAbs_mul,
      Int.natAbs_natCast]
  have h2 : 0 < (s.coeff x).natAbs := Int.natAbs_pos.2 hx
  have h3 : ((s ^ n).coeff x).natAbs ≤ abLength (s ^ n) :=
    Finset.single_le_sum (f := fun y => ((s ^ n).coeff y).natAbs) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.2 (Int.natAbs_ne_zero.1 (h1 ▸ (by positivity))))
  nlinarith

variable [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Countably many sets which converge to `1` and generate a dense subgroup of `F(X)` give a
suitable set. -/
theorem FreeTopGroup.exists_isSuitable_of_pieces (S : ℕ → Set (FreeTopGroup X))
    (hS : ∀ n, Converges (S n)) (hd : Dense (Subgroup.closure (⋃ n, S n) : Set (FreeTopGroup X))) :
    ∃ T : Set (FreeTopGroup X), IsSuitable T := by
  classical
  exact exists_isSuitable_of_length (fun R hR => isClosed_of_inter_words (closure_range_of X) hR)
    (one_mem_words _) (ℓ := FreeGroup.norm (α := X)) FreeGroup.norm_one norm_le_of_mem_words
    le_norm_pow S hS hd

/-- The same for `A(X)`. -/
theorem FreeTopAbGroup.exists_isSuitable_of_pieces (S : ℕ → Set (FreeTopAbGroup X))
    (hS : ∀ n, Converges (S n))
    (hd : Dense (Subgroup.closure (⋃ n, S n) : Set (FreeTopAbGroup X))) :
    ∃ T : Set (FreeTopAbGroup X), IsSuitable T :=
  exists_isSuitable_of_length (fun R hR => isClosed_of_inter_words (closure_range_of X) hR)
    (one_mem_words _) (ℓ := abLength) (by simp [abLength]) abLength_le_of_mem_words
    le_abLength_pow S hS hd

/-- Pieces in `F(X)` give suitable sets in both groups. -/
theorem exists_isSuitable_of_pieces (S : ℕ → Set (FreeTopGroup X))
    (hS : ∀ n, Converges (S n)) (hd : Dense (Subgroup.closure (⋃ n, S n) : Set (FreeTopGroup X))) :
    (∃ T : Set (FreeTopGroup X), IsSuitable T) ∧ ∃ T : Set (FreeTopAbGroup X), IsSuitable T := by
  refine ⟨FreeTopGroup.exists_isSuitable_of_pieces S hS hd,
    FreeTopAbGroup.exists_isSuitable_of_pieces (fun n => FreeTopAbGroup.ofFree X '' S n)
      (fun n => (hS n).image FreeTopAbGroup.continuous_ofFree (map_one _)) ?_⟩
  rw [← image_iUnion, ← MonoidHom.map_closure, Subgroup.coe_map]
  exact (FreeTopAbGroup.ofFree_surjective X).denseRange.dense_image
    FreeTopAbGroup.continuous_ofFree hd

end Length

end FreeGroupsSuitableSets
