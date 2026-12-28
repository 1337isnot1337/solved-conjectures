import Conjectures.LargeCoarseStructures.Tower
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List

/-!
# The first level

We fix a maximal almost disjoint family `𝒜` of infinite sets of even numbers. The increasing
enumerations of its members and of their translates by `1` form the first level. The family contains
pairwise disjoint sets `block l`, where `l` is a finite sequence of zeros and ones, and the unions
of these blocks along the branches `ξ : ℕ → Bool` of the binary tree are the sets `branchSet ξ`.
-/

open Set

namespace LargeCoarseStructures

/-- The even numbers. -/
def evens : Set ℕ := {x | x % 2 = 0}

/-- `𝒜` is a maximal almost disjoint family of infinite sets of even numbers. -/
structure IsMad (𝒜 : Set (Set ℕ)) : Prop where
  infinite : ∀ A ∈ 𝒜, A.Infinite
  even : ∀ A ∈ 𝒜, A ⊆ evens
  disjoint : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).Finite
  maximal : ∀ X ⊆ evens, X.Infinite → ∃ A ∈ 𝒜, (A ∩ X).Infinite

/-- Pairwise disjoint infinite sets of even numbers. -/
def block (l : List Bool) : Set ℕ := range fun j => 2 * Nat.pair (Encodable.encode l) j

lemma block_even (l : List Bool) : block l ⊆ evens := by
  rintro _ ⟨j, rfl⟩
  exact Nat.mul_mod_right 2 _

lemma block_infinite (l : List Bool) : (block l).Infinite :=
  infinite_range_of_injective fun i j h =>
    (Nat.pair_eq_pair.1 (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h)).2

lemma eq_of_mem_block {l l' : List Bool} {x : ℕ} (h : x ∈ block l) (h' : x ∈ block l') :
    l = l' := by
  obtain ⟨j, rfl⟩ := h
  obtain ⟨j', h'⟩ := h'
  exact (Encodable.encode_injective
    (Nat.pair_eq_pair.1 (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h')).1).symm

theorem exists_isMad : ∃ 𝒜, IsMad 𝒜 ∧ ∀ l, block l ∈ 𝒜 := by
  let P : Set (Set (Set ℕ)) := {𝒜 | (∀ A ∈ 𝒜, A.Infinite ∧ A ⊆ evens) ∧
    ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).Finite}
  obtain ⟨𝒜, h1, h2⟩ := zorn_subset_nonempty P (by
    refine fun c hc hchain _ => ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · rintro A ⟨s, hs, hA⟩
      exact (hc hs).1 A hA
    · rintro A ⟨s, hs, hA⟩ B ⟨s', hs', hB⟩
      rcases hchain.total hs hs' with h | h
      · exact (hc hs').2 A (h hA) B hB
      · exact (hc hs).2 A hA B (h hB)) (range block) ⟨by
        rintro _ ⟨l, rfl⟩
        exact ⟨block_infinite l, block_even l⟩, by
        rintro _ ⟨l, rfl⟩ _ ⟨l', rfl⟩ hne
        have : block l ∩ block l' = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx => hne ?_
          rw [eq_of_mem_block hx.1 hx.2]
        rw [this]
        exact finite_empty⟩
  refine ⟨𝒜, ⟨fun A hA => (h2.prop.1 A hA).1, fun A hA => (h2.prop.1 A hA).2, h2.prop.2,
    fun X hX hinf => ?_⟩, fun l => h1 ⟨l, rfl⟩⟩
  by_contra! hall
  have hmem : X ∈ 𝒜 := by
    refine h2.le_of_ge (y := insert X 𝒜) ⟨?_, ?_⟩ (subset_insert _ _) (mem_insert _ _)
    · rintro A (rfl | hA)
      · exact ⟨hinf, hX⟩
      · exact h2.prop.1 A hA
    · rintro A (rfl | hA) B (rfl | hB) hne
      · exact (hne rfl).elim
      · rw [inter_comm]
        exact hall B hB
      · exact hall A hA
      · exact h2.prop.2 A hA B hB hne
  have := hall X hmem
  rw [inter_self] at this
  exact hinf this

/-- The union of the blocks along the branch `ξ`. -/
def branchSet (ξ : ℕ → Bool) : Set ℕ := ⋃ n, block (pre ξ n)

lemma branchSet_even (ξ : ℕ → Bool) : branchSet ξ ⊆ evens := iUnion_subset fun _ => block_even _

/-- No finite subfamily of `𝒜` almost covers the set `branchSet ξ`. -/
lemma branchSet_diff_infinite {𝒜 : Set (Set ℕ)} (h𝒜 : IsMad 𝒜) (hb : ∀ l, block l ∈ 𝒜)
    (ξ : ℕ → Bool) {T : Set (Set ℕ)} (hT : T.Finite) (hT𝒜 : T ⊆ 𝒜) :
    (branchSet ξ \ ⋃₀ T).Infinite := by
  have hinj : Function.Injective fun n => block (pre ξ n) := by
    intro n m h
    obtain ⟨x, hx⟩ := (block_infinite (pre ξ n)).nonempty
    have h1 := eq_of_mem_block hx ((show block (pre ξ n) = block (pre ξ m) from h) ▸ hx)
    rw [← pre_length ξ n, h1, pre_length]
  obtain ⟨n, hn⟩ : ∃ n, block (pre ξ n) ∉ T := by
    by_contra! h
    exact infinite_range_of_injective hinj (hT.subset (range_subset_iff.2 h))
  have h1 : (block (pre ξ n) ∩ ⋃₀ T).Finite := by
    rw [sUnion_eq_biUnion, inter_iUnion₂]
    exact Set.Finite.biUnion hT fun A hA => h𝒜.disjoint _ (hb _) A (hT𝒜 hA) fun h => hn (h ▸ hA)
  refine ((block_infinite (pre ξ n)).sdiff h1).mono ?_
  rintro x ⟨hx, hx'⟩
  exact ⟨mem_iUnion.2 ⟨n, hx⟩, fun h => hx' ⟨hx, h⟩⟩

/-- For different branches the intersection is contained in a finite union of blocks. -/
lemma branchSet_inter {ξ η : ℕ → Bool} (h : ξ ≠ η) :
    ∃ N, branchSet ξ ∩ branchSet η ⊆ ⋃₀ ((fun n => block (pre ξ n)) '' Iic N) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  refine ⟨k, ?_⟩
  rintro x ⟨hx, hx'⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx'
  have h1 := eq_of_mem_block hn hm
  obtain rfl : n = m := by rw [← pre_length ξ n, h1, pre_length]
  exact ⟨_, ⟨n, not_lt.1 fun hkn => hk (pre_eq h1 k hkn), rfl⟩, hn⟩

lemma succ_strictMono {f : ℕ → ℕ} (hf : StrictMono f) : StrictMono fun x => f x + 1 :=
  fun _ _ h => Nat.succ_lt_succ (hf h)

/-- The germs of the increasing enumerations of the members of `𝒜` and of their translates
by `1`. -/
def firstLevel (𝒜 : Set (Set ℕ)) : Set Germ :=
  {a | ∃ (f : ℕ → ℕ) (hf : StrictMono f), range f ∈ 𝒜 ∧
    (a = mk f hf ∨ a = mk (fun x => f x + 1) (succ_strictMono hf))}

variable {𝒜 : Set (Set ℕ)}

lemma eq_of_range_inter (h𝒜 : IsMad 𝒜) {f g : ℕ → ℕ} (hf : StrictMono f) (hg : StrictMono g)
    (hfA : range f ∈ 𝒜) (hgA : range g ∈ 𝒜) (h : (range f ∩ range g).Infinite) : f = g :=
  (hf.range_inj_of_wellFoundedLT hg).1 (by_contra fun hne => h (h𝒜.disjoint _ hfA _ hgA hne))

lemma firstLevel_anti (h𝒜 : IsMad 𝒜) :
    ∀ a ∈ firstLevel 𝒜, ∀ b ∈ firstLevel 𝒜, Compat a b → a = b := by
  have hodd : ∀ f g : ℕ → ℕ, range f ∈ 𝒜 → range g ∈ 𝒜 →
      ∀ x, x ∈ range f → x ∉ range fun x => g x + 1 := by
    rintro f g hf hg x hx ⟨y, rfl⟩
    have h1 : (g y + 1) % 2 = 0 := h𝒜.even _ hf hx
    have h2 : g y % 2 = 0 := h𝒜.even _ hg ⟨y, rfl⟩
    omega
  rintro _ ⟨f, hf, hfA, rfl | rfl⟩ _ ⟨g, hg, hgA, rfl | rfl⟩ hc <;> rw [compat_mk] at hc
  · obtain rfl := eq_of_range_inter h𝒜 hf hg hfA hgA hc
    rfl
  · obtain ⟨x, hx, hx'⟩ := hc.nonempty
    exact (hodd f g hfA hgA x hx hx').elim
  · obtain ⟨x, hx, hx'⟩ := hc.nonempty
    exact (hodd g f hgA hfA x hx' hx).elim
  · have : f = g := by
      refine eq_of_range_inter h𝒜 hf hg hfA hgA (Infinite.of_image (· + 1) (hc.mono ?_))
      rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      exact ⟨f x, ⟨⟨x, rfl⟩, ⟨y, Nat.succ_injective hy⟩⟩, rfl⟩
    subst this
    rfl

lemma firstLevel_pred (h𝒜 : IsMad 𝒜) (t : Germ) : ∃ g ∈ firstLevel 𝒜, Compat g t := by
  obtain ⟨t, ht, rfl⟩ := exists_rep t
  have hinf := infinite_range_of_injective ht.injective
  have key : ∀ X ⊆ evens, X.Infinite → ∃ (f : ℕ → ℕ) (_ : StrictMono f), range f ∈ 𝒜 ∧
      (range f ∩ X).Infinite := by
    intro X hX hX'
    obtain ⟨A, hA, hAX⟩ := h𝒜.maximal X hX hX'
    have hA' : (Set.ofPred fun x => x ∈ A).Infinite := h𝒜.infinite A hA
    have hr : range (Nat.nth fun x => x ∈ A) = A := Nat.range_nth_of_infinite hA'
    exact ⟨_, Nat.nth_strictMono hA', by rwa [hr], by rwa [hr]⟩
  by_cases h : (range t ∩ evens).Infinite
  · obtain ⟨f, hf, hfA, hfX⟩ := key _ inter_subset_right h
    exact ⟨_, ⟨f, hf, hfA, Or.inl rfl⟩, compat_mk.2 (hfX.mono fun x hx => ⟨hx.1, hx.2.1⟩)⟩
  · have h1 : (range t \ evens).Infinite := fun h2 =>
      hinf ((inter_union_sdiff (range t) evens) ▸ (not_infinite.1 h).union h2)
    have h2 : {x | x % 2 = 0 ∧ x + 1 ∈ range t}.Infinite := by
      intro hfin
      refine h1 ((hfin.image (· + 1)).subset ?_)
      rintro x ⟨hx, hx'⟩
      have hx' : ¬ x % 2 = 0 := hx'
      have hx1 : x - 1 + 1 = x := by omega
      exact ⟨x - 1, ⟨by omega, by rwa [hx1]⟩, hx1⟩
    obtain ⟨f, hf, hfA, hfX⟩ := key _ (fun x hx => hx.1) h2
    refine ⟨_, ⟨f, hf, hfA, Or.inr rfl⟩, compat_mk.2
      ((hfX.image (Nat.succ_injective.injOn)).mono ?_)⟩
    rintro _ ⟨_, ⟨⟨x, rfl⟩, -, h3⟩, rfl⟩
    exact ⟨⟨x, rfl⟩, h3⟩

end LargeCoarseStructures
