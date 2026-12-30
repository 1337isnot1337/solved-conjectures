import Conjectures.AmenableNonElementaryGroup.RestrictedPower
import Mathlib.GroupTheory.PGroup

/-!
# Pro-`p` groups

`ProP p G` says that `G` is compact and that all quotients of `G` by open normal subgroups are
`p`-groups.  For t.d.l.c. groups this is the usual notion of a pro-`p` group.
-/

namespace AmenableNonElementaryGroup

open Topology Filter

theorem TDLCSC.pi {ι : Type*} [Countable ι] {K : ι → Type*} [∀ i, Group (K i)]
    [∀ i, TopologicalSpace (K i)] [∀ i, TDLCSC (K i)] [∀ i, CompactSpace (K i)] :
    TDLCSC (∀ i, K i) := { }

/-- A compact group all of whose quotients by open normal subgroups are `p`-groups.  We use the notion
for totally disconnected groups, where such a group is an inverse limit of finite `p`-groups. -/
structure ProP (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop where
  compact : CompactSpace G
  isPGroup : ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → IsPGroup p (G ⧸ N)

variable {p : ℕ} {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem ProP.eventually_pow_mem [TDLC G] (h : ProP p G) (g : G) {W : Set G} (hW : W ∈ 𝓝 1) :
    ∀ᶠ n : ℕ in atTop, g ^ p ^ n ∈ W := by
  have := h.compact
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := G) isOpen_interior (mem_interior_iff_mem_nhds.2 hW)
  obtain ⟨n, hn⟩ := h.isPGroup N.toSubgroup N.isOpen' (g : G ⧸ N.toSubgroup)
  filter_upwards [eventually_ge_atTop n] with m hm
  refine interior_subset (hN ?_)
  rw [← QuotientGroup.mk_pow] at hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_mul]
  exact N.toSubgroup.pow_mem ((QuotientGroup.eq_one_iff _).1 hn) _

theorem ProP.exists_pow_mem [TDLC G] (h : ProP p G) (g : G) {W : Set G} (hW : W ∈ 𝓝 1) :
    ∃ n : ℕ, g ^ p ^ n ∈ W := (h.eventually_pow_mem g hW).exists

theorem ProP.of_pow_mem [CompactSpace G] (h : ∀ (g : G), ∀ W ∈ 𝓝 (1 : G), ∃ n : ℕ, g ^ p ^ n ∈ W) :
    ProP p G := by
  refine ⟨inferInstance, fun N _ hN x => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨n, hn⟩ := h g N (hN.mem_nhds N.one_mem)
  exact ⟨n, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hn⟩

/-- Products of pro-`p` groups are pro-`p`. -/
theorem ProP.pi {ι : Type*} {K : ι → Type*} [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, TDLC (K i)] (h : ∀ i, ProP p (K i)) : ProP p (∀ i, K i) := by
  have := fun i => (h i).compact
  refine .of_pow_mem fun g W hW => ?_
  rw [nhds_pi, mem_pi] at hW
  obtain ⟨J, hJ, T, hT, hTW⟩ := hW
  obtain ⟨n, hn⟩ := ((eventually_all_finite hJ).2 fun i _ =>
    (h i).eventually_pow_mem (g i) (hT i)).exists
  exact ⟨n, hTW hn⟩

/-- Pro-`p` groups are closed under continuous images. -/
theorem ProP.of_surjective [TDLC G] (h : ProP p G) (f : G →* H) (hf : Continuous f)
    (hs : Function.Surjective f) : ProP p H := by
  have := h.compact
  have : CompactSpace H := hs.compactSpace hf
  refine .of_pow_mem fun y W hW => ?_
  obtain ⟨g, rfl⟩ := hs y
  obtain ⟨n, hn⟩ := h.exists_pow_mem g (hf.continuousAt.preimage_mem_nhds (by rwa [map_one]))
  exact ⟨n, by rw [← map_pow]; exact hn⟩

/-- Pro-`p` groups are closed under closed subgroups. -/
theorem ProP.of_isClosedEmbedding [TDLC G] (h : ProP p G) (f : H →* G) (hf : IsClosedEmbedding f) :
    ProP p H := by
  have := h.compact
  have : CompactSpace H := hf.compactSpace
  refine .of_pow_mem fun y W hW => ?_
  rw [hf.isEmbedding.isInducing.nhds_eq_comap, map_one] at hW
  obtain ⟨W', hW', hWW⟩ := hW
  obtain ⟨n, hn⟩ := h.exists_pow_mem (f y) hW'
  exact ⟨n, hWW (by rw [Set.mem_preimage, map_pow]; exact hn)⟩

end AmenableNonElementaryGroup
