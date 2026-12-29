import Conjectures.WeakSelectionsMetrizable.Dimension
import Mathlib.Topology.Order.T5
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Regular

/-!
# Suborderable spaces

A totally disconnected suborderable space is strongly zero-dimensional [P, Proposition 2.3].
-/

open Set Topology

namespace WeakSelectionsMetrizable

universe u v

/-- `X` is suborderable: it embeds in a linearly ordered topological space. -/
def Suborderable (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (L : Type v) (_ : LinearOrder L) (_ : TopologicalSpace L) (_ : OrderTopology L) (g : X → L),
    IsEmbedding g

/-- A linear order with open rays and a neighbourhood base of convex sets. -/
class ConvexOrder (X : Type u) [LinearOrder X] [TopologicalSpace X] : Prop where
  isOpen_Iio : ∀ a : X, IsOpen (Iio a)
  isOpen_Ioi : ∀ a : X, IsOpen (Ioi a)
  convex : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O → ∃ V ∈ 𝓝 x, V ⊆ O ∧ OrdConnected V

section Convex
variable {X : Type u} [LinearOrder X] [TopologicalSpace X] [ConvexOrder X]

instance : ConvexOrder Xᵒᵈ where
  isOpen_Iio a := ConvexOrder.isOpen_Ioi (X := X) (OrderDual.ofDual a)
  isOpen_Ioi a := ConvexOrder.isOpen_Iio (X := X) (OrderDual.ofDual a)
  convex x O hO hx := by
    obtain ⟨V, h1, h2, h3⟩ := ConvexOrder.convex (X := X) (OrderDual.ofDual x) O hO hx
    exact ⟨V, h1, h2, h3.dual⟩

/-- Two points separated by a clopen set are separated by a clopen lower set. -/
theorem exists_cut {x y : X} (hxy : x < y) {C : Set X} (hC : IsClopen C) (hx : x ∈ C)
    (hy : y ∉ C) : ∃ I : Set X, IsClopen I ∧ IsLowerSet I ∧ x ∈ I ∧ y ∉ I := by
  let I : Set X := {z | ∀ w, x ≤ w → w ≤ z → w ∈ C}
  refine ⟨I, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    have hz' : ¬ ∀ w, x ≤ w → w ≤ z → w ∈ C := hz
    push Not at hz'
    obtain ⟨w, h1, h2, h3⟩ := hz'
    rcases h2.lt_or_eq with h2 | rfl
    · exact Filter.mem_of_superset ((ConvexOrder.isOpen_Ioi w).mem_nhds h2)
        fun v hv hvI => h3 (hvI w h1 (le_of_lt hv))
    · obtain ⟨V, hV, hVC, hVo⟩ := ConvexOrder.convex w Cᶜ hC.compl.isOpen h3
      refine Filter.mem_of_superset hV fun v hv hvI => ?_
      rcases le_total w v with h | h
      · exact h3 (hvI w h1 h)
      · have hxv : x ≤ v := by
          by_contra hn
          exact hVC (hVo.out hv (mem_of_mem_nhds hV) ⟨(not_le.1 hn).le, h1⟩) hx
        exact hVC hv (hvI v hxv le_rfl)
  · rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases lt_or_ge z x with hzx | hzx
    · exact Filter.mem_of_superset ((ConvexOrder.isOpen_Iio x).mem_nhds hzx)
        fun v hv w h1 h2 => absurd (h1.trans h2) (not_le.2 hv)
    · obtain ⟨V, hV, hVC, hVo⟩ := ConvexOrder.convex z C hC.isOpen (hz z hzx le_rfl)
      refine Filter.mem_of_superset hV fun v hv w h1 h2 => ?_
      rcases le_total w z with h | h
      · exact hz w h1 h
      · exact hVC (hVo.out (mem_of_mem_nhds hV) hv ⟨h, h2⟩)
  · exact fun a b hba ha w h1 h2 => ha w h1 (h2.trans hba)
  · intro w h1 h2
    rwa [le_antisymm h2 h1]
  · exact fun h => hy (h y hxy.le le_rfl)

/-- The points of `A` in a convex set `K` are cut off from a supremum of `K` outside `K`. -/
theorem exists_upper_cut (hsep : ∀ x y : X, x ≠ y → ∃ C, IsClopen C ∧ x ∈ C ∧ y ∉ C)
    {A K : Set X} (hA : IsClosed A)
    (hKA : ∀ b ∈ closure K, b ∉ K → b ∉ A) :
    ∃ I : Set X, IsClopen I ∧ A ∩ K ⊆ I ∧ ∀ b ∈ closure K, b ∉ K → (∀ k ∈ K, k < b) → b ∉ I := by
  by_cases h : ∃ b ∈ closure K, b ∉ K ∧ ∀ k ∈ K, k < b
  · obtain ⟨b, hb, hbK, hub⟩ := h
    obtain ⟨V, hV, hVA, hVo⟩ := ConvexOrder.convex b Aᶜ hA.isOpen_compl (hKA b hb hbK)
    obtain ⟨x, hxV, hxK⟩ := mem_closure_iff_nhds.1 hb V hV
    obtain ⟨C, hC, hxC, hbC⟩ := hsep x b (hub x hxK).ne
    obtain ⟨I, hI, hIl, hxI, hbI⟩ := exists_cut (hub x hxK) hC hxC hbC
    refine ⟨I, hI, ?_, ?_⟩
    · rintro a ⟨haA, haK⟩
      rcases le_total a x with h | h
      · exact hIl h hxI
      · exact absurd haA (hVA (hVo.out hxV (mem_of_mem_nhds hV) ⟨h, (hub a haK).le⟩))
    · intro b' hb' _ hub'
      have : b' = b := by
        rcases lt_trichotomy b' b with h | h | h
        · obtain ⟨k, hk, hkK⟩ := mem_closure_iff.1 hb _ (ConvexOrder.isOpen_Ioi b') h
          exact absurd (hub' k hkK) (not_lt.2 (le_of_lt hk))
        · exact h
        · obtain ⟨k, hk, hkK⟩ := mem_closure_iff.1 hb' _ (ConvexOrder.isOpen_Ioi b) h
          exact absurd (hub k hkK) (not_lt.2 (le_of_lt hk))
      rwa [this]
  · push Not at h
    refine ⟨univ, isClopen_univ, subset_univ _, fun b h1 h2 h3 => ?_⟩
    obtain ⟨k, hk, hkb⟩ := h b h1 h2
    exact absurd (h3 k hk) (not_lt.2 hkb)

omit [ConvexOrder X] in
/-- Above a point outside a disjoint family of convex sets, only one member can come near. -/
theorem exists_upper_nhd {A : Set X} {𝒦 : Set (Set X)} (k : Set X → Set X)
    (hdisj : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, (K ∩ K').Nonempty → K = K') (ho : ∀ K ∈ 𝒦, OrdConnected K)
    (hA : ∀ K ∈ 𝒦, (K ∩ A).Nonempty) (hk : ∀ K ∈ 𝒦, IsClosed (k K)) (hkK : ∀ K ∈ 𝒦, k K ⊆ K)
    {c : X} (hc : ∀ K ∈ 𝒦, c ∉ K) {V : Set X} (hV : V ∈ 𝓝 c) (hVA : V ⊆ Aᶜ)
    (hVo : OrdConnected V) : ∃ V' ∈ 𝓝 c, ∀ K ∈ 𝒦, ∀ z ∈ k K, z ∈ V' → ¬ c < z := by
  have hcV := mem_of_mem_nhds hV
  -- a member with a point of `V` above `c` contains everything from this point to beyond `V`
  have key : ∀ K ∈ 𝒦, ∀ z ∈ K, z ∈ V → c < z → ∃ p ∈ K, ∀ v ∈ V, v < p := by
    intro K hK z hz hzV hcz
    obtain ⟨p, hpK, hpA⟩ := hA K hK
    have hcp : c < p := by
      by_contra hn
      exact hc K hK ((ho K hK).out hpK hz ⟨not_lt.1 hn, hcz.le⟩)
    refine ⟨p, hpK, fun v hv => ?_⟩
    by_contra hn
    exact hVA (hVo.out hcV hv ⟨hcp.le, not_lt.1 hn⟩) hpA
  by_cases h : ∃ K ∈ 𝒦, ∃ z ∈ k K, z ∈ V ∧ c < z
  · obtain ⟨K, hK, z, hz, hzV, hcz⟩ := h
    obtain ⟨p, hpK, hp⟩ := key K hK z (hkK K hK hz) hzV hcz
    refine ⟨V ∩ (k K)ᶜ, Filter.inter_mem hV ((hk K hK).isOpen_compl.mem_nhds
      fun hh => hc K hK (hkK K hK hh)), fun K' hK' z' hz' hzV' hcz' => ?_⟩
    obtain ⟨p', hpK', hp'⟩ := key K' hK' z' (hkK K' hK' hz') hzV'.1 hcz'
    have : K = K' := by
      rcases le_total z z' with h | h
      · exact hdisj K hK K' hK' ⟨z', (ho K hK).out (hkK K hK hz) hpK ⟨h, (hp z' hzV'.1).le⟩,
          hkK K' hK' hz'⟩
      · exact hdisj K hK K' hK' ⟨z, hkK K hK hz,
          (ho K' hK').out (hkK K' hK' hz') hpK' ⟨h, (hp' z hzV).le⟩⟩
    subst this
    exact hzV'.2 hz'
  · push Not at h
    exact ⟨V, hV, fun K hK z hz hzV => not_lt.2 (h K hK z hz hzV)⟩

theorem clopenSeparated_of_convexOrder
    (hsep : ∀ x y : X, x ≠ y → ∃ C, IsClopen C ∧ x ∈ C ∧ y ∉ C) : ClopenSeparated X := by
  classical
  intro A B hA hB hAB
  let comp : X → Set X := ordConnectedComponent Bᶜ
  have hcomp_open : ∀ p, IsOpen (comp p) := by
    intro p
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have hxB : x ∈ Bᶜ := ordConnectedComponent_subset hx
    obtain ⟨V, hV, hVB, hVo⟩ := ConvexOrder.convex x Bᶜ hB.isOpen_compl hxB
    refine Filter.mem_of_superset hV fun v hv => ?_
    exact mem_ordConnectedComponent_trans hx
      (subset_ordConnectedComponent (h := hVo) (mem_of_mem_nhds hV) hVB hv)
  have hcompo : ∀ p, OrdConnected (comp p) := fun p => inferInstance
  have hcomp_eq : ∀ p x, x ∈ comp p → comp p = comp x := fun p x hx =>
    ordConnectedComponent_eq hx
  let 𝒦 : Set (Set X) := comp '' A
  have hAB' : ∀ a ∈ A, a ∈ Bᶜ := fun a ha hb => hAB.le_bot ⟨ha, hb⟩
  have hself : ∀ p, p ∉ B → p ∈ comp p := fun p hp => self_mem_ordConnectedComponent.2 hp
  -- boundary points of a component are in `B`
  have hbd : ∀ K ∈ 𝒦, ∀ b ∈ closure K, b ∉ K → b ∈ B := by
    rintro _ ⟨p, -, rfl⟩ b hb hbK
    by_contra hbB
    obtain ⟨x, hx, hxp⟩ := mem_closure_iff.1 hb _ (hcomp_open b) (hself b hbB)
    exact hbK ((hcomp_eq p x hxp).trans (hcomp_eq b x hx).symm ▸ hself b hbB)
  have hk : ∀ K ∈ 𝒦, ∃ K', IsClopen K' ∧ K' ⊆ K ∧ A ∩ K ⊆ K' := by
    intro K hK
    have hKo : OrdConnected K := by obtain ⟨p, -, rfl⟩ := hK; exact hcompo p
    have hKop : IsOpen K := by obtain ⟨p, -, rfl⟩ := hK; exact hcomp_open p
    have hKA : ∀ b ∈ closure K, b ∉ K → b ∉ A := fun b h1 h2 h3 =>
      hAB' b h3 (hbd K hK b h1 h2)
    obtain ⟨I, hI, hAI, hI'⟩ := exists_upper_cut hsep hA hKA
    obtain ⟨J, hJ, hAJ, hJ'⟩ := exists_upper_cut (X := Xᵒᵈ) hsep hA hKA
    refine ⟨K ∩ (I ∩ J), ⟨?_, hKop.inter (hI.isOpen.inter hJ.isOpen)⟩, inter_subset_left,
      fun a ha => ⟨ha.2, hAI ha, hAJ ha⟩⟩
    refine isClosed_of_closure_subset fun c hc => ?_
    have hcK : c ∈ closure K := closure_mono inter_subset_left hc
    have hcIJ : c ∈ I ∩ J := (hI.isClosed.inter hJ.isClosed).closure_subset_iff.2
      inter_subset_right hc
    refine ⟨?_, hcIJ⟩
    by_contra hn
    by_cases hup : ∀ k ∈ K, k < c
    · exact hI' c hcK hn hup hcIJ.1
    · refine hJ' c hcK hn (fun k hk => ?_) hcIJ.2
      change c < k
      push Not at hup
      obtain ⟨k', hk', hck⟩ := hup
      by_contra hlt
      exact hn (hKo.out hk hk' ⟨not_lt.1 hlt, hck⟩)
  choose! k hkc hkK hkA using hk
  refine ⟨⋃ K ∈ 𝒦, k K, ⟨?_, isOpen_biUnion fun K hK => (hkc K hK).isOpen⟩, ?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro c hc
    have hc' : ∀ K ∈ 𝒦, c ∉ k K := fun K hK h => hc (mem_iUnion₂.2 ⟨K, hK, h⟩)
    by_cases hcB : c ∈ B
    · obtain ⟨V, hV, hVA, hVo⟩ := ConvexOrder.convex c Aᶜ hA.isOpen_compl
        fun h => hAB' c h hcB
      have h1 : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, (K ∩ K').Nonempty → K = K' := by
        rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ ⟨x, hx, hx'⟩
        exact (hcomp_eq p x hx).trans (hcomp_eq q x hx').symm
      have h2 : ∀ K ∈ 𝒦, OrdConnected K := by rintro _ ⟨p, -, rfl⟩; exact hcompo p
      have h3 : ∀ K ∈ 𝒦, (K ∩ A).Nonempty := by
        rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hself p (hAB' p hp), hp⟩
      have h4 : ∀ K ∈ 𝒦, c ∉ K := by
        rintro _ ⟨p, -, rfl⟩ h
        exact ordConnectedComponent_subset h hcB
      obtain ⟨V1, hV1, hv1⟩ := exists_upper_nhd k h1 h2 h3 (fun K hK => (hkc K hK).isClosed) hkK
        h4 hV hVA hVo
      obtain ⟨V2, hV2, hv2⟩ := exists_upper_nhd (X := Xᵒᵈ) k h1 (fun K hK => (h2 K hK).dual) h3
        (fun K hK => (hkc K hK).isClosed) hkK h4 hV hVA hVo.dual
      refine Filter.mem_of_superset (Filter.inter_mem hV1 hV2) fun z hz hzH => ?_
      obtain ⟨K, hK, hzK⟩ := mem_iUnion₂.1 hzH
      have e : c = z := le_antisymm (not_lt.1 (hv2 K hK z hzK hz.2))
        (not_lt.1 (hv1 K hK z hzK hz.1))
      exact h4 K hK (e ▸ hkK K hK hzK)
    · by_cases hcK : comp c ∈ 𝒦
      · refine Filter.mem_of_superset (((hcomp_open c).inter
          (hkc _ hcK).compl.isOpen).mem_nhds ⟨hself c hcB, hc' _ hcK⟩) fun z hz hzH => ?_
        obtain ⟨K, hK, hzK⟩ := mem_iUnion₂.1 hzH
        have hz1 := hkK K hK hzK
        obtain ⟨p, -, rfl⟩ := hK
        rw [(hcomp_eq p z hz1).trans (hcomp_eq c z hz.1).symm] at hzK
        exact hz.2 hzK
      · refine Filter.mem_of_superset ((hcomp_open c).mem_nhds (hself c hcB)) fun z hz hzH => ?_
        obtain ⟨K, hK, hzK⟩ := mem_iUnion₂.1 hzH
        have hz1 := hkK K hK hzK
        obtain ⟨p, hp, rfl⟩ := hK
        exact hcK ⟨p, hp, (hcomp_eq p z hz1).trans (hcomp_eq c z hz).symm⟩
  · intro a ha
    exact mem_iUnion₂.2 ⟨comp a, ⟨a, ha, rfl⟩, hkA _ ⟨a, ha, rfl⟩ ⟨ha, hself a (hAB' a ha)⟩⟩
  · refine disjoint_left.2 fun z hz hzB => ?_
    obtain ⟨K, hK, hzK⟩ := mem_iUnion₂.1 hz
    have := hkK K hK hzK
    obtain ⟨p, -, rfl⟩ := hK
    exact ordConnectedComponent_subset this hzB

end Convex

theorem ClopenSeparated.normalSpace {X : Type u} [TopologicalSpace X] (h : ClopenSeparated X) :
    NormalSpace X := by
  refine ⟨fun A B hA hB hAB => ?_⟩
  obtain ⟨C, hC, h1, h2⟩ := h A B hA hB hAB
  exact ⟨C, Cᶜ, hC.isOpen, hC.compl.isOpen, h1, fun x hx hc => h2.le_bot ⟨hc, hx⟩,
    disjoint_compl_right⟩

/-- [P, Proposition 2.3]: a totally disconnected suborderable space is strongly
zero-dimensional. Totally disconnected means that any two points are separated by a clopen set. -/
theorem Suborderable.covDim_eq_zero {X : Type u} [TopologicalSpace X] [TotallySeparatedSpace X]
    (h : Suborderable.{u, v} X) : covDim X = 0 := by
  obtain ⟨L, _, _, _, g, hg⟩ := h
  let : LinearOrder X := LinearOrder.lift' g hg.injective
  have hmono : ∀ x y : X, x ≤ y ↔ g x ≤ g y := fun x y => Iff.rfl
  have hlt : ∀ x y : X, x < y ↔ g x < g y := fun x y => by
    rw [← not_le, ← not_le, hmono]
  have : ConvexOrder X :=
    { isOpen_Iio := fun a => by
        have : Iio a = g ⁻¹' Iio (g a) := by ext x; exact hlt x a
        rw [this]; exact isOpen_Iio.preimage hg.continuous
      isOpen_Ioi := fun a => by
        have : Ioi a = g ⁻¹' Ioi (g a) := by ext x; exact hlt a x
        rw [this]; exact isOpen_Ioi.preimage hg.continuous
      convex := fun x O hO hx => by
        obtain ⟨O', hO', rfl⟩ := hg.isInducing.isOpen_iff.1 hO
        refine ⟨g ⁻¹' ordConnectedComponent O' (g x), hg.continuous.continuousAt.preimage_mem_nhds
          (ordConnectedComponent_mem_nhds.2 (hO'.mem_nhds hx)),
          preimage_mono ordConnectedComponent_subset, ⟨fun a ha b hb c hc => ?_⟩⟩
        exact (inferInstance : OrdConnected (ordConnectedComponent O' (g x))).out ha hb
          ⟨(hmono _ _).1 hc.1, (hmono _ _).1 hc.2⟩ }
  have hs : ClopenSeparated X := clopenSeparated_of_convexOrder fun x y hxy => by
    obtain ⟨C, h1, h2, h3⟩ := exists_isClopen_of_totally_separated hxy
    exact ⟨C, h1, h2, h3⟩
  have := hs.normalSpace
  exact covDim_eq_zero_iff_clopen.2 hs

end WeakSelectionsMetrizable
