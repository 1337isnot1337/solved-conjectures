import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Data.Set.Card
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Covering dimension and the theorem on partitions

The covering dimension `covDim` is defined by finite open covers, as in Engelking's book.
`dimLE_iff_separators` is the theorem on partitions for normal spaces [En, Theorem 3.2.6]:
`dim X ≤ m` if and only if any `m + 1` pairs of disjoint closed sets have separators with empty
intersection.
-/

open Set Topology

namespace WeakSelectionsMetrizable

universe u v

/-- `dim X ≤ n`: every finite open cover of `X` has a finite open refinement that covers `X` and
in which every point lies in at most `n + 1` members. -/
def DimLE (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.Finite → (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ 𝒱 : Set (Set X), 𝒱.Finite ∧ (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = univ ∧
      (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ ∀ x, {V ∈ 𝒱 | x ∈ V}.encard ≤ n + 1

/-- The covering dimension of a nonempty space, with values in `ℕ∞`. (The convention `dim ∅ = -1`
is not modelled: here the empty space gets the value `0`.) -/
noncomputable def covDim (X : Type u) [TopologicalSpace X] : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | DimLE X n}, (n : ℕ∞)

section Basic
variable {X : Type u} [TopologicalSpace X]

theorem DimLE.mono {m n : ℕ} (h : DimLE X m) (hmn : m ≤ n) : DimLE X n := by
  intro 𝒰 h1 h2 h3
  obtain ⟨𝒱, a, b, c, d, e⟩ := h 𝒰 h1 h2 h3
  exact ⟨𝒱, a, b, c, d, fun x => (e x).trans (by gcongr)⟩

theorem covDim_le_iff {n : ℕ} : covDim X ≤ n ↔ DimLE X n := by
  constructor
  · intro h
    by_contra hn
    have : ((n + 1 : ℕ) : ℕ∞) ≤ covDim X := by
      refine le_iInf₂ fun k hk => ?_
      by_contra hlt
      have : k ≤ n := by
        have := not_le.1 hlt
        have := Nat.cast_lt.1 this
        omega
      exact hn (DimLE.mono hk this)
    have := Nat.cast_le.1 (this.trans h)
    omega
  · intro h
    exact iInf₂_le n h

/-- The covering dimension depends only on the property `DimLE`. -/
theorem covDim_eq_of_iff {Y : Type v} [TopologicalSpace Y] (h : ∀ n, DimLE X n ↔ DimLE Y n) :
    covDim X = covDim Y := by
  unfold covDim
  simp only [h]

theorem covDim_eq_zero_iff : covDim X = 0 ↔ DimLE X 0 := by
  rw [← covDim_le_iff]
  simp

/-- The refinement in the definition of `DimLE` can be taken as a shrinking with the same index
set. -/
theorem DimLE.shrink {n : ℕ} (h : DimLE X n) {ι : Type v} [Finite ι] (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ U i) ∧ ⋃ i, W i = univ ∧
      ∀ x, {i | x ∈ W i}.encard ≤ n + 1 := by
  obtain ⟨𝒱, -, ho, hcov, href, hord⟩ := h (range U) (finite_range U)
    (by rintro _ ⟨i, rfl⟩; exact hU i) (by rw [sUnion_range, hc])
  have : ∀ V : 𝒱, ∃ i, V.1 ⊆ U i := by
    rintro ⟨V, hV⟩
    obtain ⟨_, ⟨i, rfl⟩, h⟩ := href V hV
    exact ⟨i, h⟩
  choose g hg using this
  refine ⟨fun i => ⋃ V : 𝒱, ⋃ _ : g V = i, V.1, ?_, ?_, ?_, ?_⟩
  · intro i
    exact isOpen_iUnion fun V => isOpen_iUnion fun _ => ho _ V.2
  · intro i
    refine iUnion_subset fun V => iUnion_subset fun e => ?_
    exact e ▸ hg V
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨V, hV, hx⟩ := mem_sUnion.1 (hcov ▸ mem_univ x)
    simp only [mem_iUnion]
    exact ⟨g ⟨V, hV⟩, ⟨V, hV⟩, rfl, hx⟩
  · intro x
    have h1 : {i | x ∈ ⋃ V : 𝒱, ⋃ _ : g V = i, V.1} ⊆ g '' {V : 𝒱 | x ∈ V.1} := by
      intro i hi
      obtain ⟨V, e, hx⟩ := by simpa only [mem_iUnion, mem_ofPred_eq] using hi
      exact ⟨V, hx, e⟩
    have h2 : (Subtype.val '' {V : 𝒱 | x ∈ V.1}) ⊆ {V ∈ 𝒱 | x ∈ V} := by
      rintro _ ⟨V, hV, rfl⟩
      exact ⟨V.2, hV⟩
    calc _ ≤ _ := encard_le_encard h1
      _ ≤ _ := encard_image_le _ _
      _ = _ := (Subtype.val_injective.encard_image _).symm
      _ ≤ _ := encard_le_encard h2
      _ ≤ _ := hord x

/-- A sufficient condition for `DimLE`: shrinkings of finite covers. -/
theorem dimLE_of_shrink {n : ℕ} (h : ∀ (ι : Type u) [Finite ι] (U : ι → Set X),
    (∀ i, IsOpen (U i)) → ⋃ i, U i = univ → ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧
      (∀ i, W i ⊆ U i) ∧ ⋃ i, W i = univ ∧ ∀ x, {i | x ∈ W i}.encard ≤ n + 1) : DimLE X n := by
  intro 𝒰 hf ho hc
  have := hf.to_subtype
  obtain ⟨W, h1, h2, h3, h4⟩ := h 𝒰 (fun U => U.1) (fun U => ho _ U.2)
    (by rw [← sUnion_eq_iUnion, hc])
  refine ⟨range W, finite_range W, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact h1 i
  · rw [sUnion_range, h3]
  · rintro _ ⟨i, rfl⟩; exact ⟨i, i.2, h2 i⟩
  · intro x
    refine le_trans (encard_le_encard ?_) ((encard_image_le W _).trans (h4 x))
    rintro _ ⟨⟨i, rfl⟩, hx⟩
    exact ⟨i, hx, rfl⟩

end Basic

/-- `N` is a separator (partition) of `A` and `B`: it is closed, and its complement is the union
of two disjoint open sets that contain `A` and `B`. -/
def IsSeparator {X : Type u} [TopologicalSpace X] (N A B : Set X) : Prop :=
  IsClosed N ∧ ∃ G H : Set X, IsOpen G ∧ IsOpen H ∧ Disjoint G H ∧ A ⊆ G ∧ B ⊆ H ∧ Nᶜ = G ∪ H

/-- Any `m` pairs of disjoint closed sets have separators with empty intersection. -/
def Inessential (X : Type u) [TopologicalSpace X] (m : ℕ) : Prop :=
  ∀ A B : Fin m → Set X, (∀ l, IsClosed (A l)) → (∀ l, IsClosed (B l)) →
    (∀ l, Disjoint (A l) (B l)) → ∃ N : Fin m → Set X, (∀ l, IsSeparator (N l) (A l) (B l)) ∧
      ⋂ l, N l = ∅

section Partition
variable {X : Type u} [TopologicalSpace X] [NormalSpace X]

theorem DimLE.inessential {m : ℕ} (h : DimLE X m) : Inessential X (m + 1) := by
  classical
  intro A B hA hB hAB
  let U : (Fin (m + 1) → Bool) → Set X := fun s => ⋂ l, if s l then (A l)ᶜ else (B l)ᶜ
  have hU : ∀ s, IsOpen (U s) := by
    intro s
    refine isOpen_iInter_of_finite fun l => ?_
    split_ifs
    exacts [(hA l).isOpen_compl, (hB l).isOpen_compl]
  have hUc : ⋃ s, U s = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨fun l => decide (x ∉ A l), ?_⟩
    refine mem_iInter.2 fun l => ?_
    by_cases hx : x ∈ A l
    · simpa [hx] using fun hb => (hAB l).le_bot ⟨hx, hb⟩
    · simp [hx]
  obtain ⟨G, hG, hGU, hGc, hord⟩ := h.shrink U hU hUc
  obtain ⟨F, hFc, hF, hFG⟩ := exists_iUnion_eq_closed_subset hG (fun x => toFinite _) hGc
  have hφ : ∀ s, ∃ φ : C(X, ℝ), EqOn φ 0 (G s)ᶜ ∧ EqOn φ 1 (F s) ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 :=
    fun s => exists_continuous_zero_one_of_isClosed (hG s).isClosed_compl (hF s)
      (disjoint_compl_left.mono_right (hFG s))
  choose φ hφ0 hφ1 hφI using hφ
  let t : Fin (m + 1) → ℝ := fun l => 1 / ((l : ℕ) + 2)
  have ht0 : ∀ l, 0 < t l := fun l => by positivity
  have ht1 : ∀ l, t l < 1 := by
    intro l
    have : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
    rw [div_lt_one (by positivity)]
    linarith
  have htinj : Function.Injective t := by
    intro a b hab
    have ha : (0 : ℝ) < (a : ℕ) + 2 := by positivity
    have hb : (0 : ℝ) < (b : ℕ) + 2 := by positivity
    have : ((a : ℕ) : ℝ) + 2 = (b : ℕ) + 2 := by
      have := congrArg (fun z : ℝ => 1 / z) hab
      simpa [t] using this
    exact Fin.ext (by exact_mod_cast add_right_cancel this)
  let O : Fin (m + 1) → Set X := fun l => ⋃ s, ⋃ _ : s l = false, {x | t l < φ s x}
  let K : Fin (m + 1) → Set X := fun l => ⋃ s, ⋃ _ : s l = false, {x | t l ≤ φ s x}
  have hO : ∀ l, IsOpen (O l) := fun l => isOpen_iUnion fun s => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (φ s).continuous
  have hK : ∀ l, IsClosed (K l) := fun l => isClosed_iUnion_of_finite fun s =>
    isClosed_iUnion_of_finite fun _ => isClosed_le continuous_const (φ s).continuous
  have hOK : ∀ l, O l ⊆ K l := fun l => iUnion_mono fun s => iUnion_mono fun _ =>
    fun _ hx => le_of_lt (mem_ofPred.1 hx)
  have hpos : ∀ s x, 0 < φ s x → x ∈ G s := by
    intro s x hx
    by_contra hn
    have := hφ0 s hn
    simp only [Pi.zero_apply] at this
    linarith
  refine ⟨fun l => K l \ O l, fun l => ⟨(hK l).sdiff (hO l), O l, (K l)ᶜ, hO l,
    (hK l).isOpen_compl, disjoint_compl_right.mono_left (hOK l), ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨s, hs⟩ := mem_iUnion.1 (hFc ▸ mem_univ x)
    have h1 := mem_iInter.1 (hGU s (hFG s hs)) l
    have h2 : s l = false := by
      by_contra hn
      rw [ite_eq_left (by simpa using hn)] at h1
      exact h1 hx
    refine mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨h2, ?_⟩⟩
    have := hφ1 s hs
    simp only [Pi.one_apply] at this
    change t l < φ s x
    rw [this]; exact ht1 l
  · intro x hx hxK
    obtain ⟨s, hs⟩ := mem_iUnion.1 hxK
    obtain ⟨h2, h3⟩ := mem_iUnion.1 hs
    have h1 := mem_iInter.1 (hGU s (hpos s x ((ht0 l).trans_le h3))) l
    rw [ite_eq_right (by simp [h2])] at h1
    exact h1 hx
  · ext x
    have := @hOK l x
    simp only [mem_compl_iff, Set.mem_sdiff, mem_union]
    tauto
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    have h1 : ∀ l, ∃ s, φ s x = t l := by
      intro l
      obtain ⟨hk, ho⟩ := mem_iInter.1 hx l
      obtain ⟨s, hs⟩ := mem_iUnion.1 hk
      obtain ⟨h2, h3⟩ := mem_iUnion.1 hs
      refine ⟨s, le_antisymm (not_lt.1 fun hlt => ho ?_) h3⟩
      exact mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨h2, hlt⟩⟩
    choose s hs using h1
    obtain ⟨s', hs'⟩ := mem_iUnion.1 (hFc ▸ mem_univ x)
    have hs1 : φ s' x = 1 := hφ1 s' hs'
    let g : Option (Fin (m + 1)) → (Fin (m + 1) → Bool) := fun o => o.elim s' s
    have hg : Function.Injective g := by
      rintro (_ | a) (_ | b) hab
      · rfl
      · have : φ s' x = φ (s b) x := congrArg (fun q => φ q x) hab
        rw [hs1, hs b] at this
        exact absurd this (ht1 b).ne'
      · have : φ (s a) x = φ s' x := congrArg (fun q => φ q x) hab
        rw [hs1, hs a] at this
        exact absurd this (ht1 a).ne
      · have : φ (s a) x = φ (s b) x := congrArg (fun q => φ q x) hab
        rw [hs a, hs b] at this
        rw [htinj this]
    have hsub : range g ⊆ {i | x ∈ G i} := by
      rintro _ ⟨_ | a, rfl⟩
      · exact hFG s' hs'
      · exact hpos _ _ (by change 0 < φ (s a) x; rw [hs a]; exact ht0 a)
    have h3 := (encard_le_encard hsub).trans (hord x)
    rw [← image_univ, hg.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_option, Fintype.card_fin] at h3
    have : m + 1 + 1 ≤ m + 1 := by exact_mod_cast h3
    omega

theorem Inessential.step {m : ℕ} (h : Inessential X (m + 1)) {ι : Type v} [Finite ι]
    (W : ι → Set X) (hW : ∀ i, IsOpen (W i)) (hc : ⋃ i, W i = univ) (J : Finset ι)
    (hJ : J.card = m + 2) :
    ∃ W' : ι → Set X, (∀ i, IsOpen (W' i)) ∧ (∀ i, W' i ⊆ W i) ∧ ⋃ i, W' i = univ ∧
      ⋂ j ∈ J, W' j = ∅ := by
  classical
  obtain ⟨j0, hj0⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
  have hcard : Fintype.card (J.erase j0) = m + 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hj0, hJ]; rfl
  let e : (J.erase j0) ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hcard
  obtain ⟨F, hFc, hF, hFW⟩ := exists_iUnion_eq_closed_subset hW (fun x => toFinite _) hc
  obtain ⟨N, hN, hNe⟩ := h (fun l => F (e.symm l)) (fun l => (W (e.symm l))ᶜ) (fun l => hF _)
    (fun l => (hW _).isClosed_compl) (fun l => disjoint_compl_right.mono_left (hFW _))
  choose hNc G H hG hH hGH hAG hBH hNGH using hN
  have hcov : ∀ x, ∃ l, x ∈ G l ∨ x ∈ H l := by
    intro x
    by_contra hn
    push Not at hn
    have : x ∈ ⋂ l, N l := mem_iInter.2 fun l => by
      by_contra hx
      have : x ∈ G l ∪ H l := hNGH l ▸ hx
      exact this.elim (hn l).1 (hn l).2
    rw [hNe] at this
    exact this
  have hGW : ∀ l, G l ⊆ W (e.symm l) := by
    intro l x hx
    by_contra hn
    exact (hGH l).le_bot ⟨hx, hBH l hn⟩
  let W' : ι → Set X := fun i =>
    if hi : i ∈ J.erase j0 then G (e ⟨i, hi⟩) else if i = j0 then W i ∩ ⋃ l, H l else W i
  have hW'e : ∀ l, W' (e.symm l) = G l := by
    intro l
    have : (e.symm l : ι) ∈ J.erase j0 := (e.symm l).2
    simp only [W', dite_eq_left this, Subtype.coe_eta, Equiv.apply_symm_apply]
  have hW'0 : W' j0 = W j0 ∩ ⋃ l, H l := by simp [W']
  refine ⟨W', ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [W']
    split_ifs
    exacts [hG _, (hW i).inter (isOpen_iUnion hH), hW i]
  · intro i
    by_cases hi : i ∈ J.erase j0
    · have := hGW (e ⟨i, hi⟩)
      rw [e.symm_apply_apply] at this
      simpa only [W', dite_eq_left hi] using this
    · simp only [W', dite_eq_right hi]
      split_ifs
      exacts [inter_subset_left, Subset.rfl]
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : ∃ l, x ∈ G l
    · obtain ⟨l, hl⟩ := hx
      exact mem_iUnion.2 ⟨e.symm l, by rwa [hW'e]⟩
    · have hxH : x ∈ ⋃ l, H l := by
        obtain ⟨l, hl⟩ := hcov x
        exact mem_iUnion.2 ⟨l, hl.resolve_left fun h => hx ⟨l, h⟩⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hFc ▸ mem_univ x)
      refine mem_iUnion.2 ⟨j, ?_⟩
      have hje : j ∉ J.erase j0 := by
        intro hje
        refine hx ⟨e ⟨j, hje⟩, hAG _ ?_⟩
        simpa using hj
      simp only [W', dite_eq_right hje]
      split_ifs
      exacts [⟨hFW _ hj, hxH⟩, hFW _ hj]
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    simp only [mem_iInter] at hx
    have h0 := hx j0 hj0
    rw [hW'0] at h0
    obtain ⟨l, hl⟩ := mem_iUnion.1 h0.2
    have h1 := hx (e.symm l) (Finset.mem_of_mem_erase (e.symm l).2)
    rw [hW'e] at h1
    exact (hGH l).le_bot ⟨h1, hl⟩

theorem Inessential.dimLE {m : ℕ} (h : Inessential X (m + 1)) : DimLE X m := by
  classical
  refine dimLE_of_shrink fun ι _ U hU hc => ?_
  have := Fintype.ofFinite ι
  have key : ∀ 𝒥 : Finset (Finset ι), (∀ J ∈ 𝒥, J.card = m + 2) →
      ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ U i) ∧ ⋃ i, W i = univ ∧
        ∀ J ∈ 𝒥, ⋂ j ∈ J, W j = ∅ := by
    intro 𝒥
    induction 𝒥 using Finset.induction_on with
    | empty => exact fun _ => ⟨U, hU, fun _ => Subset.rfl, hc, by simp⟩
    | insert J 𝒥 hJ ih =>
      intro hcard
      obtain ⟨W, h1, h2, h3, h4⟩ := ih fun J' h' => hcard J' (Finset.mem_insert_of_mem h')
      obtain ⟨W', k1, k2, k3, k4⟩ := h.step W h1 h3 J (hcard J (Finset.mem_insert_self _ _))
      refine ⟨W', k1, fun i => (k2 i).trans (h2 i), k3, ?_⟩
      intro J' hJ'
      rcases Finset.mem_insert.1 hJ' with rfl | hJ'
      · exact k4
      · refine subset_empty_iff.1 ?_
        rw [← h4 J' hJ']
        exact iInter₂_mono fun j _ => k2 j
  obtain ⟨W, h1, h2, h3, h4⟩ := key (Finset.univ.filter fun J => J.card = m + 2) (by simp)
  refine ⟨W, h1, h2, h3, fun x => ?_⟩
  by_contra hlt
  have hle : ((m + 2 : ℕ) : ℕ∞) ≤ {i | x ∈ W i}.encard := by
    have := Order.add_one_le_of_lt (not_le.1 hlt)
    refine le_trans (le_of_eq ?_) this
    push_cast
    rw [add_assoc]; norm_num
  obtain ⟨T, hT, hTc⟩ := exists_subset_encard_eq hle
  have hJ : (T.toFinite.toFinset).card = m + 2 := by
    rw [T.toFinite.encard_eq_coe_toFinset_card] at hTc
    exact_mod_cast hTc
  have := h4 T.toFinite.toFinset (by simpa using hJ)
  have hx : x ∈ ⋂ j ∈ T.toFinite.toFinset, W j :=
    mem_iInter₂.2 fun j hj => hT (by simpa using hj)
  rw [this] at hx
  exact hx

/-- The theorem on partitions [En, Theorem 3.2.6]: a normal space satisfies `dim X ≤ m` if and
only if any `m + 1` pairs of disjoint closed sets have separators with empty intersection. -/
theorem dimLE_iff_separators {m : ℕ} : DimLE X m ↔ Inessential X (m + 1) :=
  ⟨DimLE.inessential, Inessential.dimLE⟩

end Partition

/-- Any two disjoint closed sets are separated by a clopen set. -/
def ClopenSeparated (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B → ∃ C, IsClopen C ∧ A ⊆ C ∧ Disjoint C B

/-- `covDim X = 0` holds if and only if disjoint closed sets are separated by clopen sets. -/
theorem covDim_eq_zero_iff_clopen {X : Type u} [TopologicalSpace X] [NormalSpace X] :
    covDim X = 0 ↔ ClopenSeparated X := by
  rw [covDim_eq_zero_iff, dimLE_iff_separators]
  constructor
  · intro h A B hA hB hAB
    obtain ⟨N, hN, hNe⟩ := h (fun _ => A) (fun _ => B) (fun _ => hA) (fun _ => hB) fun _ => hAB
    obtain ⟨-, G, H, hG, hH, hGH, hAG, hBH, he⟩ := hN 0
    have h0 : N 0 = ∅ := by rw [← hNe]; exact (iInf_unique (ι := Fin 1) (f := N)).symm
    rw [h0, compl_empty] at he
    have : G = Hᶜ := by
      ext x
      have hx : x ∈ G ∪ H := he ▸ mem_univ x
      refine ⟨fun hg hh => hGH.le_bot ⟨hg, hh⟩, fun hh => hx.resolve_right hh⟩
    exact ⟨G, ⟨this ▸ hH.isClosed_compl, hG⟩, hAG, hGH.mono_right hBH⟩
  · intro h A B hA hB hAB
    obtain ⟨C, hC, h1, h2⟩ := h (A 0) (B 0) (hA 0) (hB 0) (hAB 0)
    refine ⟨fun _ => ∅, fun l => ?_, iInter_const (ι := Fin 1) ∅⟩
    obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨isClosed_empty, C, Cᶜ, hC.isOpen, hC.compl.isOpen, disjoint_compl_right, h1, ?_,
      by simp⟩
    exact fun x hx hc => h2.le_bot ⟨hc, hx⟩

end WeakSelectionsMetrizable
