import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Conjectures.HollebenSkeletonQuestions.Symbolic

/-!
# The second symbolic defects of independence complexes
-/

namespace HollebenSkeletonQuestions

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The set `A` is an independent set with `k` elements inside `T`. -/
def IndepIn (T : Finset V) (k : ℕ) (A : Finset V) : Prop :=
  A ⊆ T ∧ G.IsIndepSet (A : Set V) ∧ #A = k

/-- The family of the independent sets with `k` elements. -/
def indepFamily (k : ℕ) : Set (Finset V) := {s | s ∈ independenceComplex G ∧ #s = k}

variable {G}

omit [Fintype V] [DecidableEq V] in
theorem mem_indepFamily {k : ℕ} (hk : 0 < k) {s : Finset V} :
    s ∈ indepFamily G k ↔ G.IsIndepSet (s : Set V) ∧ #s = k := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.2, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨card_pos.mp (h2 ▸ hk), h1⟩, h2⟩

omit [Fintype V] [DecidableEq V] in
theorem IndepIn.mono {T T' : Finset V} {k : ℕ} {A : Finset V} (h : IndepIn G T k A)
    (hT : T ⊆ T') : IndepIn G T' k A := ⟨h.1.trans hT, h.2⟩

omit [Fintype V] [DecidableEq V] in
theorem weight_eq_zero {u : V →₀ ℕ} {C : Finset V} : weight u C = 0 ↔ Disjoint C u.support := by
  simp [weight, Finset.disjoint_left, Finset.sum_eq_zero_iff]

/-- Membership in the symbolic square. -/
theorem mem_symbolicExponents_two {k : ℕ} (hk : 0 < k) (u : V →₀ ℕ) :
    u ∈ symbolicExponents (indepFamily G k) 2 ↔
      (∃ A, IndepIn G u.support k A) ∧
        ∀ v, u v = 1 → ∃ A, IndepIn G (u.support.erase v) k A := by
  have hcov : ∀ T : Finset V, (¬ ∃ A, IndepIn G T k A) → IsCover (indepFamily G k) (univ \ T) := by
    intro T hT s hs
    rw [mem_indepFamily hk] at hs
    by_contra h
    push Not at h
    exact hT ⟨s, fun v hv => by simpa using h v hv, hs⟩
  constructor
  · intro h
    refine ⟨?_, fun v hv => ?_⟩
    · by_contra hA
      have h1 := h _ (hcov _ hA)
      have h2 : weight u (univ \ u.support) = 0 := weight_eq_zero.mpr sdiff_disjoint
      omega
    · by_contra hA
      have h1 := h _ (hcov _ hA)
      have h2 : weight u (univ \ u.support.erase v) = u v := by
        refine Finset.sum_eq_single v (fun w hw hne => ?_) fun h => ?_
        · simpa [hne] using hw
        · simp at h
      omega
  · rintro ⟨⟨A, hA⟩, h2⟩ C hC
    have key : ∀ T, (∃ A, IndepIn G T k A) → ∃ v ∈ T, v ∈ C := by
      rintro T ⟨A, hA⟩
      obtain ⟨v, hv, hvC⟩ := hC A ((mem_indepFamily hk).mpr hA.2)
      exact ⟨v, hA.1 hv, hvC⟩
    obtain ⟨v, hv, hvC⟩ := key _ ⟨A, hA⟩
    have hv0 : u v ≠ 0 := Finsupp.mem_support_iff.mp hv
    by_cases hv1 : u v = 1
    · obtain ⟨w, hw, hwC⟩ := key _ (h2 v hv1)
      obtain ⟨hne, hw⟩ := mem_erase.mp hw
      have hw0 : u w ≠ 0 := Finsupp.mem_support_iff.mp hw
      have h3 : ∑ x ∈ {v, w}, u x ≤ weight u C :=
        sum_le_sum_of_subset (by
          intro x
          simp only [mem_insert, mem_singleton]
          rintro (rfl | rfl) <;> assumption)
      rw [sum_pair hne.symm] at h3
      omega
    · have h3 : u v ≤ weight u C := single_le_sum (f := fun x => u x) (fun _ _ => Nat.zero_le _) hvC
      omega

omit [Fintype V] in
/-- Membership in the ordinary square. -/
theorem mem_powerExponents_two {k : ℕ} (hk : 0 < k) (u : V →₀ ℕ) :
    u ∈ powerExponents (indepFamily G k) 2 ↔
      ∃ A B, IndepIn G u.support k A ∧ IndepIn G u.support k B ∧ ∀ v ∈ A, v ∈ B → 2 ≤ u v := by
  constructor
  · rintro ⟨s, hs, h⟩
    rw [Fin.sum_univ_two] at h
    have h' : ∀ v, (if v ∈ s 0 then 1 else 0) + (if v ∈ s 1 then 1 else 0) ≤ u v := fun v => by
      simpa [ind_apply] using h v
    refine ⟨s 0, s 1, ⟨fun v hv => ?_, (mem_indepFamily hk).mp (hs 0)⟩,
      ⟨fun v hv => ?_, (mem_indepFamily hk).mp (hs 1)⟩, fun v h0 h1 => ?_⟩
    · have := h' v; rw [Finsupp.mem_support_iff]; simp only [hv, ite_true] at this; omega
    · have := h' v; rw [Finsupp.mem_support_iff]; simp only [hv, ite_true] at this; omega
    · simpa [h0, h1] using h' v
  · rintro ⟨A, B, hA, hB, h⟩
    refine ⟨![A, B], fun i => ?_, ?_⟩
    · fin_cases i
      · exact (mem_indepFamily hk).mpr hA.2
      · exact (mem_indepFamily hk).mpr hB.2
    · rw [Fin.sum_univ_two]
      intro v
      have h1 : v ∈ A → 1 ≤ u v := fun hv =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hA.1 hv))
      have h2 : v ∈ B → 1 ≤ u v := fun hv =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hB.1 hv))
      have h3 := h v
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.add_apply, ind_apply]
      split_ifs <;> simp_all

omit [Fintype V] in
theorem ind_injective : Function.Injective (ind : Finset V → V →₀ ℕ) := fun s t h => by
  rw [← ind_support s, h, ind_support]

theorem ind_mem_symbolic {k : ℕ} (hk : 0 < k) {s : Finset V} (hs : G.IsIndepSet (s : Set V))
    (hc : #s = k + 1) : ind s ∈ symbolicExponents (indepFamily G k) 2 := by
  rw [mem_symbolicExponents_two hk, ind_support]
  have key : ∀ v ∈ s, IndepIn G (s.erase v) k (s.erase v) := fun v hv =>
    ⟨subset_rfl, hs.mono (by exact_mod_cast erase_subset v s), by
      rw [card_erase_of_mem hv, hc]; rfl⟩
  constructor
  · obtain ⟨v, hv⟩ : s.Nonempty := card_pos.mp (by omega)
    exact ⟨_, (key v hv).mono (erase_subset _ _)⟩
  · intro v hv
    have : v ∈ s := by by_contra h; simp [ind_apply, h] at hv
    exact ⟨_, key v this⟩

/-- The monomials of the independent sets with `k + 1` elements are extra generators. -/
theorem image_subset_extraGenerators {k : ℕ} (hk : 2 ≤ k) :
    ind '' {s | s ∈ independenceComplex G ∧ #s = k + 1} ⊆
      extraGenerators (powerExponents (indepFamily G k) 2)
        (symbolicExponents (indepFamily G k) 2) := by
  have hk0 : 0 < k := by omega
  rintro _ ⟨s, ⟨hs, hc⟩, rfl⟩
  refine ⟨⟨ind_mem_symbolic hk0 hs.2 hc, fun w hw hle => ?_⟩, fun h => ?_⟩
  · obtain ⟨⟨A, hA⟩, h2⟩ := (mem_symbolicExponents_two hk0 w).mp hw
    have hle' : ∀ v, w v ≤ if v ∈ s then 1 else 0 := fun v => ind_apply s v ▸ hle v
    have hsub : w.support ⊆ s := fun v hv => by
      by_contra h
      have := hle' v
      rw [ite_eq_right h] at this
      exact Finsupp.mem_support_iff.mp hv (by omega)
    obtain ⟨v, hv⟩ : A.Nonempty := card_pos.mp (by rw [hA.2.2]; omega)
    have hv1 : w v = 1 := by
      have h1 := hle' v
      have h2 := Finsupp.mem_support_iff.mp (hA.1 hv)
      split_ifs at h1 <;> omega
    obtain ⟨B, hB⟩ := h2 v hv1
    have h3 := card_le_card hB.1
    rw [hB.2.2, card_erase_of_mem (hA.1 hv)] at h3
    have h4 : 0 < #w.support := card_pos.mpr ⟨v, hA.1 hv⟩
    have h5 : w.support = s := eq_of_subset_of_card_le hsub (by omega)
    intro x
    rw [ind_apply]
    split_ifs with hx
    · rw [← h5] at hx
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
    · exact Nat.zero_le _
  · obtain ⟨A, B, hA, hB, h⟩ := (mem_powerExponents_two hk0 _).mp h
    rw [ind_support] at hA hB
    have hd : Disjoint A B := Finset.disjoint_left.mpr fun v h1 h2 => by
      have := h v h1 h2
      rw [ind_apply] at this
      split_ifs at this <;> omega
    have := card_le_card (union_subset hA.1 hB.1)
    rw [card_union_of_disjoint hd, hA.2.2, hB.2.2, hc] at this
    omega

/-- Two independent sets of size `k` inside `T` whose common elements lie in all such sets. -/
def SplitIn (G : SimpleGraph V) (T : Finset V) (k : ℕ) : Prop :=
  ∃ A B, IndepIn G T k A ∧ IndepIn G T k B ∧ ∀ v ∈ A, v ∈ B → ∀ S, IndepIn G T k S → v ∈ S

theorem extraGenerators_eq_iff {k : ℕ} (hk : 2 ≤ k) :
    ind '' {s | s ∈ independenceComplex G ∧ #s = k + 1} =
      extraGenerators (powerExponents (indepFamily G k) 2)
        (symbolicExponents (indepFamily G k) 2) ↔
    ∀ T, (∃ A, IndepIn G T k A) → (¬ ∃ A, IndepIn G T (k + 1) A) → SplitIn G T k := by
  have hk0 : 0 < k := by omega
  constructor
  · intro heq T hT hT1
    classical
    let u : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v =>
      if v ∈ T then (if ∀ S, IndepIn G T k S → v ∈ S then 2 else 1) else 0
    have hu : ∀ v, u v =
      if v ∈ T then (if ∀ S, IndepIn G T k S → v ∈ S then 2 else 1) else 0 := fun _ => rfl
    have hsupp : u.support = T := by
      ext v; rw [Finsupp.mem_support_iff, hu]; split_ifs <;> simp_all
    have huB : u ∈ symbolicExponents (indepFamily G k) 2 := by
      rw [mem_symbolicExponents_two hk0, hsupp]
      refine ⟨hT, fun v hv => ?_⟩
      have h2 : ¬ ∀ S, IndepIn G T k S → v ∈ S := fun h => by
        rw [hu, ite_eq_left h] at hv
        split_ifs at hv; omega
      push Not at h2
      obtain ⟨S, hS, hvS⟩ := h2
      exact ⟨S, fun x hx => mem_erase.mpr ⟨fun h => hvS (h ▸ hx), hS.1 hx⟩, hS.2⟩
    by_cases huA : u ∈ powerExponents (indepFamily G k) 2
    · obtain ⟨A, B, hA, hB, h⟩ := (mem_powerExponents_two hk0 u).mp huA
      rw [hsupp] at hA hB
      refine ⟨A, B, hA, hB, fun v h1 h2 => ?_⟩
      have := h v h1 h2
      rw [hu] at this
      split_ifs at this with h3 h4
      · exact h4
      · omega
      · omega
    · exfalso
      obtain ⟨w, hwu, hw⟩ := exists_minimal_le_of_wellFoundedLT
        (· ∈ symbolicExponents (indepFamily G k) 2) u huB
      have hwA : w ∉ powerExponents (indepFamily G k) 2 := by
        rintro ⟨s, hs, h⟩; exact huA ⟨s, hs, h.trans hwu⟩
      have hmem : w ∈ extraGenerators (powerExponents (indepFamily G k) 2)
        (symbolicExponents (indepFamily G k) 2) := ⟨hw, hwA⟩
      rw [← heq] at hmem
      obtain ⟨s, ⟨hs, hc⟩, rfl⟩ := hmem
      refine hT1 ⟨s, fun v hv => ?_, hs.2, hc⟩
      have h1 := hwu v
      rw [ind_apply, ite_eq_left hv] at h1
      rw [← hsupp, Finsupp.mem_support_iff]
      omega
  · intro h
    refine (image_subset_extraGenerators hk).antisymm ?_
    rintro u ⟨hu, huA⟩
    obtain ⟨h1, h2⟩ := (mem_symbolicExponents_two hk0 u).mp hu.prop
    by_cases h3 : ∃ A, IndepIn G u.support (k + 1) A
    · obtain ⟨s, hs⟩ := h3
      have hle : ind s ≤ u := fun v => by
        rw [ind_apply]
        split_ifs with hv
        · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hs.1 hv))
        · exact Nat.zero_le _
      exact ⟨s, ⟨⟨card_pos.mp (by rw [hs.2.2]; omega), hs.2.1⟩, hs.2.2⟩,
        le_antisymm hle (hu.le_of_le (ind_mem_symbolic hk0 hs.2.1 hs.2.2) hle)⟩
    · exfalso
      obtain ⟨A, B, hA, hB, hAB⟩ := h _ h1 h3
      refine huA ((mem_powerExponents_two hk0 u).mpr ⟨A, B, hA, hB, fun v hvA hvB => ?_⟩)
      have h4 := Finsupp.mem_support_iff.mp (hA.1 hvA)
      by_contra hlt
      obtain ⟨S, hS⟩ := h2 v (by omega)
      have := hAB v hvA hvB S (hS.mono (erase_subset _ _))
      exact notMem_erase v _ (hS.1 this)

/-! ### Induced subgraphs -/

omit [Fintype V] [DecidableEq V] in
theorem indepIn_map {T : Finset V} {k : ℕ} (A : Finset (T : Set V)) :
    IndepIn G T k (A.map (Function.Embedding.subtype _)) ↔
      (G.induce (T : Set V)).IsIndepSet (A : Set (T : Set V)) ∧ #A = k := by
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨fun x hx y hy hne => ?_, by rwa [card_map] at h2⟩
    exact h1 (by simpa using hx) (by simpa using hy) (fun h => hne (Subtype.ext h))
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, ?_, by rwa [card_map]⟩
    · obtain ⟨x, -, rfl⟩ := mem_map.mp hv
      exact x.2
    · intro v hv w hw hne
      obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_coe.mp hv)
      obtain ⟨y, hy, rfl⟩ := mem_map.mp (mem_coe.mp hw)
      exact h1 hx hy (fun h => hne (h ▸ rfl))

omit [Fintype V] in
theorem IndepIn.exists_map {T : Finset V} {k : ℕ} {S : Finset V} (h : IndepIn G T k S) :
    ∃ A : Finset (T : Set V), A.map (Function.Embedding.subtype _) = S := by
  refine ⟨S.subtype (· ∈ (T : Set V)), ?_⟩
  rw [subtype_map]
  exact filter_true_of_mem fun v hv => h.1 hv

theorem indepNum_induce_eq_iff {T : Finset V} {k : ℕ} :
    (G.induce (T : Set V)).indepNum = k ↔
      (∃ A, IndepIn G T k A) ∧ ¬ ∃ A, IndepIn G T (k + 1) A := by
  constructor
  · rintro rfl
    obtain ⟨S, hS⟩ := (G.induce (T : Set V)).exists_isNIndepSet_indepNum
    refine ⟨⟨_, (indepIn_map S).mpr ⟨hS.1, hS.2⟩⟩, ?_⟩
    rintro ⟨A, hA⟩
    obtain ⟨B, rfl⟩ := hA.exists_map
    obtain ⟨h1, h2⟩ := (indepIn_map B).mp hA
    have := h1.card_le_indepNum
    omega
  · rintro ⟨⟨A, hA⟩, h⟩
    obtain ⟨B, rfl⟩ := hA.exists_map
    obtain ⟨h1, h2⟩ := (indepIn_map B).mp hA
    refine le_antisymm ?_ (h2 ▸ h1.card_le_indepNum)
    by_contra hlt
    obtain ⟨S, hS⟩ := (G.induce (T : Set V)).exists_isNIndepSet_indepNum
    obtain ⟨S', hS', hc⟩ := exists_subset_card_eq (s := S) (n := k + 1) (by rw [hS.2]; omega)
    exact h ⟨_, (indepIn_map S').mpr ⟨hS.1.mono (by exact_mod_cast hS'), hc⟩⟩

omit [DecidableEq V] in
theorem isMaximumIndepSet_iff (H : SimpleGraph V) (S : Finset V) :
    H.IsMaximumIndepSet S ↔ H.IsIndepSet (S : Set V) ∧ #S = H.indepNum := by
  constructor
  · exact fun h => ⟨h.1, H.maximumIndepSet_card_eq_indepNum S h⟩
  · exact fun h => ⟨h.1, fun t ht => h.2 ▸ ht.card_le_indepNum⟩

theorem splitAtCore_induce_iff {T : Finset V} {k : ℕ}
    (hk : (G.induce (T : Set V)).indepNum = k) :
    SplitAtCore (G.induce (T : Set V)) ↔ SplitIn G T k := by
  have key : ∀ S : Finset (T : Set V), (G.induce (T : Set V)).IsMaximumIndepSet S ↔
      IndepIn G T k (S.map (Function.Embedding.subtype _)) := fun S => by
    rw [isMaximumIndepSet_iff, hk, indepIn_map]
  constructor
  · rintro ⟨A, B, hA, hB, h⟩
    refine ⟨_, _, (key A).mp hA, (key B).mp hB, fun v hvA hvB S hS => ?_⟩
    obtain ⟨S', rfl⟩ := hS.exists_map
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hvA
    have hxB : x ∈ B := by simpa using hvB
    have : x ∈ core (G.induce (T : Set V)) := h ▸ ⟨hx, hxB⟩
    exact mem_map_of_mem _ (this S' ((key S').mpr hS))
  · rintro ⟨A, B, hA, hB, h⟩
    obtain ⟨A, rfl⟩ := hA.exists_map
    obtain ⟨B, rfl⟩ := hB.exists_map
    refine ⟨A, B, (key A).mpr hA, (key B).mpr hB, ?_⟩
    ext x
    constructor
    · rintro ⟨hxA, hxB⟩ S hS
      have := h x.1 (mem_map_of_mem _ hxA) (mem_map_of_mem _ hxB) _ ((key S).mp hS)
      simpa using this
    · intro hx
      exact ⟨hx A ((key A).mpr hA), hx B ((key B).mpr hB)⟩

/-! ### Bipartite graphs -/

/-- For a vertex class `Y` such that `Y` and its complement are independent, there is a maximum
independent set `A` such that every maximum independent set contains `A \ Y` and is contained in
`A` on `Y`. -/
theorem exists_extreme (H : SimpleGraph V) (Y : Finset V) (hY : H.IsIndepSet (Y : Set V))
    (hX : H.IsIndepSet ((univ \ Y : Finset V) : Set V)) :
    ∃ A, H.IsMaximumIndepSet A ∧ ∀ S, H.IsMaximumIndepSet S →
      (∀ v ∈ A, v ∉ Y → v ∈ S) ∧ ∀ v ∈ S, v ∈ Y → v ∈ A := by
  classical
  have hne : (univ.filter fun S : Finset V => H.IsMaximumIndepSet S).Nonempty := by
    obtain ⟨S, hS⟩ := H.exists_isNIndepSet_indepNum
    exact ⟨S, by simp [isMaximumIndepSet_iff, hS.1, hS.2]⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image _ (fun S => #(S ∩ Y)) hne
  simp only [mem_filter, mem_univ, true_and] at hA hmax
  refine ⟨A, hA, fun S hS => ?_⟩
  -- the two exchanged sets
  have hind : ∀ P Q : Finset V, H.IsIndepSet (P : Set V) → H.IsIndepSet (Q : Set V) →
      H.IsIndepSet (((P ∩ Q) \ Y ∪ (P ∪ Q) ∩ Y : Finset V) : Set V) ∧
      H.IsIndepSet (((P ∪ Q) \ Y ∪ (P ∩ Q) ∩ Y : Finset V) : Set V) := by
    intro P Q hP hQ
    have adj : ∀ x y, H.Adj x y → (x ∈ Y → y ∉ Y) ∧ (x ∉ Y → y ∈ Y) ∧ (x ∈ P → y ∉ P) ∧
        (x ∈ Q → y ∉ Q) := fun x y hxy =>
      ⟨fun h1 h2 => hY h1 h2 hxy.ne hxy,
        fun h1 => by
          by_contra h2
          exact hX (by simpa using h1) (by simpa using h2) hxy.ne hxy,
        fun h1 h2 => hP h1 h2 hxy.ne hxy, fun h1 h2 => hQ h1 h2 hxy.ne hxy⟩
    constructor <;>
    · intro x hx y hy _ hxy
      have h1 := adj x y hxy
      have h2 := adj y x hxy.symm
      simp only [coe_union, coe_sdiff, coe_inter, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff,
        mem_coe] at hx hy
      by_cases hxY : x ∈ Y <;> by_cases hyY : y ∈ Y <;>
        simp only [hxY, hyY, not_true, not_false_iff, and_true, and_false, or_false, false_or,
          true_implies, false_implies, true_and] at hx hy h1 h2 <;> tauto
  obtain ⟨h1, h2⟩ := hind A S hA.1 hS.1
  have hcard : ∀ P : Finset V, #P = #(P \ Y) + #(P ∩ Y) := fun P =>
    (card_sdiff_add_card_inter P Y).symm
  have hc : ∀ P Q : Finset V, #(P \ Y ∪ Q ∩ Y) = #(P \ Y) + #(Q ∩ Y) := fun P Q =>
    card_union_of_disjoint (Finset.disjoint_left.mpr fun v hv hv' =>
      (mem_sdiff.mp hv).2 (mem_inter.mp hv').2)
  have e1 := card_union_add_card_inter (A \ Y) (S \ Y)
  have e2 := card_union_add_card_inter (A ∩ Y) (S ∩ Y)
  rw [← union_sdiff_distrib, show A \ Y ∩ (S \ Y) = (A ∩ S) \ Y by ext; simp; tauto] at e1
  rw [← union_inter_distrib_right, show A ∩ Y ∩ (S ∩ Y) = (A ∩ S) ∩ Y by ext; simp] at e2
  have m1 := hA.2 _ h1
  have m2 := hA.2 _ h2
  have m3 := hA.2 _ hS.1
  have m4 := hS.2 _ hA.1
  rw [hc, hcard A] at m1 m2
  rw [hcard A, hcard S] at m3 m4
  have hS1 : H.IsMaximumIndepSet ((A ∩ S) \ Y ∪ (A ∪ S) ∩ Y) := by
    refine ⟨h1, fun t ht => (hA.2 t ht).trans ?_⟩
    rw [hc, hcard A]; omega
  have m5 := hmax _ hS1
  have e3 : ((A ∩ S) \ Y ∪ (A ∪ S) ∩ Y) ∩ Y = (A ∪ S) ∩ Y := by ext; simp; tauto
  rw [e3] at m5
  have s1 : A ∩ Y = (A ∪ S) ∩ Y :=
    eq_of_subset_of_card_le (inter_subset_inter_right subset_union_left) m5
  have s2 : (A ∩ S) \ Y = A \ Y := by
    refine eq_of_subset_of_card_le (sdiff_subset_sdiff inter_subset_left subset_rfl) ?_
    rw [← s1] at m1 e2
    omega
  constructor
  · intro v hv hvY
    have : v ∈ (A ∩ S) \ Y := s2 ▸ mem_sdiff.mpr ⟨hv, hvY⟩
    exact (mem_inter.mp (mem_sdiff.mp this).1).2
  · intro v hv hvY
    have : v ∈ A ∩ Y := s1 ▸ mem_inter.mpr ⟨mem_union_right _ hv, hvY⟩
    exact (mem_inter.mp this).1

/-- Every finite bipartite graph is split at the core. -/
theorem splitAtCore_of_isBipartite (H : SimpleGraph V) (hH : H.IsBipartite) : SplitAtCore H := by
  obtain ⟨c⟩ := hH
  have hi : ∀ (i : Fin 2) (Y : Finset V), (∀ v ∈ Y, c v = i) → H.IsIndepSet (Y : Set V) :=
    fun i Y hY x hx y hy _ hxy => c.valid hxy ((hY x hx).trans (hY y hy).symm)
  set Y := univ.filter fun v => c v = 0 with hYdef
  have h0 : H.IsIndepSet (Y : Set V) := hi 0 Y fun v hv => (mem_filter.mp hv).2
  have h1 : H.IsIndepSet ((univ \ Y : Finset V) : Set V) := hi 1 _ fun v hv => by
    have : c v ≠ 0 := by simpa [Y] using hv
    omega
  obtain ⟨A, hA, hA'⟩ := exists_extreme H Y h0 h1
  obtain ⟨B, hB, hB'⟩ := exists_extreme H (univ \ Y) h1 (by simpa using h0)
  refine ⟨A, B, hA, hB, ?_⟩
  ext v
  constructor
  · rintro ⟨hvA, hvB⟩ S hS
    by_cases hv : v ∈ Y
    · exact (hB' S hS).1 v hvB (by simpa using hv)
    · exact (hA' S hS).1 v hvA hv
  · exact fun h => ⟨h A hA, h B hB⟩

/-! ### The main statements for graphs -/

section Main

variable (K : Type*) [Field K]

theorem sdefect_skeleton_eq (G : SimpleGraph V) (k : ℕ) :
    sdefect (skeletonIdeal K (independenceComplex G) k) 2 =
      (extraGenerators (powerExponents (indepFamily G k) 2)
        (symbolicExponents (indepFamily G k) 2)).ncard :=
  sdefect_eq_ncard (indepFamily G k) 2

omit [Fintype V] in
theorem fNumber_eq (G : SimpleGraph V) (k : ℕ) :
    fNumber (independenceComplex G) k =
      (ind '' {s | s ∈ independenceComplex G ∧ #s = k + 1}).ncard :=
  (Set.ncard_image_of_injective _ ind_injective).symm

/-- The second symbolic defect of `J_k` is at least the number of independent sets with `k + 1`
elements. -/
theorem fNumber_le_sdefect (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    fNumber (independenceComplex G) k ≤
      sdefect (skeletonIdeal K (independenceComplex G) k) 2 := by
  rw [sdefect_skeleton_eq, fNumber_eq]
  exact Set.ncard_le_ncard (image_subset_extraGenerators hk) (extraGenerators_finite _ _)

/-- Equality holds exactly if all induced subgraphs with independence number `k` are split at the
core. -/
theorem sdefect_eq_fNumber_iff (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    sdefect (skeletonIdeal K (independenceComplex G) k) 2 = fNumber (independenceComplex G) k ↔
      ∀ T : Finset V, (G.induce (T : Set V)).indepNum = k →
        SplitAtCore (G.induce (T : Set V)) := by
  rw [sdefect_skeleton_eq, fNumber_eq]
  have h1 : (extraGenerators (powerExponents (indepFamily G k) 2)
        (symbolicExponents (indepFamily G k) 2)).ncard =
      (ind '' {s | s ∈ independenceComplex G ∧ #s = k + 1}).ncard ↔
      ind '' {s | s ∈ independenceComplex G ∧ #s = k + 1} =
      extraGenerators (powerExponents (indepFamily G k) 2)
        (symbolicExponents (indepFamily G k) 2) :=
    ⟨fun h => Set.eq_of_subset_of_ncard_le (image_subset_extraGenerators hk) h.le
      (extraGenerators_finite _ _), fun h => by rw [h]⟩
  rw [h1, extraGenerators_eq_iff hk]
  constructor
  · intro h T hT
    obtain ⟨h2, h3⟩ := indepNum_induce_eq_iff.mp hT
    exact (splitAtCore_induce_iff hT).mpr (h T h2 h3)
  · intro h T h2 h3
    have hT := indepNum_induce_eq_iff.mpr ⟨h2, h3⟩
    exact (splitAtCore_induce_iff hT).mp (h T hT)

theorem sdefect_eq_fNumber_of_isBipartite (G : SimpleGraph V) (hG : G.IsBipartite) {k : ℕ}
    (hk : 2 ≤ k) :
    sdefect (skeletonIdeal K (independenceComplex G) k) 2 =
      fNumber (independenceComplex G) k :=
  (sdefect_eq_fNumber_iff K G hk).mpr fun T _ =>
    splitAtCore_of_isBipartite _
      (SimpleGraph.Colorable.of_hom (SimpleGraph.Embedding.induce (T : Set V)).toHom hG)

end Main

end HollebenSkeletonQuestions
