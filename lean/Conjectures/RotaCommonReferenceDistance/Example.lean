import Conjectures.RotaCommonReferenceDistance.Sparse
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Relation

/-!
# A sparse family with superlinearly many nonreference elements

In the vector matroid of `ZMod n → K` the row `i` replaces `e_x` by `e_x + e_{x+1}` for the `m`
residues `x = i, …, i + m - 1`.  For `n ≥ 289` and `m = ⌊√n / 17⌋` all hypotheses of the
sparse-dependency theorem hold, although there are `n m` special cells and the dependency digraph
has a directed cycle.
-/

open Set

namespace RotaCommonReferenceDistance

section VectorMatroid

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The matroid of linear independence on a finite-dimensional vector space. -/
def vectorMatroid : Matroid V :=
  (IndepMatroid.ofBddAugment univ (fun I => LinearIndepOn K id I) (linearIndepOn_empty K id)
    (fun _ _ hJ hIJ => hJ.mono hIJ)
    (by
      intro I J hI hJ hlt
      by_contra hh
      push Not at hh
      have hsub : J ⊆ Submodule.span K I := by
        intro e he
        by_cases heI : e ∈ I
        · exact Submodule.subset_span heI
        · by_contra hs
          exact hh e he heI ((linearIndepOn_id_insert heI).2 ⟨hI, hs⟩)
      have fI : I.Finite := LinearIndependent.setFinite hI
      have fJ : J.Finite := LinearIndependent.setFinite hJ
      have := fI.fintype
      have := fJ.fintype
      have h1 := Submodule.finrank_mono (Submodule.span_le.2 hsub)
      rw [finrank_span_set_eq_card hI, finrank_span_set_eq_card hJ] at h1
      rw [encard_eq_coe_toFinset_card, encard_eq_coe_toFinset_card] at hlt
      exact absurd h1 (not_le.2 (by exact_mod_cast hlt)))
    ⟨Module.finrank K V, fun I hI => by
      have := (LinearIndependent.setFinite hI).fintype
      rw [encard_eq_coe_toFinset_card, ← finrank_span_set_eq_card hI]
      exact_mod_cast Submodule.finrank_le _⟩
    (fun _ _ => subset_univ _)).matroid

lemma vectorMatroid_indep {I : Set V} : (vectorMatroid K V).Indep I ↔ LinearIndepOn K id I := by
  simp [vectorMatroid]

lemma vectorMatroid_ground : (vectorMatroid K V).E = univ := rfl

variable {K V} in
lemma mem_vectorMatroid_closure {I : Set V} (hI : LinearIndepOn K id I) {v : V} :
    v ∈ (vectorMatroid K V).closure I ↔ v ∈ Submodule.span K I := by
  rw [((vectorMatroid_indep K V).2 hI).mem_closure_iff', vectorMatroid_indep, vectorMatroid_ground]
  simp only [mem_univ, true_and]
  by_cases h : v ∈ I
  · exact iff_of_true (fun _ => h) (Submodule.subset_span h)
  · rw [linearIndepOn_id_insert h]
    simp [h, hI]

end VectorMatroid

section Family

variable (K : Type*) [Field K] {n : ℕ} [NeZero n]

/-- The `x`-th coordinate vector. -/
def unit (x : ZMod n) : ZMod n → K := Pi.single x 1

/-- The element with label `x` in row `i`: the coordinate vector `e_x`, replaced by
`e_x + e_{x+1}` if `x` is one of the `m` residues from `i` on. -/
def entry (m : ℕ) (i x : ZMod n) : ZMod n → K :=
  if (x - i).val < m then unit K x + unit K (x + 1) else unit K x

omit [NeZero n] in
lemma unit_injective : Function.Injective (unit K : ZMod n → ZMod n → K) := by
  intro x y h
  by_contra hne
  have := congrFun h x
  simp [unit, Pi.single_eq_of_ne hne] at this

lemma linearIndepOn_range_unit : LinearIndepOn K id (range (unit K : ZMod n → ZMod n → K)) := by
  have h : LinearIndependent K (unit K : ZMod n → ZMod n → K) := by
    have := (Pi.basisFun K (ZMod n)).linearIndependent
    convert this using 1
    ext x
    simp [unit]
  exact h.linearIndepOn_id

lemma isBase_range_unit : (vectorMatroid K (ZMod n → K)).IsBase (range (unit K)) := by
  rw [Matroid.isBase_iff_indep_closure_eq]
  refine ⟨(vectorMatroid_indep _ _).2 (linearIndepOn_range_unit K), ?_⟩
  rw [vectorMatroid_ground, eq_univ_iff_forall]
  intro v
  rw [mem_vectorMatroid_closure (linearIndepOn_range_unit K)]
  have h := (Pi.basisFun K (ZMod n)).mem_span v
  convert h using 3
  ext x
  simp [unit]

lemma eRank_vectorMatroid : (vectorMatroid K (ZMod n → K)).eRank = n := by
  rw [← (isBase_range_unit K).encard_eq_eRank, ← image_univ, (unit_injective K).encard_image,
    encard_univ, ENat.card_eq_coe_fintype_card, ZMod.card]

variable {K}

omit [NeZero n] in
lemma unit_add_notMem {x y : ZMod n} (hxy : x ≠ y) :
    unit K x + unit K y ∉ range (unit K : ZMod n → ZMod n → K) := by
  rintro ⟨z, hz⟩
  have h1 := congrFun hz x
  have h2 := congrFun hz y
  simp only [unit, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hxy,
    Pi.single_eq_of_ne hxy.symm, add_zero, zero_add] at h1 h2
  by_cases h : x = z
  · subst h
    simp [Pi.single_eq_of_ne hxy.symm] at h2
  · simp [Pi.single_eq_of_ne h] at h1

/-- The fundamental circuit of `e_x + e_y` consists of this vector, `e_x` and `e_y`. -/
lemma unit_mem_fundCircuit_iff {x y : ZMod n} (hxy : x ≠ y) (z : ZMod n) :
    unit K z ∈ (vectorMatroid K (ZMod n → K)).fundCircuit (unit K x + unit K y)
      (range (unit K)) ↔ z = x ∨ z = y := by
  have hB := isBase_range_unit K (n := n)
  have hcl : unit K x + unit K y ∈ (vectorMatroid K (ZMod n → K)).closure (range (unit K)) := by
    rw [hB.closure_eq]; exact mem_univ _
  rw [Matroid.fundCircuit_eq_sInter hcl, mem_insert_iff,
    or_iff_right (fun h => unit_add_notMem hxy ⟨z, h⟩)]
  have hmem : ∀ J ⊆ range (unit K : ZMod n → ZMod n → K),
      unit K x + unit K y ∈ (vectorMatroid K (ZMod n → K)).closure J ↔
        unit K x + unit K y ∈ Submodule.span K J := fun J hJ =>
    mem_vectorMatroid_closure ((linearIndepOn_range_unit K).mono hJ)
  constructor
  · intro h
    have h1 := h {unit K x, unit K y} ⟨by
        rintro _ (rfl | rfl) <;> exact mem_range_self _, by
        rw [hmem _ (by rintro _ (rfl | rfl) <;> exact mem_range_self _)]
        exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))⟩
    rcases h1 with h1 | h1
    · exact Or.inl (unit_injective K h1)
    · exact Or.inr (unit_injective K h1)
  · rintro hz J ⟨hJ, hJ'⟩
    rw [hmem J hJ] at hJ'
    by_contra hzJ
    have h1 : Submodule.span K J ≤ LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ => K) z) := by
      rw [Submodule.span_le]
      intro v hv
      obtain ⟨w, rfl⟩ := hJ hv
      have hwz : z ≠ w := fun h => hzJ (h ▸ hv)
      simp [unit, Pi.single_eq_of_ne hwz]
    have h2 : (unit K x + unit K y) z = 0 := h1 hJ'
    rcases hz with rfl | rfl
    · simp [unit, Pi.single_eq_of_ne hxy] at h2
    · simp [unit, Pi.single_eq_of_ne hxy.symm] at h2

omit [NeZero n] in
lemma succ_ne {m : ℕ} (hm : m < n) {i x : ZMod n} (h : (x - i).val < m) : x ≠ x + 1 := by
  intro hh
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by simpa using hh
  have h2 := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 n).1 h1)
  omega

omit [NeZero n] in
lemma entry_eq_unit_iff {m : ℕ} (hm : m < n) (i x : ZMod n) :
    entry K m i x = unit K x ↔ ¬ (x - i).val < m := by
  unfold entry
  split_ifs with h
  · simp only [h, not_true_eq_false, iff_false]
    intro hh
    exact unit_add_notMem (succ_ne hm h) ⟨x, hh.symm⟩
  · simp [h]

/-- The entries of a row are distinct and form a base. -/
lemma entry_isBase {m : ℕ} (hm : m < n) (i : ZMod n) :
    Function.Injective (entry K m i) ∧
      (vectorMatroid K (ZMod n → K)).IsBase (range (entry K m i)) := by
  have hB := isBase_range_unit K (n := n)
  refine injective_and_isBase_of_subset_closure hB (by rw [eRank_vectorMatroid, ZMod.card])
    (fun _ => mem_univ _) ?_
  rintro _ ⟨x, rfl⟩
  refine label_mem_closure_of_acyclic hB (unit K) (entry K m i) (fun _ => mem_univ _) ?_ ?_ x
  · intro y
    by_cases h : (y - i).val < m
    · right
      have h1 := succ_ne hm h
      rw [entry, ite_eq_left h]
      exact ⟨unit_add_notMem h1, (unit_mem_fundCircuit_iff h1 y).2 (Or.inl rfl)⟩
    · exact Or.inl ((entry_eq_unit_iff hm i y).2 h)
  · intro S hS hne
    have hS' : ∀ y ∈ S, (y - i).val < m := fun y hy =>
      not_not.1 fun hh => hne y hy ((entry_eq_unit_iff hm i y).2 hh)
    by_cases hc : ∃ y ∈ S, y + 1 ∉ S
    · obtain ⟨y, hy, hy'⟩ := hc
      refine ⟨y, hy, ?_⟩
      have h1 := succ_ne hm (hS' y hy)
      rw [entry, ite_eq_left (hS' y hy)]
      rintro _ hz ⟨z, rfl⟩ hzy
      rcases (unit_mem_fundCircuit_iff h1 z).1 hz with rfl | rfl
      · exact absurd rfl hzy
      · exact ⟨_, hy', rfl⟩
    · push Not at hc
      exfalso
      obtain ⟨y, hy⟩ := hS
      have hall : ∀ k : ℕ, y + k ∈ S := by
        intro k
        induction k with
        | zero => simpa using hy
        | succ k ih => have := hc _ ih; push_cast; rwa [← add_assoc]
      have h1 := hS' _ (hall ((m : ZMod n) + i - y).val)
      rw [ZMod.natCast_val, ZMod.cast_id', id, show y + ((m : ZMod n) + i - y) - i = m by ring,
        ZMod.val_natCast, Nat.mod_eq_of_lt hm] at h1
      exact lt_irrefl _ h1

/-- The exchange labelling of row `i`: the vector `e_x` labels `entry K m i x`. -/
noncomputable def familyLabel (K : Type*) [Field K] {n : ℕ} (m : ℕ) (i : Fin n)
    (v : ZMod n → K) : ZMod n → K :=
  Function.extend (unit K) (entry K m ((i : ℕ) : ZMod n)) id v

omit [NeZero n] in
lemma familyLabel_unit (m : ℕ) (i : Fin n) (x : ZMod n) :
    familyLabel K m i (unit K x) = entry K m ((i : ℕ) : ZMod n) x :=
  (unit_injective K).extend_apply _ _ _

lemma familyLabel_spec {m : ℕ} (hm : m < n) (i : Fin n) :
    IsExchangeLabelling (vectorMatroid K (ZMod n → K)) (range (unit K))
      (range (entry K m ((i : ℕ) : ZMod n))) (familyLabel K m i) := by
  have hB := isBase_range_unit K (n := n)
  have hinj := (entry_isBase (K := K) hm ((i : ℕ) : ZMod n)).1
  have hnot : ∀ x, (x - ((i : ℕ) : ZMod n)).val < m →
      unit K x ∉ range (entry K m ((i : ℕ) : ZMod n)) := by
    rintro x hx ⟨y, hy⟩
    by_cases h : (y - ((i : ℕ) : ZMod n)).val < m
    · rw [entry, ite_eq_left h] at hy
      exact unit_add_notMem (succ_ne hm h) ⟨x, hy.symm⟩
    · rw [(entry_eq_unit_iff hm _ y).2 h] at hy
      exact h (unit_injective K hy ▸ hx)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [familyLabel_unit]
    exact mem_range_self x
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [familyLabel_unit, familyLabel_unit] at h
    rw [hinj h]
  · rintro _ ⟨x, rfl⟩
    exact ⟨unit K x, mem_range_self x, familyLabel_unit m i x⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    rw [familyLabel_unit, entry_eq_unit_iff hm]
    exact fun h => hnot x h hx
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    rw [familyLabel_unit]
    have h : (x - ((i : ℕ) : ZMod n)).val < m := by
      by_contra h
      exact hx ⟨x, (entry_eq_unit_iff hm _ x).2 h⟩
    have h1 := succ_ne hm h
    have h2 := unit_add_notMem (K := K) h1
    rw [entry, ite_eq_left h]
    refine hB.exchange_isBase_of_indep h2 ?_
    rw [insert_sdiff_singleton_comm (fun hh => h2 ⟨x, hh.symm⟩),
      ← hB.indep.mem_fundCircuit_iff (by rw [hB.closure_eq]; exact mem_univ _) h2]
    exact (unit_mem_fundCircuit_iff h1 x).2 (Or.inl rfl)

omit [NeZero n] in
lemma special_family_iff {m : ℕ} (hm : m < n) (i : Fin n) (x : ZMod n) :
    Special (range (unit K)) (familyLabel K m) (i, unit K x) ↔
      (x - ((i : ℕ) : ZMod n)).val < m := by
  unfold Special
  dsimp only
  rw [familyLabel_unit, Ne, entry_eq_unit_iff hm, not_not]
  exact and_iff_right (mem_range_self x)

lemma ncard_val_lt {m : ℕ} (hm : m < n) : {y : ZMod n | y.val < m}.ncard = m := by
  have h : {y : ZMod n | y.val < m} = (fun k : ℕ => (k : ZMod n)) '' Iio m := by
    ext y
    constructor
    · intro hy; exact ⟨y.val, hy, by simp⟩
    · rintro ⟨k, hk, rfl⟩
      have hk : k < m := hk
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hk.trans hm)] using hk
  rw [h, InjOn.ncard_image, ← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]
  intro a ha b hb hab
  have ha : a < m := ha
  have hb : b < m := hb
  have := congrArg ZMod.val hab
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (ha.trans hm), Nat.mod_eq_of_lt (hb.trans hm)]
    using this

lemma ncard_preimage_val_lt {X : Type*} {m : ℕ} (hm : m < n) {g : X → ZMod n}
    (hg : Function.Bijective g) : {t | (g t).val < m}.ncard = m := by
  have h := ncard_preimage_of_injective_subset_range (s := {y : ZMod n | y.val < m}) hg.1
    (by rw [hg.2.range_eq]; exact subset_univ _)
  rw [ncard_val_lt hm] at h
  exact h

lemma natCast_fin_bijective : Function.Bijective fun i : Fin n => ((i : ℕ) : ZMod n) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨fun x => ⟨⟨x.val, x.val_lt⟩, by simp⟩, by simp [ZMod.card]⟩

/-- **The sparse family for `m < n`.**  The `i`-th row consists of the vectors
`entry K m i x`.  Every row is a base with exchange labelling `familyLabel K m i`, every row and
every label has exactly `m` special cells, all outdegrees are at most `m`, and there are `n m`
special cells.  For `m > 0` the dependency digraph has a directed cycle. -/
theorem sparse_family_spec {m : ℕ} (hm : m < n) :
    (∀ i : Fin n, (vectorMatroid K (ZMod n → K)).IsBase (range (entry K m ((i : ℕ) : ZMod n)))) ∧
    (∀ i : Fin n, IsExchangeLabelling (vectorMatroid K (ZMod n → K)) (range (unit K))
      (range (entry K m ((i : ℕ) : ZMod n))) (familyLabel K m i)) ∧
    (∀ i : Fin n, {v | Special (range (unit K)) (familyLabel K m) (i, v)}.ncard = m) ∧
    (∀ v ∈ range (unit K),
      {i : Fin n | Special (range (unit K)) (familyLabel K m) (i, v)}.ncard = m) ∧
    (∀ c : Fin n × (ZMod n → K), {c' | Arc (vectorMatroid K (ZMod n → K)) (range (unit K))
      (familyLabel K m) c c'}.ncard ≤ m) ∧
    {c : Fin n × (ZMod n → K) | Special (range (unit K)) (familyLabel K m) c}.ncard = n * m ∧
    (0 < m → ∃ c : Fin n × (ZMod n → K), Relation.TransGen
      (Arc (vectorMatroid K (ZMod n → K)) (range (unit K)) (familyLabel K m)) c c) := by
  have hlabel : ∀ v ∈ range (unit K : ZMod n → ZMod n → K),
      {i : Fin n | Special (range (unit K)) (familyLabel K m) (i, v)}.ncard = m := by
    rintro _ ⟨x, rfl⟩
    simp only [special_family_iff hm]
    exact ncard_preimage_val_lt hm
      (g := fun i : Fin n => x - ((i : ℕ) : ZMod n))
      ((Equiv.subLeft x).bijective.comp natCast_fin_bijective)
  refine ⟨fun i => (entry_isBase hm _).2, familyLabel_spec hm, fun i => ?_, hlabel, fun c => ?_,
    ?_, fun hm0 => ?_⟩
  · have h : {v | Special (range (unit K)) (familyLabel K m) (i, v)} =
        unit K '' {x | (x - ((i : ℕ) : ZMod n)).val < m} := by
      ext v
      constructor
      · intro hv
        obtain ⟨x, rfl⟩ := hv.1
        exact ⟨x, (special_family_iff hm i x).1 hv, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact (special_family_iff hm i x).2 hx
    rw [h, ncard_image_of_injective _ (unit_injective K)]
    exact ncard_preimage_val_lt hm (Equiv.subRight ((i : ℕ) : ZMod n)).bijective
  · by_cases hc : Special (range (unit K)) (familyLabel K m) c
    · obtain ⟨i, v⟩ := c
      obtain ⟨x, rfl⟩ := hc.1
      have hx := (special_family_iff hm i x).1 hc
      have h1 := succ_ne hm hx
      refine le_trans ?_ (hlabel (unit K (x + 1)) (mem_range_self _)).le
      refine le_trans (ncard_le_ncard (t := (fun j => (j, unit K (x + 1))) ''
        {j : Fin n | Special (range (unit K)) (familyLabel K m) (j, unit K (x + 1))}) ?_
        (toFinite _)) (ncard_image_le (toFinite _))
      rintro ⟨j, w⟩ ⟨_, hj, _, hne, hw⟩
      obtain ⟨y, rfl⟩ := hj.1
      dsimp only at hw hne
      rw [familyLabel_unit, entry, ite_eq_left hx, unit_mem_fundCircuit_iff h1] at hw
      rcases hw with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨j, hj, rfl⟩
    · have h : {c' | Arc (vectorMatroid K (ZMod n → K)) (range (unit K)) (familyLabel K m) c c'} =
          ∅ := by
        ext c'
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hc h.1
      rw [h, ncard_empty]
      exact Nat.zero_le _
  · have h : {c : Fin n × (ZMod n → K) | Special (range (unit K)) (familyLabel K m) c} =
        (fun p : Fin n × ZMod n => (p.1, unit K (((p.1 : ℕ) : ZMod n) + p.2))) ''
          (univ ×ˢ {y | y.val < m}) := by
      ext ⟨i, v⟩
      constructor
      · intro hv
        obtain ⟨x, rfl⟩ := hv.1
        exact ⟨(i, x - ((i : ℕ) : ZMod n)), ⟨mem_univ _, (special_family_iff hm i x).1 hv⟩,
          by simp⟩
      · rintro ⟨⟨j, y⟩, ⟨_, hy⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact (special_family_iff hm _ _).2 (by simpa using hy)
    rw [h, ncard_image_of_injective, ncard_prod, ncard_val_lt hm, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    rintro ⟨i, y⟩ ⟨j, z⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    dsimp only at h1 h2
    subst h1
    rw [add_left_cancel (unit_injective K h2)]
  · let ρ : ZMod n → Fin n := fun x => ⟨x.val, x.val_lt⟩
    have hρ : ∀ x, (((ρ x : Fin n) : ℕ) : ZMod n) = x := fun x => by simp [ρ]
    have hs : ∀ x, Special (range (unit K)) (familyLabel K m) (ρ x, unit K x) := fun x => by
      rw [special_family_iff hm, hρ, sub_self, ZMod.val_zero]
      exact hm0
    have hstep : ∀ x, Arc (vectorMatroid K (ZMod n → K)) (range (unit K)) (familyLabel K m)
        (ρ x, unit K x) (ρ (x + 1), unit K (x + 1)) := by
      intro x
      have h0 : (x - x).val < m := by rw [sub_self, ZMod.val_zero]; exact hm0
      have h1 := succ_ne hm h0
      refine ⟨hs x, hs (x + 1), fun h => h1 ?_, fun h => h1 (unit_injective K h), ?_⟩
      · exact (hρ x).symm.trans
          ((congrArg (fun j : Fin n => ((j : ℕ) : ZMod n)) h).trans (hρ _))
      · dsimp only
        rw [familyLabel_unit, hρ, entry, ite_eq_left h0, unit_mem_fundCircuit_iff h1]
        exact Or.inr rfl
    have hwalk : ∀ k : ℕ, Relation.TransGen (Arc (vectorMatroid K (ZMod n → K)) (range (unit K))
        (familyLabel K m)) (ρ 0, unit K 0)
        (ρ ((k + 1 : ℕ) : ZMod n), unit K ((k + 1 : ℕ) : ZMod n)) := by
      intro k
      induction k with
      | zero => simpa using Relation.TransGen.single (hstep 0)
      | succ k ih =>
        have := ih.tail (hstep _)
        rwa [← Nat.cast_succ] at this
    have h := hwalk (n - 1)
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_self] at h
    exact ⟨_, h⟩

omit [NeZero n] in
/-- For `m = ⌊√n / 17⌋` the numerical hypothesis of the sparse-dependency theorem holds with
`D = m`, and `n m` has order `n ^ (3 / 2)`. -/
theorem sparse_family_numbers (hn : 289 ≤ n) :
    0 < ⌊√(n : ℝ) / 17⌋₊ ∧ ⌊√(n : ℝ) / 17⌋₊ < n ∧
      (256 * ⌊√(n : ℝ) / 17⌋₊ + 4) * ⌊√(n : ℝ) / 17⌋₊ ≤ n ∧
      (n : ℝ) * √n / 34 ≤ (n * ⌊√(n : ℝ) / 17⌋₊ : ℕ) ∧
      ((n * ⌊√(n : ℝ) / 17⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) * √n / 17 := by
  obtain ⟨m, hmdef⟩ : ∃ m, m = ⌊√(n : ℝ) / 17⌋₊ := ⟨_, rfl⟩
  have hn' : (289 : ℝ) ≤ n := by exact_mod_cast hn
  have hs2 : √(n : ℝ) * √n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hs0 : (17 : ℝ) ≤ √n := by
    rw [show (17 : ℝ) = √(17 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : (m : ℝ) ≤ √n / 17 := hmdef ▸ Nat.floor_le (by positivity)
  have h2 : √(n : ℝ) / 17 < m + 1 := hmdef ▸ Nat.lt_floor_add_one _
  have h3 : 0 < m := hmdef ▸ Nat.floor_pos.2 (by linarith)
  have h3' : (1 : ℝ) ≤ m := by exact_mod_cast h3
  have h4 : (17 * (m : ℝ)) * (17 * m) ≤ n := by
    rw [← hs2]
    have : 17 * (m : ℝ) ≤ √n := by linarith
    gcongr
  have h5 : (256 * m + 4) * m ≤ n := by
    have : (256 * (m : ℝ) + 4) * m ≤ n := by nlinarith
    exact_mod_cast this
  rw [← hmdef]
  refine ⟨h3, by nlinarith, h5, ?_, ?_⟩
  · push_cast
    rw [mul_div_assoc]
    gcongr
    linarith
  · push_cast
    rw [mul_div_assoc]
    gcongr

/-- For `n ≥ 289` and `m = ⌊√n / 17⌋` the sparse-dependency theorem applies to the family, which
has `n m` special cells. -/
theorem sparse_family_decomposes (hn : 289 ≤ n) :
    ∃ T : Fin n → Fin n → ZMod n → K, IsTransversalDecomposition (vectorMatroid K (ZMod n → K))
      (fun i : Fin n => range (entry K ⌊√(n : ℝ) / 17⌋₊ ((i : ℕ) : ZMod n))) T := by
  obtain ⟨_, h1, h2, _, _⟩ := sparse_family_numbers hn
  obtain ⟨hb, hl, hr, _, hd, _, _⟩ := sparse_family_spec (K := K) h1
  exact exists_isTransversalDecomposition_of_sparse _ n (eRank_vectorMatroid K) _
    (isBase_range_unit K) _ hb _ hl _ _ (fun i => (hr i).le) hd (Or.inr h2)

end Family

end RotaCommonReferenceDistance
