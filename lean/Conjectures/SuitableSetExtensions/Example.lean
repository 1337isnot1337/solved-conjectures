import Conjectures.SuitableSetExtensions.Basic
import Conjectures.SuitableSetExtensions.Sparse
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# The group without a suitable set: Theorem 1

`SparseGroup y` is the group `G` of the written proof, for sets `y α ⊆ ω` with `α < 𝔟`. An element
is a pair of finitely supported functions with values in `ZMod 2`, that is, of a finite set
`h ⊆ 𝔟` and a finite set `n ⊆ ω`, written multiplicatively. Its topology is induced by the
injective map `(h, n) ↦ (h, Y_h ∆ n)` to the product of copies of `ZMod 2`, so it is the subgroup
of `𝒫(𝔟) × 𝒫(ω)` in the written proof.
-/

open Cardinal Set Filter Topology Pointwise OrderedGroupSuitableSets

namespace SuitableSetExtensions

/-! ### The `Δ`-system lemma -/

/-- **Δ-system lemma** for a regular uncountable cardinal `κ`. -/
theorem delta_system {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) {ι α : Type}
    [DecidableEq α] (F : ι → Finset α) {A : Set ι} (hA : κ ≤ #A) :
    ∃ B ⊆ A, κ ≤ #B ∧ ∃ R : Finset α, ∀ i ∈ B, ∀ j ∈ B, i ≠ j → F i ∩ F j = R := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, κ ≤ #{i | i ∈ A ∧ (F i).card = n} := by
    by_contra hcon
    push Not at hcon
    have h1 := (card_iUnion_lt_iff_forall_of_isRegular hκ (by simpa using hκ0)).2 hcon
    refine (h1.trans_le hA).not_ge (mk_le_mk_of_subset fun i hi => ?_)
    exact mem_iUnion.2 ⟨_, hi, rfl⟩
  suffices key : ∀ (n : ℕ) (F : ι → Finset α) (A : Set ι), κ ≤ #A → (∀ i ∈ A, (F i).card = n) →
      ∃ B ⊆ A, κ ≤ #B ∧ ∃ R : Finset α, ∀ i ∈ B, ∀ j ∈ B, i ≠ j → F i ∩ F j = R by
    obtain ⟨B, hB, hBu, R, hR⟩ := key n F _ hn fun i hi => hi.2
    exact ⟨B, hB.trans fun i hi => hi.1, hBu, R, hR⟩
  intro n
  induction n with
  | zero =>
    intro F A hA hc
    exact ⟨A, subset_rfl, hA, ∅, fun i hi j _ _ => by
      rw [Finset.card_eq_zero.1 (hc i hi)]; simp⟩
  | succ n ih =>
    intro F A hA hc
    by_cases hx : ∃ x, κ ≤ #{i | i ∈ A ∧ x ∈ F i}
    · obtain ⟨x, hx⟩ := hx
      obtain ⟨B, hBA, hB, R, hR⟩ := ih (fun i => (F i).erase x) _ hx
        (fun i hi => by rw [Finset.card_erase_of_mem hi.2, hc i hi.1]; rfl)
      refine ⟨B, hBA.trans (fun i hi => hi.1), hB, insert x R, fun i hi j hj hij => ?_⟩
      rw [← hR i hi j hj hij, Finset.insert_inter_distrib, Finset.insert_erase (hBA hi).2,
        Finset.insert_erase (hBA hj).2]
    · push Not at hx
      -- a maximal disjoint subfamily is large
      obtain ⟨M, hM⟩ := zorn_subset
        {B : Set ι | B ⊆ A ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (F i) (F j)} (by
          intro c hc hchain
          refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩,
            fun s hs => subset_sUnion_of_mem hs⟩
          rintro i ⟨s₁, h₁, hi⟩ j ⟨s₂, h₂, hj⟩ hij
          rcases hchain.total h₁ h₂ with h | h
          · exact (hc h₂).2 i (h hi) j hj hij
          · exact (hc h₁).2 i hi j (h hj) hij)
      refine ⟨M, hM.prop.1, ?_, ∅, fun i hi j hj hij =>
        Finset.disjoint_iff_inter_eq_empty.1 (hM.prop.2 i hi j hj hij)⟩
      by_contra hMs
      push Not at hMs
      have hC : #(⋃ i ∈ M, (F i : Set α)) < κ :=
        (card_biUnion_lt_iff_forall_of_isRegular hκ hMs).2 fun i _ =>
          (lt_aleph0_iff_finite.2 (F i).finite_toSet).trans hκ0
      have hBad : #(⋃ x ∈ ⋃ i ∈ M, (F i : Set α), {i | i ∈ A ∧ x ∈ F i}) < κ :=
        (card_biUnion_lt_iff_forall_of_isRegular hκ hC).2 fun x _ => hx x
      obtain ⟨i, hiA, hi⟩ : ∃ i ∈ A,
          i ∉ M ∪ ⋃ x ∈ ⋃ i ∈ M, (F i : Set α), {i | i ∈ A ∧ x ∈ F i} := by
        by_contra h
        push Not at h
        refine hA.not_gt ((mk_le_mk_of_subset h).trans_lt ?_)
        exact (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.aleph0_le hMs hBad)
      have hdisj : ∀ j ∈ M, Disjoint (F i) (F j) := by
        intro j hj
        rw [Finset.disjoint_left]
        intro y hyi hyj
        exact hi (.inr (mem_biUnion (x := y) (mem_biUnion hj hyj) ⟨hiA, hyi⟩))
      have hins : insert i M ∈
          {B : Set ι | B ⊆ A ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (F i) (F j)} := by
        refine ⟨insert_subset hiA hM.prop.1, ?_⟩
        rintro a (rfl | ha) b (rfl | hb) hab
        · exact absurd rfl hab
        · exact hdisj b hb
        · exact (hdisj a ha).symm
        · exact hM.prop.2 a ha b hb hab
      exact hi (.inl (hM.2 hins (subset_insert _ _) (mem_insert _ _)))

/-! ### The group -/

/-- The homomorphism that maps a finite set `h` of ordinals below `𝔟` to the symmetric difference
`Y_h`, where sets are functions with values in `ZMod 2`. -/
noncomputable def Y (y : Idx → Set ℕ) : (Idx →₀ ZMod 2) →+ (ℕ → ZMod 2) :=
  (Finsupp.linearCombination (ZMod 2) fun α => (y α).indicator 1).toAddMonoidHom

/-- The group `G` of the written proof. -/
def SparseGroup (_ : Idx → Set ℕ) : Type := Multiplicative ((Idx →₀ ZMod 2) × (ℕ →₀ ZMod 2))

namespace SparseGroup

variable {y : Idx → Set ℕ}

noncomputable instance : CommGroup (SparseGroup y) :=
  inferInstanceAs (CommGroup (Multiplicative ((Idx →₀ ZMod 2) × (ℕ →₀ ZMod 2))))

/-- The element `(h, Y_h ∆ n)` of `G`. -/
def mk (h : Idx →₀ ZMod 2) (n : ℕ →₀ ZMod 2) : SparseGroup y := Multiplicative.ofAdd (h, n)

/-- The finite set `h` of an element `(h, Y_h ∆ n)`. -/
def fst (x : SparseGroup y) : Idx →₀ ZMod 2 := (Multiplicative.toAdd x).1

/-- The finite set `n` of an element `(h, Y_h ∆ n)`. -/
def fin (x : SparseGroup y) : ℕ →₀ ZMod 2 := (Multiplicative.toAdd x).2

/-- The second component `Y_h ∆ n` of an element `(h, Y_h ∆ n)`. -/
noncomputable def snd (x : SparseGroup y) : ℕ → ZMod 2 := Y y x.fst + x.fin

@[simp] theorem fst_mk (h n) : (mk h n : SparseGroup y).fst = h := rfl
@[simp] theorem fin_mk (h n) : (mk h n : SparseGroup y).fin = n := rfl
theorem snd_mk (h n) : (mk h n : SparseGroup y).snd = Y y h + n := rfl
@[simp] theorem fst_one : (1 : SparseGroup y).fst = 0 := rfl
@[simp] theorem fin_one : (1 : SparseGroup y).fin = 0 := rfl
@[simp] theorem snd_one : (1 : SparseGroup y).snd = 0 := by simp [snd]
@[simp] theorem fst_mul (x x' : SparseGroup y) : (x * x').fst = x.fst + x'.fst := rfl
@[simp] theorem fin_mul (x x' : SparseGroup y) : (x * x').fin = x.fin + x'.fin := rfl
theorem mk_mul (h n h' n') : (mk h n * mk h' n' : SparseGroup y) = mk (h + h') (n + n') := rfl

theorem snd_mul (x x' : SparseGroup y) : (x * x').snd = x.snd + x'.snd := by
  simp only [snd, fst_mul, fin_mul, map_add, Finsupp.coe_add]
  exact add_add_add_comm _ _ _ _

@[ext] theorem ext {x x' : SparseGroup y} (h1 : x.fst = x'.fst) (h2 : x.fin = x'.fin) : x = x' :=
  Prod.ext h1 h2

theorem mul_self (x : SparseGroup y) : x * x = 1 := by
  have h (I : Type) (f : I →₀ ZMod 2) : f + f = 0 := by
    ext i
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  exact ext (h _ _) (h _ _)

/-- The embedding `(h, n) ↦ (h, Y_h ∆ n)` in the product. -/
noncomputable def pair (x : SparseGroup y) : (Idx → ZMod 2) × (ℕ → ZMod 2) := (⇑x.fst, x.snd)

theorem pair_injective : Function.Injective (pair (y := y)) := by
  intro x x' h
  have h2 : x.fst = x'.fst := DFunLike.coe_injective (Prod.ext_iff.1 h).1
  have h3 : Y y x.fst + x.fin = Y y x'.fst + x'.fin := (Prod.ext_iff.1 h).2
  rw [h2, add_right_inj] at h3
  exact ext h2 (DFunLike.coe_injective h3)

noncomputable instance : TopologicalSpace (SparseGroup y) :=
  TopologicalSpace.induced pair inferInstance

theorem isInducing_pair : IsInducing (pair (y := y)) := ⟨rfl⟩

theorem inv_eq (x : SparseGroup y) : x⁻¹ = x := inv_eq_of_mul_eq_one_left (mul_self x)

instance : IsTopologicalGroup (SparseGroup y) where
  continuous_mul := by
    rw [isInducing_pair.continuous_iff]
    have h : (pair ∘ fun p : SparseGroup y × SparseGroup y => p.1 * p.2) =
        fun p => pair p.1 + pair p.2 := by
      ext p : 1
      exact Prod.ext rfl (snd_mul _ _)
    rw [h]
    exact (isInducing_pair.continuous.comp continuous_fst).add
      (isInducing_pair.continuous.comp _root_.continuous_snd)
  continuous_inv := by
    simp only [inv_eq]
    exact continuous_id

instance : T2Space (SparseGroup y) :=
  T2Space.of_injective_continuous pair_injective isInducing_pair.continuous

theorem continuous_fst_apply (α : Idx) : Continuous fun x : SparseGroup y => x.fst α :=
  (continuous_apply α).comp (continuous_fst.comp isInducing_pair.continuous)

theorem continuous_snd : Continuous fun x : SparseGroup y => x.snd :=
  _root_.continuous_snd.comp isInducing_pair.continuous

theorem mem_nhds_iff {x : SparseGroup y} {V : Set (SparseGroup y)} : V ∈ 𝓝 x ↔
    ∃ (F : Finset Idx) (k : ℕ), ∀ x' : SparseGroup y, (∀ α ∈ F, x'.fst α = x.fst α) →
      (∀ j < k, x'.snd j = x.snd j) → x' ∈ V := by
  constructor
  · intro hV
    rw [isInducing_pair.nhds_eq_comap, mem_comap] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    rw [pair, nhds_prod_eq, mem_prod_iff] at hW
    obtain ⟨A, hA, B, hB, hAB⟩ := hW
    rw [nhds_pi, Filter.mem_pi'] at hA hB
    obtain ⟨F, t, ht, htA⟩ := hA
    obtain ⟨K, u, hu, huB⟩ := hB
    refine ⟨F, K.sup id + 1, fun x' h1 h2 => hWV (hAB (mk_mem_prod (htA fun α hα => ?_)
      (huB fun j hj => ?_)))⟩
    · change x'.fst α ∈ t α
      rw [h1 α hα]
      exact mem_of_mem_nhds (ht α)
    · change x'.snd j ∈ u j
      rw [h2 j (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))]
      exact mem_of_mem_nhds (hu j)
  · rintro ⟨F, k, h⟩
    have h1 : ∀ᶠ x' in 𝓝 x, ∀ α ∈ F, x'.fst α = x.fst α := by
      rw [Filter.eventually_all_finset]
      exact fun α _ => (continuous_fst_apply α).continuousAt.preimage_mem_nhds
        (mem_nhds_discrete.2 (show x.fst α ∈ {a | a = x.fst α} from rfl))
    have h2 : ∀ᶠ x' in 𝓝 x, ∀ j ∈ Finset.range k, x'.snd j = x.snd j := by
      rw [Filter.eventually_all_finset]
      exact fun j _ => ((continuous_apply j).comp continuous_snd).continuousAt.preimage_mem_nhds
        (mem_nhds_discrete.2 (show x.snd j ∈ {a | a = x.snd j} from rfl))
    filter_upwards [h1, h2] with x' h3 h4
    exact h x' h3 fun j hj => h4 j (Finset.mem_range.2 hj)

/-! ### Finite sets as functions -/

/-- The function with values in `ZMod 2` that corresponds to a finite set. -/
noncomputable def one {I : Type} (A : Finset I) : I →₀ ZMod 2 := ∑ i ∈ A, Finsupp.single i 1

theorem one_apply {I : Type} [DecidableEq I] (A : Finset I) (i : I) :
    one A i = if i ∈ A then 1 else 0 := by
  simp [one, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a; decide

theorem one_support {I : Type} (f : I →₀ ZMod 2) : one f.support = f := by
  classical
  ext i
  rw [one_apply]
  split_ifs with h
  · exact (eq_one_of_ne_zero (Finsupp.mem_support_iff.1 h)).symm
  · exact (Finsupp.notMem_support_iff.1 h).symm

/-- `Y` agrees with the symmetric difference `oddSet`. -/
theorem Y_one_ne_zero_iff (d : Finset Idx) (k : ℕ) : Y y (one d) k ≠ 0 ↔ k ∈ oddSet y d := by
  classical
  have h : Y y (one d) k = ((d.filter fun α => k ∈ y α).card : ZMod 2) := by
    simp only [Y, one, LinearMap.toAddMonoidHom_coe, map_sum, Finsupp.linearCombination_single,
      one_smul, Finset.sum_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hk : k ∈ y α <;> simp [hk]
  rw [h, ZMod.natCast_ne_zero_iff_odd]
  change _ ↔ Odd _
  convert Iff.rfl

/-! ### Properties of the group -/

/-- `|G| = 𝔟`. -/
theorem mk_eq : #(SparseGroup y) = boundingNumber := by
  have h0 : #Idx = boundingNumber := by rw [mk_toType, card_ord]
  have : Infinite Idx := infinite_iff.2 (h0 ▸ aleph0_lt_boundingNumber.le)
  have : Nontrivial (ZMod 2) := ⟨0, 1, by decide⟩
  have h1 : #(Idx →₀ ZMod 2) = boundingNumber := by
    rw [mk_finsupp_of_infinite, h0]
    exact max_eq_left ((mk_le_aleph0 (α := ZMod 2)).trans aleph0_lt_boundingNumber.le)
  change #((Idx →₀ ZMod 2) × (ℕ →₀ ZMod 2)) = _
  rw [mk_prod, lift_id, lift_id, h1]
  exact mul_eq_left aleph0_lt_boundingNumber.le (mk_le_aleph0.trans aleph0_lt_boundingNumber.le)
    (mk_ne_zero _)

/-- `G` is precompact. -/
theorem precompact {U : Set (SparseGroup y)} (hU : U ∈ 𝓝 1) :
    ∃ A : Set (SparseGroup y), A.Finite ∧ A * U = Set.univ := by
  obtain ⟨F, k, h⟩ := mem_nhds_iff.1 hU
  let q : SparseGroup y → (F → ZMod 2) × (Fin k → ZMod 2) :=
    fun x => (fun α => x.fst α, fun j => x.snd j)
  have hq : (range q).Finite := toFinite _
  choose! f hf using fun (z) (hz : z ∈ range q) => hz
  refine ⟨f '' range q, hq.image f, eq_univ_of_forall fun x => ?_⟩
  refine ⟨f (q x), ⟨_, ⟨x, rfl⟩, rfl⟩, f (q x) * x, ?_, by simp [← mul_assoc, mul_self]⟩
  have h1 := hf (q x) ⟨x, rfl⟩
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  refine h _ (fun α hα => ?_) fun j hj => ?_
  · have h3 : (f (q x)).fst α = x.fst α := congrFun (Prod.ext_iff.1 h1).1 ⟨α, hα⟩
    rw [fst_mul, Finsupp.add_apply, h3, h2]
    rfl
  · have h3 : (f (q x)).snd j = x.snd j := congrFun (Prod.ext_iff.1 h1).2 ⟨j, hj⟩
    rw [snd_mul, Pi.add_apply, h3, h2, snd_one]
    rfl

/-- The subspaces `G_{k,a}` of the written proof are discrete. -/
theorem discrete_piece (k : ℕ) (a : ℕ →₀ ZMod 2) :
    DiscreteTopology {x : SparseGroup y | x.fst.support.card = k ∧ x.fin = a} := by
  rw [discreteTopology_subtype_iff']
  rintro x ⟨hx, hxa⟩
  have h1 : {x' : SparseGroup y | ∀ α ∈ x.fst.support, x'.fst α = x.fst α} ∈ 𝓝 x :=
    mem_nhds_iff.2 ⟨x.fst.support, 0, fun x' h _ => h⟩
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 h1
  refine ⟨U, hUo, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hxU, hx, hxa⟩)⟩
  rintro x' ⟨hx', hx'k, hx'a⟩
  have h2 : x.fst.support ⊆ x'.fst.support := fun α hα => by
    rw [Finsupp.mem_support_iff, hU hx' α hα]
    exact Finsupp.mem_support_iff.1 hα
  have h3 := Finset.eq_of_subset_of_card_le h2 (hx'k.trans hx.symm).le
  exact ext (by rw [← one_support x'.fst, ← h3, one_support]) (hx'a.trans hxa.symm)

/-- `G` is a union of countably many discrete subspaces. -/
theorem exists_discrete_cover : ∃ D : ℕ → Set (SparseGroup y),
    (∀ n, DiscreteTopology (D n)) ∧ ⋃ n, D n = Set.univ := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ × (ℕ →₀ ZMod 2))
  refine ⟨fun n => {x | x.fst.support.card = (f n).1 ∧ x.fin = (f n).2},
    fun n => discrete_piece _ _, eq_univ_of_forall fun x => mem_iUnion.2 ?_⟩
  obtain ⟨n, hn⟩ := hf (x.fst.support.card, x.fin)
  exact ⟨n, by simp [hn]⟩

variable (y) in
/-- The subgroup `N` of all `(∅, n)`. -/
def N : Subgroup (SparseGroup y) where
  carrier := {x | x.fst = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    have ha : a.fst = 0 := ha
    have hb : b.fst = 0 := hb
    change (a * b).fst = 0
    rw [fst_mul, ha, hb, add_zero]
  inv_mem' {a} ha := by rwa [inv_eq_of_mul_eq_one_left (mul_self a)]

theorem mem_N {x : SparseGroup y} : x ∈ N y ↔ x.fst = 0 := Iff.rfl

theorem isClosed_N : IsClosed (N y : Set (SparseGroup y)) := by
  have : (N y : Set (SparseGroup y)) = ⋂ α, {x | x.fst α = 0} := by
    ext x
    rw [mem_iInter]
    exact DFunLike.ext_iff
  rw [this]
  exact isClosed_iInter fun α => isClosed_singleton.preimage (continuous_fst_apply α)

instance : Countable (N y) :=
  Function.Injective.countable (f := fun x : N y => x.1.fin) fun a b h =>
    Subtype.ext (ext ((mem_N.1 a.2).trans (mem_N.1 b.2).symm) h)

instance : TopologicalSpace.MetrizableSpace (N y) := by
  have h2 : IsInducing fun x : N y => x.1.snd := by
    refine IsInducing.of_comp (g := fun z : ℕ → ZMod 2 => ((0 : Idx → ZMod 2), z))
      (continuous_snd.comp continuous_subtype_val) (by fun_prop) ?_
    convert isInducing_pair.comp IsInducing.subtypeVal using 1
    ext x : 1
    exact Prod.ext (congrArg DFunLike.coe (mem_N.1 x.2)).symm rfl
  exact IsEmbedding.metrizableSpace ⟨h2, fun a b h => Subtype.ext (pair_injective
    (Prod.ext (congrArg DFunLike.coe ((mem_N.1 a.2).trans (mem_N.1 b.2).symm)) h))⟩

/-- The element `(∅, n)` of `N`. -/
def nmk (n : ℕ →₀ ZMod 2) : N y := ⟨mk 0 n, rfl⟩

theorem nmk_snd (n : ℕ →₀ ZMod 2) : (nmk n : N y).1.snd = n := by
  simp [nmk, snd_mk]

theorem nmk_add (n n' : ℕ →₀ ZMod 2) : (nmk (n + n') : N y) = nmk n * nmk n' := by
  refine Subtype.ext (ext ?_ rfl)
  simp [nmk]

theorem nmk_fin (x : N y) : nmk x.1.fin = x := Subtype.ext (ext (mem_N.1 x.2).symm rfl)

/-- The sets `{0, …, k}` form a closed suitable set that generates `N`. -/
theorem inScg_N : InScg (N y) := by
  let t : ℕ → N y := fun k => nmk (one (Finset.range (k + 1)))
  have ht k j (h : j ≤ k) : (t k).1.snd j = 1 := by
    rw [nmk_snd, one_apply, ite_eq_left (Finset.mem_range.2 (by omega))]
  have h1 : (1 : N y) ∉ range t := by
    rintro ⟨k, hk⟩
    have := ht k 0 (by omega)
    rw [hk] at this
    exact absurd this (by decide : (0 : ZMod 2) ≠ 1)
  have h2 (x : N y) : ∃ V ∈ 𝓝 x, (V ∩ range t).Finite := by
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset x.1.fin.support
    have hx : x.1.snd j = 0 := by
      rw [← nmk_fin x, nmk_snd]
      exact Finsupp.notMem_support_iff.1 hj
    refine ⟨{x' | x'.1.snd j = 0}, ?_, ((finite_Iio j).image t).subset ?_⟩
    · have hc : Continuous fun x' : N y => x'.1.snd j :=
        (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
      exact hc.continuousAt.preimage_mem_nhds (mem_nhds_discrete.2 (show x.1.snd j ∈ {a | a = 0} from hx))
    · rintro _ ⟨h, k, rfl⟩
      refine ⟨k, mem_Iio.2 (not_le.1 fun hjk => ?_), rfl⟩
      have h : (t k).1.snd j = 0 := h
      rw [ht k j hjk] at h
      exact absurd h (by decide)
  have h3 : Subgroup.closure (range t) = ⊤ := by
    have hs k : (nmk (Finsupp.single k 1) : N y) ∈ Subgroup.closure (range t) := by
      cases k with
      | zero =>
        have h4 : t 0 = nmk (Finsupp.single 0 1) := by simp [t, one]
        exact h4 ▸ Subgroup.subset_closure (mem_range_self (f := t) 0)
      | succ k =>
        have h4 : t (k + 1) = t k * nmk (Finsupp.single (k + 1) 1) := by
          rw [← nmk_add]
          exact congrArg nmk (Finset.sum_range_succ _ _)
        have h5 := Subgroup.mul_mem _
          (Subgroup.inv_mem _ (Subgroup.subset_closure (mem_range_self (f := t) k)))
          (Subgroup.subset_closure (mem_range_self (f := t) (k + 1)))
        rwa [h4, inv_mul_cancel_left] at h5
    refine eq_top_iff.2 fun x _ => ?_
    rw [← nmk_fin x]
    induction x.1.fin using Finsupp.induction_linear with
    | zero => exact Subgroup.one_mem _
    | add f g hf hg => rw [nmk_add]; exact Subgroup.mul_mem _ hf hg
    | single k a =>
      by_cases ha : a = 0
      · rw [ha, Finsupp.single_zero]; exact Subgroup.one_mem _
      · rw [eq_one_of_ne_zero ha]; exact hs k
  have h4 : IsSuitable (range t) :=
    BohrSuitableSets.isSuitable_of_locally_finite h1 (fun x _ => h2 x) (by simp [h3])
  refine ⟨range t, h4, isClosed_of_isolate h4 ?_, h3⟩
  obtain ⟨V, hV, hf⟩ := h2 1
  refine ⟨V \ (V ∩ range t), sdiff_mem hV ?_, Set.disjoint_left.2 fun x hx hx' => hx.2 ⟨hx.1, hx'⟩⟩
  exact hf.isClosed.isOpen_compl.mem_nhds fun h => h1 h.2

/-- The images of the sets `{α}` form a suitable set that generates `G ⧸ N`. -/
theorem inSg_quotient : InSg (SparseGroup y ⧸ N y) := by
  have := isClosed_N (y := y)
  let t : Idx → SparseGroup y ⧸ N y := fun α => (mk (Finsupp.single α 1) 0 : SparseGroup y)
  have hmk (h : Idx →₀ ZMod 2) (n n' : ℕ →₀ ZMod 2) :
      ((mk h n : SparseGroup y) : SparseGroup y ⧸ N y) = (mk h n' : SparseGroup y) := by
    refine QuotientGroup.eq.2 (mem_N.2 ?_)
    rw [fst_mul, inv_eq_of_mul_eq_one_left (mul_self _), fst_mk, fst_mk, ← fst_mk (y := y) h 0,
      ← fst_mul, mul_self, fst_one]
  have h1 : (1 : SparseGroup y ⧸ N y) ∉ range t := by
    rintro ⟨α, hα⟩
    have h := DFunLike.congr_fun (mem_N.1 ((QuotientGroup.eq_one_iff _).1 hα)) α
    rw [fst_mk, Finsupp.single_eq_same] at h
    exact absurd h (by decide : (1 : ZMod 2) ≠ 0)
  have h2 : ∀ V ∈ 𝓝 (1 : SparseGroup y ⧸ N y), (range t \ V).Finite := by
    intro V hV
    obtain ⟨F, k, h⟩ := mem_nhds_iff.1
      (QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (x := (1 : SparseGroup y)) hV)
    refine (F.finite_toSet.image t).subset ?_
    rintro _ ⟨⟨α, rfl⟩, hα⟩
    by_contra hcon
    have hαF : α ∉ F := fun h => hcon ⟨α, h, rfl⟩
    -- a representative that is close to the neutral element
    let n : ℕ →₀ ZMod 2 := ∑ j ∈ Finset.range k, Finsupp.single j (Y y (Finsupp.single α 1) j)
    refine hα ?_
    have h3 := h (mk (Finsupp.single α 1) n) (fun β hβ => ?_) fun j hj => ?_
    · change ((mk (Finsupp.single α 1) n : SparseGroup y) : SparseGroup y ⧸ N y) ∈ V at h3
      rwa [hmk _ n 0] at h3
    · rw [fst_mk, Finsupp.single_eq_of_ne (by rintro rfl; exact hαF hβ)]
      rfl
    · have h4 : n j = Y y (Finsupp.single α 1) j := by
        simp [n, Finsupp.finsetSum_apply, Finsupp.single_apply, hj]
      rw [snd_mk, Pi.add_apply, h4, snd_one]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  have h3 : Subgroup.closure (range t) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    have h4 : (x : SparseGroup y ⧸ N y) = (mk x.fst 0 : SparseGroup y) := hmk x.fst x.fin 0
    rw [h4]
    induction x.fst using Finsupp.induction_linear with
    | zero => exact Subgroup.one_mem _
    | add f g hf hg =>
      have : (mk (f + g) 0 : SparseGroup y) = mk f 0 * mk g 0 := by rw [mk_mul, add_zero]
      rw [this, QuotientGroup.mk_mul]
      exact Subgroup.mul_mem _ hf hg
    | single α a =>
      by_cases ha : a = 0
      · rw [ha, Finsupp.single_zero]; exact Subgroup.one_mem _
      · rw [eq_one_of_ne_zero ha]; exact Subgroup.subset_closure ⟨α, rfl⟩
  refine ⟨range t, BohrSuitableSets.isSuitable_of_locally_finite h1 (fun g hg => ?_)
    (by simp [h3]), h3⟩
  obtain ⟨A, B, hA, hB, hgA, hB1, hAB⟩ := t2_separation hg
  exact ⟨A, hA.mem_nhds hgA, (h2 B (hB.mem_nhds hB1)).subset fun x hx =>
    ⟨hx.2, fun h => hAB.le_bot ⟨hx.1, h⟩⟩⟩

/-- `G` has no suitable set if the sets `y α` have the property in Lemma 1. -/
theorem not_inS (hy : ∀ g : ℕ → ℕ, ∃ γ : Idx, ∀ d : Finset Idx, d.Nonempty → (∀ α ∈ d, γ ≤ α) →
      (oddSet y d).Infinite ∧ ∃ᶠ k in atTop, Disjoint (oddSet y d) (Ico k (g k))) :
    ¬ InS (SparseGroup y) := by
  classical
  rintro ⟨S, hS⟩
  have hreg := isRegular_boundingNumber
  have hb0 := aleph0_lt_boundingNumber
  -- for every `α` there is an element of `S` whose first component contains `α`
  have h1 (α : Idx) : ∃ s ∈ S, α ∈ s.fst.support := by
    by_contra hcon
    push Not at hcon
    have h2 : ∀ x ∈ Subgroup.closure S, x.fst α = 0 := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx => exact Finsupp.notMem_support_iff.1 (hcon x hx)
      | one => rfl
      | mul x x' _ _ h h' => rw [fst_mul, Finsupp.add_apply, h, h', add_zero]
      | inv x _ h => rwa [inv_eq_of_mul_eq_one_left (mul_self x)]
    have h3 : {x : SparseGroup y | x.fst α = 1} ∈ 𝓝 (mk (Finsupp.single α 1) 0) :=
      ((isOpen_discrete {(1 : ZMod 2)}).preimage (continuous_fst_apply α)).mem_nhds
        Finsupp.single_eq_same
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 (hS.2.2 _) _ h3
    have hx : x.fst α = 1 := hx
    rw [h2 x hx'] at hx
    exact absurd hx (by decide)
  choose s hsS hs using h1
  -- the second components `n` agree on a large set of indices
  obtain ⟨n, hn⟩ : ∃ n, boundingNumber ≤ #{α | (s α).fin = n} := by
    by_contra hcon
    push Not at hcon
    have h2 := (card_iUnion_lt_iff_forall_of_isRegular hreg
      ((mk_le_aleph0 (α := ℕ →₀ ZMod 2)).trans_lt hb0)).2 hcon
    rw [Set.eq_univ_of_forall (s := ⋃ n, {α | (s α).fin = n}) fun α => mem_iUnion.2 ⟨_, rfl⟩,
      mk_univ, mk_toType, card_ord] at h2
    exact lt_irrefl _ h2
  obtain ⟨B, hBA, hB, R, hR⟩ := delta_system hreg hb0 (fun α => (s α).fst.support) hn
  -- `x a` are the possible accumulation points
  let x : Finset ℕ → SparseGroup y := fun a => mk (one R) (n + one a)
  have hx : Function.Injective x := by
    intro a a' h
    have h2 : one a = one a' := add_left_cancel (congrArg fin h)
    ext j
    have h3 := DFunLike.congr_fun h2 j
    rw [one_apply, one_apply] at h3
    by_cases hj : j ∈ a <;> by_cases hj' : j ∈ a' <;> simp_all
  -- the neighborhoods that separate `x a ≠ 1` from the other points of `S`
  have h2 (a : Finset ℕ) : ∃ (F : Finset Idx) (k : ℕ), x a ≠ 1 → ∀ t ∈ S,
      (∀ α ∈ F, t.fst α = (x a).fst α) → (∀ j < k, t.snd j = (x a).snd j) → t = x a := by
    by_cases ha : x a = 1
    · exact ⟨∅, 0, fun h => (h ha).elim⟩
    · obtain ⟨V, hV, h⟩ := hS.isolate ha
      obtain ⟨F, k, h'⟩ := mem_nhds_iff.1 hV
      exact ⟨F, k, fun _ t ht h1 h2 => h t ht (h' t h1 h2)⟩
  choose F K hFK using h2
  obtain ⟨γ, hγ⟩ := hy fun k => (Finset.range k).powerset.sup K
  -- an index `i` whose petal `d` lies above `γ` and does not meet any `F a`
  have hC : #(Iio γ ∪ ⋃ a, (F a : Set Idx) : Set Idx) < boundingNumber := by
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hreg.aleph0_le ?_ ?_)
    · exact (mk_le_mk_of_subset Iio_subset_Iic_self).trans_lt (card_Iic_lt_boundingNumber γ)
    · exact (le_aleph0_iff_set_countable.2
        (countable_iUnion fun a => (F a).countable_toSet)).trans_lt hb0
  set C : Set Idx := Iio γ ∪ ⋃ a, (F a : Set Idx)
  have hRb : #(R : Set Idx) < boundingNumber :=
    (le_aleph0_iff_set_countable.2 R.countable_toSet).trans_lt hb0
  obtain ⟨i, hiB, hiR, hi⟩ : ∃ i ∈ B, i ∉ R ∧ ∀ β ∈ (s i).fst.support \ R, β ∉ C := by
    by_contra hcon
    push Not at hcon
    have hcon' : ∀ i ∈ B \ R, ∃ β ∈ (s i).fst.support \ R, β ∈ C := fun i hi => hcon i hi.1 hi.2
    have : Nonempty Idx := ⟨γ⟩
    choose! f hf hfC using hcon'
    have h3 : InjOn f (B \ R) := by
      intro i hi j hj hij
      by_contra hne
      have h4 := Finset.mem_sdiff.1 (hf i hi)
      have h5 := Finset.mem_sdiff.1 (hf j hj)
      rw [← hij] at h5
      exact h4.2 (hR i hi.1 j hj.1 hne ▸ Finset.mem_inter.2 ⟨h4.1, h5.1⟩)
    have h4 : #(B \ R : Set Idx) < boundingNumber := by
      refine lt_of_le_of_lt ?_ hC
      rw [← mk_image_eq_of_injOn f _ h3]
      exact mk_le_mk_of_subset (image_subset_iff.2 fun i hi => hfC i hi)
    refine hB.not_gt (lt_of_le_of_lt ?_ (add_lt_of_lt hreg.aleph0_le h4 hRb))
    refine (mk_le_mk_of_subset fun i hi => ?_).trans (mk_union_le _ _)
    by_cases h : i ∈ (R : Set Idx)
    exacts [.inr h, .inl ⟨hi, h⟩]
  have hn' : (s i).fin = n := hBA hiB
  have hRs : R ⊆ (s i).fst.support := by
    obtain ⟨j, hjB, hj⟩ : ∃ j ∈ B, i ≠ j := by
      by_contra hcon
      push Not at hcon
      have h3 : #B ≤ 1 := mk_le_one_iff_set_subsingleton.2 fun a ha b hb =>
        (hcon a ha).symm.trans (hcon b hb)
      exact ((hb0.trans_le hB).trans_le h3).not_gt one_lt_aleph0
    rw [← hR i hiB j hjB hj]
    exact Finset.inter_subset_left
  set d := (s i).fst.support \ R with hd
  have hid : i ∈ d := Finset.mem_sdiff.2 ⟨hs i, hiR⟩
  obtain ⟨hinf, hgap⟩ := hγ d ⟨i, hid⟩ fun α hα => not_lt.1 fun h => hi α hα (.inl h)
  have hfst : (s i).fst = one R + one d := by
    rw [← one_support (s i).fst, one, ← Finset.sum_sdiff hRs, add_comm]
    rfl
  -- the finite sets `Y_d ∩ [0, k)` at the gaps `[k, g k)`
  let a : ℕ → Finset ℕ := fun k => (Finset.range k).filter (· ∈ oddSet y d)
  have h3 (k : ℕ) (hk : Disjoint (oddSet y d) (Ico k ((Finset.range k).powerset.sup K))) :
      x (a k) = 1 := by
    by_contra hne
    have h4 := hFK (a k) hne (s i) (hsS i) (fun α hα => ?_) fun j hj => ?_
    · have h5 := DFunLike.congr_fun (congrArg fst h4) i
      rw [fst_mk, one_apply, ite_eq_right hiR] at h5
      exact Finsupp.mem_support_iff.1 (hs i) h5
    · have h5 : α ∉ d := fun h => hi α h (.inr (mem_iUnion.2 ⟨_, hα⟩))
      rw [hfst, fst_mk, Finsupp.add_apply, one_apply d, ite_eq_right h5, add_zero]
    · have h5 : Y y (one d) j = one (a k) j := by
        have h6 : j ∈ oddSet y d ↔ j ∈ a k := by
          refine ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h⟩,
            fun h => (Finset.mem_filter.1 h).2⟩
          by_contra hjk
          refine Set.disjoint_left.1 hk h ⟨not_lt.1 hjk, hj.trans_le ?_⟩
          exact Finset.le_sup (Finset.mem_powerset.2 (Finset.filter_subset _ _))
        rw [← Y_one_ne_zero_iff] at h6
        rw [one_apply]
        split_ifs with h
        · exact eq_one_of_ne_zero (h6.2 h)
        · exact not_not.1 fun h' => h (h6.1 h')
      rw [snd, hfst, hn', snd_mk, map_add, Finsupp.coe_add]
      simp only [Pi.add_apply, h5]
      rw [add_assoc, add_comm (one (a k) j)]
  obtain ⟨k₁, hk₁⟩ := hgap.exists
  obtain ⟨m, hm, hkm⟩ := hinf.exists_gt k₁
  obtain ⟨k₂, hk₂m, hk₂⟩ := frequently_atTop.1 hgap (m + 1)
  have h4 : a k₁ = a k₂ := hx ((h3 k₁ hk₁).trans (h3 k₂ hk₂).symm)
  have h5 : m ∈ a k₂ := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hm⟩
  rw [← h4] at h5
  exact absurd (Finset.mem_range.1 (Finset.mem_filter.1 h5).1) (by omega)

end SparseGroup

end SuitableSetExtensions
