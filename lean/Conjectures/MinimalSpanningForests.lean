import Conjectures.MinimalSpanningForests.Amalgam
import Conjectures.MinimalSpanningForests.Fmsf
import Conjectures.MinimalSpanningForests.LowerBound
import Conjectures.MinimalSpanningForests.PropFive
import Conjectures.WiredMinimalSpanningForestEnds.Amenability

/-!
# A conjecture of Benjamini and Schramm on minimal spanning forests

Conjecture 11.18 in the book of Lyons and Peres says: if `G` is a quasi-transitive nonamenable graph
with `p_u(G) < 1`, then the free minimal spanning forest of `G` is almost surely a single tree if and
only if `G[p_u]` almost surely has a unique infinite cluster. The conjecture is false.

Let `B` be a finite group with at least 200 elements, and let `Γ` be the amalgam of `F₂ × ⟨z⟩ × B`
and `PSL₂(ℤ)` in which `z` is identified with `w ↦ w + 1`. For the Cayley graph `Gr B` of `Γ` we have
`1/2 ≤ p_u < 3/5`, there is a unique infinite cluster at `p_u`, and there is no random spanning tree
with an invariant law. So the free minimal spanning forest is almost surely not connected.

* `exists_cayley_graph`: the theorem.
* `not_benjaminiSchrammConjecture`: the conjecture is false.
* `uic_iff`: uniqueness holds exactly for the parameters in `[p_u, 1]`.
* `exists_no_tree_and_unique`: the consequence for Question 11.31 in the book.

No theorem from the literature is assumed.
-/

open MeasureTheory Set
open WiredMinimalSpanningForestEnds (Labels law sub openGraph cheeger edgeBoundary LocallyFinite
  QuasiTransitive)

namespace MinimalSpanningForests

/-! ## Definitions for general graphs -/

section Defs

variable {V : Type*}

/-- `G[p]` has almost surely exactly one infinite cluster. -/
def UniqueAt (G : SimpleGraph V) (p : ℝ) : Prop := ∀ᵐ U ∂law G, OneInfinite (openGraph U p)

/-- The uniqueness threshold `p_u(G)`: the infimum of the `p ∈ [0, 1]` for which `G[p]` has almost
surely exactly one infinite cluster. -/
noncomputable def pu (G : SimpleGraph V) : ℝ := sInf {p | p ∈ Icc (0 : ℝ) 1 ∧ UniqueAt G p}

/-- **Conjecture 11.18** in the book of Lyons and Peres (Benjamini and Schramm 1998). A graph is
nonamenable if its Cheeger constant is positive. -/
def BenjaminiSchrammConjecture : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), Infinite V → G.Connected → LocallyFinite G →
    QuasiTransitive G → 0 < cheeger G → pu G < 1 →
      ((∀ᵐ U ∂law G, (fmsf G U).IsTree) ↔ UniqueAt G (pu G))

/-- The left translation by `g` as an automorphism of a Cayley graph. -/
def cayTr {Γ : Type*} [Group Γ] (S : Set Γ) (g : Γ) :
    SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley S :=
  ⟨Equiv.mulLeft g, SimpleGraph.mulCayley_adj_mul_iff_right⟩

/-- There is a random spanning tree of the Cayley graph whose law is invariant under the group. -/
def HasInvariantSpanningTree {Γ : Type*} [Group Γ] (S : Set Γ) : Prop :=
  ∃ ν : Measure (Set (SimpleGraph.mulCayley S).edgeSet), IsProbabilityMeasure ν ∧
    (∀ᵐ A ∂ν, (sub (SimpleGraph.mulCayley S) A).IsTree) ∧ ∀ g, ν.map (pull (cayTr S g)) = ν

end Defs

/-! ## The graph -/

variable {B : Type} [Group B]

lemma gens_inv {x : Gam B} (h : x ∈ gens B) : x⁻¹ ∈ gens B := by
  rcases h with h | rfl
  · exact Or.inl (SA_inv h)
  · exact Or.inr (inv_eq_of_mul_eq_one_left brg_mul_brg)

lemma one_notMem_gens : (1 : Gam B) ∉ gens B := by
  rintro (h | h)
  · exact h.1 rfl
  · have h1 : (1 : Lam) = sg := congrArg SemidirectProduct.right h
    have h2 : sg * gm ^ (1 : ℤ) ∈ Bd := sg_zpow_mem_Bd.2 one_pos
    rw [← h1, one_mul, zpow_mem_Bd] at h2
    omega

lemma gens_finite [Finite B] : (gens B).Finite := SA_finite.union (finite_singleton _)

lemma closure_gens : Subgroup.closure (gens B) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun x ↦ ?_
  refine reach_induction (P := fun x ↦ x ∈ Subgroup.closure (gens B)) (fun a b hab ha ↦ ?_)
    (gr_connected.preconnected 1 x) (one_mem _)
  rcases gr_adj.1 hab with h | rfl
  · have := mul_mem ha (Subgroup.subset_closure (Or.inl h))
    rwa [mul_inv_cancel_left] at this
  · exact mul_mem ha (Subgroup.subset_closure (Or.inr rfl))

lemma gr_locallyFinite [Finite B] : LocallyFinite (Gr B) := by
  intro x
  refine (gens_finite.image fun s ↦ x * s).subset fun y hy ↦ ?_
  rcases gr_adj.1 hy with h | rfl
  · exact ⟨_, Or.inl h, mul_inv_cancel_left _ _⟩
  · exact ⟨_, Or.inr rfl, rfl⟩

/-- The graph is transitive. -/
lemma gr_quasiTransitive : QuasiTransitive (Gr B) :=
  ⟨{1}, fun v ↦ ⟨tr v⁻¹, Finset.mem_singleton.2 (inv_mul_cancel v)⟩⟩

lemma z_pow_injective : Function.Injective fun n : ℕ ↦ (av 1 1 1 : Gam B) ^ n := by
  have h : ∀ n : ℕ, (av 1 1 1 : Gam B) ^ n = av 1 n 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, av_one]
    | succ n ih => rw [pow_succ, ih, av_mul, mul_one, mul_one, Nat.cast_succ]
  intro a b hab
  simp only [h] at hab
  exact_mod_cast (av_inj.1 hab).2.1

instance : Infinite (Gam B) := Infinite.of_injective _ z_pow_injective

/-- The Cheeger constant of the graph is at least `2 |B|`. -/
lemma two_mul_le_cheeger [Finite B] : 2 * (Nat.card B : ℝ) ≤ cheeger (Gr B) := by
  have : Nonempty {W : Finset (Gam B) // W.Nonempty} := ⟨⟨{1}, Finset.singleton_nonempty _⟩⟩
  refine le_ciInf fun ⟨W, hW⟩ ↦ ?_
  have hW' : (0 : ℝ) < W.card := Nat.cast_pos.2 hW.card_pos
  rw [le_div_iff₀ hW']
  have hfin : (edgeBoundary (Gr B) W).Finite := by
    refine (W.finite_toSet.biUnion fun x _ ↦ (gr_locallyFinite x).image fun y ↦ s(x, y)).subset ?_
    rintro _ ⟨x, hx, y, -, hxy, rfl⟩
    exact mem_iUnion₂.2 ⟨x, hx, y, hxy, rfl⟩
  have h1 : (abd W).card ≤ (edgeBoundary (Gr B) W).ncard := by
    classical
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, ← ncard_coe_finset]
    refine ncard_le_ncard ?_ hfin
    intro e he
    obtain ⟨e, he', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    obtain ⟨x, hx, y, hy, h2, h3⟩ := mem_abd.1 he'
    exact ⟨x, hx, y, hy, gr_adj.2 (Or.inl h2), h3⟩
  exact_mod_cast (two_mul_le_card_abd W).trans h1

/-- **Section 10.** The graph has no random spanning tree with an invariant law. -/
theorem not_hasInvariantSpanningTree [Finite B] : ¬ HasInvariantSpanningTree (gens B) := by
  rintro ⟨ν, hν, h1, h2⟩
  let ι : F2 →* Gam B := (aHom B).comp (MonoidHom.inl F2 (Multiplicative ℤ × B))
  refine @no_invariant_spanning_tree _ _ _ (Gr B) gr_locallyFinite (cayTr (gens B))
    (fun _ _ ↦ rfl) ι (fun g g' h ↦ (av_inj.1 h).1) (av 1 1 1) (fun g ↦ ?_) z_pow_injective ν hν h1 h2
  change av 1 1 1 * av g 0 1 = av g 0 1 * av 1 1 1
  rw [av_mul, av_mul, one_mul, mul_one, mul_one, add_comm]

lemma measurableSet_isTree {V : Type*} [Countable V] [Nonempty V] {G : SimpleGraph V} :
    MeasurableSet {A : Set G.edgeSet | (sub G A).IsTree} := by
  have hc : MeasurableSet {A : Set G.edgeSet | (sub G A).Connected} := by
    have : {A : Set G.edgeSet | (sub G A).Connected} =
        ⋂ x, ⋂ y, {A | (sub G A).Reachable x y} := by
      ext U
      simp only [mem_iInter]
      exact ⟨fun h ↦ h.preconnected, fun h ↦ ⟨h⟩⟩
    rw [this]
    exact .iInter fun x ↦ .iInter fun y ↦ measurableSet_reachable measurableSet_sub_adj x y
  have ha : MeasurableSet {A : Set G.edgeSet | (sub G A).IsAcyclic} := by
    have : {A : Set G.edgeSet | (sub G A).IsAcyclic} = ⋂ x, ⋂ y, ({A | (sub G A).Adj x y}ᶜ ∪
        {A | (sub G A \ SimpleGraph.fromEdgeSet {s(x, y)}).Reachable x y}ᶜ) := by
      ext A
      simp only [mem_iInter]
      change (sub G A).IsAcyclic ↔ _
      rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
      refine forall₂_congr fun x y ↦ ?_
      rw [SimpleGraph.isBridge_iff]
      exact imp_iff_not_or
    rw [this]
    refine .iInter fun x ↦ .iInter fun y ↦ (measurableSet_sub_adj x y).compl.union
      (measurableSet_reachable (fun a b ↦ ?_) x y).compl
    exact (measurableSet_sub_adj a b).inter (.const _)
  have : {A : Set G.edgeSet | (sub G A).IsTree} =
      {A | (sub G A).Connected} ∩ {A | (sub G A).IsAcyclic} := by
    ext A; exact ⟨fun h ↦ ⟨h.connected, h.isAcyclic⟩, fun h ↦ ⟨h.1, h.2⟩⟩
  rw [this]; exact hc.inter ha

/-- The free minimal spanning forest of the graph is almost surely not connected. -/
theorem fmsf_not_connected [Finite B] : ∀ᵐ U ∂law (Gr B), ¬ (fmsf (Gr B) U).Connected := by
  have hm : MeasurableSet {U | (fmsf (Gr B) U).Connected} := by
    have : {U | (fmsf (Gr B) U).Connected} = ⋂ x, ⋂ y, {U | (fmsf (Gr B) U).Reachable x y} := by
      ext U
      simp only [mem_iInter]
      exact ⟨fun h ↦ h.preconnected, fun h ↦ ⟨h⟩⟩
    rw [this]
    exact .iInter fun x ↦ .iInter fun y ↦ measurableSet_reachable (H := fmsf (Gr B))
      (fun a b ↦ measurable_fmsfEdges (measurableSet_sub_adj a b)) x y
  rcases law_zero_or_one hm fun g ↦ Filter.Eventually.of_forall fun U ↦ propext (by
    let e : fmsf (Gr B) (shift (tr g) U) ≃g fmsf (Gr B) U := ⟨Equiv.mulLeft g, fun {a b} ↦ by
      unfold fmsf
      rw [fmsfEdges_shift, sub_pull]; rfl⟩
    exact e.connected_iff) with h | h
  · rw [ae_iff]; simpa using h
  · have : IsProbabilityMeasure (law (Gr B)) := inferInstance
    refine (not_hasInvariantSpanningTree (B := B) ⟨(law (Gr B)).map fmsfEdges,
      (Measure.isProbabilityMeasure_map_iff measurable_fmsfEdges.aemeasurable).2 this, ?_, fun g ↦
        map_pull_fmsf _⟩).elim
    have h1 : ∀ᵐ U ∂law (Gr B), (fmsf (Gr B) U).IsTree := by
      have h2 : ∀ᵐ U ∂law (Gr B), (fmsf (Gr B) U).Connected := by
        rw [ae_iff]; exact (prob_compl_eq_zero_iff hm).2 h
      exact h2.mono fun U hU ↦ ⟨hU, fmsf_isAcyclic U⟩
    exact (ae_map_iff measurable_fmsfEdges.aemeasurable measurableSet_isTree).2 h1

/-! ## The uniqueness threshold -/

section Threshold

variable [Finite B]

lemma half_le_pu (hM : 200 ≤ Nat.card B) : 1 / 2 ≤ pu (Gr B) := by
  refine le_csInf ⟨1, ⟨by norm_num, le_rfl⟩, UIC_of_ge hM (by norm_num) le_rfl⟩ fun p hp ↦ ?_
  by_contra hlt
  exact not_UIC_of_lt (not_le.1 hlt) hp.2

omit [Finite B] in
lemma pu_le_of_unique {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : UIC B p) : pu (Gr B) ≤ p :=
  csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨h0, h1⟩, h⟩

lemma pu_lt (hM : 200 ≤ Nat.card B) : pu (Gr B) < 3 / 5 :=
  (pu_le_of_unique (p := 59 / 100) (by norm_num) (by norm_num)
    (UIC_of_ge hM le_rfl (by norm_num))).trans_lt (by norm_num)

omit [Finite B] in
lemma uic_of_one_le {p : ℝ} (h1 : 1 ≤ p) (h : UIC B 1) : UIC B p := by
  refine Filter.Eventually.mono h fun U hU ↦ ?_
  have : openGraph U p = openGraph U 1 := by
    ext x y
    exact exists_congr fun h ↦ ⟨fun _ ↦ (U _).2.2, fun _ ↦ (U _).2.2.trans h1⟩
  rwa [this]

/-- There is a unique infinite cluster at `p_u`. -/
theorem unique_at_pu (hM : 200 ≤ Nat.card B) : UniqueAt (Gr B) (pu (Gr B)) := by
  by_contra hcon
  obtain ⟨p', h1, h2⟩ := exists_not_UIC_gt hM (half_le_pu hM) (pu_lt hM) hcon
  have h3 : p' ≤ 1 := by
    by_contra hge
    exact h2 (uic_of_one_le (not_le.1 hge).le (UIC_of_ge hM (by norm_num) le_rfl))
  have h5 : {p | p ∈ Icc (0 : ℝ) 1 ∧ UniqueAt (Gr B) p}.Nonempty :=
    ⟨1, ⟨by norm_num, le_rfl⟩, UIC_of_ge hM (by norm_num) le_rfl⟩
  obtain ⟨p, hp, hlt⟩ := exists_lt_of_csInf_lt h5 h1
  have h4 : 1 / 2 ≤ p := (half_le_pu hM).trans (pu_le_of_unique hp.1.1 hp.1.2 hp.2)
  exact h2 (UIC.mono hM h4 hlt.le h3 hp.2)

/-- Uniqueness holds exactly for the parameters `p ≥ p_u`. So `p_u` is also the smallest number such
that `G[p]` has a unique infinite cluster for all `p > p_u`. -/
theorem uic_iff (hM : 200 ≤ Nat.card B) {p : ℝ} : UniqueAt (Gr B) p ↔ pu (Gr B) ≤ p := by
  rcases le_total 1 p with h1 | h1
  · exact ⟨fun _ ↦ ((pu_lt hM).le.trans (by norm_num)).trans h1, fun _ ↦
      uic_of_one_le h1 (UIC_of_ge hM (by norm_num) le_rfl)⟩
  · refine ⟨fun h ↦ pu_le_of_unique ?_ h1 h, fun h ↦
      UIC.mono hM (half_le_pu hM) h h1 (unique_at_pu hM)⟩
    by_contra h0
    exact not_UIC_of_lt (by linarith) h

end Threshold

/-! ## The theorem and its consequences -/

/-- **The theorem.** There is a Cayley graph of a finitely generated nonamenable group with
`1/2 ≤ p_u < 3/5` and exactly one infinite cluster at `p_u`, for which no random spanning tree has an
invariant law and the free minimal spanning forest is almost surely not connected. -/
theorem exists_cayley_graph : ∃ (Γ : Type) (_ : Group Γ) (S : Set Γ), Infinite Γ ∧ S.Finite ∧
    1 ∉ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure S = ⊤ ∧
    (SimpleGraph.mulCayley S).Connected ∧ 0 < cheeger (SimpleGraph.mulCayley S) ∧
    1 / 2 ≤ pu (SimpleGraph.mulCayley S) ∧ pu (SimpleGraph.mulCayley S) < 3 / 5 ∧
    UniqueAt (SimpleGraph.mulCayley S) (pu (SimpleGraph.mulCayley S)) ∧
    ¬ HasInvariantSpanningTree S ∧
    ∀ᵐ U ∂law (SimpleGraph.mulCayley S), ¬ (fmsf (SimpleGraph.mulCayley S) U).Connected := by
  let B := Multiplicative (ZMod 200)
  have hM : 200 ≤ Nat.card B := (Nat.card_zmod 200).ge
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  have hc : 0 < cheeger (Gr B) := by
    refine lt_of_lt_of_le ?_ (two_mul_le_cheeger (B := B))
    have : (200 : ℝ) ≤ Nat.card B := by exact_mod_cast hM
    linarith
  exact ⟨Gam B, inferInstance, gens B, inferInstance, gens_finite, one_notMem_gens,
    fun _ ↦ gens_inv, closure_gens, gr_connected, hc, half_le_pu hM, pu_lt hM, unique_at_pu hM,
    not_hasInvariantSpanningTree, fmsf_not_connected⟩

/-- Every graph `Gr B` with `|B| ≥ 200` is a counterexample to the conjecture. -/
theorem gr_counterexample [Finite B] (hM : 200 ≤ Nat.card B) :
    QuasiTransitive (Gr B) ∧ 2 * (Nat.card B : ℝ) ≤ cheeger (Gr B) ∧ 1 / 2 ≤ pu (Gr B) ∧
      pu (Gr B) < 3 / 5 ∧ UniqueAt (Gr B) (pu (Gr B)) ∧ ¬ HasInvariantSpanningTree (gens B) ∧
      ∀ᵐ U ∂law (Gr B), ¬ (fmsf (Gr B) U).Connected :=
  ⟨gr_quasiTransitive, two_mul_le_cheeger, half_le_pu hM, pu_lt hM, unique_at_pu hM,
    not_hasInvariantSpanningTree, fmsf_not_connected⟩

/-- **The conjecture of Benjamini and Schramm is false.** -/
theorem not_benjaminiSchrammConjecture : ¬ BenjaminiSchrammConjecture := by
  intro h
  let B := Multiplicative (ZMod 200)
  have hM : 200 ≤ Nat.card B := (Nat.card_zmod 200).ge
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨h1, h2, -, h3, h4, -, h5⟩ := gr_counterexample (B := B) hM
  have hc : 0 < cheeger (Gr B) := by
    refine lt_of_lt_of_le ?_ h2
    have : (200 : ℝ) ≤ Nat.card B := by exact_mod_cast hM
    linarith
  have h6 := (h _ (Gr B) inferInstance gr_connected gr_locallyFinite h1 hc
    (h3.trans (by norm_num))).2 h4
  obtain ⟨U, h7, h8⟩ := (h6.and h5).exists
  exact h8 h7.connected

/-- **Remark 1, on Question 11.31** in the book of Lyons and Peres. For Cayley graphs with
`p_u < 1`, the absence of an invariant random spanning tree does not imply that there is more than
one infinite cluster at `p_u`. -/
theorem exists_no_tree_and_unique : ¬ ∀ (Γ : Type) (_ : Group Γ) (S : Set Γ), S.Finite →
    Subgroup.closure S = ⊤ → pu (SimpleGraph.mulCayley S) < 1 → ¬ HasInvariantSpanningTree S →
      ∀ᵐ U ∂law (SimpleGraph.mulCayley S),
        1 < {c : (openGraph U (pu (SimpleGraph.mulCayley S))).ConnectedComponent |
          c.supp.Infinite}.encard := by
  intro h
  obtain ⟨Γ, _, S, -, h1, -, -, h2, -, -, -, h3, h4, h5, -⟩ := exists_cayley_graph
  obtain ⟨U, h6, c, hc, hc'⟩ := ((h Γ _ S h1 h2 (h3.trans (by norm_num)) h5).and h4).exists
  have : {c : (openGraph U (pu (SimpleGraph.mulCayley S))).ConnectedComponent |
      c.supp.Infinite} = {c} := eq_singleton_iff_unique_mem.2 ⟨hc, hc'⟩
  rw [this, encard_singleton] at h6
  exact lt_irrefl _ h6

/-- **Remark 3.** The stronger versions of the conjecture fail as well: almost surely the trees of
the free minimal spanning forest cannot be matched with the infinite clusters at `p_u`. In
particular their numbers differ. -/
theorem gr_no_matching [Finite B] (hM : 200 ≤ Nat.card B) : ∀ᵐ U ∂law (Gr B),
    IsEmpty ((fmsf (Gr B) U).ConnectedComponent ≃
      {c : (openGraph U (pu (Gr B))).ConnectedComponent // c.supp.Infinite}) := by
  filter_upwards [fmsf_not_connected (B := B), unique_at_pu hM] with U h1 ⟨c, hc, hc'⟩
  refine ⟨fun e ↦ h1 ?_⟩
  refine ⟨fun x y ↦ SimpleGraph.ConnectedComponent.exact (e.injective (Subtype.ext ?_))⟩
  exact (hc' _ (e _).2).trans (hc' _ (e _).2).symm

end MinimalSpanningForests

namespace MinimalSpanningForests

/-- At `p = 1` every infinite connected graph has exactly one infinite cluster. So the infimum in the
definition of `pu` is taken over a nonempty set. -/
theorem uniqueAt_one {V : Type*} [Infinite V] {G : SimpleGraph V} (hG : G.Connected) :
    UniqueAt G 1 := by
  refine Filter.Eventually.of_forall fun U ↦ ?_
  have h : openGraph U 1 = G := by
    ext x y
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (U _).2.2⟩⟩
  rw [h, oneInfinite_iff]
  have hu : ∀ x, {y | G.Reachable x y} = univ := fun x ↦ eq_univ_of_forall fun y ↦ hG.preconnected x y
  obtain ⟨x⟩ := hG.nonempty
  exact ⟨⟨x, by rw [hu]; exact infinite_univ⟩, fun x y _ _ ↦ hG.preconnected x y⟩

/-- The threshold of an infinite connected graph lies in `[0, 1]`. -/
theorem pu_mem_Icc {V : Type*} [Infinite V] {G : SimpleGraph V} (hG : G.Connected) :
    pu G ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.sInf_nonneg fun _ h ↦ h.1.1, csInf_le ⟨0, fun _ h ↦ h.1.1⟩
    ⟨⟨zero_le_one, le_rfl⟩, uniqueAt_one hG⟩⟩

/-- The threshold `p_u` of the written README: it is the least number `q` such that `G[p]` has almost
surely exactly one infinite cluster for every `p > q`. -/
theorem isLeast_pu {B : Type} [Group B] [Finite B] (hM : 200 ≤ Nat.card B) :
    IsLeast {q : ℝ | ∀ p > q, UniqueAt (Gr B) p} (pu (Gr B)) :=
  ⟨fun _ hp ↦ (uic_iff hM).2 hp.le, fun _ hq ↦ le_of_forall_gt_imp_ge_of_dense fun p hp ↦
    (uic_iff hM).1 (hq p hp)⟩

end MinimalSpanningForests
