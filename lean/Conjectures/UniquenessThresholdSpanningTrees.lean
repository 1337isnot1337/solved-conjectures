import Conjectures.UniquenessThresholdSpanningTrees.AutTree
import Conjectures.UniquenessThresholdSpanningTrees.Critical
import Conjectures.UniquenessThresholdSpanningTrees.FreeForest
import Conjectures.UniquenessThresholdSpanningTrees.Lemmas
import Conjectures.UniquenessThresholdSpanningTrees.SpanTree

/-!
# Several infinite clusters at `p_u` do not exclude an invariant spanning tree

Question 11.31 in the book of Lyons and Peres asks for implications between two properties of a
Cayley graph `G` with `p_u(G) < 1`:

* (i) `G[p_u]` has almost surely more than one infinite cluster,
* (ii) `G` has no random spanning tree with an invariant law.

There is no implication in either direction. Let `Λ = ℤ/100 * ℤ/3` with generators `ω` and `η`, let
`A = ⟨η, η', ζ, ζ' | η³, η'³, ζ³, ζ'³, η η' = ζ ζ'⟩`, and let `Γ` be the amalgam of `A` and `Λ` in
which `η'` is identified with `ω⁻¹ η ω`. The Cayley graph `Gr R` of `Γ` for the generators `ω` and the
nontrivial elements of the ball of radius `R` in `A` has both an invariant random spanning tree and
more than one infinite cluster at `p_u < 1`, if `R` is large.

* `exists_cayley_graph`: the theorem.
* `gr_spec`: the properties of `Gr R` for all large `R`.
* `not_several_imp_no_tree`: (i) does not imply (ii).
* `question_11_31`: no implication in either direction.
* `question_11_31_aut`: the same for laws that are invariant under all automorphisms of the graph.
* `isLeast_pu`: `p_u` is the least number above which there is exactly one infinite cluster.
* The file `Lemmas` contains the numbered lemmas of the written proof.

No theorem from the literature is assumed.
-/

open MeasureTheory Set
open WiredMinimalSpanningForestEnds (law openGraph LocallyFinite)
open MinimalSpanningForests (OneInfinite UniqueAt pu fmsf HasInvariantSpanningTree)

namespace UniquenessThresholdSpanningTrees

/-- The number of infinite clusters of `G[p_u]` is almost surely larger than one. This is property
(i) of the question. -/
def SeveralAtThreshold {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ᵐ U ∂law G, 1 < {c : (openGraph U (pu G)).ConnectedComponent | c.supp.Infinite}.encard

/-! ## The generating set -/

lemma gens_finite (R : ℕ) : (gens R).Finite :=
  (((Ball R).finite_toSet.subset fun _ h ↦ h.1).image _).union (finite_singleton _)

lemma one_notMem_gens (R : ℕ) : 1 ∉ gens R := by
  rintro (⟨a, h, h'⟩ | h)
  · exact h.2 (gA_injective (h'.trans (map_one gA).symm))
  · exact wG_ne 1 (by rw [← mem_singleton_iff.1 h, one_mul])

lemma closure_gens {R : ℕ} (hR : 1 ≤ R) : Subgroup.closure (gens R) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun x ↦ ?_
  obtain ⟨w⟩ := (gr_connected hR).preconnected 1 x
  have key : ∀ {a b}, (Gr R).Walk a b → a ∈ Subgroup.closure (gens R) →
      b ∈ Subgroup.closure (gens R) := by
    intro a b w
    induction w with
    | nil => exact id
    | cons h _ ih =>
      refine fun ha ↦ ih ?_
      have hw : wG ∈ Subgroup.closure (gens R) := Subgroup.subset_closure (Or.inr rfl)
      rcases gr_adj.1 h with ⟨s, h1, h2, rfl⟩ | rfl | rfl
      · exact mul_mem ha (Subgroup.subset_closure (Or.inl ⟨s, ⟨h1, h2⟩, rfl⟩))
      · exact mul_mem ha hw
      · simpa using mul_mem ha (inv_mem hw)
  exact key w (one_mem _)

/-! ## The uniqueness threshold -/

section Threshold

variable {R : ℕ} (hM : Big R)
include hM

/-- The threshold `p_u` is the number `p_*` of Section 5. -/
theorem pu_eq : pu (Gr R) = pS R := by
  have h1 := pS_lt_one hM
  have h0 : 0 ≤ pS R := by
    have := half_lt_p1.trans_le (p1_le_pS hM); linarith
  have h3 : (1 : ℝ) ∈ {p | p ∈ Icc (0 : ℝ) 1 ∧ UniqueAt (Gr R) p} :=
    ⟨⟨zero_le_one, le_rfl⟩, (uic_iff hM zero_le_one le_rfl).2 h1⟩
  have h4 : BddBelow {p | p ∈ Icc (0 : ℝ) 1 ∧ UniqueAt (Gr R) p} := ⟨0, fun _ h ↦ h.1.1⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun p hp ↦ ?_)
    (le_csInf ⟨1, h3⟩ fun p hp ↦ ((uic_iff hM hp.1.1 hp.1.2).1 hp.2).le)
  rcases le_total p 1 with h2 | h2
  · exact csInf_le h4 ⟨⟨h0.trans hp.le, h2⟩, (uic_iff hM (h0.trans hp.le) h2).2 hp⟩
  · exact (csInf_le h4 h3).trans h2

lemma half_lt_pu : 1 / 2 < pu (Gr R) := by
  rw [pu_eq hM]; exact half_lt_p1.trans_le (p1_le_pS hM)

lemma pu_lt_one : pu (Gr R) < 1 := by rw [pu_eq hM]; exact pS_lt_one hM

/-- Uniqueness holds exactly above the threshold. -/
theorem uniqueAt_iff {p : ℝ} (h0 : 0 ≤ p) : UniqueAt (Gr R) p ↔ pu (Gr R) < p := by
  rcases le_total p 1 with h1 | h1
  · rw [pu_eq hM]; exact uic_iff hM h0 h1
  · refine ⟨fun _ ↦ (pu_lt_one hM).trans_le h1, fun _ ↦ ?_⟩
    refine Filter.Eventually.mono ((uic_iff hM zero_le_one le_rfl).2 (pS_lt_one hM)) fun U hU ↦ ?_
    have : openGraph U p = openGraph U 1 := by
      ext x y
      exact exists_congr fun h ↦ ⟨fun _ ↦ (U _).2.2, fun _ ↦ (U _).2.2.trans h1⟩
    rwa [this]

/-- The threshold `p_u` of the written README: it is the least number `q` such that `G[p]` has almost
surely exactly one infinite cluster for every `p > q`. -/
theorem isLeast_pu : IsLeast {q : ℝ | ∀ p > q, UniqueAt (Gr R) p} (pu (Gr R)) := by
  have h0 := half_lt_pu hM
  refine ⟨fun p hp ↦ (uniqueAt_iff hM (by linarith [show p > pu (Gr R) from hp])).2 hp,
    fun q hq ↦ ?_⟩
  by_contra hlt
  have h1 : max q 0 < pu (Gr R) := max_lt (not_le.1 hlt) (by linarith)
  obtain ⟨p, h2, h3⟩ := exists_between h1
  exact lt_asymm h3 ((uniqueAt_iff hM ((le_max_right _ _).trans h2.le)).1
    (hq p ((le_max_left _ _).trans_lt h2)))

/-- **Lemma 9.** At the threshold there is almost surely more than one infinite cluster. -/
theorem several_at_pu : SeveralAtThreshold (Gr R) := by
  have h2 := half_lt_pu hM
  have h3 := pu_lt_one hM
  have h1 := ae_Sig_pS hM
  rw [← pu_eq hM] at h1
  filter_upwards [h1, ae_Ex hM h2.le h3.le] with U ⟨x, hx⟩ h5
  obtain ⟨u, hu, gu⟩ := h5 x
  obtain ⟨v, hv, gv⟩ := h5 (x * wG)
  have h6 := hx u v hu hv gu gv
  rw [hb_univ] at h6
  have hs : ∀ x, ((openGraph U (pu (Gr R))).connectedComponentMk x).supp =
      {y | (openGraph U (pu (Gr R))).Reachable x y} := fun x ↦ by
    ext y; exact SimpleGraph.ConnectedComponent.eq.trans SimpleGraph.reachable_comm
  refine one_lt_encard_iff.2 ⟨_, _, ?_, ?_, fun h ↦ h6 (SimpleGraph.ConnectedComponent.eq.1 h)⟩
  · change (SimpleGraph.ConnectedComponent.supp _).Infinite
    rw [hs]; exact good_infinite gu
  · change (SimpleGraph.ConnectedComponent.supp _).Infinite
    rw [hs]; exact good_infinite gv

/-- **Remark 1 of Section 8.** The free minimal spanning forest is almost surely not connected. -/
theorem fmsf_not_connected : ∀ᵐ U ∂law (Gr R), ¬ (fmsf (Gr R) U).Connected :=
  ae_not_connected_fmsf (isLeast_pu hM).1 (several_at_pu hM)

end Threshold

/-- The Cayley graph has a random spanning tree whose law is invariant under all automorphisms of the
graph. -/
theorem hasAutInvariantSpanningTree {R : ℕ} (hR : 1 ≤ R) : HasAutInvariantSpanningTree (Gr R) :=
  (hasAutInvariantSpanningTree_iff (gens_finite R) (gr_connected hR)).2 (hasInvariantSpanningTree hR)

/-! ## The theorem and the answer to the question -/

/-- For all large `R` the graph `Gr R` has the properties in the theorem. -/
theorem gr_spec : ∀ᶠ R in Filter.atTop, 1 / 2 < pu (Gr R) ∧ pu (Gr R) < 1 ∧
    SeveralAtThreshold (Gr R) ∧ HasInvariantSpanningTree (gens R) ∧
    HasAutInvariantSpanningTree (Gr R) ∧ ∀ᵐ U ∂law (Gr R), ¬ (fmsf (Gr R) U).Connected :=
  eventually_big.mono fun _ hM ↦ ⟨half_lt_pu hM, pu_lt_one hM, several_at_pu hM,
    hasInvariantSpanningTree hM.1, hasAutInvariantSpanningTree hM.1, fmsf_not_connected hM⟩

/-- **The theorem.** There is a Cayley graph of a finitely generated group with `p_u < 1` that has
almost surely more than one infinite cluster at `p_u`, and that has a random spanning tree whose
law is invariant under the group, and also one whose law is invariant under all automorphisms of the
graph. -/
theorem exists_cayley_graph : ∃ (Γ : Type) (_ : Group Γ) (S : Set Γ), Infinite Γ ∧ S.Finite ∧
    1 ∉ S ∧ Subgroup.closure S = ⊤ ∧ (SimpleGraph.mulCayley S).Connected ∧
    pu (SimpleGraph.mulCayley S) < 1 ∧ SeveralAtThreshold (SimpleGraph.mulCayley S) ∧
    HasInvariantSpanningTree S ∧ HasAutInvariantSpanningTree (SimpleGraph.mulCayley S) := by
  obtain ⟨R, hM⟩ := eventually_big.exists
  exact ⟨G, inferInstance, gens R, inferInstance, gens_finite R, one_notMem_gens R,
    closure_gens hM.1, gr_connected hM.1, pu_lt_one hM, several_at_pu hM,
    hasInvariantSpanningTree hM.1, hasAutInvariantSpanningTree hM.1⟩

/-- Property (i) does not imply property (ii). -/
theorem not_several_imp_no_tree : ¬ ∀ (Γ : Type) (_ : Group Γ) (S : Set Γ), S.Finite →
    Subgroup.closure S = ⊤ → pu (SimpleGraph.mulCayley S) < 1 →
      SeveralAtThreshold (SimpleGraph.mulCayley S) → ¬ HasInvariantSpanningTree S := by
  intro h
  obtain ⟨Γ, _, S, -, h1, -, h2, -, h3, h4, h5, -⟩ := exists_cayley_graph
  exact h Γ _ S h1 h2 h3 h4 h5

/-- **Question 11.31.** For Cayley graphs with `p_u < 1` there is no implication in either direction
between "almost surely more than one infinite cluster at `p_u`" and "no random spanning tree with an
invariant law". The second part is the theorem `exists_no_tree_and_unique` of the companion
module. -/
theorem question_11_31 :
    (¬ ∀ (Γ : Type) (_ : Group Γ) (S : Set Γ), S.Finite → Subgroup.closure S = ⊤ →
      pu (SimpleGraph.mulCayley S) < 1 →
        SeveralAtThreshold (SimpleGraph.mulCayley S) → ¬ HasInvariantSpanningTree S) ∧
    ¬ ∀ (Γ : Type) (_ : Group Γ) (S : Set Γ), S.Finite → Subgroup.closure S = ⊤ →
      pu (SimpleGraph.mulCayley S) < 1 →
        ¬ HasInvariantSpanningTree S → SeveralAtThreshold (SimpleGraph.mulCayley S) :=
  ⟨not_several_imp_no_tree, MinimalSpanningForests.exists_no_tree_and_unique⟩

/-- **Question 11.31** for random spanning trees whose law is invariant under all automorphisms of the
graph. The answer is the same. -/
theorem question_11_31_aut :
    (¬ ∀ (Γ : Type) (_ : Group Γ) (S : Set Γ), S.Finite → Subgroup.closure S = ⊤ →
      pu (SimpleGraph.mulCayley S) < 1 → SeveralAtThreshold (SimpleGraph.mulCayley S) →
        ¬ HasAutInvariantSpanningTree (SimpleGraph.mulCayley S)) ∧
    ¬ ∀ (Γ : Type) (_ : Group Γ) (S : Set Γ), S.Finite → Subgroup.closure S = ⊤ →
      pu (SimpleGraph.mulCayley S) < 1 →
        ¬ HasAutInvariantSpanningTree (SimpleGraph.mulCayley S) →
          SeveralAtThreshold (SimpleGraph.mulCayley S) := by
  refine ⟨fun h ↦ ?_, fun h ↦ MinimalSpanningForests.exists_no_tree_and_unique
    fun Γ _ S h1 h2 h3 h4 ↦ h Γ _ S h1 h2 h3 fun h5 ↦ h4 h5.hasInvariantSpanningTree⟩
  obtain ⟨Γ, _, S, -, h1, -, h2, -, h3, h4, -, h5⟩ := exists_cayley_graph
  exact h Γ _ S h1 h2 h3 h4 h5

end UniquenessThresholdSpanningTrees

/-! ## The second decomposition of the group -/

namespace UniquenessThresholdSpanningTrees

open Monoid

noncomputable section

/-- The factors of the second amalgam: `C'` (for `true`) and `Λ` (for `false`). -/
abbrev Fct2 : Bool → Type
  | true => C
  | false => L

instance : ∀ i, Group (Fct2 i)
  | true => inferInstanceAs (Group C)
  | false => inferInstanceAs (Group L)

/-- The inclusions of the infinite cyclic group generated by `c = ζ ζ' = η η'` in `C'` and `Λ`. -/
def cIncl2 : ∀ i, Multiplicative ℤ →* Fct2 i
  | true => zpowersHom C cc
  | false => jL.comp (zpowersHom C cc)

/-- The amalgam of `C'` and `Λ` over the infinite cyclic group generated by `c`. -/
abbrev G2 := PushoutI cIncl2

lemma cIncl2_injective : ∀ i, Function.Injective (cIncl2 i)
  | true => cIncl_injective true
  | false => jL_injective.comp (cIncl_injective true)

/-- The embedding of `C'` in the second amalgam. -/
def iZ : C →* G2 := PushoutI.of (φ := cIncl2) true

/-- The embedding of `Λ` in the second amalgam. -/
def iL : L →* G2 := PushoutI.of (φ := cIncl2) false

lemma iL_cc : iL (jL cc) = iZ cc := by
  have h1 := PushoutI.of_apply_eq_base cIncl2 false (Multiplicative.ofAdd 1)
  have h2 := PushoutI.of_apply_eq_base cIncl2 true (Multiplicative.ofAdd 1)
  have h : iL (jL (cc ^ (1 : ℤ))) = iZ (cc ^ (1 : ℤ)) := h1.trans h2.symm
  rwa [zpow_one] at h

/-- The homomorphism from the second amalgam to `Γ`. -/
def g2Hom : G2 →* G :=
  PushoutI.lift (fun | true => kG | false => gL) (kG.comp (zpowersHom C cc)) (by
    rintro (_ | _) <;> refine MonoidHom.ext fun k ↦ ?_
    · change gL (jL (cc ^ k.toAdd)) = gA (aZ (cc ^ k.toAdd))
      rw [gL_jL, aZ_cc]
    · rfl)

lemma g2Hom_iZ (c : C) : g2Hom (iZ c) = kG c :=
  PushoutI.lift_of (φ := cIncl2) _ _ _ (i := true) c

lemma g2Hom_iL (x : L) : g2Hom (iL x) = gL x :=
  PushoutI.lift_of (φ := cIncl2) _ _ _ (i := false) x

/-- The homomorphism from `Γ` to the second amalgam. -/
def g2Inv : G →* G2 :=
  gLift (aLift (iL.comp jL) iZ iL_cc) iL fun c ↦ (aLift_aC (iL.comp jL) iZ iL_cc c).symm

lemma g2Inv_gL (x : L) : g2Inv (gL x) = iL x := gLift_gL _ iL _ x

lemma g2Inv_kG (c : C) : g2Inv (kG c) = iZ c :=
  (gLift_gA (aLift (iL.comp jL) iZ iL_cc) iL _ (aZ c)).trans (aLift_aZ _ _ _ c)

lemma g2Inv_g2Hom (x : G2) : g2Inv (g2Hom x) = x := by
  induction x using PushoutI.induction_on with
  | of i k =>
    cases i
    · exact (congrArg g2Inv (g2Hom_iL k)).trans (g2Inv_gL k)
    · exact (congrArg g2Inv (g2Hom_iZ k)).trans (g2Inv_kG k)
  | base h =>
    rw [← PushoutI.of_apply_eq_base cIncl2 true]
    exact (congrArg g2Inv (g2Hom_iZ _)).trans (g2Inv_kG _)
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]

lemma g2Hom_g2Inv (x : G) : g2Hom (g2Inv x) = x := by
  have hL : ∀ y : L, g2Hom (g2Inv (gL y)) = gL y := fun y ↦ by rw [g2Inv_gL, g2Hom_iL]
  have hA : ∀ a : A, g2Hom (g2Inv (gA a)) = gA a := fun a ↦ by
    induction a using a_induction with
    | h1 => simp
    | h2 a c ih => rw [map_mul, map_mul, map_mul, ih, ← gL_jL, hL]
    | h3 a c ih =>
      rw [map_mul, map_mul, map_mul, ih]
      change _ * g2Hom (g2Inv (kG c)) = _
      rw [g2Inv_kG, g2Hom_iZ]; rfl
  induction x using PushoutI.induction_on with
  | of i k => cases i; exacts [hL k, hA k]
  | base h => rw [← gA_aC]; exact hA _
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]

/-- **Section 1.** `Γ` is also the amalgam of `C' = ⟨ζ, ζ'⟩` and `Λ` over the infinite cyclic group
generated by `c`. -/
def g2Equiv : G2 ≃* G := MulEquiv.ofBijective g2Hom
  ⟨Function.LeftInverse.injective g2Inv_g2Hom, fun x ↦ ⟨_, g2Hom_g2Inv x⟩⟩

end

end UniquenessThresholdSpanningTrees
