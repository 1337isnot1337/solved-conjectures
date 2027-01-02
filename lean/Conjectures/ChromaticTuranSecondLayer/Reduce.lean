import Conjectures.ChromaticTuranSecondLayer.Rule

/-!
# Reduction of the sharp case to a rule graph
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {r k : ℕ} {G : SimpleGraph V} {F : Frame r G}

namespace Frame

/-- The regular vertices. -/
abbrev Reg (F : Frame r G) := {v // v ∉ F.exc}

/-- The rule graph read off from a frame. -/
noncomputable abbrev rule (F : Frame r G) : SimpleGraph (F.Reg ⊕ F.pairs.edgeSet) :=
  ruleGraph F.pairs (fun x : F.Reg => F.root x) fun x => F.missed x

variable (hF : F.Sharp k) (hc : G.CliqueFree (r + 1))
  (hχ : ((r + k : ℕ) : ℕ∞) ≤ G.chromaticNumber)

include hF hc hχ

lemma missed_sub (v : V) : ∀ e ∈ F.missed v, e ∈ F.pairs.edgeSet := by
  intro e he
  obtain ⟨h, hh, rfl⟩ := mem_image.1 he
  exact (mem_edgeSet hF _).2 ⟨h, (mem_filter.1 hh).1, rfl⟩

lemma card_pairs : #F.pairs.edgeFinset = k := by
  have h1 : F.pairs.edgeFinset = F.exc.image F.pr := by
    ext e; rw [SimpleGraph.mem_edgeFinset, mem_edgeSet hF, mem_image]
  rw [← hF.card_exc, h1, card_image_of_injOn (pr_injOn hF hc hχ)]

lemma rule_cliqueFree : F.rule.CliqueFree (r + 1) := by
  have h1 : F.rule.CliqueFree (Fintype.card (Fin r) + 1) :=
    ruleGraph_cliqueFree (pairs_acyclic hF hc hχ)
  simpa only [Fintype.card_fin] using h1

omit hc hχ in
/-- The vertex of the rule graph that corresponds to `v`. -/
noncomputable def toRule (v : V) : F.Reg ⊕ F.pairs.edgeSet :=
  if hv : v ∈ F.exc then Sum.inr ⟨F.pr v, (mem_edgeSet hF _).2 ⟨v, hv, rfl⟩⟩ else Sum.inl ⟨v, hv⟩

omit hc hχ in
lemma toRule_exc {v : V} (hv : v ∈ F.exc) :
    toRule hF v = Sum.inr ⟨F.pr v, (mem_edgeSet hF _).2 ⟨v, hv, rfl⟩⟩ := by simp [toRule, hv]

omit hc hχ in
lemma toRule_reg {v : V} (hv : v ∉ F.exc) : toRule hF v = Sum.inl ⟨v, hv⟩ := by simp [toRule, hv]

lemma toRule_bijective : Function.Bijective (toRule hF) := by
  constructor
  · intro u v huv
    by_cases hu : u ∈ F.exc <;> by_cases hv : v ∈ F.exc
    · rw [toRule_exc hF hu, toRule_exc hF hv, Sum.inr.injEq, Subtype.mk.injEq] at huv
      exact pr_injOn hF hc hχ hu hv huv
    · rw [toRule_exc hF hu, toRule_reg hF hv] at huv; cases huv
    · rw [toRule_reg hF hu, toRule_exc hF hv] at huv; cases huv
    · rw [toRule_reg hF hu, toRule_reg hF hv, Sum.inl.injEq, Subtype.mk.injEq] at huv; exact huv
  · rintro (x | ⟨e, he⟩)
    · exact ⟨x.1, toRule_reg hF x.2⟩
    · obtain ⟨h, hh, rfl⟩ := (mem_edgeSet hF _).1 he
      exact ⟨h, toRule_exc hF hh⟩

lemma adj_toRule {u v : V} (huv : G.Adj u v) : F.rule.Adj (toRule hF u) (toRule hF v) := by
  by_cases hu : u ∈ F.exc <;> by_cases hv : v ∈ F.exc
  · rw [toRule_exc hF hu, toRule_exc hF hv, rule_inr_inr, ne_eq, Subtype.mk.injEq]
    exact fun h => huv.ne (pr_injOn hF hc hχ hu hv h)
  · rw [toRule_exc hF hu, toRule_reg hF hv, SimpleGraph.adj_comm, rule_inl_inr,
      pr_mem_missed hF hc hχ hu, not_not]
    exact huv.symm
  · rw [toRule_reg hF hu, toRule_exc hF hv, rule_inl_inr, pr_mem_missed hF hc hχ hv, not_not]
    exact huv
  · rw [toRule_reg hF hu, toRule_reg hF hv, rule_inl_inl]
    have h1 := rule_of_adj hF hc hχ hu hv huv
    convert h1

/-- A saturated graph with a sharp frame is its rule graph. -/
theorem exists_iso (hs : Saturated r G) : ∃ φ : G ≃g F.rule, ∀ v, φ v = toRule hF v := by
  have hcf : (F.rule.comap (toRule hF)).CliqueFree (r + 1) :=
    cliqueFree_of_hom (⟨toRule hF, fun h => h⟩ : F.rule.comap (toRule hF) →g F.rule)
      (rule_cliqueFree hF hc hχ)
  have h1 := hs _ (fun u v huv => adj_toRule hF hc hχ huv) hcf
  have heq : ∀ u v, F.rule.Adj (toRule hF u) (toRule hF v) ↔ G.Adj u v := fun u v =>
    iff_of_eq (congrArg (fun H : SimpleGraph V => H.Adj u v) h1)
  exact ⟨⟨Equiv.ofBijective _ (toRule_bijective hF hc hχ), fun {u v} => heq u v⟩, fun _ => rfl⟩

/-- **The sharp case is a saturated rule system.** -/
theorem ruleSys (hs : Saturated r G) :
    RuleSys F.pairs (fun x : F.Reg => F.root x) fun x => F.missed x := by
  obtain ⟨φ, -⟩ := exists_iso hF hc hχ hs
  have h0 : ∀ i e, e ∈ F.pairs.edgeSet → (e ∈ F.missed (F.c i) ↔ i ∈ e) := by
    intro i e he
    obtain ⟨h, hh, rfl⟩ := (mem_edgeSet hF e).1 he
    rw [pr_mem_missed hF hc hχ hh, ← (oth_spec hF hh).2, SimpleGraph.adj_comm]
  refine ⟨pairs_acyclic hF hc hχ, fun x => missed_sub hF hc hχ x, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · intro H hle hcf
    rw [Fintype.card_fin] at hcf
    have h1 : G ≤ H.comap φ := fun u v huv => hle (φ.map_rel_iff.2 huv)
    have h2 := hs _ h1 (cliqueFree_of_hom (⟨φ, fun h => h⟩ : H.comap φ →g H) hcf)
    have h3 : ∀ u v, H.Adj (φ u) (φ v) ↔ G.Adj u v := fun u v =>
      iff_of_eq (congrArg (fun H : SimpleGraph V => H.Adj u v) h2)
    ext a b
    obtain ⟨u, rfl⟩ := φ.surjective a
    obtain ⟨v, rfl⟩ := φ.surjective b
    exact (h3 u v).trans φ.map_rel_iff.symm
  · rw [Fintype.card_fin, card_pairs hF hc hχ]
    exact (Admissible.of_iso φ ⟨hc, hχ⟩).2
  · exact ⟨⟨F.c i, F.c_notMem i⟩, F.root_c i, h0 i⟩
  · by_cases hi : ∃ h ∈ F.exc, i ∈ F.pr h
    · obtain ⟨h, hh, hi⟩ := hi
      obtain ⟨x, hx1, hx2, hx3⟩ := exists_common hF hc hχ hh hi
      refine ⟨⟨x, hx1⟩, hx2, ?_⟩
      rw [eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨h', hh', rfl⟩ := mem_image.1 he
      exact (mem_filter.1 hh').2 (hx3 _ (mem_filter.1 hh').1)
    · refine ⟨⟨F.c i, F.c_notMem i⟩, F.root_c i, ?_⟩
      rw [eq_empty_iff_forall_notMem]
      intro e he
      have h1 := missed_sub hF hc hχ _ e he
      obtain ⟨h, hh, rfl⟩ := (mem_edgeSet hF e).1 h1
      exact hi ⟨h, hh, (h0 i _ h1).1 he⟩

end Frame

end ChromaticTuranSecondLayer
