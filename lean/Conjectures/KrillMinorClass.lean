import Conjectures.KrillMinorClass.Core
import Conjectures.KrillMinorClass.Labels
import Conjectures.KrillMinorClass.Small

/-!
# Minor classes without the `κ`-Erdős–Pósa property

Krill's Problem 1.20 asks for an uncountable cardinal `κ` and a graph `G` such that the class of
graphs with `G` as a topological minor, or the class of graphs with `G` as a minor, does not have
the `κ`-Erdős–Pósa property, and whether such a graph exists for every uncountable `κ`. We prove
that for every infinite cardinal `κ` there is one graph `G`, of size `κ⁺⁺`, that works for both
classes and for every class between `{G}` and the minor class.

The part of Komjáth's theorem on minor antichains that is needed is proved in
`Conjectures.KrillMinorClass.Labels`, so no published theorem is assumed.
`Conjectures.KrillMinorClass.Small` shows that `G` cannot be chosen independently of `κ`: both
classes have the `κ`-Erdős–Pósa property for every uncountable `κ` larger than the size of `G`.
-/

universe u

open Cardinal Order Set

namespace KrillMinorClass

theorem mk_lab {P : Type u} (hP : ℵ₀ ≤ #P) : #(Lab P) = #P := by
  have h1 : #(Sym2 P) ≤ #P := by
    refine (mk_le_of_surjective (f := fun p : P × P => s(p.1, p.2)) ?_).trans ?_
    · intro e
      induction e using Sym2.ind with
      | _ a b => exact ⟨(a, b), rfl⟩
    · rw [mk_prod, lift_id, mul_eq_self hP]
  rw [mk_sum, lift_id, lift_id]
  exact add_eq_left hP ((mk_subtype_le _).trans h1)

/-- **Theorem.** For every infinite cardinal `κ` there are graphs `G` and `Γ` such that

1. `Γ - X` contains a copy of `G` for every set `X` of fewer than `κ` vertices, and
2. `Γ` does not have two disjoint subgraphs that both contain `G` as a minor.

The graph `G` has `κ⁺⁺` vertices. -/
theorem exists_graphs (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (V W : Type u) (G : SimpleGraph V) (Γ : SimpleGraph W), #V = succ (succ κ) ∧
      (∀ X : Set W, #X < κ → G.IsContained (Γ.induce Xᶜ)) ∧
      ∀ H H' : Γ.Subgraph, IsMinor G H.coe → IsMinor G H'.coe → ¬ Disjoint H.verts H'.verts := by
  let I := κ.ord.ToType
  have hI : #I = κ := mk_ord_toType κ
  let P := (succ κ).out × I
  have hκ1 : κ < succ κ := lt_succ κ
  have h1 : ℵ₀ ≤ succ κ := hκ.trans hκ1.le
  have h2 : succ κ < succ (succ κ) := lt_succ _
  have hP : #P = succ κ := by
    rw [mk_prod, lift_id, lift_id, mk_out, hI, mul_eq_left h1 hκ1.le (aleph0_pos.trans_le hκ).ne']
  have hL : #(Lab P) = succ κ := by rw [mk_lab (hP ▸ h1), hP]
  let σ : P → I := Prod.snd
  have hσ : ∀ α, #I < #(σ ⁻¹' {α}) := by
    intro α
    rw [hI]
    refine hκ1.trans_le ?_
    rw [← mk_out (succ κ)]
    exact mk_le_of_injective (f := fun a => (⟨(a, α), rfl⟩ : σ ⁻¹' {α})) fun a b h =>
      congrArg (fun z : σ ⁻¹' {α} => z.1.1) h
  obtain ⟨T, N, J, hT, hN, hanti, hconn⟩ := exists_labels (succ κ) h1
  have ⟨j⟩ : Nonempty (Lab P ↪ T) := by
    change #(Lab P) ≤ #T
    rw [hL, hT]; exact h2.le
  have ⟨π⟩ : Nonempty (Sym2 I ↪ I) := by
    change #(Sym2 I) ≤ #I
    refine (mk_le_of_surjective (f := fun p : I × I => s(p.1, p.2)) ?_).trans ?_
    · intro e
      induction e using Sym2.ind with
      | _ a b => exact ⟨(a, b), rfl⟩
    · rw [mk_prod, lift_id, mul_eq_self (hI ▸ hκ)]
  have ⟨r⟩ : Nonempty N := mk_ne_zero_iff.1 (hN ▸ ((aleph0_pos.trans_le h1).trans h2).ne')
  have hcard : #(I × I) + #(I × Lab P) < #N := by
    simp only [mk_prod, lift_id, hI, hL, hN]
    exact add_lt_of_lt (h1.trans h2.le) (mul_lt_of_lt (h1.trans h2.le) (hκ1.trans h2) (hκ1.trans h2))
      (mul_lt_of_lt (h1.trans h2.le) (hκ1.trans h2) h2)
  refine ⟨_, _, graphG (fun x => J (j x)) r σ, graphΓ (fun x => J (j x)) r σ π, ?_,
    fun X hX => copy_avoiding (hI ▸ hκ) _ r σ π.injective X (hI ▸ hX),
    not_disjoint (hI ▸ hκ) π.injective hσ hcard (fun x y h => hanti _ _ (j.injective.ne h))
      fun x => hconn _⟩
  rw [mk_sum, mk_prod]
  simp only [lift_id, hI, hL, hN]
  rw [mul_eq_right (h1.trans h2.le) h2.le (aleph0_pos.trans_le h1).ne',
    add_eq_right (h1.trans h2.le) (hκ1.trans h2).le]

/-- **Corollary.** For every infinite cardinal `κ` there is a graph `G` of size `κ⁺⁺` such that no
class of graphs that contains `G` and is contained in the class of graphs with `G` as a minor has
the `κ`-Erdős–Pósa property or the Erdős–Pósa property. -/
theorem exists_graph_no_epp (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (V : Type u) (G : SimpleGraph V), #V = succ (succ κ) ∧
      ∀ 𝒢 : GraphClass.{u}, 𝒢.Mem G →
        (∀ (W : Type u) (H : SimpleGraph W), 𝒢.Mem H → IsMinor G H) →
        ¬ HasKappaEPP 𝒢 κ ∧ ¬ HasEPP 𝒢 := by
  obtain ⟨V, W, G, Γ, hV, h1, h2⟩ := exists_graphs κ hκ
  refine ⟨V, G, hV, fun 𝒢 hG h𝒢 => ?_⟩
  have hhit : ∀ X : Set W, #X < κ → ¬ Hits 𝒢 Γ X := by
    intro X hX h
    obtain ⟨f⟩ := h1 X hX
    exact h f.toSubgraph (𝒢.iso _ _ ⟨f.isoToSubgraph⟩ hG)
  have hdis : ∀ (ι : Type u) (a b : ι), a ≠ b → ¬ HasDisjoint 𝒢 Γ ι := by
    rintro ι a b hab ⟨H, hH, hd⟩
    exact h2 _ _ (h𝒢 _ _ (hH a)) (h𝒢 _ _ (hH b)) (hd a b hab)
  constructor
  · intro h
    rcases h W Γ with ⟨ι, hι, h⟩ | ⟨X, hX, h⟩
    · have : Infinite ι := infinite_iff.2 (hι ▸ hκ)
      obtain ⟨a, b, hab⟩ := exists_pair_ne ι
      exact hdis ι a b hab h
    · exact hhit X hX h
  · rintro ⟨f, hf⟩
    rcases hf 2 W Γ with ⟨H, hH, hd⟩ | ⟨X, -, h⟩
    · exact h2 _ _ (h𝒢 _ _ (hH 0)) (h𝒢 _ _ (hH 1)) (hd 0 1 (by decide))
    · exact hhit X ((X.finite_toSet.lt_aleph0).trans_le hκ) h

/-- **Answer to Krill's Problem 1.20.** For every infinite, in particular for every uncountable,
cardinal `κ` there is a graph `G` such that neither the class of graphs with `G` as a topological
minor nor the class of graphs with `G` as a minor has the `κ`-Erdős–Pósa property. These classes do
not have the Erdős–Pósa property either. -/
theorem krill_problem_1_20 (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (V : Type u) (G : SimpleGraph V), #V = succ (succ κ) ∧
      ¬ HasKappaEPP (topologicalMinorClass G) κ ∧ ¬ HasKappaEPP (minorClass G) κ ∧
      ¬ HasEPP (topologicalMinorClass G) ∧ ¬ HasEPP (minorClass G) := by
  obtain ⟨V, G, hV, h⟩ := exists_graph_no_epp κ hκ
  have hT := h (topologicalMinorClass G) (IsTopologicalMinor.of_isContained (.refl G))
    fun _ _ h => IsTopologicalMinor.isMinor h
  have hM := h (minorClass G) (IsTopologicalMinor.of_isContained (.refl G)).isMinor
    fun _ _ h => h
  exact ⟨V, G, hV, hT.1, hM.1, hT.2, hM.2⟩

section Further

/-! ### Dependence of the graph on the cardinal -/

/-- No single graph works for all uncountable cardinals: for every graph `G` there is an uncountable
cardinal `κ` such that both classes have the `κ'`-Erdős–Pósa property for every `κ' ≥ κ`. -/
theorem exists_uncountable_hasKappaEPP {V : Type u} (G : SimpleGraph V) :
    ∃ κ : Cardinal.{u}, ℵ₀ < κ ∧ ∀ κ', κ ≤ κ' →
      HasKappaEPP (topologicalMinorClass G) κ' ∧ HasKappaEPP (minorClass G) κ' := by
  refine ⟨succ (max #V ℵ₀), (le_max_right _ _).trans_lt (lt_succ _), fun κ' h => ?_⟩
  have h' : max #V ℵ₀ < κ' := (lt_succ _).trans_le h
  exact hasKappaEPP_of_card_lt ((le_max_right _ _).trans_lt h') G ((le_max_left _ _).trans_lt h')

/-- A minor of a graph does not have more vertices than the graph. -/
theorem IsMinor.card_le {V W : Type u} {G : SimpleGraph V} {Γ : SimpleGraph W}
    (h : IsMinor G Γ) : #V ≤ #W := by
  obtain ⟨B, hB⟩ := h
  have hne : ∀ x, (B x).Nonempty := fun x => ((connected_iff_cut _ _).1 (hB.connected x)).1
  choose c hc using hne
  refine mk_le_of_injective (f := c) fun x y hxy => ?_
  by_contra h
  exact Set.disjoint_left.1 (hB.disjoint x y h) (hc x) (hxy ▸ hc y)

end Further

end KrillMinorClass
