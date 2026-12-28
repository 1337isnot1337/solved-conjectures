/-
Strong valency and countable colorings (Erdős–Galvin–Hajnal 1975, Problem 1).

Problem 1 asks: if `H` is a family of `ℵ₁`-element subsets of `ω₁`, and there is no
point `x` with uncountably many edges meeting pairwise exactly in `{x}`, is there a countable
coloring with no monochromatic edge?  The statement is `StrongValencyAssertion`.

This module proves the ZFC theorems and implications of the written account:

* the transversal hypothesis implies the assertion;
* a Kurepa tree yields the transversal hypothesis (Galvin), hence the assertion;
* Máté's construction: a proper countably complete ideal, containing all countable sets,
  whose positive sets have a dense family of size `ℵ₁`, gives a counterexample;
* the nonstationary ideal on `ω₁` is such an ideal apart from the density, so its
  `ω₁`-density gives a counterexample;
* the ZFC facts on links and on families of at most `ℵ₁` edges, and the two examples.

No consistency or independence statement is proved here, and neither is the existence of a
Kurepa tree under `V = L` (Solovay) or of a dense ideal (Woodin).

Throughout, "countable" means finite or countably infinite.
-/
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic

namespace ErdosGalvinHajnalStrongValency

open Cardinal Set

universe u v

/-! ### The statements -/

/-- No point `x` carries uncountably many edges with pairwise intersection exactly `{x}`
(strong valency at most `ℵ₀` everywhere). -/
def HasCountableStrongValency {V : Type u} (H : Set (Set V)) : Prop :=
  ∀ x : V, ∀ S : Set (Set V), S ⊆ H →
    (∀ E ∈ S, ∀ F ∈ S, E ≠ F → E ∩ F = {x}) → S.Countable

/-- The coloring `c` takes at least two values on every edge of `H`. -/
def ProperColoring {V : Type u} {C : Type v} (H : Set (Set V)) (c : V → C) : Prop :=
  ∀ E ∈ H, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y

/-- The assertion of Problem 1 on the vertex set `V` (intended with `#V = ℵ₁`). -/
def StrongValencyAssertion (V : Type u) : Prop :=
  ∀ H : Set (Set V), (∀ E ∈ H, #E = ℵ_ 1) → HasCountableStrongValency H →
    ∃ c : V → ℕ, ProperColoring H c

/-- Functions `V → ℕ` indexed by `I`, any two distinct ones agreeing only on a countable set.
The transversal hypothesis at `ω₁` is this with `#V = ℵ₁` and `#I = ℵ₂`. -/
def TransversalHypothesis (I : Type v) (V : Type u) : Prop :=
  ∃ f : I → V → ℕ, ∀ i j : I, i ≠ j → {x : V | f i x = f j x}.Countable

/-- A proper `σ`-complete ideal on `V` containing every countable set. -/
structure IsUniformSigmaIdeal {V : Type u} (J : Set (Set V)) : Prop where
  subset_mem : ∀ N ∈ J, ∀ M ⊆ N, M ∈ J
  iUnion_mem : ∀ N : ℕ → Set V, (∀ m, N m ∈ J) → (⋃ m, N m) ∈ J
  countable_mem : ∀ s : Set V, s.Countable → s ∈ J
  univ_notMem : Set.univ ∉ J

/-- The nonzero part of `P(V)/J` has an order-dense family indexed by `V` (repetitions
allowed): there are `J`-positive sets `D i` such that every `J`-positive set contains one of
them modulo `J`. -/
def HasDenseFamily {V : Type u} (J : Set (Set V)) : Prop :=
  ∃ D : V → Set V, (∀ i, D i ∉ J) ∧ ∀ C : Set V, C ∉ J → ∃ i, D i \ C ∈ J

/-- A tree with levels indexed by `V` (meant to have order type `ω₁`) and countable levels:
levels increase strictly and each node has exactly one predecessor on every lower level.
Levels may be empty here; a cofinal branch forces every level to be inhabited. -/
structure CountableLevelTree (V : Type u) [LinearOrder V] where
  Node : Type u
  [order : PartialOrder Node]
  level : Node → V
  level_lt : ∀ s t : Node, s < t → level s < level t
  below : ∀ (t : Node) (β : V), β < level t → ∃! s : Node, s < t ∧ level s = β
  level_countable : ∀ β : V, {t : Node | level t = β}.Countable

attribute [instance] CountableLevelTree.order

/-- The cofinal branches: one node on every level, increasing with the level. -/
def CountableLevelTree.Branch {V : Type u} [LinearOrder V] (T : CountableLevelTree V) :
    Type u :=
  {b : V → T.Node // (∀ β, T.level (b β) = β) ∧ StrictMono b}

/-- There is a Kurepa tree: countable levels and at least `ℵ₂` cofinal branches. -/
def HasKurepaTree (V : Type u) [LinearOrder V] : Prop :=
  ∃ T : CountableLevelTree V, ℵ_ 2 ≤ #T.Branch

/-- Agreement on a countable set is the same as having no common value on uncountably many
columns (no monochromatic `2 × ℵ₁` rectangle). -/
theorem countable_agreement_iff {V : Type u} (f g : V → ℕ) :
    {y | f y = g y}.Countable ↔ ∀ n, {y | f y = n ∧ g y = n}.Countable := by
  constructor
  · exact fun h n => h.mono fun y hy => hy.1.trans hy.2.symm
  · intro h
    refine (countable_iUnion h).mono fun y (hy : f y = g y) => ?_
    exact mem_iUnion.2 ⟨f y, rfl, hy.symm⟩

/-- The valency bound, in the form "no `ℵ₁` distinct edges `E ξ`, `ξ ∈ V`, meeting pairwise
in `{x}`". -/
theorem hasCountableStrongValency_iff {V : Type u} (hV : #V = ℵ_ 1) (H : Set (Set V)) :
    HasCountableStrongValency H ↔
      ¬ ∃ (x : V) (E : V → Set V), Function.Injective E ∧ (∀ ξ, E ξ ∈ H) ∧
        ∀ ξ η, ξ ≠ η → E ξ ∩ E η = {x} := by
  have hunc : ¬ Countable V := by
    rw [← mk_le_aleph0_iff, hV, not_le]; exact aleph0_lt_aleph_one
  constructor
  · rintro h ⟨x, E, hE, hH, hp⟩
    have hS := h x (range E) (range_subset_iff.2 hH) (by
      rintro _ ⟨ξ, rfl⟩ _ ⟨η, rfl⟩ hne
      exact hp ξ η fun h => hne (h ▸ rfl))
    have := hS.to_subtype
    exact hunc (Function.Injective.countable (f := rangeFactorization E)
      fun a b hab => hE (congrArg Subtype.val hab))
  · intro h x S hS hp
    by_contra hc
    have h1 : ℵ_ 1 ≤ #S := by
      rw [← succ_aleph0]
      exact Order.succ_le_of_lt (not_le.1 fun h => hc (le_aleph0_iff_set_countable.1 h))
    obtain ⟨e⟩ := (le_def V S).1 (hV ▸ h1)
    refine h ⟨x, fun ξ => (e ξ : Set V), Subtype.val_injective.comp e.injective,
      fun ξ => hS (e ξ).2, fun ξ η hne => ?_⟩
    exact hp _ (e ξ).2 _ (e η).2 fun h => hne (e.injective (Subtype.ext h))

/-! ### Orders of type `ω₁` -/

/-- Every set of size `ℵ₁` has a well-order all of whose proper initial segments are
countable. -/
theorem exists_omegaOne_order (V : Type u) (hV : #V = ℵ_ 1) :
    ∃ _ : LinearOrder V, WellFoundedLT V ∧ ∀ a : V, (Iio a).Countable := by
  have h : #V = #((ℵ_ 1 : Cardinal.{u}).ord.ToType) := by rw [hV, mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.1 h
  let : LinearOrder V := LinearOrder.lift' e e.injective
  have hlt : ∀ a b : V, a < b ↔ e a < e b := fun _ _ => Iff.rfl
  refine ⟨this, InvImage.wf e wellFounded_lt, fun a => ?_⟩
  have h1 : (Iio (e a)).Countable := by
    rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
    have h2 := mk_Iio_lt (e a) (by rw [mk_ord_toType, Ordinal.type_toType])
    rwa [mk_ord_toType] at h2
  exact (h1.preimage e.injective).mono fun b hb => (hlt b a).1 hb

theorem uncountable_of_mk {V : Type u} (hV : #V = ℵ_ 1) : Uncountable V := by
  rw [← aleph0_lt_mk_iff, hV]; exact aleph0_lt_aleph_one

theorem mk_eq_aleph_one_of_not_countable {V : Type u} (hV : #V = ℵ_ 1) {s : Set V}
    (hs : ¬ s.Countable) : #s = ℵ_ 1 := by
  refine le_antisymm (hV ▸ mk_set_le s) ?_
  rw [← succ_aleph0]
  exact Order.succ_le_of_lt (not_le.1 fun h => hs (le_aleph0_iff_set_countable.1 h))

theorem not_countable_of_mk {V : Type u} {s : Set V} (hs : #s = ℵ_ 1) : ¬ s.Countable := by
  rw [← le_aleph0_iff_set_countable, hs, not_le]; exact aleph0_lt_aleph_one

theorem nontrivial_of_mk {V : Type u} {s : Set V} (hs : #s = ℵ_ 1) : s.Nontrivial := by
  by_contra h
  exact not_countable_of_mk hs (not_nontrivial_iff.1 h).finite.countable

section Order

variable {V : Type u} [LinearOrder V] [WellFoundedLT V] [Uncountable V]

omit [WellFoundedLT V] [Uncountable V] in
theorem countable_Iic (hI : ∀ a : V, (Iio a).Countable) (a : V) : (Iic a).Countable := by
  rw [← Iio_insert]; exact (hI a).insert a

omit [WellFoundedLT V] in
/-- Countable sets are bounded. -/
theorem exists_forall_lt (hI : ∀ a : V, (Iio a).Countable) {s : Set V} (hs : s.Countable) :
    ∃ b, ∀ a ∈ s, a < b := by
  by_contra h
  push Not at h
  refine not_countable_univ (α := V) ((hs.biUnion fun a _ => countable_Iic hI a).mono ?_)
  intro b _
  obtain ⟨a, ha, hab⟩ := h b
  exact mem_biUnion ha hab

/-- The points closed under the bound `b`. -/
def closurePoints (b : V → V) : Set V := {c | ∀ x < c, b x < c}

theorem isClub_closurePoints (hI : ∀ a : V, (Iio a).Countable) (b : V → V) :
    IsClub (closurePoints b) := by
  refine ⟨fun d hd _ _ a ha x hx => ?_, fun a => ?_⟩
  · obtain ⟨c, hc, hxc⟩ := (lt_isLUB_iff ha).1 hx
    exact (hd hc x hxc).trans_le (ha.1 hc)
  · have step : ∀ t : V, ∃ u, t < u ∧ ∀ z ≤ t, b z < u := by
      intro t
      obtain ⟨u, hu⟩ := exists_forall_lt hI (((countable_Iic hI t).image b).insert t)
      exact ⟨u, hu t (mem_insert _ _), fun z hz =>
        hu _ (mem_insert_of_mem _ (mem_image_of_mem b hz))⟩
    choose nxt hlt hb using step
    let t : ℕ → V := fun m => nxt^[m] a
    have ht : ∀ m, t (m + 1) = nxt (t m) := fun m => Function.iterate_succ_apply' _ _ _
    have hne : {c : V | ∀ m, t m < c}.Nonempty := by
      obtain ⟨c, hc⟩ := exists_forall_lt hI (countable_range t)
      exact ⟨c, fun m => hc _ ⟨m, rfl⟩⟩
    obtain ⟨c, hc, hmin⟩ := (wellFounded_lt (α := V)).has_min _ hne
    refine ⟨c, fun z hz => ?_, (hc 0).le⟩
    have : ∃ m, z ≤ t m := by
      by_contra h
      push Not at h
      exact hmin z h hz
    obtain ⟨m, hm⟩ := this
    exact (hb (t m) z hm).trans (ht m ▸ hc (m + 1))

/-- One countable coloring separating `x` from every `y` in `(x, b x]`. -/
theorem exists_separating_coloring (hI : ∀ a : V, (Iio a).Countable) (b : V → V) :
    ∃ g : V → ℕ, ∀ x y, x < y → y ≤ b x → g x ≠ g y := by
  let r : Setoid V :=
    { r := fun x y => ∀ c ∈ closurePoints b, c ≤ x ↔ c ≤ y
      iseqv := ⟨fun _ _ _ => Iff.rfl, fun h c hc => (h c hc).symm,
        fun h h' c hc => (h c hc).trans (h' c hc)⟩ }
  have hfib : ∀ q : Quotient r, {y | Quotient.mk r y = q}.Countable := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨u, hu⟩ := exists_forall_lt hI (countable_singleton x)
    obtain ⟨c, hc, huc⟩ := (isClub_closurePoints hI b).isCofinal u
    refine (hI c).mono fun y hy => ?_
    have hyx := Quotient.exact hy c hc
    have hxc : x < c := (hu x rfl).trans_le huc
    exact not_le.1 fun h => not_le.2 hxc (hyx.1 h)
  choose F hF using fun q => countable_iff_exists_injOn.1 (hfib q)
  refine ⟨fun y => F (Quotient.mk r y) y, fun x y hxy hyb h => hxy.ne ?_⟩
  have hq : Quotient.mk r x = Quotient.mk r y := by
    refine Quotient.sound fun c hc => ⟨fun h => h.trans hxy.le, fun h => ?_⟩
    exact not_lt.1 fun hxc => not_le.2 (hyb.trans_lt (hc x hxc)) h
  change F (Quotient.mk r x) x = F (Quotient.mk r y) y at h
  rw [← hq] at h
  exact hF (Quotient.mk r x) rfl hq.symm h

/-! ### The transversal hypothesis gives a countable coloring -/

/-- Transversal rows color every family with countable strong valency whose edges have at
least two points. -/
theorem exists_coloring_of_transversal_of_nontrivial (hI : ∀ a : V, (Iio a).Countable)
    (hV : #V = ℵ_ 1) {I : Type v} (hIc : #I = ℵ_ 2) (ht : TransversalHypothesis I V)
    (H : Set (Set V)) (hnt : ∀ E ∈ H, E.Nontrivial) (hval : HasCountableStrongValency H) :
    ∃ c : V → ℕ, ProperColoring H c := by
  obtain ⟨f, hf⟩ := ht
  -- row `i` is exceptional at `x`
  let Exc : I → V → Prop := fun i x =>
    ∀ a : V, ∃ E ∈ H, x ∈ E ∧ (∀ y ∈ E, f i y = f i x) ∧ ∀ y ∈ E, y ≠ x → a < y
  have hexc : ∀ x, {i | Exc i x}.Countable := by
    intro x
    by_contra hc
    have : ∃ n, ¬ {i | Exc i x ∧ f i x = n}.Countable := by
      by_contra h
      push Not at h
      refine hc ((countable_iUnion h).mono fun i (hi : Exc i x) => ?_)
      exact mem_iUnion.2 ⟨f i x, show Exc i x ∧ f i x = f i x from ⟨hi, rfl⟩⟩
    obtain ⟨n, hn⟩ := this
    have h1 : ℵ_ 1 ≤ #{i | Exc i x ∧ f i x = n} := by
      rw [← succ_aleph0]
      exact Order.succ_le_of_lt (not_le.1 fun h => hn (le_aleph0_iff_set_countable.1 h))
    have h2 : lift.{v} #V ≤ lift.{u} #{i | Exc i x ∧ f i x = n} := by
      rw [hV, lift_aleph, Ordinal.lift_one]
      have := lift_le.{u}.2 h1
      rwa [lift_aleph, Ordinal.lift_one] at this
    obtain ⟨e⟩ := lift_mk_le'.1 h2
    let X : V → Set V := fun ξ => {y | f (e ξ) y = n}
    have hcut : ∀ ξ, ∃ a : V, ∀ y ∈ insert x (⋃ η ∈ Iio ξ, X ξ ∩ X η), y < a := by
      intro ξ
      refine exists_forall_lt hI (Countable.insert x ((hI ξ).biUnion fun η hη => ?_))
      exact hf (e ξ) (e η) (fun h => (ne_of_gt hη) (e.injective (Subtype.ext h))) |>.mono
        fun y hy => hy.1.trans hy.2.symm
    choose a ha using hcut
    have hE : ∀ ξ, ∃ E ∈ H, x ∈ E ∧ (∀ y ∈ E, y ∈ X ξ) ∧ ∀ y ∈ E, y ≠ x → a ξ < y := by
      intro ξ
      obtain ⟨E, hEH, hxE, hmono, hhigh⟩ := (e ξ).2.1 (a ξ)
      exact ⟨E, hEH, hxE, fun y hy => (hmono y hy).trans (e ξ).2.2, hhigh⟩
    choose E hEH hxE hEX hhigh using hE
    have hpair : ∀ ξ η, η < ξ → E ξ ∩ E η = {x} := by
      intro ξ η hη
      refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨hxE ξ, hxE η⟩)
      by_contra hyx
      refine lt_asymm (hhigh ξ y hy.1 hyx) (ha ξ y (mem_insert_of_mem _ ?_))
      exact mem_biUnion (s := Iio ξ) hη ⟨hEX ξ y hy.1, hEX η y hy.2⟩
    refine (hasCountableStrongValency_iff hV H).1 hval ⟨x, E, ?_, hEH, fun ξ η hne => ?_⟩
    · intro ξ η h
      by_contra hne
      obtain ⟨y, hy, hyx⟩ := (hnt _ (hEH ξ)).exists_ne x
      have hi : E ξ ∩ E η = {x} := by
        rcases lt_or_gt_of_ne hne with h' | h'
        · rw [inter_comm]; exact hpair η ξ h'
        · exact hpair ξ η h'
      rw [← h, inter_self] at hi
      exact hyx (mem_singleton_iff.1 (hi ▸ hy))
    · rcases lt_or_gt_of_ne hne with h' | h'
      · rw [inter_comm]; exact hpair η ξ h'
      · exact hpair ξ η h'
  have hrow : ∃ i, ∀ x, ¬ Exc i x := by
    by_contra h
    push Not at h
    choose x hx using h
    choose F hF using fun y => countable_iff_exists_injOn.1 (hexc y)
    have hinj : Function.Injective (fun i => (x i, F (x i) i)) := by
      intro i j h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      dsimp only at h1 h2
      rw [← h1] at h2
      exact hF (x i) (hx i) (h1 ▸ hx j) h2
    have h1 := lift_mk_le_lift_mk_of_injective hinj
    have h2 : #(V × ℕ) = ℵ_ 1 := by
      rw [mk_prod, hV, mk_nat, lift_aleph, Ordinal.lift_one, lift_aleph0]
      exact mul_eq_left (aleph0_le_aleph 1) (aleph0_le_aleph 1) aleph0_ne_zero
    rw [hIc, h2, lift_aleph, lift_aleph, Ordinal.lift_ofNat, Ordinal.lift_one] at h1
    exact not_le.2 (aleph_lt_aleph.2 one_lt_two) h1
  obtain ⟨i, hi⟩ := hrow
  have hb : ∀ x, ∃ b, x ≤ b ∧ ∀ E ∈ H, x ∈ E → (∀ y ∈ E, f i y = f i x) →
      ∃ y ∈ E, y ≠ x ∧ y ≤ b := by
    intro x
    have := hi x
    simp only [Exc, not_forall] at this
    obtain ⟨a, ha⟩ := this
    refine ⟨max a x, le_max_right _ _, fun E hE hx hm => ?_⟩
    by_contra h
    push Not at h
    exact ha ⟨E, hE, hx, hm, fun y hy hyx => (le_max_left a x).trans_lt (h y hy hyx)⟩
  choose b hxb hb using hb
  obtain ⟨g, hg⟩ := exists_separating_coloring hI b
  refine ⟨fun y => Nat.pair (f i y) (g y), fun E hE => ?_⟩
  by_contra hmono
  push Not at hmono
  obtain ⟨x, hx, hmin⟩ := (wellFounded_lt (α := V)).has_min E (hnt E hE).nonempty
  obtain ⟨y, hy, hyx, hyb⟩ := hb x E hE hx fun y hy => (Nat.pair_eq_pair.1 (hmono y hy x hx)).1
  have hxy : x < y := lt_of_le_of_ne (not_lt.1 (hmin y hy)) hyx.symm
  exact hg x y hxy hyb (Nat.pair_eq_pair.1 (hmono x hx y hy)).2

end Order

/-- **The transversal hypothesis implies the assertion of Problem 1.** -/
theorem strongValencyAssertion_of_transversal {V : Type u} {I : Type v} (hV : #V = ℵ_ 1)
    (hI : #I = ℵ_ 2) (ht : TransversalHypothesis I V) : StrongValencyAssertion V := by
  intro H hsize hval
  obtain ⟨_, _, hIio⟩ := exists_omegaOne_order V hV
  have := uncountable_of_mk hV
  exact exists_coloring_of_transversal_of_nontrivial hIio hV hI ht H
    (fun E hE => nontrivial_of_mk (hsize E hE)) hval

/-- The same conclusion when the edges are only assumed to have at least two points. -/
theorem exists_coloring_of_transversal {V : Type u} {I : Type v} (hV : #V = ℵ_ 1)
    (hI : #I = ℵ_ 2) (ht : TransversalHypothesis I V) (H : Set (Set V))
    (hnt : ∀ E ∈ H, E.Nontrivial) (hval : HasCountableStrongValency H) :
    ∃ c : V → ℕ, ProperColoring H c := by
  obtain ⟨_, _, hIio⟩ := exists_omegaOne_order V hV
  have := uncountable_of_mk hV
  exact exists_coloring_of_transversal_of_nontrivial hIio hV hI ht H hnt hval

/-! ### Galvin's argument: Kurepa trees give transversal rows -/

theorem transversal_of_hasKurepaTree {V : Type u} [LinearOrder V]
    (hI : ∀ a : V, (Iio a).Countable) (hK : HasKurepaTree V) :
    ∃ I : Type u, #I = ℵ_ 2 ∧ TransversalHypothesis I V := by
  obtain ⟨T, hT⟩ := hK
  obtain ⟨S, hS⟩ := le_mk_iff_exists_set.1 hT
  refine ⟨S, hS, ?_⟩
  choose lab hlab using fun β => countable_iff_exists_injOn.1 (T.level_countable β)
  refine ⟨fun b β => lab β (b.1.1 β), fun b b' hne => ?_⟩
  have : ∃ γ, b.1.1 γ ≠ b'.1.1 γ := by
    by_contra h
    push Not at h
    exact hne (Subtype.ext (Subtype.ext (funext h)))
  obtain ⟨γ, hγ⟩ := this
  refine (show (Iic γ).Countable by rw [← Iio_insert]; exact (hI γ).insert γ).mono fun β (hβ : lab β (b.1.1 β) = lab β (b'.1.1 β)) => ?_
  refine not_lt.1 fun hlt => hγ ?_
  have heq : b.1.1 β = b'.1.1 β := hlab β (b.1.2.1 β) (b'.1.2.1 β) hβ
  have hlev : γ < T.level (b.1.1 β) := by rw [b.1.2.1 β]; exact hlt
  exact (T.below (b.1.1 β) γ hlev).unique ⟨b.1.2.2 hlt, b.1.2.1 γ⟩
    ⟨heq ▸ b'.1.2.2 hlt, b'.1.2.1 γ⟩

/-- A Kurepa tree on an order of type `ω₁` implies the assertion of Problem 1. -/
theorem strongValencyAssertion_of_hasKurepaTree {V : Type u} [LinearOrder V]
    (hI : ∀ a : V, (Iio a).Countable) (hV : #V = ℵ_ 1) (hK : HasKurepaTree V) :
    StrongValencyAssertion V := by
  obtain ⟨I, hIc, ht⟩ := transversal_of_hasKurepaTree hI hK
  exact strongValencyAssertion_of_transversal hV hIc ht

/-! ### Máté's conditional counterexample -/

theorem IsUniformSigmaIdeal.union_mem {V : Type u} {J : Set (Set V)} (hJ : IsUniformSigmaIdeal J)
    {M N : Set V} (hM : M ∈ J) (hN : N ∈ J) : M ∪ N ∈ J := by
  refine hJ.subset_mem _ (hJ.iUnion_mem (fun m => if m = 0 then M else N) fun m => ?_) _ ?_
  · split_ifs <;> assumption
  · exact union_subset (subset_iUnion_of_subset 0 (by simp))
      (subset_iUnion_of_subset 1 (by simp))

/-- A uniform `σ`-ideal on `ω₁` with a dense family of size `ℵ₁` gives a family of
`ℵ₁`-element edges with countable strong valency and no countable proper coloring. -/
theorem mate_counterexample {V : Type u} (hV : #V = ℵ_ 1) (J : Set (Set V))
    (hJ : IsUniformSigmaIdeal J) (hD : HasDenseFamily J) :
    ∃ H : Set (Set V), (∀ E ∈ H, #E = ℵ_ 1) ∧ HasCountableStrongValency H ∧
      ∀ c : V → ℕ, ¬ ProperColoring H c := by
  obtain ⟨_, _, hIio⟩ := exists_omegaOne_order V hV
  have := uncountable_of_mk hV
  obtain ⟨D, hDpos, hdense⟩ := hD
  let B : V → Set V := fun i => D i \ Iic i
  have hpos : ∀ i, ∀ N ∈ J, B i \ N ∉ J := by
    intro i N hN h
    refine hDpos i (hJ.subset_mem _
      (hJ.union_mem (hJ.union_mem h hN) (hJ.countable_mem _ (countable_Iic hIio i))) _ ?_)
    intro y hy
    by_cases h1 : y ∈ Iic i
    · exact Or.inr h1
    by_cases h2 : y ∈ N
    · exact Or.inl (Or.inr h2)
    exact Or.inl (Or.inl ⟨⟨hy, h1⟩, h2⟩)
  refine ⟨{E | ∃ i, ∃ N ∈ J, E = B i \ N}, ?_, ?_, ?_⟩
  · rintro _ ⟨i, N, hN, rfl⟩
    exact mk_eq_aleph_one_of_not_countable hV fun h => hpos i N hN (hJ.countable_mem _ h)
  · intro x S hS hp
    by_cases hsub : S.Subsingleton
    · exact hsub.finite.countable
    have hx : ∀ E ∈ S, x ∈ E := by
      intro E hE
      obtain ⟨F, hF, hne⟩ := (not_subsingleton_iff.1 hsub).exists_ne E
      exact ((hp E hE F hF hne.symm).symm.subset rfl).1
    choose idx N hN hEq using fun E : S => hS E.2
    have hlt : ∀ E : S, idx E < x := by
      intro E
      have := hx E E.2
      rw [hEq E] at this
      exact not_le.1 this.1.2
    have hinj : Function.Injective (fun E : S => (⟨idx E, hlt E⟩ : Iio x)) := by
      intro E F h
      have hidx : idx E = idx F := congrArg Subtype.val h
      by_contra hne
      have hi := hp E E.2 F F.2 fun h => hne (Subtype.ext h)
      refine hpos (idx E) _ (hJ.union_mem (hN E) (hN F))
        (hJ.countable_mem _ ((countable_singleton x).mono ?_))
      rw [← hi]
      intro y hy
      constructor
      · rw [hEq E]; exact ⟨hy.1, fun h => hy.2 (Or.inl h)⟩
      · rw [hEq F, ← hidx]; exact ⟨hy.1, fun h => hy.2 (Or.inr h)⟩
    have := (hIio x).to_subtype
    exact countable_coe_iff.1 hinj.countable
  · intro c hc
    have : ∃ n, c ⁻¹' {n} ∉ J := by
      by_contra h
      push Not at h
      refine hJ.univ_notMem (hJ.subset_mem _ (hJ.iUnion_mem _ h) _ fun y _ => ?_)
      exact mem_iUnion.2 ⟨c y, rfl⟩
    obtain ⟨n, hn⟩ := this
    obtain ⟨i, hi⟩ := hdense _ hn
    have hN : B i \ c ⁻¹' {n} ∈ J :=
      hJ.subset_mem _ hi _ (sdiff_subset_sdiff_left sdiff_subset)
    obtain ⟨y, hy, z, hz, hne⟩ := hc _ ⟨i, _, hN, rfl⟩
    rw [Set.sdiff_sdiff_right_self] at hy hz
    exact hne (hy.2.trans hz.2.symm)

/-- A uniform `σ`-ideal with a dense family refutes the assertion of Problem 1. -/
theorem not_strongValencyAssertion_of_denseIdeal {V : Type u} (hV : #V = ℵ_ 1)
    (J : Set (Set V)) (hJ : IsUniformSigmaIdeal J) (hD : HasDenseFamily J) :
    ¬ StrongValencyAssertion V := fun h => by
  obtain ⟨H, hs, hv, hc⟩ := mate_counterexample hV J hJ hD
  obtain ⟨c, hcol⟩ := h H hs hv
  exact hc c hcol

/-! ### The nonstationary ideal -/

/-- The nonstationary ideal: sets disjoint from some club. -/
def nonstationaryIdeal (V : Type u) [LinearOrder V] : Set (Set V) := {N | ¬ IsStationary N}

theorem isUniformSigmaIdeal_nonstationary {V : Type u} [LinearOrder V] [WellFoundedLT V]
    [Uncountable V] (hI : ∀ a : V, (Iio a).Countable) :
    IsUniformSigmaIdeal (nonstationaryIdeal V) := by
  have hcof : Order.cof V ≠ ℵ₀ := by
    intro h
    obtain ⟨s, hs, hc⟩ := Order.exists_cof_eq V
    have hsc : s.Countable := le_aleph0_iff_set_countable.1 (hc.trans h).le
    obtain ⟨b, hb⟩ := exists_forall_lt hI hsc
    obtain ⟨a, ha, hba⟩ := hs b
    exact not_le.2 (hb a ha) hba
  refine ⟨fun N hN M hM h => hN (h.mono hM), fun N hN => ?_, fun s hs => ?_, fun h => ?_⟩
  · have : ∀ m, ∃ t, IsClub t ∧ Disjoint (N m) t := fun m => not_isStationary_iff.1 (hN m)
    choose C hC hd using this
    refine not_isStationary_iff.2 ⟨⋂ m, C m, IsClub.iInter_of_countable hcof hC, ?_⟩
    exact disjoint_iUnion_left.2 fun m => (hd m).mono_right (iInter_subset _ m)
  · obtain ⟨b, hb⟩ := exists_forall_lt hI hs
    refine not_isStationary_iff.2 ⟨Ici b, ⟨fun d hd hne _ a ha => ?_, fun a => ?_⟩, ?_⟩
    · obtain ⟨c, hc⟩ := hne
      exact (show b ≤ c from hd hc).trans (ha.1 hc)
    · exact ⟨max a b, le_max_right _ _, le_max_left _ _⟩
    · exact disjoint_left.2 fun a ha hba => not_le.2 (hb a ha) hba
  · exact h IsStationary.univ

/-- If the nonstationary ideal on `ω₁` is `ω₁`-dense, the assertion of Problem 1 fails. -/
theorem not_strongValencyAssertion_of_nonstationary_dense {V : Type u} [LinearOrder V]
    [WellFoundedLT V] (hI : ∀ a : V, (Iio a).Countable) (hV : #V = ℵ_ 1)
    (hD : HasDenseFamily (nonstationaryIdeal V)) : ¬ StrongValencyAssertion V :=
  have := uncountable_of_mk hV
  not_strongValencyAssertion_of_denseIdeal hV _ (isUniformSigmaIdeal_nonstationary hI) hD

/-! ### ZFC facts on links and on small families -/

/-- `A` has no uncountable pairwise disjoint subfamily. -/
def NoUncountableDisjoint {V : Type u} (A : Set (Set V)) : Prop :=
  ∀ S ⊆ A, S.PairwiseDisjoint id → S.Countable

/-- The link of `H` at `x`. -/
def link {V : Type u} (H : Set (Set V)) (x : V) : Set (Set V) :=
  (fun E => E \ {x}) '' {E ∈ H | x ∈ E}

theorem noUncountableDisjoint_link {V : Type u} {H : Set (Set V)}
    (hval : HasCountableStrongValency H) (x : V) : NoUncountableDisjoint (link H x) := by
  intro S hS hd
  have hx : ∀ A ∈ S, x ∉ A ∧ insert x A ∈ H := by
    intro A hA
    obtain ⟨E, ⟨hE, hxE⟩, rfl⟩ := hS hA
    exact ⟨fun h => h.2 rfl, by rwa [insert_sdiff_singleton, insert_eq_of_mem hxE]⟩
  have hinj : InjOn (insert x) S := by
    intro A hA B hB h
    have := congrArg (· \ {x}) h
    simpa [(hx A hA).1, (hx B hB).1] using this
  have h := hval x (insert x '' S) (image_subset_iff.2 fun A hA => (hx A hA).2) (by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    have hAB : Disjoint A B := hd hA hB fun h => hne (h ▸ rfl)
    rw [← insert_inter_distrib, hAB.inter_eq, insert_empty_eq])
  exact (mapsTo_image (insert x) S).countable_of_injOn hinj h

section Ulam

variable {V : Type u} [LinearOrder V] [Uncountable V]

/-- The indices `ξ` for which some member of `A` lies in one of the Ulam sets
`{β > ξ | code β ξ = n}`. -/
def ulamExceptional (code : V → V → ℕ) (A : Set (Set V)) : Set V :=
  {ξ | ∃ n, ∃ E ∈ A, E ⊆ {β | ξ < β ∧ code β ξ = n}}

omit [Uncountable V] in
theorem countable_ulamExceptional {code : V → V → ℕ} (hcode : ∀ β, InjOn (code β) (Iio β))
    {A : Set (Set V)} (hne : ∀ E ∈ A, E.Nonempty) (hA : NoUncountableDisjoint A) :
    (ulamExceptional code A).Countable := by
  have h : ∀ n, {ξ | ∃ E ∈ A, E ⊆ {β | ξ < β ∧ code β ξ = n}}.Countable := by
    intro n
    set X := {ξ | ∃ E ∈ A, E ⊆ {β | ξ < β ∧ code β ξ = n}}
    choose E hE hsub using fun ξ : X => ξ.2
    have hdisj : ∀ ξ η : X, ξ ≠ η → Disjoint (E ξ) (E η) := by
      intro ξ η hne'
      refine disjoint_left.2 fun β h1 h2 => hne' (Subtype.ext ?_)
      have a := hsub ξ h1
      have b := hsub η h2
      exact hcode β a.1 b.1 (a.2.trans b.2.symm)
    have hinj : Function.Injective E := by
      intro ξ η h
      by_contra hc
      have := hdisj ξ η hc
      rw [h, disjoint_self] at this
      exact (hne _ (hE η)).ne_empty this
    have hr := hA (range E) (range_subset_iff.2 hE) (by
      rintro _ ⟨ξ, rfl⟩ _ ⟨η, rfl⟩ hne'
      exact hdisj ξ η fun h => hne' (h ▸ rfl))
    have := hr.to_subtype
    exact countable_coe_iff.1 (Function.Injective.countable (f := rangeFactorization E)
      fun a b hab => hinj (congrArg Subtype.val hab))
  refine (countable_iUnion h).mono fun ξ hξ => ?_
  obtain ⟨n, hn⟩ := hξ
  exact mem_iUnion.2 ⟨n, hn⟩

end Ulam

theorem exists_code {V : Type u} [LinearOrder V] (hI : ∀ a : V, (Iio a).Countable) :
    ∃ code : V → V → ℕ, ∀ β, InjOn (code β) (Iio β) := by
  choose code h using fun β => countable_iff_exists_injOn.1 (hI β)
  exact ⟨code, h⟩

/-- A family of uncountable subsets of `ω₁` with no uncountable disjoint subfamily has a
countable proper coloring (Ulam matrix). -/
theorem exists_coloring_of_noUncountableDisjoint {V : Type u} (hV : #V = ℵ_ 1)
    (A : Set (Set V)) (hsize : ∀ E ∈ A, #E = ℵ_ 1) (hA : NoUncountableDisjoint A) :
    ∃ c : V → ℕ, ProperColoring A c := by
  obtain ⟨_, _, hI⟩ := exists_omegaOne_order V hV
  have := uncountable_of_mk hV
  obtain ⟨code, hcode⟩ := exists_code hI
  have hexc := countable_ulamExceptional hcode
    (fun E hE => (nontrivial_of_mk (hsize E hE)).nonempty) hA
  obtain ⟨ξ, hξ⟩ := exists_forall_lt hI hexc
  have hξ' : ξ ∉ ulamExceptional code A := fun h => lt_irrefl ξ (hξ ξ h)
  obtain ⟨g, hg⟩ := countable_iff_exists_injOn.1 (countable_Iic hI ξ)
  refine ⟨fun β => if β ≤ ξ then 2 * g β else 2 * code β ξ + 1, fun E hE => ?_⟩
  by_contra hmono
  push Not at hmono
  have hunc := not_countable_of_mk (hsize E hE)
  obtain ⟨β, hβE, hβ⟩ : ∃ β ∈ E, ξ < β := by
    by_contra h
    push Not at h
    exact hunc ((countable_Iic hI ξ).mono h)
  have htail : ∀ y ∈ E, ξ < y ∧ code y ξ = code β ξ := by
    intro y hy
    have h := hmono y hy β hβE
    simp only [ite_eq_right (not_le.2 hβ)] at h
    split_ifs at h with hyξ
    · omega
    · exact ⟨not_le.1 hyξ, by omega⟩
  exact hξ' ⟨code β ξ, E, hE, htail⟩

/-- Every link of a family with countable strong valency and `ℵ₁`-element edges has a
countable proper coloring. -/
theorem exists_link_coloring {V : Type u} (hV : #V = ℵ_ 1) (H : Set (Set V))
    (hsize : ∀ E ∈ H, #E = ℵ_ 1) (hval : HasCountableStrongValency H) (x : V) :
    ∃ c : V → ℕ, ProperColoring (link H x) c := by
  refine exists_coloring_of_noUncountableDisjoint hV _ ?_ (noUncountableDisjoint_link hval x)
  rintro _ ⟨E, ⟨hE, -⟩, rfl⟩
  have := uncountable_of_mk hV
  refine mk_eq_aleph_one_of_not_countable hV fun h => not_countable_of_mk (hsize E hE) ?_
  exact (h.insert x).mono (by rw [insert_sdiff_singleton]; exact subset_insert _ _)

/-- A countable union of families with no uncountable disjoint subfamily is countably
colorable. -/
theorem exists_coloring_iUnion {V : Type u} (hV : #V = ℵ_ 1) (A : ℕ → Set (Set V))
    (hsize : ∀ n, ∀ E ∈ A n, #E = ℵ_ 1) (hA : ∀ n, NoUncountableDisjoint (A n)) :
    ∃ c : V → ℕ, ProperColoring (⋃ n, A n) c := by
  refine exists_coloring_of_noUncountableDisjoint hV _ (fun E hE => ?_) fun S hS hd => ?_
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hE
    exact hsize n E hn
  · refine (countable_iUnion fun n => hA n (S ∩ A n) inter_subset_right
      (hd.subset inter_subset_left)).mono fun E hE => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hS hE)
    exact mem_iUnion.2 ⟨n, hE, hn⟩

/-- **Common tail colorings of all links.** There are injective codes of the initial segments
and a club `C` such that for `ξ ∈ C` the coloring `β ↦ code β ξ` of the tail above `ξ` has no
monochromatic member among the sets of the links at all `x < ξ` that lie in that tail. -/
theorem exists_club_link_tail_coloring {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (hI : ∀ a : V, (Iio a).Countable) (hV : #V = ℵ_ 1) (H : Set (Set V))
    (hsize : ∀ E ∈ H, #E = ℵ_ 1) (hval : HasCountableStrongValency H) :
    ∃ code : V → V → ℕ, (∀ β, InjOn (code β) (Iio β)) ∧ ∃ C : Set V, IsClub C ∧
      ∀ ξ ∈ C, ∀ x < ξ, ∀ A ∈ link H x, A ⊆ Ioi ξ →
        ∃ y ∈ A, ∃ z ∈ A, code y ξ ≠ code z ξ := by
  have := uncountable_of_mk hV
  obtain ⟨code, hcode⟩ := exists_code hI
  have hne : ∀ x, ∀ A ∈ link H x, A.Nonempty := by
    rintro x _ ⟨E, ⟨hE, -⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (nontrivial_of_mk (hsize E hE)).exists_ne x
    exact ⟨y, hy, hyx⟩
  have hb : ∀ x, ∃ b, ∀ ξ ∈ ulamExceptional code (link H x), ξ < b := fun x =>
    exists_forall_lt hI
      (countable_ulamExceptional hcode (hne x) (noUncountableDisjoint_link hval x))
  choose b hb using hb
  refine ⟨code, hcode, closurePoints b, isClub_closurePoints hI b, ?_⟩
  intro ξ hξ x hx A hA hsub
  by_contra hmono
  push Not at hmono
  obtain ⟨β, hβ⟩ := hne x A hA
  have : ξ ∈ ulamExceptional code (link H x) :=
    ⟨code β ξ, A, hA, fun y hy => ⟨hsub hy, hmono y hy β hβ⟩⟩
  exact lt_asymm (hb x ξ this) (hξ x hx)

/-- At most `ℵ₁` uncountable subsets of `ω₁` can be properly colored with two colors. -/
theorem exists_two_coloring_of_mk_le {V : Type u} (hV : #V = ℵ_ 1) (H : Set (Set V))
    (hH : #H ≤ ℵ_ 1) (hunc : ∀ E ∈ H, ¬ E.Countable) :
    ∃ c : V → Bool, ProperColoring H c := by
  obtain ⟨_, _, hI⟩ := exists_omegaOne_order V hV
  have := uncountable_of_mk hV
  rcases H.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => true, by simp [ProperColoring]⟩
  have := hne.to_subtype
  obtain ⟨e⟩ := (le_def H V).1 (hV ▸ hH)
  let E : V → H := Function.invFun e
  have hE : Function.Surjective E := Function.invFun_surjective e.injective
  have pick : ∀ (i : V) (prev : ∀ j < i, V × V), ∃ p : V × V,
      p.1 ∈ (E i : Set V) ∧ p.2 ∈ (E i : Set V) ∧ p.1 ≠ p.2 ∧
      ∀ j (hj : j < i), p.1 ≠ (prev j hj).1 ∧ p.1 ≠ (prev j hj).2 ∧
        p.2 ≠ (prev j hj).1 ∧ p.2 ≠ (prev j hj).2 := by
    intro i prev
    let U : Set V := range (fun j : Iio i => (prev j j.2).1) ∪
      range (fun j : Iio i => (prev j j.2).2)
    have hU : U.Countable := by
      have := (hI i).to_subtype
      exact (countable_range _).union (countable_range _)
    have h1 : ¬ ((E i : Set V) \ U).Countable := fun h =>
      hunc _ (E i).2 ((h.union hU).mono (by rw [sdiff_union_self]; exact subset_union_left))
    obtain ⟨a, ha, b, hb, hab⟩ : ((E i : Set V) \ U).Nontrivial := by
      by_contra h
      exact h1 (not_nontrivial_iff.1 h).finite.countable
    refine ⟨(a, b), ha.1, hb.1, hab, fun j hj => ⟨?_, ?_, ?_, ?_⟩⟩
    · exact fun h => ha.2 (Or.inl ⟨⟨j, hj⟩, h.symm⟩)
    · exact fun h => ha.2 (Or.inr ⟨⟨j, hj⟩, h.symm⟩)
    · exact fun h => hb.2 (Or.inl ⟨⟨j, hj⟩, h.symm⟩)
    · exact fun h => hb.2 (Or.inr ⟨⟨j, hj⟩, h.symm⟩)
  let P : V → V × V := wellFounded_lt.fix fun i prev => Classical.choose (pick i prev)
  have hP : ∀ i, (P i).1 ∈ (E i : Set V) ∧ (P i).2 ∈ (E i : Set V) ∧ (P i).1 ≠ (P i).2 ∧
      ∀ j < i, (P i).1 ≠ (P j).1 ∧ (P i).1 ≠ (P j).2 ∧
        (P i).2 ≠ (P j).1 ∧ (P i).2 ≠ (P j).2 := by
    intro i
    have h : P i = Classical.choose (pick i fun j _ => P j) := wellFounded_lt.fix_eq _ i
    have := Classical.choose_spec (pick i fun j _ => P j)
    rwa [← h] at this
  classical
  refine ⟨fun y => decide (∃ i, y = (P i).1), fun F hF => ?_⟩
  obtain ⟨i, hi⟩ := hE ⟨F, hF⟩
  have hFi : (E i : Set V) = F := congrArg Subtype.val hi
  refine ⟨(P i).1, hFi ▸ (hP i).1, (P i).2, hFi ▸ (hP i).2.1, ?_⟩
  have h2 : ¬ ∃ j, (P i).2 = (P j).1 := by
    rintro ⟨j, hj⟩
    rcases lt_trichotomy j i with h | rfl | h
    · exact ((hP i).2.2.2 j h).2.2.1 hj
    · exact (hP j).2.2.1 hj.symm
    · exact ((hP j).2.2.2 i h).2.1 hj.symm
  have h1 : ∃ j, (P i).1 = (P j).1 := ⟨i, rfl⟩
  simp [h1, h2]

/-! ### The two examples -/

/-- The edges `{m} ∪ (α, ω₁)`, for any fixed point `m` (the text takes `m = 0`), satisfy the valency bound and have a
proper 2-coloring, although their total intersection is the singleton `{m}`. -/
theorem tail_example {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (hI : ∀ a : V, (Iio a).Countable) (hV : #V = ℵ_ 1) (m : V) :
    let H : Set (Set V) := range fun a => insert m (Ioi a)
    (∀ E ∈ H, #E = ℵ_ 1) ∧ HasCountableStrongValency H ∧ ⋂₀ H = {m} ∧
      ∃ c : V → Bool, ProperColoring H c := by
  intro H
  have := uncountable_of_mk hV
  have htail : ∀ a : V, ¬ (Ioi a).Countable := by
    intro a h
    refine not_countable_univ (α := V) ((h.union (countable_Iic hI a)).mono fun b _ => ?_)
    exact (lt_or_ge a b).imp id id
  have hcommon : ∀ a b : V, ∃ y, m < y ∧ a < y ∧ b < y := by
    intro a b
    obtain ⟨y, hy⟩ := exists_forall_lt hI (((countable_singleton b).insert a).insert m)
    exact ⟨y, hy m (by simp), hy a (by simp), hy b (by simp)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact mk_eq_aleph_one_of_not_countable hV fun h => htail a (h.mono (subset_insert _ _))
  · intro x S hS hp
    refine Subsingleton.finite (s := S) (fun E hE F hF => ?_) |>.countable
    by_contra hne
    obtain ⟨a, rfl⟩ := hS hE
    obtain ⟨b, rfl⟩ := hS hF
    have hi := hp _ hE _ hF hne
    obtain ⟨y, -, hay, hby⟩ := hcommon a b
    obtain ⟨z, hz⟩ := exists_forall_lt hI (countable_singleton y)
    have hyz : y < z := hz y rfl
    have h1 : y = x := hi.subset ⟨mem_insert_of_mem _ hay, mem_insert_of_mem _ hby⟩
    have h2 : z = x :=
      hi.subset ⟨mem_insert_of_mem _ (hay.trans hyz), mem_insert_of_mem _ (hby.trans hyz)⟩
    exact hyz.ne (h1.trans h2.symm)
  · refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ?_)
    · rcases mem_insert_iff.1 (mem_sInter.1 hy _ ⟨y, rfl⟩) with h | h
      · exact h
      · exact absurd h (lt_irrefl y)
    · rintro _ ⟨a, rfl⟩; exact mem_insert _ _
  · classical
    refine ⟨fun y => decide (y = m), ?_⟩
    rintro _ ⟨a, rfl⟩
    obtain ⟨y, hmy, hay, -⟩ := hcommon a a
    exact ⟨m, mem_insert _ _, y, mem_insert_of_mem _ hay, by simp [hmy.ne']⟩

/-- Trimming can destroy the valency bound: there is a family satisfying it which, after
deleting one point `p` from every edge, no longer does. -/
theorem trimming_example {V : Type u} (hV : #V = ℵ_ 1) :
    ∃ (H : Set (Set V)) (p : V), (∀ E ∈ H, #E = ℵ_ 1) ∧ HasCountableStrongValency H ∧
      ¬ HasCountableStrongValency ((fun E => E \ {p}) '' H) := by
  have := uncountable_of_mk hV
  have hinf : ℵ₀ ≤ #V := hV ▸ aleph0_le_aleph 1
  have : Infinite V := infinite_iff.2 hinf
  obtain ⟨o, p, hop⟩ := exists_pair_ne V
  have hrest : #({o, p}ᶜ : Set V) = ℵ_ 1 := by
    refine mk_eq_aleph_one_of_not_countable hV fun h => ?_
    refine not_countable_univ (α := V) ?_
    rw [← union_compl_self ({o, p} : Set V)]
    exact ((countable_singleton p).insert o).union h
  have hprod : #(V × V) = #({o, p}ᶜ : Set V) := by
    rw [mk_prod, lift_id, mul_eq_self hinf, hrest, hV]
  obtain ⟨e⟩ := Cardinal.eq.1 hprod
  let P : V → Set V := fun ξ => range fun η => (e (ξ, η) : V)
  have hPinj : ∀ ξ, Function.Injective fun η => (e (ξ, η) : V) := fun ξ η η' h =>
    (Prod.ext_iff.1 (e.injective (Subtype.val_injective h))).2
  have hPdisj : ∀ ξ ξ' y, y ∈ P ξ → y ∈ P ξ' → ξ = ξ' := by
    rintro ξ ξ' y ⟨η, rfl⟩ ⟨η', h⟩
    exact (Prod.ext_iff.1 (e.injective (Subtype.val_injective h))).1.symm
  have hP0 : ∀ ξ y, y ∈ P ξ → y ≠ o ∧ y ≠ p := by
    rintro ξ y ⟨η, rfl⟩
    have h := (e (ξ, η)).2
    exact ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
  have hPmk : ∀ ξ, #(P ξ) = ℵ_ 1 := fun ξ => (mk_range_eq _ (hPinj ξ)).trans hV
  have hPne : ∀ ξ, (P ξ).Nonempty := fun ξ => (nontrivial_of_mk (hPmk ξ)).nonempty
  let E : V → Set V := fun ξ => {o, p} ∪ P ξ
  refine ⟨range E, p, ?_, ?_, ?_⟩
  · rintro _ ⟨ξ, rfl⟩
    exact mk_eq_aleph_one_of_not_countable hV fun h =>
      not_countable_of_mk (hPmk ξ) (h.mono subset_union_right)
  · intro x S hS hp
    refine Subsingleton.finite (s := S) (fun A hA B hB => ?_) |>.countable
    by_contra hne
    obtain ⟨a, rfl⟩ := hS hA
    obtain ⟨b, rfl⟩ := hS hB
    have hi := hp _ hA _ hB hne
    have h1 : o = x := hi.subset ⟨Or.inl (mem_insert _ _), Or.inl (mem_insert _ _)⟩
    have h2 : p = x :=
      hi.subset ⟨Or.inl (mem_insert_of_mem _ rfl), Or.inl (mem_insert_of_mem _ rfl)⟩
    exact hop (h1.trans h2.symm)
  · rw [hasCountableStrongValency_iff hV, not_not]
    have hmemo : ∀ ξ, o ∈ E ξ \ {p} := fun ξ => ⟨Or.inl (mem_insert _ _), hop⟩
    have hpair : ∀ ξ η, ξ ≠ η → (E ξ \ {p}) ∩ (E η \ {p}) = {o} := by
      intro ξ η hne
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hmemo ξ, hmemo η⟩)
      rintro y ⟨⟨h1, hyp⟩, ⟨h2, -⟩⟩
      rcases h1 with h1 | h1
      · rcases h1 with h1 | h1
        · exact h1
        · exact absurd h1 hyp
      · rcases h2 with h2 | h2
        · rcases h2 with h2 | h2
          · exact h2
          · exact absurd h2 hyp
        · exact absurd (hPdisj _ _ _ h1 h2) hne
    refine ⟨o, fun ξ => E ξ \ {p}, fun ξ η h => ?_, fun ξ => ⟨_, ⟨ξ, rfl⟩, rfl⟩, hpair⟩
    by_contra hne
    obtain ⟨y, hy⟩ := hPne ξ
    have hyE : y ∈ E ξ \ {p} := ⟨Or.inr hy, (hP0 ξ y hy).2⟩
    have hi := hpair ξ η hne
    simp only at h
    rw [← h, inter_self] at hi
    exact (hP0 ξ y hy).1 (hi.subset hyE)

/-! ### The formalization goal with `Cardinal.out` types -/

/-- The posted formalization goal: the positive implication on the vertex set
`(ℵ_ 1).out` with rows indexed by `(ℵ_ 2).out`. -/
theorem countably_colorable_of_transversal
    (h : TransversalHypothesis (Cardinal.aleph.{0} 2).out (Cardinal.aleph.{0} 1).out)
    (H : Set (Set (Cardinal.aleph.{0} 1).out)) (hsize : ∀ E ∈ H, Cardinal.mk ↥E = Cardinal.aleph 1)
    (hval : HasCountableStrongValency H) :
    ∃ c : (Cardinal.aleph.{0} 1).out → ℕ, ∀ E ∈ H, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y :=
  strongValencyAssertion_of_transversal (mk_out _) (mk_out _) h H hsize hval

/-! ### The statements on the ordinal `ω₁` -/

/-- The ordinals below `ω₁`, as a well-ordered type. -/
abbrev Omega1 : Type := (Cardinal.aleph.{0} 1).ord.ToType

theorem mk_omega1 : #Omega1 = ℵ_ 1 := mk_ord_toType _

theorem countable_Iio_omega1 (a : Omega1) : (Iio a).Countable := by
  rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
  have h := mk_Iio_lt a (by rw [mk_ord_toType, Ordinal.type_toType])
  rwa [mk_ord_toType] at h

/-- A Kurepa tree implies the assertion of Problem 1 on `ω₁`. -/
theorem omega1_of_hasKurepaTree (h : HasKurepaTree Omega1) : StrongValencyAssertion Omega1 :=
  strongValencyAssertion_of_hasKurepaTree countable_Iio_omega1 mk_omega1 h

/-- If the nonstationary ideal on `ω₁` is `ω₁`-dense, the assertion of Problem 1 fails
on `ω₁`. -/
theorem omega1_not_of_nonstationary_dense (h : HasDenseFamily (nonstationaryIdeal Omega1)) :
    ¬ StrongValencyAssertion Omega1 :=
  not_strongValencyAssertion_of_nonstationary_dense countable_Iio_omega1 mk_omega1 h

/-! ### Restatements for the local colouring note and the examples -/

section Further

/-- The valency bound is exactly the statement that no link has an uncountable disjoint
subfamily (the formulation of the local-colorings note). -/
theorem hasCountableStrongValency_iff_noUncountableDisjoint_link {V : Type u} (H : Set (Set V)) :
    HasCountableStrongValency H ↔ ∀ x, NoUncountableDisjoint (link H x) := by
  refine ⟨noUncountableDisjoint_link, fun h x S hS hp => ?_⟩
  by_cases hsub : S.Subsingleton
  · exact hsub.finite.countable
  have hx : ∀ E ∈ S, x ∈ E := by
    intro E hE
    obtain ⟨F, hF, hne⟩ := (not_subsingleton_iff.1 hsub).exists_ne E
    exact ((hp E hE F hF hne.symm).symm.subset rfl).1
  have hinj : InjOn (fun E : Set V => E \ {x}) S := by
    intro E hE F hF hEF
    have := congrArg (insert x) hEF
    simpa only [insert_sdiff_singleton, insert_eq_of_mem (hx E hE),
      insert_eq_of_mem (hx F hF)] using this
  have hc : ((fun E : Set V => E \ {x}) '' S).Countable := by
    refine h x _ (image_subset_iff.2 fun E hE => ⟨E, ⟨hS hE, hx E hE⟩, rfl⟩) ?_
    rintro _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩ hne
    refine disjoint_left.2 fun y hyE hyF => hyE.2 ?_
    have hEF : E ≠ F := fun h' => hne (h' ▸ rfl)
    exact (hp E hE F hF hEF).subset ⟨hyE.1, hyF.1⟩
  exact (mapsTo_image _ S).countable_of_injOn hinj hc

/-- A countable union of families with no uncountable disjoint subfamily has none either. -/
theorem noUncountableDisjoint_iUnion {V : Type u} (A : ℕ → Set (Set V))
    (hA : ∀ n, NoUncountableDisjoint (A n)) : NoUncountableDisjoint (⋃ n, A n) := by
  intro S hS hd
  refine (countable_iUnion fun n => hA n (S ∩ A n) inter_subset_right
    (hd.subset inter_subset_left)).mono fun E hE => ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hS hE)
  exact mem_iUnion.2 ⟨n, hE, hn⟩

/-- A counterexample to Problem 1 has more than `ℵ₁` edges. -/
theorem aleph_one_lt_mk_of_not_properColoring {V : Type u} (hV : #V = ℵ_ 1) (H : Set (Set V))
    (hsize : ∀ E ∈ H, #E = ℵ_ 1) (hH : ∀ c : V → ℕ, ¬ ProperColoring H c) : ℵ_ 1 < #H := by
  by_contra h
  obtain ⟨c, hc⟩ := exists_two_coloring_of_mk_le hV H (not_lt.1 h)
    fun E hE => not_countable_of_mk (hsize E hE)
  have hinj : Function.Injective fun b : Bool => cond b 1 0 := by decide
  refine hH (fun x => cond (c x) 1 0) fun E hE => ?_
  obtain ⟨x, hx, y, hy, hne⟩ := hc E hE
  exact ⟨x, hx, y, hy, hinj.ne hne⟩

/-- In the tail example, every two edges share an uncountable set. -/
theorem tail_example_inter_not_countable {V : Type u} [LinearOrder V]
    (hI : ∀ a : V, (Iio a).Countable) (hV : #V = ℵ_ 1) (m a b : V) :
    ¬ (insert m (Ioi a) ∩ insert m (Ioi b)).Countable := by
  intro h
  have := uncountable_of_mk hV
  refine not_countable_univ (α := V) ((h.union (countable_Iic hI (max a b))).mono fun y _ => ?_)
  rcases le_or_gt y (max a b) with hy | hy
  · exact Or.inr hy
  · exact Or.inl ⟨mem_insert_of_mem _ ((le_max_left a b).trans_lt hy),
      mem_insert_of_mem _ ((le_max_right a b).trans_lt hy)⟩

end Further

end ErdosGalvinHajnalStrongValency
