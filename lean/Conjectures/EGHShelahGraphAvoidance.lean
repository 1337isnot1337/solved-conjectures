import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Erdős–Galvin–Hajnal Problem 4: the ZFC club decomposition

This file formalizes the ZFC reduction of
`results/erdos-galvin-hajnal-shelah-graph-avoidance/PROOF.md`:

*there is a Shelah-free `ℵ₁`-chromatic graph on `ω₁` if and only if there is an
uncountably chromatic graph of Hajnal–Máté type on `ω₁`.*

`ω₁` is modelled by `(Cardinal.aleph 1).ord.ToType`, the canonical well-order of
order type `ω₁`.  Countable colourability is `Nonempty (G.Coloring ℕ)`.

* `IsShelahGraph` is Definition 6.4 of Erdős–Galvin–Hajnal (1975): a graph on `ℵ₁`
  vertices in which some countable set has infinitely many neighbours at each vertex
  outside it.
* `ShelahFree G` says that `G` contains no Shelah graph as a (not necessarily
  induced) subgraph, i.e. there is no injective homomorphism (`SimpleGraph.Copy`) from
  a Shelah graph into `G`.
* `IsHajnalMateType G`: for every vertex `ξ` the set of lower neighbours of `ξ` is
  finite or is the range of a strictly increasing `ℕ`-sequence cofinal in `ξ`.
* `IsAleph1Chromatic G`: `G` can be coloured with `ℵ₁` colours but with no countable
  set of colours (chromatic number exactly `ℵ₁`).

The metamathematical consequences (the `V = L` example of EGH Theorem 6.6 and the
Avraham–Devlin–Shelah SAD model) are not formalized; the two corollaries at the end
take the relevant combinatorial conclusions as explicit hypotheses.
-/

namespace EGHShelahGraphAvoidance

open Cardinal Ordinal Set SimpleGraph

/-- The canonical well-order of type `ω₁`. -/
abbrev Omega1 : Type := (Cardinal.aleph 1).ord.ToType

/-! ## Definitions -/

/-- EGH Definition 6.4: a graph on `ℵ₁` vertices is a *Shelah graph* if some countable
set of vertices has infinitely many neighbours at each vertex outside it. -/
def IsShelahGraph {W : Type} (H : SimpleGraph W) : Prop :=
  #W = ℵ₁ ∧ ∃ X : Set W, X.Countable ∧ ∀ v ∉ X, {x | x ∈ X ∧ H.Adj v x}.Infinite

/-- `G` contains no Shelah graph: no Shelah graph is isomorphic to a subgraph of `G`. -/
def ShelahFree (G : SimpleGraph Omega1) : Prop :=
  ∀ (W : Type) (H : SimpleGraph W), IsShelahGraph H → ¬ H.IsContained G

/-- The lower neighbours of a vertex `ξ`. -/
def lowerNbrs (G : SimpleGraph Omega1) (ξ : Omega1) : Set Omega1 :=
  {ζ | ζ < ξ ∧ G.Adj ζ ξ}

/-- Hajnal–Máté type: every set of lower neighbours is finite or an increasing
`ω`-sequence cofinal in the vertex. -/
def IsHajnalMateType (G : SimpleGraph Omega1) : Prop :=
  ∀ ξ : Omega1, (lowerNbrs G ξ).Finite ∨
    ∃ s : ℕ → Omega1, StrictMono s ∧ range s = lowerNbrs G ξ ∧ ∀ η < ξ, ∃ n, η < s n

/-- Countable colourability: a proper colouring with colours in `ℕ`. -/
def CountablyColorable {V : Type} (G : SimpleGraph V) : Prop :=
  Nonempty (G.Coloring ℕ)

/-- Chromatic number exactly `ℵ₁`: colourable with a set of `ℵ₁` colours and not
colourable with any countable set of colours. -/
def IsAleph1Chromatic {V : Type} (G : SimpleGraph V) : Prop :=
  (∃ C : Type, #C = ℵ₁ ∧ Nonempty (G.Coloring C)) ∧
    ∀ C : Type, #C ≤ ℵ₀ → IsEmpty (G.Coloring C)

/-! ## Basic facts about `ω₁` -/

theorem mk_omega1 : #Omega1 = ℵ₁ := by simp

instance : Nonempty Omega1 := by
  rw [← Cardinal.mk_ne_zero_iff, mk_omega1]; exact aleph_pos 1 |>.ne'

theorem countable_Iio (b : Omega1) : (Iio b).Countable := by
  have h : #(Iio b) < ℵ₁ := by simpa using Cardinal.mk_Iio_lt b (by simp)
  rw [← le_aleph0_iff_set_countable]; rwa [← Order.lt_succ_iff, succ_aleph0]

theorem countable_Iic (b : Omega1) : (Iic b).Countable := by
  rw [← Iio_insert]; exact (countable_Iio b).insert b

theorem aleph1_le_of_not_countable {W : Type} {s : Set W} (h : ¬ s.Countable) :
    ℵ₁ ≤ #s := by
  rw [← le_aleph0_iff_set_countable, not_le] at h
  rwa [← succ_aleph0, Order.succ_le_iff]

/-- Every countable subset of `ω₁` is bounded strictly above. -/
theorem exists_upper (S : Set Omega1) (hS : S.Countable) : ∃ b, ∀ x ∈ S, x < b := by
  by_contra h
  have hc : IsCofinal S := by
    by_contra h'; exact h (not_isCofinal_iff.mp h')
  have h1 : Order.cof Omega1 ≤ #S := Order.cof_le hc
  rw [cof_toType, le_antisymm (cof_ord_le _) isRegular_aleph_one.2] at h1
  have h2 : #S ≤ ℵ₀ := le_aleph0_iff_set_countable.mpr hS
  exact absurd (h1.trans h2) (not_le.mpr (aleph0_lt_aleph_one))

theorem dite_pos' {P : Prop} [Decidable P] {α : Sort*} (h : P) (a : P → α) (b : ¬P → α) :
    dite P a b = a h := by simp [h]

open Classical in
/-- The least element of `L` above `x` (or `x` itself if there is none). -/
noncomputable def nextIn (L : Set Omega1) (x : Omega1) : Omega1 :=
  if h : {y | y ∈ L ∧ x < y}.Nonempty then wellFounded_lt.min _ h else x

theorem nextIn_eq {L : Set Omega1} {x : Omega1} (h : {y | y ∈ L ∧ x < y}.Nonempty) :
    nextIn L x = wellFounded_lt.min _ h := by
  classical
  unfold nextIn; rw [dite_pos' h]

open Classical in
/-- A chosen strict upper bound (meaningful for countable sets). -/
noncomputable def ub (S : Set Omega1) : Omega1 :=
  if h : ∃ b, ∀ x ∈ S, x < b then h.choose else Classical.arbitrary Omega1

theorem lt_ub {S : Set Omega1} (hS : S.Countable) {x : Omega1} (hx : x ∈ S) : x < ub S := by
  have h := exists_upper S hS
  classical
  unfold ub; rw [dite_pos' h]; exact h.choose_spec x hx

/-! ## Chromatic number `ℵ₁` -/

theorem isAleph1Chromatic_iff (G : SimpleGraph Omega1) :
    IsAleph1Chromatic G ↔ ¬ CountablyColorable G := by
  constructor
  · rintro ⟨-, h⟩ ⟨c⟩
    exact (h ℕ (by simp)).false c
  · intro h
    refine ⟨⟨Omega1, mk_omega1, ⟨Coloring.mk id fun hab => G.ne_of_adj hab⟩⟩, ?_⟩
    intro C hC
    refine ⟨fun c => h ?_⟩
    have : Countable C := Cardinal.mk_le_aleph0_iff.mp hC
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat C
    exact ⟨Coloring.mk (fun v => f (c v)) fun hab heq => c.valid hab (hf heq)⟩

/-! ## §1. The avoidance condition -/

/-- The vertices outside `X` with infinitely many neighbours in `X`. -/
def badSet (G : SimpleGraph Omega1) (X : Set Omega1) : Set Omega1 :=
  {v | v ∉ X ∧ {x | x ∈ X ∧ G.Adj v x}.Infinite}

/-- §1: `G` contains no Shelah graph iff for every countable `X` only countably many
vertices outside `X` have infinitely many neighbours in `X`. -/
theorem shelahFree_iff (G : SimpleGraph Omega1) :
    ShelahFree G ↔ ∀ X : Set Omega1, X.Countable → (badSet G X).Countable := by
  constructor
  · intro hG X hX
    by_contra hB
    set S : Set Omega1 := X ∪ badSet G X
    have hS : ¬ S.Countable := fun h => hB (h.mono subset_union_right)
    refine hG S (G.induce S) ⟨?_, {x | x.1 ∈ X}, ?_, ?_⟩ ⟨(Embedding.induce S).toCopy⟩
    · refine le_antisymm ?_ (aleph1_le_of_not_countable hS)
      exact mk_omega1 ▸ Cardinal.mk_set_le S
    · exact hX.preimage Subtype.val_injective
    · intro v hv
      have hvB : v.1 ∈ badSet G X := by
        rcases v.2 with h | h
        · exact absurd h hv
        · exact h
      have himg : Subtype.val '' {x : S | x ∈ {x : S | x.1 ∈ X} ∧ (G.induce S).Adj v x} =
          {x | x ∈ X ∧ G.Adj v x} := by
        ext x; constructor
        · rintro ⟨y, ⟨hy, hadj⟩, rfl⟩; exact ⟨hy, hadj⟩
        · rintro ⟨hx, hadj⟩
          exact ⟨⟨x, Or.inl hx⟩, ⟨hx, hadj⟩, rfl⟩
      intro hfin
      exact hvB.2 (himg ▸ hfin.image _)
  · intro h W H ⟨hW, X, hX, hXinf⟩ ⟨f⟩
    have hXc : ¬ (Xᶜ).Countable := by
      intro hc
      have : (univ : Set W).Countable := by
        rw [← union_compl_self X]; exact hX.union hc
      have h1 : #(univ : Set W) ≤ ℵ₀ := le_aleph0_iff_set_countable.mpr this
      rw [Cardinal.mk_univ, hW] at h1
      exact absurd h1 (not_le.mpr aleph0_lt_aleph_one)
    have hsub : f '' Xᶜ ⊆ badSet G (f '' X) := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨fun ⟨w, hw, hwv⟩ => hv (f.injective hwv ▸ hw), ?_⟩
      refine Set.Infinite.mono ?_ ((hXinf v hv).image f.injective.injOn)
      rintro _ ⟨x, ⟨hx, hadj⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, f.toHom.map_adj hadj⟩
    have hc := (h _ (hX.image f)).mono hsub
    exact hXc ((mapsTo_image f Xᶜ).countable_of_injOn f.injective.injOn hc)

/-- §1: it suffices to check initial segments. -/
theorem shelahFree_iff_initialSegments (G : SimpleGraph Omega1) :
    ShelahFree G ↔ ∀ α : Omega1, (badSet G (Iio α)).Countable := by
  rw [shelahFree_iff]
  refine ⟨fun h α => h _ (countable_Iio α), fun h X hX => ?_⟩
  obtain ⟨b, hb⟩ := exists_upper X hX
  refine ((h b).union (countable_Iio b)).mono ?_
  rintro v ⟨hvX, hinf⟩
  by_cases hvb : v < b
  · exact Or.inr hvb
  · refine Or.inl ⟨hvb, hinf.mono ?_⟩
    rintro x ⟨hx, hadj⟩; exact ⟨hb x hx, hadj⟩

/-! ## Hajnal–Máté type versus the finite-below property -/

/-- Finite-below property: below each `η < ξ` there are only finitely many lower
neighbours of `ξ`. -/
def FiniteBelow (G : SimpleGraph Omega1) : Prop :=
  ∀ ξ η : Omega1, η < ξ → {ζ | ζ < η ∧ G.Adj ζ ξ}.Finite

theorem finiteBelow_of_isHajnalMateType {G : SimpleGraph Omega1} (hG : IsHajnalMateType G) :
    FiniteBelow G := by
  intro ξ η hηξ
  rcases hG ξ with hfin | ⟨s, hs, hrange, hcof⟩
  · refine hfin.subset ?_
    rintro ζ ⟨hζ, hadj⟩; exact ⟨hζ.trans hηξ, hadj⟩
  · obtain ⟨n, hn⟩ := hcof η hηξ
    refine ((Finset.range n).finite_toSet.image s).subset ?_
    rintro ζ ⟨hζ, hadj⟩
    have : ζ ∈ range s := hrange ▸ ⟨hζ.trans hηξ, hadj⟩
    obtain ⟨m, rfl⟩ := this
    refine ⟨m, ?_, rfl⟩
    simp only [Finset.coe_range, mem_Iio]
    exact hs.lt_iff_lt.mp (hζ.trans hn)

theorem isHajnalMateType_of_finiteBelow {G : SimpleGraph Omega1} (hG : FiniteBelow G) :
    IsHajnalMateType G := by
  intro ξ
  set L := lowerNbrs G ξ with hLdef
  by_cases hL : L.Finite
  · exact Or.inl hL
  right
  have hL' : L.Infinite := hL
  -- initial segments of `L` are finite
  have hseg : ∀ η, η < ξ → (L ∩ Iic η).Finite := by
    intro η hη
    refine ((hG ξ η hη).insert η).subset ?_
    rintro ζ ⟨⟨-, hadj⟩, hζ⟩
    rcases (mem_Iic.mp hζ).lt_or_eq with h | h
    · exact Or.inr ⟨h, hadj⟩
    · exact Or.inl h
  have hne : ∀ x ∈ L, {y | y ∈ L ∧ x < y}.Nonempty := by
    intro x hx
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    refine hL' ((hseg x hx.1).subset fun y hy => ⟨hy, ?_⟩)
    by_contra hxy
    have : y ∈ ({y | y ∈ L ∧ x < y} : Set Omega1) := ⟨hy, lt_of_not_ge hxy⟩
    rw [hemp] at this; exact this
  have hL0 : L.Nonempty := hL'.nonempty
  let nxt : Omega1 → Omega1 := nextIn L
  let s : ℕ → Omega1 := fun n => Nat.rec (wellFounded_lt.min L hL0) (fun _ x => nxt x) n
  have hs0 : s 0 = wellFounded_lt.min L hL0 := rfl
  have hsS : ∀ n, s (n + 1) = nxt (s n) := fun n => rfl
  have hmemL : ∀ n, s n ∈ L ∧ s n < s (n + 1) := by
    intro n
    induction n with
    | zero =>
      have hm : s 0 ∈ L := hs0 ▸ wellFounded_lt.min_mem L hL0
      refine ⟨hm, ?_⟩
      rw [hsS]; rw [show nxt = nextIn L from rfl, nextIn_eq (hne _ hm)]
      exact (wellFounded_lt.min_mem _ (hne _ hm)).2
    | succ n ih =>
      have hm : s (n + 1) ∈ L := by
        rw [hsS]; rw [show nxt = nextIn L from rfl, nextIn_eq (hne _ ih.1)]
        exact (wellFounded_lt.min_mem _ (hne _ ih.1)).1
      refine ⟨hm, ?_⟩
      rw [hsS (n + 1)]; rw [show nxt = nextIn L from rfl, nextIn_eq (hne _ hm)]
      exact (wellFounded_lt.min_mem _ (hne _ hm)).2
  have hmono : StrictMono s := strictMono_nat_of_lt_succ fun n => (hmemL n).2
  have hrinf : (range s).Infinite := infinite_range_of_injective hmono.injective
  refine ⟨s, hmono, ?_, ?_⟩
  · apply subset_antisymm
    · rintro _ ⟨n, rfl⟩; exact (hmemL n).1
    · intro l hl
      by_contra hnot
      have hlt : ∀ n, s n < l := by
        intro n
        induction n with
        | zero =>
          refine lt_of_le_of_ne ?_ (fun h => hnot ⟨0, h⟩)
          rw [hs0]; exact le_of_not_gt (wellFounded_lt.not_lt_min L hl)
        | succ n ih =>
          refine lt_of_le_of_ne ?_ (fun h => hnot ⟨n + 1, h⟩)
          have hmem : l ∈ ({y | y ∈ L ∧ s n < y} : Set Omega1) := ⟨hl, ih⟩
          rw [hsS]; rw [show nxt = nextIn L from rfl, nextIn_eq ⟨l, hmem⟩]
          exact le_of_not_gt (wellFounded_lt.not_lt_min _ hmem)
      refine hrinf ((hseg l hl.1).subset ?_)
      rintro _ ⟨n, rfl⟩; exact ⟨(hmemL n).1, (hlt n).le⟩
  · intro η hη
    by_contra hcon
    push Not at hcon
    refine hrinf ((hseg η hη).subset ?_)
    rintro _ ⟨n, rfl⟩; exact ⟨(hmemL n).1, hcon n⟩

theorem isHajnalMateType_iff_finiteBelow (G : SimpleGraph Omega1) :
    IsHajnalMateType G ↔ FiniteBelow G :=
  ⟨finiteBelow_of_isHajnalMateType, isHajnalMateType_of_finiteBelow⟩

/-! ## §2. Hajnal–Máté-type graphs are Shelah-free -/

theorem shelahFree_of_isHajnalMateType {G : SimpleGraph Omega1} (hG : IsHajnalMateType G) :
    ShelahFree G := by
  have hfb := finiteBelow_of_isHajnalMateType hG
  rw [shelahFree_iff]
  intro X hX
  obtain ⟨b, hb⟩ := exists_upper X hX
  refine (countable_Iic b).mono ?_
  rintro v ⟨-, hinf⟩
  by_contra hvb
  have hbv : b < v := lt_of_not_ge hvb
  refine hinf ((hfb v b hbv).subset ?_)
  rintro x ⟨hx, hadj⟩
  exact ⟨hb x hx, hadj.symm⟩

/-! ## §2. Club decomposition of a Shelah-free graph -/

section Decomposition

variable (G : SimpleGraph Omega1)

/-- The closure sequence `γ`: `γ ξ` is a strict upper bound of all earlier closed
segments `[0, γ ζ]` (`ζ < ξ`) and of the countably many exceptional vertices for
their union. -/
noncomputable def gam : Omega1 → Omega1 :=
  wellFounded_lt.fix fun ξ r =>
    ub ((⋃ ζ : Iio ξ, Iic (r ζ.1 ζ.2)) ∪ badSet G (⋃ ζ : Iio ξ, Iic (r ζ.1 ζ.2)))

/-- The union of the closed segments below `γ ζ`, `ζ < ξ`. -/
def segs (ξ : Omega1) : Set Omega1 := ⋃ ζ : Iio ξ, Iic (gam G ζ.1)

theorem gam_eq (ξ : Omega1) : gam G ξ = ub (segs G ξ ∪ badSet G (segs G ξ)) := by
  rw [gam, WellFounded.fix_eq]; rfl

theorem segs_countable (ξ : Omega1) : (segs G ξ).Countable := by
  have : Countable (Iio ξ) := (countable_Iio ξ).to_subtype
  exact countable_iUnion fun ζ => countable_Iic _

variable {G}

theorem lt_gam_of_mem (hG : ∀ X : Set Omega1, X.Countable → (badSet G X).Countable)
    {ξ x : Omega1} (hx : x ∈ segs G ξ ∪ badSet G (segs G ξ)) : x < gam G ξ := by
  rw [gam_eq]
  exact lt_ub ((segs_countable G ξ).union (hG _ (segs_countable G ξ))) hx

variable (hG : ∀ X : Set Omega1, X.Countable → (badSet G X).Countable)
include hG

theorem gam_strictMono : StrictMono (gam G) := by
  intro ζ ξ h
  exact lt_gam_of_mem hG (Or.inl (mem_iUnion.mpr ⟨⟨ζ, h⟩, mem_Iic.mpr le_rfl⟩))

theorem exists_lt_gam (v : Omega1) : ∃ ξ, v < gam G ξ := by
  obtain ⟨b, hb⟩ := exists_upper {v} (countable_singleton v)
  exact ⟨b, (hb v rfl).trans_le (gam_strictMono hG).le_apply⟩

/-- The interval index of a vertex: the least `ξ` with `v < γ ξ`. -/
noncomputable def idx (v : Omega1) : Omega1 :=
  wellFounded_lt.min {ξ | v < gam G ξ} (exists_lt_gam hG v)

theorem lt_gam_idx (v : Omega1) : v < gam G (idx hG v) :=
  wellFounded_lt.min_mem {ξ | v < gam G ξ} (exists_lt_gam hG v)

theorem gam_le_of_lt_idx {v ζ : Omega1} (h : ζ < idx hG v) : gam G ζ ≤ v :=
  le_of_not_gt fun h' => wellFounded_lt.not_lt_min {ξ | v < gam G ξ} h' h

theorem idx_fiber_countable (ξ : Omega1) : {v | idx hG v = ξ}.Countable := by
  refine (countable_Iio (gam G ξ)).mono ?_
  rintro v rfl; exact lt_gam_idx hG v

/-- The key closure property: a vertex has only finitely many neighbours among the
vertices of strictly earlier interval index than any `η` below its own index. -/
theorem finite_nbrs_below {v η : Omega1} (hη : η < idx hG v) :
    {u | idx hG u < η ∧ G.Adj v u}.Finite := by
  have hv : gam G η ≤ v := gam_le_of_lt_idx hG hη
  have hnot : v ∉ segs G η ∪ badSet G (segs G η) := fun hm =>
    absurd (lt_gam_of_mem hG hm) (not_lt.mpr hv)
  have hfin : {x | x ∈ segs G η ∧ G.Adj v x}.Finite := by
    by_contra hinf
    exact hnot (Or.inr ⟨fun hm => hnot (Or.inl hm), hinf⟩)
  refine hfin.subset ?_
  rintro u ⟨hu, hadj⟩
  exact ⟨mem_iUnion.mpr ⟨⟨idx hG u, hu⟩, (lt_gam_idx hG u).le⟩, hadj⟩

/-- A slot code, injective on each interval. -/
theorem exists_code : ∃ code : Omega1 → ℕ,
    ∀ u v, idx hG u = idx hG v → code u = code v → u = v := by
  have h : ∀ ξ, ∃ e : Omega1 → ℕ, InjOn e {v | idx hG v = ξ} := fun ξ =>
    countable_iff_exists_injOn.mp (idx_fiber_countable hG ξ)
  choose e he using h
  refine ⟨fun v => e (idx hG v) v, fun u v huv hc => ?_⟩
  simp only at hc
  rw [huv] at hc
  exact he (idx hG v) huv rfl hc

/-- The transported slot graph for slot `i`. -/
def slotGraph (code : Omega1 → ℕ) (i : ℕ) : SimpleGraph Omega1 :=
  SimpleGraph.fromRel fun ξ ζ =>
    ∃ u v, idx hG u = ξ ∧ idx hG v = ζ ∧ code u = i ∧ code v = i ∧ G.Adj u v

theorem slotGraph_finiteBelow (code : Omega1 → ℕ)
    (hcode : ∀ u v, idx hG u = idx hG v → code u = code v → u = v) (i : ℕ) :
    FiniteBelow (slotGraph hG code i) := by
  intro ξ η hηξ
  by_cases hex : ∃ v, idx hG v = ξ ∧ code v = i
  · obtain ⟨v, hvξ, hvi⟩ := hex
    have huniq : ∀ w, idx hG w = ξ → code w = i → w = v := fun w hw hwi =>
      hcode w v (hw.trans hvξ.symm) (hwi.trans hvi.symm)
    refine ((finite_nbrs_below hG (v := v) (η := η) (hvξ ▸ hηξ)).image (idx hG)).subset ?_
    rintro ζ ⟨hζη, -, hrel⟩
    rcases hrel with ⟨u, w, hu, hw, hui, hwi, hadj⟩ | ⟨w, u, hw, hu, hwi, hui, hadj⟩
    · obtain rfl := huniq w hw hwi
      exact ⟨u, ⟨hu ▸ hζη, hadj.symm⟩, hu⟩
    · obtain rfl := huniq w hw hwi
      exact ⟨u, ⟨hu ▸ hζη, hadj⟩, hu⟩
  · convert (finite_empty : (∅ : Set Omega1).Finite)
    ext ζ
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ hadj
    rcases hadj with ⟨-, ⟨u, w, -, hw, -, hwi, -⟩ | ⟨w, u, hw, -, hwi, -, -⟩⟩
    · exact hex ⟨w, hw, hwi⟩
    · exact hex ⟨w, hw, hwi⟩

/-- Combining the slot colourings. -/
theorem countablyColorable_of_slots (code : Omega1 → ℕ)
    (hcode : ∀ u v, idx hG u = idx hG v → code u = code v → u = v)
    (c : ∀ i, (slotGraph hG code i).Coloring ℕ) : CountablyColorable G := by
  refine ⟨Coloring.mk (fun v => Nat.pair (code v) (c (code v) (idx hG v))) ?_⟩
  intro u v hadj heq
  rw [Nat.pair_eq_pair] at heq
  obtain ⟨hc, hcol⟩ := heq
  have hne : idx hG u ≠ idx hG v := fun h => G.ne_of_adj hadj (hcode u v h hc)
  have hslot : (slotGraph hG code (code u)).Adj (idx hG u) (idx hG v) :=
    ⟨hne, Or.inl ⟨u, v, rfl, rfl, rfl, hc.symm, hadj⟩⟩
  refine (c (code u)).valid hslot ?_
  rw [hcol, hc]

end Decomposition

/-- §2, forward step: if every graph of Hajnal–Máté type on `ω₁` is countably
colourable, then every Shelah-free graph on `ω₁` is countably colourable. -/
theorem countablyColorable_of_shelahFree
    (hHM : ∀ H : SimpleGraph Omega1, IsHajnalMateType H → CountablyColorable H)
    {G : SimpleGraph Omega1} (hG : ShelahFree G) : CountablyColorable G := by
  have hB := (shelahFree_iff G).mp hG
  obtain ⟨code, hcode⟩ := exists_code hB
  have c : ∀ i, (slotGraph hB code i).Coloring ℕ := fun i =>
    (hHM _ (isHajnalMateType_of_finiteBelow (slotGraph_finiteBelow hB code hcode i))).some
  exact countablyColorable_of_slots hB code hcode c

/-- **Main theorem (ZFC).** There is a Shelah-free `ℵ₁`-chromatic graph on `ω₁` iff
there is an uncountably chromatic graph of Hajnal–Máté type on `ω₁`. -/
theorem exists_shelahFree_aleph1Chromatic_iff :
    (∃ G : SimpleGraph Omega1, ShelahFree G ∧ IsAleph1Chromatic G) ↔
      ∃ H : SimpleGraph Omega1, IsHajnalMateType H ∧ ¬ CountablyColorable H := by
  constructor
  · rintro ⟨G, hSF, hchi⟩
    by_contra hno
    push Not at hno
    exact (isAleph1Chromatic_iff G).mp hchi (countablyColorable_of_shelahFree hno hSF)
  · rintro ⟨H, hHM, hnc⟩
    exact ⟨H, shelahFree_of_isHajnalMateType hHM, (isAleph1Chromatic_iff H).mpr hnc⟩

/-! ## The two models, with their set-theoretic inputs as hypotheses

Neither `V = L` nor SAD is formalized.  The following corollaries record exactly how
the cited combinatorial conclusions are used. -/

/-- Negative direction: under any hypothesis giving countable colourability of all
Hajnal–Máté-type graphs on `ω₁` (Avraham–Devlin–Shelah 1978, Theorem 2.1 under SAD,
taken here as the hypothesis `hADS`), no Shelah-free `ℵ₁`-chromatic graph exists. -/
theorem no_shelahFree_aleph1Chromatic_of_hajnalMate_colorable
    (hADS : ∀ H : SimpleGraph Omega1, IsHajnalMateType H → CountablyColorable H) :
    ¬ ∃ G : SimpleGraph Omega1, ShelahFree G ∧ IsAleph1Chromatic G := by
  rw [exists_shelahFree_aleph1Chromatic_iff]
  rintro ⟨H, hHM, hnc⟩
  exact hnc (hADS H hHM)

/-- Positive direction: an uncountably chromatic graph of Hajnal–Máté type (such as the
`V = L` ladder graph of EGH Theorem 6.6, taken here as the hypothesis) is a Shelah-free
`ℵ₁`-chromatic graph. -/
theorem shelahFree_aleph1Chromatic_of_hajnalMate {H : SimpleGraph Omega1}
    (hHM : IsHajnalMateType H) (hnc : ¬ CountablyColorable H) :
    ShelahFree H ∧ IsAleph1Chromatic H :=
  ⟨shelahFree_of_isHajnalMateType hHM, (isAleph1Chromatic_iff H).mpr hnc⟩

end EGHShelahGraphAvoidance

