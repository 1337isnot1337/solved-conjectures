import Mathlib.Tactic
import Mathlib.Data.Set.Finite.Basic

/-!
# Cyclic triangles on both sides of a vertex

A finite tournament of dichromatic number at least four has a vertex whose out-neighbours
contain a cyclic triangle and whose in-neighbours contain a cyclic triangle (Problem 24 of the
2024 Barbados Graph Theory Workshop, posed by Nguyen, Scott and Seymour), and four cannot be
lowered to three. The written proof is
`results/tournament-triangles-both-sides/PROOF.md`.

A tournament is a relation `r` with `IsTournament r`; `r u v` is the arc `u → v`.

Main statements:

* `three_colorable`: if every vertex has a transitive out-neighbourhood or a transitive
  in-neighbourhood, then the vertex set splits into three transitive sets;
* `exists_vertex_both_sides`: if the dichromatic number is at least four, then some vertex has a
  cyclic triangle on both sides;
* `isLeast_four`: four is the least such threshold.
-/

namespace TournamentTrianglesBothSides

variable {V : Type*} {r : V → V → Prop}

/-! ## Definitions -/

/-- A tournament: at most one arc between two vertices (in particular no loops), and at least
one arc between distinct vertices. -/
structure IsTournament (r : V → V → Prop) : Prop where
  asymm : ∀ u v, r u v → ¬ r v u
  total : ∀ u v, u ≠ v → r u v ∨ r v u

/-- A set of vertices is transitive when it contains no cyclic triangle. -/
def TransitiveSet (r : V → V → Prop) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → ¬ r c a

/-- The set `S` contains a cyclic triangle. -/
def HasCyclicTriangle (r : V → V → Prop) (S : Set V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, r a b ∧ r b c ∧ r c a

/-- The vertex set can be partitioned into `k` transitive sets (some possibly empty). -/
def Colorable (r : V → V → Prop) (k : ℕ) : Prop :=
  ∃ col : V → Fin k, ∀ i, TransitiveSet r {v | col v = i}

/-- The dichromatic number `χ(T)`: the least number of transitive sets partitioning the
vertices. -/
noncomputable def chi (r : V → V → Prop) : ℕ := sInf {k | Colorable r k}

/-- The subtournament on `S` is strongly connected. -/
def Strong (r : V → V → Prop) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ r a b) u v

/-- `X ⇒ Y`: every arc between `X` and `Y` goes from `X` to `Y`. -/
def Dom (r : V → V → Prop) (X Y : Set V) : Prop := ∀ x ∈ X, ∀ y ∈ Y, r x y

/-- `b` is met strictly between `a` and `c` going forward in the cyclic order given by `pos`. -/
def Cyc (pos : V → ℕ) (a b c : V) : Prop :=
  (pos a < pos b ∧ pos b < pos c) ∨ (pos b < pos c ∧ pos c < pos a) ∨
    (pos c < pos a ∧ pos a < pos b)

/-- The segment `[u, w]` of the cyclic order of `S` given by `pos`. -/
def seg (pos : V → ℕ) (S : Set V) (u w : V) : Set V :=
  {z | z ∈ S ∧ (z = u ∨ z = w ∨ Cyc pos u z w)}

/-- `pos` is a round order of the subtournament on `S`: it lists `S` in a cyclic order in which
the out-neighbours of each vertex immediately follow it, the in-neighbours immediately precede
it, and both sets are nonempty. -/
structure IsRound (r : V → V → Prop) (S : Set V) (pos : V → ℕ) : Prop where
  inj : Set.InjOn pos S
  out : ∀ u ∈ S, ∃ w ∈ S, r u w
  inn : ∀ u ∈ S, ∃ w ∈ S, r w u
  round : ∀ u ∈ S, ∀ z ∈ S, ∀ w ∈ S, r u w → Cyc pos u z w → r u z ∧ r z w

/-- `c` comes immediately after `d` in `S`: it is the first of the out-neighbours of `d`. -/
def Succ (r : V → V → Prop) (S : Set V) (d c : V) : Prop :=
  d ∈ S ∧ c ∈ S ∧ r d c ∧ ∀ z ∈ S, r d z → z ≠ c → r c z

/-! ## Basic facts -/

lemma IsTournament.irrefl (h : IsTournament r) (u : V) : ¬ r u u := fun hu => h.asymm u u hu hu

lemma IsTournament.ne (h : IsTournament r) {u v : V} (huv : r u v) : u ≠ v := by
  rintro rfl; exact h.irrefl u huv

lemma IsTournament.of_not (h : IsTournament r) {u v : V} (hne : u ≠ v) (hn : ¬ r u v) :
    r v u :=
  (h.total u v hne).resolve_left hn

lemma IsTournament.flip (h : IsTournament r) : IsTournament (fun a b => r b a) :=
  ⟨fun u v huv => h.asymm v u huv, fun u v hne => h.total v u hne.symm⟩

lemma TransitiveSet.mono {S T : Set V} (h : TransitiveSet r T) (hST : S ⊆ T) :
    TransitiveSet r S :=
  fun a ha b hb c hc => h a (hST ha) b (hST hb) c (hST hc)

lemma TransitiveSet.flip {S : Set V} (h : TransitiveSet r S) :
    TransitiveSet (fun a b => r b a) S :=
  fun a ha b hb c hc h1 h2 h3 => h a ha c hc b hb h3 h2 h1

lemma TransitiveSet.arc_trans (ht : IsTournament r) {S : Set V} (hS : TransitiveSet r S)
    {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : r a b) (hbc : r b c) :
    r a c := by
  refine ht.of_not ?_ (hS a ha b hb c hc hab hbc)
  rintro rfl; exact ht.asymm _ _ hab hbc

lemma not_hasCyclicTriangle_iff {S : Set V} :
    ¬ HasCyclicTriangle r S ↔ TransitiveSet r S := by
  unfold HasCyclicTriangle TransitiveSet
  constructor
  · intro h a ha b hb c hc h1 h2 h3
    exact h ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩
  · rintro h ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩
    exact h a ha b hb c hc h1 h2 h3

/-- A union of two transitive sets, one dominating the other, is transitive. -/
lemma transitive_union (ht : IsTournament r) {X Y : Set V} (hX : TransitiveSet r X)
    (hY : TransitiveSet r Y) (hXY : Dom r X Y) : TransitiveSet r (X ∪ Y) := by
  have back : ∀ y ∈ Y, ∀ x ∈ X, ¬ r y x := fun y hy x hx => ht.asymm _ _ (hXY x hx y hy)
  intro a ha b hb c hc h1 h2 h3
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact hX a ha b hb c hc h1 h2 h3
  · exact back c hc a ha h3
  · exact back b hb c hc h2
  · exact back c hc a ha h3
  · exact back a ha b hb h1
  · exact back a ha b hb h1
  · exact back b hb c hc h2
  · exact hY a ha b hb c hc h1 h2 h3

/-- A nonempty finite transitive set has a source. -/
lemma exists_source [Finite V] (ht : IsTournament r) {S : Set V} (hS : TransitiveSet r S)
    (hne : S.Nonempty) : ∃ s ∈ S, ∀ t ∈ S, t ≠ s → r s t := by
  obtain ⟨s, hs, hmin⟩ :=
    Set.exists_min_image S (fun v => {u | u ∈ S ∧ r u v}.ncard) S.toFinite hne
  refine ⟨s, hs, fun t htS hts => ?_⟩
  refine ht.of_not hts fun hr => ?_
  have hlt : {u | u ∈ S ∧ r u t}.ncard < {u | u ∈ S ∧ r u s}.ncard := by
    refine Set.ncard_lt_ncard ⟨fun u hu => ?_, fun hsub => ?_⟩ (Set.toFinite _)
    · exact ⟨hu.1, hS.arc_trans ht hu.1 htS hs hu.2 hr⟩
    · exact ht.irrefl t (hsub ⟨htS, hr⟩).2
  exact absurd (hmin t htS) (not_le.2 hlt)

/-- A nonempty finite transitive set has a sink. -/
lemma exists_sink [Finite V] (ht : IsTournament r) {S : Set V} (hS : TransitiveSet r S)
    (hne : S.Nonempty) : ∃ s ∈ S, ∀ t ∈ S, t ≠ s → r t s :=
  exists_source ht.flip hS.flip hne

/-- A set closed under out-arcs inside `S` contains everything reachable from it. -/
lemma Strong.closed {S W : Set V} (hS : Strong r S) {w : V} (hwS : w ∈ S) (hwW : w ∈ W)
    (hcl : ∀ a ∈ W, ∀ b ∈ S, r a b → b ∈ W) : S ⊆ W := by
  intro v hv
  have h := hS w hwS v hv
  clear hv
  induction h with
  | refl => exact hwW
  | tail _ hbc ih => exact hcl _ ih _ hbc.2.1 hbc.2.2

lemma Strong.flip {S : Set V} (hS : Strong r S) : Strong (fun a b => r b a) S := by
  intro u hu v hv
  have h := hS v hv u hu
  clear hu hv
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.head ⟨hbc.2.1, hbc.1, hbc.2.2⟩

/-! ## Section 1: tournaments with transitive out-neighbourhoods -/

/-- **Lemma 1.** A finite non-transitive tournament on `S` whose out-neighbourhoods are all
transitive splits as `D₁ ⇒ D₂` with `D₂` transitive, `D₁` strongly connected with at least three
vertices and with transitive in-neighbourhoods in `D₁`. -/
theorem lemma1 [Finite V] (ht : IsTournament r) (S : Set V) (hS : ¬ TransitiveSet r S)
    (hout : ∀ v ∈ S, TransitiveSet r {u | u ∈ S ∧ r v u}) :
    ∃ D₁ D₂ : Set V, D₁ ∪ D₂ = S ∧ Disjoint D₁ D₂ ∧ Dom r D₁ D₂ ∧ TransitiveSet r D₂ ∧
      Strong r D₁ ∧ 3 ≤ D₁.ncard ∧ ∀ v ∈ D₁, TransitiveSet r {u | u ∈ D₁ ∧ r u v} := by
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact absurd (fun a ha => by rw [h] at ha; exact ha.elim) hS
    · exact h
  -- `D₁` is a smallest nonempty set dominating the rest of `S`.
  obtain ⟨D₁, ⟨hD1S, hD1ne, hdom⟩, hmin⟩ := Set.exists_min_image
    {W : Set V | W ⊆ S ∧ W.Nonempty ∧ Dom r W (S \ W)} Set.ncard (Set.toFinite _)
    ⟨S, subset_rfl, hSne, fun x _ y hy => absurd hy.1 hy.2⟩
  have hD2 : ∀ v ∈ D₁, TransitiveSet r (S \ D₁) := fun v hv =>
    (hout v (hD1S hv)).mono fun u hu => ⟨hu.1, hdom v hv u hu⟩
  have hstr : Strong r D₁ := by
    intro u hu v hv
    by_contra hcon
    set R : Set V := {w | w ∈ D₁ ∧
      Relation.ReflTransGen (fun a b => a ∈ D₁ ∧ b ∈ D₁ ∧ r a b) u w} with hR
    have huR : u ∈ R := ⟨hu, .refl⟩
    have hvR : v ∉ R := fun h => hcon h.2
    have hW : (D₁ \ R) ∈ {W : Set V | W ⊆ S ∧ W.Nonempty ∧ Dom r W (S \ W)} := by
      refine ⟨fun w hw => hD1S hw.1, ⟨v, hv, hvR⟩, fun x hx y hy => ?_⟩
      by_cases hyD : y ∈ D₁
      · have hyR : y ∈ R := by
          by_contra h; exact hy.2 ⟨hyD, h⟩
        refine ht.of_not (fun e => hx.2 (e ▸ hyR)) fun h => hx.2 ?_
        exact ⟨hx.1, hyR.2.tail ⟨hyR.1, hx.1, h⟩⟩
      · exact hdom x hx.1 y ⟨hy.1, hyD⟩
    have hlt : (D₁ \ R).ncard < D₁.ncard :=
      Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => (h hu).2 huR⟩ (Set.toFinite _)
    exact absurd (hmin _ hW) (not_le.2 hlt)
  have h3 : 3 ≤ D₁.ncard := by
    obtain ⟨v, hv⟩ := hD1ne
    have hex : ∃ w ∈ D₁, w ≠ v := by
      by_contra hcon
      push Not at hcon
      apply hS
      have hsplit : S ⊆ {v} ∪ (S \ D₁) := by
        intro u hu
        by_cases huD : u ∈ D₁
        · exact Or.inl (hcon u huD)
        · exact Or.inr ⟨hu, huD⟩
      refine (transitive_union ht ?_ (hD2 v hv) ?_).mono hsplit
      · intro a ha b hb c _ h1 _ _
        rw [Set.mem_singleton_iff] at ha hb
        rw [ha, hb] at h1
        exact ht.irrefl v h1
      · intro x hx y hy
        rw [Set.mem_singleton_iff] at hx
        exact hx ▸ hdom v hv y hy
    obtain ⟨w, hw, hwv⟩ := hex
    -- an out-arc of `v` and an in-arc of `v` inside `D₁`
    have hout1 : ∃ p ∈ D₁, r v p := by
      rcases Relation.ReflTransGen.cases_head (hstr v hv w hw) with h | ⟨p, hp, _⟩
      · exact absurd h.symm hwv
      · exact ⟨p, hp.2.1, hp.2.2⟩
    have hin1 : ∃ q ∈ D₁, r q v := by
      rcases Relation.ReflTransGen.cases_tail (hstr w hw v hv) with h | ⟨q, _, hq⟩
      · exact absurd h.symm hwv
      · exact ⟨q, hq.1, hq.2.2⟩
    obtain ⟨p, hp, hvp⟩ := hout1
    obtain ⟨q, hq, hqv⟩ := hin1
    have hpq : p ≠ q := by
      rintro rfl; exact ht.asymm _ _ hvp hqv
    have hsub : ({v, p, q} : Set V) ⊆ D₁ := by
      rintro u (rfl | rfl | rfl) <;> assumption
    have hcard : ({v, p, q} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair hpq]
      rintro (h | h)
      · exact ht.ne hvp h
      · exact ht.ne hqv (Set.mem_singleton_iff.1 h).symm
    exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨D₁, S \ D₁, Set.union_sdiff_cancel hD1S, Set.disjoint_sdiff_right, hdom, ?_, hstr, h3,
    ?_⟩
  · obtain ⟨v, hv⟩ := hD1ne
    exact hD2 v hv
  intro v hv c₁ hc1 c₂ hc2 c₃ hc3 h12 h23 h31
  set C : Set V := {c₁, c₂, c₃} with hC
  set W : Set V := {w | w ∈ D₁ ∧ Dom r C {w}} with hW
  have hCD : C ⊆ D₁ := by
    rintro u (rfl | rfl | rfl)
    exacts [hc1.1, hc2.1, hc3.1]
  have hvW : v ∈ W := by
    refine ⟨hv, fun x hx y hy => ?_⟩
    rw [Set.mem_singleton_iff] at hy; subst hy
    rcases hx with rfl | rfl | rfl
    exacts [hc1.2, hc2.2, hc3.2]
  have hCW : ∀ x ∈ C, x ∉ W := fun x hx hxW => ht.irrefl x (hxW.2 x hx x rfl)
  have hcl : ∀ w ∈ W, ∀ u ∈ D₁, r w u → u ∈ W := by
    intro w hw u hu hwu
    have hCw : ∀ x ∈ C, r x w := fun x hx => hw.2 x hx w rfl
    have huC : u ∉ C := fun h => ht.asymm _ _ (hCw u h) hwu
    have hne : ∀ x ∈ C, x ≠ u := fun x hx e => huC (e ▸ hx)
    have m1 : c₁ ∈ C := Or.inl rfl
    have m2 : c₂ ∈ C := Or.inr (Or.inl rfl)
    have m3 : c₃ ∈ C := Or.inr (Or.inr rfl)
    -- no arc `p → q` of the triangle has `p → u → q`
    have key : ∀ p ∈ C, ∀ q ∈ C, r p q → r p u → ¬ r u q := by
      intro p hp q hq hpq hpu huq
      exact hout p (hD1S (hCD hp)) q ⟨hD1S (hCD hq), hpq⟩ w ⟨hD1S hw.1, hCw p hp⟩ u
        ⟨hD1S hu, hpu⟩ (hCw q hq) hwu huq
    have notall : ¬ (r u c₁ ∧ r u c₂ ∧ r u c₃) := fun ⟨a, b, c⟩ =>
      hout u (hD1S hu) c₁ ⟨hD1S (hCD m1), a⟩ c₂ ⟨hD1S (hCD m2), b⟩ c₃ ⟨hD1S (hCD m3), c⟩
        h12 h23 h31
    have all : r c₁ u ∧ r c₂ u ∧ r c₃ u := by
      rcases ht.total c₁ u (hne _ m1) with a | a <;>
      rcases ht.total c₂ u (hne _ m2) with b | b <;>
      rcases ht.total c₃ u (hne _ m3) with c | c
      · exact ⟨a, b, c⟩
      · exact (key _ m2 _ m3 h23 b c).elim
      · exact (key _ m1 _ m2 h12 a b).elim
      · exact (key _ m1 _ m2 h12 a b).elim
      · exact (key _ m3 _ m1 h31 c a).elim
      · exact (key _ m2 _ m3 h23 b c).elim
      · exact (key _ m3 _ m1 h31 c a).elim
      · exact (notall ⟨a, b, c⟩).elim
    refine ⟨hu, fun x hx y hy => ?_⟩
    rw [Set.mem_singleton_iff] at hy; subst hy
    rcases hx with rfl | rfl | rfl
    exacts [all.1, all.2.1, all.2.2]
  have m1 : c₁ ∈ C := Or.inl rfl
  exact hCW c₁ m1 (hstr.closed hv hvW hcl (hCD m1))

/-- The consequence of Lemma 1 stated after its proof: for `x ∈ D₁` the sets
`{x} ∪ N⁺_{D₁}(x)` and `N⁻_{D₁}(x) ∪ D₂` are transitive, and they partition `D₁ ∪ D₂`, so
`χ(D) ≤ 2`. -/
theorem lemma1_two_classes (ht : IsTournament r) {D₁ D₂ : Set V}
    (hdom : Dom r D₁ D₂) (hD2 : TransitiveSet r D₂) {x : V} (hx : x ∈ D₁)
    (hout : TransitiveSet r {u | u ∈ D₁ ∪ D₂ ∧ r x u})
    (hin : TransitiveSet r {u | u ∈ D₁ ∧ r u x}) :
    TransitiveSet r ({x} ∪ {u | u ∈ D₁ ∧ r x u}) ∧
      TransitiveSet r ({u | u ∈ D₁ ∧ r u x} ∪ D₂) ∧
      ({x} ∪ {u | u ∈ D₁ ∧ r x u}) ∪ ({u | u ∈ D₁ ∧ r u x} ∪ D₂) = D₁ ∪ D₂ := by
  refine ⟨?_, ?_, ?_⟩
  · refine transitive_union ht ?_ (hout.mono fun u hu => ⟨Or.inl hu.1, hu.2⟩) ?_
    · intro a ha b hb c _ h1 _ _
      rw [Set.mem_singleton_iff] at ha hb
      rw [ha, hb] at h1
      exact ht.irrefl x h1
    · intro a ha b hb
      rw [Set.mem_singleton_iff] at ha
      exact ha ▸ hb.2
  · exact transitive_union ht hin hD2 fun a ha b hb => hdom a ha.1 b hb
  · ext u
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ((rfl | h) | h | h)
      exacts [Or.inl hx, Or.inl h.1, Or.inl h.1, Or.inr h]
    · rintro (h | h)
      · by_cases e : u = x
        · exact Or.inl (Or.inl e)
        rcases ht.total x u (Ne.symm e) with a | a
        · exact Or.inl (Or.inr ⟨h, a⟩)
        · exact Or.inr (Or.inl ⟨h, a⟩)
      · exact Or.inr (Or.inr h)

/-- **After Lemma 1.** A finite tournament whose out-neighbourhoods are all transitive has
`χ ≤ 2`. -/
theorem colorable_two_of_out_transitive [Finite V] (ht : IsTournament r)
    (hout : ∀ v, TransitiveSet r {u | r v u}) : Colorable r 2 := by
  classical
  by_cases hT : TransitiveSet r Set.univ
  · exact ⟨fun _ => 0, fun i => hT.mono (Set.subset_univ _)⟩
  obtain ⟨D₁, D₂, hU, -, hdom, hD2, -, h3, hin⟩ :=
    lemma1 ht Set.univ hT fun v _ => (hout v).mono fun u hu => hu.2
  obtain ⟨x, hx⟩ : D₁.Nonempty := Set.nonempty_of_ncard_ne_zero (by lia)
  obtain ⟨h1, h2, h12⟩ := lemma1_two_classes ht hdom hD2 hx
    ((hout x).mono fun u hu => hu.2) (hin x hx)
  set K₁ : Set V := {x} ∪ {u | u ∈ D₁ ∧ r x u}
  refine ⟨fun v => if v ∈ K₁ then 0 else 1, fun i => ?_⟩
  fin_cases i
  · refine h1.mono fun v hv => ?_
    replace hv : (if v ∈ K₁ then (0 : Fin 2) else 1) = 0 := hv
    split_ifs at hv with a
    · exact a
    · exact absurd hv (by decide)
  · refine h2.mono fun v hv => ?_
    replace hv : (if v ∈ K₁ then (0 : Fin 2) else 1) = 1 := hv
    split_ifs at hv with a
    · exact absurd hv (by decide)
    have hv' : v ∈ D₁ ∪ D₂ := hU ▸ Set.mem_univ v
    rw [← h12] at hv'
    exact hv'.resolve_left a

/-- **Lemma 2.** A finite strongly connected tournament with at least three vertices, all of
whose out-neighbourhoods and in-neighbourhoods are transitive, has a round order. The order can
be taken to start at any given vertex `x`. -/
theorem lemma2 [Finite V] (ht : IsTournament r) (S : Set V) (hS : Strong r S)
    (h3 : 3 ≤ S.ncard) (hout : ∀ v ∈ S, TransitiveSet r {u | u ∈ S ∧ r v u})
    (hin : ∀ v ∈ S, TransitiveSet r {u | u ∈ S ∧ r u v}) (x : V) (hx : x ∈ S) :
    ∃ pos : V → ℕ, IsRound r S pos ∧ ∀ v ∈ S, v ≠ x → pos x < pos v := by
  classical
  have other : ∀ u ∈ S, ∃ w ∈ S, w ≠ u := fun u _ =>
    Set.exists_ne_of_one_lt_ncard (by lia) u
  have hO : ∀ u ∈ S, ∃ w ∈ S, r u w := by
    intro u hu
    obtain ⟨w, hw, hwu⟩ := other u hu
    rcases Relation.ReflTransGen.cases_head (hS u hu w hw) with h | ⟨p, hp, _⟩
    · exact absurd h.symm hwu
    · exact ⟨p, hp.2.1, hp.2.2⟩
  have hI : ∀ u ∈ S, ∃ w ∈ S, r w u := by
    intro u hu
    obtain ⟨w, hw, hwu⟩ := other u hu
    rcases Relation.ReflTransGen.cases_tail (hS w hw u hu) with h | ⟨q, _, hq⟩
    · exact absurd h.symm hwu
    · exact ⟨q, hq.1, hq.2.2⟩
  set X : Set V := {u | u ∈ S ∧ r x u} with hX
  set Y : Set V := {u | u ∈ S ∧ r u x} with hY
  have tX : TransitiveSet r X := hout x hx
  have tY : TransitiveSet r Y := hin x hx
  set rank : Set V → V → ℕ := fun Z v => {u | u ∈ Z ∧ r u v}.ncard with hrank
  have mono : ∀ Z : Set V, TransitiveSet r Z → ∀ u ∈ Z, ∀ v ∈ Z, r u v →
      rank Z u < rank Z v := by
    intro Z hZ u hu v hv huv
    refine Set.ncard_lt_ncard ⟨fun w hw => ?_, fun hsub => ?_⟩ (Set.toFinite _)
    · exact ⟨hw.1, hZ.arc_trans ht hw.1 hu hv hw.2 huv⟩
    · exact ht.irrefl u (hsub ⟨hu, huv⟩).2
  have rank_le : ∀ Z : Set V, Z ⊆ S → ∀ v, rank Z v ≤ S.ncard := fun Z hZ v =>
    Set.ncard_le_ncard (fun u hu => hZ hu.1) (Set.toFinite _)
  set pos : V → ℕ := fun v =>
    if v = x then 0 else if r x v then 1 + rank X v else S.ncard + 2 + rank Y v with hpos
  have px : pos x = 0 := by simp [hpos]
  have pX : ∀ v ∈ X, pos v = 1 + rank X v := by
    intro v hv
    have : v ≠ x := (ht.ne hv.2).symm
    simp [hpos, this, hv.2]
  have pY : ∀ v ∈ Y, pos v = S.ncard + 2 + rank Y v := by
    intro v hv
    have : v ≠ x := ht.ne hv.2
    simp [hpos, this, ht.asymm _ _ hv.2]
  have cls : ∀ v ∈ S, v = x ∨ v ∈ X ∨ v ∈ Y := by
    intro v hv
    by_cases e : v = x
    · exact Or.inl e
    rcases ht.total x v (Ne.symm e) with a | a
    · exact Or.inr (Or.inl ⟨hv, a⟩)
    · exact Or.inr (Or.inr ⟨hv, a⟩)
  have XY : ∀ u ∈ X, ∀ v ∈ Y, pos u < pos v := by
    intro u hu v hv
    have := rank_le X (fun w hw => hw.1) u
    rw [pX u hu, pY v hv]; lia
  have xpos : ∀ v ∈ S, v ≠ x → pos x < pos v := by
    intro v hv hvx
    rcases cls v hv with e | h | h
    · exact absurd e hvx
    · rw [px, pX v h]; lia
    · rw [px, pY v h]; lia
  -- within one side, arcs go forward
  have inX : ∀ u ∈ X, ∀ v ∈ X, (r u v ↔ pos u < pos v) := by
    intro u hu v hv
    rw [pX u hu, pX v hv]
    constructor
    · intro h; have := mono X tX u hu v hv h; lia
    · intro h
      refine ht.of_not (fun e => by subst e; lia) fun h' => ?_
      have := mono X tX v hv u hu h'; lia
  have inY : ∀ u ∈ Y, ∀ v ∈ Y, (r u v ↔ pos u < pos v) := by
    intro u hu v hv
    rw [pY u hu, pY v hv]
    constructor
    · intro h; have := mono Y tY u hu v hv h; lia
    · intro h
      refine ht.of_not (fun e => by subst e; lia) fun h' => ?_
      have := mono Y tY v hv u hu h'; lia
  have inj : Set.InjOn pos S := by
    intro u hu v hv e
    by_contra hne
    rcases cls u hu with a | a | a <;> rcases cls v hv with b | b | b
    · exact hne (a.trans b.symm)
    · have := xpos v hv (fun c => hne (a.trans c.symm)); rw [a] at e; lia
    · have := xpos v hv (fun c => hne (a.trans c.symm)); rw [a] at e; lia
    · have := xpos u hu (fun c => hne (c.trans b.symm)); rw [b] at e; lia
    · rcases ht.total u v hne with h | h
      · have := (inX u a v b).1 h; lia
      · have := (inX v b u a).1 h; lia
    · have := XY u a v b; lia
    · have := xpos u hu (fun c => hne (c.trans b.symm)); rw [b] at e; lia
    · have := XY v b u a; lia
    · rcases ht.total u v hne with h | h
      · have := (inY u a v b).1 h; lia
      · have := (inY v b u a).1 h; lia
  -- arcs between the two sides are monotone
  have mono1 : ∀ i ∈ X, ∀ a ∈ Y, ∀ b ∈ Y, pos a < pos b → r a i → r i b → False := by
    intro i hi a ha b hb hab hai hib
    have hab' := (inY a ha b hb).2 hab
    exact hout a ha.1 x ⟨hx, ha.2⟩ i ⟨hi.1, hai⟩ b ⟨hb.1, hab'⟩ hi.2 hib hb.2
  have mono2 : ∀ j ∈ Y, ∀ a ∈ X, ∀ b ∈ X, pos a < pos b → r a j → r j b → False := by
    intro j hj a ha b hb hab haj hjb
    have hab' := (inX a ha b hb).2 hab
    exact hin b hb.1 x ⟨hx, hb.2⟩ a ⟨ha.1, hab'⟩ j ⟨hj.1, hjb⟩ ha.2 haj hj.2
  refine ⟨pos, ⟨inj, hO, hI, ?_⟩, xpos⟩
  intro u hu z hz w hw huw hcyc
  have nzu : z ≠ u := by rintro rfl; unfold Cyc at hcyc; lia
  have nzw : z ≠ w := by rintro rfl; unfold Cyc at hcyc; lia
  have nuw : u ≠ w := ht.ne huw
  have neg : ∀ a b : V, a ≠ b → ¬ r a b → r b a := fun a b h h' => ht.of_not h h'
  unfold Cyc at hcyc
  rcases cls u hu with a | a | a <;> rcases cls z hz with b | b | b <;>
    rcases cls w hw with c | c | c
  -- `u = x`
  · exact absurd (b.trans a.symm) nzu
  · exact absurd (b.trans a.symm) nzu
  · exact absurd (b.trans a.symm) nzu
  · exact absurd (a.trans c.symm) nuw
  · subst a
    have h1 := (inX z b w c).2 (by have := xpos z hz nzu; lia)
    exact ⟨b.2, h1⟩
  · exact (ht.asymm _ _ (a ▸ huw) c.2).elim
  · exact absurd (a.trans c.symm) nuw
  · subst a
    have := xpos z hz nzu
    have := XY w c z b
    have := xpos w hw nuw.symm
    lia
  · exact (ht.asymm _ _ (a ▸ huw) c.2).elim
  -- `u ∈ X`
  · subst b
    subst c
    exact (ht.asymm _ _ huw a.2).elim
  · subst b
    have := xpos u hu (ht.ne a.2).symm
    have := xpos w hw (ht.ne c.2).symm
    have := (inX u a w c).1 huw
    lia
  · subst b
    have := xpos u hu (ht.ne a.2).symm
    have := XY u a w c
    lia
  · subst c
    exact (ht.asymm _ _ huw a.2).elim
  · have := (inX u a w c).1 huw
    exact ⟨(inX u a z b).2 (by lia), (inX z b w c).2 (by lia)⟩
  · have h1 : pos u < pos z := by
      have := XY u a w c; have := XY z b w c; lia
    have hzw : pos z < pos w := XY z b w c
    have huz := (inX u a z b).2 h1
    refine ⟨huz, neg _ _ nzw.symm fun h => ?_⟩
    exact mono2 w c u a z b h1 huw h
  · subst c
    exact (ht.asymm _ _ huw a.2).elim
  · have := (inX u a w c).1 huw
    have := XY u a z b
    have := XY w c z b
    lia
  · have hzw : pos z < pos w := by
      have := XY u a z b; have := XY u a w c; lia
    have hzw' := (inY z b w c).2 hzw
    refine ⟨neg _ _ nzu fun h => ?_, hzw'⟩
    exact mono1 u a z b w c hzw h huw
  -- `u ∈ Y`
  · subst b
    subst c
    have := xpos u hu (ht.ne a.2)
    lia
  · subst b
    exact ⟨a.2, c.2⟩
  · subst b
    have := (inY u a w c).1 huw
    have := xpos u hu (ht.ne a.2)
    have := xpos w hw (ht.ne c.2)
    lia
  · subst c
    have h1 : pos u < pos z := by
      have := xpos u hu (ht.ne a.2); have := xpos z hz (fun e => by
        rw [e, px] at hcyc; lia)
      lia
    have hz' : z ∈ Y := by
      rcases cls z hz with e | h | h
      · rw [e] at h1; lia
      · have := XY z h u a; lia
      · exact h
    exact ⟨(inY u a z hz').2 h1, hz'.2⟩
  · have hzw : pos z < pos w := by
      have := XY z b u a; have := XY w c u a; lia
    have hzw' := (inX z b w c).2 hzw
    refine ⟨neg _ _ nzu fun h => ?_, hzw'⟩
    exact mono2 u a z b w c hzw h huw
  · have := (inY u a w c).1 huw
    have := XY z b u a
    have := XY z b w c
    have := xpos z hz (ht.ne b.2).symm
    lia
  · subst c
    have h1 : pos u < pos z := by
      have := xpos u hu (ht.ne a.2); rw [px] at hcyc this; lia
    exact ⟨(inY u a z b).2 h1, b.2⟩
  · have h1 : pos u < pos z := by
      have := XY w c u a; have := XY w c z b; lia
    have hwz : pos w < pos z := XY w c z b
    have huz := (inY u a z b).2 h1
    refine ⟨huz, neg _ _ nzw.symm fun h => ?_⟩
    exact mono1 w c u a z b h1 huw h
  · have := (inY u a w c).1 huw
    exact ⟨(inY u a z b).2 (by lia), (inY z b w c).2 (by lia)⟩

/-! ## Facts about round orders -/

/-- **(R).** In a round order, if `u → w` and `y` comes before `z` in `[u, w]` (that is,
`y = u ≠ z`, or `y` is met strictly between `u` and `z`), then `y → z`. -/
theorem round_R {S : Set V} {pos : V → ℕ} (h : IsRound r S pos) {u w y z : V}
    (hu : u ∈ S) (hw : w ∈ S) (huw : r u w) (hy : y ∈ seg pos S u w) (hz : z ∈ seg pos S u w)
    (hyz : (y = u ∧ z ≠ u) ∨ Cyc pos u y z) : r y z := by
  obtain ⟨hyS, hy'⟩ := hy
  obtain ⟨hzS, hz'⟩ := hz
  rcases hyz with ⟨rfl, h1⟩ | h1
  · rcases hz' with e | rfl | hc
    · exact absurd e h1
    · exact huw
    · exact (h.round y hu z hzS w hw huw hc).1
  rcases hz' with rfl | rfl | hc
  · unfold Cyc at h1; lia
  · exact (h.round u hu y hyS z hw huw h1).2
  have hyc : Cyc pos u y w := by unfold Cyc at h1 hc ⊢; lia
  have hyw := (h.round u hu y hyS w hw huw hyc).2
  have h2 : Cyc pos y z w := by unfold Cyc at h1 hc ⊢; lia
  exact (h.round y hyS z hzS w hw hyw h2).1

/-- If nothing lies between `u` and `v` in a round order, then `v` comes immediately after `u`. -/
lemma IsRound.succ (ht : IsTournament r) {S : Set V} {pos : V → ℕ} (h : IsRound r S pos)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hno : ∀ z ∈ S, ¬ Cyc pos u z v) :
    Succ r S u v := by
  have npuv : pos u ≠ pos v := fun e => huv (h.inj hu hv e)
  have after : ∀ z ∈ S, z ≠ u → z ≠ v → Cyc pos u v z := by
    intro z hz hzu hzv
    have h1 : pos z ≠ pos u := fun e => hzu (h.inj hz hu e)
    have h2 : pos z ≠ pos v := fun e => hzv (h.inj hz hv e)
    have := hno z hz
    unfold Cyc at this ⊢; lia
  have harc : r u v := by
    obtain ⟨w, hw, huw⟩ := h.out u hu
    by_cases e : w = v
    · exact e ▸ huw
    exact (h.round u hu v hv w hw huw (after w hw (ht.ne huw).symm e)).1
  refine ⟨hu, hv, harc, fun z hz huz hzv => ?_⟩
  exact (h.round u hu v hv z hz huz (after z hz (ht.ne huz).symm hzv)).2

/-- A tournament with a round order is not transitive. -/
lemma IsRound.not_transitive [Finite V] (ht : IsTournament r) {S : Set V} {pos : V → ℕ}
    (h : IsRound r S pos) (hne : S.Nonempty) : ¬ TransitiveSet r S := by
  intro htr
  obtain ⟨s, hs, hsrc⟩ := exists_source ht htr hne
  obtain ⟨w, hw, hws⟩ := h.inn s hs
  exact ht.asymm _ _ hws (hsrc w hw (ht.ne hws))

/-- Every vertex of a round order has a predecessor. -/
lemma IsRound.exists_pred [Finite V] (ht : IsTournament r) {S : Set V} {pos : V → ℕ}
    (h : IsRound r S pos) {c : V} (hc : c ∈ S)
    (hin : TransitiveSet r {u | u ∈ S ∧ r u c}) : ∃ d, Succ r S d c := by
  obtain ⟨w, hw, hwc⟩ := h.inn c hc
  obtain ⟨d, hd, hsink⟩ := exists_sink ht hin ⟨w, hw, hwc⟩
  refine ⟨d, hd.1, hc, hd.2, fun z hz hdz hzc => ?_⟩
  refine ht.of_not hzc fun hzc' => ?_
  exact ht.asymm _ _ hdz (hsink z ⟨hz, hzc'⟩ (ht.ne hdz).symm)

/-! ## Section 2: the two sides -/

/-- **(P1).** `a → a'` with transitive out-neighbourhood at `a`. -/
lemma P1 (ht : IsTournament r) {a a' b b' : V}
    (ha : TransitiveSet r {u | r a u}) (haa' : r a a') (hbb' : r b b')
    (hab : r a b) (hab' : r a b') (ha'b : r a' b) : r a' b' := by
  refine ht.of_not ?_ fun h => ha a' haa' b hab b' hab' ha'b hbb' h
  rintro rfl; exact ht.asymm _ _ ha'b hbb'

/-- **(P2).** `b → b'` with transitive in-neighbourhood at `b'`. -/
lemma P2 (ht : IsTournament r) {a a' b b' : V}
    (hb' : TransitiveSet r {u | r u b'}) (haa' : r a a') (hbb' : r b b')
    (hab' : r a b') (ha'b' : r a' b') (ha'b : r a' b) : r a b := by
  refine ht.of_not ?_ fun h => hb' a hab' a' ha'b' b hbb' haa' ha'b h
  rintro rfl; exact ht.asymm _ _ haa' ha'b

/-- **Lemma 3(1), convexity.** If `b₁ → b₂` are out-neighbours of `a` in `B₁`, the whole segment
`[b₁, b₂]` consists of out-neighbours of `a`. -/
theorem lemma3_out_convex (ht : IsTournament r) {B₁ : Set V} {pos : V → ℕ}
    (hB : IsRound r B₁ pos) {a : V}
    (hin : ∀ b ∈ B₁, TransitiveSet r {u | r u b}) (haB : a ∉ B₁) {b₁ b₂ : V} (h1 : b₁ ∈ B₁)
    (h2 : b₂ ∈ B₁) (a1 : r a b₁) (a2 : r a b₂) (h12 : r b₁ b₂) :
    ∀ z ∈ seg pos B₁ b₁ b₂, r a z := by
  rintro z ⟨hz, rfl | rfl | hc⟩
  · exact a1
  · exact a2
  obtain ⟨u1, u2⟩ := hB.round b₁ h1 z hz b₂ h2 h12 hc
  refine ht.of_not (fun e => haB (e ▸ hz)) fun hza => ?_
  exact hin b₂ h2 a a2 b₁ h12 z u2 a1 u1 hza

/-- A nonempty transitive convex subset of a round order is a segment `[s, e]` with `s = e` or
`s → e`. -/
lemma convex_eq_seg [Finite V] (ht : IsTournament r) {S J : Set V} {pos : V → ℕ}
    (h : IsRound r S pos) (hJS : J ⊆ S) (hJ : TransitiveSet r J) (hne : J.Nonempty)
    (hcv : ∀ x ∈ J, ∀ y ∈ J, r x y → ∀ z ∈ seg pos S x y, z ∈ J) :
    ∃ s e, J = seg pos S s e ∧ (s = e ∨ r s e) := by
  obtain ⟨s, hs, hsrc⟩ := exists_source ht hJ hne
  obtain ⟨e, he, hsnk⟩ := exists_sink ht hJ hne
  have hse : s = e ∨ r s e := by
    by_cases c : s = e
    · exact Or.inl c
    · exact Or.inr (hsrc e he (Ne.symm c))
  refine ⟨s, e, Set.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_), hse⟩
  · refine ⟨hJS hz, ?_⟩
    by_cases zs : z = s
    · exact Or.inl zs
    by_cases ze : z = e
    · exact Or.inr (Or.inl ze)
    refine Or.inr (Or.inr ?_)
    have hsz := hsrc z hz zs
    have hze := hsnk z hz ze
    have hsee : r s e := by
      refine hse.resolve_left fun c => ?_
      subst c
      exact ht.asymm _ _ hsz hze
    have n1 : pos z ≠ pos s := fun c => zs (h.inj (hJS hz) (hJS hs) c)
    have n2 : pos z ≠ pos e := fun c => ze (h.inj (hJS hz) (hJS he) c)
    have n3 : pos s ≠ pos e := fun c => ht.ne hsee (h.inj (hJS hs) (hJS he) c)
    by_contra hcon
    have hc : Cyc pos s e z := by unfold Cyc at hcon ⊢; lia
    exact ht.asymm _ _ hze (h.round s (hJS hs) e (hJS he) z (hJS hz) hsz hc).2
  · rcases hse with c | c
    · obtain ⟨_, rfl | rfl | hc⟩ := hz
      · exact hs
      · exact he
      · subst c; unfold Cyc at hc; lia
    · exact hcv s hs e he c z hz

/-- **Lemma 3(1), segment.** `J(a) ∩ B₁` is empty or a segment of the round order of `B₁`. -/
theorem lemma3_out_segment [Finite V] (ht : IsTournament r) {B₁ : Set V} {pos : V → ℕ}
    (hB : IsRound r B₁ pos) {a : V} (ha : TransitiveSet r {u | r a u})
    (hin : ∀ b ∈ B₁, TransitiveSet r {u | r u b}) (haB : a ∉ B₁) :
    {b | b ∈ B₁ ∧ r a b} = ∅ ∨
      ∃ s e, {b | b ∈ B₁ ∧ r a b} = seg pos B₁ s e ∧ (s = e ∨ r s e) := by
  rcases Set.eq_empty_or_nonempty {b | b ∈ B₁ ∧ r a b} with h | h
  · exact Or.inl h
  refine Or.inr (convex_eq_seg ht hB (fun _ hb => hb.1) (ha.mono fun _ hb => hb.2) h ?_)
  intro x hx y hy hxy z hz
  exact ⟨hz.1, lemma3_out_convex ht hB hin haB hx.1 hy.1 hx.2 hy.2 hxy z hz⟩

/-- **Lemma 3(2).** If `J(a) = N⁺(a) ∩ (B₁ ∪ B₂)` meets `B₁`, where `B₂ ⇒ B₁`, then
`J(a) ⊆ B₁`. -/
theorem lemma3_subset [Finite V] (ht : IsTournament r) {B₁ B₂ : Set V} {pos : V → ℕ}
    (hB : IsRound r B₁ pos) (hstr : Strong r B₁) (hdom : Dom r B₂ B₁) {a : V}
    (ha : TransitiveSet r {u | r a u})
    (hin : ∀ b ∈ B₁, TransitiveSet r {u | r u b}) (haB : ∀ b ∈ B₁ ∪ B₂, a ≠ b)
    (hmeet : ∃ b ∈ B₁, r a b) : ∀ b ∈ B₁ ∪ B₂, r a b → b ∈ B₁ := by
  rintro b0 (h0 | h0) a0
  · exact h0
  exfalso
  obtain ⟨b', hb', a'⟩ := hmeet
  have hsub : B₁ ⊆ {b | b ∈ B₁ ∧ r a b} := by
    refine hstr.flip.closed hb' ⟨hb', a'⟩ fun y hy z hz hzy => ⟨hz, ?_⟩
    have h0z := hdom b0 h0 z hz
    have h0y := hdom b0 h0 y hy.1
    -- (M)
    refine ht.of_not (fun e => haB z (Or.inl hz) e.symm) fun hza => ?_
    exact hin y hy.1 a hy.2 b0 h0y z hzy a0 h0z hza
  exact hB.not_transitive ht ⟨b', hb'⟩ (ha.mono fun b hb => (hsub hb).2)

/-- **Lemma 3(3), convexity.** If `a₁ → a₂` are in-neighbours of `b` in `A₁`, the whole segment
`[a₁, a₂]` consists of in-neighbours of `b`. -/
theorem lemma3_in_convex (ht : IsTournament r) {A₁ : Set V} {pos : V → ℕ}
    (hA : IsRound r A₁ pos) (hout : ∀ a ∈ A₁, TransitiveSet r {u | r a u}) {b : V}
    (hbA : b ∉ A₁) {a₁ a₂ : V} (h1 : a₁ ∈ A₁) (h2 : a₂ ∈ A₁) (a1 : r a₁ b) (a2 : r a₂ b)
    (h12 : r a₁ a₂) : ∀ z ∈ seg pos A₁ a₁ a₂, r z b := by
  rintro z ⟨hz, rfl | rfl | hc⟩
  · exact a1
  · exact a2
  obtain ⟨u1, u2⟩ := hA.round a₁ h1 z hz a₂ h2 h12 hc
  refine ht.of_not (fun e => hbA (e ▸ hz)) fun hbz => ?_
  exact hout a₁ h1 b a1 z u1 a₂ h12 hbz u2 a2

/-- **Lemma 3(3), segment.** `I(b) ∩ A₁` is empty or a segment `[s, e]` of the round order of
`A₁` with `s = e` or `s → e`. -/
theorem lemma3_in_segment [Finite V] (ht : IsTournament r) {A₁ : Set V} {pos : V → ℕ}
    (hA : IsRound r A₁ pos) (hout : ∀ a ∈ A₁, TransitiveSet r {u | r a u}) {b : V}
    (hbA : b ∉ A₁) (hin : TransitiveSet r {u | r u b}) :
    {a | a ∈ A₁ ∧ r a b} = ∅ ∨
      ∃ s e, {a | a ∈ A₁ ∧ r a b} = seg pos A₁ s e ∧ (s = e ∨ r s e) := by
  rcases Set.eq_empty_or_nonempty {a | a ∈ A₁ ∧ r a b} with h | h
  · exact Or.inl h
  refine Or.inr (convex_eq_seg ht hA (fun _ ha => ha.1) (hin.mono fun _ ha => ha.2) h ?_)
  intro x hx y hy hxy z hz
  exact ⟨hz.1, lemma3_in_convex ht hA hout hbA hx.1 hy.1 hx.2 hy.2 hxy z hz⟩

/-! ## Section 3: the three classes -/

/-- Three transitive sets covering the vertices give a three-colouring. -/
lemma colorable_three {K₁ K₂ K₃ : Set V} (h1 : TransitiveSet r K₁) (h2 : TransitiveSet r K₂)
    (h3 : TransitiveSet r K₃) (hcov : ∀ v, v ∈ K₁ ∨ v ∈ K₂ ∨ v ∈ K₃) : Colorable r 3 := by
  classical
  refine ⟨fun v => if v ∈ K₁ then 0 else if v ∈ K₂ then 1 else 2, fun i => ?_⟩
  fin_cases i
  · refine h1.mono fun v hv => ?_
    replace hv : (if v ∈ K₁ then (0 : Fin 3) else if v ∈ K₂ then 1 else 2) = 0 := hv
    split_ifs at hv with a b
    · exact a
    all_goals exact absurd hv (by decide)
  · refine h2.mono fun v hv => ?_
    replace hv : (if v ∈ K₁ then (0 : Fin 3) else if v ∈ K₂ then 1 else 2) = 1 := hv
    split_ifs at hv with a b
    · exact absurd hv (by decide)
    · exact b
    · exact absurd hv (by decide)
  · refine h3.mono fun v hv => ?_
    replace hv : (if v ∈ K₁ then (0 : Fin 3) else if v ∈ K₂ then 1 else 2) = 2 := hv
    split_ifs at hv with a b
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact ((hcov v).resolve_left a).resolve_left b

/-- The construction of Section 3, once both sides have been decomposed. -/
lemma three_classes [Finite V] (ht : IsTournament r) {A₁ A₂ B₁ B₂ : Set V}
    (hcov : ∀ v, v ∈ A₁ ∨ v ∈ A₂ ∨ v ∈ B₁ ∨ v ∈ B₂)
    (hAB : ∀ v, v ∈ A₁ → v ∈ B₁ ∨ v ∈ B₂ → False)
    (hAout : ∀ a ∈ A₁, TransitiveSet r {u | r a u})
    (hBin : ∀ b ∈ B₁, TransitiveSet r {u | r u b})
    (hA2 : TransitiveSet r A₂) (hB2 : TransitiveSet r B₂)
    (hAd : Dom r A₁ A₂) (hBd : Dom r B₂ B₁)
    (hAs : Strong r A₁) (hBs : Strong r B₁) (hA3 : 3 ≤ A₁.ncard) (hB3 : 3 ≤ B₁.ncard)
    (hAin : ∀ a ∈ A₁, TransitiveSet r {u | u ∈ A₁ ∧ r u a})
    (hBout : ∀ b ∈ B₁, TransitiveSet r {u | u ∈ B₁ ∧ r b u}) : Colorable r 3 := by
  have hBin' : ∀ b ∈ B₁, TransitiveSet r {u | u ∈ B₁ ∧ r u b} := fun b hb =>
    (hBin b hb).mono fun u hu => hu.2
  have hAout' : ∀ a ∈ A₁, TransitiveSet r {u | u ∈ A₁ ∧ r a u} := fun a ha =>
    (hAout a ha).mono fun u hu => hu.2
  obtain ⟨b0, hb0⟩ : B₁.Nonempty := Set.nonempty_of_ncard_ne_zero (by lia)
  obtain ⟨a0, ha0⟩ : A₁.Nonempty := Set.nonempty_of_ncard_ne_zero (by lia)
  obtain ⟨posB₀, hR₀, -⟩ := lemma2 ht B₁ hBs hB3 hBout hBin' b0 hb0
  -- choose a free pair `d, c` if there is one, and any consecutive pair otherwise
  obtain ⟨d, c, hdc, hfree⟩ : ∃ d c, Succ r B₁ d c ∧
      ((∃ a ∈ A₁, r a d ∧ r a c) →
        ∀ d' c', Succ r B₁ d' c' → ∃ a ∈ A₁, r a d' ∧ r a c') := by
    by_cases h : ∃ d c, Succ r B₁ d c ∧ ¬ ∃ a ∈ A₁, r a d ∧ r a c
    · obtain ⟨d, c, h1, h2⟩ := h
      exact ⟨d, c, h1, fun h => absurd h h2⟩
    · push Not at h
      obtain ⟨d, hd⟩ := hR₀.exists_pred ht hb0 (hBin' b0 hb0)
      exact ⟨d, b0, hd, fun _ d' c' h' => h d' c' h'⟩
  have hdB : d ∈ B₁ := hdc.1
  have hcB : c ∈ B₁ := hdc.2.1
  have hdcr : r d c := hdc.2.2.1
  -- the round order of `B₁` starting at `c`
  obtain ⟨pB, hRB, hpc⟩ := lemma2 ht B₁ hBs hB3 hBout hBin' c hcB
  set G : Set V := {b | b ∈ B₁ ∧ r b c} with hG
  set G' : Set V := {b | b ∈ B₁ ∧ (b = c ∨ r c b)} with hG'
  have GG' : ∀ b ∈ B₁, b ∈ G ∨ b ∈ G' := by
    intro b hb
    by_cases e : b = c
    · exact Or.inr ⟨hb, Or.inl e⟩
    rcases ht.total b c e with h | h
    · exact Or.inl ⟨hb, h⟩
    · exact Or.inr ⟨hb, Or.inr h⟩
  have tG : TransitiveSet r G := (hBin c hcB).mono fun u hu => hu.2
  have tG' : TransitiveSet r G' := by
    have h : TransitiveSet r ({c} ∪ {b | b ∈ B₁ ∧ r c b}) := by
      refine transitive_union ht ?_ (hBout c hcB) ?_
      · intro a ha b hb c' _ h1 _ _
        rw [Set.mem_singleton_iff] at ha hb
        rw [ha, hb] at h1
        exact ht.irrefl c h1
      · intro a ha b hb
        rw [Set.mem_singleton_iff] at ha
        exact ha ▸ hb.2
    refine h.mono ?_
    rintro b ⟨hb, rfl | h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, h⟩
  -- in the order starting at `c`, `G'` comes first and `G` last
  have G'G : ∀ u ∈ G', ∀ v ∈ G, pB u < pB v := by
    intro u hu v hv
    have hvc : v ≠ c := ht.ne hv.2
    have hcv := hpc v hv.1 hvc
    by_cases e : u = c
    · rw [e]; exact hcv
    have hcu : r c u := hu.2.resolve_left e
    have huv : u ≠ v := by
      rintro rfl; exact ht.asymm _ _ hcu hv.2
    have npos : pB u ≠ pB v := fun x => huv (hRB.inj hu.1 hv.1 x)
    have hcu' := hpc u hu.1 e
    by_contra hcon
    have : Cyc pB c v u := by unfold Cyc; lia
    exact ht.asymm _ _ hv.2 (hRB.round c hcB v hv.1 u hu.1 hcu this).1
  have posc : ∀ u ∈ B₁, pB c ≤ pB u := by
    intro u hu
    by_cases e : u = c
    · rw [e]
    · exact (hpc u hu e).le
  have hdG : d ∈ G := ⟨hdB, hdcr⟩
  have hcG' : c ∈ G' := ⟨hcB, Or.inl rfl⟩
  have fwdG : ∀ u ∈ G, ∀ v ∈ G, pB u < pB v → r u v := by
    intro u hu v hv huv
    have hcu := hpc u hu.1 (ht.ne hu.2)
    have : Cyc pB u v c := by unfold Cyc; lia
    exact (hRB.round u hu.1 v hv.1 c hcB hu.2 this).1
  have fwdG' : ∀ u ∈ G', ∀ v ∈ G', pB u < pB v → r u v := by
    intro u hu v hv huv
    have hvc : v ≠ c := by
      rintro rfl; have := posc u hu.1; lia
    have hcv : r c v := hv.2.resolve_left hvc
    by_cases e : u = c
    · rw [e]; exact hcv
    have : Cyc pB c u v := by
      have := hpc u hu.1 e; unfold Cyc; lia
    exact (hRB.round c hcB u hu.1 v hv.1 hcv this).2
  have arcG : ∀ u ∈ G, ∀ v ∈ G, r u v → pB u < pB v := by
    intro u hu v hv huv
    by_contra hcon
    have n : pB u ≠ pB v := fun e => ht.ne huv (hRB.inj hu.1 hv.1 e)
    exact ht.asymm _ _ huv (fwdG v hv u hu (by lia))
  have arcG' : ∀ u ∈ G', ∀ v ∈ G', r u v → pB u < pB v := by
    intro u hu v hv huv
    by_contra hcon
    have n : pB u ≠ pB v := fun e => ht.ne huv (hRB.inj hu.1 hv.1 e)
    exact ht.asymm _ _ huv (fwdG' v hv u hu (by lia))
  have dmax : ∀ b ∈ G, pB b ≤ pB d := by
    intro b hb
    by_contra hcon
    have hdb : r d b := fwdG d hdG b hb (by lia)
    exact ht.asymm _ _ hb.2 (hdc.2.2.2 b hb.1 hdb (ht.ne hb.2))
  -- `g` is the first vertex of `G`
  obtain ⟨g, hgG, hgsrc⟩ : ∃ g ∈ G, ∀ t ∈ G, t ≠ g → r g t := by
    refine exists_source ht tG ?_
    obtain ⟨w, hw, hwc⟩ := hRB.inn c hcB
    exact ⟨w, hw, hwc⟩
  have hgB : g ∈ B₁ := hgG.1
  have gmin : ∀ b ∈ G, pB g ≤ pB b := by
    intro b hb
    by_cases e : b = g
    · rw [e]
    · exact (arcG g hgG b hb (hgsrc b hb e)).le
  -- `x` is the sink of `I(g) ∩ A₁` if that set is nonempty
  obtain ⟨x, hxA, hxsink⟩ : ∃ x ∈ A₁, ∀ a ∈ A₁, r a g → r x g ∧ (a ≠ x → r a x) := by
    rcases Set.eq_empty_or_nonempty {a | a ∈ A₁ ∧ r a g} with h | h
    · refine ⟨a0, ha0, fun a ha hag => ?_⟩
      have : a ∈ {a | a ∈ A₁ ∧ r a g} := ⟨ha, hag⟩
      rw [h] at this
      exact this.elim
    · obtain ⟨x, hx, hs⟩ := exists_sink ht ((hBin g hgB).mono
        (S := {a | a ∈ A₁ ∧ r a g}) fun u hu => hu.2) h
      exact ⟨x, hx.1, fun a ha hag => ⟨hx.2, fun e => hs a ⟨ha, hag⟩ e⟩⟩
  obtain ⟨pA, hRA, hpx⟩ := lemma2 ht A₁ hAs hA3 hAout' hAin x hxA
  set H : Set V := {x} ∪ {a | a ∈ A₁ ∧ r x a} with hH
  have HA : ∀ a ∈ H, a ∈ A₁ := by
    rintro a (h | h)
    · rw [Set.mem_singleton_iff] at h; exact h ▸ hxA
    · exact h.1
  have Hx : ∀ a ∈ H, a ≠ x → r x a := by
    rintro a (h | h) e
    · exact absurd h e
    · exact h.2
  have tH : TransitiveSet r H := by
    refine transitive_union ht ?_ (hAout' x hxA) ?_
    · intro a ha b hb c' _ h1 _ _
      rw [Set.mem_singleton_iff] at ha hb
      rw [ha, hb] at h1
      exact ht.irrefl x h1
    · intro a ha b hb
      rw [Set.mem_singleton_iff] at ha
      exact ha ▸ hb.2
  have one : ∀ a ∈ H, a ≠ x → ¬ r a g := fun a ha e hag =>
    ht.asymm _ _ (Hx a ha e) ((hxsink a (HA a ha) hag).2 e)
  set X' : Set V := {a | a ∈ H ∧ ((∀ z ∈ G', ¬ r a z) ∨ (r a g ∧ ¬ r a c))} with hX'
  set X : Set V := {a | a ∈ H ∧ ¬ ((∀ z ∈ G', ¬ r a z) ∨ (r a g ∧ ¬ r a c))} with hXdef
  have ABne : ∀ a ∈ A₁, ∀ b, b ∈ B₁ ∨ b ∈ B₂ → a ≠ b := fun a ha b hb e => hAB a ha (e ▸ hb)
  have conv : ∀ a ∈ A₁, ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₁, r a b₁ → r a b₂ → r b₁ b₂ →
      ∀ z ∈ seg pB B₁ b₁ b₂, r a z := fun a ha b₁ h1 b₂ h2 a1 a2 h12 =>
    lemma3_out_convex ht hRB hBin (fun h => hAB a ha (Or.inl h)) h1 h2 a1 a2 h12
  -- the class `K₃`
  have tK3 : TransitiveSet r (X' ∪ G') := by
    by_cases hno : ∀ a ∈ X', ∀ b ∈ G', ¬ r a b
    · rw [Set.union_comm]
      refine transitive_union ht tG' (tH.mono fun a ha => ha.1) fun b hb a ha => ?_
      exact ht.of_not (ABne a (HA a ha.1) b (Or.inl hb.1)) (hno a ha b hb)
    push Not at hno
    obtain ⟨a1, ha1, b1, hb1, h1⟩ := hno
    have onlyx : ∀ a ∈ X', ∀ b ∈ G', r a b → a = x := by
      intro a ha b hb hab
      by_contra e
      rcases ha.2 with h | h
      · exact h b hb hab
      · exact one a ha.1 e h.1
    have e1 := onlyx a1 ha1 b1 hb1 h1
    have hxg : r x g ∧ ¬ r x c := by
      rcases ha1.2 with h | h
      · exact absurd h1 (h b1 hb1)
      · exact e1 ▸ h
    have two : ∀ a ∈ X', ∀ a' ∈ X', ∀ b ∈ G', r a a' → r a' b → r b a → False := by
      intro a ha a' ha' b hb h1 h2 h3
      have e := onlyx a' ha' b hb h2
      rw [e] at h1
      have hax : a ≠ x := ht.ne h1
      exact ht.asymm _ _ h1 (Hx a ha.1 hax)
    have three : ∀ a ∈ X', ∀ b ∈ G', ∀ b' ∈ G', r a b → r b b' → r b' a → False := by
      intro a ha b hb b' hb' h1 h2 h3
      have e := onlyx a ha b hb h1
      have hxb' : r x b := e ▸ h1
      have hb'x : r b' x := e ▸ h3
      clear h1 h3
      have hbg : pB b < pB g := G'G b hb g hgG
      have hbc : b ≠ c := fun e => hxg.2 (e ▸ hxb')
      have hcb : pB c < pB b := hpc b hb.1 hbc
      rcases ht.total g b (by rintro rfl; lia) with h | h
      · exact hxg.2 (conv x hxA g hgB b hb.1 hxg.1 hxb' h c
          ⟨hcB, Or.inr (Or.inr (by unfold Cyc; lia))⟩)
      · have hbb' := arcG' b hb b' hb' h2
        have hb'g := G'G b' hb' g hgG
        exact ht.asymm _ _ hb'x (conv x hxA b hb.1 g hgB hxb' hxg.1 h b'
          ⟨hb'.1, Or.inr (Or.inr (Or.inl ⟨hbb', hb'g⟩))⟩)
    intro p hp q hq s hs h1 h2 h3
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hs with hs | hs
    · exact tH p hp.1 q hq.1 s hs.1 h1 h2 h3
    · exact two p hp q hq s hs h1 h2 h3
    · exact two s hs p hp q hq h3 h1 h2
    · exact three p hp q hq s hs h1 h2 h3
    · exact two q hq s hs p hp h2 h3 h1
    · exact three q hq s hs p hp h2 h3 h1
    · exact three s hs p hp q hq h3 h1 h2
    · exact tG' p hp q hq s hs h1 h2 h3
  -- the class `K₂`
  have Xmem : ∀ a ∈ X, a ∈ H ∧ (∃ z ∈ G', r a z) ∧ (r a g → r a c) := by
    intro a ha
    obtain ⟨h1, h2⟩ := ha
    rw [not_or] at h2
    refine ⟨h1, ?_, fun h => ?_⟩
    · by_contra hcon
      exact h2.1 fun z hz haz => hcon ⟨z, hz, haz⟩
    · by_contra hc
      exact h2.2 ⟨h, hc⟩
  have two' : ∀ a ∈ X, ∀ b ∈ G, r a b → r a c ∧ r a d ∧ ∀ z ∈ seg pB B₁ b d, r a z := by
    intro a ha b hb hab
    obtain ⟨haH, ⟨z, hz, haz⟩, hgc⟩ := Xmem a ha
    have haA := HA a haH
    have hzb : pB z < pB b := G'G z hz b hb
    have hbd : pB b ≤ pB d := dmax b hb
    have hcz : pB c ≤ pB z := posc z hz.1
    have key : r a c ∧ r a d := by
      rcases ht.total b z (by rintro rfl; lia) with h | h
      · have hw := conv a haA b hb.1 z hz.1 hab haz h
        refine ⟨hw c ⟨hcB, ?_⟩, hw d ⟨hdB, ?_⟩⟩
        · by_cases e : c = z
          · exact Or.inr (Or.inl e)
          have : pB c ≠ pB z := fun x => e (hRB.inj hcB hz.1 x)
          exact Or.inr (Or.inr (by unfold Cyc; lia))
        · by_cases e : d = b
          · exact Or.inl e
          have : pB d ≠ pB b := fun x => e (hRB.inj hdB hb.1 x)
          exact Or.inr (Or.inr (by unfold Cyc; lia))
      · have hw := conv a haA z hz.1 b hb.1 haz hab h
        have hag : r a g := by
          refine hw g ⟨hgB, ?_⟩
          by_cases e : g = b
          · exact Or.inr (Or.inl e)
          have : pB g ≠ pB b := fun x => e (hRB.inj hgB hb.1 x)
          have := gmin b hb
          have := G'G z hz g hgG
          exact Or.inr (Or.inr (by unfold Cyc; lia))
        have hac := hgc hag
        refine ⟨hac, ?_⟩
        refine conv a haA g hgB c hcB hag hac hgG.2 d ⟨hdB, ?_⟩
        by_cases e : d = g
        · exact Or.inl e
        have : pB d ≠ pB g := fun x => e (hRB.inj hdB hgB x)
        have := gmin d hdG
        have := G'G c hcG' g hgG
        exact Or.inr (Or.inr (by unfold Cyc; lia))
    refine ⟨key.1, key.2, fun w hw => ?_⟩
    have hbc := conv a haA b hb.1 c hcB hab key.1 hb.2
    obtain ⟨hwB, rfl | rfl | h⟩ := hw
    · exact hab
    · exact key.2
    · refine hbc w ⟨hwB, Or.inr (Or.inr ?_)⟩
      have := G'G c hcG' b hb
      unfold Cyc at h ⊢; lia
  have tXG : TransitiveSet r (X ∪ G) := by
    have three : ∀ a ∈ X, ∀ b ∈ G, ∀ b' ∈ G, r a b → r b b' → r b' a → False := by
      intro a ha b hb b' hb' h1 h2 h3
      have hbb' := arcG b hb b' hb' h2
      have hb'd := dmax b' hb'
      refine ht.asymm _ _ h3 ((two' a ha b hb h1).2.2 b' ⟨hb'.1, ?_⟩)
      by_cases e : b' = d
      · exact Or.inr (Or.inl e)
      have : pB b' ≠ pB d := fun x => e (hRB.inj hb'.1 hdB x)
      exact Or.inr (Or.inr (Or.inl ⟨hbb', by lia⟩))
    have two : ∀ a ∈ X, ∀ a' ∈ X, ∀ b ∈ G, r a a' → r a' b → r b a → False := by
      intro a ha a' ha' b hb haa' ha'b hba
      have haH := (Xmem a ha).1
      have ha'H := (Xmem a' ha').1
      have haA := HA a haH
      have ha'A := HA a' ha'H
      obtain ⟨ha'c, ha'd, -⟩ := two' a' ha' b hb ha'b
      have hall := hfree ⟨a', ha'A, ha'd, ha'c⟩
      -- the position of `a`
      have nac : ¬ r a c := fun hac =>
        ht.asymm _ _ hba (P2 ht (hBin c hcB) haa' hb.2 hac ha'c ha'b)
      have naG : ∀ y ∈ G, ¬ r a y := fun y hy hay => nac (two' a ha y hy hay).1
      obtain ⟨h, hhG', hhmax⟩ := Set.exists_max_image G' pB (Set.toFinite _) ⟨c, hcG'⟩
      have hhg : pB h < pB g := G'G h hhG' g hgG
      have hsucc : Succ r B₁ h g := by
        refine hRB.succ ht hhG'.1 hgB (by rintro rfl; lia) fun z hz hc => ?_
        rcases GG' z hz with hzG | hzG'
        · have := gmin z hzG
          unfold Cyc at hc; lia
        · have := hhmax z hzG'
          unfold Cyc at hc; lia
      obtain ⟨a1, ha1, -, ha1g⟩ := hall h g hsucc
      have hxg : r x g := (hxsink a1 ha1 ha1g).1
      have hax : a ≠ x := fun e => naG g hgG (e ▸ hxg)
      have hxa : r x a := Hx a haH hax
      have ha'x : a' ≠ x := by
        intro e; rw [e] at haa'; exact ht.asymm _ _ hxa haa'
      have hxa' : r x a' := Hx a' ha'H ha'x
      have pxa : pA x < pA a := hpx a haA hax
      have pxa' : pA x < pA a' := hpx a' ha'A ha'x
      have paa' : pA a < pA a' := by
        by_contra hcon
        have n : pA a ≠ pA a' := fun e => ht.ne haa' (hRA.inj haA ha'A e)
        have : Cyc pA x a' a := by unfold Cyc; lia
        exact ht.asymm _ _ haa' (hRA.round x hxA a' ha'A a haA hxa this).2
      -- walking along `G'`
      have convA : ∀ w ∈ B₁, ∀ s ∈ A₁, ∀ t ∈ A₁, r s w → r t w → r s t →
          ∀ z ∈ seg pA A₁ s t, r z w := fun w hw s hs t ht' h1 h2 h12 =>
        lemma3_in_convex ht hRA hAout (fun h => hAB w h (Or.inl hw)) hs ht' h1 h2 h12
      have nxc : ¬ r x c := fun hxc => nac (convA c hcB x hxA a' ha'A hxc ha'c hxa' a
        ⟨haA, Or.inr (Or.inr (Or.inl ⟨pxa, paa'⟩))⟩)
      have avoid : ∀ w ∈ B₁, ¬ r x w → ¬ r a w → ∀ s ∈ A₁, r s w → ∀ t ∈ A₁, r t w →
          pA a < pA s → pA a < pA t := by
        intro w hw nx na s hs hsw t ht' htw has
        by_contra hcon
        have hta : t ≠ a := fun e => na (e ▸ htw)
        have htx : t ≠ x := fun e => nx (e ▸ htw)
        have n : pA t ≠ pA a := fun e => hta (hRA.inj ht' haA e)
        have pxt := hpx t ht' htx
        rcases ht.total t s (by rintro rfl; lia) with h | h
        · exact na (convA w hw t ht' s hs htw hsw h a
            ⟨haA, Or.inr (Or.inr (Or.inl ⟨by lia, has⟩))⟩)
        · exact nx (convA w hw s hs t ht' hsw htw h x
            ⟨hxA, Or.inr (Or.inr (Or.inr (Or.inl ⟨pxt, by lia⟩)))⟩)
      obtain ⟨y0, hy0, hay0⟩ := (Xmem a ha).2.1
      obtain ⟨z, ⟨hzG', hzM⟩, hzmin⟩ := Set.exists_min_image
        {z | z ∈ G' ∧ (r x z ∨ r a z)} pB (Set.toFinite _) ⟨y0, hy0, Or.inr hay0⟩
      have notM : ∀ w ∈ G', pB w < pB z → ¬ r x w ∧ ¬ r a w := by
        intro w hw hwz
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := hzmin w ⟨hw, Or.inl h⟩; lia
        · have := hzmin w ⟨hw, Or.inr h⟩; lia
      have pred : ∀ w ∈ G', w ≠ c → ∃ v ∈ G', pB v < pB w ∧ Succ r B₁ v w := by
        intro w hw hwc
        have hcw := hpc w hw.1 hwc
        obtain ⟨v, ⟨hvG', hvw⟩, hvmax⟩ := Set.exists_max_image
          {v | v ∈ G' ∧ pB v < pB w} pB (Set.toFinite _) ⟨c, hcG', hcw⟩
        refine ⟨v, hvG', hvw, hRB.succ ht hvG'.1 hw.1 (by rintro rfl; lia) fun u hu hc => ?_⟩
        have hbtw : pB v < pB u ∧ pB u < pB w := by unfold Cyc at hc; lia
        rcases GG' u hu with huG | huG'
        · have := G'G w hw u huG; lia
        · have := hvmax u ⟨huG', hbtw.2⟩; lia
      have walk : ∀ n, ∀ w ∈ G', pB w = n → pB w < pB z → ∀ t ∈ A₁, r t w → pA a < pA t := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro w hw hn hwz t ht' htw
          obtain ⟨nx, na⟩ := notM w hw hwz
          by_cases hwc : w = c
          · subst w
            exact avoid c hcB nx na a' ha'A ha'c t ht' htw paa'
          obtain ⟨v, hvG', hvw, hsv⟩ := pred w hw hwc
          obtain ⟨s, hs, hsv', hsw⟩ := hall v w hsv
          have has := ih (pB v) (hn ▸ hvw) v hvG' rfl (hvw.trans hwz) s hs hsv'
          exact avoid w hw.1 nx na s hs hsw t ht' htw has
      have hzc : z ≠ c := by
        rintro rfl
        rcases hzM with h | h
        exacts [nxc h, nac h]
      obtain ⟨v, hvG', hvz, hsv⟩ := pred z hzG' hzc
      obtain ⟨t, ht', htv, htz⟩ := hall v z hsv
      have hat := walk (pB v) v hvG' rfl hvz t ht' htv
      obtain ⟨s, ⟨hsA, hsz⟩, hssrc⟩ := exists_source ht
        ((hBin z hzG'.1).mono (S := {s | s ∈ A₁ ∧ r s z}) fun u hu => hu.2) ⟨t, ht', htz⟩
      have hsv' : r s v := by
        by_cases e : t = s
        · exact e ▸ htv
        exact P2 ht (hBin z hzG'.1) (hssrc t ⟨ht', htz⟩ e) hsv.2.2.1 hsz htz htv
      have has := walk (pB v) v hvG' rfl hvz s hsA hsv'
      have hxz : r x z := by
        refine hzM.elim id fun haz => ?_
        have hsa : r s a := hssrc a ⟨haA, haz⟩ (by rintro rfl; lia)
        exact convA z hzG'.1 s hsA a haA hsz haz hsa x
          ⟨hxA, Or.inr (Or.inr (Or.inr (Or.inl ⟨pxa, has⟩)))⟩
      -- the contradiction
      have hzg : pB z < pB g := G'G z hzG' g hgG
      have hcz : pB c < pB z := hpc z hzG'.1 hzc
      rcases ht.total g z (by rintro rfl; lia) with hgz | hzg'
      · exact nxc (conv x hxA g hgB z hzG'.1 hxg hxz hgz c
          ⟨hcB, Or.inr (Or.inr (by unfold Cyc; lia))⟩)
      have hzy : pB z ≤ pB y0 := hzmin y0 ⟨hy0, Or.inr hay0⟩
      have hyg : pB y0 < pB g := G'G y0 hy0 g hgG
      have hy : y0 = z ∨ Cyc pB z y0 g := by
        by_cases e : y0 = z
        · exact Or.inl e
        have : pB y0 ≠ pB z := fun x => e (hRB.inj hy0.1 hzG'.1 x)
        exact Or.inr (Or.inl ⟨by lia, hyg⟩)
      have hxy : r x y0 := conv x hxA z hzG'.1 g hgB hxz hxg hzg' y0
        ⟨hy0.1, hy.imp id Or.inr⟩
      have hyg' : r y0 g := by
        rcases hy with e | hc
        · exact e ▸ hzg'
        · exact (hRB.round z hzG'.1 y0 hy0.1 g hgB hzg' hc).2
      exact naG g hgG (P1 ht (hAout x hxA) hxa hyg' hxy hxg hay0)
    intro p hp q hq s hs h1 h2 h3
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hs with hs | hs
    · exact tH p (Xmem p hp).1 q (Xmem q hq).1 s (Xmem s hs).1 h1 h2 h3
    · exact two p hp q hq s hs h1 h2 h3
    · exact two s hs p hp q hq h3 h1 h2
    · exact three p hp q hq s hs h1 h2 h3
    · exact two q hq s hs p hp h2 h3 h1
    · exact three q hq s hs p hp h2 h3 h1
    · exact three s hs p hp q hq h3 h1 h2
    · exact tG p hp q hq s hs h1 h2 h3
  have tK2 : TransitiveSet r (B₂ ∪ (X ∪ G)) := by
    refine transitive_union ht hB2 tXG fun b hb v hv => ?_
    rcases hv with hv | hv
    · obtain ⟨haH, ⟨z, hz, haz⟩, -⟩ := Xmem v hv
      have haA := HA v haH
      refine ht.of_not (ABne v haA b (Or.inr hb)) fun hvb => ?_
      have := lemma3_subset ht hRB hBs hBd (hAout v haA) hBin
        (fun u hu => ABne v haA u hu) ⟨z, hz.1, haz⟩ b (Or.inr hb) hvb
      exact ht.irrefl b (hBd b hb b this)
    · exact hBd b hb v hv.1
  -- the class `K₁`
  have tK1 : TransitiveSet r ({a | a ∈ A₁ ∧ r a x} ∪ A₂) :=
    transitive_union ht (hAin x hxA) hA2 fun a ha b hb => hAd a ha.1 b hb
  refine colorable_three tK1 tK2 tK3 fun v => ?_
  rcases hcov v with hv | hv | hv | hv
  · have hH' : v ∈ H → v ∈ B₂ ∪ (X ∪ G) ∨ v ∈ X' ∪ G' := by
      intro h
      by_cases c' : (∀ z ∈ G', ¬ r v z) ∨ (r v g ∧ ¬ r v c)
      · exact Or.inr (Or.inl ⟨h, c'⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨h, c'⟩))
    by_cases e : v = x
    · exact Or.inr (hH' (Or.inl e))
    rcases ht.total x v (Ne.symm e) with h | h
    · exact Or.inr (hH' (Or.inr ⟨hv, h⟩))
    · exact Or.inl (Or.inl ⟨hv, h⟩)
  · exact Or.inl (Or.inr hv)
  · rcases GG' v hv with h | h
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl (Or.inl hv))

/-! ## The theorem -/

/-- **Theorem, equivalent form.** If every vertex of a finite tournament has a transitive
out-neighbourhood or a transitive in-neighbourhood, then the vertices split into three
transitive sets. -/
theorem three_colorable [Finite V] (ht : IsTournament r)
    (h : ∀ v, TransitiveSet r {u | r v u} ∨ TransitiveSet r {u | r u v}) : Colorable r 3 := by
  set A : Set V := {v | TransitiveSet r {u | r v u}} with hA
  set B : Set V := Aᶜ with hB
  have ht' := ht.flip
  have hBin : ∀ b ∈ B, TransitiveSet r {u | r u b} := fun b hb => (h b).resolve_left hb
  have hAv : ∀ v ∈ A, TransitiveSet r {u | u ∈ A ∧ r v u} := fun v hv =>
    hv.mono fun u hu => hu.2
  have hBv : ∀ v ∈ B, TransitiveSet (fun a b => r b a) {u | u ∈ B ∧ r u v} := fun v hv =>
    ((hBin v hv).mono fun u hu => hu.2).flip
  have cov : ∀ v, v ∈ A ∨ v ∈ B := fun v => em (v ∈ A)
  by_cases hAt : TransitiveSet r A
  · by_cases hBt : TransitiveSet r B
    · exact colorable_three hAt hBt hBt fun v => (cov v).imp id Or.inl
    obtain ⟨D₁, D₂, hU, -, hdom, hD2, -, h3, hin⟩ := lemma1 ht' B (fun c => hBt c.flip) hBv
    obtain ⟨x, hx⟩ : D₁.Nonempty := Set.nonempty_of_ncard_ne_zero (by lia)
    have hxB : x ∈ B := hU ▸ Or.inl hx
    have hout : TransitiveSet (fun a b => r b a) {u | u ∈ D₁ ∪ D₂ ∧ r u x} := hU ▸ hBv x hxB
    obtain ⟨h1, h2, h12⟩ := lemma1_two_classes ht' hdom hD2 hx hout (hin x hx)
    refine colorable_three hAt h1.flip h2.flip fun v => (cov v).imp id fun hv => ?_
    rw [← hU, ← h12] at hv
    exact hv
  by_cases hBt : TransitiveSet r B
  · obtain ⟨D₁, D₂, hU, -, hdom, hD2, -, h3, hin⟩ := lemma1 ht A hAt hAv
    obtain ⟨x, hx⟩ : D₁.Nonempty := Set.nonempty_of_ncard_ne_zero (by lia)
    have hxA : x ∈ A := hU ▸ Or.inl hx
    have hout : TransitiveSet r {u | u ∈ D₁ ∪ D₂ ∧ r x u} := hU ▸ hAv x hxA
    obtain ⟨h1, h2, h12⟩ := lemma1_two_classes ht hdom hD2 hx hout (hin x hx)
    refine colorable_three hBt h1 h2 fun v => ?_
    rcases cov v with hv | hv
    · rw [← hU, ← h12] at hv
      exact Or.inr hv
    · exact Or.inl hv
  obtain ⟨A₁, A₂, hUA, -, hdomA, hA2, hsA, h3A, hinA⟩ := lemma1 ht A hAt hAv
  obtain ⟨B₁, B₂, hUB, -, hdomB, hB2, hsB, h3B, houtB⟩ := lemma1 ht' B (fun c => hBt c.flip) hBv
  have A1A : A₁ ⊆ A := hUA ▸ Set.subset_union_left
  have B1B : B₁ ⊆ B := hUB ▸ Set.subset_union_left
  refine three_classes ht (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) (fun v => ?_)
    (fun v h1 h2 => ?_) (fun a ha => A1A ha) (fun b hb => hBin b (B1B hb)) hA2 hB2.flip hdomA
    (fun x hx y hy => hdomB y hy x hx) hsA hsB.flip h3A h3B hinA
    (fun b hb => (houtB b hb).flip)
  · rcases cov v with hv | hv
    · rw [← hUA] at hv
      exact hv.elim Or.inl fun h => Or.inr (Or.inl h)
    · rw [← hUB] at hv
      exact Or.inr (Or.inr hv)
  · exact (hUB ▸ h2 : v ∈ B) (A1A h1)

/-- **Theorem.** If `χ(T) ≥ 4` (no partition into three transitive sets), then some vertex has a
cyclic triangle among its out-neighbours and a cyclic triangle among its in-neighbours. -/
theorem exists_vertex_of_not_colorable [Finite V] (ht : IsTournament r)
    (h : ¬ Colorable r 3) :
    ∃ v, HasCyclicTriangle r {u | r v u} ∧ HasCyclicTriangle r {u | r u v} := by
  by_contra hcon
  refine h (three_colorable ht fun v => ?_)
  by_contra hv
  rw [not_or, ← not_hasCyclicTriangle_iff, ← not_hasCyclicTriangle_iff, not_not,
    not_not] at hv
  exact hcon ⟨v, hv⟩

/-- Every finite tournament can be coloured with one colour per vertex, so the infimum defining
`χ` is attained. -/
lemma colorable_chi [Finite V] (ht : IsTournament r) : Colorable r (chi r) := by
  refine Nat.sInf_mem (s := {k | Colorable r k}) ?_
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  refine ⟨n, e, fun i a ha b hb c _ h1 _ _ => ?_⟩
  have : a = b := e.injective (ha.trans hb.symm)
  exact ht.irrefl a (this ▸ h1)

lemma Colorable.mono {k l : ℕ} (h : Colorable r k) (hkl : k ≤ l) : Colorable r l := by
  obtain ⟨col, hc⟩ := h
  refine ⟨fun v => Fin.castLE hkl (col v), fun i a ha b hb c hc' h1 h2 h3 => ?_⟩
  have e : ∀ v, Fin.castLE hkl (col v) = i → col v = col a := fun v hv =>
    Fin.castLE_injective hkl (hv.trans ha.symm)
  exact hc (col a) a rfl b (e b hb) c (e c hc') h1 h2 h3

lemma four_le_chi_iff [Finite V] (ht : IsTournament r) : 4 ≤ chi r ↔ ¬ Colorable r 3 := by
  constructor
  · intro h h3
    have : chi r ≤ 3 := Nat.sInf_le h3
    lia
  · intro h
    by_contra hcon
    exact h ((colorable_chi ht).mono (by lia))

/-- **Theorem** (Problem 24 of the 2024 Barbados Graph Theory Workshop). A finite tournament with
dichromatic number at least four has a vertex whose out-neighbours contain a cyclic triangle and
whose in-neighbours contain a cyclic triangle. -/
theorem exists_vertex_both_sides [Finite V] (ht : IsTournament r) (h : 4 ≤ chi r) :
    ∃ v, HasCyclicTriangle r {u | r v u} ∧ HasCyclicTriangle r {u | r u v} :=
  exists_vertex_of_not_colorable ht ((four_le_chi_iff ht).1 h)

/-! ## Section 4: three is not enough -/

/-- The out-neighbours in the eight-vertex example. -/
def exampleOut : Fin 8 → List (Fin 8) :=
  ![[1, 3, 4, 5, 7], [2, 4, 5], [0, 6], [1, 2, 5, 6, 7], [2, 3, 6], [2, 4, 7], [0, 1, 5, 7],
    [1, 2, 4]]

/-- The eight-vertex tournament of Section 4. -/
def exampleArc (u v : Fin 8) : Prop := v ∈ exampleOut u

instance : DecidableRel exampleArc := fun u v =>
  inferInstanceAs (Decidable (v ∈ exampleOut u))

theorem example_isTournament : IsTournament exampleArc := by
  constructor <;> decide

set_option synthInstance.maxSize 1000 in
/-- Every vertex of the example has a transitive out-neighbourhood or a transitive
in-neighbourhood. -/
theorem example_one_side (v : Fin 8) :
    TransitiveSet exampleArc {u | exampleArc v u} ∨
      TransitiveSet exampleArc {u | exampleArc u v} := by
  have h : ∀ v : Fin 8,
      (∀ a b c, exampleArc v a → exampleArc v b → exampleArc v c → exampleArc a b →
        exampleArc b c → ¬ exampleArc c a) ∨
      (∀ a b c, exampleArc a v → exampleArc b v → exampleArc c v → exampleArc a b →
        exampleArc b c → ¬ exampleArc c a) := by decide +kernel
  refine (h v).imp (fun h a ha b hb c hc => ?_) (fun h a ha b hb c hc => ?_)
  · exact h a b c ha hb hc
  · exact h a b c ha hb hc

/-- The example has no partition into two transitive sets. -/
theorem example_not_two_colorable : ¬ Colorable exampleArc 2 := by
  rintro ⟨col, hcol⟩
  have key : ∀ f : Fin 8 → Bool,
      ∃ a b c, exampleArc a b ∧ exampleArc b c ∧ exampleArc c a ∧ f b = f a ∧ f c = f a := by
    have h : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool,
        ∃ a b c, exampleArc a b ∧ exampleArc b c ∧ exampleArc c a ∧
          ![x0, x1, x2, x3, x4, x5, x6, x7] b = ![x0, x1, x2, x3, x4, x5, x6, x7] a ∧
          ![x0, x1, x2, x3, x4, x5, x6, x7] c = ![x0, x1, x2, x3, x4, x5, x6, x7] a := by
      decide +kernel
    intro f
    have e : f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := by
      funext i; fin_cases i <;> rfl
    rw [e]
    exact h _ _ _ _ _ _ _ _
  obtain ⟨a, b, c, h1, h2, h3, e1, e2⟩ := key fun v => decide (col v = 0)
  have two : ∀ x y : Fin 2, decide (x = 0) = decide (y = 0) → x = y := by decide
  exact hcol (col a) a rfl b (two _ _ e1) c (two _ _ e2) h1 h2 h3

/-- **Section 4.** The example has dichromatic number exactly three. -/
theorem example_chi : chi exampleArc = 3 := by
  have h3 : Colorable exampleArc 3 := three_colorable example_isTournament example_one_side
  have hle : chi exampleArc ≤ 3 := Nat.sInf_le h3
  have hgt : ¬ chi exampleArc ≤ 2 := fun h =>
    example_not_two_colorable ((colorable_chi example_isTournament).mono h)
  lia

/-- No vertex of the example has a cyclic triangle on both sides. -/
theorem example_no_vertex : ¬ ∃ v, HasCyclicTriangle exampleArc {u | exampleArc v u} ∧
    HasCyclicTriangle exampleArc {u | exampleArc u v} := by
  rintro ⟨v, h1, h2⟩
  rcases example_one_side v with h | h
  · exact not_hasCyclicTriangle_iff.2 h h1
  · exact not_hasCyclicTriangle_iff.2 h h2

/-- Four is the least `d` such that every finite tournament with `χ ≥ d` has a vertex with a
cyclic triangle on both sides. -/
theorem isLeast_four :
    IsLeast {d : ℕ | ∀ (W : Type) [Finite W] (s : W → W → Prop), IsTournament s → d ≤ chi s →
      ∃ v, HasCyclicTriangle s {u | s v u} ∧ HasCyclicTriangle s {u | s u v}} 4 := by
  refine ⟨fun W _ s hs h => exists_vertex_both_sides hs h, fun d hd => ?_⟩
  by_contra hcon
  exact example_no_vertex (hd (Fin 8) exampleArc example_isTournament (by
    rw [example_chi]; lia))

/-! ### Sharper segment statements and the written remarks -/

section Further

/-- A nonempty transitive convex subset of a round order is a segment `[s, e]` whose two ends
belong to the subset. -/
lemma convex_eq_seg_mem [Finite V] (ht : IsTournament r) {S J : Set V} {pos : V → ℕ}
    (h : IsRound r S pos) (hJS : J ⊆ S) (hJ : TransitiveSet r J) (hne : J.Nonempty)
    (hcv : ∀ x ∈ J, ∀ y ∈ J, r x y → ∀ z ∈ seg pos S x y, z ∈ J) :
    ∃ s ∈ J, ∃ e ∈ J, J = seg pos S s e ∧ (s = e ∨ r s e) := by
  obtain ⟨s, hs, hsrc⟩ := exists_source ht hJ hne
  obtain ⟨e, he, hsnk⟩ := exists_sink ht hJ hne
  have hse : s = e ∨ r s e := by
    by_cases c : s = e
    · exact Or.inl c
    · exact Or.inr (hsrc e he (Ne.symm c))
  refine ⟨s, hs, e, he, Set.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_), hse⟩
  · refine ⟨hJS hz, ?_⟩
    by_cases zs : z = s
    · exact Or.inl zs
    by_cases ze : z = e
    · exact Or.inr (Or.inl ze)
    refine Or.inr (Or.inr ?_)
    have hsz := hsrc z hz zs
    have hze := hsnk z hz ze
    have hsee : r s e := by
      refine hse.resolve_left fun c => ?_
      subst c
      exact ht.asymm _ _ hsz hze
    have n1 : pos z ≠ pos s := fun c => zs (h.inj (hJS hz) (hJS hs) c)
    have n2 : pos z ≠ pos e := fun c => ze (h.inj (hJS hz) (hJS he) c)
    have n3 : pos s ≠ pos e := fun c => ht.ne hsee (h.inj (hJS hs) (hJS he) c)
    by_contra hcon
    have hc : Cyc pos s e z := by unfold Cyc at hcon ⊢; lia
    exact ht.asymm _ _ hze (h.round s (hJS hs) e (hJS he) z (hJS hz) hsz hc).2
  · rcases hse with c | c
    · obtain ⟨_, rfl | rfl | hc⟩ := hz
      · exact hs
      · exact he
      · subst c; unfold Cyc at hc; lia
    · exact hcv s hs e he c z hz

/-- **Lemma 3(1), segment**, with the ends of the segment in `J(a) ∩ B₁`. -/
theorem lemma3_out_segment_mem [Finite V] (ht : IsTournament r) {B₁ : Set V} {pos : V → ℕ}
    (hB : IsRound r B₁ pos) {a : V} (ha : TransitiveSet r {u | r a u})
    (hin : ∀ b ∈ B₁, TransitiveSet r {u | r u b}) (haB : a ∉ B₁)
    (hne : {b | b ∈ B₁ ∧ r a b}.Nonempty) :
    ∃ s ∈ {b | b ∈ B₁ ∧ r a b}, ∃ e ∈ {b | b ∈ B₁ ∧ r a b},
      {b | b ∈ B₁ ∧ r a b} = seg pos B₁ s e ∧ (s = e ∨ r s e) :=
  convex_eq_seg_mem ht hB (fun _ hb => hb.1) (ha.mono fun _ hb => hb.2) hne
    fun _ hx _ hy hxy z hz =>
      ⟨hz.1, lemma3_out_convex ht hB hin haB hx.1 hy.1 hx.2 hy.2 hxy z hz⟩

/-- **Lemma 3(3), segment**, with the ends of the segment in `I(b) ∩ A₁`. -/
theorem lemma3_in_segment_mem [Finite V] (ht : IsTournament r) {A₁ : Set V} {pos : V → ℕ}
    (hA : IsRound r A₁ pos) (hout : ∀ a ∈ A₁, TransitiveSet r {u | r a u}) {b : V}
    (hbA : b ∉ A₁) (hin : TransitiveSet r {u | r u b})
    (hne : {a | a ∈ A₁ ∧ r a b}.Nonempty) :
    ∃ s ∈ {a | a ∈ A₁ ∧ r a b}, ∃ e ∈ {a | a ∈ A₁ ∧ r a b},
      {a | a ∈ A₁ ∧ r a b} = seg pos A₁ s e ∧ (s = e ∨ r s e) :=
  convex_eq_seg_mem ht hA (fun _ ha => ha.1) (hin.mono fun _ ha => ha.2) hne
    fun _ hx _ hy hxy z hz =>
      ⟨hz.1, lemma3_in_convex ht hA hout hbA hx.1 hy.1 hx.2 hy.2 hxy z hz⟩

/-- A set without cyclic triangles is exactly a set with an order in which all arcs go
forward. -/
theorem transitiveSet_iff_exists_order [Finite V] (ht : IsTournament r) (S : Set V) :
    TransitiveSet r S ↔
      ∃ ord : V → ℕ, Set.InjOn ord S ∧ ∀ u ∈ S, ∀ v ∈ S, (r u v ↔ ord u < ord v) := by
  constructor
  · intro hS
    set ord : V → ℕ := fun v => {u | u ∈ S ∧ r u v}.ncard
    have mono : ∀ u ∈ S, ∀ v ∈ S, r u v → ord u < ord v := by
      intro u hu v hv huv
      refine Set.ncard_lt_ncard ⟨fun w hw => ?_, fun hsub => ?_⟩ (Set.toFinite _)
      · exact ⟨hw.1, hS.arc_trans ht hw.1 hu hv hw.2 huv⟩
      · exact ht.irrefl u (hsub ⟨hu, huv⟩).2
    refine ⟨ord, fun u hu v hv e => ?_, fun u hu v hv => ⟨mono u hu v hv, fun h => ?_⟩⟩
    · by_contra hne
      rcases ht.total u v hne with h | h
      · exact (mono u hu v hv h).ne e
      · exact (mono v hv u hu h).ne e.symm
    · refine ht.of_not (fun e => by subst e; exact lt_irrefl _ h) fun h' => ?_
      exact lt_asymm h (mono v hv u hu h')
  · rintro ⟨ord, -, hord⟩ a ha b hb c hc h1 h2 h3
    have := (hord a ha b hb).1 h1
    have := (hord b hb c hc).1 h2
    have := (hord c hc a ha).1 h3
    lia

/-- The subtournament on `S` has `χ ≥ 2` exactly when `S` contains a cyclic triangle. -/
theorem two_le_chi_subtype_iff [Finite V] (ht : IsTournament r) (S : Set V) :
    2 ≤ chi (fun a b : S => r a b) ↔ HasCyclicTriangle r S := by
  have hs : IsTournament (fun a b : S => r a b) :=
    ⟨fun a b h => ht.asymm _ _ h, fun a b h => ht.total _ _ fun e => h (Subtype.ext e)⟩
  have key : Colorable (fun a b : S => r a b) 1 ↔ TransitiveSet r S := by
    constructor
    · rintro ⟨col, hcol⟩ a ha b hb c hc h1 h2 h3
      exact hcol 0 ⟨a, ha⟩ (Subsingleton.elim _ _) ⟨b, hb⟩ (Subsingleton.elim _ _)
        ⟨c, hc⟩ (Subsingleton.elim _ _) h1 h2 h3
    · intro h
      exact ⟨fun _ => 0, fun _ a _ b _ c _ h1 h2 h3 =>
        h a a.2 b b.2 c c.2 h1 h2 h3⟩
  rw [← not_iff_not, not_hasCyclicTriangle_iff, ← key, not_le]
  constructor
  · intro h
    exact (colorable_chi hs).mono (by lia)
  · intro h
    have : chi (fun a b : S => r a b) ≤ 1 := Nat.sInf_le h
    lia

/-- The theorem in the form of Nguyen, Scott and Seymour: `χ(T) ≥ 4` forces a vertex whose
out-neighbourhood and in-neighbourhood both have `χ ≥ 2`. -/
theorem exists_vertex_two_le_chi [Finite V] (ht : IsTournament r) (h : 4 ≤ chi r) :
    ∃ v, 2 ≤ chi (fun a b : {u | r v u} => r a b) ∧
      2 ≤ chi (fun a b : {u | r u v} => r a b) := by
  obtain ⟨v, h1, h2⟩ := exists_vertex_both_sides ht h
  exact ⟨v, (two_le_chi_subtype_iff ht _).2 h1, (two_le_chi_subtype_iff ht _).2 h2⟩

end Further

end TournamentTrianglesBothSides
