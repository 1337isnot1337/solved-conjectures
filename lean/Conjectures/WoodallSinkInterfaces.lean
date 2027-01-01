/-
Woodall's conjecture across balanced single-sink interfaces: capped pieces keep the
directed-cut size, and disjoint dijoins of the pieces glue to disjoint dijoins of the
whole digraph. Formalizes Sections 1–3 of
`results/woodall-balanced-sink-interfaces/PROOF.md`.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fintype

namespace WoodallSinkInterfaces

open Finset

/-! ### Edge colouring of regular bipartite multigraphs -/

/-- A `K`-regular bipartite multigraph has a proper edge colouring with `K` colours. -/
theorem exists_regular_coloring {I : Type*} [Fintype I] [DecidableEq I] (K : ℕ) :
    ∀ (E : Type) [Fintype E] (t h : E → I),
      (∀ i, (univ.filter fun e => t e = i).card = K) →
      (∀ i, (univ.filter fun e => h e = i).card = K) →
      ∃ c : E → Fin K, (∀ e f, t e = t f → c e = c f → e = f) ∧
        (∀ e f, h e = h f → c e = c f → e = f) := by
  classical
  induction K with
  | zero =>
    intro E _ t h ht _
    have : IsEmpty E := ⟨fun e => by
      have := card_eq_zero.1 (ht (t e))
      exact notMem_empty e (this ▸ mem_filter.2 ⟨mem_univ e, rfl⟩)⟩
    exact ⟨isEmptyElim, fun e => isEmptyElim e, fun e => isEmptyElim e⟩
  | succ K ih =>
    intro E _ t h ht hh
    -- Hall's condition
    let N (i : I) : Finset I := (univ.filter fun e => t e = i).image h
    have hall : ∀ s : Finset I, s.card ≤ (s.biUnion N).card := by
      intro s
      have h1 : (univ.filter fun e => t e ∈ s).card = s.card * (K + 1) := by
        refine (card_eq_sum_card_fiberwise (f := t) (t := s)
          (fun e he => (mem_filter.1 he).2)).trans ?_
        refine sum_const_nat fun i hi => ?_
        rw [filter_filter, ← ht i]
        congr 1
        ext e
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
      have h2 : (univ.filter fun e => h e ∈ s.biUnion N).card = (s.biUnion N).card * (K + 1) := by
        refine (card_eq_sum_card_fiberwise (f := h) (t := s.biUnion N)
          (fun e he => (mem_filter.1 he).2)).trans ?_
        refine sum_const_nat fun i hi => ?_
        rw [filter_filter, ← hh i]
        congr 1
        ext e
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
      have h3 : (univ.filter fun e => t e ∈ s).card ≤
          (univ.filter fun e => h e ∈ s.biUnion N).card := by
        refine card_le_card fun e he => mem_filter.2 ⟨mem_univ _, mem_biUnion.2 ?_⟩
        exact ⟨t e, (mem_filter.1 he).2, mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩⟩
      rw [h1, h2] at h3
      exact Nat.le_of_mul_le_mul_right h3 K.succ_pos
    obtain ⟨f, hf, hfN⟩ := (all_card_le_biUnion_card_iff_exists_injective N).1 hall
    have hm : ∀ i, ∃ e, t e = i ∧ h e = f i := by
      intro i
      obtain ⟨e, he, hef⟩ := mem_image.1 (hfN i)
      exact ⟨e, (mem_filter.1 he).2, hef⟩
    choose m hmt hmh using hm
    have hfs : f.Surjective := Finite.surjective_of_injective hf
    -- remove the matching
    let M : Finset E := univ.image m
    have memM : ∀ e, e ∈ M ↔ m (t e) = e := by
      intro e
      constructor
      · intro he
        obtain ⟨i, _, rfl⟩ := mem_image.1 he
        rw [hmt]
      · intro he
        exact mem_image.2 ⟨t e, mem_univ _, he⟩
    have count : ∀ (g : E → I) (i : I) (a : E), g a = i → a ∈ M → (∀ b ∈ M, g b = i → b = a) →
        (univ.filter fun e => g e = i).card = K + 1 →
        (univ.filter fun e : {e // e ∉ M} => g e.1 = i).card = K := by
      intro g i a ha haM huniq hc
      have : (univ.filter fun e : {e // e ∉ M} => g e.1 = i).map (Function.Embedding.subtype _) =
          (univ.filter fun e => g e = i).erase a := by
        ext e
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
          mem_erase]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨fun h => x.2 (h ▸ haM), hx⟩
        · rintro ⟨hne, he⟩
          exact ⟨⟨e, fun hM => hne (huniq e hM he)⟩, he, rfl⟩
      have e := congrArg card this
      rw [card_map] at e
      have hm : a ∈ univ.filter fun e => g e = i := mem_filter.2 ⟨mem_univ _, ha⟩
      have := card_erase_add_one hm
      omega
    have ht' : ∀ i, (univ.filter fun e : {e // e ∉ M} => t e.1 = i).card = K := by
      intro i
      refine count t i (m i) (hmt i) (mem_image_of_mem _ (mem_univ _)) (fun b hb hbi => ?_) (ht i)
      rw [← (memM b).1 hb, hbi]
    have hh' : ∀ i, (univ.filter fun e : {e // e ∉ M} => h e.1 = i).card = K := by
      intro i
      obtain ⟨j, rfl⟩ := hfs i
      refine count h (f j) (m j) (hmh j) (mem_image_of_mem _ (mem_univ _)) (fun b hb hbi => ?_)
        (hh _)
      have hb' := (memM b).1 hb
      have : f (t b) = f j := by rw [← hmh (t b), hb', hbi]
      rw [← hb', hf this]
    obtain ⟨c, hct, hch⟩ := ih {e // e ∉ M} (fun e => t e.1) (fun e => h e.1) ht' hh'
    refine ⟨fun e => if he : e ∈ M then 0 else (c ⟨e, he⟩).succ, fun a b hab hc => ?_,
      fun a b hab hc => ?_⟩
    all_goals
      by_cases ha : a ∈ M <;> by_cases hb : b ∈ M <;>
        simp only [dite_eq_left, dite_eq_right, ha, hb, not_false_eq_true] at hc
    · rw [← (memM a).1 ha, ← (memM b).1 hb, hab]
    · exact absurd hc.symm (Fin.succ_ne_zero _)
    · exact absurd hc (Fin.succ_ne_zero _)
    · exact congrArg Subtype.val (hct ⟨a, ha⟩ ⟨b, hb⟩ hab (Fin.succ_injective _ hc))
    · have h1 := (memM a).1 ha
      have h2 := (memM b).1 hb
      have : f (t a) = f (t b) := by rw [← hmh (t a), ← hmh (t b), h1, h2, hab]
      rw [← h1, ← h2, hf this]
    · exact absurd hc.symm (Fin.succ_ne_zero _)
    · exact absurd hc (Fin.succ_ne_zero _)
    · exact congrArg Subtype.val (hch ⟨a, ha⟩ ⟨b, hb⟩ hab (Fin.succ_injective _ hc))

/-- A multigraph with equal in- and out-degrees can be coloured so that the colours at
each vertex are distinct on the outgoing arcs, distinct on the incoming arcs, and the
same for both. -/
theorem exists_balanced_coloring {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    (t h : X → I) (K : ℕ)
    (hbal : ∀ i, (univ.filter fun x => t x = i).card = (univ.filter fun x => h x = i).card)
    (hK : ∀ i, (univ.filter fun x => t x = i).card ≤ K) :
    ∃ c : X → Fin K, (∀ x y, t x = t y → c x = c y → x = y) ∧
      (∀ x y, h x = h y → c x = c y → x = y) ∧
      ∀ i j, (∃ x, t x = i ∧ c x = j) ↔ (∃ x, h x = i ∧ c x = j) := by
  classical
  -- add loops
  let p (i : I) : ℕ := (univ.filter fun x => t x = i).card
  let E := X ⊕ (Σ i : I, Fin (K - p i))
  let t' : E → I := Sum.elim t Sigma.fst
  let h' : E → I := Sum.elim h Sigma.fst
  have loops : ∀ i : I, (univ.filter fun l : Σ i : I, Fin (K - p i) => l.1 = i).card = K - p i := by
    intro i
    have : (univ.filter fun l : Σ i : I, Fin (K - p i) => l.1 = i) =
        (univ : Finset (Fin (K - p i))).map (Function.Embedding.sigmaMk i) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sigmaMk_apply]
      constructor
      · rintro rfl
        exact ⟨b, rfl⟩
      · rintro ⟨x, hx⟩
        exact (congrArg Sigma.fst hx).symm
    rw [this, card_map, card_univ, Fintype.card_fin]
  have split : ∀ (g : X → I) (i : I),
      (univ.filter fun e : E => Sum.elim g Sigma.fst e = i).card =
        (univ.filter fun x => g x = i).card + (K - p i) := by
    intro g i
    rw [← loops i]
    have : (univ.filter fun e : E => Sum.elim g Sigma.fst e = i) =
        (univ.filter fun x => g x = i).disjSum
          (univ.filter fun l : Σ i : I, Fin (K - p i) => l.1 = i) := by
      ext (x | l)
      · rw [mem_filter, inl_mem_disjSum, mem_filter]
        simp
      · rw [mem_filter, inr_mem_disjSum, mem_filter]
        simp
    rw [this, card_disjSum]
  have ht : ∀ i, (univ.filter fun e => t' e = i).card = K := by
    intro i
    have := hK i
    rw [split t i]
    change p i + (K - p i) = K
    simp only [p]
    omega
  have hh : ∀ i, (univ.filter fun e => h' e = i).card = K := by
    intro i
    have := hK i
    rw [split h i, ← hbal i]
    change p i + (K - p i) = K
    simp only [p]
    omega
  obtain ⟨c, hct, hch⟩ := exists_regular_coloring K E t' h' ht hh
  refine ⟨fun x => c (.inl x), fun x y hxy hc => Sum.inl_injective (hct _ _ hxy hc),
    fun x y hxy hc => Sum.inl_injective (hch _ _ hxy hc), fun i j => ?_⟩
  -- every colour appears at `i` among outgoing and among incoming edges
  have full : ∀ g : E → I, (∀ i, (univ.filter fun e => g e = i).card = K) →
      (∀ a b, g a = g b → c a = c b → a = b) → ∃ e, g e = i ∧ c e = j := by
    intro g hg hinj
    have himg : (univ.filter fun e => g e = i).image c = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn, hg i, Fintype.card_fin]
      intro a ha b hb hab
      exact hinj a b ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) hab
    obtain ⟨e, he, hej⟩ := mem_image.1 (himg.symm ▸ mem_univ j)
    exact ⟨e, (mem_filter.1 he).2, hej⟩
  constructor
  · rintro ⟨x, hx, hxj⟩
    obtain ⟨e, he, hej⟩ := full h' hh hch
    rcases e with y | l
    · exact ⟨y, he, hej⟩
    · have : (Sum.inr l : E) = .inl x :=
        hct _ _ (show l.1 = t x from he.trans hx.symm) (hej.trans hxj.symm)
      exact absurd this Sum.inr_ne_inl
  · rintro ⟨x, hx, hxj⟩
    obtain ⟨e, he, hej⟩ := full t' ht hct
    rcases e with y | l
    · exact ⟨y, he, hej⟩
    · have : (Sum.inr l : E) = .inl x :=
        hch _ _ (show l.1 = h x from he.trans hx.symm) (hej.trans hxj.symm)
      exact absurd this Sum.inr_ne_inl

/-! ### Digraphs, directed cuts and dijoins -/

variable {V A : Type}

/-- `S` is a nonempty proper set of vertices of the piece `U` that no arc of `R` enters. -/
structure InShore (tail head : A → V) (U : V → Prop) (R : A → Prop) (S : V → Prop) : Prop where
  sub : ∀ v, S v → U v
  nonempty : ∃ v, S v
  proper : ∃ v, U v ∧ ¬S v
  closed : ∀ a, R a → S (head a) → S (tail a)

/-- The arcs of `R` leaving `S`. -/
def Leaves (tail head : A → V) (R : A → Prop) (S : V → Prop) (a : A) : Prop :=
  R a ∧ S (tail a) ∧ ¬S (head a)

/-- A balanced single-sink interface. -/
structure Interface (V A : Type) [Fintype A] [DecidableEq V] (I : Type) [DecidableEq I]
    (k : ℕ) where
  tail : A → V
  head : A → V
  block : V → I
  sink : I → V
  block_sink : ∀ i, block (sink i) = i
  /-- the distinguished vertices are sinks -/
  sink_out : ∀ a i, tail a ≠ sink i
  indeg : ∀ i, (univ.filter fun a => head a = sink i).card = k
  crossing_head : ∀ a, block (tail a) ≠ block (head a) → head a = sink (block (head a))
  balanced : ∀ i,
    (univ.filter fun a => block (tail a) = i ∧ block (head a) ≠ i).card =
      (univ.filter fun a => block (head a) = i ∧ block (tail a) ≠ i).card
  small : ∀ i, (univ.filter fun a => block (tail a) = i ∧ block (head a) ≠ i).card < k

variable [Fintype A] [DecidableEq V] {I : Type} [DecidableEq I] {k : ℕ}

namespace Interface

variable (D : Interface V A I k)

/-- The vertices of block `i`. -/
def Block (i : I) (v : V) : Prop := D.block v = i

/-- The arcs of the capped piece: those with their tail in the block. -/
def PieceArc (i : I) (a : A) : Prop := D.block (D.tail a) = i

/-- The head of an arc in its capped piece: a crossing arc is redirected to the sink. -/
def capHead (a : A) : V :=
  if D.block (D.head a) = D.block (D.tail a) then D.head a else D.sink (D.block (D.tail a))

theorem capHead_internal {a : A} (h : D.block (D.head a) = D.block (D.tail a)) :
    D.capHead a = D.head a := by simp [capHead, h]

theorem capHead_cap {a : A} (h : D.block (D.head a) ≠ D.block (D.tail a)) :
    D.capHead a = D.sink (D.block (D.tail a)) := by simp [capHead, h]

theorem block_capHead (a : A) : D.block (D.capHead a) = D.block (D.tail a) := by
  by_cases h : D.block (D.head a) = D.block (D.tail a)
  · rw [D.capHead_internal h, h]
  · rw [D.capHead_cap h, D.block_sink]

/-- The in-shores of the whole digraph. -/
def Shore (S : V → Prop) : Prop := InShore D.tail D.head (fun _ => True) (fun _ => True) S

/-- The in-shores of the capped piece of block `i`. -/
def PieceShore (i : I) (S : V → Prop) : Prop :=
  InShore D.tail D.capHead (D.Block i) (D.PieceArc i) S

/-- Section 1: every directed cut of a capped piece has the size of a directed cut of the
whole digraph. So capping does not lower the directed-cut size. -/
theorem piece_cut_card {i : I} {P : V → Prop} (hP : D.PieceShore i P) :
    ∃ Q : V → Prop, D.Shore Q ∧
      ∀ a, Leaves D.tail D.head (fun _ => True) Q a ↔
        Leaves D.tail D.capHead (D.PieceArc i) P a := by
  classical
  have tail_block : ∀ a, P (D.tail a) → D.PieceArc i a := fun a h => hP.sub _ h
  by_cases hs : P (D.sink i)
  · refine ⟨fun v => P v ∨ D.block v ≠ i, ⟨fun _ _ => trivial, ?_, ?_, fun a _ ha => ?_⟩,
      fun a => ?_⟩
    · exact ⟨D.sink i, Or.inl hs⟩
    · obtain ⟨v, hv, hnv⟩ := hP.proper
      exact ⟨v, trivial, fun h => h.elim hnv fun h => h hv⟩
    · by_cases ht : D.block (D.tail a) = i
      · refine Or.inl (hP.closed a ht ?_)
        by_cases hh : D.block (D.head a) = D.block (D.tail a)
        · rw [D.capHead_internal hh]
          exact ha.resolve_right fun h => h (hh.trans ht)
        · rw [D.capHead_cap hh, ht]
          exact hs
      · exact Or.inr ht
    · constructor
      · rintro ⟨_, ht, hh⟩
        rw [not_or, not_not] at hh
        have htail : D.block (D.tail a) = i := by
          by_contra h
          have hcr : D.block (D.tail a) ≠ D.block (D.head a) := fun e => h (e.trans hh.2)
          have := D.crossing_head a hcr
          rw [hh.2] at this
          exact hh.1 (this ▸ hs)
        refine ⟨htail, ht.resolve_right fun h => h htail, ?_⟩
        rw [D.capHead_internal (hh.2.trans htail.symm)]
        exact hh.1
      · rintro ⟨htail, ht, hh⟩
        have hint : D.block (D.head a) = D.block (D.tail a) := by
          by_contra h
          rw [D.capHead_cap h, htail] at hh
          exact hh hs
        rw [D.capHead_internal hint] at hh
        exact ⟨trivial, Or.inl ht, fun h => h.elim hh fun h => h (hint.trans htail)⟩
  · have into : ∀ a, P (D.head a) → D.block (D.head a) = D.block (D.tail a) := by
      intro a ha
      by_contra h
      have := D.crossing_head a (Ne.symm h)
      have hb : D.block (D.head a) = i := hP.sub _ ha
      rw [hb] at this
      exact hs (this ▸ ha)
    refine ⟨P, ⟨fun _ _ => trivial, hP.nonempty, ?_, fun a _ ha => ?_⟩, fun a => ?_⟩
    · obtain ⟨v, _, hnv⟩ := hP.proper
      exact ⟨v, trivial, hnv⟩
    · have hint := into a ha
      have ht : D.block (D.tail a) = i := hint ▸ hP.sub _ ha
      exact hP.closed a ht (by rwa [D.capHead_internal hint])
    · have key : P (D.tail a) → (P (D.head a) ↔ P (D.capHead a)) := by
        intro ht
        by_cases hh : D.block (D.head a) = D.block (D.tail a)
        · rw [D.capHead_internal hh]
        · rw [D.capHead_cap hh, show D.block (D.tail a) = i from hP.sub _ ht]
          exact iff_of_false (fun h => hh (into a h)) hs
      constructor
      · rintro ⟨_, ht, hh⟩
        exact ⟨tail_block a ht, ht, fun h => hh ((key ht).2 h)⟩
      · rintro ⟨_, ht, hh⟩
        exact ⟨trivial, ht, fun h => hh ((key ht).1 h)⟩

/-- `J` is a family of `k` disjoint dijoins of the capped piece of block `i`. -/
structure PiecePacking (i : I) (J : Fin k → A → Prop) : Prop where
  sub : ∀ j a, J j a → D.PieceArc i a
  disj : ∀ j j' a, J j a → J j' a → j = j'
  dijoin : ∀ j S, D.PieceShore i S → ∃ a, J j a ∧ Leaves D.tail D.capHead (D.PieceArc i) S a

/-- The arcs of block `i` whose capped head is the sink get all the colours, once each. -/
theorem sink_colour {i : I} {J : Fin k → A → Prop} (hJ : D.PiecePacking i J) :
    ∀ a, D.PieceArc i a → D.capHead a = D.sink i → ∃ j, J j a ∧
      ∀ b, J j b → D.PieceArc i b → D.capHead b = D.sink i → b = a := by
  classical
  set T : Finset A := univ.filter fun a => D.block (D.tail a) = i ∧ D.capHead a = D.sink i with hT
  -- there are exactly `k` such arcs
  have hTc : T.card = k := by
    set In : Finset A := univ.filter fun a => D.head a = D.sink i with hIn
    set inn : Finset A := In.filter fun a => D.block (D.tail a) = i with hinn
    set cin : Finset A := univ.filter fun a => D.block (D.head a) = i ∧ D.block (D.tail a) ≠ i
      with hcin
    set cout : Finset A := univ.filter fun a => D.block (D.tail a) = i ∧ D.block (D.head a) ≠ i
      with hcout
    have h1 : inn ∪ cin = In := by
      ext a
      simp only [hinn, hcin, hIn, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, h'⟩)
        · exact h
        · have := D.crossing_head a (fun e => h' (e.trans h))
          rwa [h] at this
      · intro h
        by_cases ht : D.block (D.tail a) = i
        · exact Or.inl ⟨h, ht⟩
        · exact Or.inr ⟨by rw [h, D.block_sink], ht⟩
    have h2 : inn ∪ cout = T := by
      ext a
      simp only [hinn, hcout, hIn, hT, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨h, ht⟩ | ⟨ht, h⟩)
        · refine ⟨ht, ?_⟩
          rw [D.capHead_internal (by rw [h, D.block_sink, ht]), h]
        · exact ⟨ht, by rw [D.capHead_cap (by rwa [ht]), ht]⟩
      · rintro ⟨ht, h⟩
        by_cases hh : D.block (D.head a) = i
        · refine Or.inl ⟨?_, ht⟩
          rwa [D.capHead_internal (hh.trans ht.symm)] at h
        · exact Or.inr ⟨ht, hh⟩
    have d1 : Disjoint inn cin := disjoint_left.2 fun a ha hb =>
      (mem_filter.1 hb).2.2 (mem_filter.1 ha).2
    have d2 : Disjoint inn cout := disjoint_left.2 fun a ha hb => by
      have := (mem_filter.1 (mem_filter.1 ha).1).2
      exact (mem_filter.1 hb).2.2 (by rw [this, D.block_sink])
    have e1 := card_union_of_disjoint d1
    have e2 := card_union_of_disjoint d2
    rw [h1] at e1
    rw [h2] at e2
    have e3 : In.card = k := D.indeg i
    have e4 : cout.card = cin.card := D.balanced i
    omega
  -- the other vertices of the block form an in-shore with this cut
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (D.small i)
  have internal : ∃ a, D.head a = D.sink i ∧ D.block (D.tail a) = i := by
    by_contra h
    have : (univ.filter fun a => D.head a = D.sink i) ⊆
        univ.filter fun a => D.block (D.head a) = i ∧ D.block (D.tail a) ≠ i := by
      intro a ha
      have ha' := (mem_filter.1 ha).2
      exact mem_filter.2 ⟨mem_univ _, by rw [ha', D.block_sink], fun ht => h ⟨a, ha', ht⟩⟩
    have h1 := card_le_card this
    rw [D.indeg i, ← D.balanced i] at h1
    exact absurd (D.small i) (not_lt.2 h1)
  have shore : D.PieceShore i fun v => D.block v = i ∧ v ≠ D.sink i := by
    refine ⟨fun v h => h.1, ?_, ⟨D.sink i, D.block_sink i, fun h => h.2 rfl⟩, fun a ha _ => ?_⟩
    · obtain ⟨a, _, ht⟩ := internal
      exact ⟨_, ht, D.sink_out a i⟩
    · exact ⟨ha, D.sink_out a i⟩
  have inT : ∀ a, Leaves D.tail D.capHead (D.PieceArc i)
      (fun v => D.block v = i ∧ v ≠ D.sink i) a → a ∈ T := by
    rintro a ⟨ha, _, hh⟩
    refine mem_filter.2 ⟨mem_univ _, ha, ?_⟩
    by_contra h
    exact hh ⟨(D.block_capHead a).trans ha, h⟩
  choose e heJ heL using fun j => hJ.dijoin j _ shore
  have einj : e.Injective := fun j j' h => hJ.disj j j' (e j) (heJ j) (h ▸ heJ j')
  have himg : univ.image e = T := by
    refine eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨j, _, rfl⟩ := mem_image.1 ha
      exact inT _ (heL j)
    · rw [card_image_of_injective _ einj, card_univ, Fintype.card_fin, hTc]
  intro a ha hh
  have haT : a ∈ T := mem_filter.2 ⟨mem_univ _, ha, hh⟩
  obtain ⟨j, _, rfl⟩ := mem_image.1 (himg.symm ▸ haT)
  refine ⟨j, heJ j, fun b hb hb1 hb2 => ?_⟩
  have hbT : b ∈ T := mem_filter.2 ⟨mem_univ _, hb1, hb2⟩
  obtain ⟨j', _, rfl⟩ := mem_image.1 (himg.symm ▸ hbT)
  rw [hJ.disj j' j (e j') (heJ j') hb]

/-- Sections 2 and 3: disjoint dijoins of all capped pieces glue to disjoint dijoins of
the whole digraph. The digraph is assumed weakly connected. -/
theorem exists_disjoint_dijoins [Fintype I]
    (connected : ∀ S : V → Prop, (∃ v, S v) → (∀ a, S (D.tail a) ↔ S (D.head a)) → ∀ v, S v)
    (J : I → Fin k → A → Prop) (hJ : ∀ i, D.PiecePacking i (J i)) :
    ∃ J' : Fin k → A → Prop, (∀ j j' a, J' j a → J' j' a → j = j') ∧
      ∀ j S, D.Shore S → ∃ a, J' j a ∧ Leaves D.tail D.head (fun _ => True) S a := by
  classical
  -- the multigraph of blocks
  let X := {a : A // D.block (D.head a) ≠ D.block (D.tail a)}
  let t : X → I := fun x => D.block (D.tail x.1)
  let h : X → I := fun x => D.block (D.head x.1)
  have ct : ∀ i, (univ.filter fun x => t x = i).card =
      (univ.filter fun a => D.block (D.tail a) = i ∧ D.block (D.head a) ≠ i).card := by
    intro i
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext a
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, fun e => x.2 (e.trans hx.symm)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨a, fun e => h2 (e.trans h1)⟩, h1, rfl⟩
  have ch : ∀ i, (univ.filter fun x => h x = i).card =
      (univ.filter fun a => D.block (D.head a) = i ∧ D.block (D.tail a) ≠ i).card := by
    intro i
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext a
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, fun e => x.2 (hx.trans e.symm)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨a, fun e => h2 (e.symm.trans h1)⟩, h1, rfl⟩
  have hbal : ∀ i, (univ.filter fun x => t x = i).card = (univ.filter fun x => h x = i).card :=
    fun i => by rw [ct, ch, D.balanced i]
  set K := univ.sup fun i => (univ.filter fun x => t x = i).card with hKdef
  have hKk : ∀ i : I, K ≤ k := fun i => Finset.sup_le fun i _ => (ct i ▸ D.small i).le
  obtain ⟨c, hct, hch, hcol⟩ := exists_balanced_coloring t h K hbal
    fun i => le_sup (f := fun i => (univ.filter fun x => t x = i).card) (mem_univ i)
  let κ : X → Fin k := fun x => Fin.castLE (hKk (t x)) (c x)
  have κt : ∀ x y, t x = t y → κ x = κ y → x = y := fun x y e hc =>
    hct x y e (Fin.castLE_injective _ hc)
  -- relabel the dijoins of each piece so that the caps get the colour of their arc
  have relabel : ∀ i, ∃ π : Equiv.Perm (Fin k), ∀ x : X, t x = i → J i (π.symm (κ x)) x.1 := by
    intro i
    have cap : ∀ x : X, t x = i → D.PieceArc i x.1 ∧ D.capHead x.1 = D.sink i := by
      intro x hx
      refine ⟨hx, ?_⟩
      rw [D.capHead_cap x.2]
      exact congrArg D.sink hx
    let Y := {x : X // t x = i}
    have : ∀ y : Y, ∃ j, J i j y.1.1 ∧
        ∀ b, J i j b → D.PieceArc i b → D.capHead b = D.sink i → b = y.1.1 := fun y =>
      D.sink_colour (hJ i) _ (cap y.1 y.2).1 (cap y.1 y.2).2
    choose f hfJ _ using this
    have finj : f.Injective := by
      intro y z e
      have : y.1.1 = z.1.1 := by
        obtain ⟨j, hj, huniq⟩ :=
          D.sink_colour (hJ i) _ (cap z.1 z.2).1 (cap z.1 z.2).2
        have hjf : j = f z := (hJ i).disj _ _ _ hj (hfJ z)
        exact huniq _ (hjf ▸ e ▸ hfJ y) (cap y.1 y.2).1 (cap y.1 y.2).2
      exact Subtype.ext (Subtype.ext this)
    let g : Y → Fin k := fun y => κ y.1
    have ginj : g.Injective := fun y z e =>
      Subtype.ext (κt _ _ (y.2.trans z.2.symm) e)
    let e : Set.range g ≃ Set.range f :=
      (Equiv.ofInjective g ginj).symm.trans (Equiv.ofInjective f finj)
    refine ⟨e.extendSubtype.symm, fun x hx => ?_⟩
    have : e.extendSubtype (κ x) = f ⟨x, hx⟩ := by
      rw [e.extendSubtype_apply_of_mem (κ x) ⟨⟨x, hx⟩, rfl⟩]
      have h1 : (Equiv.ofInjective g ginj).symm ⟨κ x, ⟨x, hx⟩, rfl⟩ = ⟨x, hx⟩ :=
        Equiv.ofInjective_symm_apply ginj ⟨x, hx⟩
      simp only [e, Equiv.trans_apply, h1, Equiv.ofInjective_apply]
    rw [Equiv.symm_symm, this]
    exact hfJ _
  choose π hπ using relabel
  let J' (j : Fin k) (a : A) : Prop :=
    (D.block (D.head a) = D.block (D.tail a) ∧ J (D.block (D.tail a)) ((π (D.block (D.tail a))).symm j) a) ∨
      ∃ hx : D.block (D.head a) ≠ D.block (D.tail a), κ ⟨a, hx⟩ = j
  refine ⟨J', ?_, ?_⟩
  · rintro j j' a (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact (π (D.block (D.tail a))).symm.injective ((hJ _).disj _ _ _ h2 h4)
    · exact absurd h1 h3
    · exact absurd h3 h1
    · exact h2.symm.trans h4
  intro j W hW
  by_contra hnone
  have stay : ∀ a, J' j a → W (D.tail a) → W (D.head a) := fun a ha ht => by
    by_contra hh
    exact hnone ⟨a, ha, trivial, ht, hh⟩
  have enter : ∀ a, W (D.head a) → W (D.tail a) := fun a => hW.closed a trivial
  -- a dijoin of a piece that misses a cut of that piece is impossible
  have miss : ∀ i (P : V → Prop), D.PieceShore i P →
      (∀ a, J i ((π i).symm j) a → D.PieceArc i a → P (D.tail a) → P (D.capHead a)) → False := by
    intro i P hP hstay
    obtain ⟨a, ha, hpa, htail, hhead⟩ := (hJ i).dijoin ((π i).symm j) P hP
    exact hhead (hstay a ha hpa htail)
  -- arcs of colour `j` inside a block do not leave `W`, and caps of colour `j` are arcs
  -- of the block multigraph of colour `j`
  have internal : ∀ i a, J i ((π i).symm j) a → D.PieceArc i a →
      D.block (D.head a) = D.block (D.tail a) → W (D.tail a) → W (D.head a) := by
    intro i a ha hpa hint ht
    have hi : D.block (D.tail a) = i := hpa
    refine stay a (Or.inl ⟨hint, ?_⟩) ht
    subst hi
    exact ha
  have capc : ∀ i a, J i ((π i).symm j) a → D.PieceArc i a →
      ∀ hx : D.block (D.head a) ≠ D.block (D.tail a), κ ⟨a, hx⟩ = j := by
    intro i a ha hpa hx
    have h1 := hπ i ⟨a, hx⟩ hpa
    exact (π i).symm.injective ((hJ i).disj _ _ _ h1 ha)
  have leave : ∀ x : X, κ x = j → W (D.tail x.1) → W (D.head x.1) := fun x hx =>
    stay x.1 (Or.inr ⟨x.2, hx⟩)
  have headsink : ∀ x : X, D.head x.1 = D.sink (h x) := fun x =>
    D.crossing_head x.1 (Ne.symm x.2)
  -- the set of blocks whose sinks lie in `W`
  let M : I → Prop := fun i => W (D.sink i)
  have inshore : ∀ i (P : V → Prop), (∀ v, P v → D.block v = i ∧ W v) → (∃ v, P v) →
      (∃ v, D.block v = i ∧ ¬P v) →
      (∀ a, D.block (D.tail a) = i → P (D.capHead a) → P (D.tail a)) → D.PieceShore i P :=
    fun i P h1 h2 h3 h4 => ⟨fun v hv => (h1 v hv).1, h2, h3, h4⟩
  by_cases hall : ∀ i, M i
  · -- every sink lies in `W`
    obtain ⟨v, _, hv⟩ := hW.proper
    set i := D.block v with hi
    have tails : ∀ x : X, W (D.tail x.1) := fun x => enter _ (headsink x ▸ hall _)
    refine miss i (fun u => D.block u = i ∧ W u)
      (inshore i _ (fun _ h => h) ⟨D.sink i, D.block_sink i, hall i⟩
        ⟨v, hi.symm, fun h => hv h.2⟩ fun a ha hc => ⟨ha, ?_⟩) fun a ha hpa ht => ?_
    · by_cases hint : D.block (D.head a) = D.block (D.tail a)
      · rw [D.capHead_internal hint] at hc
        exact enter a hc.2
      · exact tails ⟨a, hint⟩
    · refine ⟨(D.block_capHead a).trans hpa, ?_⟩
      by_cases hint : D.block (D.head a) = D.block (D.tail a)
      · rw [D.capHead_internal hint]
        exact internal i a ha hpa hint ht.2
      · rw [D.capHead_cap hint, show D.block (D.tail a) = i from hpa]
        exact hall i
  -- in a block whose sink is outside `W`, the trace of `W` is an in-shore
  have outer : ∀ i, ¬M i → (∃ v, D.block v = i ∧ W v) →
      (∀ x : X, t x = i → κ x = j → W (D.tail x.1) → False) → False := by
    intro i hi hne hcap
    have notsink : ∀ a, D.block (D.tail a) = i → W (D.capHead a) →
        D.block (D.head a) = D.block (D.tail a) := by
      intro a ha hc
      by_contra hint
      rw [D.capHead_cap hint, ha] at hc
      exact hi hc
    refine miss i (fun u => D.block u = i ∧ W u)
      (inshore i _ (fun _ h => h) hne ⟨D.sink i, D.block_sink i, fun h => hi h.2⟩
        fun a ha hc => ⟨ha, ?_⟩) fun a ha hpa ht => ?_
    · have hint := notsink a ha hc.2
      rw [D.capHead_internal hint] at hc
      exact enter a hc.2
    · refine ⟨(D.block_capHead a).trans hpa, ?_⟩
      by_cases hint : D.block (D.head a) = D.block (D.tail a)
      · rw [D.capHead_internal hint]
        exact internal i a ha hpa hint ht.2
      · exact absurd ht.2 (hcap ⟨a, hint⟩ hpa (capc i a ha hpa hint))
  by_cases hnil : ∀ i, ¬M i
  · -- no sink lies in `W`
    obtain ⟨v, hv⟩ := hW.nonempty
    refine outer (D.block v) (hnil _) ⟨v, rfl, hv⟩ fun x _ hx ht => ?_
    exact hnil (h x) (show W (D.sink (h x)) from headsink x ▸ leave x hx ht)
  simp only [not_forall] at hall
  simp only [not_forall, not_not] at hnil
  obtain ⟨i₀, hi₀⟩ := hall
  obtain ⟨i₁, hi₁⟩ := hnil
  by_cases hout : ∃ x : X, κ x = j ∧ M (t x) ∧ ¬M (h x)
  · -- an arc of colour `j` leaves the chosen blocks
    obtain ⟨x, hx, htx, hhx⟩ := hout
    set i := t x with hi
    have htail : ¬W (D.tail x.1) := fun ht =>
      hhx (show W (D.sink (h x)) from headsink x ▸ leave x hx ht)
    have hxJ : J i ((π i).symm j) x.1 := hx ▸ hπ i x hi.symm
    have hxsink : D.capHead x.1 = D.sink i := by rw [D.capHead_cap x.2]
    have internalIn : ∃ a, D.head a = D.sink i ∧ D.block (D.tail a) = i := by
      by_contra hno
      have : (univ.filter fun a => D.head a = D.sink i) ⊆
          univ.filter fun a => D.block (D.head a) = i ∧ D.block (D.tail a) ≠ i := by
        intro a ha
        have ha' := (mem_filter.1 ha).2
        exact mem_filter.2 ⟨mem_univ _, by rw [ha', D.block_sink], fun ht => hno ⟨a, ha', ht⟩⟩
      have h1 := card_le_card this
      rw [D.indeg i, ← D.balanced i] at h1
      exact absurd (D.small i) (not_lt.2 h1)
    refine miss i (fun u => (D.block u = i ∧ W u) ∧ u ≠ D.sink i)
      (inshore i _ (fun _ h => h.1) ?_ ⟨D.sink i, D.block_sink i, fun h => h.2 rfl⟩
        fun a ha hc => ?_) fun a ha hpa ht => ?_
    · obtain ⟨a, ha, hat⟩ := internalIn
      exact ⟨D.tail a, ⟨hat, enter a (ha ▸ htx)⟩, D.sink_out a i⟩
    · have hint : D.block (D.head a) = D.block (D.tail a) := by
        by_contra hint
        exact hc.2 (by rw [D.capHead_cap hint, ha])
      rw [D.capHead_internal hint] at hc
      exact ⟨⟨ha, enter a hc.1.2⟩, D.sink_out a i⟩
    · have hax : D.capHead a = D.sink i → a = x.1 := by
        intro hs
        obtain ⟨j', hj', huniq⟩ := D.sink_colour (hJ i) x.1 hi.symm hxsink
        have : j' = (π i).symm j := (hJ i).disj _ _ _ hj' hxJ
        exact huniq a (this ▸ ha) hpa hs
      have hcap : D.capHead a ≠ D.sink i := fun hs => htail (hax hs ▸ ht.1.2)
      have hint : D.block (D.head a) = D.block (D.tail a) := by
        by_contra hint
        exact hcap (by rw [D.capHead_cap hint, show D.block (D.tail a) = i from hpa])
      refine ⟨⟨(D.block_capHead a).trans hpa, ?_⟩, hcap⟩
      rw [D.capHead_internal hint]
      exact internal i a ha hpa hint ht.1.2
  -- no arc of colour `j` leaves the chosen blocks, so by balance none enters them
  have noin : ∀ x : X, κ x = j → ¬M (t x) → ¬M (h x) := by
    intro x hx htx hhx
    have hjK : (j : ℕ) < K := by
      rw [← hx]
      exact (c x).2
    let j₀ : Fin K := ⟨j, hjK⟩
    have κc : ∀ y : X, κ y = j ↔ c y = j₀ := fun y => by
      simp only [κ, j₀, Fin.ext_iff, Fin.val_castLE]
    -- compare the arcs of colour `j` leaving and entering the chosen blocks
    set blocks := univ.filter M with hblocks
    set tails := univ.filter fun y : X => κ y = j ∧ M (t y) with htails
    set heads := univ.filter fun y : X => κ y = j ∧ M (h y) with hheads
    have sub : tails ⊆ heads := by
      intro y hy
      obtain ⟨_, hy1, hy2⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨mem_univ _, hy1, ?_⟩
      by_contra hc
      exact hout ⟨y, hy1, hy2, hc⟩
    have count : heads.card ≤ tails.card := by
      have : ∀ y ∈ heads, ∃ z ∈ tails, t z = h y := by
        intro y hy
        obtain ⟨_, hy1, hy2⟩ := mem_filter.1 hy
        obtain ⟨z, hz1, hz2⟩ := (hcol (h y) j₀).2 ⟨y, rfl, (κc y).1 hy1⟩
        exact ⟨z, mem_filter.2 ⟨mem_univ _, (κc z).2 hz2, hz1 ▸ hy2⟩, hz1⟩
      choose z hz hzt using this
      refine card_le_card_of_injOn (fun y => if hy : y ∈ heads then z y hy else y)
        (fun y hy => by simp only [dite_eq_left (mem_coe.1 hy)]; exact hz y hy)
        fun a ha b hb hab => ?_
      simp only [dite_eq_left (mem_coe.1 ha), dite_eq_left (mem_coe.1 hb)] at hab
      have h1 := hzt a ha
      have h2 := hzt b hb
      rw [hab, h2] at h1
      refine hch a b h1.symm ?_
      rw [(κc a).1 (mem_filter.1 ha).2.1, (κc b).1 (mem_filter.1 hb).2.1]
    have heq := eq_of_subset_of_card_le sub count
    have : x ∈ tails := heq ▸ mem_filter.2 ⟨mem_univ _, hx, hhx⟩
    exact htx (mem_filter.1 this).2.2
  -- some arc enters the chosen blocks
  have enters : ∃ x : X, ¬M (t x) ∧ M (h x) := by
    by_contra hno
    have noent : ∀ x : X, M (h x) → M (t x) := fun x hx => by
      by_contra hc
      exact hno ⟨x, hc, hx⟩
    have noleave : ∀ x : X, M (t x) → M (h x) := by
      intro x hx
      set into := univ.filter fun y : X => M (h y) with hinto
      set from' := univ.filter fun y : X => M (t y) with hfrom
      have sub : into ⊆ from' := fun y hy =>
        mem_filter.2 ⟨mem_univ _, noent y (mem_filter.1 hy).2⟩
      have count : ∀ g : X → I, (univ.filter fun y => M (g y)).card =
          ∑ i ∈ univ.filter M, (univ.filter fun y => g y = i).card := by
        intro g
        rw [card_eq_sum_card_fiberwise (f := g) (t := univ.filter M)
          (fun y hy => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩)]
        refine sum_congr rfl fun i hi => ?_
        rw [filter_filter]
        congr 1
        ext y
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.1 hi).2, h⟩⟩
      have hc : from'.card ≤ into.card := by
        rw [count t, count h, sum_congr rfl fun i _ => hbal i]
      have heq := eq_of_subset_of_card_le sub hc
      have : x ∈ into := heq.symm ▸ mem_filter.2 ⟨mem_univ _, hx⟩
      exact (mem_filter.1 this).2
    refine hi₀ ?_
    have := connected (fun v => M (D.block v)) ⟨D.sink i₁, by rw [D.block_sink]; exact hi₁⟩
      (fun a => by
        by_cases hint : D.block (D.head a) = D.block (D.tail a)
        · simp only [hint]
        · exact ⟨noleave ⟨a, hint⟩, noent ⟨a, hint⟩⟩) (D.sink i₀)
    rwa [D.block_sink] at this
  obtain ⟨x, htx, hhx⟩ := enters
  have htail : W (D.tail x.1) := enter _ (headsink x ▸ hhx)
  refine outer (t x) htx ⟨D.tail x.1, rfl, htail⟩ fun y hy hyj ht => ?_
  have hy' : ¬M (t y) := hy ▸ htx
  exact noin y hyj hy' (show W (D.sink (h y)) from headsink y ▸ leave y hyj ht)

end Interface

end WoodallSinkInterfaces
