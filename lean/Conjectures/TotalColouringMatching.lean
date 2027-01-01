import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Total colouring through a matching certificate

The theorem of `results/behzad-vizing-total-coloring/PROOF.md`. An independent side `Y`, a
complement inducing a graph of maximum degree two, and a matching condition after one edge has been
chosen on each odd cycle give a total colouring with `d + 2` colours, `d` a bound on the degrees.
-/

namespace TotalColouringMatching

open Finset
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-- The neighbours of `v` as a finite set. -/
def nbr (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)

@[simp] theorem mem_nbr {G : SimpleGraph V} {v u : V} : u ∈ nbr G v ↔ G.Adj v u := by
  simp [nbr]

/-- No two edges of `M` share a vertex. -/
def Matching (M : SimpleGraph V) : Prop := ∀ a b c, M.Adj a b → M.Adj a c → b = c

/-! ### Matchings -/

/-- **Combining two matchings.** A matching covering `A` and an injective choice of neighbours on
`B`, on the other side of a bipartite graph, give one matching covering both. -/
theorem combine (G : SimpleGraph V) (side : V → Bool) (bip : ∀ a b, G.Adj a b → side a ≠ side b)
    (A B : Finset V) (hA : ∀ a ∈ A, side a = false) (hB : ∀ b ∈ B, side b = true)
    (M0 : SimpleGraph V) (le0 : M0 ≤ G) (match0 : Matching M0) (cover0 : ∀ a ∈ A, ∃ b, M0.Adj a b)
    (g : V → V) (gadj : ∀ b ∈ B, G.Adj b (g b)) (ginj : Set.InjOn g B) :
    ∃ M ≤ G, Matching M ∧ ∀ a ∈ A ∪ B, ∃ b, M.Adj a b := by
  let good : Finset (SimpleGraph V) :=
    univ.filter fun M => M ≤ G ∧ Matching M ∧ ∀ a ∈ A, ∃ b, M.Adj a b
  let score : SimpleGraph V → ℕ := fun M => (B.filter fun b => M.Adj b (g b)).card
  obtain ⟨M, hM, best⟩ := good.exists_max_image score
    ⟨M0, mem_filter.2 ⟨mem_univ _, le0, match0, cover0⟩⟩
  obtain ⟨-, le, matching, cover⟩ := mem_filter.1 hM
  refine ⟨M, le, matching, fun v hv => ?_⟩
  rcases mem_union.1 hv with hv | hv
  · exact cover v hv
  by_contra free
  push Not at free
  set a := g v with ha
  have va : G.Adj v a := gadj v hv
  have side_a : side a = false := by
    have := bip v a va
    rw [hB v hv] at this
    simpa using this.symm
  -- replace the edge at `a` by the edge to `v`
  obtain ⟨M', adj'⟩ : ∃ M' : SimpleGraph V, ∀ x y, M'.Adj x y ↔
      (M.Adj x y ∧ x ≠ a ∧ y ≠ a) ∨ (x = v ∧ y = a) ∨ (x = a ∧ y = v) :=
    ⟨{ Adj := fun x y => (M.Adj x y ∧ x ≠ a ∧ y ≠ a) ∨ (x = v ∧ y = a) ∨ (x = a ∧ y = v)
       symm := ⟨fun x y h => by
        rcases h with ⟨h, p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
        exacts [.inl ⟨h.symm, q, p⟩, .inr (.inr ⟨q, p⟩), .inr (.inl ⟨q, p⟩)]⟩
       loopless := ⟨fun x h => by
        rcases h with ⟨h, -, -⟩ | ⟨p, q⟩ | ⟨p, q⟩
        exacts [M.loopless.irrefl x h, va.ne (p.symm.trans q), va.ne (q.symm.trans p)]⟩ },
      fun _ _ => Iff.rfl⟩
  have va' : v ≠ a := va.ne
  have good' : M' ∈ good := by
    refine mem_filter.2 ⟨mem_univ _, fun x y h => ?_, fun x y z h1 h2 => ?_, fun w hw => ?_⟩
    · rcases (adj' _ _).1 h with ⟨h, -, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [le h, va, va.symm]
    · rcases (adj' _ _).1 h1 with ⟨k1, p1, q1⟩ | ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
        rcases (adj' _ _).1 h2 with ⟨k2, p2, q2⟩ | ⟨p2, q2⟩ | ⟨p2, q2⟩
      · exact matching _ _ _ k1 k2
      · exact absurd (p2 ▸ k1) (free _)
      · exact absurd p2 p1
      · exact absurd (p1 ▸ k2) (free _)
      · rw [q1, q2]
      · exact absurd (p1.symm.trans p2) va'
      · exact absurd p1 p2
      · exact absurd (p2.symm.trans p1) va'
      · rw [q1, q2]
    · by_cases h : w = a
      · exact ⟨v, (adj' _ _).2 (.inr (.inr ⟨h, rfl⟩))⟩
      obtain ⟨b, hb⟩ := cover w hw
      refine ⟨b, (adj' _ _).2 (.inl ⟨hb, h, fun e => ?_⟩)⟩
      have := bip w b (le hb)
      rw [e, side_a, hA w hw] at this
      exact this rfl
  refine absurd (best M' good') (not_le.2 (card_lt_card ?_))
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun b hb => ?_, fun e => ?_⟩
  · obtain ⟨bB, hb⟩ := mem_filter.1 hb
    refine mem_filter.2 ⟨bB, (adj' _ _).2 (.inl ⟨hb, fun e => ?_, fun e => ?_⟩)⟩
    · rw [e] at bB
      rw [hB a bB] at side_a
      simp at side_a
    · have : b = v := ginj bB hv (e.trans ha)
      exact free _ (this ▸ hb)
  · have h1 : v ∈ B.filter fun b => M'.Adj b (g b) :=
      mem_filter.2 ⟨hv, (adj' _ _).2 (.inr (.inl ⟨rfl, rfl⟩))⟩
    rw [← e] at h1
    exact free _ (mem_filter.1 h1).2

/-- A set whose vertices have degree `k` in a graph of maximum degree `k > 0` is matched into its
neighbourhood. -/
theorem saturate (G : SimpleGraph V) (k : ℕ) (pos : 0 < k) (le : ∀ v, (nbr G v).card ≤ k)
    (S : Finset V) (full : ∀ v ∈ S, (nbr G v).card = k) :
    ∃ g : V → V, (∀ v ∈ S, G.Adj v (g v)) ∧ Set.InjOn g S := by
  have hall : ∀ s : Finset S, s.card ≤ (s.biUnion fun v => nbr G v.1).card := by
    intro s
    set N := s.biUnion fun v => nbr G v.1 with hN
    have lower : ∑ v ∈ s, (nbr G v.1).card = s.card * k := by
      rw [sum_congr rfl fun v _ => full v.1 v.2, sum_const, smul_eq_mul]
    have swap : ∑ v ∈ s, (nbr G v.1).card = ∑ u ∈ N, (s.filter fun v => G.Adj v.1 u).card := by
      have : ∀ v ∈ s, (nbr G v.1).card = ∑ u ∈ N, if G.Adj v.1 u then 1 else 0 := by
        intro v hv
        rw [← card_filter]
        congr 1
        ext u
        simp only [mem_nbr, mem_filter, hN, mem_biUnion]
        exact ⟨fun h => ⟨⟨v, hv, h⟩, h⟩, fun h => h.2⟩
      rw [sum_congr rfl this, sum_comm]
      exact sum_congr rfl fun u _ => (card_filter _ _).symm
    have upper : ∀ u ∈ N, (s.filter fun v => G.Adj v.1 u).card ≤ k := by
      intro u _
      refine le_trans ?_ (le u)
      refine card_le_card_of_injOn (fun v => v.1) (fun v hv => ?_)
        Subtype.val_injective.injOn
      exact mem_coe.2 (mem_nbr.2 (mem_filter.1 hv).2.symm)
    have := sum_le_card_nsmul N _ k upper
    rw [← swap, lower, smul_eq_mul] at this
    exact Nat.le_of_mul_le_mul_right this pos
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  refine ⟨fun v => if h : v ∈ S then f ⟨v, h⟩ else v, fun v hv => ?_, fun a ha b hb e => ?_⟩
  · simpa [hv] using mem_nbr.1 (hf ⟨v, hv⟩)
  · have ha' : a ∈ S := ha
    have hb' : b ∈ S := hb
    simp only [dite_eq_left ha', dite_eq_left hb'] at e
    exact congrArg Subtype.val (inj e)

omit [Fintype V] in
/-- The matching given by an injective choice of neighbours on one side of a bipartite graph. -/
theorem matching_of_choice (G : SimpleGraph V) (side : V → Bool)
    (bip : ∀ a b, G.Adj a b → side a ≠ side b) (A : Finset V) (hA : ∀ a ∈ A, side a = false)
    (f : V → V) (fadj : ∀ a ∈ A, G.Adj a (f a)) (finj : Set.InjOn f A) :
    ∃ M ≤ G, Matching M ∧ ∀ a ∈ A, ∃ b, M.Adj a b := by
  have other : ∀ a ∈ A, side (f a) = true := by
    intro a ha
    have := bip a (f a) (fadj a ha)
    rw [hA a ha] at this
    simpa using this.symm
  set M : SimpleGraph V :=
    { Adj := fun x y => (x ∈ A ∧ y = f x) ∨ (y ∈ A ∧ x = f y)
      symm := ⟨fun x y h => h.symm⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨h, e⟩ | ⟨h, e⟩
        all_goals exact (fadj x h).ne e⟩ } with hM
  have adj : ∀ x y, M.Adj x y ↔ (x ∈ A ∧ y = f x) ∨ (y ∈ A ∧ x = f y) := fun _ _ => Iff.rfl
  have clash : ∀ a ∈ A, ∀ b ∈ A, a ≠ f b := fun a ha b hb e => by
    have := other b hb
    rw [← e, hA a ha] at this
    exact Bool.false_ne_true this
  refine ⟨M, fun x y h => ?_, fun x y z h1 h2 => ?_, fun a ha => ⟨f a, (adj _ _).2
    (.inl ⟨ha, rfl⟩)⟩⟩
  · rcases (adj _ _).1 h with ⟨m, e⟩ | ⟨m, e⟩
    · exact e ▸ fadj x m
    · exact e ▸ (fadj y m).symm
  · rcases (adj _ _).1 h1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
      rcases (adj _ _).1 h2 with ⟨p2, q2⟩ | ⟨p2, q2⟩
    · rw [q1, q2]
    · exact absurd q2 (clash x p1 z p2)
    · exact absurd q1 (clash x p2 y p1)
    · exact finj p1 p2 (q1.symm.trans q2)

/-! ### Kőnig's edge colouring theorem -/

/-- A colouring of the edges of `G` in which edges sharing a vertex differ. -/
def ProperEdge {C : Type*} (G : SimpleGraph V) (c : Sym2 V → C) : Prop :=
  ∀ a b d, G.Adj a b → G.Adj a d → b ≠ d → c s(a, b) ≠ c s(a, d)

/-- **Kőnig.** A bipartite graph of maximum degree at most `k` has a proper edge colouring with `k`
colours. -/
theorem konig (side : V → Bool) (k : ℕ) (G : SimpleGraph V)
    (bip : ∀ a b, G.Adj a b → side a ≠ side b) (le : ∀ v, (nbr G v).card ≤ k) :
    ∃ c : Sym2 V → Fin (k + 1), ProperEdge G c ∧ ∀ a b, G.Adj a b → c s(a, b) ≠ Fin.last k := by
  induction k generalizing G with
  | zero =>
    have none : ∀ a b, ¬G.Adj a b := fun a b h => by
      have : b ∈ nbr G a := mem_nbr.2 h
      rw [card_eq_zero.1 (Nat.le_zero.1 (le a))] at this
      exact absurd this (notMem_empty b)
    exact ⟨fun _ => 0, fun a b _ h => absurd h (none a b), fun a b h => absurd h (none a b)⟩
  | succ k ih =>
    set A := univ.filter fun v => side v = false ∧ (nbr G v).card = k + 1
    set B := univ.filter fun v => side v = true ∧ (nbr G v).card = k + 1
    obtain ⟨f, fadj, finj⟩ := saturate G (k + 1) k.succ_pos le A
      fun v hv => (mem_filter.1 hv).2.2
    obtain ⟨g, gadj, ginj⟩ := saturate G (k + 1) k.succ_pos le B
      fun v hv => (mem_filter.1 hv).2.2
    obtain ⟨M0, le0, m0, cover0⟩ := matching_of_choice G side bip A
      (fun a ha => (mem_filter.1 ha).2.1) f fadj finj
    obtain ⟨M, leM, matching, cover⟩ := combine G side bip A B
      (fun a ha => (mem_filter.1 ha).2.1) (fun a ha => (mem_filter.1 ha).2.1)
      M0 le0 m0 cover0 g gadj ginj
    have smaller : ∀ v, (nbr (G \ M) v).card ≤ k := by
      intro v
      have sub : nbr (G \ M) v ⊆ nbr G v := fun u hu => mem_nbr.2 (mem_nbr.1 hu).1
      have := card_le_card sub
      rcases (le v).lt_or_eq with h | h
      · omega
      have covered : v ∈ A ∪ B := by
        cases hs : side v
        exacts [mem_union_left _ (mem_filter.2 ⟨mem_univ _, hs, h⟩),
          mem_union_right _ (mem_filter.2 ⟨mem_univ _, hs, h⟩)]
      obtain ⟨u, hu⟩ := cover v covered
      have : (nbr (G \ M) v).card < (nbr G v).card :=
        card_lt_card ((ssubset_iff_of_subset sub).2
          ⟨u, mem_nbr.2 (leM hu), fun h => (mem_nbr.1 h).2 hu⟩)
      omega
    obtain ⟨c, proper, _⟩ := ih (G \ M) (fun a b h => bip a b h.1) smaller
    -- the colours of the rest avoid the last colour of `Fin (k + 1)`, which goes to unused
    set c' : Sym2 V → Fin (k + 1 + 1) := fun e =>
      if e ∈ M.edgeSet then (Fin.last k).castSucc else (c e).castSucc
    obtain ⟨c0, proper0, avoid⟩ := ih (G \ M) (fun a b h => bip a b h.1) smaller
    set c'' : Sym2 V → Fin (k + 1 + 1) := fun e =>
      if e ∈ M.edgeSet then (Fin.last k).castSucc else (c0 e).castSucc with hc
    refine ⟨c'', fun a b d hab had ne e => ?_, fun a b hab e => ?_⟩
    · simp only [hc, SimpleGraph.mem_edgeSet] at e
      split_ifs at e with p q q
      · exact ne (matching a b d p q)
      · exact avoid a d ⟨had, q⟩ (Fin.castSucc_injective _ e).symm
      · exact avoid a b ⟨hab, p⟩ (Fin.castSucc_injective _ e)
      · exact proper0 a b d ⟨hab, p⟩ ⟨had, q⟩ ne (Fin.castSucc_injective _ e)
    · simp only [hc] at e
      split_ifs at e <;> exact Fin.castSucc_ne_last _ e

/-! ### Greedy list colouring -/

/-- A proper colouring of `S` from the lists `L`. -/
def ListColouring {C : Type*} (K : SimpleGraph V) (L : V → Finset C) (S : Finset V)
    (f : V → C) : Prop :=
  (∀ a ∈ S, f a ∈ L a) ∧ ∀ a ∈ S, ∀ b ∈ S, K.Adj a b → f a ≠ f b

omit [Fintype V] in
/-- If every nonempty set without a greedy vertex contains a nonempty colourable set closed under
adjacency, then the whole graph is list colourable. -/
theorem greedy {C : Type*} [Nonempty C] (K : SimpleGraph V) (L : V → Finset C) (U : Finset V)
    (bad : ∀ S ⊆ U, S.Nonempty → (∀ v ∈ S, (L v).card ≤ (S.filter (K.Adj v)).card) →
      ∃ R ⊆ S, R.Nonempty ∧ (∀ a ∈ R, ∀ b ∈ S, K.Adj a b → b ∈ R) ∧ ∃ f, ListColouring K L R f) :
    ∃ f, ListColouring K L U f := by
  have main : ∀ n, ∀ S ⊆ U, S.card = n → ∃ f, ListColouring K L S f := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S SU hn
      rcases S.eq_empty_or_nonempty with rfl | ne
      · exact ⟨fun _ => Classical.arbitrary C, by simp, by simp⟩
      by_cases easy : ∃ v ∈ S, (S.filter (K.Adj v)).card < (L v).card
      · obtain ⟨v, vS, hv⟩ := easy
        obtain ⟨f, mem, proper⟩ := ih _ (hn ▸ card_erase_lt_of_mem vS) (S.erase v)
          ((erase_subset _ _).trans SU) rfl
        obtain ⟨x, xL, new⟩ : ∃ x ∈ L v, x ∉ (S.filter (K.Adj v)).image f :=
          exists_mem_notMem_of_card_lt_card (card_image_le.trans_lt hv)
        refine ⟨Function.update f v x, fun a ha => ?_, fun a ha b hb ab => ?_⟩
        · by_cases h : a = v
          · subst h
            simpa using xL
          rw [Function.update_of_ne h]
          exact mem a (mem_erase.2 ⟨h, ha⟩)
        · have free : ∀ u ∈ S, K.Adj v u → f u ≠ x := fun u uS h e =>
            new (mem_image.2 ⟨u, mem_filter.2 ⟨uS, h⟩, e⟩)
          by_cases ha' : a = v
          · subst ha'
            rw [Function.update_self, Function.update_of_ne ab.ne']
            exact (free b hb ab).symm
          by_cases hb' : b = v
          · subst hb'
            rw [Function.update_self, Function.update_of_ne ha']
            exact free a ha ab.symm
          rw [Function.update_of_ne ha', Function.update_of_ne hb']
          exact proper a (mem_erase.2 ⟨ha', ha⟩) b (mem_erase.2 ⟨hb', hb⟩) ab
      · push Not at easy
        obtain ⟨R, RS, Rne, closed, g, gmem, gproper⟩ := bad S SU ne easy
        have smaller : (S \ R).card < n := by
          rw [← hn]
          exact card_lt_card (sdiff_ssubset RS Rne)
        obtain ⟨f, mem, proper⟩ := ih _ smaller (S \ R) (sdiff_subset.trans SU) rfl
        refine ⟨fun a => if a ∈ R then g a else f a, fun a ha => ?_, fun a ha b hb ab => ?_⟩
        · dsimp only
          split_ifs with h
          exacts [gmem a h, mem a (mem_sdiff.2 ⟨ha, h⟩)]
        · dsimp only
          split_ifs with p q q
          · exact gproper a p b q ab
          · exact absurd (closed a p b hb ab) q
          · exact absurd (closed b q a ha ab.symm) p
          · exact proper a (mem_sdiff.2 ⟨ha, p⟩) b (mem_sdiff.2 ⟨hb, q⟩) ab
  exact main _ U Subset.rfl rfl

/-- A set in which every vertex has two neighbours and two colours is list colourable when the
graph is bipartite there. -/
theorem two_regular {C : Type*} [Fintype C] [Nonempty C] (K : SimpleGraph V) (L : V → Finset C)
    (χ : V → Bool) (S : Finset V) (bip : ∀ a ∈ S, ∀ b ∈ S, K.Adj a b → χ a ≠ χ b)
    (two : ∀ a ∈ S, (S.filter (K.Adj a)).card = 2) (lists : ∀ a ∈ S, (L a).card = 2)
    (ne : S.Nonempty) :
    ∃ R ⊆ S, R.Nonempty ∧ (∀ a ∈ R, ∀ b ∈ S, K.Adj a b → b ∈ R) ∧ ∃ f, ListColouring K L R f := by
  obtain ⟨s, sS⟩ := ne
  set step : V → V → Prop := fun a b => a ∈ S ∧ b ∈ S ∧ K.Adj a b
  set R := S.filter fun a => Relation.ReflTransGen step s a
  have sR : s ∈ R := mem_filter.2 ⟨sS, .refl⟩
  have closed : ∀ a ∈ R, ∀ b ∈ S, K.Adj a b → b ∈ R := by
    intro a ha b hb ab
    obtain ⟨aS, path⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨hb, path.tail ⟨aS, hb, ab⟩⟩
  have RS : R ⊆ S := filter_subset _ _
  refine ⟨R, RS, ⟨s, sR⟩, closed, ?_⟩
  by_cases equal : ∀ a ∈ R, ∀ b ∈ R, K.Adj a b → L a = L b
  · set r : C → ℕ := fun c => (Fintype.equivFin C c).val
    have rinj : Function.Injective r := fun x y h =>
      (Fintype.equivFin C).injective (Fin.val_injective h)
    have pick : ∀ a, ∃ x, a ∈ R → x ∈ L a ∧ ∀ y ∈ L a, if χ a then r x ≤ r y else r y ≤ r x := by
      intro a
      by_cases ha : a ∈ R
      · have nonempty : (L a).Nonempty := card_pos.1 (by rw [lists a (RS ha)]; omega)
        cases h : χ a
        · obtain ⟨x, hx, best⟩ := (L a).exists_max_image r nonempty
          exact ⟨x, fun _ => ⟨hx, fun y hy => by simpa using best y hy⟩⟩
        · obtain ⟨x, hx, best⟩ := (L a).exists_min_image r nonempty
          exact ⟨x, fun _ => ⟨hx, fun y hy => by simpa using best y hy⟩⟩
      · exact ⟨Classical.arbitrary C, fun h => absurd h ha⟩
    choose f hf using pick
    refine ⟨f, fun a ha => (hf a ha).1, fun a ha b hb ab e => ?_⟩
    have same := equal a ha b hb ab
    obtain ⟨y, hy, yne⟩ := exists_mem_ne (show 1 < (L a).card by rw [lists a (RS ha)]; omega) (f a)
    have h1 := (hf a ha).2 y hy
    have h2 := (hf b hb).2 y (same ▸ hy)
    rw [← e] at h2
    have := bip a (RS ha) b (RS hb) ab
    apply yne
    apply rinj
    cases p : χ a <;> cases q : χ b <;> simp [p, q] at h1 h2 this <;> omega
  push Not at equal
  obtain ⟨u, uR, v, vR, uv, differ⟩ := equal
  obtain ⟨c, cu, cv⟩ : ∃ c ∈ L u, c ∉ L v := by
    by_contra h
    push Not at h
    exact differ (eq_of_subset_of_card_le h (by rw [lists u (RS uR), lists v (RS vR)]))
  set L' : V → Finset C := fun a => if K.Adj u a then (L a).erase c else L a with hL'
  obtain ⟨f, mem, proper⟩ : ∃ f, ListColouring K L' (R.erase u) f := by
    refine greedy K L' (R.erase u) fun Q QR Qne low => ?_
    exfalso
    have QS : Q ⊆ S := QR.trans ((erase_subset _ _).trans RS)
    have uQ : u ∉ Q := fun h => (mem_erase.1 (QR h)).1 rfl
    have sub : ∀ a ∈ Q, Q.filter (K.Adj a) ⊆ (S.filter (K.Adj a)).erase u := by
      intro a _ b hb
      obtain ⟨bQ, ab⟩ := mem_filter.1 hb
      exact mem_erase.2 ⟨fun h => uQ (h ▸ bQ), mem_filter.2 ⟨QS bQ, ab⟩⟩
    have count : ∀ a ∈ Q, ((S.filter (K.Adj a)).erase u).card + (if K.Adj u a then 1 else 0) = 2 := by
      intro a ha
      by_cases h : K.Adj u a
      · have : u ∈ S.filter (K.Adj a) := mem_filter.2 ⟨RS uR, h.symm⟩
        rw [ite_eq_left h, card_erase_add_one this, two a (QS ha)]
      · have : u ∉ S.filter (K.Adj a) := fun m => h (mem_filter.1 m).2.symm
        rw [ite_eq_right h, erase_eq_of_notMem this, two a (QS ha)]
    have size : ∀ a ∈ Q, 2 ≤ (L' a).card + (if K.Adj u a then 1 else 0) := by
      intro a ha
      simp only [hL']
      split_ifs with h
      · have := pred_card_le_card_erase (s := L a) (a := c)
        rw [lists a (QS ha)] at this
        omega
      · rw [lists a (QS ha)]
    have degree : ∀ a ∈ Q, (Q.filter (K.Adj a)).card + (if K.Adj u a then 1 else 0) = 2 := by
      intro a ha
      have h1 := count a ha
      have h2 := size a ha
      have h3 := low a ha
      have h4 := card_le_card (sub a ha)
      omega
    have vQ : v ∉ Q := by
      intro h
      have h1 := low v h
      have h2 := degree v h
      rw [ite_eq_left uv] at h2
      have : (L' v).card = 2 := by
        simp only [hL', ite_eq_left uv, erase_eq_of_notMem cv, lists v (RS vR)]
      omega
    -- the remaining neighbours of `u` in `Q` would make the degree sum odd
    have even : Even (∑ a ∈ Q, (Q.filter (K.Adj a)).card) := by
      set D := (Q ×ˢ Q).filter fun p => K.Adj p.1 p.2
      have card : ∑ a ∈ Q, (Q.filter (K.Adj a)).card = D.card := by
        simp only [D, card_filter, sum_product]
      have half : ∀ (T : Finset (V × V)), (∀ p ∈ T, p.swap ∈ T) → (∀ p ∈ T, p.1 ≠ p.2) →
          Even T.card := by
        intro T
        induction T using Finset.strongInduction with
        | _ T ih =>
          intro sym irr
          rcases T.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
          · simp
          have pne : p.swap ≠ p := fun h => irr p hp (congrArg Prod.snd h)
          have m : p.swap ∈ T.erase p := mem_erase.2 ⟨pne, sym p hp⟩
          have lt : (T.erase p).erase p.swap ⊂ T :=
            (erase_ssubset m).trans (erase_ssubset hp)
          have := ih _ lt (fun q hq => by
            simp only [mem_erase] at hq ⊢
            refine ⟨fun h => hq.2.1 ?_, fun h => hq.1 ?_, sym q hq.2.2⟩
            · exact Prod.swap_injective h
            · rw [← h, Prod.swap_swap]) fun q hq => irr q (mem_of_mem_erase (mem_of_mem_erase hq))
          have h1 := card_erase_add_one m
          have h2 := card_erase_add_one hp
          rw [Nat.even_iff] at this ⊢
          omega
      rw [card]
      refine half D (fun p hp => ?_) fun p hp => (mem_filter.1 hp).2.ne
      obtain ⟨m, ab⟩ := mem_filter.1 hp
      rw [mem_product] at m
      exact mem_filter.2 ⟨mem_product.2 m.symm, ab.symm⟩
    have none : ∀ w ∈ Q, ¬K.Adj u w := by
      intro w wQ uw
      have others : Q.filter (K.Adj u) = {w} := by
        have sub2 : Q.filter (K.Adj u) ⊆ (S.filter (K.Adj u)).erase v := by
          intro b hb
          obtain ⟨bQ, ub⟩ := mem_filter.1 hb
          exact mem_erase.2 ⟨fun h => vQ (h ▸ bQ), mem_filter.2 ⟨QS bQ, ub⟩⟩
        have one : ((S.filter (K.Adj u)).erase v).card = 1 := by
          rw [card_erase_of_mem (mem_filter.2 ⟨RS vR, uv⟩), two u (RS uR)]
        refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨wQ, uw⟩, fun b hb => ?_⟩
        exact card_le_one.1 one.le b (sub2 hb) w (sub2 (mem_filter.2 ⟨wQ, uw⟩))
      have total : ∑ a ∈ Q, (Q.filter (K.Adj a)).card +
          ∑ a ∈ Q, (if K.Adj u a then 1 else 0) = 2 * Q.card := by
        rw [← sum_add_distrib, sum_congr rfl degree, sum_const, smul_eq_mul, mul_comm]
      rw [← card_filter, others, card_singleton] at total
      rw [Nat.even_iff] at even
      omega
    -- so `Q` is closed in `R`, which is connected to `u`
    have Qclosed : ∀ a ∈ Q, ∀ b ∈ S, K.Adj a b → b ∈ Q := by
      intro a ha b hb ab
      have full : Q.filter (K.Adj a) = S.filter (K.Adj a) := by
        refine eq_of_subset_of_card_le ((sub a ha).trans (erase_subset _ _)) ?_
        have := degree a ha
        rw [ite_eq_right (none a ha)] at this
        rw [two a (QS ha)]
        omega
      have : b ∈ Q.filter (K.Adj a) := full ▸ mem_filter.2 ⟨hb, ab⟩
      exact (mem_filter.1 this).1
    obtain ⟨a, ha⟩ := Qne
    have aR := (erase_subset _ _) (QR ha)
    have back : ∀ x, Relation.ReflTransGen step s x → x ∈ Q → s ∈ Q := by
      intro x path
      induction path with
      | refl => exact id
      | tail _ h ih => exact fun m => ih (Qclosed _ m _ h.1 h.2.2.symm)
    have forth : ∀ x, Relation.ReflTransGen step s x → s ∈ Q → x ∈ Q := by
      intro x path
      induction path with
      | refl => exact id
      | tail _ h ih => exact fun m => Qclosed _ (ih m) _ h.2.1 h.2.2
    exact uQ (forth u (mem_filter.1 uR).2 (back a (mem_filter.1 aR).2 ha))
  refine ⟨Function.update f u c, fun a ha => ?_, fun a ha b hb ab => ?_⟩
  · by_cases h : a = u
    · subst h
      simpa using cu
    rw [Function.update_of_ne h]
    have := mem a (mem_erase.2 ⟨h, ha⟩)
    simp only [hL'] at this
    split_ifs at this
    exacts [mem_of_mem_erase this, this]
  · have away : ∀ w ∈ R, K.Adj u w → f w ≠ c := by
      intro w wR uw e
      have := mem w (mem_erase.2 ⟨uw.ne', wR⟩)
      simp only [hL', ite_eq_left uw, e] at this
      exact notMem_erase _ _ this
    by_cases ha' : a = u
    · subst ha'
      rw [Function.update_self, Function.update_of_ne ab.ne']
      exact (away b hb ab).symm
    by_cases hb' : b = u
    · subst hb'
      rw [Function.update_self, Function.update_of_ne ha']
      exact away a ha ab.symm
    rw [Function.update_of_ne ha', Function.update_of_ne hb']
    exact proper a (mem_erase.2 ⟨ha', ha⟩) b (mem_erase.2 ⟨hb', hb⟩) ab

/-! ### The total colouring -/

/-- A total colouring: adjacent vertices, edges sharing a vertex, and an edge and its ends all get
different colours. -/
structure TotalColouring {C : Type*} (G : SimpleGraph V) (vertex : V → C) (edge : Sym2 V → C) :
    Prop where
  vertices : ∀ a b, G.Adj a b → vertex a ≠ vertex b
  edges : ProperEdge G edge
  incident : ∀ a b, G.Adj a b → edge s(a, b) ≠ vertex a

/-- The edges inside the complement of `Y`. -/
def inner (G : SimpleGraph V) (Y : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ Y ∧ b ∉ Y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

/-- The edges between `Y` and its complement. -/
def crossing (G : SimpleGraph V) (Y : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬(a ∈ Y ↔ b ∈ Y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

/-- **Total colouring from a matching certificate.** `T` holds one edge on each odd cycle of the
graph inside the complement of `Y`: its edges form a matching, their ends have two inner
neighbours, stay joined in the rest, and get the same side in a two-colouring `χ` of the rest. -/
theorem total_colouring (G : SimpleGraph V) (Y : Set V) (d : ℕ)
    (maxDegree : ∀ v, (nbr G v).card ≤ d)
    (independent : ∀ a ∈ Y, ∀ b ∈ Y, ¬G.Adj a b)
    (innerTwo : ∀ a, a ∉ Y → (nbr (inner G Y) a).card ≤ 2)
    (T : SimpleGraph V) (Tle : T ≤ inner G Y) (Tmatching : Matching T)
    (χ : V → Bool) (bip : ∀ a b, (inner G Y \ T).Adj a b → χ a ≠ χ b)
    (Tcycle : ∀ a b, T.Adj a b → (nbr (inner G Y) a).card = 2 ∧
      (inner G Y \ T).Reachable a b ∧ χ a = χ b)
    (hall : ∀ S : Finset V, (∀ y ∈ S, y ∈ Y ∧ (nbr G y).card = d ∧ 0 < d) →
      S.card ≤ (univ.filter fun x => (∀ z, ¬T.Adj x z) ∧ ∃ y ∈ S, G.Adj y x).card) :
    ∃ (vertex : V → Fin (d + 2)) (edge : Sym2 V → Fin (d + 2)), TotalColouring G vertex edge := by
  set H := inner G Y with hH
  set F := crossing G Y with hF
  set J := H \ T with hJ
  set W : V → Prop := fun a => ∃ b, T.Adj a b with hW
  have outY : ∀ a b, H.Adj a b → a ∉ Y ∧ b ∉ Y := fun a b h => h.2
  have split : ∀ a b, G.Adj a b → H.Adj a b ∨ F.Adj a b := by
    intro a b h
    by_cases p : a ∈ Y <;> by_cases q : b ∈ Y
    · exact absurd h (independent a p b q)
    · exact .inr ⟨h, fun e => q (e.1 p)⟩
    · exact .inr ⟨h, fun e => p (e.2 q)⟩
    · exact .inl ⟨h, p, q⟩
  have sum_deg : ∀ a, a ∉ Y → (nbr H a).card + (nbr F a).card ≤ d := by
    intro a ha
    have dis : Disjoint (nbr H a) (nbr F a) := disjoint_left.2 fun b hb hb' => by
      rw [mem_nbr] at hb hb'
      exact hb'.2 (iff_of_false ha hb.2.2)
    rw [← card_union_of_disjoint dis]
    refine le_trans (card_le_card fun b hb => ?_) (maxDegree a)
    rcases mem_union.1 hb with hb | hb
    exacts [mem_nbr.2 (mem_nbr.1 hb).1, mem_nbr.2 (mem_nbr.1 hb).1]
  have edge_iff : ∀ a b, G.Adj a b ↔ H.Adj a b ∨ F.Adj a b := fun a b =>
    ⟨split a b, fun h => h.elim (·.1) (·.1)⟩
  rcases Nat.eq_zero_or_pos d with d0 | dpos
  · have none : ∀ a b, ¬G.Adj a b := fun a b h => by
      have : b ∈ nbr G a := mem_nbr.2 h
      have h0 := maxDegree a
      rw [d0, Nat.le_zero, card_eq_zero] at h0
      rw [h0] at this
      exact notMem_empty b this
    exact ⟨fun _ => 0, fun _ => 0, fun a b h => absurd h (none a b),
      fun a b _ h => absurd h (none a b), fun a b h => absurd h (none a b)⟩
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  -- the ends of `T`
  have Wdeg : ∀ a, W a → (nbr H a).card = 2 := fun a ⟨b, h⟩ => (Tcycle a b h).1
  have WY : ∀ a, W a → a ∉ Y := fun a ⟨b, h⟩ => (outY a b (Tle h)).1
  have Jsub : ∀ a, nbr J a ⊆ nbr H a := fun a b hb => mem_nbr.2 (mem_nbr.1 hb).1
  have Wone : ∀ a b, T.Adj a b → (nbr J a).card = 1 := by
    intro a b h
    have : nbr J a = (nbr H a).erase b := by
      ext c
      simp only [mem_nbr, mem_erase, hJ, SimpleGraph.sdiff_adj]
      constructor
      · rintro ⟨p, q⟩
        exact ⟨fun e => q (e ▸ h), p⟩
      · rintro ⟨p, q⟩
        exact ⟨q, fun t => p (Tmatching _ _ _ t h)⟩
    rw [this, card_erase_of_mem (mem_nbr.2 (Tle h)), Wdeg a ⟨b, h⟩]
  -- the matching in the crossing edges
  set side : V → Bool := fun a => decide (a ∈ Y) with hside
  set F' : SimpleGraph V :=
    { Adj := fun a b => F.Adj a b ∧ ¬W a ∧ ¬W b
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h => F.loopless.irrefl a h.1⟩ } with hF'
  have Fbip : ∀ a b, F.Adj a b → side a ≠ side b := fun a b h e =>
    h.2 (by simpa [hside] using e)
  have Fsub : ∀ a, nbr F a ⊆ nbr G a := fun a b hb => mem_nbr.2 (mem_nbr.1 hb).1
  have Fle : ∀ a, (nbr F a).card ≤ k + 1 := fun a => (card_le_card (Fsub a)).trans (maxDegree a)
  set A := univ.filter fun a => a ∉ Y ∧ (nbr F a).card = k + 1
  set B := univ.filter fun a => a ∈ Y ∧ (nbr F a).card = k + 1
  have noW : ∀ a ∈ A, ¬W a := by
    intro a ha w
    obtain ⟨-, aY, full⟩ := mem_filter.1 ha
    have := sum_deg a aY
    have := Wdeg a w
    omega
  have YW : ∀ y ∈ Y, ¬W y := fun y hy w => WY y w hy
  have Ynbr : ∀ y ∈ Y, nbr F y = nbr G y := by
    intro y hy
    refine (Fsub y).antisymm fun b hb => ?_
    rw [mem_nbr] at hb ⊢
    exact ⟨hb, fun e => independent y hy b (e.1 hy) hb⟩
  obtain ⟨g, gadj, ginj⟩ : ∃ g : V → V, (∀ y ∈ B, F'.Adj y (g y)) ∧ Set.InjOn g B := by
    have h : ∀ s : Finset B, s.card ≤
        (s.biUnion fun y => univ.filter fun x => F'.Adj y.1 x).card := by
      intro s
      have := hall (s.image Subtype.val) fun y hy => by
        obtain ⟨y', -, rfl⟩ := mem_image.1 hy
        obtain ⟨-, yY, full⟩ := mem_filter.1 y'.2
        exact ⟨yY, Ynbr _ yY ▸ full, k.succ_pos⟩
      rw [card_image_of_injective _ Subtype.val_injective] at this
      refine this.trans (card_le_card fun x hx => ?_)
      obtain ⟨-, free, y, hy, yx⟩ := mem_filter.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
      have yY := (mem_filter.1 y'.2).2.1
      refine mem_biUnion.2 ⟨y', hy', mem_filter.2 ⟨mem_univ _, ⟨yx, fun e => ?_⟩, YW _ yY,
        fun ⟨z, h⟩ => free z h⟩⟩
      exact independent _ yY x (e.1 yY) yx
    obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 h
    refine ⟨fun y => if h : y ∈ B then f ⟨y, h⟩ else y, fun y hy => ?_, fun a ha b hb e => ?_⟩
    · simpa [hy] using (mem_filter.1 (hf ⟨y, hy⟩)).2
    · have ha' : a ∈ B := ha
      have hb' : b ∈ B := hb
      simp only [dite_eq_left ha', dite_eq_left hb'] at e
      exact congrArg Subtype.val (inj e)
  have F'bip : ∀ a b, F'.Adj a b → side a ≠ side b := fun a b h => Fbip a b h.1
  have F'nbr : ∀ a, ¬W a → a ∉ Y → nbr F' a = nbr F a := by
    intro a wa aY
    ext b
    simp only [mem_nbr]
    refine ⟨fun h => h.1, fun h => ⟨h, wa, YW b ?_⟩⟩
    by_contra bY
    exact h.2 (iff_of_false aY bY)
  have F'le : ∀ a, (nbr F' a).card ≤ k + 1 := fun a =>
    (card_le_card fun b hb => mem_nbr.2 (show F'.Adj a b from mem_nbr.1 hb).1).trans (Fle a)
  obtain ⟨f, fadj, finj⟩ := saturate F' (k + 1) k.succ_pos F'le A fun a ha => by
    have := noW a ha
    obtain ⟨-, aY, full⟩ := mem_filter.1 ha
    rw [F'nbr a this aY, full]
  obtain ⟨M0, le0, m0, cover0⟩ := matching_of_choice F' side F'bip A
    (fun a ha => by simpa [hside] using (mem_filter.1 ha).2.1) f fadj finj
  obtain ⟨M, leM, matching, cover⟩ := combine F' side F'bip A B
    (fun a ha => by simpa [hside] using (mem_filter.1 ha).2.1)
    (fun a ha => by simpa [hside] using (mem_filter.1 ha).2.1)
    M0 le0 m0 cover0 g gadj ginj
  have rest : ∀ v, (nbr (F \ M) v).card ≤ k := by
    intro v
    have sub : nbr (F \ M) v ⊆ nbr F v := fun u hu => mem_nbr.2 (mem_nbr.1 hu).1
    have := card_le_card sub
    rcases (Fle v).lt_or_eq with h | h
    · omega
    have covered : v ∈ A ∪ B := by
      by_cases hv : v ∈ Y
      exacts [mem_union_right _ (mem_filter.2 ⟨mem_univ _, hv, h⟩),
        mem_union_left _ (mem_filter.2 ⟨mem_univ _, hv, h⟩)]
    obtain ⟨u, hu⟩ := cover v covered
    have : (nbr (F \ M) v).card < (nbr F v).card :=
      card_lt_card ((ssubset_iff_of_subset sub).2
        ⟨u, mem_nbr.2 (leM hu).1, fun h => (mem_nbr.1 h).2 hu⟩)
    omega
  obtain ⟨c1, proper1, avoid1⟩ := konig side k (F \ M) (fun a b h => Fbip a b h.1) rest
  -- base colours on the crossing edges: the last one is kept for `M`
  set γ : Fin (k + 1) := Fin.last k with hγ
  set base : Sym2 V → Fin (k + 1) := fun e => if e ∈ M.edgeSet then γ else c1 e with hbase
  have base_proper : ProperEdge F base := by
    intro a b c hab hac ne e
    simp only [hbase, SimpleGraph.mem_edgeSet] at e
    split_ifs at e with p q q
    · exact ne (matching a b c p q)
    · exact avoid1 a c ⟨hac, q⟩ e.symm
    · exact avoid1 a b ⟨hab, p⟩ e
    · exact proper1 a b c ⟨hab, p⟩ ⟨hac, q⟩ ne e
  have base_W : ∀ a b, W a → F.Adj a b → base s(a, b) ≠ γ := by
    intro a b wa hab
    have : ¬M.Adj a b := fun h => (leM h).2.1 wa
    simp only [hbase, SimpleGraph.mem_edgeSet, ite_eq_right this]
    exact avoid1 a b ⟨hab, this⟩
  -- the two other colours on the inner edges outside `T`, with as many `true` as possible
  have Jbip : ∀ a b, J.Adj a b → χ a ≠ χ b := bip
  have Jdeg : ∀ a, (nbr J a).card ≤ 2 := by
    intro a
    by_cases ha : a ∈ Y
    · have : nbr J a = ∅ := eq_empty_of_forall_notMem fun b hb => (mem_nbr.1 hb).1.2.1 ha
      simp [this]
    exact (card_le_card (Jsub a)).trans (innerTwo a ha)
  obtain ⟨α, αproper⟩ : ∃ α : Sym2 V → Bool, ProperEdge J α := by
    obtain ⟨c, proper, avoid⟩ := konig χ 2 J Jbip Jdeg
    refine ⟨fun e => decide (c e = 0), fun a b c' hab hac ne e => ?_⟩
    have h1 := proper a b c' hab hac ne
    have h2 := avoid a b hab
    have h3 := avoid a c' hac
    have three : ∀ x y : Fin 3, x ≠ y → x ≠ Fin.last 2 → y ≠ Fin.last 2 →
        decide (x = 0) ≠ decide (y = 0) := by decide
    exact three _ _ h1 h2 h3 e
  obtain ⟨e, eproper, best⟩ : ∃ e : Sym2 V → Bool, ProperEdge J e ∧ ∀ e' : Sym2 V → Bool,
      ProperEdge J e' → ∑ a, ((nbr J a).filter fun b => e' s(a, b) = true).card ≤
        ∑ a, ((nbr J a).filter fun b => e s(a, b) = true).card := by
    obtain ⟨e, he, best⟩ := (univ.filter fun e : Sym2 V → Bool => ProperEdge J e).exists_max_image
      (fun e => ∑ a, ((nbr J a).filter fun b => e s(a, b) = true).card)
      ⟨α, mem_filter.2 ⟨mem_univ _, αproper⟩⟩
    exact ⟨e, (mem_filter.1 he).2, fun e' h => best e' (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  set has : Bool → V → Prop := fun t a => ∃ b, J.Adj a b ∧ e s(a, b) = t with hhas
  -- along a path of `J` the colour is determined by the side of the vertex
  have alternate : ∀ (a b : V) (p : J.Walk a b), p.IsPath → ∀ c, J.Adj a c → c ∈ p.support →
      p.snd = c → ∃ z, J.Adj b z ∧ z ∈ p.support ∧
        e s(b, z) = xor (e s(a, c)) (xor (χ a) (!χ b)) := by
    intro a b p
    induction p with
    | nil =>
      intro _ c hc mem
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at mem
      exact absurd mem hc.ne'
    | @cons a m b h q ih =>
      intro path c hc _ snd
      rw [SimpleGraph.Walk.snd_cons] at snd
      subst snd
      rw [SimpleGraph.Walk.cons_isPath_iff] at path
      cases q with
      | nil =>
        refine ⟨a, h.symm, by simp, ?_⟩
        have := Jbip _ _ h
        rw [Sym2.eq_swap]
        revert this
        cases χ a <;> cases χ m <;> simp
      | @cons _ n _ h' q' =>
        have na : n ≠ a := fun eq => path.2 (by
          rw [SimpleGraph.Walk.support_cons, ← eq]
          exact List.mem_cons_of_mem _ q'.start_mem_support)
        obtain ⟨z, bz, zq, ez⟩ := ih path.1 n h' (by simp) (by simp)
        refine ⟨z, bz, List.mem_cons_of_mem _ zq, ?_⟩
        have flip : e s(m, n) = !e s(a, m) := by
          have := eproper m a n h.symm h' na.symm
          rw [Sym2.eq_swap] at this
          revert this
          cases e s(a, m) <;> cases e s(m, n) <;> simp
        rw [ez, flip]
        have := Jbip _ _ h
        revert this
        cases χ a <;> cases χ m <;> cases χ b <;> cases e s(a, m) <;> simp
  -- the two ends of an edge of `T` see different colours, and their paths avoid other ends
  have ends : ∀ x y, T.Adj x y → ∀ z, J.Adj x z → ∃ w, J.Adj y w ∧ e s(y, w) = !e s(x, z) ∧
      z ≠ y ∧ ¬W z ∧ (∃ t, J.Adj z t ∧ e s(z, t) = !e s(x, z)) := by
    intro x y xy z xz
    obtain ⟨-, reach, side'⟩ := Tcycle x y xy
    obtain ⟨p, path⟩ := reach.exists_isPath
    have nxy : x ≠ y := xy.ne
    have only : ∀ c, J.Adj x c → c = z := fun c hc =>
      card_le_one.1 (Wone x y xy).le c (mem_nbr.2 hc) z (mem_nbr.2 xz)
    cases p with
    | nil => exact absurd rfl nxy
    | @cons _ m _ h q =>
      obtain rfl : m = z := only m h
      obtain ⟨w, yw, -, ew⟩ := alternate x y (.cons h q) path m h (by simp) (by simp)
      have flipped : e s(y, w) = !e s(x, m) := by
        rw [ew, side']
        cases χ y <;> cases e s(x, m) <;> rfl
      have zy : m ≠ y := fun eq => Jbip x m h (eq ▸ side')
      rw [SimpleGraph.Walk.cons_isPath_iff] at path
      cases q with
      | nil => exact absurd rfl zy
      | @cons _ n _ h' q' =>
        have nx : n ≠ x := fun eq => path.2 (by
          rw [SimpleGraph.Walk.support_cons, ← eq]
          exact List.mem_cons_of_mem _ q'.start_mem_support)
        have other : e s(m, n) = !e s(x, m) := by
          have := eproper m x n h.symm h' nx.symm
          rw [Sym2.eq_swap] at this
          revert this
          cases e s(x, m) <;> cases e s(m, n) <;> simp
        refine ⟨w, yw, flipped, zy, fun wz => ?_, n, h', other⟩
        obtain ⟨u, mu⟩ := wz
        exact nx.symm (card_le_one.1 (Wone m u mu).le x (mem_nbr.2 h.symm) n (mem_nbr.2 h'))
  -- the vertex lists
  set used : V → Finset (Fin (k + 1)) := fun a => (nbr F a).image fun b => base s(a, b) with hused
  set free : V → Finset (Fin (k + 1)) := fun a =>
    univ.filter fun c => c ∉ used a ∧ (W a → c ≠ γ) with hfree
  set X0 : V → Prop := fun a => W a ∧ has true a with hX0
  set L : V → Finset (Fin (k + 1) ⊕ Bool) := fun a =>
    if X0 a then {.inr false}
    else (free a).image .inl ∪ (if has false a then ∅ else {.inr false}) with hL
  set K : SimpleGraph V :=
    { Adj := fun a b => H.Adj a b ∧ ¬Disjoint (L a) (L b)
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun d => h.2 d.symm⟩⟩
      loopless := ⟨fun a h => H.loopless.irrefl a h.1⟩ } with hK
  have free_card : ∀ a, a ∉ Y → (nbr H a).card ≤ (free a).card + (if W a then 1 else 0) := by
    intro a aY
    have usedle : (used a).card ≤ (nbr F a).card := card_image_le
    have := sum_deg a aY
    by_cases wa : W a
    · have notγ : γ ∉ used a := fun h => by
        obtain ⟨b, hb, eq⟩ := mem_image.1 h
        exact base_W a b wa (mem_nbr.1 hb) eq
      have eq : free a = univ \ insert γ (used a) := by
        ext c
        simp [hfree, wa, and_comm]
      rw [ite_eq_left wa, eq, card_sdiff_of_subset (subset_univ _), card_insert_of_notMem notγ,
        card_univ, Fintype.card_fin]
      omega
    · have eq : free a = univ \ used a := by
        ext c
        simp [hfree, wa]
      rw [ite_eq_right wa, eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
  have L_card : ∀ a, a ∉ Y → ¬X0 a → (nbr H a).card + (if has false a then 0 else 1) ≤
      (L a).card + (if W a then 1 else 0) := by
    intro a aY x0
    have dis : Disjoint ((free a).image (Sum.inl : Fin (k + 1) → Fin (k + 1) ⊕ Bool))
        (if has false a then ∅ else {.inr false}) := by
      split_ifs <;> simp
    simp only [hL, ite_eq_right x0]
    rw [card_union_of_disjoint dis, card_image_of_injective _ Sum.inl_injective]
    have := free_card a aY
    split_ifs at this ⊢ <;> simp <;> omega
  -- neighbours of the precoloured ends never use their colour
  have X0far : ∀ x, X0 x → ∀ b, H.Adj x b → ¬X0 b ∧ has false b := by
    rintro x ⟨⟨y, xy⟩, z, xz, ez⟩ b xb
    obtain ⟨w, yw, ew, zy, zW, t, zt, et⟩ := ends x y xy z xz
    by_cases hb : b = y
    · subst hb
      have fy : e s(b, w) = false := by rw [ew, ez]; rfl
      refine ⟨fun h => ?_, w, yw, fy⟩
      obtain ⟨-, v, bv, ev⟩ := h
      have : v = w := card_le_one.1 (Wone b x xy.symm).le v (mem_nbr.2 bv) w (mem_nbr.2 yw)
      rw [this, fy] at ev
      exact Bool.false_ne_true ev
    · have xbJ : J.Adj x b := ⟨xb, fun t => hb (Tmatching _ _ _ t xy)⟩
      have bz : b = z := card_le_one.1 (Wone x y xy).le b (mem_nbr.2 xbJ) z (mem_nbr.2 xz)
      subst bz
      exact ⟨fun h => zW h.1, t, zt, by rw [et, ez]; rfl⟩
  have X0K : ∀ x, X0 x → ∀ b, ¬K.Adj x b := by
    intro x hx b h
    obtain ⟨nb, fb⟩ := X0far x hx b h.1
    refine h.2 (disjoint_left.2 fun c hc hc' => ?_)
    simp only [hL, ite_eq_left hx, mem_singleton] at hc
    simp only [hL, ite_eq_right nb, ite_eq_left fb, union_empty, mem_image] at hc'
    obtain ⟨c', -, eq⟩ := hc'
    rw [hc] at eq
    exact Sum.inl_ne_inr eq
  set U := univ.filter fun a => a ∉ Y
  obtain ⟨vc, vmem, vproper⟩ : ∃ f, ListColouring K L U f := by
    refine greedy K L U fun S SU Sne low' => ?_
    have low : ∀ v ∈ S, (L v).card ≤ (S.filter (K.Adj v)).card := fun v hv => by
      convert low' v hv
    have SY : ∀ a ∈ S, a ∉ Y := fun a ha => (mem_filter.1 (SU ha)).2
    have notX0 : ∀ a ∈ S, ¬X0 a := by
      intro a ha x0
      have := low a ha
      have empty : S.filter (K.Adj a) = ∅ :=
        filter_eq_empty_iff.2 fun b _ => X0K a x0 b
      rw [empty] at this
      simp [hL, x0] at this
    have degS : ∀ a ∈ S, S.filter (K.Adj a) ⊆ nbr H a := fun a _ b hb =>
      mem_nbr.2 (mem_filter.1 hb).2.1
    -- a vertex outside `T` keeps all its inner neighbours in `S`
    have whole : ∀ a ∈ S, ¬W a → has false a ∧ S.filter (K.Adj a) = nbr H a ∧
        (L a).card = (nbr H a).card := by
      intro a ha wa
      have h1 := low a ha
      have h2 := L_card a (SY a ha) (notX0 a ha)
      have h3 := card_le_card (degS a ha)
      rw [ite_eq_right wa] at h2
      have fa : has false a := by
        by_contra fa
        rw [ite_eq_right fa] at h2
        omega
      rw [ite_eq_left fa] at h2
      exact ⟨fa, eq_of_subset_of_card_le (degS a ha) (by omega), by omega⟩
    have noW : ∀ a ∈ S, ¬W a := by
      intro y yS wy
      obtain ⟨x, yx⟩ := wy
      have xy := yx.symm
      -- the partner of `y` is the precoloured end
      have x0 : X0 x := by
        obtain ⟨z, xz⟩ := card_pos.1 (by rw [Wone x y xy]; omega : 0 < (nbr J x).card)
        rw [mem_nbr] at xz
        refine ⟨⟨y, xy⟩, z, xz, ?_⟩
        by_contra h
        obtain ⟨w, yw, ew, -⟩ := ends x y xy z xz
        refine notX0 y yS ⟨⟨x, yx⟩, w, yw, ?_⟩
        rw [ew, (Bool.not_eq_true _).mp h]
        rfl
      obtain ⟨-, z, xz, ez⟩ := x0
      obtain ⟨w, yw, ew, zy, zW, -⟩ := ends x y xy z xz
      -- `y` keeps its neighbour in `J`
      have wS : w ∈ S := by
        have h1 := low y yS
        have h2 := L_card y (SY y yS) (notX0 y yS)
        rw [ite_eq_left (show W y from ⟨x, yx⟩), Wdeg y ⟨x, yx⟩] at h2
        have pos : 0 < (S.filter (K.Adj y)).card := by
          split_ifs at h2 <;> omega
        obtain ⟨u, hu⟩ := card_pos.1 pos
        obtain ⟨uS, yu⟩ := mem_filter.1 hu
        have ux : u ≠ x := fun eq => notX0 u uS (eq ▸ ⟨⟨y, xy⟩, z, xz, ez⟩)
        have yuJ : J.Adj y u := ⟨yu.1, fun t => ux (Tmatching _ _ _ t yx)⟩
        have : u = w := card_le_one.1 (Wone y x yx).le u (mem_nbr.2 yuJ) w (mem_nbr.2 yw)
        exact this ▸ uS
      -- and the set then follows `J` all the way to `x`; inner vertices of a path are not in `T`
      have inside : ∀ a m n, J.Adj m a → J.Adj m n → a ≠ n → ¬W m := by
        rintro a m n ma mn an ⟨u, mu⟩
        exact an (card_le_one.1 (Wone m u mu).le a (mem_nbr.2 ma) n (mem_nbr.2 mn))
      have next : ∀ a ∈ S, ¬W a → ∀ m, J.Adj a m → m ∈ S := by
        intro a aS wa m h
        have mm : m ∈ nbr H a := mem_nbr.2 h.1
        rw [← (whole a aS wa).2.1] at mm
        exact (mem_filter.1 mm).1
      have follow : ∀ (a b : V) (q : J.Walk a b), q.IsPath → a ∈ S → ¬W a → b ∈ S := by
        intro a b q
        induction q with
        | nil => exact fun _ h _ => h
        | @cons a m b h q ih =>
          intro path aS wa
          have mS := next a aS wa m h
          rw [SimpleGraph.Walk.cons_isPath_iff] at path
          cases q with
          | nil => exact mS
          | @cons _ n _ h' q' =>
            refine ih path.1 mS (inside a m n h.symm h' fun an => path.2 ?_)
            rw [SimpleGraph.Walk.support_cons, an]
            exact List.mem_cons_of_mem _ q'.start_mem_support
      obtain ⟨p, path⟩ := (Tcycle y x yx).2.1.exists_isPath
      refine notX0 x ?_ ⟨⟨y, xy⟩, z, xz, ez⟩
      cases p with
      | nil => exact absurd rfl yx.ne
      | @cons _ m _ h q =>
        have mw : m = w := card_le_one.1 (Wone y x yx).le m (mem_nbr.2 h) w (mem_nbr.2 yw)
        have mS : m ∈ S := mw ▸ wS
        rw [SimpleGraph.Walk.cons_isPath_iff] at path
        cases q with
        | nil => exact mS
        | @cons _ n _ h' q' =>
          refine follow _ _ _ path.1 mS (inside y m n h.symm h' fun yn => path.2 ?_)
          rw [SimpleGraph.Walk.support_cons, yn]
          exact List.mem_cons_of_mem _ q'.start_mem_support
    obtain ⟨s, sS⟩ := Sne
    have Hin : ∀ a ∈ S, S.filter (K.Adj a) = nbr H a := fun a ha => (whole a ha (noW a ha)).2.1
    have Hcl : ∀ a ∈ S, ∀ b, H.Adj a b → b ∈ S ∧ K.Adj a b := by
      intro a ha b hb
      have : b ∈ S.filter (K.Adj a) := Hin a ha ▸ mem_nbr.2 hb
      exact mem_filter.1 this
    have HJ : ∀ a ∈ S, ∀ b, H.Adj a b → J.Adj a b := fun a ha b hb =>
      ⟨hb, fun t => noW a ha ⟨b, t⟩⟩
    -- by maximality every vertex of `S` also sees `true`
    have htrue : ∀ a ∈ S, has true a := by
      by_contra h
      push Not at h
      obtain ⟨a0, a0S, none⟩ := h
      set e' : Sym2 V → Bool := fun t => if (∀ v ∈ t, v ∈ S) then !e t else e t with he'
      have in_iff : ∀ a b, J.Adj a b → ((∀ v ∈ s(a, b), v ∈ S) ↔ a ∈ S) := by
        intro a b ab
        refine ⟨fun h => h a (Sym2.mem_mk_left _ _), fun ha v hv => ?_⟩
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        exacts [ha, (Hcl a ha _ ab.1).1]
      have val : ∀ a b, J.Adj a b → e' s(a, b) = if a ∈ S then !e s(a, b) else e s(a, b) := by
        intro a b ab
        simp only [he', in_iff a b ab]
      have proper' : ProperEdge J e' := by
        intro a b c ab ac ne h
        rw [val a b ab, val a c ac] at h
        have := eproper a b c ab ac ne
        split_ifs at h
        exacts [this (Bool.not_inj h), this h]
      have count : ∀ a ∈ S, ((nbr J a).filter fun b => e s(a, b) = true).card ≤
          ((nbr J a).filter fun b => e' s(a, b) = true).card := by
        intro a ha
        have one : ((nbr J a).filter fun b => e s(a, b) = true).card ≤ 1 := by
          refine card_le_one.2 fun b hb c hc => ?_
          rw [mem_filter, mem_nbr] at hb hc
          by_contra ne
          exact eproper a b c hb.1 hc.1 ne (hb.2.trans hc.2.symm)
        obtain ⟨b, ab, eb⟩ := (whole a ha (noW a ha)).1
        have pos : 0 < ((nbr J a).filter fun b => e' s(a, b) = true).card := by
          refine card_pos.2 ⟨b, mem_filter.2 ⟨mem_nbr.2 ab, ?_⟩⟩
          rw [val a b ab, ite_eq_left ha, eb]
          rfl
        omega
      refine absurd (best e' proper') (not_le.2 (sum_lt_sum (fun a _ => ?_) ⟨a0, mem_univ _, ?_⟩))
      · by_cases ha : a ∈ S
        · exact count a ha
        refine le_of_eq (congrArg card (filter_congr fun b hb => ?_))
        rw [val a b (mem_nbr.1 hb), ite_eq_right ha]
      · have zero : ((nbr J a0).filter fun b => e s(a0, b) = true) = ∅ :=
          filter_eq_empty_iff.2 fun b hb eb => none ⟨b, mem_nbr.1 hb, eb⟩
        obtain ⟨b, ab, eb⟩ := (whole a0 a0S (noW a0 a0S)).1
        rw [zero, card_empty]
        refine card_pos.2 ⟨b, mem_filter.2 ⟨mem_nbr.2 ab, ?_⟩⟩
        rw [val a0 b ab, ite_eq_left a0S, eb]
        rfl
    have two : ∀ a ∈ S, (nbr H a).card = 2 := by
      intro a ha
      refine le_antisymm (innerTwo a (SY a ha)) ?_
      obtain ⟨b, ab, eb⟩ := htrue a ha
      obtain ⟨c, ac, ec⟩ := (whole a ha (noW a ha)).1
      have bc : b ≠ c := fun h => by
        rw [h, ec] at eb
        exact Bool.false_ne_true eb
      exact one_lt_card.2 ⟨b, mem_nbr.2 ab.1, c, mem_nbr.2 ac.1, bc⟩
    refine two_regular K L χ S (fun a ha b _ h => Jbip a b (HJ a ha b h.1))
      (fun a ha => by
        have : (S.filter (K.Adj a)).card = 2 := by rw [Hin a ha, two a ha]
        convert this) (fun a ha => ?_) ⟨s, sS⟩
    rw [(whole a ha (noW a ha)).2.2, two a ha]
  -- assemble the colouring
  set enc : Fin (k + 1) ⊕ Bool ≃ Fin (k + 1 + 2) :=
    ((Equiv.refl _).sumCongr finTwoEquiv.symm).trans finSumFinEquiv
  set vcol : V → Fin (k + 1) ⊕ Bool := fun a => if a ∈ Y then .inr true else vc a with hvcol
  set ecol : Sym2 V → Fin (k + 1) ⊕ Bool := fun t =>
    if t ∈ F.edgeSet then .inl (base t)
    else if t ∈ T.edgeSet then .inl γ else .inr (e t) with hecol
  have inU : ∀ a, a ∉ Y → a ∈ U := fun a ha => mem_filter.2 ⟨mem_univ _, ha⟩
  have vlist : ∀ a, a ∉ Y → vc a ∈ L a := fun a ha => vmem a (inU a ha)
  -- the colours a vertex outside `Y` can have
  have vshape : ∀ a, a ∉ Y → vc a ≠ .inr true ∧
      (∀ b, F.Adj a b → vc a ≠ .inl (base s(a, b))) ∧ (W a → vc a ≠ .inl γ) ∧
      (∀ b, J.Adj a b → vc a ≠ .inr (e s(a, b))) := by
    intro a aY
    have h := vlist a aY
    simp only [hL] at h
    split_ifs at h with x0 fa
    · rw [mem_singleton] at h
      refine ⟨by rw [h]; simp, fun b _ => by rw [h]; simp, fun _ => by rw [h]; simp,
        fun b ab eq => ?_⟩
      rw [h, Sum.inr.injEq] at eq
      obtain ⟨⟨y, ay⟩, z, az, ez⟩ := x0
      have : b = z := card_le_one.1 (Wone a y ay).le b (mem_nbr.2 ab) z (mem_nbr.2 az)
      rw [this, ez] at eq
      exact Bool.false_ne_true eq
    · rw [union_empty, mem_image] at h
      obtain ⟨c, hc, eq⟩ := h
      obtain ⟨-, unused, notγ⟩ := mem_filter.1 hc
      refine ⟨by rw [← eq]; simp, fun b ab h' => ?_, fun wa h' => ?_, fun b _ => by rw [← eq]; simp⟩
      · rw [← eq, Sum.inl.injEq] at h'
        exact unused (mem_image.2 ⟨b, mem_nbr.2 ab, h'.symm⟩)
      · rw [← eq, Sum.inl.injEq] at h'
        exact notγ wa h'
    · rcases mem_union.1 h with h | h
      · obtain ⟨c, hc, eq⟩ := mem_image.1 h
        obtain ⟨-, unused, notγ⟩ := mem_filter.1 hc
        refine ⟨by rw [← eq]; simp, fun b ab h' => ?_, fun wa h' => ?_,
          fun b _ => by rw [← eq]; simp⟩
        · rw [← eq, Sum.inl.injEq] at h'
          exact unused (mem_image.2 ⟨b, mem_nbr.2 ab, h'.symm⟩)
        · rw [← eq, Sum.inl.injEq] at h'
          exact notγ wa h'
      · rw [mem_singleton] at h
        refine ⟨by rw [h]; simp, fun b _ => by rw [h]; simp, fun _ => by rw [h]; simp,
          fun b ab eq => ?_⟩
        rw [h, Sum.inr.injEq] at eq
        exact fa ⟨b, ab, eq.symm⟩
  have eF : ∀ a b, F.Adj a b → ecol s(a, b) = .inl (base s(a, b)) := fun a b h => by
    simp only [hecol, SimpleGraph.mem_edgeSet, ite_eq_left h]
  have notF : ∀ a b, H.Adj a b → ¬F.Adj a b := fun a b h f => f.2 (iff_of_false h.2.1 h.2.2)
  have eT : ∀ a b, T.Adj a b → ecol s(a, b) = .inl γ := fun a b h => by
    simp only [hecol, SimpleGraph.mem_edgeSet, ite_eq_right (notF a b (Tle h)), ite_eq_left h]
  have eJ : ∀ a b, J.Adj a b → ecol s(a, b) = .inr (e s(a, b)) := fun a b h => by
    simp only [hecol, SimpleGraph.mem_edgeSet, ite_eq_right (notF a b h.1), ite_eq_right h.2]
  have kinds : ∀ a b, G.Adj a b → F.Adj a b ∨ T.Adj a b ∨ J.Adj a b := by
    intro a b h
    rcases split a b h with h | h
    · by_cases t : T.Adj a b
      exacts [.inr (.inl t), .inr (.inr ⟨h, t⟩)]
    exact .inl h
  refine ⟨fun a => enc (vcol a), fun t => enc (ecol t),
    fun a b ab h => ?_, fun a b c ab ac ne h => ?_, fun a b ab h => ?_⟩
  · have h := enc.injective h
    simp only [hvcol] at h
    split_ifs at h with p q q
    · exact independent a p b q ab
    · exact (vshape b q).1 h.symm
    · exact (vshape a p).1 h
    · have Hab : H.Adj a b := ⟨ab, p, q⟩
      have Kab : K.Adj a b := ⟨Hab, fun dis => disjoint_left.1 dis (vlist a p) (h ▸ vlist b q)⟩
      exact vproper a (inU a p) b (inU b q) Kab h
  · have h := enc.injective h
    rcases kinds a b ab with p | p | p <;> rcases kinds a c ac with q | q | q
    · rw [eF a b p, eF a c q] at h
      exact base_proper a b c p q ne (Sum.inl.inj h)
    · rw [eF a b p, eT a c q] at h
      exact base_W a b ⟨c, q⟩ p (Sum.inl.inj h)
    · rw [eF a b p, eJ a c q] at h
      exact Sum.inl_ne_inr h
    · rw [eT a b p, eF a c q] at h
      exact base_W a c ⟨b, p⟩ q (Sum.inl.inj h).symm
    · exact ne (Tmatching a b c p q)
    · rw [eT a b p, eJ a c q] at h
      exact Sum.inl_ne_inr h
    · rw [eJ a b p, eF a c q] at h
      exact Sum.inr_ne_inl h
    · rw [eJ a b p, eT a c q] at h
      exact Sum.inr_ne_inl h
    · rw [eJ a b p, eJ a c q] at h
      exact eproper a b c p q ne (Sum.inr.inj h)
  · have h := enc.injective h
    simp only [hvcol] at h
    split_ifs at h with p
    · have bY : b ∉ Y := fun q => independent a p b q ab
      have Fab : F.Adj a b := ⟨ab, fun eq => bY (eq.1 p)⟩
      rw [eF a b Fab] at h
      exact Sum.inl_ne_inr h
    · rcases kinds a b ab with q | q | q
      · rw [eF a b q] at h
        exact (vshape a p).2.1 b q h.symm
      · rw [eT a b q] at h
        exact (vshape a p).2.2.1 ⟨b, q⟩ h.symm
      · rw [eJ a b q] at h
        exact (vshape a p).2.2.2 b q h.symm

/-- **No odd cycles.** If the graph inside the complement of `Y` is bipartite, the matching
condition holds by itself. -/
theorem of_bipartite (G : SimpleGraph V) (Y : Set V) (d : ℕ)
    (maxDegree : ∀ v, (nbr G v).card ≤ d)
    (independent : ∀ a ∈ Y, ∀ b ∈ Y, ¬G.Adj a b)
    (innerTwo : ∀ a, a ∉ Y → (nbr (inner G Y) a).card ≤ 2)
    (χ : V → Bool) (bip : ∀ a b, (inner G Y).Adj a b → χ a ≠ χ b) :
    ∃ (vertex : V → Fin (d + 2)) (edge : Sym2 V → Fin (d + 2)), TotalColouring G vertex edge := by
  refine total_colouring G Y d maxDegree independent innerTwo ⊥ bot_le
    (fun _ _ _ h => h.elim) χ (fun a b h => bip a b h.1) (fun _ _ h => h.elim) fun S full => ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · exact Nat.zero_le _
  obtain ⟨g, gadj, ginj⟩ := saturate G d (full s hs).2.2 maxDegree S fun v hv => (full v hv).2.1
  refine card_le_card_of_injOn g (fun y hy => ?_) ginj
  simp only [mem_coe, mem_filter, mem_univ, true_and]
  exact ⟨fun _ h => h, y, hy, gadj y hy⟩

end

end TotalColouringMatching
