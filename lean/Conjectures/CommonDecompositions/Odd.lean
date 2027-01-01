import Conjectures.CommonDecompositions.Lower
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Odd components and the upper bound up to `n - 1` edges (Section 5)

`oddNum G` is the least number of vertices of odd load over all ways of assigning each edge of
`G` to one of its ends. It equals the number of components with an odd number of edges
(`oddNum_eq_oddComponents`).
-/

namespace CommonDecompositions

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

set_option linter.unusedSectionVars false

/-- Parts of prescribed types give a common decomposition. -/
lemma Can.of_types {ι : Type*} [Fintype ι] {F : Set (Finset (Sym2 V))}
    (T : (ι → Finset (Sym2 V)) → Prop)
    (h : ∀ G ∈ F, ∃ P, Splits G P ∧ T P)
    (hT : ∀ P P', T P → T P' → ∀ i, Iso (P i) (P' i)) : Can F (Fintype.card ι) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨G₀, hG₀⟩
  · exact Can.of_fintype (fun _ => ∅) (fun G hG => absurd hG (Set.notMem_empty _))
  obtain ⟨P₀, -, hP₀⟩ := h G₀ hG₀
  refine Can.of_fintype P₀ fun G hG => ?_
  obtain ⟨P, hP, hPT⟩ := h G hG
  exact ⟨P, hP, hT _ _ hP₀ hPT⟩

/-! ### Assignments of edges to ends -/

def IsOwner (G : Finset (Sym2 V)) (f : Sym2 V → V) : Prop := ∀ e ∈ G, f e ∈ e

def load (G : Finset (Sym2 V)) (f : Sym2 V → V) (v : V) : ℕ := (G.filter (f · = v)).card

def oddSet (G : Finset (Sym2 V)) (f : Sym2 V → V) : Finset V := univ.filter fun v => Odd (load G f v)

noncomputable def oddNum (G : Finset (Sym2 V)) : ℕ :=
  sInf {k | ∃ f, IsOwner G f ∧ (oddSet G f).card = k}

lemma exists_owner [Nonempty V] (G : Finset (Sym2 V)) : ∃ f, IsOwner G f := by
  have : ∀ e : Sym2 V, ∃ v, v ∈ e := fun e => by
    induction e with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  choose f hf using this
  exact ⟨f, fun e _ => hf e⟩

lemma exists_optimal [Nonempty V] (G : Finset (Sym2 V)) :
    ∃ f, IsOwner G f ∧ (oddSet G f).card = oddNum G := by
  obtain ⟨f, hf⟩ := exists_owner G
  exact Nat.sInf_mem (s := {k | ∃ f, IsOwner G f ∧ (oddSet G f).card = k}) ⟨_, f, hf, rfl⟩

lemma oddNum_le {G : Finset (Sym2 V)} {f : Sym2 V → V} (hf : IsOwner G f) :
    oddNum G ≤ (oddSet G f).card :=
  Nat.sInf_le ⟨f, hf, rfl⟩

lemma sum_load (G : Finset (Sym2 V)) (f : Sym2 V → V) : ∑ v, load G f v = G.card :=
  (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

def IsCherry (P : Finset (Sym2 V)) : Prop := P.card = 2 ∧ Loopless P ∧ ∃ v, ∀ e ∈ P, v ∈ e

/-- Cherries at the vertices of an assignment use everything except one edge per odd vertex. -/
lemma exists_cherries {G : Finset (Sym2 V)} (hG : Loopless G) {f : Sym2 V → V}
    (hf : IsOwner G f) :
    ∃ C : Finset (Finset (Sym2 V)), (∀ c ∈ C, IsCherry c ∧ c ⊆ G) ∧
      (C : Set (Finset (Sym2 V))).Pairwise Disjoint ∧ 2 * C.card + (oddSet G f).card = G.card := by
  induction G using Finset.strongInduction with
  | _ G ih =>
  by_cases h : ∃ v, 2 ≤ load G f v
  · obtain ⟨v, hv⟩ := h
    obtain ⟨c, hc, hc2⟩ := exists_subset_card_eq hv
    have hcG : c ⊆ G := hc.trans (filter_subset _ _)
    have hcv : ∀ e ∈ c, f e = v := fun e he => (mem_filter.1 (hc he)).2
    have hne : G \ c ≠ G := by
      intro h'
      obtain ⟨e, he⟩ := card_pos.1 (show 0 < c.card by omega)
      have : e ∈ G \ c := by rw [h']; exact hcG he
      exact (mem_sdiff.1 this).2 he
    obtain ⟨C, hC, hCd, hCc⟩ := ih (G \ c) (lt_of_le_of_ne sdiff_subset hne)
      (hG.mono sdiff_subset) (fun e he => hf e (mem_sdiff.1 he).1)
    have hcC : c ∉ C := by
      intro h'
      obtain ⟨e, he⟩ := card_pos.1 (show 0 < c.card by omega)
      exact (mem_sdiff.1 ((hC c h').2 he)).2 he
    have hodd : oddSet (G \ c) f = oddSet G f := by
      refine filter_congr fun w _ => ?_
      have : load (G \ c) f w + (c.filter (f · = w)).card = load G f w := by
        unfold load
        rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
          sdiff_union_of_subset hcG]
      have h2 : Even (c.filter (f · = w)).card := by
        by_cases hw : v = w
        · rw [filter_true_of_mem fun e he => (hcv e he).trans hw, hc2]
          exact even_two
        · rw [filter_false_of_mem fun e he h => hw ((hcv e he).symm.trans h), card_empty]
          exact Even.zero
      rw [← this, Nat.odd_add]
      exact (iff_true_right h2).symm
    refine ⟨insert c C, ?_, ?_, ?_⟩
    · intro d hd
      rcases mem_insert.1 hd with rfl | hd
      · exact ⟨⟨hc2, hG.mono hcG, v, fun e he => hcv e he ▸ hf e (hcG he)⟩, hcG⟩
      · exact ⟨(hC d hd).1, (hC d hd).2.trans sdiff_subset⟩
    · rw [coe_insert]
      refine hCd.insert fun d hd _ => ?_
      have : Disjoint c d := disjoint_of_subset_right (hC d hd).2 disjoint_sdiff
      exact ⟨this, this.symm⟩
    · rw [card_insert_of_notMem hcC, ← hodd]
      have := card_sdiff_add_card_eq_card hcG
      omega
  · push Not at h
    refine ⟨∅, by simp, by simp, ?_⟩
    rw [card_empty, mul_zero, zero_add, ← sum_load G f, oddSet, card_filter]
    refine sum_congr rfl fun v _ => ?_
    have := h v
    rcases Nat.lt_succ_iff.1 this |>.lt_or_eq with h1 | h1
    · rw [show load G f v = 0 by omega]; simp
    · rw [h1]; simp

lemma oddNum_parity [Nonempty V] {G : Finset (Sym2 V)} (hG : Loopless G) :
    ∃ k, 2 * k + oddNum G = G.card := by
  obtain ⟨f, hf, hfo⟩ := exists_optimal G
  obtain ⟨C, -, -, hC⟩ := exists_cherries hG hf
  exact ⟨C.card, hfo ▸ hC⟩

lemma oddNum_le_add [Nonempty V] {G G' : Finset (Sym2 V)} (h : G ⊆ G') :
    oddNum G ≤ oddNum G' + (G' \ G).card := by
  obtain ⟨f, hf, hfo⟩ := exists_optimal G'
  refine (oddNum_le fun e he => hf e (h he)).trans ?_
  rw [← hfo]
  have hsub : oddSet G f ⊆ oddSet G' f ∪ (G' \ G).image f := by
    intro v hv
    rw [mem_union]
    by_cases hv' : v ∈ (G' \ G).image f
    · exact Or.inr hv'
    left
    have : load G' f v = load G f v := by
      unfold load
      congr 1
      ext e
      simp only [mem_filter]
      refine ⟨fun ⟨he, hfe⟩ => ⟨?_, hfe⟩, fun ⟨he, hfe⟩ => ⟨h he, hfe⟩⟩
      by_contra heG
      exact hv' (mem_image.2 ⟨e, mem_sdiff.2 ⟨he, heG⟩, hfe⟩)
    unfold oddSet at hv ⊢
    rw [mem_filter] at hv ⊢
    exact ⟨mem_univ _, this ▸ hv.2⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-! ### Flipping along a walk -/

/-- The graph on `V` with edge set `G`. -/
abbrev gr (G : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (G : Set (Sym2 V))

lemma load_cast (G : Finset (Sym2 V)) (f : Sym2 V → V) (v : V) :
    (load G f v : ZMod 2) = ∑ e ∈ G, if f e = v then 1 else 0 := by
  rw [load, card_filter]
  push_cast
  rfl

lemma exists_flip {G : Finset (Sym2 V)} {u v : V} (w : (gr G).Walk u v) {f : Sym2 V → V}
    (hf : IsOwner G f) :
    ∃ f', IsOwner G f' ∧ ∀ x, (load G f' x : ZMod 2) =
      load G f x + (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  induction w generalizing f with
  | nil =>
    refine ⟨f, hf, fun x => ?_⟩
    rw [add_assoc, two, add_zero]
  | @cons a b c hab w ih =>
    rw [SimpleGraph.fromEdgeSet_adj, mem_coe] at hab
    obtain ⟨he, hne⟩ := hab
    set o : V := if f s(a, b) = a then b else a with ho
    set g := Function.update f s(a, b) o with hg
    have hfe : f s(a, b) = a ∨ f s(a, b) = b := Sym2.mem_iff.1 (hf _ he)
    have hgo : IsOwner G g := by
      intro e he'
      by_cases h : e = s(a, b)
      · subst h
        rw [hg, Function.update_self, ho]
        split <;> simp
      · rw [hg, Function.update_of_ne h]
        exact hf e he'
    have hload : ∀ x, (load G g x : ZMod 2) =
        load G f x + (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
      intro x
      rw [load_cast, load_cast, ← sum_erase_add _ _ he, ← sum_erase_add _ _ he]
      have h1 : ∑ e ∈ G.erase s(a, b), (if g e = x then (1 : ZMod 2) else 0) =
          ∑ e ∈ G.erase s(a, b), if f e = x then (1 : ZMod 2) else 0 :=
        sum_congr rfl fun e he' => by
          rw [hg, Function.update_of_ne (mem_erase.1 he').1]
      have h2 : (if g s(a, b) = x then (1 : ZMod 2) else 0) =
          (if f s(a, b) = x then 1 else 0) + (if x = a then 1 else 0) +
            (if x = b then 1 else 0) := by
        rw [hg, Function.update_self, ho]
        have hba := hne.symm
        have key : ∀ y : V, y = a ∨ y = b →
            (if (if y = a then b else a) = x then (1 : ZMod 2) else 0) =
              (if y = x then 1 else 0) + (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
          intro y hy
          rcases eq_or_ne x a with hxa | hxa
          · have hxb : x ≠ b := hxa ▸ hne
            rcases hy with hy | hy <;> simp [hy, hxa, hne, hne.symm, two]
          rcases eq_or_ne x b with hxb | hxb
          · rcases hy with hy | hy <;> simp [hy, hxb, hne, hne.symm, two]
          · rcases hy with hy | hy <;>
              simp [hy, hxa, hxb, hxa.symm, hxb.symm, hne.symm]
        exact key _ hfe
      rw [h1, h2]
      ring
    obtain ⟨f', hf', h'⟩ := ih hgo
    refine ⟨f', hf', fun x => ?_⟩
    rw [h' x, hload x]
    have := two (if x = b then 1 else 0)
    linear_combination this

/-- In an optimal assignment distinct odd vertices lie in distinct components. -/
lemma not_reachable_of_optimal {G : Finset (Sym2 V)} {f : Sym2 V → V} (hf : IsOwner G f)
    (hopt : (oddSet G f).card = oddNum G) {u v : V} (hu : u ∈ oddSet G f) (hv : v ∈ oddSet G f)
    (huv : u ≠ v) : ¬ (gr G).Reachable u v := by
  rintro ⟨w⟩
  obtain ⟨f', hf', h⟩ := exists_flip w hf
  have hsub : oddSet G f' ⊂ oddSet G f := by
    have hmem : ∀ (g : Sym2 V → V) x, x ∈ oddSet G g ↔ (load G g x : ZMod 2) = 1 := by
      intro g x
      rw [ZMod.natCast_eq_one_iff_odd]
      simp [oddSet]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hu1 := (hmem _ _).1 hu
    have hv1 := (hmem _ _).1 hv
    have hu' : u ∉ oddSet G f' := by
      rw [hmem, h u, hu1, ite_eq_left rfl, ite_eq_right huv, add_zero, h11]
      decide
    refine (ssubset_iff_of_subset fun x hx => ?_).2 ⟨u, hu, hu'⟩
    rcases eq_or_ne x u with rfl | hxu
    · exact hu
    rcases eq_or_ne x v with rfl | hxv
    · exact hv
    rw [hmem] at hx ⊢
    rwa [h x, ite_eq_right hxu, ite_eq_right hxv, add_zero, add_zero] at hx
  have := card_lt_card hsub
  have := oddNum_le hf'
  omega

/-- The number of components with an odd number of edges. -/
noncomputable def oddComponents (G : Finset (Sym2 V)) : ℕ := by
  classical
  exact (univ.filter fun c : (gr G).ConnectedComponent =>
    Odd (G.filter fun e => ∀ v ∈ e, (gr G).connectedComponentMk v = c).card).card

theorem oddNum_eq_oddComponents [Nonempty V] (G : Finset (Sym2 V)) :
    oddNum G = oddComponents G := by
  classical
  obtain ⟨f, hf, hopt⟩ := exists_optimal G
  set cm := (gr G).connectedComponentMk with hcm
  have hedge : ∀ e ∈ G, ∀ a ∈ e, ∀ b ∈ e, cm a = cm b := by
    intro e he a ha b hb
    rcases eq_or_ne a b with rfl | hab
    · rfl
    refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)
    rw [SimpleGraph.fromEdgeSet_adj, mem_coe, ← (Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩]
    exact ⟨he, hab⟩
  have hE : ∀ c, (G.filter fun e => ∀ v ∈ e, cm v = c).card =
      ∑ v ∈ univ.filter (cm · = c), load G f v := by
    intro c
    have h1 : (G.filter fun e => ∀ v ∈ e, cm v = c) = G.filter fun e => cm (f e) = c := by
      refine filter_congr fun e he => ⟨fun h => h _ (hf e he), fun h v hv => ?_⟩
      rw [hedge e he v hv _ (hf e he), h]
    rw [h1, card_eq_sum_card_fiberwise (f := f) (t := univ.filter (cm · = c))
      (fun e he => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩)]
    refine sum_congr rfl fun v hv => ?_
    unfold load
    rw [filter_filter]
    congr 1
    refine filter_congr fun e _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [h]
    exact (mem_filter.1 hv).2
  have hpar : ∀ c, Odd (G.filter fun e => ∀ v ∈ e, cm v = c).card ↔
      ∃ v ∈ oddSet G f, cm v = c := by
    intro c
    rw [hE, odd_sum_iff_odd_card_odd]
    have : (univ.filter (cm · = c)).filter (fun v => Odd (load G f v)) =
        (oddSet G f).filter (cm · = c) := by
      rw [oddSet, filter_filter, filter_filter]
      exact filter_congr fun v _ => and_comm
    rw [this]
    have hle : ((oddSet G f).filter (cm · = c)).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      rw [mem_filter] at ha hb
      by_contra hab
      exact not_reachable_of_optimal hf hopt ha.1 hb.1 hab
        (SimpleGraph.ConnectedComponent.exact (ha.2.trans hb.2.symm))
    constructor
    · intro h
      obtain ⟨v, hv⟩ := card_pos.1 h.pos
      exact ⟨v, (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩
    · rintro ⟨v, hv, hvc⟩
      have : 0 < ((oddSet G f).filter (cm · = c)).card := card_pos.2 ⟨v, mem_filter.2 ⟨hv, hvc⟩⟩
      rw [show ((oddSet G f).filter (cm · = c)).card = 1 by omega]
      exact odd_one
  have himg : (univ.filter fun c => Odd (G.filter fun e => ∀ v ∈ e, cm v = c).card) =
      (oddSet G f).image cm := by
    ext c
    rw [mem_filter, mem_image, hpar]
    simp
  have hinj : Set.InjOn cm (oddSet G f) := fun a ha b hb h => by
    by_contra hab
    exact not_reachable_of_optimal hf hopt ha hb hab (SimpleGraph.ConnectedComponent.exact h)
  rw [← hopt, ← card_image_of_injOn hinj, ← himg]
  unfold oddComponents
  congr

/-- Inequality (5), both directions: `(m - o(G))/2` is the maximum number of edge disjoint
cherries. -/
theorem max_cherries [Nonempty V] {G : Finset (Sym2 V)} (hG : Loopless G) :
    IsGreatest {k | ∃ C : Finset (Finset (Sym2 V)), (∀ c ∈ C, IsCherry c ∧ c ⊆ G) ∧
      (C : Set (Finset (Sym2 V))).Pairwise Disjoint ∧ C.card = k}
      ((G.card - oddNum G) / 2) := by
  obtain ⟨f, hf, hfo⟩ := exists_optimal G
  constructor
  · obtain ⟨C, hC, hCd, hCc⟩ := exists_cherries hG hf
    exact ⟨C, hC, hCd, by omega⟩
  · rintro k ⟨C, hC, hCd, rfl⟩
    set R := G \ C.biUnion id with hR
    have hsub : C.biUnion id ⊆ G := biUnion_subset.2 fun c hc => (hC c hc).2
    have hRcard : R.card + 2 * C.card = G.card := by
      have h1 : (C.biUnion id).card = 2 * C.card := by
        rw [card_biUnion (show (C : Set (Finset (Sym2 V))).PairwiseDisjoint id from hCd)]
        exact (sum_const_nat (m := 2) (fun c hc => (hC c hc).1.1)).trans (mul_comm _ _)
      rw [hR, ← h1]
      exact card_sdiff_add_card_eq_card hsub
    have : ∀ c ∈ C, ∃ v, ∀ e ∈ c, v ∈ e := fun c hc => (hC c hc).1.2.2
    choose! w hw using this
    set g : Sym2 V → V := fun e => if h : ∃ c ∈ C, e ∈ c then w h.choose else f e with hg
    have hgc : ∀ c ∈ C, ∀ e ∈ c, g e = w c := by
      intro c hc e he
      have hex : ∃ c ∈ C, e ∈ c := ⟨c, hc, he⟩
      have : hex.choose = c := by
        by_contra hne
        exact disjoint_left.1 (hCd hex.choose_spec.1 hc hne) hex.choose_spec.2 he
      simp only [hg, dite_eq_left hex, this]
    have hgR : ∀ e ∈ R, g e = f e := by
      intro e he
      rw [hR, mem_sdiff, mem_biUnion] at he
      exact dite_eq_right he.2
    have hgo : IsOwner G g := by
      intro e he
      by_cases h : ∃ c ∈ C, e ∈ c
      · obtain ⟨c, hc, hec⟩ := h
        rw [hgc c hc e hec]
        exact hw c hc e hec
      · have : g e = f e := dite_eq_right h
        rw [this]
        exact hf e he
    have hodd : oddSet G g ⊆ R.image g := by
      intro v hv
      by_contra hvR
      rw [oddSet, mem_filter] at hv
      have h1 : G.filter (g · = v) = (C.filter (w · = v)).biUnion id := by
        ext e
        rw [mem_filter, mem_biUnion]
        constructor
        · rintro ⟨he, hge⟩
          by_cases h : e ∈ C.biUnion id
          · obtain ⟨c, hc, hec⟩ := mem_biUnion.1 h
            exact ⟨c, mem_filter.2 ⟨hc, (hgc c hc e hec).symm.trans hge⟩, hec⟩
          · exact absurd (mem_image.2 ⟨e, mem_sdiff.2 ⟨he, h⟩, hge⟩) hvR
        · rintro ⟨c, hc, hec⟩
          rw [mem_filter] at hc
          exact ⟨(hC c hc.1).2 hec, (hgc c hc.1 e hec).trans hc.2⟩
      have h2 : load G g v = 2 * (C.filter (w · = v)).card := by
        rw [load, h1, card_biUnion (show (C.filter (w · = v) : Set (Finset (Sym2 V))).PairwiseDisjoint id from
            hCd.mono (coe_subset.2 (filter_subset _ _)))]
        exact (sum_const_nat (m := 2) (fun c hc => (hC c (mem_filter.1 hc).1).1.1)).trans
          (mul_comm _ _)
      exact Nat.not_odd_iff_even.2 (h2 ▸ even_two_mul _) hv.2
    have := (oddNum_le hgo).trans ((card_le_card hodd).trans card_image_le)
    omega

/-! ### The largest odd count (inequality (6)) -/

lemma choose_two_merge (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a.choose 2 + b.choose 2 ≤ 1 + (a + b - 2).choose 2 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  have key : ∀ x y : ℕ, (2 + x).choose 2 + (2 + y).choose 2 ≤ 1 + (2 + x + y).choose 2 := by
    intro x y
    induction y with
    | zero => simp [add_comm]
    | succ y ih =>
      have h1 : (2 + (y + 1)).choose 2 = (2 + y).choose 2 + (2 + y) := by
        rw [show 2 + (y + 1) = (2 + y) + 1 by ring, Nat.choose_succ_succ', Nat.choose_one_right,
          add_comm]
      have h2 : (2 + x + (y + 1)).choose 2 = (2 + x + y).choose 2 + (2 + x + y) := by
        rw [show 2 + x + (y + 1) = (2 + x + y) + 1 by ring, Nat.choose_succ_succ',
          Nat.choose_one_right, add_comm]
      omega
  rw [show 2 + x + (2 + y) - 2 = 2 + x + y by omega]
  exact key x y

lemma sum_choose_two_le {ι : Type*} (s : Finset ι) (x : ι → ℕ) (y : ℕ) (hx : ∀ i ∈ s, 2 ≤ x i)
    (hy : 2 ≤ y) :
    ∑ i ∈ s, (x i).choose 2 + y.choose 2 ≤ s.card + (y + ∑ i ∈ s, (x i - 2)).choose 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := ih fun i hi => hx i (mem_insert_of_mem hi)
    have h2 := hx a (mem_insert_self _ _)
    have h3 := choose_two_merge (x a) (y + ∑ i ∈ s, (x i - 2)) h2 (by omega)
    rw [sum_insert ha, sum_insert ha, card_insert_of_notMem ha,
      show y + (x a - 2 + ∑ i ∈ s, (x i - 2)) = x a + (y + ∑ i ∈ s, (x i - 2)) - 2 by omega]
    omega

/-- Inequality (6): the conditions satisfied by a positive number `t` of odd components. -/
theorem oddNum_conditions [Nonempty V] {G : Finset (Sym2 V)} (hG : Loopless G)
    (ht : 0 < oddNum G) :
    2 * oddNum G ≤ Fintype.card V ∧
      G.card ≤ (oddNum G - 1) + (Fintype.card V - 2 * (oddNum G - 1)).choose 2 := by
  classical
  obtain ⟨f, hf, hopt⟩ := exists_optimal G
  set S := oddSet G f with hS
  set comp : V → Finset V := fun v => univ.filter ((gr G).Reachable v) with hcomp
  have hdisj : (S : Set V).PairwiseDisjoint comp := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro x hxa hxb
    exact not_reachable_of_optimal hf hopt ha hb hab
      ((mem_filter.1 hxa).2.trans (mem_filter.1 hxb).2.symm)
  have hedge : ∀ e ∈ G, ∀ a ∈ e, ∀ b ∈ e, (gr G).Reachable a b := by
    intro e he a ha b hb
    rcases eq_or_ne a b with rfl | hab
    · exact .rfl
    refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.fromEdgeSet_adj, mem_coe, ← (Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩]
    exact ⟨he, hab⟩
  have htwo : ∀ v ∈ S, 2 ≤ (comp v).card := by
    intro v hv
    have hodd : Odd (load G f v) := (mem_filter.1 hv).2
    obtain ⟨e, he⟩ := card_pos.1 (show 0 < (G.filter (f · = v)).card from hodd.pos)
    rw [mem_filter] at he
    have hve : v ∈ e := he.2 ▸ hf e he.1
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 hve
    have hvy : v ≠ y := fun h => hG e he.1 (by rw [hy, h]; rfl)
    refine one_lt_card.2 ⟨v, mem_filter.2 ⟨mem_univ _, .rfl⟩, y, mem_filter.2 ⟨mem_univ _, ?_⟩,
      hvy⟩
    exact hedge e he.1 v hve y (hy ▸ Sym2.mem_mk_right _ _)
  have hn : 2 * S.card ≤ Fintype.card V := by
    have h1 := card_biUnion hdisj
    have h2 := card_le_univ (S.biUnion comp)
    have h3 := card_nsmul_le_sum S (fun v => (comp v).card) 2 htwo
    rw [smul_eq_mul] at h3
    omega
  refine ⟨hopt ▸ hn, ?_⟩
  obtain ⟨s₀, hs₀⟩ := card_pos.1 (show 0 < S.card by omega)
  set S' := S.erase s₀ with hS'
  set R := univ \ S'.biUnion comp with hR
  have hS'c : S'.card = oddNum G - 1 := by rw [hS', card_erase_of_mem hs₀, hopt]
  have hdisj' : (S' : Set V).PairwiseDisjoint comp :=
    hdisj.subset (coe_subset.2 (erase_subset _ _))
  have hRsum : R.card + ∑ v ∈ S', (comp v).card = Fintype.card V := by
    rw [← card_biUnion hdisj', hR]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  have hR2 : 2 ≤ R.card := by
    refine (htwo s₀ hs₀).trans (card_le_card fun x hx => ?_)
    refine mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩
    obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 h
    rw [hS', mem_erase] at hb
    exact disjoint_left.1 (hdisj hs₀ hb.2 hb.1.symm) hx hxb
  have within : ∀ A : Finset V, (G.filter fun e => ∀ v ∈ e, v ∈ A).card ≤ A.card.choose 2 := by
    intro A
    rw [← Sym2.card_image_offDiag]
    refine card_le_card fun e he => ?_
    rw [mem_filter] at he
    induction e with
    | _ a b =>
      refine mem_image.2 ⟨(a, b), mem_offDiag.2 ⟨?_, ?_, ?_⟩, rfl⟩
      · exact he.2 _ (Sym2.mem_mk_left _ _)
      · exact he.2 _ (Sym2.mem_mk_right _ _)
      · exact fun h => hG _ he.1 (Sym2.mk_isDiag_iff.2 h)
  have hcover : G ⊆ (S'.biUnion fun v => G.filter fun e => ∀ x ∈ e, x ∈ comp v) ∪
      G.filter fun e => ∀ x ∈ e, x ∈ R := by
    intro e he
    rw [mem_union, mem_biUnion]
    by_cases h : ∀ x ∈ e, x ∈ R
    · exact Or.inr (mem_filter.2 ⟨he, h⟩)
    push Not at h
    obtain ⟨x, hx, hxR⟩ := h
    have : x ∈ S'.biUnion comp := by
      by_contra hc
      exact hxR (mem_sdiff.2 ⟨mem_univ _, hc⟩)
    obtain ⟨v, hv, hxv⟩ := mem_biUnion.1 this
    refine Or.inl ⟨v, hv, mem_filter.2 ⟨he, fun y hy => mem_filter.2 ⟨mem_univ _, ?_⟩⟩⟩
    exact (mem_filter.1 hxv).2.trans (hedge e he x hx y hy)
  have hGc : G.card ≤ ∑ v ∈ S', (comp v).card.choose 2 + R.card.choose 2 :=
    (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_biUnion_le.trans (sum_le_sum fun v _ => within _)) (within _)))
  have h2' : ∀ v ∈ S', 2 ≤ (comp v).card := fun v hv => htwo v (erase_subset _ _ hv)
  refine hGc.trans ((sum_choose_two_le S' _ _ h2' hR2).trans ?_)
  have h4 : ∑ v ∈ S', ((comp v).card - 2) + 2 * S'.card = ∑ v ∈ S', (comp v).card := by
    have : ∀ v ∈ S', (comp v).card - 2 + 2 = (comp v).card := fun v hv => by
      have := h2' v hv; omega
    rw [← sum_congr rfl this, sum_add_distrib, sum_const, smul_eq_mul, mul_comm 2]
  rw [hS'c] at h4 ⊢
  exact Nat.add_le_add_left (Nat.choose_le_choose 2 (by omega)) _

/-- Inequality (7), upper half: a graph with `n - 1` edges has at most `2Q - n + 1` odd
components. -/
lemma oddNum_le_Q {n : ℕ} (hn : 10 ^ 6 ≤ n) {G : Finset (Sym2 (Fin n))} (hG : Loopless G)
    (hm : G.card = n - 1) : oddNum G + n ≤ 2 * Q n + 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hQ := Q_large hn
  rcases Nat.eq_zero_or_pos (oddNum G) with h0 | h0
  · omega
  obtain ⟨h2t, hcap⟩ := oddNum_conditions hG h0
  obtain ⟨k, hk⟩ := oddNum_parity hG
  rw [Fintype.card_fin] at h2t hcap
  set t := oddNum G with ht
  set h := n - 2 * (t - 1) with hh
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hcap' : n + h ≤ h * (h - 1) + 2 := by
    rw [Nat.choose_two_right] at hcap
    have := Nat.div_mul_le_self (h * (h - 1)) 2
    omega
  have h2 : 2 ≤ h := by omega
  have hsq : Real.sqrt (n - 1) ≤ h - 1 := by
    rw [Real.sqrt_le_left]
    · have c : (n : ℝ) + h ≤ h * (h - 1) + 2 := by
        have := (Nat.cast_le (α := ℝ)).2 hcap'
        push_cast [Nat.cast_sub (show 1 ≤ h by omega)] at this
        linarith
      nlinarith
    · have : (2 : ℝ) ≤ h := by exact_mod_cast h2
      linarith
  have hlt : 3 * n < h + 4 * Q n + 4 := by
    have := (Q_spec (n := n) (by omega)).2
    have h' : (3 * n : ℝ) < h + 4 * Q n + 4 := by linarith
    exact_mod_cast h'
  have hQ1 := four_Q_le (n := n) (by omega)
  omega

/-! ### Up to `n - 1` edges -/

lemma exists_extension {n m : ℕ} (hn : 3 ≤ n) {G : Finset (Sym2 (Fin n))} (hG : Loopless G)
    (hm : G.card ≤ m) (hm' : m ≤ n - 1) :
    ∃ G', G ⊆ G' ∧ Loopless G' ∧ G'.card = m := by
  set K := (univ : Finset (Fin n)).offDiag.image fun p => s(p.1, p.2) with hK
  have hKc : K.card = n.choose 2 := by
    refine (Sym2.card_image_offDiag (univ : Finset (Fin n))).trans ?_
    rw [card_univ, Fintype.card_fin]
  have hGK : G ⊆ K := by
    intro e he
    induction e with
    | _ a b =>
      exact mem_image.2 ⟨(a, b), mem_offDiag.2 ⟨mem_univ _, mem_univ _,
        fun h => hG _ he (Sym2.mk_isDiag_iff.2 h)⟩, rfl⟩
  have hbig : n - 1 ≤ n.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos, mul_comm n]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨G', h1, h2, h3⟩ := exists_subsuperset_card_eq hGK hm (by omega : m ≤ K.card)
  refine ⟨G', h1, fun e he => ?_, h3⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.1 (h2 he)
  rw [Sym2.mk_isDiag_iff]
  exact (mem_offDiag.1 hp).2.2

/-- Section 5: with at most `n - 1` edges, `max (0, m - Q)` two-edge stars and single edges. -/
lemma split_small {n m : ℕ} (hn : 10 ^ 6 ≤ n) (hm : m ≤ n - 1) {G : Finset (Sym2 (Fin n))}
    (hG : Loopless G) (hGm : G.card = m) :
    ∃ P : Fin (m - Q n) ⊕ Fin (m - 2 * (m - Q n)) → Finset (Sym2 (Fin n)),
      Splits G P ∧ (∀ i, IsCherry (P (Sum.inl i))) ∧
        ∀ i, (P (Sum.inr i)).card = 1 ∧ Loopless (P (Sum.inr i)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hQ := Q_large hn
  set k := m - Q n with hk
  obtain ⟨G', hsub, hG', hm'⟩ := exists_extension (m := n - 1) (by omega) hG (hGm ▸ hm) le_rfl
  have h1 := oddNum_le_add hsub
  have h2 := oddNum_le_Q hn hG' hm'
  have h3 := card_sdiff_add_card_eq_card hsub
  obtain ⟨C, hC, hCd, hCc⟩ := (max_cherries hG).1
  obtain ⟨p, hp⟩ := oddNum_parity hG
  obtain ⟨C', hC', hC'c⟩ := exists_subset_card_eq (show k ≤ C.card by omega)
  set R := G \ C'.biUnion id with hR
  have hsubC : C'.biUnion id ⊆ G := biUnion_subset.2 fun c hc => (hC c (hC' hc)).2
  have hRc : R.card = m - 2 * k := by
    have h4 : (C'.biUnion id).card = 2 * k := by
      rw [card_biUnion (show (C' : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint id from hCd.mono (coe_subset.2 hC'))]
      rw [← hC'c, mul_comm]
      exact sum_const_nat (m := 2) (fun c hc => (hC c (hC' hc)).1.1)
    rw [hR, card_sdiff_of_subset hsubC, h4, hGm]
  let e₁ := (C'.equivFinOfCardEq hC'c).symm
  let e₂ := (R.equivFinOfCardEq hRc).symm
  refine ⟨Sum.elim (fun i => (e₁ i).1) (fun i => {(e₂ i).1}), ⟨?_, fun e => ?_⟩, ?_, ?_⟩
  · have hmix : ∀ i j, Disjoint (e₁ i).1 {(e₂ j).1} := fun i j => by
      rw [disjoint_singleton_right]
      intro h
      exact (mem_sdiff.1 (e₂ j).2).2 (mem_biUnion.2 ⟨_, (e₁ i).2, h⟩)
    rintro (i | i) (j | j) hij <;> simp only [Function.onFun, Sum.elim_inl, Sum.elim_inr]
    · refine hCd (hC' (e₁ i).2) (hC' (e₁ j).2) fun h => hij ?_
      rw [e₁.injective (Subtype.ext h)]
    · exact hmix i j
    · exact (hmix j i).symm
    · rw [disjoint_singleton]
      exact fun h => hij (by rw [e₂.injective (Subtype.ext h)])
  · constructor
    · intro he
      by_cases h : e ∈ C'.biUnion id
      · obtain ⟨c, hc, hec⟩ := mem_biUnion.1 h
        exact ⟨Sum.inl (e₁.symm ⟨c, hc⟩), by simpa using hec⟩
      · exact ⟨Sum.inr (e₂.symm ⟨e, mem_sdiff.2 ⟨he, h⟩⟩), by simp⟩
    · rintro ⟨i | i, hi⟩
      · exact hsubC (mem_biUnion.2 ⟨_, (e₁ i).2, hi⟩)
      · rw [Sum.elim_inr, mem_singleton] at hi
        exact hi ▸ (mem_sdiff.1 (e₂ i).2).1
  · exact fun i => (hC _ (hC' (e₁ i).2)).1
  · intro i
    refine ⟨card_singleton _, fun z hz => ?_⟩
    rw [Sum.elim_inr, mem_singleton] at hz
    exact hz ▸ hG _ (mem_sdiff.1 (e₂ i).2).1

lemma can_small {n m : ℕ} (hn : 10 ^ 6 ≤ n) (hm : m ≤ n - 1) :
    Can {G : Finset (Sym2 (Fin n)) | Loopless G ∧ G.card = m} (Q n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hQ := Q_large hn
  set k := m - Q n with hk
  have : Can {G : Finset (Sym2 (Fin n)) | Loopless G ∧ G.card = m}
      (Fintype.card (Fin k ⊕ Fin (m - 2 * k))) := by
    refine Can.of_types (fun P => (∀ i, IsCherry (P (Sum.inl i))) ∧
      ∀ i, (P (Sum.inr i)).card = 1 ∧ Loopless (P (Sum.inr i))) ?_ ?_
    · rintro G ⟨hG, hGm⟩
      exact split_small hn hm hG hGm
    · rintro P P' ⟨h1, h2⟩ ⟨h1', h2'⟩ (i | i)
      · obtain ⟨c, l, v, hv⟩ := h1 i
        obtain ⟨c', l', v', hv'⟩ := h1' i
        exact star_iso hv l hv' l' (c.trans c'.symm)
      · obtain ⟨a, ha⟩ := card_eq_one.1 (h2 i).1
        obtain ⟨b, hb⟩ := card_eq_one.1 (h2' i).1
        refine matching_iso ⟨(h2 i).2, ?_⟩ ⟨(h2' i).2, ?_⟩ ((h2 i).1.trans (h2' i).1.symm)
        · intro x hx y hy _ _ _
          rw [ha, mem_singleton] at hx hy
          rw [hx, hy]
        · intro x hx y hy _ _ _
          rw [hb, mem_singleton] at hx hy
          rw [hx, hy]
  refine this.mono ?_
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

end CommonDecompositions
