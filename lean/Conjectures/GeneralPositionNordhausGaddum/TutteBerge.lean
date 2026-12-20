import Conjectures.GeneralPositionNordhausGaddum.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# The Tutte–Berge barrier from Tutte's theorem

If `J[S]` has no matching covering `2m ≤ |S|` vertices, then some `A ⊆ S` leaves at least
`|A| + |S| - 2m + 2` odd components in `J[S \ A]`. This is derived from Mathlib's Tutte theorem
applied to `J[S]` joined with `|S| - 2m` universal vertices.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `J[S]` joined with `d` universal vertices. -/
def tbGraph (J : SimpleGraph V) (S : Finset V) (d : ℕ) : SimpleGraph (S ⊕ Fin d) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => J.Adj a b
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun x y h => by
    rcases x with a | i <;> rcases y with b | j <;> simp_all [J.adj_comm]
    exact fun h' => h h'.symm⟩
  loopless := ⟨fun x h => by rcases x with a | i <;> simp_all⟩

variable {J : SimpleGraph V}

@[simp] lemma tbGraph_inl_inl {S : Finset V} {d : ℕ} {a b : S} :
    (tbGraph J S d).Adj (Sum.inl a) (Sum.inl b) ↔ J.Adj a b := Iff.rfl
@[simp] lemma tbGraph_inl_inr {S : Finset V} {d : ℕ} {a : S} {i : Fin d} :
    (tbGraph J S d).Adj (Sum.inl a) (Sum.inr i) := trivial
@[simp] lemma tbGraph_inr_inl {S : Finset V} {d : ℕ} {a : S} {i : Fin d} :
    (tbGraph J S d).Adj (Sum.inr i) (Sum.inl a) := trivial
@[simp] lemma tbGraph_inr_inr {S : Finset V} {d : ℕ} {i j : Fin d} :
    (tbGraph J S d).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := Iff.rfl

/-- A perfect matching of the auxiliary graph yields a matching of `J[S]` missing at most `d`
vertices. -/
lemma matching_of_tbGraph {S : Finset V} {d : ℕ} (M : (tbGraph J S d).Subgraph)
    (hM : M.IsPerfectMatching) :
    ∃ N, IsMatchingOn J S N ∧ S.card ≤ (covered N S).card + d := by
  rw [Subgraph.isPerfectMatching_iff] at hM
  let N : SimpleGraph V :=
    { Adj := fun a b => ∃ (ha : a ∈ S) (hb : b ∈ S), M.Adj (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩)
      symm := ⟨fun a b ⟨ha, hb, h⟩ => ⟨hb, ha, h.symm⟩⟩
      loopless := ⟨fun a ⟨ha, _, h⟩ => (tbGraph J S d).loopless.1 _ h.adj_sub⟩ }
  have hN : IsMatchingOn J S N := by
    refine ⟨fun a b ⟨ha, hb, h⟩ => h.adj_sub, fun a b ⟨ha, _, _⟩ => ha,
      fun a b c ⟨ha, hb, h1⟩ ⟨_, hc, h2⟩ => ?_⟩
    obtain ⟨w, _, hw⟩ := hM (Sum.inl ⟨a, ha⟩)
    have := (hw _ h1).trans (hw _ h2).symm
    simpa using this
  refine ⟨N, hN, ?_⟩
  -- the uncovered vertices of `S` are matched to distinct universal vertices
  let p : V → Option (S ⊕ Fin d) := fun a =>
    if ha : a ∈ S then some (hM (Sum.inl ⟨a, ha⟩)).choose else none
  have hp : ∀ a (ha : a ∈ S), M.Adj (Sum.inl ⟨a, ha⟩) ((hM (Sum.inl ⟨a, ha⟩)).choose) :=
    fun a ha => (hM (Sum.inl ⟨a, ha⟩)).choose_spec.1
  have hunc : S.filter (fun a => a ∉ covered N S) ⊆ S := filter_subset _ _
  have hcard : (S.filter (fun a => a ∉ covered N S)).card ≤ d := by
    have := card_le_card_of_injOn p (s := S.filter (fun a => a ∉ covered N S)) (t := ((univ : Finset (Fin d)).map
      Function.Embedding.inr).map ⟨some, Option.some_injective _⟩) ?_ ?_
    · simpa using this
    · intro a ha
      simp only [coe_filter, Set.mem_ofPred_eq] at ha
      obtain ⟨haS, hacov⟩ := ha
      simp only [p, haS, ↓reduceDIte, coe_map, Set.mem_image, mem_coe, mem_univ,
        true_and, Function.Embedding.inr_apply, Function.Embedding.coeFn_mk, Option.some.injEq]
      rcases h : (hM (Sum.inl ⟨a, haS⟩)).choose with b | i
      · exfalso; apply hacov
        refine mem_covered.mpr ⟨haS, b, haS, b.2, ?_⟩
        have := hp a haS; rw [h] at this; exact this
      · exact ⟨Sum.inr i, ⟨i, rfl⟩, rfl⟩
    · intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
      simp only [p, ha.1, hb.1, ↓reduceDIte, Option.some.injEq] at hab
      have h1 := hp a ha.1
      have h2 := hp b hb.1
      rw [hab] at h1
      obtain ⟨w, _, hw⟩ := hM ((hM (Sum.inl ⟨b, hb.1⟩)).choose)
      have := (hw _ h1.symm).trans (hw _ h2.symm).symm
      simpa using this
  have h1 := card_filter_add_card_filter_not (s := S) (fun a => a ∈ covered N S)
  have h2 : S.filter (fun a => a ∈ covered N S) = covered N S := by
    ext a; rw [mem_filter, mem_covered]; tauto
  rw [h2] at h1
  omega

/-- **Tutte–Berge barrier.** If no matching of `J[S]` covers `2m ≤ |S|` vertices, then some
`A ⊆ S` leaves at least `|A| + |S| - 2m + 2` odd components of `J[S \ A]`. -/
theorem exists_barrier (S : Finset V) (m : ℕ) (hm : 2 * m ≤ S.card)
    (hno : ∀ M, IsMatchingOn J S M → (covered M S).card < 2 * m) :
    ∃ A ⊆ S, A.card + S.card + 2 ≤ (oddComps J (S \ A)).card + 2 * m := by
  set d := S.card - 2 * m with hd
  set H := tbGraph J S d with hH
  have hnoPM : ¬ ∃ M : H.Subgraph, M.IsPerfectMatching := by
    rintro ⟨M, hM⟩
    obtain ⟨N, hN, hc⟩ := matching_of_tbGraph M hM
    have := hno N hN; omega
  rw [tutte] at hnoPM
  push Not at hnoPM
  obtain ⟨u, hu⟩ := hnoPM
  unfold IsTutteViolator at hu
  set H' := ((⊤ : H.Subgraph).deleteVerts u).coe with hH'
  have hverts : ∀ x, x ∈ ((⊤ : H.Subgraph).deleteVerts u).verts ↔ x ∉ u := by
    intro x; simp
  have hadj' : ∀ x y : ((⊤ : H.Subgraph).deleteVerts u).verts, H'.Adj x y ↔ H.Adj x.1 y.1 := by
    intro x y
    simp only [hH', Subgraph.coe, Subgraph.deleteVerts_adj, Subgraph.top_adj, Subgraph.verts_top,
      Set.mem_univ, true_and]
    exact ⟨fun h => h.2.2, fun h => ⟨(hverts x.1).mp x.2, (hverts y.1).mp y.2, h⟩⟩
  -- parity of the number of odd components
  have hpar := (odd_ncard_oddComponents (G := H')).not
  have hcardH' : Nat.card (((⊤ : H.Subgraph).deleteVerts u).verts) + u.ncard = S.card + d := by
    have h1 : ((⊤ : H.Subgraph).deleteVerts u).verts = uᶜ := by
      ext x; simp
    rw [h1, Nat.card_coe_set_eq, add_comm, Set.ncard_add_ncard_compl, Nat.card_sum]
    simp
  have hdS : S.card + d = 2 * S.card - 2 * m := by omega
  by_cases hall : ∀ i : Fin d, Sum.inr i ∈ u
  · -- the barrier `A`
    set A₀ := (univ : Finset S).filter (fun a => (Sum.inl a : S ⊕ Fin d) ∈ u) with hA₀
    set A := A₀.map (Function.Embedding.subtype _) with hA
    have hAS : A ⊆ S := by
      intro v hv; simp only [hA, mem_map] at hv; obtain ⟨a, _, rfl⟩ := hv; exact a.2
    have hAmem : ∀ v (hv : v ∈ S), v ∈ A ↔ (Sum.inl ⟨v, hv⟩ : S ⊕ Fin d) ∈ u := by
      intro v hv; simp only [hA, hA₀, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro h; exact ⟨⟨v, hv⟩, h, rfl⟩
    have hun : u.ncard = A.card + d := by
      have hset : u = ↑(A₀.map Function.Embedding.inl ∪ (univ : Finset (Fin d)).map
          Function.Embedding.inr) := by
        ext x
        simp only [coe_union, coe_map, Set.mem_union, Set.mem_image, mem_coe, hA₀, mem_filter,
          mem_univ, true_and, Function.Embedding.inl_apply, Function.Embedding.inr_apply]
        rcases x with a | i
        · simp
        · simp [hall i]
      rw [hset, Set.ncard_coe_finset, card_union_of_disjoint, card_map, card_map, hA, card_map,
        card_univ, Fintype.card_fin]
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx hx'
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨i, _, h⟩ := hx'
      cases h
    refine ⟨A, hAS, ?_⟩
    set T := S \ A with hT
    -- every vertex of `H'` comes from `T`
    have hY : ∀ y : ((⊤ : H.Subgraph).deleteVerts u).verts, ∃ w, ∃ hw : w ∈ S,
        y.1 = Sum.inl ⟨w, hw⟩ := by
      intro y
      rcases h : y.1 with a | i
      · exact ⟨a.1, a.2, rfl⟩
      · exfalso; have := (hverts _).mp y.2; rw [h] at this; exact this (hall i)
    let pr : ((⊤ : H.Subgraph).deleteVerts u).verts → V := fun y => (hY y).choose
    have hpr : ∀ y, ∃ hw : pr y ∈ S, y.1 = Sum.inl ⟨pr y, hw⟩ := fun y => (hY y).choose_spec
    have hprT : ∀ y, pr y ∈ T := by
      intro y
      obtain ⟨hw, he⟩ := hpr y
      refine mem_sdiff.mpr ⟨hw, fun hA' => ?_⟩
      have := (hverts _).mp y.2
      rw [he] at this
      exact this ((hAmem _ hw).mp hA')
    let emb : ∀ w, w ∈ T → ((⊤ : H.Subgraph).deleteVerts u).verts := fun w hw =>
      ⟨Sum.inl ⟨w, (mem_sdiff.mp hw).1⟩, (hverts _).mpr (fun h =>
        (mem_sdiff.mp hw).2 ((hAmem w _).mpr h))⟩
    have hpremb : ∀ w hw, pr (emb w hw) = w := by
      intro w hw
      obtain ⟨_, he⟩ := hpr (emb w hw)
      simp only [emb, Sum.inl.injEq] at he
      exact (congrArg Subtype.val he).symm
    have hembpr : ∀ y, emb (pr y) (hprT y) = y := by
      intro y
      obtain ⟨hw, he⟩ := hpr y
      apply Subtype.ext
      simp only [emb]; rw [he]
    have hadjpr : ∀ y y', H'.Adj y y' → J.Adj (pr y) (pr y') := by
      intro y y' h
      rw [hadj'] at h
      obtain ⟨_, he⟩ := hpr y
      obtain ⟨_, he'⟩ := hpr y'
      rw [he, he'] at h
      exact h
    have hadjemb : ∀ w hw w' hw', J.Adj w w' → H'.Adj (emb w hw) (emb w' hw') := by
      intro w hw w' hw' h
      rw [hadj']; exact h
    have hreach1 : ∀ y y', H'.Reachable y y' → ReachIn J T (pr y) (pr y') := by
      intro y y' h
      rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact ih.tail ⟨hprT _, hprT _, hadjpr _ _ hbc⟩
    have hreach2 : ∀ w (hw : w ∈ T) w', ReachIn J T w w' → ∀ hw' : w' ∈ T,
        H'.Reachable (emb w hw) (emb w' hw') := by
      intro w hw w' h
      induction h with
      | refl => intro _; rfl
      | tail hab hbc ih =>
        intro hc
        exact (ih hbc.1).trans (hadjemb _ hbc.1 _ hc hbc.2.2).reachable
    -- the map from components of `H'` to components of `J[T]`
    let Φ : H'.ConnectedComponent → Finset V := fun c =>
      T.filter (fun w => ∃ hw : w ∈ T, H'.connectedComponentMk (emb w hw) = c)
    have hΦ : ∀ y, Φ (H'.connectedComponentMk y) = compOf J T (pr y) := by
      intro y
      ext w
      simp only [Φ, mem_filter, mem_compOf]
      constructor
      · rintro ⟨hw, _, he⟩
        refine ⟨hw, ?_⟩
        have := hreach1 _ _ (ConnectedComponent.exact he.symm)
        rwa [hpremb] at this
      · rintro ⟨hw, hr⟩
        refine ⟨hw, hw, ConnectedComponent.sound ?_⟩
        have := hreach2 _ (hprT y) w hr hw
        rw [hembpr] at this
        exact this.symm
    have hΦcard : ∀ c : H'.ConnectedComponent, (Φ c).card = c.supp.ncard := by
      intro c
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_congr (fun w hw => emb w (mem_filter.mp hw).1)
      · intro w hw
        obtain ⟨_, he⟩ := (mem_filter.mp hw).2
        exact he
      · intro a b ha hb h
        have := congrArg pr h
        simpa only [hpremb] using this
      · intro y hy
        refine ⟨pr y, ?_, hembpr y⟩
        exact mem_filter.mpr ⟨hprT y, hprT y, by rw [hembpr]; exact hy⟩
    have hΦinj : Function.Injective Φ := by
      intro c c' h
      induction c using ConnectedComponent.ind with
      | h y =>
        have hmem : pr y ∈ Φ (H'.connectedComponentMk y) := by
          rw [hΦ]; exact self_mem_compOf (hprT y)
        rw [h] at hmem
        obtain ⟨_, he⟩ := (mem_filter.mp hmem).2
        rw [hembpr] at he
        exact he
    have hle : H'.oddComponents.ncard ≤ (oddComps J T).card := by
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard_of_injOn Φ
      · intro c hc
        simp only [Set.mem_ofPred_eq] at hc
        simp only [oddComps, coe_filter, Set.mem_ofPred_eq]
        induction c using ConnectedComponent.ind with
        | h y =>
          refine ⟨?_, ?_⟩
          · rw [hΦ]; exact compOf_mem_comps (hprT y)
          · rw [hΦcard]; exact hc
      · exact hΦinj.injOn
    have hp1 := hpar
    simp only [Nat.odd_iff] at hp1
    omega
  · -- some universal vertex survives: `H'` is connected
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    exfalso
    let z0 : ((⊤ : H.Subgraph).deleteVerts u).verts := ⟨Sum.inr i, (hverts _).mpr hi⟩
    have hconn : ∀ y, H'.connectedComponentMk y = H'.connectedComponentMk z0 := by
      intro y
      by_cases hy : y = z0
      · rw [hy]
      · apply ConnectedComponent.connectedComponentMk_eq_of_adj
        rw [hadj']
        rcases h : y.1 with a | j
        · rw [hH]; exact tbGraph_inl_inr
        · simp only [z0]; rw [hH, tbGraph_inr_inr]
          intro hji; apply hy; apply Subtype.ext; rw [h, hji]
    have hle : H'.oddComponents.ncard ≤ 1 := by
      have : H'.oddComponents ⊆ {H'.connectedComponentMk z0} := by
        intro c _
        induction c using ConnectedComponent.ind with
        | h y => rw [Set.mem_singleton_iff]; exact hconn y
      exact (Set.ncard_le_ncard this).trans (by simp)
    have hu0 : u.ncard = 0 := by omega
    have hp1 := hpar
    simp only [Nat.odd_iff] at hp1
    omega
end

end GeneralPositionNordhausGaddum
