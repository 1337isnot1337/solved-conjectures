import Conjectures.BergeStrongDirectedCographs.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Preorder.Finite
import Mathlib.Logic.Relation

/-!
# Partial colorings and the all-short case

Internally a partial `k`-coloring is a function `c : V → ℕ`; a vertex is colored when `c v < k`.
`IsCol G S k c` says that each color class inside `S` is stable, and `seen c k p` is the set of
colors on the vertices of `p`.

`exists_col_of_short` is the all-short case of Berge's statement for every loopless digraph:
if each path of an optimal path partition has order at most `k`, then some `k`-coloring is
rainbow on each of these paths. The proof is the Gallai–Roy argument applied to a maximal acyclic
subdigraph that contains the arcs of the given paths.
-/

set_option linter.unusedSectionVars false

namespace BergeStrongDirectedCographs

open Relation

variable {V : Type*} [DecidableEq V] {G : Digraph V} {S A B : Finset V}
  {L M : List (List V)} {k t : ℕ}

/-- The color classes `c = i` with `i < k` are stable in `G[S]`. -/
def IsCol (G : Digraph V) (S : Finset V) (k : ℕ) (c : V → ℕ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, c u = c v → c u < k → ¬ G.Adj u v

/-- The colors below `k` that occur on the list `p`. -/
def seen (c : V → ℕ) (k : ℕ) (p : List V) : Finset ℕ := (p.toFinset.image c).filter (· < k)

lemma mem_seen {c : V → ℕ} {p : List V} {i : ℕ} : i ∈ seen c k p ↔ (∃ v ∈ p, c v = i) ∧ i < k := by
  simp [seen]

lemma seen_congr {c d : V → ℕ} {p : List V} (h : ∀ v ∈ p, c v = d v) : seen c k p = seen d k p := by
  ext i
  rw [mem_seen, mem_seen]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hi⟩
    exact ⟨⟨v, hv, (h v hv).symm⟩, hi⟩
  · rintro ⟨⟨v, hv, rfl⟩, hi⟩
    exact ⟨⟨v, hv, h v hv⟩, hi⟩

lemma seen_mono {c : V → ℕ} {p q : List V} (h : ∀ v ∈ p, v ∈ q) : seen c k p ⊆ seen c k q := by
  intro i hi
  obtain ⟨⟨v, hv, e⟩, hk⟩ := mem_seen.1 hi
  exact mem_seen.2 ⟨⟨v, h v hv, e⟩, hk⟩

/-- `G[S]` satisfies the strong path-partition statement at every parameter: each optimal
partition has an orthogonal partial coloring. -/
def Strong (G : Digraph V) (S : Finset V) : Prop :=
  ∀ k L, IsOpt G S k L → ∃ c, IsCol G S k c ∧ ∀ p ∈ L, min k p.length ≤ (seen c k p).card

/-! ### Adding fresh colors -/

/-- Extend a partial `d`-coloring of `A` to a partial `k`-coloring of `S ⊇ A` by giving `k - d`
distinct fresh colors to vertices of one list `q` of at least `k` vertices. The old colors present
on `q ∩ A` and all colors outside `q` are kept. -/
lemma exists_fresh {c : V → ℕ} {d : ℕ} {q : List V} (hc : IsCol G A d c)
    (hloop : ∀ v ∈ S, ¬ G.Adj v v) (hq : q.Nodup) (hdk : d ≤ k) (hk : k ≤ q.length)
    {r : List V} (hr : ∀ v ∈ r, v ∈ q ∧ v ∈ A) (hsee : d ≤ (seen c d r).card) :
    ∃ c', IsCol G S k c' ∧ k ≤ (seen c' k q).card ∧
      ∀ p : List V, (∀ v ∈ p, v ∈ A ∧ v ∉ q) → seen c d p ⊆ seen c' k p := by
  have hall : seen c d r = Finset.range d := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      exact Finset.mem_range.2 (mem_seen.1 hi).2
    · simpa using hsee
  -- one representative in `r` for each old color
  have hrep : ∀ i, ∃ R : Finset V, R.card ≤ 1 ∧ (i < d → ∃ v ∈ R, v ∈ r ∧ c v = i) := by
    intro i
    by_cases hi : i < d
    · have : i ∈ seen c d r := hall ▸ Finset.mem_range.2 hi
      obtain ⟨⟨v, hv, e⟩, -⟩ := mem_seen.1 this
      exact ⟨{v}, by simp, fun _ => ⟨v, by simp, hv, e⟩⟩
    · exact ⟨∅, by simp, fun h => absurd h hi⟩
  choose ρ hρ1 hρ using hrep
  have hcard : k - d ≤ (q.toFinset \ (Finset.range d).biUnion ρ).card := by
    have h1 := Finset.le_card_sdiff ((Finset.range d).biUnion ρ) q.toFinset
    have h2 := Finset.card_biUnion_le_card_mul (Finset.range d) ρ 1 fun i _ => hρ1 i
    rw [List.toFinset_card_of_nodup hq] at h1
    rw [Finset.card_range] at h2
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
  have hTl : T.toList.length = k - d := by rw [Finset.length_toList, hTc]
  have hTq : ∀ v ∈ T, v ∈ q := fun v hv =>
    List.mem_toFinset.1 (Finset.mem_sdiff.1 (hT hv)).1
  let c' : V → ℕ := fun v =>
    if v ∈ T then d + T.toList.idxOf v else if v ∈ A ∧ c v < d then c v else k
  have c1 : ∀ v ∈ T, c' v = d + T.toList.idxOf v := fun v hv => by simp [c', hv]
  have c2 : ∀ v, v ∉ T → v ∈ A → c v < d → c' v = c v := fun v h1 h2 h3 => by
    simp [c', h1, h2, h3]
  have c3 : ∀ v, v ∉ T → c' v < k → v ∈ A ∧ c' v = c v ∧ c v < d := fun v h1 h2 => by
    by_cases h3 : v ∈ A ∧ c v < d
    · exact ⟨h3.1, c2 v h1 h3.1 h3.2, h3.2⟩
    · simp [c', h1, h3] at h2
  refine ⟨c', ?_, ?_, ?_⟩
  · intro u hu v hv huv huk
    by_cases h1 : u ∈ T <;> by_cases h2 : v ∈ T
    · rw [c1 u h1, c1 v h2] at huv
      have : u = v := (List.idxOf_inj (Finset.mem_toList.2 h1)).1 (by omega)
      exact this ▸ hloop u hu
    · obtain ⟨-, h3, h4⟩ := c3 v h2 (huv ▸ huk)
      have := c1 u h1
      omega
    · obtain ⟨-, h3, h4⟩ := c3 u h1 huk
      have := c1 v h2
      omega
    · obtain ⟨h3, h4, h5⟩ := c3 u h1 huk
      obtain ⟨h6, h7, h8⟩ := c3 v h2 (huv ▸ huk)
      exact hc u h3 v h6 (by omega) h5
  · have hsub : Finset.range k ⊆ seen c' k q := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [mem_seen]
      refine ⟨?_, hi⟩
      by_cases hid : i < d
      · obtain ⟨w, hw, h1, h2⟩ := hρ i hid
        have hnT : w ∉ T := fun h => (Finset.mem_sdiff.1 (hT h)).2
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hid, hw⟩)
        exact ⟨w, (hr _ h1).1, (c2 _ hnT (hr _ h1).2 (by omega)).trans h2⟩
      · have hlt : i - d < T.toList.length := by omega
        have hm : T.toList[i - d] ∈ T := Finset.mem_toList.1 (List.getElem_mem hlt)
        refine ⟨T.toList[i - d], hTq _ hm, ?_⟩
        rw [c1 _ hm, T.nodup_toList.idxOf_getElem]
        omega
    simpa using Finset.card_le_card hsub
  · intro p hp i hi
    obtain ⟨⟨v, hv, rfl⟩, hlt⟩ := mem_seen.1 hi
    exact mem_seen.2 ⟨⟨v, hv, c2 v (fun h => (hp v hv).2 (hTq v h)) (hp v hv).1 hlt⟩, by omega⟩

/-! ### The all-short case -/

/-- Adding one arc `(u, v)` to a relation creates only walks through that arc. -/
lemma transGen_insert {R R' : V → V → Prop} {u v : V}
    (h : ∀ x y, R' x y → R x y ∨ (x = u ∧ y = v)) {x y : V} (hxy : TransGen R' x y) :
    TransGen R x y ∨ (ReflTransGen R x u ∧ ReflTransGen R v y) := by
  induction hxy with
  | single hy =>
    rcases h _ _ hy with h1 | ⟨rfl, rfl⟩
    · exact Or.inl (.single h1)
    · exact Or.inr ⟨.refl, .refl⟩
  | tail _ hzy ih =>
    rcases h _ _ hzy with h1 | ⟨rfl, rfl⟩
    · rcases ih with h2 | ⟨h2, h3⟩
      · exact Or.inl (h2.tail h1)
      · exact Or.inr ⟨h2, h3.tail h1⟩
    · rcases ih with h2 | ⟨h2, -⟩
      · exact Or.inr ⟨h2.to_reflTransGen, .refl⟩
      · exact Or.inr ⟨h2, .refl⟩

/-- **The all-short case.** Let `G[S]` be loopless with no directed path of order greater than
`k`. Then each pack `L` of `G[S]` has a partial `k`-coloring that is rainbow on each path
of `L`. -/
lemma exists_col_of_lam_one (hloop : ∀ v ∈ S, ¬ G.Adj v v) (hL : IsPack G S L)
    (hk : lam G S 1 ≤ k) :
    ∃ c, IsCol G S k c ∧ ∀ p ∈ L, p.length ≤ (seen c k p).card := by
  classical
  let arcs : Finset (V × V) := (S ×ˢ S).filter fun e => G.Adj e.1 e.2
  let H₀ : Finset (V × V) := arcs.filter fun e => ∃ p ∈ L, [e.1, e.2] <:+: p
  let Acyc : Finset (V × V) → Prop := fun H => ∀ v, ¬ TransGen (fun x y => (x, y) ∈ H) v v
  let Fam : Finset (Finset (V × V)) := arcs.powerset.filter fun H => H₀ ⊆ H ∧ Acyc H
  have h0 : Acyc H₀ := by
    have key : ∀ u v, TransGen (fun x y => (x, y) ∈ H₀) u v →
        L.flatten.idxOf u < L.flatten.idxOf v := by
      have one : ∀ u v, (u, v) ∈ H₀ → L.flatten.idxOf u < L.flatten.idxOf v := by
        intro u v h
        obtain ⟨-, p, hp, hi⟩ := Finset.mem_filter.1 h
        obtain ⟨s, t, hst⟩ := hi.trans (List.infix_of_mem_flatten hp)
        have hn := hL.nodup
        rw [← hst] at hn ⊢
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hn ⊢
        have hn' := List.nodup_append.1 hn
        have hu : u ∉ s := fun h => hn'.2.2 u h u (by simp) rfl
        have hv : v ∉ s := fun h => hn'.2.2 v h v (by simp) rfl
        have huv : u ≠ v := by
          have := (List.nodup_cons.1 hn'.2.1).1
          rintro rfl
          simp at this
        rw [List.idxOf_append_of_notMem hu, List.idxOf_append_of_notMem hv,
          List.idxOf_cons_self, List.idxOf_cons_ne _ huv]
        omega
      intro u v h
      induction h with
      | single h => exact one _ _ h
      | tail _ h ih => exact ih.trans (one _ _ h)
    exact fun v hv => lt_irrefl _ (key v v hv)
  obtain ⟨H, -, hH⟩ := Fam.exists_le_maximal (a := H₀)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), subset_rfl, h0⟩)
  obtain ⟨hHa, hH0, hac⟩ := by simpa [Fam] using hH.prop
  have arc : ∀ {u v}, (u, v) ∈ H → u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
    intro u v h
    simpa [arcs, and_assoc] using hHa h
  -- chains of `H` are paths of `G[S]`, so they have at most `k` vertices
  have bound : ∀ v ∈ S, ∀ l : List V, (l ++ [v]).IsChain (fun x y => (x, y) ∈ H) →
      l.length + 1 ≤ k := by
    intro v hv l hl
    have hpw : (l ++ [v]).Pairwise (TransGen fun x y => (x, y) ∈ H) :=
      List.isChain_iff_pairwise.1 (hl.imp fun _ _ h => .single h)
    have hp : IsPack G S [l ++ [v]] := by
      refine ⟨?_, fun x hx => ?_, fun p hp => ?_⟩
      · rw [List.flatten_singleton]
        refine List.Pairwise.imp (R := TransGen fun x y => (x, y) ∈ H) ?_ hpw
        rintro a b h rfl
        exact hac _ h
      · rw [List.flatten_singleton, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · obtain ⟨z, hz, -⟩ := TransGen.head'_iff.1
            ((List.pairwise_append.1 hpw).2.2 x hx v (by simp))
          exact (arc hz).1
        · exact hv
      · rw [List.mem_singleton.1 hp]
        exact hl.imp fun _ _ h => (arc h).2.2
    have := hp.le_lam (t := 1) (by simp)
    simp only [List.flatten_singleton, List.length_append, List.length_singleton] at this
    omega
  let c : V → ℕ := fun v => sSup {n | ∃ l : List V,
    (l ++ [v]).IsChain (fun x y => (x, y) ∈ H) ∧ l.length = n}
  have bdd : ∀ v ∈ S, BddAbove {n | ∃ l : List V,
      (l ++ [v]).IsChain (fun x y => (x, y) ∈ H) ∧ l.length = n} := by
    rintro v hv
    refine ⟨k, ?_⟩
    rintro n ⟨l, hl, rfl⟩
    have := bound v hv l hl
    omega
  have att : ∀ v ∈ S, ∃ l : List V,
      (l ++ [v]).IsChain (fun x y => (x, y) ∈ H) ∧ l.length = c v := fun v hv =>
    Nat.sSup_mem (s := {n | ∃ l : List V,
      (l ++ [v]).IsChain (fun x y => (x, y) ∈ H) ∧ l.length = n}) ⟨0, [], by simp, rfl⟩ (bdd v hv)
  have hck : ∀ v ∈ S, c v < k := by
    intro v hv
    obtain ⟨l, hl, e⟩ := att v hv
    have := bound v hv l hl
    omega
  have step : ∀ u v, (u, v) ∈ H → c u < c v := by
    intro u v h
    obtain ⟨hu, hv, -⟩ := arc h
    obtain ⟨l, hl, e⟩ := att u hu
    have h1 : l.length + 1 ≤ c v := by
      refine le_csSup (bdd v hv) ⟨l ++ [u], ?_, by simp⟩
      rw [List.isChain_append]
      refine ⟨hl, by simp, ?_⟩
      intro x hx y hy
      have hx' : u = x := by simpa using hx
      have hy' : v = y := by simpa using hy
      exact hx' ▸ hy' ▸ h
    omega
  have steps : ∀ u v, TransGen (fun x y => (x, y) ∈ H) u v → c u < c v := by
    intro u v h
    induction h with
    | single h => exact step _ _ h
    | tail _ h ih => exact ih.trans (step _ _ h)
  refine ⟨c, ?_, ?_⟩
  · intro u hu v hv huv _ hadj
    by_cases hmem : (u, v) ∈ H
    · exact absurd huv (step u v hmem).ne
    · have hnot : ¬ Acyc (insert (u, v) H) := by
        intro h
        have h1 : insert (u, v) H ∈ Fam := by
          refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset ?_ hHa),
            hH0.trans (Finset.subset_insert _ _), h⟩
          simp [arcs, hu, hv, hadj]
        exact hmem (hH.le_of_ge h1 (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
      simp only [Acyc, not_forall, not_not] at hnot
      obtain ⟨x, hx⟩ := hnot
      have h1 := transGen_insert (R := fun x y => (x, y) ∈ H) (u := u) (v := v)
        (fun a b hab => by simpa [or_comm] using hab) hx
      rcases h1 with h1 | ⟨h1, h2⟩
      · exact hac x h1
      · rcases reflTransGen_iff_eq_or_transGen.1 (h2.trans h1) with h3 | h3
        · exact hloop u hu (h3 ▸ hadj)
        · exact absurd huv (steps _ _ h3).ne'
  · intro p hp
    have hpS : ∀ v ∈ p, v ∈ S := fun v hv => hL.sub v (List.mem_flatten.2 ⟨p, hp, hv⟩)
    have hch : p.IsChain fun x y => (x, y) ∈ H := by
      refine (List.isChain_isInfix p).imp fun x y hxy => hH0 (Finset.mem_filter.2 ⟨?_, p, hp, hxy⟩)
      have hx : x ∈ p := hxy.subset (by simp)
      have hy : y ∈ p := hxy.subset (by simp)
      have hadj : G.Adj x y := by simpa using (hL.chain p hp).infix hxy
      simp [arcs, hpS x hx, hpS y hy, hadj]
    have hlt : p.Pairwise fun x y => c x < c y :=
      (List.isChain_iff_pairwise.1 (hch.imp fun _ _ h => TransGen.single h)).imp
        fun h => steps _ _ h
    have hnd : (p.map c).Nodup := List.pairwise_map.2 (hlt.imp fun h => h.ne)
    have hsub : (p.map c).toFinset ⊆ seen c k p := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
      exact mem_seen.2 ⟨⟨v, hv, rfl⟩, hck v (hpS v hv)⟩
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd, List.length_map] at this

/-- **The all-short case of Berge's strong statement**, for every loopless digraph. -/
theorem exists_col_of_short (hloop : ∀ v ∈ S, ¬ G.Adj v v) (hL : IsOpt G S k L)
    (hs : ∀ p ∈ L, p.length ≤ k) :
    ∃ c, IsCol G S k c ∧ ∀ p ∈ L, min k p.length ≤ (seen c k p).card := by
  have h1 := hL.cost_le 1
  rw [cost_eq_cov hs, hL.1.card_eq] at h1
  obtain ⟨c, hc, h⟩ := exists_col_of_lam_one hloop hL.1.toIsPack (k := k) (by omega)
  exact ⟨c, hc, fun p hp => (min_le_right _ _).trans (h p hp)⟩

end BergeStrongDirectedCographs
