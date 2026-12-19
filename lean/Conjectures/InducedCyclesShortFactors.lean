import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Sym.Sym2
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Fin

/-!
# Induced cycles in cubic graphs with a factor of squares

Formalization of the square-factor part of `results/induced-cycles-short-factors`.

* `square_factor_induced_cycles_half` (and its ad hoc-predicate form `square_factor_bound`):
  if a finite simple cubic graph has a spanning family of vertex-disjoint 4-cycles (chords
  allowed), then some set of at least half of the vertices induces a 2-regular subgraph.
  The proof follows `SQUARES.md` ("Selecting the cycles"), with the alternating Euler coloring
  replaced by two applications of Hall's theorem: first every square gets exactly two tails of
  matching edges, then every square chooses one of its tails so that the head squares form a
  permutation.  The chosen ("red") edges give every square two red ports and the remaining
  ("blue") edges give every square one blue tail and one blue head; a square with opposite red
  ports also selects its blue tail.
* `ring_tight`: the twelve-vertex three-square ring attains the bound.
* `joined_tight`, `joined_connected`: for every `t ≥ 1` the joined three-square example on
  `12 t` vertices is connected, cubic, has a square factor and has induced-cycle number exactly
  `6 t`.

Not covered: factors containing triangles (the mixed bound and its strictness) and the
converse half of the equality classification (that every connected equality graph is a joined
example).
-/

namespace InducedCyclesShortFactors

open Finset

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Step 1 (Hall): orient the matching so that every square has exactly two tails. -/
theorem exists_tails (σ : ι × Fin 4 → ι × Fin 4) (hσ : Function.Involutive σ)
    (hfix : ∀ x, σ x ≠ x) :
    ∃ g : ι × Fin 2 → ι × Fin 4, Function.Injective g ∧ (∀ p, (g p).1 = p.1) ∧
      (∀ p q, g q ≠ σ (g p)) := by
  classical
  let e : ι × Fin 4 → Sym2 (ι × Fin 4) := fun x => s(x, σ x)
  have he : ∀ x y, e x = e y → y = x ∨ y = σ x := by
    intro x y h
    simp only [e, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  let t : ι × Fin 2 → Finset (Sym2 (ι × Fin 4)) := fun p =>
    (univ : Finset (Fin 4)).image (fun k => e (p.1, k))
  have hall : ∀ s : Finset (ι × Fin 2), #s ≤ #(s.biUnion t) := by
    intro s
    set I := s.image Prod.fst
    have h1 : #s ≤ 2 * #I := by
      have : s ⊆ I ×ˢ (univ : Finset (Fin 2)) := by
        intro p hp
        simp only [mem_product, mem_univ, and_true, I]
        exact mem_image_of_mem _ hp
      have := card_le_card this
      simpa [card_product, mul_comm] using this
    set U := I ×ˢ (univ : Finset (Fin 4))
    have h2 : #U ≤ 2 * #(U.image e) := by
      apply card_le_mul_card_image
      intro b hb
      obtain ⟨x0, -, rfl⟩ := mem_image.1 hb
      calc #{a ∈ U | e a = e x0} ≤ #({x0, σ x0} : Finset _) := by
            apply card_le_card
            intro y hy
            rcases he x0 y (mem_filter.1 hy).2.symm with h | h <;> simp [h]
        _ ≤ 2 := card_le_two
    have h3 : U.image e ⊆ s.biUnion t := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      simp only [U, mem_product, mem_univ, and_true, I, mem_image] at hx
      obtain ⟨p, hp, hpx⟩ := hx
      refine mem_biUnion.2 ⟨p, hp, ?_⟩
      simp only [t, mem_image, mem_univ, true_and]
      exact ⟨x.2, by rw [hpx]⟩
    have hU : #U = 4 * #I := by simp [U, card_product, mul_comm]
    have := card_le_card h3
    omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 hall
  have hk : ∀ p, ∃ k : Fin 4, e (p.1, k) = f p := by
    intro p
    have := hft p
    simp only [t, mem_image, mem_univ, true_and] at this
    exact this
  choose k hk using hk
  refine ⟨fun p => (p.1, k p), ?_, fun p => rfl, ?_⟩
  · intro p q hpq
    apply hfinj
    simp only at hpq
    rw [← hk p, ← hk q, hpq]
  · intro p q hpq
    have : f q = f p := by
      rw [← hk p, ← hk q]
      simp only at hpq
      rw [hpq]
      simp only [e, hσ _]
      exact Sym2.eq_swap.symm
    have hqp := hfinj this
    subst hqp
    exact hfix _ hpq.symm

/-- The local count inside one square, checked over all positions. -/
theorem local_count : ∀ p q m k : Fin 4, p ≠ q → m ≠ p → m ≠ q →
    (k = p ∨ k = q ∨ (q = p + 2 ∧ k = m)) →
    ((if (k + 1 = p ∨ k + 1 = q ∨ (q = p + 2 ∧ k + 1 = m)) then 1 else 0) +
      (if (k - 1 = p ∨ k - 1 = q ∨ (q = p + 2 ∧ k - 1 = m)) then 1 else 0) +
      (if (k = p ∨ k = q) then 1 else 0) : ℕ) = 2 := by
  decide

/-- Abstract form of the square-factor construction.  Vertices are pairs
`(square, position)`, `σ` is the perfect matching of non-factor edges.  There is a
set `S` of at least half the vertices in which every member has exactly two
neighbours in `S` (two cycle neighbours `(i, k ± 1)` plus the matching partner). -/
theorem abstract_selection (σ : ι × Fin 4 → ι × Fin 4) (hσ : Function.Involutive σ)
    (hfix : ∀ x, σ x ≠ x) :
    ∃ S : Finset (ι × Fin 4), 2 * Fintype.card ι ≤ #S ∧
      ∀ x ∈ S, ((if (x.1, x.2 + 1) ∈ S then 1 else 0) + (if (x.1, x.2 - 1) ∈ S then 1 else 0) +
        (if σ x ∈ S then 1 else 0) : ℕ) = 2 := by
  classical
  obtain ⟨g, hginj, hg1, hgσ⟩ := exists_tails σ hσ hfix
  have hσinj : Function.Injective σ := hσ.injective
  -- Step 2 (Hall): each square picks a tail whose head squares are all distinct.
  let t : ι → Finset ι := fun i => (univ : Finset (Fin 2)).image (fun j => (σ (g (i, j))).1)
  have hA : ∀ b : ι, #(univ.filter (fun x : ι × Fin 4 => x.1 = b)) = 4 := by
    intro b
    rw [show univ.filter (fun x : ι × Fin 4 => x.1 = b) = ({b} : Finset ι) ×ˢ univ by
      ext ⟨y, k⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]]
    simp
  have hall : ∀ s : Finset ι, #s ≤ #(s.biUnion t) := by
    intro I
    set H := (I ×ˢ (univ : Finset (Fin 2))).image (fun p => σ (g p))
    have hH : #H = 2 * #I := by
      simp only [H]
      rw [card_image_of_injective _
        (show Function.Injective (fun p => σ (g p)) from hσinj.comp hginj)]
      simp [card_product, mul_comm]
    have h2 : #H ≤ 2 * #(H.image Prod.fst) := by
      apply card_le_mul_card_image
      intro b _
      have hdisj : Disjoint (H.filter (fun a => a.1 = b)) {g (b, 0), g (b, 1)} := by
        rw [Finset.disjoint_left]
        intro a ha hb
        obtain ⟨haH, -⟩ := mem_filter.1 ha
        obtain ⟨p, -, rfl⟩ := mem_image.1 haH
        simp only [mem_insert, mem_singleton] at hb
        rcases hb with hb | hb
        · exact hgσ p (b, 0) hb.symm
        · exact hgσ p (b, 1) hb.symm
      have hsub : H.filter (fun a => a.1 = b) ∪ {g (b, 0), g (b, 1)} ⊆
          univ.filter (fun x : ι × Fin 4 => x.1 = b) := by
        intro a ha
        simp only [mem_union, mem_filter, mem_insert, mem_singleton] at ha
        simp only [mem_filter, mem_univ, true_and]
        rcases ha with ⟨-, h⟩ | h | h
        · exact h
        · rw [h, hg1]
        · rw [h, hg1]
      have hcard2 : #({g (b, 0), g (b, 1)} : Finset _) = 2 := by
        rw [card_pair]
        intro h
        have := hginj h
        simp at this
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj, hcard2, hA] at this
      omega
    have h3 : H.image Prod.fst ⊆ I.biUnion t := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
      refine mem_biUnion.2 ⟨p.1, (mem_product.1 hp).1, ?_⟩
      simp only [t, mem_image, mem_univ, true_and]
      exact ⟨p.2, rfl⟩
    have := card_le_card h3
    omega
  obtain ⟨φ, hφinj, hφt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 hall
  have hj : ∀ i, ∃ j : Fin 2, (σ (g (i, j))).1 = φ i := by
    intro i
    have := hφt i
    simp only [t, mem_image, mem_univ, true_and] at this
    exact this
  choose jr hjr using hj
  have hφsurj : Function.Surjective φ := Finite.injective_iff_surjective.1 hφinj
  choose ψ hψ using hφsurj
  have hψφ : ∀ i, ψ (φ i) = i := fun i => hφinj (hψ (φ i))
  let rt : ι → ι × Fin 4 := fun i => g (i, jr i)
  let bt : ι → ι × Fin 4 := fun i => g (i, jr i + 1)
  have hrt1 : ∀ i, (rt i).1 = i := fun i => hg1 _
  have hbt1 : ∀ i, (bt i).1 = i := fun i => hg1 _
  have hhd1 : ∀ i, (σ (rt i)).1 = φ i := fun i => hjr i
  let Red : Finset (ι × Fin 4) := univ.image rt ∪ univ.image (fun i => σ (rt i))
  let opp : ι → Prop := fun b => (σ (rt (ψ b))).2 = (rt b).2 + 2
  let S : Finset (ι × Fin 4) := Red ∪ (univ.filter opp).image bt
  have hRed : ∀ x, x ∈ Red ↔ x = rt x.1 ∨ x = σ (rt (ψ x.1)) := by
    intro x
    constructor
    · intro hx
      simp only [Red, mem_union, mem_image, mem_univ, true_and] at hx
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · left; rw [hrt1]
      · right; rw [hhd1, hψφ]
    · intro hx
      simp only [Red, mem_union, mem_image, mem_univ, true_and]
      rcases hx with hx | hx
      · exact Or.inl ⟨_, hx.symm⟩
      · exact Or.inr ⟨_, hx.symm⟩
  have hRedσ : ∀ x ∈ Red, σ x ∈ Red := by
    intro x hx
    simp only [Red, mem_union, mem_image, mem_univ, true_and] at hx ⊢
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨i, (hσ _).symm⟩
  have hbtRed : ∀ b, bt b ∉ Red := by
    intro b hb
    simp only [Red, mem_union, mem_image, mem_univ, true_and] at hb
    rcases hb with ⟨i, hi⟩ | ⟨i, hi⟩
    · have := hginj hi
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, h⟩ := this
      revert h
      generalize jr i = j
      revert j
      decide
    · exact hgσ _ _ hi.symm
  have hσbtS : ∀ b, σ (bt b) ∉ S := by
    intro b hb
    simp only [S, Red, mem_union, mem_image, mem_univ, true_and, mem_filter] at hb
    rcases hb with (⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, -, hi⟩
    · exact hgσ _ _ hi
    · exact hbtRed b (by rw [hσinj hi.symm]; exact mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
    · exact hgσ _ _ hi
  have hS : ∀ x, x ∈ S ↔ x.2 = (rt x.1).2 ∨ x.2 = (σ (rt (ψ x.1))).2 ∨
      (opp x.1 ∧ x.2 = (bt x.1).2) := by
    intro x
    have e1 : x = rt x.1 ↔ x.2 = (rt x.1).2 := by
      constructor
      · intro h; rw [← h]
      · intro h; exact Prod.ext (hrt1 _).symm h
    have e2 : x = σ (rt (ψ x.1)) ↔ x.2 = (σ (rt (ψ x.1))).2 := by
      constructor
      · intro h; rw [← h]
      · intro h; exact Prod.ext (by rw [hhd1, hψ]) h
    have e3 : x = bt x.1 ↔ x.2 = (bt x.1).2 := by
      constructor
      · intro h; rw [← h]
      · intro h; exact Prod.ext (hbt1 _).symm h
    rw [← e1, ← e2, ← e3, ← or_assoc, ← hRed]
    simp only [S, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inl h
      · right; rw [hbt1]; exact ⟨hi, rfl⟩
    · rintro (h | ⟨hi, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x.1, hi, h.symm⟩
  have hσS : ∀ x ∈ S, (σ x ∈ S ↔ x ∈ Red) := by
    intro x hx
    constructor
    · intro h
      by_contra hR
      simp only [S, mem_union, mem_image, mem_filter, mem_univ, true_and] at hx
      rcases hx with hx | ⟨i, -, rfl⟩
      · exact hR hx
      · exact hσbtS i h
    · intro h; exact mem_union_left _ (hRedσ x h)
  refine ⟨S, ?_, ?_⟩
  · have hdisj : Disjoint (univ.image rt) (univ.image (fun i => σ (rt i))) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨i, -, rfl⟩ := mem_image.1 ha
      obtain ⟨j, -, hj⟩ := mem_image.1 hb
      exact hgσ _ _ hj.symm
    have hc1 : #(univ.image rt) = Fintype.card ι := by
      rw [card_image_of_injective]
      · rfl
      · intro i j h
        have := congrArg Prod.fst h
        rwa [hrt1, hrt1] at this
    have hc2 : #(univ.image (fun i => σ (rt i))) = Fintype.card ι := by
      rw [card_image_of_injective]
      · rfl
      · intro i j h
        have := congrArg Prod.fst (hσinj h)
        rwa [hrt1, hrt1] at this
    have : #Red = 2 * Fintype.card ι := by
      simp only [Red]
      rw [card_union_of_disjoint hdisj, hc1, hc2]; omega
    calc 2 * Fintype.card ι = #Red := this.symm
      _ ≤ #S := card_le_card subset_union_left
  · intro x hx
    obtain ⟨b, k⟩ := x
    have hpq : (rt b).2 ≠ (σ (rt (ψ b))).2 := by
      intro h
      apply hgσ (ψ b, jr (ψ b)) (b, jr b)
      exact Prod.ext (by rw [hhd1, hψ, hg1]) h
    have hmp : (bt b).2 ≠ (rt b).2 := by
      intro h
      have := hginj (Prod.ext (by rw [hbt1, hrt1]) h : bt b = rt b)
      simp only [Prod.mk.injEq, true_and] at this
      revert this
      generalize jr b = j
      revert j
      decide
    have hmq : (bt b).2 ≠ (σ (rt (ψ b))).2 := by
      intro h
      apply hgσ (ψ b, jr (ψ b)) (b, jr b + 1)
      exact Prod.ext (by rw [hhd1, hψ, hg1]) h
    have hσx : (σ (b, k) ∈ S ↔ (k = (rt b).2 ∨ k = (σ (rt (ψ b))).2)) := by
      rw [hσS _ hx, hRed]
      constructor
      · rintro (h | h)
        · left; exact congrArg Prod.snd h
        · right; exact congrArg Prod.snd h
      · rintro (h | h)
        · left; exact Prod.ext (hrt1 _).symm h
        · right; exact Prod.ext (by simp only; rw [hhd1, hψ]) h
    have key := local_count (rt b).2 (σ (rt (ψ b))).2 (bt b).2 k hpq hmp hmq
      ((hS (b, k)).1 hx)
    simp only [opp] at hS
    have h1 := hS (b, k + 1)
    have h2 := hS (b, k - 1)
    simp only at h1 h2
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl, if_congr hσx rfl rfl]
    exact key

end Abstract

/-! ## Graph-theoretic statement -/

/-- `S` induces a 2-regular subgraph of `G`, i.e. a vertex-disjoint union of cycles:
every vertex of `S` has exactly two neighbours in `S`. -/
def InducesTwoRegular {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Prop :=
  ∀ v ∈ S, #{w ∈ S | G.Adj v w} = 2

/-- `c` is a spanning family of vertex-disjoint 4-cycles (squares) of `G`: each `c i` is a
closed walk `c i 0, c i 1, c i 2, c i 3, c i 0` along edges of `G`, and every vertex of `G`
occurs exactly once, at exactly one position of exactly one square.  Chords of the squares
are allowed (they are not mentioned). -/
def IsSquareFactor {V ι : Type*} (G : SimpleGraph V) (c : ι → Fin 4 → V) : Prop :=
  (∀ i k, G.Adj (c i k) (c i (k + 1))) ∧ ∀ v, ∃! p : ι × Fin 4, c p.1 p.2 = v

theorem card_filter_three {V : Type*} [DecidableEq V] (P : V → Prop) [DecidablePred P]
    {a b d : V} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    #(({a, b, d} : Finset V).filter P) =
      (if P a then 1 else 0) + (if P b then 1 else 0) + (if P d then 1 else 0) := by
  rw [card_filter, sum_insert (by simp [hab, had]), sum_insert (by simp [hbd]), sum_singleton,
    add_assoc]

/-- **Square-factor bound.**  Let `G` be a finite simple cubic graph whose vertex set is
partitioned into the vertex sets of 4-cycles of `G` (chords allowed).  Then some set of at
least half of the vertices induces a 2-regular subgraph (a union of cycles); that is,
`c_ind(G) ≥ |V(G)|/2`. -/
theorem square_factor_bound {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3)
    (c : ι → Fin 4 → V) (hc : IsSquareFactor G c) :
    ∃ S : Finset V, InducesTwoRegular G S ∧ Fintype.card V ≤ 2 * #S := by
  classical
  obtain ⟨hadj, hcov⟩ := hc
  let e : ι × Fin 4 → V := fun p => c p.1 p.2
  have heinj : Function.Injective e := by
    intro p q h
    obtain ⟨r, -, hr⟩ := hcov (e q)
    exact (hr p h).trans (hr q rfl).symm
  have hesurj : Function.Surjective e := by
    intro v
    obtain ⟨r, hr, -⟩ := hcov v
    exact ⟨r, hr⟩
  have he : Function.Bijective e := ⟨heinj, hesurj⟩
  have : Finite ι := Finite.of_injective (fun i => e (i, 0)) (fun i j h => by
    have := heinj h
    simpa using congrArg Prod.fst this)
  let : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card V = Fintype.card ι * 4 := by
    rw [← Fintype.card_of_bijective he]; simp
  -- the two cycle neighbours
  let nx : ι × Fin 4 → V := fun x => e (x.1, x.2 + 1)
  let pv : ι × Fin 4 → V := fun x => e (x.1, x.2 - 1)
  have hnx : ∀ x, G.Adj (e x) (nx x) := fun x => hadj x.1 x.2
  have hpv : ∀ x, G.Adj (e x) (pv x) := by
    intro x
    have := hadj x.1 (x.2 - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  have hnp : ∀ x, nx x ≠ pv x := by
    intro x h
    have := congrArg Prod.snd (heinj h)
    simp only at this
    revert this
    generalize x.2 = k
    revert k
    decide
  -- the matching partner
  have hN : ∀ x, ∃ d, G.neighborFinset (e x) \ {nx x, pv x} = {d} := by
    intro x
    apply card_eq_one.1
    rw [card_sdiff_of_subset, SimpleGraph.card_neighborFinset_eq_degree, hG.degree_eq, card_pair (hnp x)]
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (SimpleGraph.mem_neighborFinset _ _ _).2 (hnx x)
    · exact (SimpleGraph.mem_neighborFinset _ _ _).2 (hpv x)
  choose d hd using hN
  have hdmem : ∀ x, G.Adj (e x) (d x) ∧ d x ≠ nx x ∧ d x ≠ pv x := by
    intro x
    have : d x ∈ G.neighborFinset (e x) \ {nx x, pv x} := by rw [hd]; exact mem_singleton_self _
    simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hduniq : ∀ x w, G.Adj (e x) w → w ≠ nx x → w ≠ pv x → w = d x := by
    intro x w h1 h2 h3
    have : w ∈ G.neighborFinset (e x) \ {nx x, pv x} := by
      simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton, not_or]
      exact ⟨h1, h2, h3⟩
    rw [hd] at this
    exact mem_singleton.1 this
  have hadj_iff : ∀ x w, G.Adj (e x) w ↔ w = nx x ∨ w = pv x ∨ w = d x := by
    intro x w
    constructor
    · intro h
      by_cases h2 : w = nx x
      · exact Or.inl h2
      by_cases h3 : w = pv x
      · exact Or.inr (Or.inl h3)
      exact Or.inr (Or.inr (hduniq x w h h2 h3))
    · rintro (rfl | rfl | rfl)
      · exact hnx x
      · exact hpv x
      · exact (hdmem x).1
  let E := Equiv.ofBijective e he
  let σ : ι × Fin 4 → ι × Fin 4 := fun x => E.symm (d x)
  have heσ : ∀ x, e (σ x) = d x := fun x => E.apply_symm_apply (d x)
  have hσ : Function.Involutive σ := by
    intro x
    apply heinj
    rw [heσ]
    symm
    apply hduniq
    · rw [heσ]; exact (hdmem x).1.symm
    · intro h
      have h' := heinj h
      apply (hdmem x).2.2
      rw [← heσ]
      congr 1
      set y := σ x
      rw [h']
      simp
    · intro h
      have h' := heinj h
      apply (hdmem x).2.1
      rw [← heσ]
      congr 1
      set y := σ x
      rw [h']
      simp
  have hfix : ∀ x, σ x ≠ x := by
    intro x h
    have := (hdmem x).1
    rw [← heσ, h] at this
    exact G.irrefl this
  obtain ⟨S0, hS0card, hS0⟩ := abstract_selection σ hσ hfix
  refine ⟨S0.map ⟨e, heinj⟩, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hv
    change #({w ∈ S0.map ⟨e, heinj⟩ | G.Adj (e x) w} : Finset V) = 2
    have hfilt : ({w ∈ S0.map ⟨e, heinj⟩ | G.Adj (e x) w} : Finset V) =
        ({nx x, pv x, d x} : Finset V).filter (· ∈ S0.map ⟨e, heinj⟩) := by
      ext w
      simp only [mem_filter, mem_insert, mem_singleton, hadj_iff]
      tauto
    rw [hfilt, card_filter_three _ (hnp x) (fun h => (hdmem x).2.1 h.symm)
      (fun h => (hdmem x).2.2 h.symm)]
    have h1 : nx x ∈ S0.map ⟨e, heinj⟩ ↔ (x.1, x.2 + 1) ∈ S0 :=
      mem_map' (⟨e, heinj⟩ : ι × Fin 4 ↪ V)
    have h2 : pv x ∈ S0.map ⟨e, heinj⟩ ↔ (x.1, x.2 - 1) ∈ S0 :=
      mem_map' (⟨e, heinj⟩ : ι × Fin 4 ↪ V)
    have h3 : d x ∈ S0.map ⟨e, heinj⟩ ↔ σ x ∈ S0 := by
      rw [← heσ]; exact mem_map' (⟨e, heinj⟩ : ι × Fin 4 ↪ V)
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl, if_congr h3 rfl rfl]
    exact hS0 x hx
  · rw [card_map, hcard]
    omega

/-- The ad hoc predicate agrees with Mathlib's: `S` induces a 2-regular subgraph exactly
when the induced graph `G.induce S` is regular of degree 2. -/
theorem inducesTwoRegular_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    InducesTwoRegular G S ↔ (G.induce (S : Set V)).IsRegularOfDegree 2 := by
  have hdeg : ∀ v : (S : Set V), (G.induce (S : Set V)).degree v = #{w ∈ S | G.Adj v w} := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun (w : (S : Set V)) _ => (w : V))
    · intro w hw
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
        Function.Embedding.subtype_apply] at hw
      simp only [mem_filter]
      exact ⟨w.2, hw⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro w hw
      simp only [mem_filter] at hw
      refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
        Function.Embedding.subtype_apply]
      exact hw.2
  constructor
  · intro h v
    rw [hdeg]
    exact h v v.2
  · intro h v hv
    rw [← hdeg ⟨v, hv⟩]
    exact h _

/-- **Main theorem (square-factor case), Mathlib form.**  If `G` is a finite simple cubic
graph whose vertices are partitioned into 4-cycles of `G` (chords allowed), then there is a
vertex set `S` with `|V(G)| ≤ 2|S|` such that the induced subgraph `G[S]` is 2-regular. -/
theorem square_factor_induced_cycles_half {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3)
    (c : ι → Fin 4 → V) (hc : IsSquareFactor G c) :
    ∃ S : Finset V, (G.induce (S : Set V)).IsRegularOfDegree 2 ∧ Fintype.card V ≤ 2 * #S := by
  obtain ⟨S, hS, hcard⟩ := square_factor_bound G hG c hc
  exact ⟨S, (inducesTwoRegular_iff G S).1 hS, hcard⟩

/-! ## Sharpness: the twelve-vertex three-square ring

Three square blocks `{4i, 4i+1, 4i+2, 4i+3}` (cycle `4i, 4i+1, 4i+2, 4i+3`), with the right
ports `4i+1, 4i+3` of block `i` matched to the left ports `4i+4, 4i+6` of block `i+1`
(indices mod 12).  This is the three-block ring of `RINGS.md`, the source's Figure 6 example.
Its largest induced 2-regular subgraph has exactly `6 = 12/2` vertices, so the bound of
`square_factor_bound` is attained. -/

/-- Neighbour lists of the twelve-vertex ring. -/
def ringNbrs (a : Fin 12) : List (Fin 12) :=
  match a.val with
  | 0 => [1, 3, 9] | 1 => [0, 2, 4] | 2 => [1, 3, 11] | 3 => [0, 2, 6] | 4 => [5, 7, 1]
  | 5 => [4, 6, 8] | 6 => [5, 7, 3] | 7 => [4, 6, 10] | 8 => [9, 11, 5] | 9 => [8, 10, 0]
  | 10 => [9, 11, 7] | _ => [10, 8, 2]

/-- Boolean adjacency of the ring. -/
def ringAdjB (a b : Fin 12) : Bool := (ringNbrs a).contains b

theorem ringAdjB_symm : ∀ a b : Fin 12, ringAdjB a b = ringAdjB b a := by decide

theorem ringAdjB_irrefl : ∀ a : Fin 12, ringAdjB a a = false := by decide

/-- The twelve-vertex three-square ring as a `SimpleGraph`. -/
def ringGraph : SimpleGraph (Fin 12) where
  Adj a b := ringAdjB a b = true
  symm := ⟨fun a b h => by rw [ringAdjB_symm]; exact h⟩
  loopless := ⟨fun a h => by rw [ringAdjB_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel ringGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (ringAdjB a b = true))

/-- Its square factor. -/
def ringSquares (i : Fin 3) (k : Fin 4) : Fin 12 := ⟨4 * i.val + k.val, by omega⟩

theorem ringGraph_cubic : ringGraph.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  revert v
  decide

theorem ringSquares_factor : IsSquareFactor ringGraph ringSquares := by
  refine ⟨by decide, ?_⟩
  intro v
  refine ⟨(⟨v.val / 4, by omega⟩, ⟨v.val % 4, by omega⟩), ?_, ?_⟩
  · apply Fin.ext
    simp only [ringSquares]
    omega
  · rintro ⟨i, k⟩ h
    have h' := congrArg Fin.val h
    simp only [ringSquares] at h'
    have hk := k.isLt
    have hi := i.isLt
    ext <;> simp only <;> omega

/-- Checker over all vertex lists drawn from `0, …, 11`. -/
def ringCheck (l : List (Fin 12)) : Bool :=
  decide (l.length ≤ 6) || l.any (fun v => (l.filter (fun w => ringAdjB v w)).length != 2)

theorem ringCheck_all : ((List.finRange 12).sublists.all ringCheck) = true := by decide +kernel

/-- No set of more than six vertices of the ring induces a 2-regular subgraph. -/
theorem ring_upper (S : Finset (Fin 12)) (hS : InducesTwoRegular ringGraph S) : #S ≤ 6 := by
  classical
  set l := (List.finRange 12).filter (fun w => decide (w ∈ S))
  have hl : l ∈ (List.finRange 12).sublists := List.mem_sublists.2 List.filter_sublist
  have hchk : ringCheck l = true := List.all_eq_true.1 ringCheck_all l hl
  have hnd : l.Nodup := (List.nodup_finRange 12).filter _
  have hmem : ∀ w, w ∈ l ↔ w ∈ S := by
    intro w; simp [l]
  have hlen : l.length = #S := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext w; simp [hmem]
  have hflen : ∀ v, (l.filter (fun w => ringAdjB v w)).length = #{w ∈ S | ringGraph.Adj v w} := by
    intro v
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext w
    simp only [List.mem_toFinset, List.mem_filter, mem_filter, hmem]
    rfl
  simp only [ringCheck, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, bne_iff_ne,
    ne_eq] at hchk
  rcases hchk with h | ⟨v, hv, hne⟩
  · omega
  · exact absurd (by rw [hflen]; exact hS v ((hmem v).1 hv)) hne

/-- **Sharpness.**  The twelve-vertex ring is a cubic graph with a square factor whose
induced-cycle number is exactly half its order: some 6-set induces a 2-regular subgraph and
no larger set does. -/
theorem ring_tight :
    ringGraph.IsRegularOfDegree 3 ∧ IsSquareFactor ringGraph ringSquares ∧
      (∃ S : Finset (Fin 12), (ringGraph.induce (S : Set (Fin 12))).IsRegularOfDegree 2 ∧
        #S = 6) ∧
      ∀ S : Finset (Fin 12), (ringGraph.induce (S : Set (Fin 12))).IsRegularOfDegree 2 →
        #S ≤ 6 := by
  refine ⟨ringGraph_cubic, ringSquares_factor, ?_, ?_⟩
  · obtain ⟨S, hS, hcard⟩ := square_factor_bound ringGraph ringGraph_cubic _ ringSquares_factor
    refine ⟨S, (inducesTwoRegular_iff _ S).1 hS, ?_⟩
    have := ring_upper S hS
    simp at hcard
    omega
  · intro S hS
    exact ring_upper S ((inducesTwoRegular_iff _ S).2 hS)

/-! ## Sharpness at every order `12 t`: the joined three-square examples

Take `t = m + 1` copies of the ring with the matching edge `1 — 4` deleted, and join vertex
`4` of copy `i` to vertex `1` of copy `i + 1` (indices in `Fin (m + 1)`, cyclically; for
`t = 1` this restores the deleted edge).  These are the joined examples of `TIGHT-FAMILY.md`. -/

/-- The `k`-th listed neighbour of `v` in the twelve-vertex ring. -/
def rn (v : Fin 12) (k : Fin 3) : Fin 12 := (ringNbrs v).getD k 0

/-- The `k`-th neighbour of a vertex `(i, v)` of the joined graph. -/
def jNbr {m : ℕ} (p : Fin (m + 1) × Fin 12) (k : Fin 3) : Fin (m + 1) × Fin 12 :=
  if p.2 = 1 ∧ k = 2 then (p.1 - 1, 4) else if p.2 = 4 ∧ k = 2 then (p.1 + 1, 1)
  else (p.1, rn p.2 k)

theorem rn_symm : ∀ v k, ¬(v = 1 ∧ k = 2) → ¬(v = 4 ∧ k = 2) →
    ∃ k', ¬(rn v k = 1 ∧ k' = 2) ∧ ¬(rn v k = 4 ∧ k' = 2) ∧ rn (rn v k) k' = v := by decide

theorem rn_ne : ∀ v k, rn v k ≠ v := by decide

theorem rn_inj : ∀ v k k', rn v k = rn v k' → k = k' := by decide

theorem rn_one : ∀ k : Fin 3, k ≠ 2 → rn 1 k ≠ 4 := by decide

theorem rn_four : ∀ k : Fin 3, k ≠ 2 → rn 4 k ≠ 1 := by decide

/-- Second coordinate of `jNbr`; it does not depend on the copy. -/
def sndJ (v : Fin 12) (k : Fin 3) : Fin 12 :=
  if v = 1 ∧ k = 2 then 4 else if v = 4 ∧ k = 2 then 1 else rn v k

theorem jNbr_snd {m : ℕ} (p : Fin (m + 1) × Fin 12) (k : Fin 3) :
    (jNbr p k).2 = sndJ p.2 k := by
  simp only [jNbr, sndJ]
  split_ifs <;> rfl

theorem sndJ_inj : ∀ v k k', sndJ v k = sndJ v k' → k = k' := by decide

theorem sndJ_ne : ∀ v k, sndJ v k ≠ v := by decide

theorem jNbr_symm {m : ℕ} (p : Fin (m + 1) × Fin 12) (k : Fin 3) :
    ∃ k', jNbr (jNbr p k) k' = p := by
  obtain ⟨i, v⟩ := p
  by_cases h1 : v = 1 ∧ k = 2
  · refine ⟨2, ?_⟩
    simp [jNbr, h1]
  by_cases h4 : v = 4 ∧ k = 2
  · refine ⟨2, ?_⟩
    simp [jNbr, h4]
  obtain ⟨k', hk1, hk2, hk3⟩ := rn_symm v k h1 h4
  refine ⟨k', ?_⟩
  simp only [jNbr, h1, h4, ↓reduceIte, hk1, hk2, hk3]

theorem jNbr_ne {m : ℕ} (p : Fin (m + 1) × Fin 12) (k : Fin 3) : jNbr p k ≠ p := by
  intro h
  have := congrArg Prod.snd h
  rw [jNbr_snd] at this
  exact sndJ_ne _ _ this

theorem jNbr_inj {m : ℕ} (p : Fin (m + 1) × Fin 12) : Function.Injective (jNbr p) := by
  intro k k' h
  have := congrArg Prod.snd h
  rw [jNbr_snd, jNbr_snd] at this
  exact sndJ_inj _ _ _ this

/-- The joined graph on `t = m + 1` damaged copies of the ring. -/
def joinedGraph (m : ℕ) : SimpleGraph (Fin (m + 1) × Fin 12) where
  Adj p q := ∃ k, jNbr p k = q
  symm := ⟨fun p q ⟨k, hk⟩ => by subst hk; exact jNbr_symm p k⟩
  loopless := ⟨fun p ⟨k, hk⟩ => jNbr_ne p k hk⟩

instance (m : ℕ) : DecidableRel (joinedGraph m).Adj := fun p q =>
  inferInstanceAs (Decidable (∃ k, jNbr p k = q))

theorem joined_neighborFinset (m : ℕ) (p : Fin (m + 1) × Fin 12) :
    (joinedGraph m).neighborFinset p = univ.image (jNbr p) := by
  ext q
  simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and]
  rfl

theorem joined_cubic (m : ℕ) : (joinedGraph m).IsRegularOfDegree 3 := by
  intro p
  rw [← SimpleGraph.card_neighborFinset_eq_degree, joined_neighborFinset,
    card_image_of_injective _ (jNbr_inj p)]
  rfl

/-- The square factor of the joined graph: square `(i, b)` is `(i, 4b), …, (i, 4b+3)`. -/
def joinedSquares (m : ℕ) (q : Fin (m + 1) × Fin 3) (k : Fin 4) : Fin (m + 1) × Fin 12 :=
  (q.1, ringSquares q.2 k)

theorem joined_square_edge : ∀ (b : Fin 3) (k : Fin 4), ∃ k' : Fin 3,
    ¬(ringSquares b k = 1 ∧ k' = 2) ∧ ¬(ringSquares b k = 4 ∧ k' = 2) ∧
      rn (ringSquares b k) k' = ringSquares b (k + 1) := by decide

theorem joinedSquares_factor (m : ℕ) : IsSquareFactor (joinedGraph m) (joinedSquares m) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, b⟩ k
    obtain ⟨k', h1, h2, h3⟩ := joined_square_edge b k
    refine ⟨k', ?_⟩
    simp only [joinedSquares, jNbr, h1, h2, ↓reduceIte, h3]
  · rintro ⟨i, v⟩
    obtain ⟨⟨b, k⟩, hbk, huniq⟩ := ringSquares_factor.2 v
    refine ⟨((i, b), k), ?_, ?_⟩
    · simp only [joinedSquares, hbk]
    · rintro ⟨⟨i', b'⟩, k'⟩ h
      simp only [joinedSquares, Prod.mk.injEq] at h
      have := huniq (b', k') h.2
      simp only [Prod.mk.injEq] at this
      rw [h.1, this.1, this.2]

/-- Local checker for one damaged copy: `a` and `b` record whether the outside neighbours of
vertices `1` and `4` are selected. -/
def blockCheck (a b : Bool) (l : List (Fin 12)) : Bool :=
  decide (l.length ≤ 6) || l.any (fun v =>
    ((List.finRange 3).map (fun k =>
      if v = 1 ∧ k = 2 then (if a then 1 else 0) else if v = 4 ∧ k = 2 then (if b then 1 else 0)
      else if rn v k ∈ l then 1 else 0)).sum != 2)

theorem blockCheck_all : ∀ a b : Bool, ((List.finRange 12).sublists.all (blockCheck a b)) = true := by
  decide +kernel

theorem joined_block_upper (m : ℕ) (S : Finset (Fin (m + 1) × Fin 12))
    (hS : InducesTwoRegular (joinedGraph m) S) (i : Fin (m + 1)) :
    #{v ∈ (univ : Finset (Fin 12)) | (i, v) ∈ S} ≤ 6 := by
  classical
  set a := decide ((i - 1, (4 : Fin 12)) ∈ S)
  set b := decide ((i + 1, (1 : Fin 12)) ∈ S)
  set l := (List.finRange 12).filter (fun w => decide ((i, w) ∈ S))
  have hl : l ∈ (List.finRange 12).sublists := List.mem_sublists.2 List.filter_sublist
  have hchk : blockCheck a b l = true := List.all_eq_true.1 (blockCheck_all a b) l hl
  have hnd : l.Nodup := (List.nodup_finRange 12).filter _
  have hmem : ∀ w, w ∈ l ↔ (i, w) ∈ S := by
    intro w; simp [l]
  have hlen : l.length = #{v ∈ (univ : Finset (Fin 12)) | (i, v) ∈ S} := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext w; simp [hmem]
  simp only [blockCheck, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, bne_iff_ne,
    ne_eq] at hchk
  rcases hchk with h | ⟨v, hv, hne⟩
  · omega
  · exfalso
    apply hne
    have hdeg := hS (i, v) ((hmem v).1 hv)
    have hfilt : ({w ∈ S | (joinedGraph m).Adj (i, v) w} : Finset _) =
        (univ.image (jNbr (i, v))).filter (· ∈ S) := by
      ext q
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    rw [hfilt, filter_image, card_image_of_injective _ (jNbr_inj _), card_filter] at hdeg
    rw [← hdeg, ← Fin.sum_univ_def]
    have e0 : ∀ k : Fin 3, (if v = 1 ∧ k = 2 then (if a then 1 else 0)
        else if v = 4 ∧ k = 2 then (if b then 1 else 0) else if rn v k ∈ l then 1 else 0) =
        (if jNbr (i, v) k ∈ S then 1 else 0 : ℕ) := by
      intro k
      simp only [jNbr]
      split_ifs <;> simp_all [a, b]
    exact sum_congr rfl (fun k _ => e0 k)

/-- No induced 2-regular subgraph of the joined graph has more than `6 t` vertices. -/
theorem joined_upper (m : ℕ) (S : Finset (Fin (m + 1) × Fin 12))
    (hS : InducesTwoRegular (joinedGraph m) S) : #S ≤ 6 * (m + 1) := by
  classical
  have hfib : #S = ∑ i : Fin (m + 1), #{x ∈ S | x.1 = i} :=
    card_eq_sum_card_fiberwise (fun x _ => mem_univ x.1)
  have hcopy : ∀ i : Fin (m + 1), #{x ∈ S | x.1 = i} =
      #{v ∈ (univ : Finset (Fin 12)) | (i, v) ∈ S} := by
    intro i
    apply Finset.card_bij (fun x _ => x.2)
    · intro x hx
      simp only [mem_filter] at hx
      simp only [mem_filter, mem_univ, true_and]
      rw [← hx.2]; exact hx.1
    · intro x hx y hy h
      simp only [mem_filter] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) h
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      exact ⟨(i, v), by simp [hv], rfl⟩
  rw [hfib]
  calc ∑ i : Fin (m + 1), #{x ∈ S | x.1 = i} ≤ ∑ _i : Fin (m + 1), 6 := by
        apply sum_le_sum
        intro i _
        rw [hcopy]
        exact joined_block_upper m S hS i
    _ = 6 * (m + 1) := by simp [mul_comm]

/-- **Sharpness at every multiple of twelve.**  For every `t = m + 1 ≥ 1`, the joined graph
is a cubic graph on `12 t` vertices with a square factor whose largest induced 2-regular
subgraph has exactly `6 t` vertices, half the order. -/
theorem joined_tight (m : ℕ) :
    (joinedGraph m).IsRegularOfDegree 3 ∧ IsSquareFactor (joinedGraph m) (joinedSquares m) ∧
      Fintype.card (Fin (m + 1) × Fin 12) = 12 * (m + 1) ∧
      (∃ S : Finset (Fin (m + 1) × Fin 12),
        ((joinedGraph m).induce (S : Set _)).IsRegularOfDegree 2 ∧ #S = 6 * (m + 1)) ∧
      ∀ S : Finset (Fin (m + 1) × Fin 12),
        ((joinedGraph m).induce (S : Set _)).IsRegularOfDegree 2 → #S ≤ 6 * (m + 1) := by
  have hcard : Fintype.card (Fin (m + 1) × Fin 12) = 12 * (m + 1) := by
    simp [mul_comm]
  refine ⟨joined_cubic m, joinedSquares_factor m, hcard, ?_, ?_⟩
  · obtain ⟨S, hS, hc⟩ := square_factor_bound _ (joined_cubic m) _ (joinedSquares_factor m)
    refine ⟨S, (inducesTwoRegular_iff _ S).1 hS, ?_⟩
    have := joined_upper m S hS
    rw [hcard] at hc
    omega
  · intro S hS
    exact joined_upper m S ((inducesTwoRegular_iff _ S).2 hS)

/-! ### Connectivity of the joined graphs -/

/-- A breadth-first-search parent of each vertex in the damaged ring (rooted at `0`). -/
def bfsPar (v : Fin 12) : Fin 12 :=
  match v.val with
  | 1 => 0 | 3 => 0 | 9 => 0 | 2 => 1 | 6 => 3 | 8 => 9 | 10 => 9 | 11 => 2 | 5 => 6
  | 7 => 6 | 4 => 5 | _ => 0

/-- The corresponding depth. -/
def bfsDepth (v : Fin 12) : ℕ :=
  match v.val with
  | 0 => 0 | 1 => 1 | 3 => 1 | 9 => 1 | 2 => 2 | 6 => 2 | 8 => 2 | 10 => 2 | 11 => 3
  | 5 => 3 | 7 => 3 | _ => 4

theorem bfs_step : ∀ v : Fin 12, v ≠ 0 → bfsDepth (bfsPar v) < bfsDepth v ∧
    ∃ k : Fin 3, ¬(v = 1 ∧ k = 2) ∧ ¬(v = 4 ∧ k = 2) ∧ rn v k = bfsPar v := by decide

theorem bfs_root : ∀ v : Fin 12, bfsDepth v = 0 → v = 0 := by decide

theorem joined_reach_copy (m : ℕ) (i : Fin (m + 1)) :
    ∀ n, ∀ v, bfsDepth v ≤ n → (joinedGraph m).Reachable (i, 0) (i, v) := by
  intro n
  induction n with
  | zero =>
    intro v hv
    rw [bfs_root v (by omega)]
  | succ n ih =>
    intro v hv
    by_cases h0 : v = 0
    · rw [h0]
    obtain ⟨hd, k, hk1, hk4, hk⟩ := bfs_step v h0
    have hadj : (joinedGraph m).Adj (i, v) (i, bfsPar v) :=
      ⟨k, by simp only [jNbr, hk1, hk4, ↓reduceIte, hk]⟩
    exact (ih (bfsPar v) (by omega)).trans hadj.symm.reachable

theorem joined_reach_next (m : ℕ) (i : Fin (m + 1)) :
    (joinedGraph m).Reachable (i, 0) (i + 1, 0) := by
  have h1 : (joinedGraph m).Reachable (i, 0) (i, 4) := joined_reach_copy m i 4 4 (by decide)
  have h2 : (joinedGraph m).Adj (i, 4) (i + 1, 1) := ⟨2, by simp [jNbr]⟩
  have h3 : (joinedGraph m).Reachable (i + 1, 0) (i + 1, 1) :=
    joined_reach_copy m (i + 1) 1 1 (by decide)
  exact (h1.trans h2.reachable).trans h3.symm

/-- The joined graphs are connected. -/
theorem joined_connected (m : ℕ) : (joinedGraph m).Connected := by
  have hcopy0 : ∀ n (hn : n < m + 1), (joinedGraph m).Reachable (0, 0) (⟨n, hn⟩, 0) := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      have := (ih (by omega)).trans (joined_reach_next m ⟨n, by omega⟩)
      have he : (⟨n, by omega⟩ : Fin (m + 1)) + 1 = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        rw [Fin.val_add]
        simp only [Fin.val_one', Nat.add_mod_mod]
        exact Nat.mod_eq_of_lt hn
      rwa [he] at this
  have : Nonempty (Fin (m + 1) × Fin 12) := ⟨(0, 0)⟩
  refine ⟨fun p q => ?_⟩
  have hp : (joinedGraph m).Reachable (0, 0) p :=
    (hcopy0 p.1.val p.1.isLt).trans (joined_reach_copy m p.1 4 p.2 (by
      revert p; intro p; generalize p.2 = v; revert v; decide))
  have hq : (joinedGraph m).Reachable (0, 0) q :=
    (hcopy0 q.1.val q.1.isLt).trans (joined_reach_copy m q.1 4 q.2 (by
      generalize q.2 = v; revert v; decide))
  exact hp.symm.trans hq

end InducedCyclesShortFactors
