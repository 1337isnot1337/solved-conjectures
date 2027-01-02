import Conjectures.GeneralPositionNordhausGaddum.Gallai
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Colourings of vertex sets and the integral clique lemma

This file works with an arbitrary finite graph `J[C]`, given as a simple graph `J` on a type
`V` together with a finite vertex set `C`. The chromatic number of `J[C]` is `chiOn J C` from
`GeneralPositionNordhausGaddum` (the least number of colours of a proper colouring of `J` on
`C`), and Gallai's theorem on critical graphs with connected complement is the theorem
`GeneralPositionNordhausGaddum.gallai` proved there.

Contents, following `PROOF.md`, section "An integral lemma for an arbitrary conflict graph":

* `cliqueLemma`: for real `h ≥ 2` some clique `Q` of `J[C]` has
  `∑_{x ∈ Q} 1/(h + d̄(x)) ≥ min 1 ((2χ - m)/h)`, where `m = |C|` and `d̄(x) = m - 1 - d(x)` is
  the nondegree inside `C`. (The source states this for the maximum `M_h` over cliques; the
  existential form is the same statement.)
* `chiOn_le_of_strict_of_card_le` and `chiOn_le_of_strict_of_noIndepTriple`: the "two ways to
  finish a colouring".
* `chiOn_le_of_strict_peeling`: the peeling statement with `R = ⌊2k + 2 - c⌋`.
* `chiOn_le_of_deg_lt` (greedy colouring) and `chiOn_insert_le_of_deg_lt` (reinsertion of a
  vertex of small degree).
-/

open Finset

namespace ErdosNesetrilStrongEdge

open SimpleGraph GeneralPositionNordhausGaddum

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-! ## Degrees and nondegrees inside a vertex set -/

/-- The degree of `x` in `J[C]` (counting neighbours of `x` that lie in `C`). -/
def degIn (J : SimpleGraph V) (C : Finset V) (x : V) : ℕ := (C.filter (J.Adj x)).card

/-- The nondegree `m - 1 - d(x)` of `x` in `J[C]`, where `m = |C|`. -/
def nd (J : SimpleGraph V) (C : Finset V) (x : V) : ℕ := C.card - 1 - degIn J C x

variable {J : SimpleGraph V}

lemma degIn_le_card_sub_one {C : Finset V} {x : V} (hx : x ∈ C) :
    degIn J C x ≤ C.card - 1 := by
  have : C.filter (J.Adj x) ⊆ C.erase x := by
    intro y hy
    rw [mem_filter] at hy
    exact mem_erase.mpr ⟨fun h => J.irrefl (h ▸ hy.2), hy.1⟩
  have h := card_le_card this
  rw [card_erase_of_mem hx] at h
  exact h

lemma degIn_le_card (C : Finset V) (x : V) : degIn J C x ≤ C.card :=
  card_filter_le _ _

lemma degIn_mono {S T : Finset V} (h : S ⊆ T) (x : V) : degIn J S x ≤ degIn J T x :=
  card_le_card (filter_subset_filter _ h)

/-- Degrees split over a subset. -/
lemma degIn_sdiff_add {S C : Finset V} (hS : S ⊆ C) (x : V) :
    degIn J (C \ S) x + degIn J S x = degIn J C x := by
  unfold degIn
  rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
    sdiff_union_of_subset hS]

lemma nd_add_degIn {C : Finset V} {x : V} (hx : x ∈ C) :
    (nd J C x : ℝ) = C.card - 1 - degIn J C x := by
  have h1 := degIn_le_card_sub_one (J := J) hx
  have h2 : 1 ≤ C.card := card_pos.mpr ⟨x, hx⟩
  unfold nd
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  simp

/-- Deleting a set `S` of vertices, each survivor with at least `b` neighbours in `S`, lowers
nondegrees by at most `|S| - b`. -/
lemma nd_le_nd_sdiff {S C : Finset V} (hS : S ⊆ C) {x : V} (hx : x ∈ C \ S) {b : ℕ}
    (hb : b ≤ degIn J S x) : nd J C x + b ≤ nd J (C \ S) x + S.card := by
  have hxC : x ∈ C := (mem_sdiff.mp hx).1
  have h1 := degIn_le_card_sub_one (J := J) hx
  have h2 := degIn_sdiff_add (J := J) hS x
  have h3 := card_sdiff_add_card_eq_card hS
  have h4 := degIn_le_card (J := J) S x
  have h5 : 1 ≤ (C \ S).card := card_pos.mpr ⟨x, hx⟩
  unfold nd
  omega

/-! ## Colourings with natural-number colours -/

/-- A proper colouring of `J[C]` with colours `< k` exists iff `chiOn J C ≤ k`. -/
lemma chiOn_le_iff {C : Finset V} {k : ℕ} :
    chiOn J C ≤ k ↔ ∃ f : V → ℕ, Proper J C f ∧ ∀ x ∈ C, f x < k := by
  constructor
  · intro hk
    obtain ⟨f, hf, hc⟩ := exists_optimal J C
    let I := C.image f
    let g : V → ℕ := fun x => if h : f x ∈ I then (I.equivFin ⟨f x, h⟩ : ℕ) else 0
    refine ⟨g, ?_, ?_⟩
    · intro u hu v hv huv hg
      apply hf u hu v hv huv
      have hu' : f u ∈ I := mem_image_of_mem f hu
      have hv' : f v ∈ I := mem_image_of_mem f hv
      simp only [g, hu', hv', ↓reduceDIte] at hg
      have := I.equivFin.injective (Fin.ext hg)
      simpa using this
    · intro x hx
      have hx' : f x ∈ I := mem_image_of_mem f hx
      simp only [g, hx', ↓reduceDIte]
      have := (I.equivFin ⟨f x, hx'⟩).isLt
      have hI : I.card = chiOn J C := hc
      omega
  · rintro ⟨f, hf, hk⟩
    refine (chiOn_le_card_image f hf).trans ?_
    calc (C.image f).card ≤ (range k).card := by
          apply card_le_card
          intro c hc
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
          exact mem_range.mpr (hk x hx)
      _ = k := card_range k

/-- `chiOn` only depends on the adjacencies inside the vertex set. -/
lemma chiOn_congr {J' : SimpleGraph V} {C : Finset V}
    (h : ∀ x ∈ C, ∀ y ∈ C, J.Adj x y ↔ J'.Adj x y) : chiOn J C = chiOn J' C := by
  apply le_antisymm
  · obtain ⟨f, hf, hk⟩ := chiOn_le_iff.mp (le_refl (chiOn J' C))
    exact chiOn_le_iff.mpr ⟨f, fun u hu v hv huv => hf u hu v hv ((h u hu v hv).mp huv), hk⟩
  · obtain ⟨f, hf, hk⟩ := chiOn_le_iff.mp (le_refl (chiOn J C))
    exact chiOn_le_iff.mpr ⟨f, fun u hu v hv huv => hf u hu v hv ((h u hu v hv).mpr huv), hk⟩

/-- Two vertex sets with no edges between them can share a palette. -/
lemma chiOn_union_le_of_noAdj {S T : Finset V} {k : ℕ} (hS : chiOn J S ≤ k)
    (hT : chiOn J T ≤ k) (hno : ∀ x ∈ S, ∀ y ∈ T, ¬ J.Adj x y) : chiOn J (S ∪ T) ≤ k := by
  obtain ⟨f, hf, hfk⟩ := chiOn_le_iff.mp hS
  obtain ⟨g, hg, hgk⟩ := chiOn_le_iff.mp hT
  refine chiOn_le_iff.mpr ⟨fun x => if x ∈ S then f x else g x, ?_, ?_⟩
  · intro u hu v hv huv
    by_cases hus : u ∈ S <;> by_cases hvs : v ∈ S <;> simp only [hus, hvs, ↓reduceIte]
    · exact hf u hus v hvs huv
    · exact absurd huv (hno u hus v ((mem_union.mp hv).resolve_left hvs))
    · exact absurd huv.symm (hno v hvs u ((mem_union.mp hu).resolve_left hus))
    · exact hg u ((mem_union.mp hu).resolve_left hus) v ((mem_union.mp hv).resolve_left hvs) huv
  · intro x hx
    by_cases hxs : x ∈ S <;> simp only [hxs, ↓reduceIte]
    · exact hfk x hxs
    · exact hgk x ((mem_union.mp hx).resolve_left hxs)

/-- An independent set needs at most one colour. -/
lemma chiOn_le_one_of_indep {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ J.Adj x y) :
    chiOn J S ≤ 1 :=
  chiOn_le_iff.mpr ⟨fun _ => 0, fun u hu v hv huv => absurd huv (hS u hu v hv), fun _ _ => one_pos⟩

/-- Reinserting a vertex with fewer than `k` neighbours. -/
lemma chiOn_insert_le_of_deg_lt {C : Finset V} {x : V} {k : ℕ} (hC : chiOn J C ≤ k)
    (hx : degIn J C x < k) : chiOn J (insert x C) ≤ k := by
  by_cases hxC : x ∈ C
  · rwa [insert_eq_of_mem hxC]
  obtain ⟨f, hf, hfk⟩ := chiOn_le_iff.mp hC
  -- a colour `< k` missed by the neighbours of `x`
  have hex : ∃ c < k, ∀ y ∈ C, J.Adj x y → f y ≠ c := by
    by_contra hne
    push Not at hne
    have hsub : range k ⊆ (C.filter (J.Adj x)).image f := by
      intro c hc
      obtain ⟨y, hy, hadj, hfy⟩ := hne c (mem_range.mp hc)
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hadj⟩, hfy⟩
    have := (card_le_card hsub).trans card_image_le
    rw [card_range] at this
    exact absurd hx (not_lt.mpr this)
  obtain ⟨c, hck, hc⟩ := hex
  refine chiOn_le_iff.mpr ⟨fun y => if y = x then c else f y, ?_, ?_⟩
  · intro u hu v hv huv
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact absurd huv (J.irrefl)
    · have hvx : v ≠ u := fun h => hxC (h ▸ hv')
      simp only [hvx, ↓reduceIte]
      exact (hc v hv' huv).symm
    · have hux : u ≠ v := fun h => hxC (h ▸ hu')
      simp only [hux, ↓reduceIte]
      exact hc u hu' huv.symm
    · have hux : u ≠ x := fun h => hxC (h ▸ hu')
      have hvx : v ≠ x := fun h => hxC (h ▸ hv')
      simp only [hux, hvx, ↓reduceIte]
      exact hf u hu' v hv' huv
  · intro y hy
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte]; exact hck
    · simp only [hyx, ↓reduceIte]
      exact hfk y ((mem_insert.mp hy).resolve_left hyx)

/-- Greedy colouring: if every vertex of `J[C]` has fewer than `k` neighbours in `C`, then
`k` colours suffice. -/
lemma chiOn_le_of_deg_lt {k : ℕ} : ∀ (C : Finset V), (∀ x ∈ C, degIn J C x < k) →
    chiOn J C ≤ k := by
  intro C
  induction C using Finset.induction_on with
  | empty => intro _; rw [chiOn_empty]; exact Nat.zero_le _
  | insert a s ha ih =>
    intro hdeg
    apply chiOn_insert_le_of_deg_lt
    · apply ih
      intro x hx
      exact lt_of_le_of_lt (degIn_mono (subset_insert a s) x) (hdeg x (mem_insert_of_mem hx))
    · exact lt_of_le_of_lt (degIn_mono (subset_insert a s) a) (hdeg a (mem_insert_self a s))

/-! ## Maximal independent sets -/

/-- `S` is independent in `J`. -/
def Indep (J : SimpleGraph V) (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬ J.Adj x y

/-- Every independent `S ⊆ C` extends to an independent `T`, `S ⊆ T ⊆ C`, that is maximal:
every vertex of `C \ T` has a neighbour in `T`. -/
lemma exists_maximal_indep {S C : Finset V} (hSC : S ⊆ C) (hS : Indep J S) :
    ∃ T, S ⊆ T ∧ T ⊆ C ∧ Indep J T ∧ ∀ x ∈ C \ T, 1 ≤ degIn J T x := by
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (C.powerset.filter (fun T => S ⊆ T ∧ Indep J T)) Finset.card
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hSC, subset_refl _, hS⟩⟩
  obtain ⟨hTC, hST, hTi⟩ := mem_filter.mp hT
  refine ⟨T, hST, mem_powerset.mp hTC, hTi, ?_⟩
  intro x hx
  obtain ⟨hxC, hxT⟩ := mem_sdiff.mp hx
  by_contra hd
  push Not at hd
  have h0 : ∀ y ∈ T, ¬ J.Adj x y := by
    intro y hy hxy
    have : y ∈ T.filter (J.Adj x) := mem_filter.mpr ⟨hy, hxy⟩
    have := card_pos.mpr ⟨y, this⟩
    unfold degIn at hd; omega
  have hins : insert x T ∈ C.powerset.filter (fun T => S ⊆ T ∧ Indep J T) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hxC (mem_powerset.mp hTC)),
      hST.trans (subset_insert _ _), ?_⟩
    intro u hu v hv
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact J.irrefl
    · exact h0 v hv'
    · exact fun h => h0 u hu' h.symm
    · exact hTi u hu' v hv'
  have := hmax _ hins
  rw [card_insert_of_notMem hxT] at this
  omega

/-- The non-neighbours of `x` in `C` (other than `x`) number exactly the nondegree. -/
lemma card_nonnbrs {C : Finset V} {x : V} (hx : x ∈ C) :
    ((C.erase x).filter (fun y => ¬ J.Adj x y)).card = nd J C x := by
  have hsplit := card_filter_add_card_filter_not (s := C.erase x) (J.Adj x)
  have hfe : (C.erase x).filter (J.Adj x) = C.filter (J.Adj x) := by
    ext y; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hy⟩, h⟩; exact ⟨hy, h⟩
    · rintro ⟨hy, h⟩; exact ⟨⟨fun e => J.irrefl (e ▸ h), hy⟩, h⟩
  rw [hfe, card_erase_of_mem hx] at hsplit
  unfold nd degIn
  omega

/-- Without independent triples, the non-neighbours of a vertex form a clique. -/
lemma nonnbrs_isClique {C : Finset V} (htri : ∀ S ⊆ C, S.card = 3 → ¬ Indep J S) {x : V}
    (hx : x ∈ C) : J.IsClique (((C.erase x).filter (fun y => ¬ J.Adj x y) : Finset V) : Set V) := by
  intro y hy z hz hyz
  by_contra hnyz
  simp only [coe_filter, Set.mem_ofPred_eq, mem_erase] at hy hz
  have h3 : ({x, y, z} : Finset V).card = 3 := by
    rw [card_insert_of_notMem, card_pair hyz]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => hy.1.1 h.symm, fun h => hz.1.1 h.symm⟩
  apply htri {x, y, z} (by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hx
    · exact hy.1.2
    · exact hz.1.2) h3
  intro a ha b hb
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact J.irrefl
  · exact hy.2
  · exact hz.2
  · exact fun h => hy.2 h.symm
  · exact J.irrefl
  · exact hnyz
  · exact fun h => hz.2 h.symm
  · exact fun h => hnyz h.symm
  · exact J.irrefl

/-! ## The clique lemma -/

/-- A real inequality used when a vertex is deleted without lowering the chromatic number. -/
lemma min_step {b h : ℝ} (hh : 0 < h) : min 1 (b / h) ≤ min 1 ((b + 1) / (h + 1)) := by
  rcases le_or_gt h b with hb | hb
  · have : 1 ≤ (b + 1) / (h + 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    rw [min_eq_left this]; exact min_le_left _ _
  · apply min_le_of_right_le
    apply le_min
    · rw [div_le_one hh]; exact hb.le
    · rw [div_le_div_iff₀ hh (by linarith)]; nlinarith

lemma one_div_le_one_div_nd {h : ℝ} (hh : 0 < h) {a b : ℕ} {k : ℕ} (hab : a ≤ b + k) :
    1 / (h + k + b) ≤ 1 / (h + a) := by
  apply one_div_le_one_div_of_le (by positivity)
  have : (a : ℝ) ≤ b + k := by exact_mod_cast hab
  linarith

lemma sum_nonneg_weights (Q : Finset V) (h : ℝ) (hh : 0 < h) (w : V → ℕ) :
    0 ≤ ∑ x ∈ Q, 1 / (h + (w x : ℝ)) :=
  sum_nonneg fun x _ => by positivity

/-- **Clique lemma.** For every finite graph `J[C]` with `m = |C|` vertices and every real
`h ≥ 2`, some clique `Q` of `J[C]` satisfies
`∑_{x ∈ Q} 1/(h + d̄(x)) ≥ min 1 ((2χ(J[C]) - m)/h)`, where `d̄(x) = m - 1 - d(x)` is the
nondegree of `x` in `J[C]`. The empty clique is allowed. -/
theorem cliqueLemma [Fintype V] (J : SimpleGraph V) : ∀ (C : Finset V) (h : ℝ), 2 ≤ h →
    ∃ Q ⊆ C, J.IsClique (Q : Set V) ∧
      min 1 ((2 * (chiOn J C : ℝ) - C.card) / h) ≤ ∑ x ∈ Q, 1 / (h + (nd J C x : ℝ)) := by
  intro C
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
  subst hn
  intro h hh
  have hh0 : 0 < h := by linarith
  -- Case `2χ ≤ m`: the empty clique.
  by_cases hb : 2 * chiOn J C ≤ C.card
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    rw [sum_empty]
    apply min_le_of_right_le
    apply div_nonpos_of_nonpos_of_nonneg _ hh0.le
    have : (2 * chiOn J C : ℝ) ≤ C.card := by exact_mod_cast hb
    linarith
  push Not at hb
  -- Case: some vertex can be deleted without lowering `χ`.
  by_cases hcrit : ∃ v ∈ C, chiOn J (C.erase v) = chiOn J C
  · obtain ⟨v, hv, hχ⟩ := hcrit
    have hcard : (C.erase v).card = C.card - 1 := card_erase_of_mem hv
    have hpos : 1 ≤ C.card := card_pos.mpr ⟨v, hv⟩
    obtain ⟨Q, hQC, hQ, hsum⟩ := ih (C.erase v).card (by omega) (C.erase v) rfl (h + 1)
      (by linarith)
    refine ⟨Q, hQC.trans (erase_subset v C), hQ, ?_⟩
    calc min 1 ((2 * (chiOn J C : ℝ) - C.card) / h)
        ≤ min 1 ((2 * (chiOn J C : ℝ) - C.card + 1) / (h + 1)) := min_step hh0
      _ = min 1 ((2 * (chiOn J (C.erase v) : ℝ) - (C.erase v).card) / (h + 1)) := by
          rw [hχ, hcard, Nat.cast_sub hpos]; ring_nf
      _ ≤ ∑ x ∈ Q, 1 / (h + 1 + (nd J (C.erase v) x : ℝ)) := hsum
      _ ≤ ∑ x ∈ Q, 1 / (h + (nd J C x : ℝ)) := by
          apply sum_le_sum
          intro x hx
          have hxC : x ∈ C \ {v} := by
            have := hQC hx
            rw [mem_erase] at this
            exact mem_sdiff.mpr ⟨this.2, by simpa using this.1⟩
          have hle := nd_le_nd_sdiff (J := J) (singleton_subset_iff.mpr hv) hxC
            (Nat.zero_le _)
          rw [sdiff_singleton_eq_erase, card_singleton] at hle
          have := one_div_le_one_div_nd (k := 1) hh0 (a := nd J C x)
            (b := nd J (C.erase v) x) (by omega)
          simpa [add_comm, add_left_comm, add_assoc] using this
  push Not at hcrit
  have hcritical : Critical J C := by
    intro v hv
    exact lt_of_le_of_ne (chiOn_mono (erase_subset v C)) (hcrit v hv)
  -- Case: the complement is disconnected; `J[C]` is a join.
  by_cases hco : CoConnected J C
  · -- Gallai's theorem gives `2χ = m + 1`.
    have hg := gallai hcritical hco
    have hb1 : 2 * chiOn J C = C.card + 1 := by omega
    have htarget : min 1 ((2 * (chiOn J C : ℝ) - C.card) / h) = 1 / h := by
      have : (2 * (chiOn J C : ℝ) - C.card) = 1 := by
        have : (2 * chiOn J C : ℝ) = C.card + 1 := by exact_mod_cast hb1
        linarith
      rw [this, min_eq_right]
      rw [div_le_one hh0]; linarith
    rw [htarget]
    by_cases hedge : ∃ x ∈ C, ∃ y ∈ C, J.Adj x y
    · by_cases htri : ∃ S ⊆ C, S.card = 3 ∧ Indep J S
      · -- delete a maximal independent set of size `t ≥ 3`
        obtain ⟨S, hSC, hS3, hSi⟩ := htri
        obtain ⟨T, hST, hTC, hTi, hTmax⟩ := exists_maximal_indep hSC hSi
        have ht : 3 ≤ T.card := hS3 ▸ card_le_card hST
        have hTpos : T.Nonempty := card_pos.mp (by omega)
        set C' := C \ T with hC'
        have hcard' : C'.card + T.card = C.card := card_sdiff_add_card_eq_card hTC
        have hχ' : chiOn J C ≤ chiOn J C' + 1 := by
          have := chiOn_union_le (J := J) C' T
          rw [sdiff_union_of_subset hTC] at this
          have := chiOn_le_one_of_indep hTi
          omega
        set t : ℝ := ((T.card : ℕ) : ℝ) with ht_def
        have ht3 : (3 : ℝ) ≤ t := by rw [ht_def]; exact_mod_cast ht
        obtain ⟨Q, hQC, hQ, hsum⟩ := ih C'.card (by omega) C' rfl (h + (t - 1)) (by linarith)
        refine ⟨Q, hQC.trans sdiff_subset, hQ, ?_⟩
        have hb' : t - 1 ≤ 2 * (chiOn J C' : ℝ) - C'.card := by
          have h1 : (C'.card : ℝ) + t = C.card := by rw [ht_def]; exact_mod_cast hcard'
          have h2 : (chiOn J C : ℝ) ≤ chiOn J C' + 1 := by exact_mod_cast hχ'
          have h3 : (2 * chiOn J C : ℝ) = C.card + 1 := by exact_mod_cast hb1
          linarith
        have hpos' : 0 < h + (t - 1) := by linarith
        calc 1 / h ≤ (t - 1) / (h + (t - 1)) := by
              rw [div_le_div_iff₀ hh0 hpos']; nlinarith
          _ = min 1 ((t - 1) / (h + (t - 1))) := by
              rw [min_eq_right]; rw [div_le_one hpos']; linarith
          _ ≤ min 1 ((2 * (chiOn J C' : ℝ) - C'.card) / (h + (t - 1))) := by
              apply min_le_min_left
              exact div_le_div_of_nonneg_right hb' hpos'.le
          _ ≤ ∑ x ∈ Q, 1 / (h + (t - 1) + (nd J C' x : ℝ)) := hsum
          _ ≤ ∑ x ∈ Q, 1 / (h + (nd J C x : ℝ)) := by
              apply sum_le_sum
              intro x hx
              have hxC := hQC hx
              have hle := nd_le_nd_sdiff (J := J) hTC hxC (hTmax x hxC)
              rw [← hC'] at hle
              have hT1 : 1 ≤ T.card := by omega
              have := one_div_le_one_div_nd (k := T.card - 1) hh0 (a := nd J C x)
                (b := nd J C' x) (by omega)
              have hcast : ((T.card - 1 : ℕ) : ℝ) = t - 1 := by
                rw [Nat.cast_sub hT1, ht_def]; simp
              rw [hcast] at this
              simpa [add_comm, add_left_comm, add_assoc] using this
      · -- independence number at most two: a largest clique works
        push Not at htri
        obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := hedge
        obtain ⟨Q, hQm, hQmax⟩ := Finset.exists_max_image
          (C.powerset.filter (fun Q : Finset V => J.IsClique (↑Q : Set V))) Finset.card
          ⟨{x0, y0}, mem_filter.mpr ⟨mem_powerset.mpr (by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact hx0
            · rw [mem_singleton.mp hz]; exact hy0), by
            rw [coe_pair]; exact (isClique_pair).mpr (fun _ => hxy0)⟩⟩
        obtain ⟨hQC, hQ⟩ := mem_filter.mp hQm
        have hQC := mem_powerset.mp hQC
        have hq2 : 2 ≤ Q.card := by
          have := hQmax {x0, y0} (mem_filter.mpr ⟨mem_powerset.mpr (by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact hx0
            · rw [mem_singleton.mp hz]; exact hy0), by
            rw [coe_pair]; exact (isClique_pair).mpr (fun _ => hxy0)⟩)
          rw [card_pair (J.ne_of_adj hxy0)] at this
          exact this
        -- every nondegree is at most `q = |Q|`
        have hnd : ∀ x ∈ C, nd J C x ≤ Q.card := by
          intro x hx
          rw [← card_nonnbrs hx]
          exact hQmax _ (mem_filter.mpr ⟨mem_powerset.mpr
            ((filter_subset _ _).trans (erase_subset _ _)), nonnbrs_isClique htri hx⟩)
        refine ⟨Q, hQC, hQ, ?_⟩
        set q : ℝ := ((Q.card : ℕ) : ℝ) with hq_def
        have hq2' : (2 : ℝ) ≤ q := by rw [hq_def]; exact_mod_cast hq2
        calc 1 / h ≤ q / (h + q) := by
              rw [div_le_div_iff₀ hh0 (by linarith)]; nlinarith
          _ = ∑ _x ∈ Q, 1 / (h + q) := by
              rw [sum_const, nsmul_eq_mul, hq_def]; ring
          _ ≤ ∑ x ∈ Q, 1 / (h + (nd J C x : ℝ)) := by
              apply sum_le_sum
              intro x hx
              apply one_div_le_one_div_of_le (by positivity)
              have : (nd J C x : ℝ) ≤ q := by rw [hq_def]; exact_mod_cast hnd x (hQC hx)
              linarith
    · -- no edges: `χ ≤ 1`, so `C` is a single vertex
      push Not at hedge
      have h1 : chiOn J C ≤ 1 := chiOn_le_one_of_indep hedge
      have hC1 : C.card = 1 := by
        rcases Nat.lt_or_ge C.card 1 with h0 | h0
        · have : C = ∅ := card_eq_zero.mp (by omega)
          subst this; rw [chiOn_empty] at hb; simp at hb
        · omega
      obtain ⟨x, rfl⟩ := card_eq_one.mp hC1
      refine ⟨{x}, subset_refl _, by simp, ?_⟩
      rw [sum_singleton]
      have : nd J {x} x = 0 := by unfold nd; simp
      rw [this]; simp
  · -- the join case
    unfold CoConnected at hco
    push Not at hco
    obtain ⟨u, hu, v, hv, huv⟩ := hco
    set A := compOf Jᶜ C u with hA
    set B := C \ A with hB
    have hAC : A ⊆ C := compOf_subset C u
    have huA : u ∈ A := self_mem_compOf hu
    have hvB : v ∈ B := mem_sdiff.mpr ⟨hv, fun h => huv (mem_compOf.mp h).2⟩
    have hcross : ∀ a ∈ A, ∀ b ∈ B, J.Adj a b := by
      intro a ha b hb
      by_contra hab
      obtain ⟨hbC, hbA⟩ := mem_sdiff.mp hb
      have hne : a ≠ b := fun h => hbA (h ▸ ha)
      apply hbA
      refine mem_compOf.mpr ⟨hbC, ?_⟩
      exact (mem_compOf.mp ha).2.tail ⟨hAC ha, hbC, (compl_adj J a b).mpr ⟨hne, hab⟩⟩
    have hdisj : Disjoint A B := disjoint_sdiff
    have hunion : A ∪ B = C := union_sdiff_of_subset hAC
    have hcardAB : A.card + B.card = C.card := by
      rw [← card_union_of_disjoint hdisj, hunion]
    have hApos : 1 ≤ A.card := card_pos.mpr ⟨u, huA⟩
    have hBpos : 1 ≤ B.card := card_pos.mpr ⟨v, hvB⟩
    have hχ : chiOn J A + chiOn J B = chiOn J C := by
      apply le_antisymm
      · have := chiOn_join hdisj hcross; rwa [hunion] at this
      · have := chiOn_union_le (J := J) A B; rwa [hunion] at this
    -- nondegrees are internal to each side
    have hndA : ∀ x ∈ A, nd J C x = nd J A x := by
      intro x hx
      have hBC : B ⊆ C := sdiff_subset
      have h1 := degIn_sdiff_add (J := J) hBC x
      have hCB : C \ B = A := by rw [hB, Finset.sdiff_sdiff_eq_self hAC]
      rw [hCB] at h1
      have h2 : degIn J B x = B.card := by
        unfold degIn; rw [filter_true_of_mem (fun b hb => hcross x hx b hb)]
      have h3 := degIn_le_card_sub_one (J := J) hx
      unfold nd; omega
    have hndB : ∀ x ∈ B, nd J C x = nd J B x := by
      intro x hx
      have h1 := degIn_sdiff_add (J := J) hAC x
      have h2 : degIn J A x = A.card := by
        unfold degIn; rw [filter_true_of_mem (fun a ha => (hcross a ha x hx).symm)]
      have h3 := degIn_le_card_sub_one (J := J) hx
      rw [← hB] at h1
      unfold nd
      omega
    obtain ⟨QA, hQAC, hQA, hsA⟩ := ih A.card (by omega) A rfl h hh
    obtain ⟨QB, hQBC, hQB, hsB⟩ := ih B.card (by omega) B rfl h hh
    refine ⟨QA ∪ QB, union_subset (hQAC.trans hAC) (hQBC.trans sdiff_subset), ?_, ?_⟩
    · rw [coe_union]
      intro x hx y hy hxy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hQA hx hy hxy
      · exact hcross x (hQAC hx) y (hQBC hy)
      · exact (hcross y (hQAC hy) x (hQBC hx)).symm
      · exact hQB hx hy hxy
    · have hdQ : Disjoint QA QB := disjoint_of_subset_left hQAC (disjoint_of_subset_right hQBC hdisj)
      rw [sum_union hdQ]
      have eA : ∑ x ∈ QA, 1 / (h + (nd J C x : ℝ)) = ∑ x ∈ QA, 1 / (h + (nd J A x : ℝ)) :=
        sum_congr rfl fun x hx => by rw [hndA x (hQAC hx)]
      have eB : ∑ x ∈ QB, 1 / (h + (nd J C x : ℝ)) = ∑ x ∈ QB, 1 / (h + (nd J B x : ℝ)) :=
        sum_congr rfl fun x hx => by rw [hndB x (hQBC hx)]
      rw [eA, eB]
      have nA := sum_nonneg_weights QA h hh0 (nd J A)
      have nB := sum_nonneg_weights QB h hh0 (nd J B)
      have hsplit : (2 * (chiOn J C : ℝ) - C.card) / h =
          (2 * (chiOn J A : ℝ) - A.card) / h + (2 * (chiOn J B : ℝ) - B.card) / h := by
        have e1 : (chiOn J C : ℝ) = chiOn J A + chiOn J B := by exact_mod_cast hχ.symm
        have e2 : (C.card : ℝ) = A.card + B.card := by exact_mod_cast hcardAB.symm
        rw [e1, e2]; ring
      rw [hsplit]
      set a := (2 * (chiOn J A : ℝ) - A.card) / h
      set b := (2 * (chiOn J B : ℝ) - B.card) / h
      rcases le_or_gt 1 a with ha | ha
      · rw [min_eq_left ha] at hsA
        exact (min_le_left _ _).trans (by linarith)
      rcases le_or_gt 1 b with hb' | hb'
      · rw [min_eq_left hb'] at hsB
        exact (min_le_left _ _).trans (by linarith)
      rw [min_eq_right ha.le] at hsA
      rw [min_eq_right hb'.le] at hsB
      exact (min_le_right _ _).trans (by linarith)

end

end ErdosNesetrilStrongEdge
