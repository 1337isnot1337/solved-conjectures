import Mathlib
import Definitions.Def_Prove2MePerfectMatchingExcess

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/HartkeMatchingExcess*.lean (21 modules), curated by OpenAI Codex and Cinna
Davis; the recorded argument is by Cinna Davis (repository commit a84f0efd). The conjecture is
Conjecture 9.15 of S. G. Hartke, D. Stolee, D. B. West and M. Yancey, "Extremal graphs with a given
number of perfect matchings"; the binary construction is theirs, the two-vertex extension Hetyei's,
and the stabilization theorem Dudek and Schmitt's. Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: the modules merged into one file in dependency order (imports removed, each
module wrapped in its own `section`); `ite_eq_left/right` renamed to `if_pos/if_neg`; a new bridge
namespace `HartkeBridge` (perfect matchings transported along a graph isomorphism, and the
platform's `extremalEdges` on `Fin (2*n)` equal to the repository's on `Fin n ⊕ Fin n`); and the
final theorem `solution`, which takes c = `matchingExcess` and applies `extremalEdges_eventually`,
`matchingExcess_log_lower_bound`, `tailMinimum_attained` and `conjecture_9_15_eventual`.
-/

-- ===== from lean/Conjectures/HartkeMatchingExcessSplit.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

The actual simple-graph/permutation bridge for the split-clique construction
in Section 1 of the existing entry's proof. Perfect matchings use Mathlib's
`SimpleGraph.Subgraph.IsPerfectMatching`, including its spanning requirement.
The right vertex class is independent and has the same cardinality as the
left class; this forces every perfect matching to consist of cross edges,
despite the clique on the left. No path-count formula is assumed here.
-/

namespace HartkeMatchingExcess

open SimpleGraph

/-- Actual spanning perfect matchings, rather than an executable proxy count. -/
abbrev PerfectMatching {V : Type*} (G : SimpleGraph V) :=
  {M : G.Subgraph // M.IsPerfectMatching}

/-- The number of perfect matchings in a finite simple graph. -/
noncomputable def perfectMatchingCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card (PerfectMatching G)

/-- Equal left/right classes, a clique on the left, and cross edges given by `D`. -/
def splitGraph {α : Type*} (D : α → α → Prop) : SimpleGraph (α ⊕ α) where
  Adj x y := match x, y with
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr j => D i j
    | .inr i, .inl j => D j i
    | .inr _, .inr _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp_all [Ne.symm]⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

/-- Directed cycle covers, with a permutation mapping each target to its source. -/
abbrev CycleCover {α : Type*} (D : α → α → Prop) :=
  {σ : Equiv.Perm α // ∀ j, D (σ j) j}

def splitMatching {α : Type*} {D : α → α → Prop} (σ : CycleCover D) :
    (splitGraph D).Subgraph where
  verts := Set.univ
  Adj x y := match x, y with
    | .inl i, .inr j => σ.1 j = i
    | .inr i, .inl j => σ.1 i = j
    | _, _ => False
  adj_sub := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact False.elim h
      | inr j =>
        change D i j
        change σ.1 j = i at h
        simpa only [← h] using σ.2 j
    | inr i =>
      cases y with
      | inl j =>
        change D j i
        change σ.1 i = j at h
        simpa only [← h] using σ.2 i
      | inr j => exact False.elim h
  edge_vert := by intro x y h; exact Set.mem_univ x
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩

theorem splitMatching_perfect {α : Type*} {D : α → α → Prop} (σ : CycleCover D) :
    (splitMatching σ).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro x
  cases x with
  | inl i =>
    refine ⟨Sum.inr (σ.1.symm i), σ.1.apply_symm_apply i, ?_⟩
    intro y hy
    cases y with
    | inl j => exact False.elim hy
    | inr j =>
      have hj : j = σ.1.symm i := σ.1.injective (hy.trans (σ.1.apply_symm_apply i).symm)
      exact congrArg Sum.inr hj
  | inr i =>
    refine ⟨Sum.inl (σ.1 i), rfl, ?_⟩
    intro y hy
    cases y with
    | inl j =>
      change σ.1 i = j at hy
      exact congrArg Sum.inl hy.symm
    | inr j => exact False.elim hy

def cycleCoverToMatching {α : Type*} {D : α → α → Prop} (σ : CycleCover D) :
    PerfectMatching (splitGraph D) := ⟨splitMatching σ, splitMatching_perfect σ⟩

theorem cycleCoverToMatching_injective {α : Type*} {D : α → α → Prop} :
    Function.Injective (cycleCoverToMatching (D := D)) := by
  intro σ τ h
  apply Subtype.ext
  apply Equiv.ext
  intro j
  have hm : splitMatching σ = splitMatching τ := congrArg Subtype.val h
  have hadj : (splitMatching σ).Adj (Sum.inl (σ.1 j)) (Sum.inr j) := rfl
  rw [hm] at hadj
  change τ.1 j = σ.1 j at hadj
  exact hadj.symm

theorem cycleCoverToMatching_surjective {α : Type*} [Finite α] {D : α → α → Prop} :
    Function.Surjective (cycleCoverToMatching (D := D)) := by
  classical
  rintro ⟨M, hM⟩
  have hex : ∀ j : α, ∃ i : α, M.Adj (Sum.inl i) (Sum.inr j) := by
    intro j
    obtain ⟨x, hx, _⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM (Sum.inr j)
    cases x with
    | inl i => exact ⟨i, hx.symm⟩
    | inr i => exact False.elim (M.adj_sub hx)
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    have hj : M.Adj (Sum.inl (f i)) (Sum.inr j) := by simpa only [hij] using hf j
    exact Sum.inr.inj (hM.1.eq_of_adj_left (hf i) hj)
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hinj
  let σ : Equiv.Perm α := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hD : ∀ j, D (σ j) j := fun j => M.adj_sub (hf j)
  have hcross : ∀ i j, M.Adj (Sum.inl i) (Sum.inr j) ↔ f j = i := by
    intro i j
    constructor
    · intro hij
      exact Sum.inl.inj (hM.1.eq_of_adj_right (hf j) hij)
    · intro hij
      simpa only [hij] using hf j
  have hleft : ∀ i j, ¬M.Adj (Sum.inl i) (Sum.inl j) := by
    intro i j hij
    obtain ⟨k, hk⟩ := hsurj i
    have hcross' : M.Adj (Sum.inl i) (Sum.inr k) := by simpa only [hk] using hf k
    have hbad : (Sum.inl j : α ⊕ α) = Sum.inr k := hM.1.eq_of_adj_left hij hcross'
    cases hbad
  refine ⟨⟨σ, hD⟩, ?_⟩
  apply Subtype.ext
  apply SimpleGraph.Subgraph.ext
  · exact hM.2.verts_eq_univ.symm
  · funext x y
    apply propext
    cases x with
    | inl i =>
      cases y with
      | inl j => exact iff_false_intro (hleft i j) |>.symm
      | inr j => exact (hcross i j).symm
    | inr i =>
      cases y with
      | inl j =>
        change f i = j ↔ M.Adj (Sum.inr i) (Sum.inl j)
        rw [M.adj_comm]
        exact (hcross j i).symm
      | inr j =>
        exact ⟨False.elim, fun h => M.adj_sub h⟩

/-- An explicit equivalence proves that the directed model counts genuine matchings. -/
noncomputable def cycleCoverMatchingEquiv {α : Type*} [Finite α] (D : α → α → Prop) :
    CycleCover D ≃ PerfectMatching (splitGraph D) :=
  Equiv.ofBijective cycleCoverToMatching
    ⟨cycleCoverToMatching_injective, cycleCoverToMatching_surjective⟩

theorem perfectMatchingCount_splitGraph {α : Type*} [Finite α] (D : α → α → Prop) :
    perfectMatchingCount (splitGraph D) = Nat.card (CycleCover D) := by
  exact Nat.card_congr (cycleCoverMatchingEquiv D).symm

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessMates.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

The mate involution of an actual spanning perfect matching, and the converse
construction. These interfaces support changes of vertex set, alternating
switches and the two-vertex extension used for the extremal constants.
-/

namespace HartkeMatchingExcess

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

noncomputable def mate (M : PerfectMatching G) (v : V) : V :=
  ((Subgraph.isPerfectMatching_iff.mp M.property) v).choose

theorem mate_adj (M : PerfectMatching G) (v : V) : M.val.Adj v (mate M v) :=
  ((Subgraph.isPerfectMatching_iff.mp M.property) v).choose_spec.1

theorem mate_eq_of_adj (M : PerfectMatching G) {v w : V} (h : M.val.Adj v w) :
    mate M v = w :=
  M.property.1.eq_of_adj_left (mate_adj M v) h

theorem mate_involutive (M : PerfectMatching G) : Function.Involutive (mate M) := by
  intro v
  exact mate_eq_of_adj M (mate_adj M v).symm

theorem mate_ne (M : PerfectMatching G) (v : V) : mate M v ≠ v := by
  intro he
  have h := mate_adj M v
  rw [he] at h
  exact M.val.loopless.irrefl v h

theorem mate_graph_adj (M : PerfectMatching G) (v : V) : G.Adj v (mate M v) :=
  M.val.adj_sub (mate_adj M v)

theorem matching_adj_iff_mate (M : PerfectMatching G) (v w : V) :
    M.val.Adj v w ↔ mate M v = w := by
  constructor
  · exact mate_eq_of_adj M
  · intro h
    rw [← h]
    exact mate_adj M v

noncomputable def matePerm (M : PerfectMatching G) : Equiv.Perm V :=
  { toFun := mate M
    invFun := mate M
    left_inv := mate_involutive M
    right_inv := mate_involutive M }

theorem mate_injective (M : PerfectMatching G) : Function.Injective (mate M) :=
  (mate_involutive M).injective

theorem mate_eq_iff (M : PerfectMatching G) {v w : V} :
    mate M v = w ↔ v = mate M w := by
  constructor
  · intro h
    have he := congrArg (mate M) h
    rw [mate_involutive M v] at he
    exact he
  · intro h
    rw [h, mate_involutive]

def matchingOfInvolution (f : V → V) (hi : Function.Involutive f)
    (ha : ∀ v, G.Adj v (f v)) : G.Subgraph where
  verts := Set.univ
  Adj v w := f v = w
  adj_sub := by intro v w h; rw [← h]; exact ha v
  edge_vert := by intro v w _; exact Set.mem_univ v
  symm := ⟨by
    intro v w h
    rw [← h, hi]⟩

theorem matchingOfInvolution_perfect (f : V → V) (hi : Function.Involutive f)
    (ha : ∀ v, G.Adj v (f v)) : (matchingOfInvolution f hi ha).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨f v, rfl, fun w h => Eq.symm h⟩

def perfectMatchingOfInvolution (f : V → V) (hi : Function.Involutive f)
    (ha : ∀ v, G.Adj v (f v)) : PerfectMatching G :=
  ⟨matchingOfInvolution f hi ha, matchingOfInvolution_perfect f hi ha⟩

theorem mate_perfectMatchingOfInvolution (f : V → V) (hi : Function.Involutive f)
    (ha : ∀ v, G.Adj v (f v)) (v : V) :
    mate (perfectMatchingOfInvolution f hi ha) v = f v :=
  mate_eq_of_adj _ rfl

theorem perfectMatching_ext {M N : PerfectMatching G}
    (h : ∀ v, mate M v = mate N v) : M = N := by
  apply Subtype.ext
  apply Subgraph.ext
  · ext v
    exact ⟨fun _ => N.property.2 v, fun _ => M.property.2 v⟩
  · funext v w
    apply propext
    rw [matching_adj_iff_mate, matching_adj_iff_mate, h]

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessSwitches.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Switching an actual perfect matching around an alternating four-cycle.
The new matching differs on exactly the displayed four ordered pairs.
-/

namespace HartkeMatchingExcess

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

noncomputable def switchedMate (M : PerfectMatching G) (x y v : V) : V := by
  classical
  exact if v = x then y else if v = y then x else
    if v = mate M x then mate M y else if v = mate M y then mate M x else mate M v

theorem switchedMate_left (M : PerfectMatching G) (x y : V) :
    switchedMate M x y x = y := by
  classical
  simp [switchedMate]

theorem switchedMate_right (M : PerfectMatching G) (x y : V) (hxy : x ≠ y) :
    switchedMate M x y y = x := by
  classical
  simp [switchedMate, Ne.symm hxy]

theorem switchedMate_mate_left (M : PerfectMatching G) (x y : V) (hy : y ≠ mate M x) :
    switchedMate M x y (mate M x) = mate M y := by
  classical
  simp [switchedMate, mate_ne M x, Ne.symm hy]

theorem switchedMate_mate_right (M : PerfectMatching G) (x y : V)
    (hxy : x ≠ y) (hy : y ≠ mate M x) :
    switchedMate M x y (mate M y) = mate M x := by
  classical
  have hmyx : mate M y ≠ x := fun h => hy ((mate_eq_iff M).mp h)
  have hmymx : mate M y ≠ mate M x := fun h => hxy ((mate_injective M h).symm)
  simp [switchedMate, hmyx, mate_ne M y, hmymx]

theorem switchedMate_of_ne (M : PerfectMatching G) (x y v : V)
    (hvx : v ≠ x) (hvy : v ≠ y) (hvmx : v ≠ mate M x) (hvmy : v ≠ mate M y) :
    switchedMate M x y v = mate M v := by
  classical
  simp [switchedMate, hvx, hvy, hvmx, hvmy]

theorem switchedMate_involutive (M : PerfectMatching G) (x y : V)
    (hxy : x ≠ y) (hy : y ≠ mate M x) :
    Function.Involutive (switchedMate M x y) := by
  intro v
  by_cases hvx : v = x
  · subst v
    rw [switchedMate_left, switchedMate_right M x y hxy]
  by_cases hvy : v = y
  · subst v
    rw [switchedMate_right M x y hxy, switchedMate_left]
  by_cases hvmx : v = mate M x
  · subst v
    rw [switchedMate_mate_left M x y hy, switchedMate_mate_right M x y hxy hy]
  by_cases hvmy : v = mate M y
  · subst v
    rw [switchedMate_mate_right M x y hxy hy, switchedMate_mate_left M x y hy]
  have hfx : mate M v ≠ x := fun h => hvmx ((mate_eq_iff M).mp h)
  have hfy : mate M v ≠ y := fun h => hvmy ((mate_eq_iff M).mp h)
  have hfmx : mate M v ≠ mate M x := fun h => hvx (mate_injective M h)
  have hfmy : mate M v ≠ mate M y := fun h => hvy (mate_injective M h)
  rw [switchedMate_of_ne M x y v hvx hvy hvmx hvmy,
    switchedMate_of_ne M x y (mate M v) hfx hfy hfmx hfmy, mate_involutive]

theorem switchedMate_graph_adj (M : PerfectMatching G) (x y : V)
    (hxy : G.Adj x y) (hpair : G.Adj (mate M x) (mate M y))
    (hy : y ≠ mate M x) (v : V) : G.Adj v (switchedMate M x y v) := by
  by_cases hvx : v = x
  · subst v
    rw [switchedMate_left]
    exact hxy
  by_cases hvy : v = y
  · subst v
    rw [switchedMate_right M x y hxy.ne]
    exact hxy.symm
  by_cases hvmx : v = mate M x
  · subst v
    rw [switchedMate_mate_left M x y hy]
    exact hpair
  by_cases hvmy : v = mate M y
  · subst v
    rw [switchedMate_mate_right M x y hxy.ne hy]
    exact hpair.symm
  rw [switchedMate_of_ne M x y v hvx hvy hvmx hvmy]
  exact mate_graph_adj M v

noncomputable def switchMatching (M : PerfectMatching G) (x y : V)
    (hxy : G.Adj x y) (hpair : G.Adj (mate M x) (mate M y))
    (hy : y ≠ mate M x) : PerfectMatching G :=
  perfectMatchingOfInvolution (switchedMate M x y)
    (switchedMate_involutive M x y hxy.ne hy)
    (switchedMate_graph_adj M x y hxy hpair hy)

theorem mate_switchMatching (M : PerfectMatching G) (x y : V)
    (hxy : G.Adj x y) (hpair : G.Adj (mate M x) (mate M y))
    (hy : y ≠ mate M x) (v : V) :
    mate (switchMatching M x y hxy hpair hy) v = switchedMate M x y v :=
  mate_perfectMatchingOfInvolution _ _ _ v

theorem switchMatching_ne (M : PerfectMatching G) (x y : V)
    (hxy : G.Adj x y) (hpair : G.Adj (mate M x) (mate M y))
    (hy : y ≠ mate M x) : switchMatching M x y hxy hpair hy ≠ M := by
  intro he
  have h : mate (switchMatching M x y hxy hpair hy) x = y := by
    rw [mate_switchMatching, switchedMate_left]
  rw [he] at h
  exact hy h.symm

theorem switchedMate_new_eq (M : PerfectMatching G) (x y z w : V)
    (h : switchedMate M x y z = w) (hn : mate M z ≠ w) :
    (z = x ∧ w = y) ∨ (z = y ∧ w = x) ∨
      (z = mate M x ∧ w = mate M y) ∨ (z = mate M y ∧ w = mate M x) := by
  classical
  unfold switchedMate at h
  split_ifs at h with h1 h2 h3 h4
  · exact Or.inl ⟨h1, h.symm⟩
  · exact Or.inr (Or.inl ⟨h2, h.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, h.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h4, h.symm⟩))
  · exact False.elim (hn h)

theorem switchMatching_new_adj (M : PerfectMatching G) (x y : V)
    (hxy : G.Adj x y) (hpair : G.Adj (mate M x) (mate M y))
    (hy : y ≠ mate M x) (z w : V)
    (h : (switchMatching M x y hxy hpair hy).val.Adj z w) (hn : ¬M.val.Adj z w) :
    (z = x ∧ w = y) ∨ (z = y ∧ w = x) ∨
      (z = mate M x ∧ w = mate M y) ∨ (z = mate M y ∧ w = mate M x) := by
  rw [matching_adj_iff_mate, mate_switchMatching] at h
  apply switchedMate_new_eq M x y z w h
  intro he
  exact hn ((matching_adj_iff_mate M z w).mpr he)

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessSwitchCount.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Every alternating four-cycle gives another actual perfect matching.
An output matching has at most four ordered-pair preimages, a uniform
bound independent of the number of vertices.
-/

namespace HartkeMatchingExcess

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

abbrev BothPairs (M : PerfectMatching G) :=
  {p : V × V // G.Adj p.1 p.2 ∧
    G.Adj (mate M p.1) (mate M p.2) ∧ p.2 ≠ mate M p.1}

noncomputable def pairSwitch (M : PerfectMatching G) (p : BothPairs M) : PerfectMatching G :=
  switchMatching M p.val.1 p.val.2 p.property.1 p.property.2.1 p.property.2.2

theorem pairSwitch_ne (M : PerfectMatching G) (p : BothPairs M) : pairSwitch M p ≠ M :=
  switchMatching_ne M p.val.1 p.val.2 p.property.1 p.property.2.1 p.property.2.2

theorem pairSwitch_adj (M : PerfectMatching G) (p : BothPairs M) :
    (pairSwitch M p).val.Adj p.val.1 p.val.2 := by
  rw [matching_adj_iff_mate]
  exact (mate_switchMatching M _ _ _ _ _ _).trans (switchedMate_left M _ _)

noncomputable def switchPairs (M : PerfectMatching G) (x y : V) : Finset (V × V) := by
  classical
  exact [(x,y), (y,x), (mate M x, mate M y), (mate M y, mate M x)].toFinset

theorem switchPairs_card (M : PerfectMatching G) (x y : V) :
    (switchPairs M x y).card ≤ 4 := by
  classical
  exact List.toFinset_card_le _

theorem pairSwitch_equal_mem (M : PerfectMatching G) (p q : BothPairs M)
    (h : pairSwitch M p = pairSwitch M q) : q.val ∈ switchPairs M p.val.1 p.val.2 := by
  classical
  have hq := pairSwitch_adj M q
  rw [← h] at hq
  have hn : ¬M.val.Adj q.val.1 q.val.2 := by
    intro hM
    exact q.property.2.2 (mate_eq_of_adj M hM).symm
  have he := switchMatching_new_adj M p.val.1 p.val.2 p.property.1
    p.property.2.1 p.property.2.2 q.val.1 q.val.2 hq hn
  simpa [switchPairs, Prod.ext_iff] using he

theorem pairSwitch_fiber_card [Fintype V] (M N : PerfectMatching G) :
    Nat.card {p : BothPairs M // pairSwitch M p = N} ≤ 4 := by
  classical
  let F := {p : BothPairs M // pairSwitch M p = N}
  by_cases hF : Nonempty F
  · let p : F := Classical.choice hF
    let S := switchPairs M p.val.val.1 p.val.val.2
    let f : F → S := fun q =>
      ⟨q.val.val, pairSwitch_equal_mem M p.val q.val (p.property.trans q.property.symm)⟩
    have hf : Function.Injective f := by
      intro q r he
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : S => z.val) he
    have hc := Nat.card_le_card_of_injective f hf
    exact hc.trans (by simpa only [Nat.card_coe_set_eq, Finset.coe_sort_coe,
      Nat.card_eq_fintype_card, Fintype.card_coe] using switchPairs_card M p.val.val.1 p.val.val.2)
  · have : IsEmpty F := not_nonempty_iff.mp hF
    exact le_trans (by simp [F]) (Nat.zero_le 4)

theorem card_le_mul_of_fibers {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (k : ℕ) (h : ∀ y, Nat.card {x // f x = y} ≤ k) :
    Nat.card α ≤ k * Nat.card β := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  calc
    Nat.card α = ∑ y : β, Nat.card {x // f x = y} := by
      have he := Nat.card_congr (Equiv.sigmaFiberEquiv f)
      rw [Nat.card_sigma] at he
      exact he.symm
    _ ≤ ∑ _y : β, k := sum_le_sum (fun y _ => h y)
    _ = k * Nat.card β := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

theorem bothPairs_card_le [Fintype V] (M : PerfectMatching G) :
    Nat.card (BothPairs M) ≤ 4 * (perfectMatchingCount G - 1) := by
  classical
  let O := {N : PerfectMatching G // N ≠ M}
  let f : BothPairs M → O := fun p => ⟨pairSwitch M p, pairSwitch_ne M p⟩
  have hc : Nat.card (BothPairs M) ≤ 4 * Nat.card O := by
    apply card_le_mul_of_fibers f 4
    intro N
    have he : {p : BothPairs M // f p = N} ≃
        {p : BothPairs M // pairSwitch M p = N.val} :=
      Equiv.subtypeEquivRight (fun p => Subtype.ext_iff)
    rw [Nat.card_congr he]
    exact pairSwitch_fiber_card M N.val
  have ho : Nat.card O = perfectMatchingCount G - 1 := by
    let : Fintype (PerfectMatching G) := Fintype.ofFinite _
    change Nat.card {N : PerfectMatching G // ¬N = M} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp only [perfectMatchingCount, Nat.card_eq_fintype_card]
  rwa [ho] at hc

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessPairCount.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Counting ordered nonmatching pairs and their mate images. The intersection
counts precisely the alternating switches, while the degree-sum identity
relates the selected pairs to the genuine graph edge count.
-/

namespace HartkeMatchingExcess

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable def relationFinset (P : V → V → Prop) : Finset (V × V) := by
  classical
  exact univ.filter (fun p => P p.1 p.2)

omit [DecidableEq V] in
theorem mem_relationFinset (P : V → V → Prop) (p : V × V) :
    p ∈ relationFinset P ↔ P p.1 p.2 := by
  classical
  simp [relationFinset]

omit [DecidableEq V] in
theorem relationFinset_card (P : V → V → Prop) :
    (relationFinset P).card = ∑ v : V, Nat.card {w // P v w} := by
  classical
  calc
    (relationFinset P).card = Nat.card {p : V × V // P p.1 p.2} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    _ = Nat.card (Σ v : V, {w // P v w}) :=
      Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype P)
    _ = ∑ v : V, Nat.card {w // P v w} := Nat.card_sigma

noncomputable def freePairs (M : PerfectMatching G) : Finset (V × V) :=
  relationFinset (fun v w => w ≠ v ∧ w ≠ mate M v)

noncomputable def selectedPairs (M : PerfectMatching G) : Finset (V × V) :=
  relationFinset (fun v w => G.Adj v w ∧ w ≠ mate M v)

noncomputable def flipPair (M : PerfectMatching G) : Equiv.Perm (V × V) :=
  (matePerm M).prodCongr (matePerm M)

omit [Fintype V] [DecidableEq V] in
theorem flipPair_involutive (M : PerfectMatching G) : Function.Involutive (flipPair M) := by
  rintro ⟨x,y⟩
  exact Prod.ext (mate_involutive M x) (mate_involutive M y)

omit [Fintype V] [DecidableEq V] in
theorem flipPair_avoids_mate (M : PerfectMatching G) (p : V × V) :
    (flipPair M p).2 ≠ mate M (flipPair M p).1 ↔ p.2 ≠ mate M p.1 := by
  change mate M p.2 ≠ mate M (mate M p.1) ↔ _
  rw [mate_involutive M p.1]
  exact not_congr (mate_eq_iff M)

theorem freePairs_card (M : PerfectMatching G) :
    (freePairs M).card = Fintype.card V * (Fintype.card V - 2) := by
  classical
  rw [freePairs, relationFinset_card]
  have hc (v : V) : Nat.card {w // w ≠ v ∧ w ≠ mate M v} = Fintype.card V - 2 := by
    let e : {w // w ≠ v ∧ w ≠ mate M v} ≃ {w // ¬(w = v ∨ w = mate M v)} :=
      Equiv.subtypeEquivRight (fun _ => not_or.symm)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq_or_eq_of_ne (Ne.symm (mate_ne M v))]
  simp only [hc, sum_const, card_univ, smul_eq_mul]

theorem selectedPairs_card_add_vertices (M : PerfectMatching G) :
    (selectedPairs M).card + Fintype.card V = 2 * Nat.card G.edgeSet := by
  classical
  have hrow (v : V) : Nat.card {w // G.Adj v w ∧ w ≠ mate M v} + 1 = G.degree v := by
    have he : univ.filter (fun w => G.Adj v w ∧ w ≠ mate M v) =
        (G.neighborFinset v).erase (mate M v) := by
      ext w
      simp [and_comm]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, he]
    exact card_erase_add_one (by simpa using mate_graph_adj M v)
  calc
    (selectedPairs M).card + Fintype.card V =
        (∑ v : V, Nat.card {w // G.Adj v w ∧ w ≠ mate M v}) + ∑ _v : V, 1 := by
      rw [selectedPairs, relationFinset_card]
      simp
    _ = ∑ v : V, (Nat.card {w // G.Adj v w ∧ w ≠ mate M v} + 1) :=
      (sum_add_distrib).symm
    _ = ∑ v : V, G.degree v := sum_congr rfl (fun v _ => hrow v)
    _ = 2 * Nat.card G.edgeSet := by
      simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using
        G.sum_degrees_eq_twice_card_edges

omit [DecidableEq V] in
theorem selectedPairs_subset (M : PerfectMatching G) : selectedPairs M ⊆ freePairs M := by
  intro p hp
  obtain ⟨ha, hn⟩ := (mem_relationFinset _ p).mp hp
  exact (mem_relationFinset _ p).mpr ⟨Ne.symm ha.ne, hn⟩

omit [DecidableEq V] in
theorem flip_selectedPairs_subset (M : PerfectMatching G) :
    (selectedPairs M).map (flipPair M).toEmbedding ⊆ freePairs M := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
  obtain ⟨ha, hn⟩ := (mem_relationFinset _ q).mp hq
  apply (mem_relationFinset _ _).mpr
  refine ⟨?_, (flipPair_avoids_mate M q).mpr hn⟩
  intro he
  exact ha.ne (mate_injective M he).symm

omit [DecidableEq V] in
theorem mem_flip_selectedPairs (M : PerfectMatching G) (p : V × V) :
    p ∈ (selectedPairs M).map (flipPair M).toEmbedding ↔
      G.Adj (mate M p.1) (mate M p.2) ∧ p.2 ≠ mate M p.1 := by
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    obtain ⟨ha, hn⟩ := (mem_relationFinset _ q).mp hq
    refine ⟨?_, (flipPair_avoids_mate M q).mpr hn⟩
    change G.Adj (mate M (mate M q.1)) (mate M (mate M q.2))
    rwa [mate_involutive, mate_involutive]
  · rintro ⟨ha, hn⟩
    refine mem_map.mpr ⟨flipPair M p, ?_, flipPair_involutive M p⟩
    exact (mem_relationFinset _ _).mpr ⟨ha, (flipPair_avoids_mate M p).mpr hn⟩

theorem selectedPairs_inter_card (M : PerfectMatching G) :
    ((selectedPairs M) ∩ (selectedPairs M).map (flipPair M).toEmbedding).card =
      Nat.card (BothPairs M) := by
  classical
  let S := (selectedPairs M) ∩ (selectedPairs M).map (flipPair M).toEmbedding
  have hm (p : V × V) : p ∈ S ↔
      G.Adj p.1 p.2 ∧ G.Adj (mate M p.1) (mate M p.2) ∧ p.2 ≠ mate M p.1 := by
    dsimp only [S]
    rw [mem_inter, mem_flip_selectedPairs M p]
    simp only [selectedPairs, mem_relationFinset]
    tauto
  let e : S ≃ BothPairs M := Equiv.subtypeEquivRight hm
  calc
    S.card = Nat.card S := by simp
    _ = Nat.card (BothPairs M) := Nat.card_congr e

theorem selectedPairs_double_le (M : PerfectMatching G) :
    2 * (selectedPairs M).card ≤ (freePairs M).card + Nat.card (BothPairs M) := by
  classical
  have hc := card_union_add_card_inter (selectedPairs M)
    ((selectedPairs M).map (flipPair M).toEmbedding)
  rw [card_map, selectedPairs_inter_card] at hc
  have hs : selectedPairs M ∪ (selectedPairs M).map (flipPair M).toEmbedding ⊆
      freePairs M := union_subset (selectedPairs_subset M) (flip_selectedPairs_subset M)
  have hb := card_le_card hs
  omega

theorem edge_card_le_square_add_matchings (n : ℕ) (hV : Fintype.card V = 2 * n)
    (M : PerfectMatching G) :
    Nat.card G.edgeSet ≤ n ^ 2 + (perfectMatchingCount G - 1) := by
  have hA := selectedPairs_card_add_vertices M
  have hB := bothPairs_card_le M
  have hU := selectedPairs_double_le M
  rw [freePairs_card, hV] at hU
  rw [hV] at hA
  have hp : (2 * n) * (2 * n - 2) + 4 * n = 4 * n ^ 2 := by
    by_cases hn : n = 0
    · simp [hn]
    · have hs : 2 * n - 2 + 2 = 2 * n := by omega
      nlinarith
  nlinarith

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessExtension.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

The source's two-vertex extension: a new universal old-neighbor vertex and
a leaf adjacent only to it. Restriction and extension give an equivalence
of the actual spanning perfect matchings.
-/

namespace HartkeMatchingExcess

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

def extendGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ Bool) where
  Adj x y := match x, y with
    | .inl v, .inl w => G.Adj v w
    | .inl _, .inr b => b = false
    | .inr b, .inl _ => b = false
    | .inr a, .inr b => a ≠ b
  symm := ⟨by
    intro x y h
    cases x with
    | inl v => cases y with
      | inl w => exact h.symm
      | inr b => exact h
    | inr a => cases y with
      | inl w => exact h
      | inr b => exact Ne.symm h⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

noncomputable def extendedMate (M : PerfectMatching G) : V ⊕ Bool → V ⊕ Bool
  | .inl v => .inl (mate M v)
  | .inr b => .inr (!b)

theorem extendedMate_involutive (M : PerfectMatching G) :
    Function.Involutive (extendedMate M) := by
  intro x
  cases x with
  | inl v => exact congrArg Sum.inl (mate_involutive M v)
  | inr b => simp [extendedMate]

theorem extendedMate_adj (M : PerfectMatching G) (x : V ⊕ Bool) :
    (extendGraph G).Adj x (extendedMate M x) := by
  cases x with
  | inl v => exact mate_graph_adj M v
  | inr b => cases b <;> simp [extendedMate, extendGraph]

noncomputable def extendMatching (M : PerfectMatching G) : PerfectMatching (extendGraph G) :=
  perfectMatchingOfInvolution (extendedMate M) (extendedMate_involutive M) (extendedMate_adj M)

theorem mate_extendMatching (M : PerfectMatching G) (x : V ⊕ Bool) :
    mate (extendMatching M) x = extendedMate M x :=
  mate_perfectMatchingOfInvolution _ _ _ x

theorem extendGraph_leaf_adj (w : V ⊕ Bool) :
    (extendGraph G).Adj (Sum.inr true) w ↔ w = Sum.inr false := by
  cases w with
  | inl v => simp [extendGraph]
  | inr b => cases b <;> simp [extendGraph]

theorem mate_extended_leaf (N : PerfectMatching (extendGraph G)) :
    mate N (Sum.inr true) = Sum.inr false :=
  (extendGraph_leaf_adj _).mp (mate_graph_adj N _)

theorem mate_extended_hub (N : PerfectMatching (extendGraph G)) :
    mate N (Sum.inr false) = Sum.inr true := by
  have h := mate_involutive N (Sum.inr true)
  rwa [mate_extended_leaf] at h

theorem extended_old_mate_exists (N : PerfectMatching (extendGraph G)) (v : V) :
    ∃ w : V, mate N (Sum.inl v) = Sum.inl w := by
  cases h : mate N (Sum.inl v) with
  | inl w => exact ⟨w, rfl⟩
  | inr b =>
    cases b with
    | false =>
      have he : Sum.inl v = Sum.inr true :=
        mate_injective N (h.trans (mate_extended_leaf N).symm)
      cases he
    | true =>
      have he : Sum.inl v = Sum.inr false :=
        mate_injective N (h.trans (mate_extended_hub N).symm)
      cases he

noncomputable def restrictedMate (N : PerfectMatching (extendGraph G)) (v : V) : V :=
  Classical.choose (extended_old_mate_exists N v)

theorem restrictedMate_spec (N : PerfectMatching (extendGraph G)) (v : V) :
    mate N (Sum.inl v) = Sum.inl (restrictedMate N v) :=
  Classical.choose_spec (extended_old_mate_exists N v)

theorem restrictedMate_involutive (N : PerfectMatching (extendGraph G)) :
    Function.Involutive (restrictedMate N) := by
  intro v
  have h := mate_involutive N (Sum.inl v)
  rw [restrictedMate_spec N v, restrictedMate_spec] at h
  exact Sum.inl_injective h

theorem restrictedMate_adj (N : PerfectMatching (extendGraph G)) (v : V) :
    G.Adj v (restrictedMate N v) := by
  have h := mate_graph_adj N (Sum.inl v)
  rw [restrictedMate_spec] at h
  exact h

noncomputable def restrictMatching (N : PerfectMatching (extendGraph G)) : PerfectMatching G :=
  perfectMatchingOfInvolution (restrictedMate N)
    (restrictedMate_involutive N) (restrictedMate_adj N)

theorem mate_restrictMatching (N : PerfectMatching (extendGraph G)) (v : V) :
    mate (restrictMatching N) v = restrictedMate N v :=
  mate_perfectMatchingOfInvolution _ _ _ v

theorem restrictedMate_extendMatching (M : PerfectMatching G) (v : V) :
    restrictedMate (extendMatching M) v = mate M v := by
  have h := restrictedMate_spec (extendMatching M) v
  rw [mate_extendMatching] at h
  exact (Sum.inl_injective h).symm

theorem restrict_extendMatching (M : PerfectMatching G) :
    restrictMatching (extendMatching M) = M := by
  apply perfectMatching_ext
  intro v
  rw [mate_restrictMatching, restrictedMate_extendMatching]

theorem extend_restrictMatching (N : PerfectMatching (extendGraph G)) :
    extendMatching (restrictMatching N) = N := by
  apply perfectMatching_ext
  intro x
  rw [mate_extendMatching]
  cases x with
  | inl v =>
    change Sum.inl (mate (restrictMatching N) v) = mate N (Sum.inl v)
    rw [mate_restrictMatching]
    exact (restrictedMate_spec N v).symm
  | inr b =>
    cases b with
    | false => exact (mate_extended_hub N).symm
    | true => exact (mate_extended_leaf N).symm

noncomputable def extendMatchingEquiv (G : SimpleGraph V) :
    PerfectMatching G ≃ PerfectMatching (extendGraph G) where
  toFun := extendMatching
  invFun := restrictMatching
  left_inv := restrict_extendMatching
  right_inv := extend_restrictMatching

theorem perfectMatchingCount_extendGraph (G : SimpleGraph V) :
    perfectMatchingCount (extendGraph G) = perfectMatchingCount G :=
  (Nat.card_congr (extendMatchingEquiv G)).symm

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessIsomorphism.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Both actual perfect-matching counts and unordered-edge counts are invariant
under a graph isomorphism. This permits the two-vertex extension to use a
convenient vertex type and then return to the canonical even vertex set.
-/

namespace HartkeMatchingExcess

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

noncomputable def isomorphMatching (e : G ≃g H) (M : PerfectMatching G) : PerfectMatching H :=
  perfectMatchingOfInvolution (fun w => e (mate M (e.symm w)))
    (by
      intro w
      simp only [RelIso.symm_apply_apply]
      rw [mate_involutive M]
      exact e.apply_symm_apply w)
    (by
      intro w
      have h := e.map_rel_iff.mpr (mate_graph_adj M (e.symm w))
      simpa only [RelIso.apply_symm_apply] using h)

theorem mate_isomorphMatching (e : G ≃g H) (M : PerfectMatching G) (w : W) :
    mate (isomorphMatching e M) w = e (mate M (e.symm w)) :=
  mate_perfectMatchingOfInvolution _ _ _ w

noncomputable def matchingIso (e : G ≃g H) : PerfectMatching G ≃ PerfectMatching H where
  toFun := isomorphMatching e
  invFun := isomorphMatching e.symm
  left_inv M := by
    apply perfectMatching_ext
    intro v
    rw [mate_isomorphMatching, mate_isomorphMatching]
    simp only [RelIso.symm_symm, RelIso.symm_apply_apply]
  right_inv N := by
    apply perfectMatching_ext
    intro w
    rw [mate_isomorphMatching, mate_isomorphMatching]
    simp only [RelIso.symm_symm, RelIso.apply_symm_apply]

theorem perfectMatchingCount_iso (e : G ≃g H) :
    perfectMatchingCount G = perfectMatchingCount H :=
  Nat.card_congr (matchingIso e)

theorem edge_card_iso (e : G ≃g H) : Nat.card G.edgeSet = Nat.card H.edgeSet :=
  Nat.card_congr e.mapEdgeSet

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessEdges.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Exact edge counts in the split-clique construction. The undeleted graph
without return arcs has `(R+1)^2` actual unordered edges: an ordered pair
`(i,j)` encodes a cross edge when `i ≤ j` and a left-clique edge otherwise.
-/

namespace HartkeMatchingExcess

open SimpleGraph Finset

def baseGraph (R : ℕ) : SimpleGraph (Fin (R + 1) ⊕ Fin (R + 1)) :=
  splitGraph (fun i j => i ≤ j)

def baseEdgeMap (R : ℕ) (p : Fin (R + 1) × Fin (R + 1)) : (baseGraph R).edgeSet :=
  if hp : p.1 ≤ p.2 then ⟨s(Sum.inl p.1, Sum.inr p.2), hp⟩
  else ⟨s(Sum.inl p.1, Sum.inl p.2), fun he => hp he.le⟩

theorem baseEdgeMap_injective (R : ℕ) : Function.Injective (baseEdgeMap R) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  have hv := congrArg Subtype.val h
  by_cases hij : i ≤ j <;> by_cases hkl : k ≤ l
  · simpa [baseEdgeMap, hij, hkl, Sym2.eq_iff] using hv
  · simp [baseEdgeMap, hij, hkl] at hv
  · simp [baseEdgeMap, hij, hkl] at hv
  · simp only [baseEdgeMap, hij, hkl, ↓reduceDIte, Sym2.eq_iff, Sum.inl.injEq] at hv
    rcases hv with ⟨rfl, rfl⟩ | ⟨hil, hjk⟩
    · rfl
    · have hil' := congrArg Fin.val hil
      have hjk' := congrArg Fin.val hjk
      omega

theorem baseEdgeMap_surjective (R : ℕ) : Function.Surjective (baseEdgeMap R) := by
  rintro ⟨⟨x, y⟩, hxy⟩
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      change i ≠ j at hxy
      by_cases hij : i ≤ j
      · have hji : ¬j ≤ i := by
          intro hji
          exact hxy (le_antisymm hij hji)
        refine ⟨(j, i), ?_⟩
        apply Subtype.ext
        simp only [baseEdgeMap, hji, ↓reduceDIte]
        exact Sym2.eq_swap
      · refine ⟨(i, j), ?_⟩
        apply Subtype.ext
        simp only [baseEdgeMap, hij, ↓reduceDIte]
    | inr j =>
      change i ≤ j at hxy
      refine ⟨(i, j), ?_⟩
      apply Subtype.ext
      simp only [baseEdgeMap, hxy, ↓reduceDIte]
  | inr i =>
    cases y with
    | inl j =>
      change j ≤ i at hxy
      refine ⟨(j, i), ?_⟩
      apply Subtype.ext
      simp only [baseEdgeMap, hxy, ↓reduceDIte]
      exact Sym2.eq_swap
    | inr j => exact False.elim hxy

theorem baseGraph_edge_card (R : ℕ) :
    Nat.card (baseGraph R).edgeSet = (R + 1) ^ 2 := by
  have h := Nat.card_congr
    (Equiv.ofBijective (baseEdgeMap R) ⟨baseEdgeMap_injective R, baseEdgeMap_surjective R⟩)
  simpa [Nat.card_prod, pow_two] using h.symm

theorem baseGraph_edgeFinset_card (R : ℕ) :
    letI : DecidableRel (baseGraph R).Adj := Classical.decRel _
    (baseGraph R).edgeFinset.card = (R + 1) ^ 2 := by
  classical
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  exact baseGraph_edge_card R

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessPaths.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Cycle-cover enumeration for the increasing-arc construction. A permutation
maps each target to its source. Away from target zero its value cannot
increase. Removing the greatest moved vertex gives an exact bijection with
the preceding path prefixes. The predicate `A` records permitted increasing
arcs, so the same recurrence handles deletion of the arc `1 → u`.
-/

namespace HartkeMatchingExcess

open Finset Equiv

variable {R : ℕ}

def UpperPermutation (σ : Equiv.Perm (Fin (R + 1))) : Prop :=
  ∀ i, i ≠ 0 → σ i ≤ i

def PathPermutation (A : Fin (R + 1) → Fin (R + 1) → Prop)
    (σ : Equiv.Perm (Fin (R + 1))) : Prop :=
  UpperPermutation σ ∧ ∀ i, i ≠ 0 → σ i ≠ i → A (σ i) i

theorem upperPermutation_fixed_above {σ : Equiv.Perm (Fin (R + 1))}
    (hσ : UpperPermutation σ) {x : Fin (R + 1)} (hx : σ 0 < x) : σ x = x := by
  classical
  have hx0 : x ≠ 0 := by
    intro he
    subst x
    exact (not_lt_of_ge (Fin.zero_le _)) hx
  have hsub : (Iio x).image σ ⊆ Iio x := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    rw [mem_Iio] at hy ⊢
    by_cases hy0 : y = 0
    · simpa only [hy0] using hx
    · exact lt_of_le_of_lt (hσ y hy0) hy
  have heq : (Iio x).image σ = Iio x :=
    eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ σ.injective])
  by_contra hne
  have hlt : σ x < x := lt_of_le_of_ne (hσ x hx0) hne
  have hm : σ x ∈ (Iio x).image σ := by rw [heq]; exact mem_Iio.mpr hlt
  obtain ⟨y, hy, hxy⟩ := mem_image.mp hm
  have hyx : y = x := σ.injective hxy
  simp only [hyx, mem_Iio, lt_self_iff_false] at hy

theorem upperPermutation_zero_iff {σ : Equiv.Perm (Fin (R + 1))}
    (hσ : UpperPermutation σ) : σ 0 = 0 ↔ σ = 1 := by
  constructor
  · intro hz
    apply Equiv.ext
    intro x
    by_cases hx : x = 0
    · simpa [hx] using hz
    · exact upperPermutation_fixed_above hσ (by rw [hz]; exact Fin.pos_iff_ne_zero.mpr hx)
  · rintro rfl
    rfl

def liftReturn (σ : Equiv.Perm (Fin (R + 1))) (j : Fin (R + 1)) :
    Equiv.Perm (Fin (R + 1)) := Equiv.swap (σ 0) j * σ

@[simp] theorem liftReturn_zero (σ : Equiv.Perm (Fin (R + 1))) (j : Fin (R + 1)) :
    liftReturn σ j 0 = j := by simp [liftReturn]

theorem liftReturn_at {σ : Equiv.Perm (Fin (R + 1))} (hσ : UpperPermutation σ)
    {j : Fin (R + 1)} (hj : σ 0 < j) : liftReturn σ j j = σ 0 := by
  simp only [liftReturn, Equiv.Perm.mul_apply, upperPermutation_fixed_above hσ hj,
    Equiv.swap_apply_right]

theorem liftReturn_other {σ : Equiv.Perm (Fin (R + 1))} (hσ : UpperPermutation σ)
    {j x : Fin (R + 1)} (hj : σ 0 < j) (hx0 : x ≠ 0) (hxj : x ≠ j) :
    liftReturn σ j x = σ x := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact fun he => hx0 (σ.injective he)
  · intro he
    apply hxj
    apply σ.injective
    simpa only [upperPermutation_fixed_above hσ hj] using he

theorem liftReturn_path {A : Fin (R + 1) → Fin (R + 1) → Prop}
    {σ : Equiv.Perm (Fin (R + 1))} (hσ : PathPermutation A σ)
    {j : Fin (R + 1)} (hj : σ 0 < j) (hA : A (σ 0) j) :
    PathPermutation A (liftReturn σ j) := by
  constructor
  · intro x hx0
    by_cases hxj : x = j
    · subst x
      rw [liftReturn_at hσ.1 hj]
      exact hj.le
    · rw [liftReturn_other hσ.1 hj hx0 hxj]
      exact hσ.1 x hx0
  · intro x hx0 hxmove
    by_cases hxj : x = j
    · subst x
      simpa only [liftReturn_at hσ.1 hj] using hA
    · rw [liftReturn_other hσ.1 hj hx0 hxj] at hxmove ⊢
      exact hσ.2 x hx0 hxmove

def removeReturn (σ : Equiv.Perm (Fin (R + 1))) (j : Fin (R + 1)) :
    Equiv.Perm (Fin (R + 1)) := Equiv.swap (σ j) j * σ

theorem removeReturn_zero {σ : Equiv.Perm (Fin (R + 1))} {j : Fin (R + 1)}
    (hj : σ 0 = j) : removeReturn σ j 0 = σ j := by simp [removeReturn, hj]

@[simp] theorem removeReturn_at (σ : Equiv.Perm (Fin (R + 1))) (j : Fin (R + 1)) :
    removeReturn σ j j = j := by simp [removeReturn]

theorem removeReturn_other {σ : Equiv.Perm (Fin (R + 1))} {j x : Fin (R + 1)}
    (hj : σ 0 = j) (hx0 : x ≠ 0) (hxj : x ≠ j) : removeReturn σ j x = σ x := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact fun he => hxj (σ.injective he)
  · intro he
    apply hx0
    exact σ.injective (he.trans hj.symm)

theorem return_at_lt {σ : Equiv.Perm (Fin (R + 1))} (hσ : UpperPermutation σ)
    {j : Fin (R + 1)} (hj0 : j ≠ 0) (hj : σ 0 = j) : σ j < j := by
  apply lt_of_le_of_ne (hσ j hj0)
  intro he
  have he0 : σ j = σ 0 := he.trans hj.symm
  exact hj0 (σ.injective he0)

theorem removeReturn_path {A : Fin (R + 1) → Fin (R + 1) → Prop}
    {σ : Equiv.Perm (Fin (R + 1))} (hσ : PathPermutation A σ)
    {j : Fin (R + 1)} (hj : σ 0 = j) : PathPermutation A (removeReturn σ j) := by
  constructor
  · intro x hx0
    by_cases hxj : x = j
    · subst x; simp
    · rw [removeReturn_other hj hx0 hxj]
      exact hσ.1 x hx0
  · intro x hx0 hxmove
    by_cases hxj : x = j
    · subst x; exact False.elim (hxmove (removeReturn_at σ j))
    · rw [removeReturn_other hj hx0 hxj] at hxmove ⊢
      exact hσ.2 x hx0 hxmove

abbrev ReturnFiber (A : Fin (R + 1) → Fin (R + 1) → Prop) (j : Fin (R + 1)) :=
  {σ : Equiv.Perm (Fin (R + 1)) // PathPermutation A σ ∧ σ 0 = j}

abbrev PreviousFiber (A : Fin (R + 1) → Fin (R + 1) → Prop) (j : Fin (R + 1)) :=
  {σ : Equiv.Perm (Fin (R + 1)) // PathPermutation A σ ∧ σ 0 < j ∧ A (σ 0) j}

/-- Delete or insert the last vertex of the unique increasing nontrivial cycle. -/
def returnFiberEquiv (A : Fin (R + 1) → Fin (R + 1) → Prop)
    (j : Fin (R + 1)) (hj0 : j ≠ 0) : ReturnFiber A j ≃ PreviousFiber A j where
  toFun σ := ⟨removeReturn σ.1 j, removeReturn_path σ.2.1 σ.2.2,
    by rw [removeReturn_zero σ.2.2]; exact return_at_lt σ.2.1.1 hj0 σ.2.2,
    by
      rw [removeReturn_zero σ.2.2]
      exact σ.2.1.2 j hj0 (ne_of_lt (return_at_lt σ.2.1.1 hj0 σ.2.2))⟩
  invFun σ := ⟨liftReturn σ.1 j, liftReturn_path σ.2.1 σ.2.2.1 σ.2.2.2,
    liftReturn_zero σ.1 j⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    simp only [liftReturn, removeReturn, Equiv.Perm.mul_apply,
      σ.2.2, Equiv.swap_apply_right, Equiv.swap_apply_self]
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change Equiv.swap (liftReturn σ.1 j j) j (liftReturn σ.1 j x) = σ.1 x
    rw [liftReturn_at σ.2.1.1 σ.2.2.1]
    exact Equiv.swap_apply_self _ _ _

theorem returnFiber_card (A : Fin (R + 1) → Fin (R + 1) → Prop)
    (j : Fin (R + 1)) (hj0 : j ≠ 0) :
    Nat.card (ReturnFiber A j) = Nat.card (PreviousFiber A j) :=
  Nat.card_congr (returnFiberEquiv A j hj0)

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessCounts.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Exact matching-count identities for the actual split graphs. `pathCount`
counts permutations satisfying proved graph constraints; it is not a
recursively postulated proxy. The preceding bijection proves its recurrence.
-/

namespace HartkeMatchingExcess

open Finset Equiv
open scoped BigOperators

variable {R : ℕ}

noncomputable def pathCount (A : Fin (R + 1) → Fin (R + 1) → Prop)
    (j : Fin (R + 1)) : ℕ := Nat.card (ReturnFiber A j)

abbrev RestrictedReturns (A : Fin (R + 1) → Fin (R + 1) → Prop)
    (S : Finset (Fin (R + 1))) :=
  {σ : Equiv.Perm (Fin (R + 1)) // PathPermutation A σ ∧ σ 0 ∈ S}

def returnDecomposition (A : Fin (R + 1) → Fin (R + 1) → Prop)
    (S : Finset (Fin (R + 1))) :
    RestrictedReturns A S ≃ (Σ j : S, ReturnFiber A j.1) where
  toFun σ := ⟨⟨σ.1 0, σ.2.2⟩, ⟨σ.1, σ.2.1, rfl⟩⟩
  invFun σ := ⟨σ.2.1, σ.2.2.1, by rw [σ.2.2.2]; exact σ.1.2⟩
  left_inv σ := rfl
  right_inv σ := by
    rcases σ with ⟨⟨j, hj⟩, ⟨σ, hσ, hz⟩⟩
    change σ 0 = j at hz
    subst j
    rfl

theorem restrictedReturns_card (A : Fin (R + 1) → Fin (R + 1) → Prop)
    (S : Finset (Fin (R + 1))) :
    Nat.card (RestrictedReturns A S) = ∑ j ∈ S, pathCount A j := by
  classical
  rw [Nat.card_congr (returnDecomposition A S), Nat.card_sigma]
  exact Finset.sum_coe_sort S (pathCount A)

@[simp] theorem pathCount_zero (A : Fin (R + 1) → Fin (R + 1) → Prop) :
    pathCount A 0 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨1, ?_, rfl⟩, ?_⟩
  · constructor
    · intro i hi; exact le_rfl
    · intro i hi hmove; exact False.elim (hmove rfl)
  · intro σ
    apply Subtype.ext
    exact (upperPermutation_zero_iff σ.2.1.1).mp σ.2.2

theorem pathCount_rec (A : Fin (R + 1) → Fin (R + 1) → Prop) [DecidableRel A]
    (j : Fin (R + 1)) (hj0 : j ≠ 0) :
    pathCount A j = ∑ i ∈ (Iio j).filter (fun i => A i j), pathCount A i := by
  classical
  let e : PreviousFiber A j ≃ RestrictedReturns A ((Iio j).filter (fun i => A i j)) :=
    Equiv.subtypeEquivRight fun σ => by simp
  exact (returnFiber_card A j hj0).trans
    ((Nat.card_congr e).trans (restrictedReturns_card A _))

def returnDigraph (A : Fin (R + 1) → Fin (R + 1) → Prop)
    (J : Finset (Fin (R + 1))) (i j : Fin (R + 1)) : Prop :=
  i = j ∨ (i < j ∧ A i j) ∨ (j = 0 ∧ i ∈ J)

theorem cycleCover_return_iff (A : Fin (R + 1) → Fin (R + 1) → Prop)
    (J : Finset (Fin (R + 1))) (σ : Equiv.Perm (Fin (R + 1))) :
    (∀ j, returnDigraph A J (σ j) j) ↔
      PathPermutation A σ ∧ σ 0 ∈ insert 0 J := by
  classical
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j hj0
      rcases h j with he | ⟨hlt, _⟩ | ⟨hz, _⟩
      · exact he.le
      · exact hlt.le
      · exact False.elim (hj0 hz)
    · intro j hj0 hmove
      rcases h j with he | ⟨_, hA⟩ | ⟨hz, _⟩
      · exact False.elim (hmove he)
      · exact hA
      · exact False.elim (hj0 hz)
    · rcases h 0 with he | ⟨hlt, _⟩ | ⟨_, hJ⟩
      · exact mem_insert.mpr (Or.inl he)
      · exact False.elim ((not_lt_of_ge (Fin.zero_le _)) hlt)
      · exact mem_insert.mpr (Or.inr hJ)
  · rintro ⟨hσ, hJ⟩ j
    by_cases hj0 : j = 0
    · subst j
      rcases mem_insert.mp hJ with hz | hJ
      · exact Or.inl hz
      · exact Or.inr (Or.inr ⟨rfl, hJ⟩)
    · by_cases hfix : σ j = j
      · exact Or.inl hfix
      · exact Or.inr (Or.inl
          ⟨lt_of_le_of_ne (hσ.1 j hj0) hfix, hσ.2 j hj0 hfix⟩)

/-- The path-sum formula counts actual spanning perfect matchings. -/
theorem perfectMatchingCount_returnGraph
    (A : Fin (R + 1) → Fin (R + 1) → Prop) (J : Finset (Fin (R + 1)))
    (hJ : 0 ∉ J) :
    perfectMatchingCount (splitGraph (returnDigraph A J)) =
      1 + ∑ j ∈ J, pathCount A j := by
  classical
  rw [perfectMatchingCount_splitGraph]
  let e : CycleCover (returnDigraph A J) ≃ RestrictedReturns A (insert 0 J) :=
    Equiv.subtypeEquivRight (cycleCover_return_iff A J)
  rw [Nat.card_congr e, restrictedReturns_card, sum_insert hJ, pathCount_zero]

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessDigits.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Binary arithmetic for Section 2 of the existing entry's `PROOF.md`
(Cinna Davis, repository commit a84f0efd3a7899a73c78019e48b3dfdf62e6a0d7).
The source conjecture is Conjecture 9.15 in Hartke, Stolee, West and Yancey,
*Extremal Graphs With a Given Number of Perfect Matchings*, author manuscript
dated 5 May 2011, printed page 21; the final article appeared in 2013.

These arithmetic lemmas alone do not formalize the graph conjecture. In
particular, no matching count, extremal constant, or graph construction is
assumed here. The reduction of a positive Mersenne multiple folds its high
and low binary blocks; subadditivity of binary weight makes this equivalent
to the cyclic-carry residue argument recorded in the entry.
-/

namespace HartkeMatchingExcess

/-- Number of ones in the ordinary binary expansion, with weight zero at zero. -/
def binaryWeight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- Length of the ordinary binary expansion, with length zero at zero. -/
def binaryLength (n : ℕ) : ℕ := (Nat.digits 2 n).length

@[simp] theorem binaryWeight_zero : binaryWeight 0 = 0 := by
  simp [binaryWeight]

@[simp] theorem binaryLength_zero : binaryLength 0 = 0 := by
  simp [binaryLength]

theorem binaryWeight_rec (n : ℕ) :
    binaryWeight n = n % 2 + binaryWeight (n / 2) := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [binaryWeight, Nat.digits_eq_cons_digits_div (by omega : 1 < 2) hn,
      List.sum_cons]

@[simp] theorem binaryWeight_double (n : ℕ) : binaryWeight (2 * n) = binaryWeight n := by
  rw [binaryWeight_rec (2 * n)]
  simp

@[simp] theorem binaryWeight_double_add_one (n : ℕ) :
    binaryWeight (2 * n + 1) = binaryWeight n + 1 := by
  rw [binaryWeight_rec (2 * n + 1)]
  simp [Nat.add_div, Nat.add_mod, Nat.add_comm]

@[simp] theorem binaryWeight_one : binaryWeight 1 = 1 := by
  simpa using binaryWeight_double_add_one 0

theorem binaryWeight_pos {n : ℕ} (hn : 0 < n) : 0 < binaryWeight n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [binaryWeight_rec]
    by_cases hq : n / 2 = 0
    · have := Nat.mod_add_div n 2
      omega
    · have hi := ih (n / 2) (Nat.div_lt_self hn (by omega)) (by omega)
      omega

theorem binaryWeight_succ_le (n : ℕ) : binaryWeight (n + 1) ≤ binaryWeight n + 1 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b with
    | false => simp
    | true =>
      rw [Nat.bit_true, show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
        binaryWeight_double, binaryWeight_double_add_one]
      omega

theorem binaryWeight_add_le (a b : ℕ) :
    binaryWeight (a + b) ≤ binaryWeight a + binaryWeight b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit ba a ih =>
    induction b using Nat.binaryRec with
    | zero => simp
    | bit bb b _ =>
      have hi := ih b
      cases ba <;> cases bb
      · simpa only [Nat.bit_false, show 2 * a + 2 * b = 2 * (a + b) by omega,
          binaryWeight_double] using hi
      · simp only [Nat.bit_false, Nat.bit_true,
          show 2 * a + (2 * b + 1) = 2 * (a + b) + 1 by omega,
          binaryWeight_double_add_one, binaryWeight_double]
        omega
      · simp only [Nat.bit_false, Nat.bit_true,
          show 2 * a + 1 + 2 * b = 2 * (a + b) + 1 by omega,
          binaryWeight_double_add_one, binaryWeight_double]
        omega
      · simp only [Nat.bit_true,
          show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by omega,
          binaryWeight_double, binaryWeight_double_add_one]
        have hs := binaryWeight_succ_le (a + b)
        omega

theorem binaryWeight_ofDigits (L : List ℕ) (hL : ∀ d ∈ L, d < 2) :
    binaryWeight (Nat.ofDigits 2 L) = L.sum := by
  exact Nat.sum_digits_ofDigits_eq_sum (by omega : 1 < 2) ⟨rfl, hL⟩

theorem binaryWeight_mod_pow_add_div_pow (n u : ℕ) :
    binaryWeight (n % 2 ^ u) + binaryWeight (n / 2 ^ u) = binaryWeight n := by
  rw [Nat.self_mod_pow_eq_ofDigits_take u n (by omega : 2 ≤ 2),
    Nat.self_div_pow_eq_ofDigits_drop u n (by omega : 2 ≤ 2)]
  rw [binaryWeight_ofDigits _ (fun d hd => Nat.digits_lt_base (by omega : 1 < 2)
      (List.mem_of_mem_take hd)),
    binaryWeight_ofDigits _ (fun d hd => Nat.digits_lt_base (by omega : 1 < 2)
      (List.mem_of_mem_drop hd))]
  simp [binaryWeight]

theorem binaryWeight_mersenne (u : ℕ) : binaryWeight (2 ^ u - 1) = u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hp : 0 < (2 : ℕ) ^ u := pow_pos (by omega) u
    have he : 2 ^ (u + 1) - 1 = 2 * (2 ^ u - 1) + 1 := by
      rw [pow_succ]
      omega
    rw [he, binaryWeight_double_add_one, ih]

theorem binaryLength_pos {n : ℕ} (hn : 0 < n) : 0 < binaryLength n := by
  exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))

theorem binaryLength_le_iff (n u : ℕ) : binaryLength n ≤ u ↔ n < 2 ^ u :=
  Nat.digits_length_le_iff (by omega : 1 < 2) n

theorem binaryLength_double {n : ℕ} (hn : 0 < n) :
    binaryLength (2 * n) = binaryLength n + 1 := by
  unfold binaryLength
  rw [show 2 * n = 0 + 2 * n by omega,
    Nat.digits_add 2 (by omega) 0 n (by omega) (Or.inr (by omega))]
  rfl

theorem binaryLength_rec {n : ℕ} (hn : 0 < n) :
    binaryLength n = binaryLength (n / 2) + 1 := by
  unfold binaryLength
  rw [Nat.digits_eq_cons_digits_div (by omega : 1 < 2) (by omega)]
  rfl

/-- A positive multiple of a Mersenne number has at least `u` binary ones. -/
theorem mersenne_dvd_binaryWeight_le {u n : ℕ} (hu : 1 ≤ u) (hn : 0 < n)
    (hd : 2 ^ u - 1 ∣ n) : u ≤ binaryWeight n := by
  have hb : 2 ≤ (2 : ℕ) ^ u := by
    exact le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hu)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 2 ^ u
    · have hm : 2 ^ u - 1 ≤ n := Nat.le_of_dvd hn hd
      have he : n = 2 ^ u - 1 := by omega
      simp [he, binaryWeight_mersenne]
    · let s := n % 2 ^ u + n / 2 ^ u
      have hmod := Nat.mod_lt n (by omega : 0 < (2 : ℕ) ^ u)
      have hdiv := Nat.mod_add_div n (2 ^ u)
      have hq : 0 < n / 2 ^ u := Nat.div_pos (by omega) (by omega)
      have hspos : 0 < s := by dsimp [s]; omega
      have hsn : s < n := by
        dsimp [s]
        nlinarith
      have he : n = (2 ^ u - 1) * (n / 2 ^ u) + s := by
        dsimp [s]
        have hpow : 2 ^ u = (2 ^ u - 1) + 1 := by omega
        nlinarith
      have hsd : 2 ^ u - 1 ∣ s := by
        apply Nat.dvd_of_mod_eq_zero
        have hz := Nat.mod_eq_zero_of_dvd hd
        rw [he, Nat.add_mod] at hz
        simpa using hz
      have hi := ih s hsn hspos hsd
      have hw := binaryWeight_add_le (n % 2 ^ u) (n / 2 ^ u)
      rw [binaryWeight_mod_pow_add_div_pow] at hw
      exact hi.trans hw

/-- The residue fact in the recorded proof, valid for every positive input. -/
theorem sparse_mersenne_not_dvd {u n : ℕ} (hu : 1 ≤ u) (hn : 0 < n)
    (hw : binaryWeight n < u) : ¬(2 ^ u - 1 ∣ n) := by
  intro hd
  exact (Nat.not_lt_of_ge (mersenne_dvd_binaryWeight_le hu hn hd)) hw

theorem sparse_mersenne_mod_pos {u n : ℕ} (hu : 1 ≤ u) (hn : 0 < n)
    (hw : binaryWeight n < u) : 0 < n % (2 ^ u - 1) := by
  apply Nat.pos_of_ne_zero
  intro hz
  exact sparse_mersenne_not_dvd hu hn hw (Nat.dvd_of_mod_eq_zero hz)

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessBits.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

The binary subsets used to select return arcs. Mathlib already proves the
finite-set/power-of-two representation; the lemmas here connect that result
to the exact binary weight and length used by the division estimate.
-/

namespace HartkeMatchingExcess

open Finset

def binaryPositions (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

theorem bitIndices_length (n : ℕ) : n.bitIndices.length = binaryWeight n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b <;> simp_all

theorem binaryPositions_card (n : ℕ) : (binaryPositions n).card = binaryWeight n := by
  rw [binaryPositions, List.toFinset_card_of_nodup Nat.bitIndices_nodup, bitIndices_length]

theorem binaryPositions_sum (n : ℕ) : ∑ i ∈ binaryPositions n, 2 ^ i = n :=
  Finset.sum_toFinset_bitIndices_two_pow n

theorem binaryPositions_lt_length {n i : ℕ} (hi : i ∈ binaryPositions n) :
    i < binaryLength n := by
  have hi' : i ∈ n.bitIndices := List.mem_toFinset.mp hi
  have hp := Nat.two_pow_le_of_mem_bitIndices hi'
  have hn : n < 2 ^ binaryLength n := (binaryLength_le_iff n _).mp le_rfl
  by_contra hge
  have hpow : (2 : ℕ) ^ binaryLength n ≤ 2 ^ i :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem binaryPositions_subset_range (n : ℕ) :
    binaryPositions n ⊆ range (binaryLength n) := by
  intro i hi
  exact mem_range.mpr (binaryPositions_lt_length hi)

theorem binary_subset_sum_below {r k : ℕ} (hr : r < 2 ^ k) :
    ∃ S : Finset ℕ, S ⊆ range k ∧ ∑ i ∈ S, 2 ^ i = r := by
  refine ⟨binaryPositions r, ?_, binaryPositions_sum r⟩
  have hl : binaryLength r ≤ k := (binaryLength_le_iff r k).mpr hr
  intro i hi
  exact mem_range.mpr (lt_of_lt_of_le (binaryPositions_lt_length hi) hl)

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessWeights.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Closed forms for the actual path/cycle-cover counts, including every deleted
arc `1 → u` with `u ≥ 2`. These are derived from the permutation bijection,
not assumed as a combinatorial counting formula.
-/

namespace HartkeMatchingExcess

open Finset

variable {R : ℕ}

theorem fin_Iio_succ (i : Fin R) :
    Iio i.succ = insert i.castSucc (Iio i.castSucc) := by
  ext x
  simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff,
    Fin.val_succ, Fin.val_castSucc]
  omega

theorem pathCount_all_column (A : Fin (R + 1) → Fin (R + 1) → Prop) [DecidableRel A]
    (j : Fin (R + 1)) (hj : j ≠ 0) (hA : ∀ i, A i j) :
    pathCount A j = ∑ i ∈ Iio j, pathCount A i := by
  rw [pathCount_rec A j hj]
  simp only [hA, filter_true]

theorem pathCount_succ_column (A : Fin (R + 1) → Fin (R + 1) → Prop) [DecidableRel A]
    (j : Fin R) (hA : ∀ i, A i j.succ) :
    pathCount A j.succ = pathCount A j.castSucc + ∑ i ∈ Iio j.castSucc, pathCount A i := by
  rw [pathCount_all_column A j.succ j.succ_ne_zero hA, fin_Iio_succ,
    sum_insert (by simp)]

theorem pathCount_succ_double (A : Fin (R + 1) → Fin (R + 1) → Prop) [DecidableRel A]
    (j : Fin R) (hj : j.castSucc ≠ 0)
    (hA : ∀ i, A i j.castSucc) (hA' : ∀ i, A i j.succ) :
    pathCount A j.succ = 2 * pathCount A j.castSucc := by
  rw [pathCount_succ_column A j hA', ← pathCount_all_column A j.castSucc hj hA]
  omega

theorem pathCount_initial_binary (A : Fin (R + 1) → Fin (R + 1) → Prop) [DecidableRel A]
    (K : ℕ) (hA : ∀ i j, j.val < K → A i j) (j : Fin (R + 1)) (hj : j.val < K) :
    pathCount A j = if j = 0 then 1 else 2 ^ (j.val - 1) := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hprev : j.castSucc.val < K := by
      change j.val < K
      have hjv : j.val + 1 < K := hj
      omega
    have hi := ih hprev
    rw [pathCount_succ_column A j (fun i => hA i j.succ hj)]
    by_cases hj0 : j.castSucc = 0
    · have hv : j.val = 0 := by simpa using congrArg Fin.val hj0
      simp [hj0, hv]
    · rw [← pathCount_all_column A j.castSucc hj0 (fun i => hA i j.castSucc hprev),
        hi, if_neg hj0, if_neg j.succ_ne_zero]
      have hv : 0 < j.val := by
        have := Fin.pos_iff_ne_zero.mpr hj0
        exact this
      have he : j.succ.val - 1 = (j.castSucc.val - 1) + 1 := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      rw [he, pow_succ]
      omega

theorem pathCount_binary (j : Fin (R + 1)) :
    pathCount (fun _ _ : Fin (R + 1) => True) j =
      if j = 0 then 1 else 2 ^ (j.val - 1) :=
  pathCount_initial_binary _ (R + 1) (fun _ _ _ => True.intro) j j.isLt

def withoutOneArc (u : Fin (R + 1)) (i j : Fin (R + 1)) : Prop :=
  ¬(i.val = 1 ∧ j.val = u.val)

instance (u : Fin (R + 1)) : DecidableRel (withoutOneArc u) :=
  fun i j => inferInstanceAs (Decidable (¬(i.val = 1 ∧ j.val = u.val)))

theorem pathCount_deleted_before (u j : Fin (R + 1)) (hj : j < u) :
    pathCount (withoutOneArc u) j = if j = 0 then 1 else 2 ^ (j.val - 1) := by
  apply pathCount_initial_binary (withoutOneArc u) u.val _ j hj
  intro i j hj
  unfold withoutOneArc
  omega

theorem pathCount_deleted_sum_before (u : Fin (R + 1)) (hu : u ≠ 0) :
    (∑ j ∈ Iio u, pathCount (withoutOneArc u) j) = 2 ^ (u.val - 1) := by
  calc
    (∑ j ∈ Iio u, pathCount (withoutOneArc u) j) =
        ∑ j ∈ Iio u, pathCount (fun _ _ : Fin (R + 1) => True) j := by
      apply sum_congr rfl
      intro j hj
      rw [pathCount_deleted_before u j (mem_Iio.mp hj), pathCount_binary]
    _ = pathCount (fun _ _ : Fin (R + 1) => True) u :=
      (pathCount_all_column _ u hu (fun _ => True.intro)).symm
    _ = 2 ^ (u.val - 1) := by rw [pathCount_binary, if_neg hu]

theorem pathCount_deleted_at_add_one (u : Fin (R + 1)) (hu : 2 ≤ u.val) :
    pathCount (withoutOneArc u) u + 1 = 2 ^ (u.val - 1) := by
  let one : Fin (R + 1) := ⟨1, by have := u.isLt; omega⟩
  have hone : one < u := by change 1 < u.val; omega
  have hu0 : u ≠ 0 := by
    intro h
    have hv : u.val = 0 := congrArg Fin.val h
    omega
  have hpc : pathCount (withoutOneArc u) one = 1 := by
    rw [pathCount_deleted_before u one hone]
    simp [one]
  have hfilter : (Iio u).filter (fun i => withoutOneArc u i u) = (Iio u).erase one := by
    ext i
    have hne : i ≠ one ↔ i.val ≠ 1 := by
      constructor
      · intro h hv
        exact h (Fin.ext hv)
      · intro h he
        exact h (congrArg Fin.val he)
    simp only [mem_filter, mem_Iio, withoutOneArc, and_true, mem_erase, hne]
    exact and_comm
  calc
    pathCount (withoutOneArc u) u + 1 =
        (∑ i ∈ (Iio u).erase one, pathCount (withoutOneArc u) i) +
          pathCount (withoutOneArc u) one := by
      rw [pathCount_rec _ u hu0, hfilter, hpc]
    _ = ∑ i ∈ Iio u, pathCount (withoutOneArc u) i :=
      sum_erase_add _ _ (mem_Iio.mpr hone)
    _ = 2 ^ (u.val - 1) := pathCount_deleted_sum_before u hu0

theorem pathCount_deleted_at (u : Fin (R + 1)) (hu : 2 ≤ u.val) :
    pathCount (withoutOneArc u) u = 2 ^ (u.val - 1) - 1 := by
  have := pathCount_deleted_at_add_one u hu
  omega

theorem pathCount_deleted_after (u j : Fin (R + 1)) (hu : 2 ≤ u.val) (hj : u < j) :
    pathCount (withoutOneArc u) j = (2 ^ u.val - 1) * 2 ^ (j.val - u.val - 1) := by
  induction j using Fin.induction with
  | zero => exact False.elim ((not_lt_of_ge (Fin.zero_le _)) hj)
  | succ j ih =>
    have hcol : ∀ i, withoutOneArc u i j.succ := by
      intro i
      unfold withoutOneArc
      have := Fin.lt_def.mp hj
      omega
    have hprev : u ≤ j.castSucc := by
      change u.val ≤ j.val
      have := Fin.lt_def.mp hj
      simp only [Fin.val_succ] at this
      omega
    by_cases heq : j.castSucc = u
    · have hv : j.val = u.val := congrArg Fin.val heq
      have hu0 : u ≠ 0 := by
        intro h
        have hv : u.val = 0 := congrArg Fin.val h
        omega
      rw [pathCount_succ_column _ j hcol, heq,
        pathCount_deleted_sum_before u hu0]
      have hp := pathCount_deleted_at_add_one u hu
      have hexp : j.succ.val - u.val - 1 = 0 := by simp [hv]
      rw [hexp, pow_zero, mul_one]
      have he : u.val = (u.val - 1) + 1 := by omega
      have hpow : (2 : ℕ) ^ u.val = 2 ^ (u.val - 1) * 2 := by
        nth_rw 1 [he]
        rw [pow_succ]
      omega
    · have hlt : u < j.castSucc := lt_of_le_of_ne hprev (Ne.symm heq)
      have hp0 : j.castSucc ≠ 0 := by
        intro h
        rw [h] at hlt
        exact (not_lt_of_ge (Fin.zero_le _)) hlt
      have hcolPrev : ∀ i, withoutOneArc u i j.castSucc := by
        intro i
        unfold withoutOneArc
        have := Fin.lt_def.mp hlt
        omega
      rw [pathCount_succ_double _ j hp0 hcolPrev hcol, ih hlt]
      have hexp : j.succ.val - u.val - 1 = (j.castSucc.val - u.val - 1) + 1 := by
        have := Fin.lt_def.mp hlt
        simp only [Fin.val_succ, Fin.val_castSucc] at *
        omega
      rw [hexp, pow_succ]
      ac_rfl

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessReturnEdges.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Exact cardinalities of the unordered edges in the return-arc construction,
including the deleted increasing arc. These connect the combinatorial
weights to the actual excess of the finite simple graph.
-/

namespace HartkeMatchingExcess

open SimpleGraph Finset

variable {R : ℕ}

def fullReturnGraph (J : Finset (Fin (R + 1))) :
    SimpleGraph (Fin (R + 1) ⊕ Fin (R + 1)) :=
  splitGraph (returnDigraph (fun _ _ => True) J)

def deletedReturnGraph (u : Fin (R + 1)) (J : Finset (Fin (R + 1))) :
    SimpleGraph (Fin (R + 1) ⊕ Fin (R + 1)) :=
  splitGraph (returnDigraph (withoutOneArc u) J)

theorem fullReturnGraph_empty : fullReturnGraph (∅ : Finset (Fin (R + 1))) = baseGraph R := by
  ext x y
  cases x <;> cases y <;>
    simp [fullReturnGraph, baseGraph, splitGraph, returnDigraph, le_iff_eq_or_lt]

theorem fullReturnGraph_insert (j : Fin (R + 1)) (J : Finset (Fin (R + 1))) :
    fullReturnGraph (insert j J) =
      fullReturnGraph J ⊔ SimpleGraph.edge (Sum.inl j) (Sum.inr 0) := by
  ext x y
  cases x <;> cases y <;>
    simp only [fullReturnGraph, splitGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      returnDigraph, mem_insert, and_true, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, false_and, or_false, false_or,
      ]
  all_goals tauto

theorem fullReturnGraph_not_return {j : Fin (R + 1)} {J : Finset (Fin (R + 1))}
    (hj0 : j ≠ 0) (hj : j ∉ J) :
    ¬(fullReturnGraph J).Adj (Sum.inl j) (Sum.inr 0) := by
  simp [fullReturnGraph, splitGraph, returnDigraph, hj0, hj]

theorem edgeSet_card_sup_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x y : V) (hn : ¬G.Adj x y) (hxy : x ≠ y) :
    Nat.card (G ⊔ SimpleGraph.edge x y).edgeSet = Nat.card G.edgeSet + 1 := by
  classical
  simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using
    G.card_edgeFinset_sup_edge hn hxy

theorem fullReturnGraph_edge_card (J : Finset (Fin (R + 1))) (hJ : 0 ∉ J) :
    Nat.card (fullReturnGraph J).edgeSet = (R + 1) ^ 2 + J.card := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [fullReturnGraph_empty, baseGraph_edge_card]
    simp only [card_empty, add_zero]
  | @insert j J hj ih =>
    have hj0 : j ≠ 0 := by intro h; apply hJ; simp [h]
    have hJ0 : 0 ∉ J := fun h => hJ (mem_insert_of_mem h)
    rw [fullReturnGraph_insert,
      edgeSet_card_sup_edge _ _ _ (fullReturnGraph_not_return hj0 hj) (by simp),
      ih hJ0, card_insert_of_notMem hj]
    omega

def oneIndex (u : Fin (R + 1)) (hu : 2 ≤ u.val) : Fin (R + 1) :=
  ⟨1, by have := u.isLt; omega⟩

theorem deletedReturnDigraph_iff (u : Fin (R + 1)) (hu : 2 ≤ u.val)
    (J : Finset (Fin (R + 1))) (i j : Fin (R + 1)) :
    returnDigraph (fun _ _ => True) J i j ↔
      returnDigraph (withoutOneArc u) J i j ∨ (i = oneIndex u hu ∧ j = u) := by
  constructor
  · intro h
    rcases h with h | ⟨h, _⟩ | h
    · exact Or.inl (Or.inl h)
    · by_cases hdel : i.val = 1 ∧ j.val = u.val
      · exact Or.inr ⟨Fin.ext hdel.1, Fin.ext hdel.2⟩
      · exact Or.inl (Or.inr (Or.inl ⟨h, hdel⟩))
    · exact Or.inl (Or.inr (Or.inr h))
  · rintro (h | ⟨hi, hj⟩)
    · rcases h with h | ⟨h, _⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, trivial⟩)
      · exact Or.inr (Or.inr h)
    · rw [hi, hj]
      exact Or.inr (Or.inl ⟨by change 1 < u.val; omega, trivial⟩)

theorem fullReturnGraph_eq_deleted_sup_edge (u : Fin (R + 1)) (hu : 2 ≤ u.val)
    (J : Finset (Fin (R + 1))) :
    fullReturnGraph J =
      deletedReturnGraph u J ⊔ SimpleGraph.edge (Sum.inl (oneIndex u hu)) (Sum.inr u) := by
  ext x y
  cases x <;> cases y <;>
    simp [fullReturnGraph, deletedReturnGraph, splitGraph, SimpleGraph.edge_adj,
      deletedReturnDigraph_iff u hu J, and_comm]

theorem deletedReturnGraph_not_deleted (u : Fin (R + 1)) (hu : 2 ≤ u.val)
    (J : Finset (Fin (R + 1))) :
    ¬(deletedReturnGraph u J).Adj (Sum.inl (oneIndex u hu)) (Sum.inr u) := by
  have hne : oneIndex u hu ≠ u := by
    intro h
    have hv := congrArg Fin.val h
    change 1 = u.val at hv
    omega
  have hu0 : u ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change u.val = 0 at hv
    omega
  change ¬(oneIndex u hu = u ∨
    (oneIndex u hu < u ∧ withoutOneArc u (oneIndex u hu) u) ∨ u = 0 ∧ oneIndex u hu ∈ J)
  simp only [hne, hu0, false_or, false_and, or_false]
  rintro ⟨_, h⟩
  exact h ⟨rfl, rfl⟩

theorem deletedReturnGraph_edge_card_add_one (u : Fin (R + 1)) (hu : 2 ≤ u.val)
    (J : Finset (Fin (R + 1))) (hJ : 0 ∉ J) :
    Nat.card (deletedReturnGraph u J).edgeSet + 1 = (R + 1) ^ 2 + J.card := by
  have h := fullReturnGraph_edge_card J hJ
  rw [fullReturnGraph_eq_deleted_sup_edge u hu J,
    edgeSet_card_sup_edge _ _ _ (deletedReturnGraph_not_deleted u hu J) (by simp)] at h
  exact h

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessSelections.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Finite selections of actual return vertices: the ordinary binary selection,
the complete early residue interval, and the later Mersenne multiples.
-/

namespace HartkeMatchingExcess

open Finset

variable {R : ℕ}

def shiftedEmbedding (S : Finset ℕ) (d : ℕ)
    (h : ∀ i ∈ S, d + i < R + 1) : S ↪ Fin (R + 1) where
  toFun i := ⟨d + i.val, h i.val i.property⟩
  inj' := by
    intro i j he
    apply Subtype.ext
    have hv := congrArg Fin.val he
    change d + i.val = d + j.val at hv
    omega

def shiftedPositions (S : Finset ℕ) (d : ℕ)
    (h : ∀ i ∈ S, d + i < R + 1) : Finset (Fin (R + 1)) :=
  S.attach.map (shiftedEmbedding S d h)

theorem shiftedPositions_card (S : Finset ℕ) (d : ℕ)
    (h : ∀ i ∈ S, d + i < R + 1) :
    (shiftedPositions S d h).card = S.card := by
  simp [shiftedPositions]

theorem shiftedPositions_mem_val (S : Finset ℕ) (d : ℕ)
    (h : ∀ i ∈ S, d + i < R + 1) {j : Fin (R + 1)}
    (hj : j ∈ shiftedPositions S d h) : ∃ i ∈ S, j.val = d + i := by
  obtain ⟨i, _, rfl⟩ := mem_map.mp hj
  exact ⟨i.val, i.property, rfl⟩

theorem shiftedPositions_zero_not_mem (S : Finset ℕ) (d : ℕ)
    (h : ∀ i ∈ S, d + i < R + 1) (hd : 0 < d) :
    (0 : Fin (R + 1)) ∉ shiftedPositions S d h := by
  intro hj
  obtain ⟨i, _, hi⟩ := shiftedPositions_mem_val S d h hj
  change 0 = d + i at hi
  omega

theorem shiftedPositions_sum (S : Finset ℕ) (d : ℕ)
    (h : ∀ i ∈ S, d + i < R + 1) (f : Fin (R + 1) → ℕ) (g : ℕ → ℕ)
    (hf : ∀ i (hi : i ∈ S), f ⟨d + i, h i hi⟩ = g i) :
    (∑ j ∈ shiftedPositions S d h, f j) = ∑ i ∈ S, g i := by
  rw [shiftedPositions, sum_map]
  calc
    (∑ i ∈ S.attach, f (shiftedEmbedding S d h i)) = ∑ i ∈ S.attach, g i.val := by
      apply sum_congr rfl
      intro i _
      exact hf i.val i.property
    _ = ∑ i ∈ S, g i := sum_attach S g

theorem exists_binary_returns (t : ℕ) :
    ∃ J : Finset (Fin (binaryLength t + 1)),
      0 ∉ J ∧ J.card = binaryWeight t ∧
        (∑ j ∈ J, pathCount (fun _ _ : Fin (binaryLength t + 1) => True) j) = t := by
  have hb : ∀ i ∈ binaryPositions t, 1 + i < binaryLength t + 1 := by
    intro i hi
    have := binaryPositions_lt_length hi
    omega
  let J := shiftedPositions (binaryPositions t) 1 hb
  refine ⟨J, shiftedPositions_zero_not_mem _ _ _ (by omega), ?_, ?_⟩
  · dsimp only [J]
    rw [shiftedPositions_card, binaryPositions_card]
  · calc
      (∑ j ∈ J, pathCount (fun _ _ : Fin (binaryLength t + 1) => True) j) =
          ∑ i ∈ binaryPositions t, 2 ^ i := by
        apply shiftedPositions_sum
        intro i hi
        rw [pathCount_binary]
        simp [Fin.ext_iff]
      _ = t := binaryPositions_sum t

theorem exists_early_binary_returns (u : Fin (R + 1)) (hu : 2 ≤ u.val)
    (r : ℕ) (hr : r < 2 ^ (u.val - 1)) :
    ∃ J : Finset (Fin (R + 1)), 0 ∉ J ∧ (∀ j ∈ J, j < u) ∧
      (∑ j ∈ J, pathCount (withoutOneArc u) j) = r := by
  obtain ⟨S, hS, hs⟩ := binary_subset_sum_below hr
  have hb : ∀ i ∈ S, 1 + i < R + 1 := by
    intro i hi
    have := mem_range.mp (hS hi)
    have := u.isLt
    omega
  let J := shiftedPositions S 1 hb
  have hjlt : ∀ j ∈ J, j < u := by
    intro j hj
    obtain ⟨i, hi, hv⟩ := shiftedPositions_mem_val S 1 hb hj
    have := mem_range.mp (hS hi)
    change j.val < u.val
    omega
  refine ⟨J, shiftedPositions_zero_not_mem _ _ _ (by omega), hjlt, ?_⟩
  calc
    (∑ j ∈ J, pathCount (withoutOneArc u) j) = ∑ i ∈ S, 2 ^ i := by
      apply shiftedPositions_sum
      intro i hi
      have hiu : (⟨1 + i, hb i hi⟩ : Fin (R + 1)) < u := by
        have := mem_range.mp (hS hi)
        change 1 + i < u.val
        omega
      rw [pathCount_deleted_before u _ hiu]
      simp [Fin.ext_iff]
    _ = r := hs

theorem exists_early_returns (u : Fin (R + 1)) (hu : 2 ≤ u.val)
    (r : ℕ) (hr : r < 2 ^ u.val - 1) :
    ∃ J : Finset (Fin (R + 1)), 0 ∉ J ∧ (∀ j ∈ J, j ≤ u) ∧
      (∑ j ∈ J, pathCount (withoutOneArc u) j) = r := by
  have hp : 2 ^ u.val = 2 * 2 ^ (u.val - 1) := by
    conv_lhs => rw [show u.val = (u.val - 1) + 1 by omega, pow_succ]
    omega
  by_cases hlo : r < 2 ^ (u.val - 1)
  · obtain ⟨J, hJ0, hJ, hs⟩ := exists_early_binary_returns u hu r hlo
    exact ⟨J, hJ0, fun j hj => (hJ j hj).le, hs⟩
  · let s := r - (2 ^ (u.val - 1) - 1)
    have hs : s < 2 ^ (u.val - 1) := by dsimp [s]; omega
    obtain ⟨J, hJ0, hJ, hsum⟩ := exists_early_binary_returns u hu s hs
    have hu0 : u ≠ 0 := by
      intro h
      have hv : u.val = 0 := congrArg Fin.val h
      omega
    have huJ : u ∉ J := fun h => (lt_irrefl u) (hJ u h)
    refine ⟨insert u J, ?_, ?_, ?_⟩
    · simp [Ne.symm hu0, hJ0]
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact le_rfl
      · exact (hJ j hj).le
    · rw [sum_insert huJ, pathCount_deleted_at u hu, hsum]
      dsimp [s]
      omega

theorem exists_deleted_returns (t u : ℕ) (hu : 2 ≤ u) :
    ∃ (R : ℕ) (v : Fin (R + 1)) (J : Finset (Fin (R + 1))),
      v.val = u ∧ 0 ∉ J ∧ binaryWeight (t / (2 ^ u - 1)) ≤ J.card ∧
        (∑ j ∈ J, pathCount (withoutOneArc v) j) = t := by
  let M := 2 ^ u - 1
  let Q := t / M
  let r := t % M
  let R := u + binaryLength Q
  let v : Fin (R + 1) := ⟨u, by dsimp [R]; omega⟩
  have hv : 2 ≤ v.val := hu
  have hM : 0 < M := by
    have hp : 1 < 2 ^ u := one_lt_pow₀ (by decide) (by omega)
    dsimp [M]
    omega
  have hr : r < 2 ^ v.val - 1 := Nat.mod_lt t hM
  obtain ⟨E, hE0, hE, hsE⟩ := exists_early_returns v hv r hr
  have hb : ∀ i ∈ binaryPositions Q, (u + 1) + i < R + 1 := by
    intro i hi
    have := binaryPositions_lt_length hi
    dsimp [R]
    omega
  let L := shiftedPositions (binaryPositions Q) (u + 1) hb
  have hL0 : 0 ∉ L := shiftedPositions_zero_not_mem _ _ _ (by omega)
  have hL : ∀ j ∈ L, v < j := by
    intro j hj
    obtain ⟨i, _, he⟩ := shiftedPositions_mem_val _ _ _ hj
    change u < j.val
    omega
  have hdis : Disjoint E L := disjoint_left.mpr (by
    intro j hj hj'
    exact (not_lt_of_ge (hE j hj)) (hL j hj'))
  have hcL : L.card = binaryWeight Q := by
    dsimp only [L]
    rw [shiftedPositions_card, binaryPositions_card]
  have hsL : (∑ j ∈ L, pathCount (withoutOneArc v) j) = M * Q := by
    calc
      (∑ j ∈ L, pathCount (withoutOneArc v) j) =
          ∑ i ∈ binaryPositions Q, M * 2 ^ i := by
        apply shiftedPositions_sum
        intro i hi
        have hij : v < (⟨(u + 1) + i, hb i hi⟩ : Fin (R + 1)) := by
          change u < (u + 1) + i
          omega
        rw [pathCount_deleted_after v _ hv hij]
        have hexp : ((u + 1) + i) - u - 1 = i := by omega
        change (2 ^ u - 1) * 2 ^ (((u + 1) + i) - u - 1) = M * 2 ^ i
        rw [hexp]
      _ = M * ∑ i ∈ binaryPositions Q, 2 ^ i := (mul_sum _ _ _).symm
      _ = M * Q := by rw [binaryPositions_sum]
  refine ⟨R, v, E ∪ L, rfl, ?_, ?_, ?_⟩
  · simp [hE0, hL0]
  · change binaryWeight Q ≤ (E ∪ L).card
    rw [← hcL]
    exact card_le_card subset_union_right
  · rw [sum_union hdis, hsE, hsL]
    exact Nat.mod_add_div t M

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessGadgets.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Actual finite simple graphs realizing the two matching-count/excess bounds
for every input. The conclusions count Mathlib's spanning perfect matchings
and genuine unordered edges; no abstract construction premise remains.
-/

namespace HartkeMatchingExcess

open SimpleGraph Finset

theorem binary_graph_witness (t : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)),
      perfectMatchingCount G = t + 1 ∧
        Nat.card G.edgeSet = n ^ 2 + binaryWeight t := by
  obtain ⟨J, hJ, hc, hs⟩ := exists_binary_returns t
  refine ⟨binaryLength t + 1, fullReturnGraph J, ?_, ?_⟩
  · change perfectMatchingCount (splitGraph (returnDigraph (fun _ _ => True) J)) = _
    rw [perfectMatchingCount_returnGraph _ J hJ, hs]
    omega
  · rw [fullReturnGraph_edge_card J hJ, hc]

theorem deleted_graph_witness (t u : ℕ) (hu : 2 ≤ u) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)),
      perfectMatchingCount G = t + 1 ∧
        n ^ 2 + binaryWeight (t / (2 ^ u - 1)) ≤ Nat.card G.edgeSet + 1 := by
  obtain ⟨R, v, J, hv, hJ, hc, hs⟩ := exists_deleted_returns t u hu
  refine ⟨R + 1, deletedReturnGraph v J, ?_, ?_⟩
  · change perfectMatchingCount (splitGraph (returnDigraph (withoutOneArc v) J)) = _
    rw [perfectMatchingCount_returnGraph _ J hJ, hs]
    omega
  · rw [deletedReturnGraph_edge_card_add_one v (by omega) J hJ]
    omega

/-- Excess is measured against one quarter of the actual even vertex count. -/
noncomputable def graphExcess (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)) : ℤ :=
  (Nat.card G.edgeSet : ℤ) - (n : ℤ) ^ 2

theorem binary_excess_witness (t : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)),
      perfectMatchingCount G = t + 1 ∧ graphExcess n G = (binaryWeight t : ℤ) := by
  obtain ⟨n, G, hp, he⟩ := binary_graph_witness t
  refine ⟨n, G, hp, ?_⟩
  unfold graphExcess
  rw [he]
  push_cast
  ring

theorem deleted_excess_witness (t u : ℕ) (hu : 2 ≤ u) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)),
      perfectMatchingCount G = t + 1 ∧
        (binaryWeight (t / (2 ^ u - 1)) : ℤ) - 1 ≤ graphExcess n G := by
  obtain ⟨n, G, hp, he⟩ := deleted_graph_witness t u hu
  refine ⟨n, G, hp, ?_⟩
  have hei : (n : ℤ) ^ 2 + (binaryWeight (t / (2 ^ u - 1)) : ℤ) ≤
      (Nat.card G.edgeSet : ℤ) + 1 := by exact_mod_cast he
  unfold graphExcess
  omega

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessExtensionEdges.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

The two-vertex extension adds exactly |V|+1 unordered edges. Relabeling
returns to the canonical even vertex set and preserves the integer excess.
-/

namespace HartkeMatchingExcess

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

def extendEmbedding (G : SimpleGraph V) : G ↪g extendGraph G where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := by intros; rfl

def extensionEdgeMap (G : SimpleGraph V) : G.edgeSet ⊕ Option V → (extendGraph G).edgeSet
  | .inl e => (extendEmbedding G).mapEdgeSet e
  | .inr none => ⟨s(Sum.inr false, Sum.inr true), by change false ≠ true; decide⟩
  | .inr (some v) => ⟨s(Sum.inl v, Sum.inr false), rfl⟩

theorem extensionEdgeMap_old_ne_new (G : SimpleGraph V) (e : G.edgeSet) (o : Option V) :
    extensionEdgeMap G (.inl e) ≠ extensionEdgeMap G (.inr o) := by
  rcases e with ⟨⟨v,w⟩, hvw⟩
  cases o with
  | none =>
    intro h
    have he := congrArg Subtype.val h
    change s(Sum.inl v, Sum.inl w) = s(Sum.inr false, Sum.inr true) at he
    simp at he
  | some u =>
    intro h
    have he := congrArg Subtype.val h
    change s(Sum.inl v, Sum.inl w) = s(Sum.inl u, Sum.inr false) at he
    simp at he

theorem extensionEdgeMap_injective (G : SimpleGraph V) :
    Function.Injective (extensionEdgeMap G) := by
  intro p q h
  cases p with
  | inl e =>
    cases q with
    | inl f =>
      have he : e = f := (extendEmbedding G).mapEdgeSet.injective h
      exact congrArg Sum.inl he
    | inr o => exact False.elim (extensionEdgeMap_old_ne_new G e o h)
  | inr o =>
    cases q with
    | inl e => exact False.elim (extensionEdgeMap_old_ne_new G e o h.symm)
    | inr p =>
      cases o with
      | none =>
        cases p with
        | none => rfl
        | some v =>
          have he := congrArg Subtype.val h
          change s(Sum.inr false, Sum.inr true) = s(Sum.inl v, Sum.inr false) at he
          simp at he
      | some v =>
        cases p with
        | none =>
          have he := congrArg Subtype.val h
          change s(Sum.inl v, Sum.inr false) = s(Sum.inr false, Sum.inr true) at he
          simp at he
        | some w =>
          have he := congrArg Subtype.val h
          change s(Sum.inl v, Sum.inr false) = s(Sum.inl w, Sum.inr false) at he
          have hvw : v = w := by simpa [Sym2.eq_iff] using he
          subst w
          rfl

theorem extensionEdgeMap_surjective (G : SimpleGraph V) :
    Function.Surjective (extensionEdgeMap G) := by
  rintro ⟨⟨x,y⟩, hxy⟩
  cases x with
  | inl v =>
    cases y with
    | inl w => exact ⟨.inl ⟨s(v,w), hxy⟩, rfl⟩
    | inr b =>
      change b = false at hxy
      subst b
      exact ⟨.inr (some v), rfl⟩
  | inr a =>
    cases y with
    | inl w =>
      change a = false at hxy
      subst a
      exact ⟨.inr (some w), Subtype.ext Sym2.eq_swap⟩
    | inr b =>
      change a ≠ b at hxy
      cases a <;> cases b
      · exact False.elim (hxy rfl)
      · exact ⟨.inr none, rfl⟩
      · exact ⟨.inr none, Subtype.ext Sym2.eq_swap⟩
      · exact False.elim (hxy rfl)

theorem extendGraph_edge_card [Fintype V] (G : SimpleGraph V) :
    Nat.card (extendGraph G).edgeSet = Nat.card G.edgeSet + Fintype.card V + 1 := by
  have he := Nat.card_congr (Equiv.ofBijective (extensionEdgeMap G)
    ⟨extensionEdgeMap_injective G, extensionEdgeMap_surjective G⟩)
  simpa [Nat.card_sum, Nat.card_eq_fintype_card, Nat.add_assoc] using he.symm

theorem extend_canonical_witness (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)) :
    ∃ H : SimpleGraph (Fin (n + 1) ⊕ Fin (n + 1)),
      perfectMatchingCount H = perfectMatchingCount G ∧ graphExcess (n + 1) H = graphExcess n G := by
  classical
  let e : ((Fin n ⊕ Fin n) ⊕ Bool) ≃ (Fin (n + 1) ⊕ Fin (n + 1)) :=
    Fintype.equivOfCardEq (by simp; omega)
  let H := (extendGraph G).comap e.symm
  let iso : H ≃g extendGraph G := SimpleGraph.Iso.comap e.symm (extendGraph G)
  refine ⟨H, (perfectMatchingCount_iso iso).trans (perfectMatchingCount_extendGraph G), ?_⟩
  have he : Nat.card H.edgeSet = Nat.card G.edgeSet + 2 * n + 1 := by
    rw [edge_card_iso iso, extendGraph_edge_card]
    simp
    omega
  unfold graphExcess
  rw [he]
  push_cast
  ring

theorem extend_witness_to (n m : ℕ) (hnm : n ≤ m) (G : SimpleGraph (Fin n ⊕ Fin n)) :
    ∃ H : SimpleGraph (Fin m ⊕ Fin m),
      perfectMatchingCount H = perfectMatchingCount G ∧ graphExcess m H = graphExcess n G := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨G, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨H, hp, he⟩ := ih
    obtain ⟨H', hp', he'⟩ := extend_canonical_witness m H
    exact ⟨H', hp'.trans hp, he'.trans he⟩

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessExtremal.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

The actual extremal constant over all finite even orders. The elementary
alternating-switch bound makes the integer excesses bounded above. Their
maximum is attained; Hetyei's extension realizes that maximum at every
sufficiently large even order. Thus this definition agrees with the eventual
constant in Dudek–Schmitt's theorem used in the original conjecture.
-/

namespace HartkeMatchingExcess

open SimpleGraph Finset

theorem perfectMatching_nonempty_of_pos {V : Type*} {G : SimpleGraph V}
    (hp : 0 < perfectMatchingCount G) : Nonempty (PerfectMatching G) :=
  (Nat.card_pos_iff.mp hp).1

theorem graphExcess_le_count (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n))
    (hp : 0 < perfectMatchingCount G) :
    graphExcess n G ≤ ((perfectMatchingCount G - 1 : ℕ) : ℤ) := by
  obtain ⟨M⟩ := perfectMatching_nonempty_of_pos hp
  have he := edge_card_le_square_add_matchings n (by simp; omega) M
  have hei : (Nat.card G.edgeSet : ℤ) ≤ (n : ℤ) ^ 2 +
      ((perfectMatchingCount G - 1 : ℕ) : ℤ) := by exact_mod_cast he
  unfold graphExcess
  omega

/-- Excesses of all finite simple graphs with exactly `p` perfect matchings.
Every even vertex count is represented; `Fin n ⊕ Fin n` is only a labeling. -/
def excessValues (p : ℕ) : Set ℤ :=
  {c | ∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)),
    perfectMatchingCount G = p ∧ graphExcess n G = c}

/-- The eventual constant `c_p` in the original conjecture. -/
noncomputable def matchingExcess (p : ℕ) : ℤ := sSup (excessValues p)

theorem excessValues_nonempty (p : ℕ) (hp : 0 < p) : (excessValues p).Nonempty := by
  obtain ⟨n, G, hc, he⟩ := binary_excess_witness (p - 1)
  exact ⟨_, n, G, by omega, he⟩

theorem excessValues_bddAbove (p : ℕ) (hp : 0 < p) : BddAbove (excessValues p) := by
  refine ⟨((p - 1 : ℕ) : ℤ), ?_⟩
  rintro c ⟨n, G, hc, rfl⟩
  simpa only [hc] using graphExcess_le_count n G (by omega)

theorem graphExcess_le_matchingExcess (n p : ℕ) (hp : 0 < p)
    (G : SimpleGraph (Fin n ⊕ Fin n)) (hc : perfectMatchingCount G = p) :
    graphExcess n G ≤ matchingExcess p :=
  le_csSup (excessValues_bddAbove p hp) ⟨n, G, hc, rfl⟩

theorem matchingExcess_attained (p : ℕ) (hp : 0 < p) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)),
      perfectMatchingCount G = p ∧ graphExcess n G = matchingExcess p :=
  Int.csSup_mem (excessValues_nonempty p hp) (excessValues_bddAbove p hp)

theorem matchingExcess_le (p : ℕ) (hp : 0 < p) :
    matchingExcess p ≤ ((p - 1 : ℕ) : ℤ) := by
  obtain ⟨n, G, hc, he⟩ := matchingExcess_attained p hp
  rw [← he]
  simpa only [hc] using graphExcess_le_count n G (by omega)

theorem binaryWeight_le_matchingExcess (t : ℕ) :
    (binaryWeight t : ℤ) ≤ matchingExcess (t + 1) := by
  obtain ⟨n, G, hc, he⟩ := binary_excess_witness t
  rw [← he]
  exact graphExcess_le_matchingExcess n (t + 1) (by omega) G hc

theorem deletedWeight_le_matchingExcess (t u : ℕ) (hu : 2 ≤ u) :
    (binaryWeight (t / (2 ^ u - 1)) : ℤ) - 1 ≤ matchingExcess (t + 1) := by
  obtain ⟨n, G, hc, he⟩ := deleted_excess_witness t u hu
  exact he.trans (graphExcess_le_matchingExcess n (t + 1) (by omega) G hc)

theorem matchingExcess_nonneg (p : ℕ) (hp : 0 < p) : 0 ≤ matchingExcess p := by
  have h := binaryWeight_le_matchingExcess (p - 1)
  rw [Nat.sub_add_cancel hp] at h
  exact (Int.natCast_nonneg _).trans h

theorem matchingExcess_eventually_attained (p : ℕ) (hp : 0 < p) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∃ G : SimpleGraph (Fin n ⊕ Fin n),
      perfectMatchingCount G = p ∧ graphExcess n G = matchingExcess p := by
  obtain ⟨n₀, G, hc, he⟩ := matchingExcess_attained p hp
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨H, hp', he'⟩ := extend_witness_to n₀ n hn G
  exact ⟨H, hp'.trans hc, he'.trans he⟩

/-- The largest edge count among graphs on `2*n` vertices with exactly `p`
perfect matchings. It is zero when that set of graphs is empty. -/
noncomputable def extremalEdges (n p : ℕ) : ℕ := by
  classical
  exact univ.sup (fun G : SimpleGraph (Fin n ⊕ Fin n) =>
    if perfectMatchingCount G = p then Nat.card G.edgeSet else 0)

theorem edge_card_le_extremalEdges (n p : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n))
    (hc : perfectMatchingCount G = p) : Nat.card G.edgeSet ≤ extremalEdges n p := by
  classical
  unfold extremalEdges
  have h := Finset.le_sup (f := fun H : SimpleGraph (Fin n ⊕ Fin n) =>
    if perfectMatchingCount H = p then Nat.card H.edgeSet else 0) (mem_univ G)
  simpa only [if_pos hc] using h

theorem extremalEdges_le (n p C : ℕ)
    (h : ∀ G : SimpleGraph (Fin n ⊕ Fin n),
      perfectMatchingCount G = p → Nat.card G.edgeSet ≤ C) : extremalEdges n p ≤ C := by
  classical
  unfold extremalEdges
  apply Finset.sup_le
  intro G _
  split_ifs with hc
  · exact h G hc
  · exact Nat.zero_le _

theorem extremalEdges_eq_of_attained (n p : ℕ) (hp : 0 < p)
    (G : SimpleGraph (Fin n ⊕ Fin n)) (hc : perfectMatchingCount G = p)
    (he : graphExcess n G = matchingExcess p) :
    extremalEdges n p = n ^ 2 + (matchingExcess p).toNat := by
  have hC : ((matchingExcess p).toNat : ℤ) = matchingExcess p :=
    Int.toNat_of_nonneg (matchingExcess_nonneg p hp)
  apply Nat.le_antisymm
  · apply extremalEdges_le
    intro H hH
    have hx := graphExcess_le_matchingExcess n p hp H hH
    unfold graphExcess at hx
    have hi : (Nat.card H.edgeSet : ℤ) ≤ (n : ℤ) ^ 2 +
        ((matchingExcess p).toNat : ℤ) := by omega
    exact_mod_cast hi
  · have hcard : Nat.card G.edgeSet = n ^ 2 + (matchingExcess p).toNat := by
      unfold graphExcess at he
      have hi : (Nat.card G.edgeSet : ℤ) = (n : ℤ) ^ 2 +
          ((matchingExcess p).toNat : ℤ) := by omega
      exact_mod_cast hi
    rw [← hcard]
    exact edge_card_le_extremalEdges n p G hc

/-- The exact eventual formula defining the source's `c_p`; no earlier
extremal theorem is assumed as an axiom or a hypothesis. -/
theorem extremalEdges_eventually (p : ℕ) (hp : 0 < p) :
    ∃ n₀, ∀ n, n₀ ≤ n →
      (extremalEdges n p : ℤ) = (n : ℤ) ^ 2 + matchingExcess p := by
  obtain ⟨n₀, h₀⟩ := matchingExcess_eventually_attained p hp
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨G, hc, he⟩ := h₀ n hn
  rw [extremalEdges_eq_of_attained n p hp G hc he]
  push_cast
  rw [Int.toNat_of_nonneg (matchingExcess_nonneg p hp)]

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessDivision.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

The all-input Mersenne-division estimate in Section 2 of the existing proof.
The proof below uses the bit length of the nonzero remainder as a potential.
If an input bit and the corresponding quotient bit are both zero, that
potential increases by one; every other step costs at most `u`. This is the
same zero-run argument, without an auxiliary imperative division algorithm.

The final arithmetic implication remains explicitly conditional on the two
graph-construction lower bounds. It is not an axiom and is not, by itself,
a complete formalization of the named graph conjecture.
-/

namespace HartkeMatchingExcess

private theorem binaryLength_one : binaryLength 1 = 1 := by
  rw [binaryLength_rec (by omega : 0 < 1)]
  simp

private theorem binary_division_potential {u n : ℕ} (hu : 2 ≤ u) (hn : 0 < n)
    (hw : binaryWeight n < u) :
    binaryLength n + u ≤
      u * (binaryWeight n + binaryWeight (n / (2 ^ u - 1))) +
        binaryLength (n % (2 ^ u - 1)) := by
  have hb : 4 ≤ (2 : ℕ) ^ u :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hu)
  have hM : 0 < (2 : ℕ) ^ u - 1 := by omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ha : n / 2 = 0
    · have hn1 : n = 1 := by omega
      subst n
      simp only [binaryLength_one, binaryWeight_one,
        Nat.div_eq_of_lt (by omega : 1 < 2 ^ u - 1), binaryWeight_zero,
        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ u - 1)]
      omega
    · have haPos : 0 < n / 2 := by omega
      have hwRec := binaryWeight_rec n
      have hwa : binaryWeight (n / 2) < u := by omega
      have hi := ih (n / 2) (Nat.div_lt_self hn (by omega)) haPos hwa
      have hquot : n / (2 ^ u - 1) / 2 = n / 2 / (2 ^ u - 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
      have hwq := binaryWeight_rec (n / (2 ^ u - 1))
      rw [hquot] at hwq
      have hbit := Nat.mod_lt n (by omega : 0 < 2)
      have hqbit := Nat.mod_lt (n / (2 ^ u - 1)) (by omega : 0 < 2)
      have hrPos : 0 < n % (2 ^ u - 1) := sparse_mersenne_mod_pos (by omega) hn hw
      have hrOldPos : 0 < (n / 2) % (2 ^ u - 1) :=
        sparse_mersenne_mod_pos (by omega) haPos hwa
      have hrOldLt := Nat.mod_lt (n / 2) hM
      have hlOld : binaryLength ((n / 2) % (2 ^ u - 1)) ≤ u :=
        (binaryLength_le_iff _ _).mpr (by omega)
      have hlPos := binaryLength_pos hrPos
      have hnRec := Nat.mod_add_div n 2
      have haRec := Nat.mod_add_div (n / 2) (2 ^ u - 1)
      have hqRec := Nat.mod_add_div (n / (2 ^ u - 1)) 2
      rw [hquot] at hqRec
      have hrRec := Nat.mod_add_div n (2 ^ u - 1)
      have hrStep :
          n % (2 ^ u - 1) + (2 ^ u - 1) * ((n / (2 ^ u - 1)) % 2) =
            2 * ((n / 2) % (2 ^ u - 1)) + n % 2 := by
        nlinarith
      rw [binaryLength_rec hn]
      by_cases hbits : n % 2 + (n / (2 ^ u - 1)) % 2 = 0
      · have hb0 : n % 2 = 0 := by omega
        have hd0 : (n / (2 ^ u - 1)) % 2 = 0 := by omega
        have hrEq : n % (2 ^ u - 1) = 2 * ((n / 2) % (2 ^ u - 1)) := by
          simpa [hb0, hd0] using hrStep
        rw [hrEq, binaryLength_double hrOldPos]
        have hwEq : binaryWeight n + binaryWeight (n / (2 ^ u - 1)) =
            binaryWeight (n / 2) + binaryWeight (n / 2 / (2 ^ u - 1)) := by
          omega
        rw [hwEq]
        omega
      · have hmore : binaryWeight (n / 2) + binaryWeight (n / 2 / (2 ^ u - 1)) + 1 ≤
            binaryWeight n + binaryWeight (n / (2 ^ u - 1)) := by
          omega
        have hmul := Nat.mul_le_mul_left u hmore
        nlinarith

/-- The full long-division estimate, with no bound on the integer input. -/
theorem mersenne_division_weight_bound {u n : ℕ} (hu : 2 ≤ u) (hn : 0 < n)
    (hw : binaryWeight n < u) :
    binaryLength n ≤ u * (binaryWeight n + binaryWeight (n / (2 ^ u - 1))) := by
  have hi := binary_division_potential hu hn hw
  have hb : 4 ≤ (2 : ℕ) ^ u :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hu)
  have hr := Nat.mod_lt n (by omega : 0 < (2 : ℕ) ^ u - 1)
  have hl : binaryLength (n % (2 ^ u - 1)) ≤ u :=
    (binaryLength_le_iff _ _).mpr (by omega)
  omega

theorem sparse_division_weight_bound {n : ℕ} (hn : 0 < n) :
    binaryLength n ≤ (binaryWeight n + 1) *
      (binaryWeight n + binaryWeight (n / (2 ^ (binaryWeight n + 1) - 1))) := by
  have hp := binaryWeight_pos hn
  exact mersenne_division_weight_bound (by omega) hn (by omega)

/-- The arithmetic conclusion when both documented graph witnesses are available. -/
theorem binaryLength_le_excess_bound {n C : ℕ} (hn : 0 < n)
    (hbinary : binaryWeight n ≤ C)
    (hdeleted : binaryWeight (n / (2 ^ (binaryWeight n + 1) - 1)) ≤ C + 1) :
    binaryLength n ≤ (2 * C + 1) * (C + 1) := by
  have hi := sparse_division_weight_bound hn
  have hm : (binaryWeight n + 1) *
        (binaryWeight n + binaryWeight (n / (2 ^ (binaryWeight n + 1) - 1))) ≤
      (C + 1) * (2 * C + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- A bound on both witness excesses forces a finite bound on the matching count. -/
theorem input_lt_of_excess_bounds {n C : ℕ} (hn : 0 < n)
    (hbinary : binaryWeight n ≤ C)
    (hdeleted : binaryWeight (n / (2 ^ (binaryWeight n + 1) - 1)) ≤ C + 1) :
    n < 2 ^ ((2 * C + 1) * (C + 1)) := by
  exact (binaryLength_le_iff n _).mp (binaryLength_le_excess_bound hn hbinary hdeleted)

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessDivergence.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

The two actual graph witnesses, the Mersenne-division estimate, and the
attained extremal constant prove Conjecture 9.15 in its full tail-minimum
form. The quantitative square-root bound is the bound recorded by Cinna
Davis in the existing entry, commit a84f0efd3a7899a73c78019e48b3dfdf62e6a0d7.
-/

namespace HartkeMatchingExcess

open Filter

theorem binaryLength_le_matchingExcess (p : ℕ) (hp : 2 ≤ p) :
    binaryLength (p - 1) ≤
      (2 * (matchingExcess p).toNat + 1) * ((matchingExcess p).toNat + 1) := by
  have hpos : 0 < p - 1 := by omega
  have hC : ((matchingExcess p).toNat : ℤ) = matchingExcess p :=
    Int.toNat_of_nonneg (matchingExcess_nonneg p (by omega))
  have hb := binaryWeight_le_matchingExcess (p - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hb
  have hw := binaryWeight_pos hpos
  have hd := deletedWeight_le_matchingExcess (p - 1) (binaryWeight (p - 1) + 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hd
  apply binaryLength_le_excess_bound hpos
  · have hi : (binaryWeight (p - 1) : ℤ) ≤ ((matchingExcess p).toNat : ℤ) := by omega
    exact_mod_cast hi
  · have hi : (binaryWeight ((p - 1) / (2 ^ (binaryWeight (p - 1) + 1) - 1)) : ℤ) ≤
        ((matchingExcess p).toNat : ℤ) + 1 := by omega
    exact_mod_cast hi

/-- The explicit estimate in the recorded proof, for every `p ≥ 2`. -/
theorem matchingExcess_sqrt_lower_bound (p : ℕ) (hp : 2 ≤ p) :
    (Real.sqrt (8 * (binaryLength (p - 1) : ℝ) + 1) - 3) / 4 ≤
      (matchingExcess p : ℝ) := by
  have hN := binaryLength_le_matchingExcess p hp
  have hi : (binaryLength (p - 1) : ℤ) ≤
      (2 * ((matchingExcess p).toNat : ℤ) + 1) *
        (((matchingExcess p).toNat : ℤ) + 1) := by exact_mod_cast hN
  rw [Int.toNat_of_nonneg (matchingExcess_nonneg p (by omega))] at hi
  have hr : (binaryLength (p - 1) : ℝ) ≤
      (2 * (matchingExcess p : ℝ) + 1) * ((matchingExcess p : ℝ) + 1) := by
    exact_mod_cast hi
  have hc : 0 ≤ (matchingExcess p : ℝ) := by
    exact_mod_cast matchingExcess_nonneg p (by omega)
  have hs : Real.sqrt (8 * (binaryLength (p - 1) : ℝ) + 1) ≤
      4 * (matchingExcess p : ℝ) + 3 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith
  linarith

/-- A uniform explicit cutoff for any prescribed integer excess bound. -/
def excessCutoff (B : ℕ) : ℕ := 2 ^ ((2 * B + 1) * (B + 1)) + 1

theorem excessCutoff_pos (B : ℕ) : 0 < excessCutoff B := by
  exact Nat.zero_lt_succ _

theorem matchingExcess_gt_of_large (B p : ℕ) (hp : excessCutoff B ≤ p) :
    (B : ℤ) < matchingExcess p := by
  have hpow : 0 < (2 : ℕ) ^ ((2 * B + 1) * (B + 1)) := pow_pos (by omega) _
  have hpos : 0 < p - 1 := by unfold excessCutoff at hp; omega
  by_contra h
  have hle : matchingExcess p ≤ (B : ℤ) := le_of_not_gt h
  have hb := binaryWeight_le_matchingExcess (p - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hb
  have hw := binaryWeight_pos hpos
  have hd := deletedWeight_le_matchingExcess (p - 1) (binaryWeight (p - 1) + 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hd
  have hb' : binaryWeight (p - 1) ≤ B := by exact_mod_cast hb.trans hle
  have hd' : binaryWeight ((p - 1) / (2 ^ (binaryWeight (p - 1) + 1) - 1)) ≤ B + 1 := by
    have hi : (binaryWeight ((p - 1) / (2 ^ (binaryWeight (p - 1) + 1) - 1)) : ℤ) ≤
        (B : ℤ) + 1 := by omega
    exact_mod_cast hi
  have hsmall := input_lt_of_excess_bounds hpos hb' hd'
  unfold excessCutoff at hp
  omega

theorem matchingExcess_tendsto : Tendsto matchingExcess atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨excessCutoff b.toNat, fun p hp => ?_⟩
  have h := matchingExcess_gt_of_large b.toNat p hp
  omega

/-- The source's tail set `{c_q : q ≥ p}`. -/
def tailValues (p : ℕ) : Set ℤ := matchingExcess '' {q : ℕ | p ≤ q}

/-- The tail minimum `m_p` in Conjecture 9.15. -/
noncomputable def tailMinimum (p : ℕ) : ℤ := sInf (tailValues p)

theorem tailValues_nonempty (p : ℕ) : (tailValues p).Nonempty :=
  ⟨matchingExcess p, p, by change p ≤ p; exact le_rfl, rfl⟩

theorem tailValues_bddBelow (p : ℕ) (hp : 0 < p) : BddBelow (tailValues p) := by
  refine ⟨0, ?_⟩
  rintro c ⟨q, hq, rfl⟩
  change p ≤ q at hq
  exact matchingExcess_nonneg q (by omega)

theorem tailMinimum_attained (p : ℕ) (hp : 0 < p) :
    ∃ q : ℕ, p ≤ q ∧ matchingExcess q = tailMinimum p :=
  Int.csInf_mem (tailValues_nonempty p) (tailValues_bddBelow p hp)

theorem tailMinimum_le (p q : ℕ) (hp : 0 < p) (hq : p ≤ q) :
    tailMinimum p ≤ matchingExcess q :=
  csInf_le (tailValues_bddBelow p hp) ⟨q, hq, rfl⟩

theorem tailMinimum_gt_of_large (B p : ℕ) (hp : excessCutoff B ≤ p) :
    (B : ℤ) < tailMinimum p := by
  obtain ⟨q, hq, he⟩ := tailMinimum_attained p ((excessCutoff_pos B).trans_le hp)
  rw [← he]
  exact matchingExcess_gt_of_large B q (hp.trans hq)

/-- Full source-matched Conjecture 9.15: the minimum of the eventual
matching-excess constants over every tail tends to positive infinity. -/
theorem conjecture_9_15 : Tendsto tailMinimum atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨excessCutoff b.toNat, fun p hp => ?_⟩
  have h := tailMinimum_gt_of_large b.toNat p hp
  omega

end HartkeMatchingExcess
end

-- ===== from lean/Conjectures/HartkeMatchingExcessStatement.lean =====
section
/-!
# Hartke–Stolee–West–Yancey's matching-excess conjecture

Source-statement bridges: the eventual constant is unique, binary length is
one plus the base-two integer logarithm, and the same quantitative lower
bound holds for the attained minimum of every positive tail.
-/

namespace HartkeMatchingExcess

open Filter

theorem matchingExcess_unique (p : ℕ) (hp : 0 < p) (c : ℤ)
    (hc : ∃ n₀, ∀ n, n₀ ≤ n → (extremalEdges n p : ℤ) = (n : ℤ) ^ 2 + c) :
    c = matchingExcess p := by
  obtain ⟨k, hk⟩ := hc
  obtain ⟨l, hl⟩ := extremalEdges_eventually p hp
  have h₁ := hk (max k l) (Nat.le_max_left k l)
  have h₂ := hl (max k l) (Nat.le_max_right k l)
  omega

theorem binaryLength_eq_log {t : ℕ} (ht : 0 < t) :
    binaryLength t = 1 + Nat.log 2 t := by
  rw [binaryLength, Nat.length_digits 2 t (by omega) (by omega)]
  omega

theorem matchingExcess_log_lower_bound (p : ℕ) (hp : 2 ≤ p) :
    (Real.sqrt (8 * ((1 + Nat.log 2 (p - 1) : ℕ) : ℝ) + 1) - 3) / 4 ≤
      (matchingExcess p : ℝ) := by
  have h := matchingExcess_sqrt_lower_bound p hp
  rwa [binaryLength_eq_log (by omega : 0 < p - 1)] at h

theorem tailMinimum_sqrt_lower_bound (p : ℕ) (hp : 2 ≤ p) :
    (Real.sqrt (8 * (binaryLength (p - 1) : ℝ) + 1) - 3) / 4 ≤
      (tailMinimum p : ℝ) := by
  obtain ⟨q, hpq, he⟩ := tailMinimum_attained p (by omega)
  have h := matchingExcess_sqrt_lower_bound q (hp.trans hpq)
  rw [he] at h
  have hN : binaryLength (p - 1) ≤ binaryLength (q - 1) :=
    Nat.le_length_digits_le 2 (p - 1) (q - 1) (Nat.sub_le_sub_right hpq 1)
  have hNr : (binaryLength (p - 1) : ℝ) ≤ (binaryLength (q - 1) : ℝ) := by
    exact_mod_cast hN
  have hs := Real.sqrt_le_sqrt (by linarith :
    8 * (binaryLength (p - 1) : ℝ) + 1 ≤ 8 * (binaryLength (q - 1) : ℝ) + 1)
  linarith

/-- The conclusion holds for any constants specified by the source's exact
finite-order extremal formula, independently of how those constants are named. -/
theorem conjecture_9_15_eventual (c : ℕ → ℤ)
    (hc : ∀ p, 0 < p → ∃ n₀, ∀ n, n₀ ≤ n →
      (extremalEdges n p : ℤ) = (n : ℤ) ^ 2 + c p) :
    Tendsto (fun p : ℕ => sInf (c '' {q : ℕ | p ≤ q})) atTop atTop := by
  have he (p : ℕ) (hp : 0 < p) :
      c '' {q : ℕ | p ≤ q} = tailValues p := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      change p ≤ q at hq
      exact ⟨q, hq, (matchingExcess_unique q (by omega) (c q) (hc q (by omega))).symm⟩
    · rintro ⟨q, hq, rfl⟩
      change p ≤ q at hq
      exact ⟨q, hq, matchingExcess_unique q (by omega) (c q) (hc q (by omega))⟩
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨excessCutoff b.toNat, fun p hp => ?_⟩
  rw [he p ((excessCutoff_pos b.toNat).trans_le hp)]
  change b ≤ tailMinimum p
  have h := tailMinimum_gt_of_large b.toNat p hp
  omega

end HartkeMatchingExcess
end

open Prove2MePerfectMatchingExcess

open scoped BigOperators


/-! ## Bridge to the Prove2Me statement (new in this port) -/

namespace HartkeBridge

open HartkeMatchingExcess

/-- Perfect matchings correspond under a graph isomorphism. -/
noncomputable def perfectMatchingIso {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') :
    {M : G.Subgraph // M.IsPerfectMatching} ≃ {M : G'.Subgraph // M.IsPerfectMatching} where
  toFun M := ⟨M.1.map f.toHom, by
    refine ⟨(SimpleGraph.Subgraph.Iso.isMatching_map f).mpr M.2.1, ?_⟩
    intro w
    rw [SimpleGraph.Subgraph.map_verts]
    exact ⟨f.symm w, M.2.2 _, by simp⟩⟩
  invFun M := ⟨M.1.map f.symm.toHom, by
    refine ⟨(SimpleGraph.Subgraph.Iso.isMatching_map f.symm).mpr M.2.1, ?_⟩
    intro w
    rw [SimpleGraph.Subgraph.map_verts]
    exact ⟨f w, M.2.2 _, by simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    simp only
    rw [← SimpleGraph.Subgraph.map_comp]
    have : f.symm.toHom.comp f.toHom = SimpleGraph.Hom.id := by
      ext v; simp
    rw [this, SimpleGraph.Subgraph.map_id]
  right_inv M := by
    apply Subtype.ext
    simp only
    rw [← SimpleGraph.Subgraph.map_comp]
    have : f.toHom.comp f.symm.toHom = SimpleGraph.Hom.id := by
      ext v; simp
    rw [this, SimpleGraph.Subgraph.map_id]

theorem extremalEdges_eq (n p : ℕ) :
    Prove2MePerfectMatchingExcess.extremalEdges n p = HartkeMatchingExcess.extremalEdges n p := by
  classical
  let e : Fin (2*n) ≃ Fin n ⊕ Fin n := (finCongr (two_mul n)).trans finSumFinEquiv.symm
  set S := {m : ℕ | ∃ G : SimpleGraph (Fin (2*n)),
    Prove2MePerfectMatchingExcess.perfectCount G = p ∧ G.edgeSet.ncard = m} with hS
  have hmem : ∀ m ∈ S, m ≤ HartkeMatchingExcess.extremalEdges n p := by
    rintro m ⟨G, hG, rfl⟩
    let f : G ≃g G.map e.toEmbedding := SimpleGraph.Iso.map e G
    have hc : perfectMatchingCount (G.map e.toEmbedding) = p := by
      rw [← hG]
      exact (Nat.card_congr (perfectMatchingIso f)).symm
    have h := edge_card_le_extremalEdges n p _ hc
    calc G.edgeSet.ncard = Nat.card G.edgeSet := (Nat.card_coe_set_eq _).symm
      _ = Nat.card (G.map e.toEmbedding).edgeSet := Nat.card_congr f.mapEdgeSet
      _ ≤ _ := h
  have hbdd : BddAbove S := ⟨_, hmem⟩
  show sSup S = _
  apply le_antisymm
  · rcases S.eq_empty_or_nonempty with hE | hne
    · rw [hE, csSup_empty]; exact Nat.zero_le _
    · exact csSup_le hne hmem
  · apply extremalEdges_le
    intro H hH
    let f : H ≃g H.map e.symm.toEmbedding := SimpleGraph.Iso.map e.symm H
    apply le_csSup hbdd
    refine ⟨H.map e.symm.toEmbedding, ?_, ?_⟩
    · rw [← hH]
      exact (Nat.card_congr (perfectMatchingIso f)).symm
    · rw [← Nat.card_coe_set_eq]
      exact (Nat.card_congr f.mapEdgeSet).symm

end HartkeBridge

theorem solution :
    ∃ c : ℕ → ℤ,
      (∀ p : ℕ, 0 < p → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (extremalEdges n p : ℤ) = (n : ℤ)^2 + c p) ∧
      (∀ p : ℕ, 2 ≤ p → lowerBound p ≤ (c p : ℝ)) ∧
      (∀ p : ℕ, 0 < p → ∃ q : ℕ, p ≤ q ∧ c q = tailMin c p) ∧
      Filter.Tendsto (tailMin c) Filter.atTop Filter.atTop := by
  have hev : ∀ p : ℕ, 0 < p → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (extremalEdges n p : ℤ) = (n : ℤ)^2 + HartkeMatchingExcess.matchingExcess p := by
    intro p hp
    obtain ⟨N, hN⟩ := HartkeMatchingExcess.extremalEdges_eventually p hp
    exact ⟨N, fun n hn => by rw [HartkeBridge.extremalEdges_eq]; exact hN n hn⟩
  refine ⟨HartkeMatchingExcess.matchingExcess, hev, ?_, ?_, ?_⟩
  · intro p hp
    exact HartkeMatchingExcess.matchingExcess_log_lower_bound p hp
  · intro p hp
    exact HartkeMatchingExcess.tailMinimum_attained p hp
  · have h := HartkeMatchingExcess.conjecture_9_15_eventual HartkeMatchingExcess.matchingExcess
      (fun p hp => by
        obtain ⟨N, hN⟩ := HartkeMatchingExcess.extremalEdges_eventually p hp
        exact ⟨N, hN⟩)
    exact h
