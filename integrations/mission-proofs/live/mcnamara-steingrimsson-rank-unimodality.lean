import Definitions.Def_Prove2MePatternRankUnimodality
import Mathlib

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b
(results/mcnamara-steingrimsson-rank-unimodality): the 69 modules lean/Conjectures/McNamaraSteingrimsson*.lean in
the import closure of McNamaraSteingrimssonRankUnimodalityFalse.lean. Collection curated by OpenAI Codex and
Cinna Davis; the written disproof formalized there is by aadrianvv (PR #651); the witness and proof were
developed by a GPT-6.2 Sol research agent in an OpenAI Codex session; the conjecture is Conjecture 9.4 of
P. R. W. McNamara and E. Steingrimsson, J. Combin. Theory Ser. A (2015). Used under the MIT License:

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

Changes for Prove2Me: imports removed; the modules concatenated in import order, each in a `section`;
backports for Lean v4.33.1 / Mathlib 0df444a3: `ite_eq_left`/`ite_eq_right`/`dite_eq_left`/`dite_eq_right` with a
condition argument renamed `if_pos`/`if_neg`/`dif_pos`/`dif_neg` (10 uses); a space inserted after `≤`/`<`
before a letter (329 places); in `chosenWordToPattern` an `obtain` replaced by the projections `.1`/`.2`.

The section `compat` below is copied from a newer Mathlib, Mathlib/Algebra/Polynomial/CoeffList.lean,
Copyright (c) 2023 Alex Meiburg, Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0); only the
`ofCoeffList` part is kept (the `coeffList` lemmas are omitted).

New in this port (not part of the source): the namespace `RDBridge` (one-line notation of a permutation, transfer
of `Pattern`, `IsPermutation` and `rankCount` to `Equiv.Perm`, the folded direct sum of blocks as the
"position rank, then value rank" permutation, and the identification of the platform's lists with the source's
`writtenSigma`/`writtenTau`) and the final `theorem solution`.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedVariables false
set_option maxErrors 100000

-- ===== compat: `Polynomial.ofCoeffList` and its arithmetic lemmas, from Mathlib (newer than the platform pin),
-- Mathlib/Algebra/Polynomial/CoeffList.lean, Copyright (c) 2023 Alex Meiburg, Apache License 2.0
-- (https://www.apache.org/licenses/LICENSE-2.0); copied unchanged except that the `coeffList` lemmas are omitted.
section
open Polynomial
namespace Polynomial
variable {R : Type*}
section Semiring
variable [Semiring R]

noncomputable def ofCoeffList : List R → R[X]
  | [] => 0
  | c :: p => C c + X * ofCoeffList p

@[simp]
theorem ofCoeffList_nil : ofCoeffList ([] : List R) = 0 := by
  simp [ofCoeffList]

theorem ofCoeffList_cons (c : R) (p : List R) :
    ofCoeffList (c :: p) = C c + X * ofCoeffList p := by
  simp [ofCoeffList]

@[simp]
theorem coeff_ofCoeffList (l : List R) (i : ℕ) : (ofCoeffList l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons c p ih =>
    cases i with
    | zero => simp [ofCoeffList_cons]
    | succ i => simp [ofCoeffList_cons, coeff_X_mul, ih]

@[simp]
theorem ofCoeffList_map_mul (a : R) (l : List R) :
    ofCoeffList (l.map (a * ·)) = C a * ofCoeffList l := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, ofCoeffList_cons, ofCoeffList_cons, ih, C_mul, ← mul_assoc, X_mul_C,
      mul_assoc, mul_add]

@[simp]
theorem ofCoeffList_zipWithAll_add (p q : List R) :
    ofCoeffList (List.zipWithAll (fun a b => a.getD 0 + b.getD 0) p q) =
      ofCoeffList p + ofCoeffList q := by
  induction p generalizing q with
  | nil => simp
  | cons c p ih =>
    cases q with
    | nil => simp
    | cons d q => simp [ofCoeffList_cons, ih, mul_add, add_add_add_comm]

@[simp]
theorem ofCoeffList_zero_cons (l : List R) : ofCoeffList (0 :: l) = X * ofCoeffList l := by
  rw [ofCoeffList_cons, map_zero, zero_add]

end Semiring

section Ring
variable [Ring R]

@[simp]
theorem ofCoeffList_map_neg (l : List R) : ofCoeffList (l.map (-·)) = -ofCoeffList l := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ofCoeffList_cons, ih, add_comm]

@[simp]
theorem ofCoeffList_zipWithAll_sub (p q : List R) :
    ofCoeffList (List.zipWithAll (fun a b => a.getD 0 - b.getD 0) p q) =
      ofCoeffList p - ofCoeffList q := by
  induction p generalizing q with
  | nil => simp
  | cons c p ih =>
    cases q with
    | nil => simp
    | cons d q => simp [ofCoeffList_cons, ih, mul_sub, add_sub_add_comm]

end Ring
end Polynomial
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonSubwords.lean =====
section
namespace McNamaraSteingrimsson
open scoped BigOperators

/-- A layer of size one or two; a true letter denotes a layer of size two. -/
def layerSize (b : Bool) : ℕ := if b then 2 else 1

/-- Literal increasing-position matching with host layer sizes at least as large. -/
abbrev LayerSubword := List.SublistForall₂ (fun a b => layerSize a≤ layerSize b)

theorem subword_tail {a : Bool} {u v : List Bool} (h : LayerSubword (a::u) v) :
    LayerSubword u v := by
  generalize hu : a::u = w at h
  induction h with
  | nil => contradiction
  | cons hab hv _ =>
    cases hu
    exact .cons_right hv
  | cons_right hv ih =>
    exact .cons_right (ih hu)

theorem subword_cons_of_fits {a b : Bool} {u v : List Bool} (hab : layerSize a≤ layerSize b) :
    LayerSubword (a::u) (b::v) ↔ LayerSubword u v := by
  constructor
  · intro h
    cases h with
    | cons _ h => exact h
    | cons_right h => exact subword_tail h
  · exact .cons hab

theorem subword_cons_of_not_fits {a b : Bool} {u v : List Bool}
    (hab : ¬layerSize a≤ layerSize b) :
    LayerSubword (a::u) (b::v) ↔ LayerSubword (a::u) v := by
  constructor
  · intro h
    cases h with
    | cons h _ => exact (hab h).elim
    | cons_right h => exact h
  · exact .cons_right

def prefixEmbed (b : Bool) : List Bool ↪ List Bool :=
  ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩

/-- The second component retains all the nonempty accepted words starting in
a size-two letter. This permits a structurally recursive greedy enumerator. -/
def layerWordsState : List Bool → Finset (List Bool) × Finset (List Bool)
  | [] => ({[]},∅)
  | b::v =>
    let s := layerWordsState v
    let t := if b then s.1.map (prefixEmbed true) else s.2
    (insert [] (s.1.map (prefixEmbed false) ∪ t),t)

def layerWords (v : List Bool) : Finset (List Bool) := (layerWordsState v).1

theorem mem_layerWordsState (v : List Bool) :
    (∀ u, u ∈ (layerWordsState v).1 ↔ LayerSubword u v) ∧
    (∀ u, u ∈ (layerWordsState v).2 ↔ ∃ w, u=true::w ∧ LayerSubword u v) := by
  induction v with
  | nil =>
    constructor
    · intro u
      cases u with
      | nil => simp [layerWordsState, List.SublistForall₂.nil]
      | cons a u =>
        simp only [layerWordsState, Finset.mem_singleton, List.cons_ne_nil,false_iff]
        intro h
        cases h
    · intro u
      simp only [layerWordsState,Finset.notMem_empty,false_iff]
      rintro ⟨w,rfl,h⟩
      cases h
  | cons b v ih =>
    have htwo (u : List Bool) :
        u ∈ (layerWordsState (b::v)).2 ↔ ∃ w, u=true::w ∧ LayerSubword u (b::v) := by
      cases b with
      | false =>
        simp only [layerWordsState,Bool.false_eq_true,ite_false,ih.2]
        constructor <;> rintro ⟨w,rfl,h⟩ <;> use w <;> refine ⟨rfl,?_⟩
        · exact .cons_right h
        · exact (subword_cons_of_not_fits (a := true) (b := false) (by decide)).mp h
      | true =>
        simp only [layerWordsState,ite_true,Finset.mem_map]
        constructor
        · rintro ⟨w,hw,rfl⟩
          exact ⟨w,rfl,.cons (by decide) ((ih.1 w).mp hw)⟩
        · rintro ⟨w,rfl,hw⟩
          exact ⟨w,(ih.1 w).mpr ((subword_cons_of_fits (by decide)).mp hw),rfl⟩
    refine ⟨?_,htwo⟩
    intro u
    change u ∈ insert [] ((layerWordsState v).1.map (prefixEmbed false) ∪
        (layerWordsState (b::v)).2) ↔ LayerSubword u (b::v)
    rw [Finset.mem_insert,Finset.mem_union,htwo,Finset.mem_map]
    cases u with
    | nil =>
      exact iff_of_true (Or.inl rfl) .nil
    | cons a u =>
      cases a with
      | false =>
        simp only [List.cons_ne_nil,false_or]
        constructor
        · rintro (⟨w,hw,he⟩|⟨w,he,_⟩)
          · have he' : w=u := (List.cons.inj he).2
            subst w
            exact .cons (by cases b <;> decide) ((ih.1 u).mp hw)
          · cases he
        · intro h
          exact Or.inl ⟨u,(ih.1 u).mpr
            ((subword_cons_of_fits (a := false) (by cases b <;> decide)).mp h),rfl⟩
      | true =>
        constructor
        · rintro (h|⟨w,_,h⟩|⟨_,_,h⟩)
          · cases h
          · change false::w=true::u at h
            cases h
          · exact h
        · intro h
          exact Or.inr (Or.inr ⟨u,rfl,h⟩)

theorem mem_layerWords {u v : List Bool} : u ∈ layerWords v ↔ LayerSubword u v :=
  (mem_layerWordsState v).1 u

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonLayerEmbedding.lean =====
section
namespace McNamaraSteingrimsson

def sizedAt (w : List Bool) (i : Fin w.length) : ℕ := layerSize w[i]

theorem sizedAt_pos (w : List Bool) (i : Fin w.length) : 0< sizedAt w i := by
  simp [sizedAt,layerSize]
  split <;> decide

def IndexMatching (u v : List Bool) : Prop :=
  ∃ g : Fin u.length → Fin v.length, StrictMono g ∧ ∀ i, sizedAt u i≤ sizedAt v (g i)

theorem indexMatching_of_subword {u v : List Bool} (h : LayerSubword u v) :
    IndexMatching u v := by
  induction h with
  | nil => exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | cons hfit _ ih =>
    obtain ⟨g,hg,hsize⟩ := ih
    refine ⟨fun i => Fin.cases 0 (fun j => (g j).succ) i,?_,?_⟩
    · intro i j hij
      refine Fin.cases ?_ (fun i' => ?_) i hij
      · intro hij
        refine Fin.cases ?_ (fun j' _ => ?_) j hij
        · simp
        · simp
      · intro hij
        refine Fin.cases ?_ (fun j' hj' => ?_) j hij
        · simp
        · exact Fin.succ_lt_succ_iff.mpr (hg (Fin.succ_lt_succ_iff.mp hj'))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hfit
      · exact hsize j
  | cons_right _ ih =>
    obtain ⟨g,hg,hs⟩ := ih
    exact ⟨fun i => (g i).succ,fun _ _ h => Fin.succ_lt_succ_iff.mpr (hg h),hs⟩

theorem subword_of_indexMatching {u v : List Bool} (h : IndexMatching u v) :
    LayerSubword u v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => exact .nil
    | cons a u =>
      obtain ⟨g,_,_⟩ := h
      exact (g 0).elim0
  | cons b v ih =>
    cases u with
    | nil => exact .nil
    | cons a u =>
      obtain ⟨g,hg,hs⟩ := h
      by_cases h0 : g 0=0
      · have hn (i : Fin u.length) : g i.succ≠0 := by
          have hp := hg (show (0 : Fin (a::u).length) < i.succ from Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero i))
          rwa [h0,Fin.pos_iff_ne_zero] at hp
        apply List.SublistForall₂.cons
        · have hf := hs 0
          rwa [h0] at hf
        apply ih
        refine ⟨fun i => (g i.succ).pred (hn i),?_,?_⟩
        · intro i j hij
          have hlt := hg (Fin.succ_lt_succ_iff.mpr hij)
          exact (Fin.succ_lt_succ_iff.mp (by simpa only [Fin.succ_pred] using hlt))
        · intro i
          have hsi := hs i.succ
          have he := Fin.succ_pred (g i.succ) (hn i)
          rw [← he] at hsi
          exact hsi
      · have hn (i : Fin (a::u).length) : g i≠0 := by
          have hp : g 0≤ g i := hg.monotone (Fin.zero_le _)
          exact Fin.pos_iff_ne_zero.mp ((Fin.pos_iff_ne_zero.mpr h0).trans_le hp)
        apply List.SublistForall₂.cons_right
        apply ih
        refine ⟨fun i => (g i).pred (hn i),?_,?_⟩
        · intro i j hij
          exact Fin.succ_lt_succ_iff.mp (by simpa only [Fin.succ_pred] using hg hij)
        · intro i
          have hsi := hs i
          have he := Fin.succ_pred (g i) (hn i)
          rw [← he] at hsi
          exact hsi

theorem indexMatching_iff_subword {u v : List Bool} :
    IndexMatching u v ↔ LayerSubword u v :=
  ⟨subword_of_indexMatching,indexMatching_of_subword⟩

/-- Positions in the literal direct sum of decreasing layers. The first
coordinate is the block, and the second coordinate is the position in it. -/
abbrev LayerPosition (v : List Bool) := Σ i : Fin v.length, Fin (sizedAt v i)

def positionLT {v : List Bool} (p q : LayerPosition v) : Prop :=
  p.1< q.1 ∨ p.1=q.1 ∧ p.2.val< q.2.val

def valueLT {v : List Bool} (p q : LayerPosition v) : Prop :=
  p.1< q.1 ∨ p.1=q.1 ∧ q.2.val< p.2.val

def LayerPattern (u v : List Bool) : Prop :=
  ∃ f : LayerPosition u → LayerPosition v,
    Function.Injective f ∧
    (∀ a b, positionLT a b ↔ positionLT (f a) (f b)) ∧
    ∀ a b, valueLT a b ↔ valueLT (f a) (f b)

theorem layerPattern_of_indexMatching {u v : List Bool} (h : IndexMatching u v) :
    LayerPattern u v := by
  obtain ⟨g,hg,hs⟩ := h
  let f : LayerPosition u → LayerPosition v :=
    fun ⟨i,j⟩ => ⟨g i,Fin.castLE (hs i) j⟩
  refine ⟨f,?_,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have hi : i=i' := hg.injective (congrArg Sigma.fst h)
    subst i'
    congr
    apply Fin.ext
    have hv : (f ⟨i,j⟩).2.val=(f ⟨i,j'⟩).2.val :=
      congrArg (fun q : LayerPosition v => q.2.val) h
    exact hv
  · rintro ⟨i,j⟩ ⟨i',j'⟩
    simp [f,positionLT,hg.lt_iff_lt,hg.injective.eq_iff]
  · rintro ⟨i,j⟩ ⟨i',j'⟩
    simp [f,valueLT,hg.lt_iff_lt,hg.injective.eq_iff]

def firstPosition (v : List Bool) (i : Fin v.length) : LayerPosition v :=
  ⟨i,⟨0,sizedAt_pos v i⟩⟩

theorem indexMatching_of_layerPattern {u v : List Bool} (h : LayerPattern u v) :
    IndexMatching u v := by
  obtain ⟨f,_,hp,hv⟩ := h
  let g : Fin u.length → Fin v.length := fun i => (f (firstPosition u i)).1
  have hsink (i : Fin u.length) (j : Fin (sizedAt u i)) : (f ⟨i,j⟩).1=g i := by
    by_cases h0 : j.val=0
    · have h' : j=(firstPosition u i).2 := Fin.ext h0
      subst j
      rfl
    · have hj : 0< j.val := Nat.pos_of_ne_zero h0
      have hP : positionLT (firstPosition u i) ⟨i,j⟩ := Or.inr ⟨rfl,hj⟩
      have hV : ¬valueLT (firstPosition u i) ⟨i,j⟩ := by
        simp [firstPosition,valueLT]
      rcases (hp _ _).mp hP with hlt|heq
      · exact (hV ((hv _ _).mpr (Or.inl hlt))).elim
      · exact heq.1.symm
  refine ⟨g,?_,?_⟩
  · intro i j hi
    have hP := (hp (firstPosition u i) (firstPosition u j)).mp (Or.inl hi)
    have hV := (hv (firstPosition u i) (firstPosition u j)).mp (Or.inl hi)
    rcases hP with hlt|⟨he,hp'⟩
    · exact hlt
    rcases hV with hlt|⟨_,hv'⟩
    · exact hlt
    · exact (lt_asymm hp' hv').elim
  · intro i
    let q : Fin (sizedAt u i) → Fin (sizedAt v (g i)) := fun j =>
      ⟨(f ⟨i,j⟩).2.val,by
        rw [← hsink i j]
        exact (f ⟨i,j⟩).2.isLt⟩
    have hq : StrictMono q := by
      intro j k hjk
      have hh := (hp ⟨i,j⟩ ⟨i,k⟩).mp (Or.inr ⟨rfl,hjk⟩)
      rcases hh with hlt|⟨_,hlt⟩
      · rw [hsink i j,hsink i k] at hlt
        exact (lt_irrefl _ hlt).elim
      · exact hlt
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective q hq.injective

theorem layerPattern_iff_subword {u v : List Bool} :
    LayerPattern u v ↔ LayerSubword u v := by
  rw [← indexMatching_iff_subword]
  exact ⟨indexMatching_of_layerPattern,layerPattern_of_indexMatching⟩

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonPolynomial.lean =====
section
namespace McNamaraSteingrimsson
open Polynomial BigOperators

def layerWeight (w : List Bool) : ℕ := (w.map layerSize).sum

noncomputable def generatingPolynomial (S : Finset (List Bool)) : ℤ[X] :=
  ∑ w∈S, X^layerWeight w

noncomputable def layerPolynomial (v : List Bool) : ℤ[X] := generatingPolynomial (layerWords v)
noncomputable def startsTwoPolynomial (v : List Bool) : ℤ[X] :=
  generatingPolynomial (layerWordsState v).2

theorem generatingPolynomial_prefix (b : Bool) (S : Finset (List Bool)) :
    generatingPolynomial (S.map (prefixEmbed b)) = X^layerSize b * generatingPolynomial S := by
  rw [generatingPolynomial,Finset.sum_map,generatingPolynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change X^(layerSize b + layerWeight w) = _
  exact pow_add _ _ _

theorem startsTwoPolynomial_true (v : List Bool) :
    startsTwoPolynomial (true::v)=X^2*layerPolynomial v := by
  simp [startsTwoPolynomial,layerPolynomial,layerWords,layerWordsState,generatingPolynomial_prefix,
    layerSize]

theorem startsTwoPolynomial_false (v : List Bool) :
    startsTwoPolynomial (false::v)=startsTwoPolynomial v := rfl

theorem layerPolynomial_nil : layerPolynomial []=1 := by
  simp [layerPolynomial,layerWords,layerWordsState,generatingPolynomial,layerWeight]

theorem startsTwoPolynomial_nil : startsTwoPolynomial []=0 := by
  simp [startsTwoPolynomial,layerWordsState,generatingPolynomial]

theorem layerPolynomial_cons (b : Bool) (v : List Bool) :
    layerPolynomial (b::v)=1+X*layerPolynomial v+startsTwoPolynomial (b::v) := by
  let A := (layerWords v).map (prefixEmbed false)
  let B := (layerWordsState (b::v)).2
  have hB {w} (hw : w∈B) : ∃ u, w=true::u :=
    ((mem_layerWordsState (b::v)).2 w |>.mp hw).imp fun _ h => h.1
  have h₀ : []∉A∪B := by
    rw [Finset.mem_union]
    rintro (h | h)
    · obtain ⟨w,_,e⟩ := Finset.mem_map.mp h
      change false::w=[] at e
      cases e
    · obtain ⟨w,e⟩ := hB h
      cases e
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp ha
    obtain ⟨w,hw⟩ := hB hb
    change false::u=z at hu
    rw [hw] at hu
    cases hu
  change generatingPolynomial (insert [] (A∪B)) = _
  rw [generatingPolynomial, Finset.sum_insert h₀, Finset.sum_union hdis]
  change X^layerWeight [] + (generatingPolynomial A + generatingPolynomial B) = _
  simp [A,B,layerPolynomial,startsTwoPolynomial,generatingPolynomial_prefix,layerWeight,layerSize,add_assoc]

theorem layerPolynomial_true (v : List Bool) :
    layerPolynomial (true::v)=1+(X+X^2)*layerPolynomial v := by
  rw [layerPolynomial_cons,startsTwoPolynomial_true]
  ring

theorem layerPolynomial_ones_then_two (v : List Bool) :
    layerPolynomial (false::false::false::true::v) =
      (1+X+X^2+X^3)+(X^2+X^3+2*X^4+X^5)*layerPolynomial v := by
  rw [layerPolynomial_cons,layerPolynomial_cons,layerPolynomial_cons,layerPolynomial_true]
  repeat' rw [startsTwoPolynomial_false]
  rw [startsTwoPolynomial_true]
  ring

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonNormalize.lean =====
section
namespace McNamaraSteingrimsson

/-- Classical pattern containment: there is an increasing injection of
positions preserving the relative order of every pair of selected values. -/
def ClassicalPattern {m n : ℕ} (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin m → Fin n, StrictMono f ∧ ∀ i j, a i< a j ↔ b (f i)< b (f j)

/-- Normalize an injective numerical ordering of a finite carrier. -/
noncomputable def codeRank {α : Type*} [Fintype α] (code : α→ℕ)
    (hc : Function.Injective code) : α ≃ Fin (Fintype.card α) := by
  let _ : LinearOrder α := LinearOrder.lift' code hc
  exact (Fintype.orderIsoFinOfCardEq α rfl).symm.toEquiv

theorem codeRank_lt_iff {α : Type*} [Fintype α] (code : α→ℕ)
    (hc : Function.Injective code) (p q : α) :
    codeRank code hc p < codeRank code hc q ↔ code p < code q := by
  let _ : LinearOrder α := LinearOrder.lift' code hc
  change (Fintype.orderIsoFinOfCardEq α rfl).symm p <
      (Fintype.orderIsoFinOfCardEq α rfl).symm q ↔ p< q
  exact OrderIso.lt_iff_lt _

theorem sizedAt_le_two (v : List Bool) (i : Fin v.length) : sizedAt v i≤2 := by
  simp [sizedAt,layerSize]
  split <;> decide

def posCode {v : List Bool} (p : LayerPosition v) : ℕ :=
  2*p.1.val+p.2.val

def valCode {v : List Bool} (p : LayerPosition v) : ℕ :=
  2*p.1.val+(sizedAt v p.1-1-p.2.val)

theorem posCode_lt_iff {v : List Bool} (p q : LayerPosition v) :
    posCode p < posCode q ↔ positionLT p q := by
  have hP := p.2.isLt
  have hQ := q.2.isLt
  have hsP := sizedAt_le_two v p.1
  have hsQ := sizedAt_le_two v q.1
  simp only [posCode,positionLT,Fin.lt_def,Fin.ext_iff]
  omega

theorem valCode_lt_iff {v : List Bool} (p q : LayerPosition v) :
    valCode p < valCode q ↔ valueLT p q := by
  have hP := p.2.isLt
  have hQ := q.2.isLt
  have hsP := sizedAt_le_two v p.1
  have hsQ := sizedAt_le_two v q.1
  by_cases h : p.1=q.1
  · have hs : sizedAt v p.1=sizedAt v q.1 := congrArg (sizedAt v) h
    have he := congrArg Fin.val h
    simp only [valCode,valueLT,h,true_and,Fin.lt_def]
    omega
  · have he : p.1.val ≠ q.1.val := fun h' => h (Fin.ext h')
    simp only [valCode,valueLT,h,false_and,or_false,Fin.lt_def]
    omega

theorem posCode_inj (v : List Bool) : Function.Injective (@posCode v) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have ha:=a.isLt; have hb:=b.isLt
  have h₁ := sizedAt_le_two v i
  have h₂ := sizedAt_le_two v j
  change 2*i.val+a.val=2*j.val+b.val at h
  have hij : i=j := Fin.ext (by omega)
  subst j
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by change a.val=b.val; omega)))

theorem valCode_inj (v : List Bool) : Function.Injective (@valCode v) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have ha:=a.isLt; have hb:=b.isLt
  have h₁ := sizedAt_le_two v i
  have h₂ := sizedAt_le_two v j
  change 2*i.val+(sizedAt v i-1-a.val)=2*j.val+(sizedAt v j-1-b.val) at h
  have hij : i=j := Fin.ext (by omega)
  subst j
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by change a.val=b.val; omega)))

theorem card_layerPosition (v : List Bool) : Fintype.card (LayerPosition v)=layerWeight v := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn]
  unfold sizedAt layerWeight
  exact congrArg List.sum (List.ofFn_getElem_eq_map v layerSize)

noncomputable def layerPermutation (v : List Bool) :
    Equiv.Perm (Fin (Fintype.card (LayerPosition v))) :=
  (codeRank (@posCode v) (posCode_inj v)).symm.trans (codeRank (@valCode v) (valCode_inj v))

theorem layerPattern_iff_classicalPattern {u v : List Bool} :
    LayerPattern u v ↔ ClassicalPattern (layerPermutation u) (layerPermutation v) := by
  let pu := codeRank (@posCode u) (posCode_inj u)
  let pv := codeRank (@posCode v) (posCode_inj v)
  let vu := codeRank (@valCode u) (valCode_inj u)
  let vv := codeRank (@valCode v) (valCode_inj v)
  have pU (i j : LayerPosition u) : pu i< pu j ↔ positionLT i j :=
    (codeRank_lt_iff _ _ _ _).trans (posCode_lt_iff _ _)
  have pV (i j : LayerPosition v) : pv i< pv j ↔ positionLT i j :=
    (codeRank_lt_iff _ _ _ _).trans (posCode_lt_iff _ _)
  have vU (i j : LayerPosition u) : vu i< vu j ↔ valueLT i j :=
    (codeRank_lt_iff _ _ _ _).trans (valCode_lt_iff _ _)
  have vV (i j : LayerPosition v) : vv i< vv j ↔ valueLT i j :=
    (codeRank_lt_iff _ _ _ _).trans (valCode_lt_iff _ _)
  constructor
  · rintro ⟨f,_,hp,hv⟩
    let g := fun i => pv (f (pu.symm i))
    refine ⟨g,?_,?_⟩
    · intro i j hi
      have hx : pu (pu.symm i)< pu (pu.symm j) := by simpa using hi
      exact (pV _ _).mpr ((hp _ _).mp ((pU _ _).mp hx))
    · intro i j
      change vu (pu.symm i)< vu (pu.symm j) ↔ vv (pv.symm (g i))< vv (pv.symm (g j))
      simp only [g,Equiv.symm_apply_apply]
      exact (vU _ _).trans ((hv _ _).trans (vV _ _).symm)
  · rintro ⟨g,hg,hv⟩
    let f := fun i => pv.symm (g (pu i))
    refine ⟨f,pv.symm.injective.comp (hg.injective.comp pu.injective),?_,?_⟩
    · intro i j
      rw [← pU,← pV]
      simpa [f] using (hg.lt_iff_lt (a := pu i) (b := pu j)).symm
    · intro i j
      have h := hv (pu i) (pu j)
      change vu (pu.symm (pu i))< vu (pu.symm (pu j)) ↔
        vv (pv.symm (g (pu i)))< vv (pv.symm (g (pu j))) at h
      simp only [Equiv.symm_apply_apply] at h
      exact (vU _ _).symm.trans (h.trans (vV (f i) (f j)))

theorem layerPermutation_pattern_iff_subword {u v : List Bool} :
    ClassicalPattern (layerPermutation u) (layerPermutation v) ↔ LayerSubword u v :=
  layerPattern_iff_classicalPattern.symm.trans layerPattern_iff_subword

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonPointed.lean =====
section
namespace McNamaraSteingrimsson

/-- Prepend the largest entry; all other entries retain their original values. -/
def pointedPermutation {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun i := Fin.cases (Fin.last n) (fun j => (p j).castSucc) i
  invFun i := Fin.lastCases 0 (fun j => (p.symm j).succ) i
  left_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv i := by
    refine Fin.lastCases (motive := fun k => Fin.cases (Fin.last n) (fun j => (p j).castSucc)
      (Fin.lastCases 0 (fun j => (p.symm j).succ) k)=k) ?_ (fun j => ?_) i <;> simp

@[simp] theorem pointed_zero {n : ℕ} (p : Equiv.Perm (Fin n)) :
    pointedPermutation p 0=Fin.last n := rfl

@[simp] theorem pointed_succ {n : ℕ} (p : Equiv.Perm (Fin n)) (j : Fin n) :
    pointedPermutation p j.succ=(p j).castSucc := rfl

theorem classicalPattern_trans {a b c : ℕ} {p : Equiv.Perm (Fin a)}
    {q : Equiv.Perm (Fin b)} {r : Equiv.Perm (Fin c)}
    (hpq : ClassicalPattern p q) (hqr : ClassicalPattern q r) :
    ClassicalPattern p r := by
  obtain ⟨f,hf,hp⟩ := hpq
  obtain ⟨g,hg,hq⟩ := hqr
  exact ⟨g ∘ f,hg.comp hf,fun i j => (hp i j).trans (hq (f i) (f j))⟩

theorem pointedPattern_lift {m n : ℕ} {p : Equiv.Perm (Fin m)} {q : Equiv.Perm (Fin n)}
    (h : ClassicalPattern p q) : ClassicalPattern (pointedPermutation p) (pointedPermutation q) := by
  obtain ⟨g,hmono,hord⟩ := h
  refine ⟨fun i => Fin.cases 0 (fun j => (g j).succ) i,?_,?_⟩
  · intro i j hij
    refine Fin.cases ?_ (fun a => ?_) i hij
    · intro hi
      refine Fin.cases ?_ (fun b _ => ?_) j hi
      · simp
      · simp
    · intro hi
      refine Fin.cases ?_ (fun b hab => ?_) j hi
      · simp
      · exact Fin.succ_lt_succ_iff.mpr (hmono (Fin.succ_lt_succ_iff.mp hab))
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · simp
      · simp only [Fin.cases_zero,Fin.cases_succ,pointed_zero,pointed_succ]
        have hm : ¬Fin.last m < (p b).castSucc :=
          not_lt_of_ge (Fin.le_last _)
        have hn : ¬Fin.last n < (q (g b)).castSucc :=
          not_lt_of_ge (Fin.le_last _)
        simp [hm,hn]
    · refine Fin.cases ?_ (fun b => ?_) j
      · simp
      · simpa using hord a b

/-- A selected pattern omitting the leading maximum already occurs in the tail. -/
theorem pointedPattern_omit {m n : ℕ} {p : Equiv.Perm (Fin m)}
    {q : Equiv.Perm (Fin n)} (f : Fin m→Fin (n+1)) (hf : StrictMono f)
    (hp : ∀ i j, p i< p j ↔ pointedPermutation q (f i)< pointedPermutation q (f j))
    (h0 : ∀ i, f i≠0) :
    ClassicalPattern p q := by
  refine ⟨fun i => (f i).pred (h0 i), ?_,?_⟩
  · intro i j hij
    exact Fin.succ_lt_succ_iff.mp (by simpa only [Fin.succ_pred] using hf hij)
  · intro i j
    have he := hp i j
    rw [← Fin.succ_pred (f i) (h0 i),← Fin.succ_pred (f j) (h0 j),
      pointed_succ,pointed_succ] at he
    simpa using he

/-- A pointed pattern using the leading maximum induces a tail occurrence. -/
theorem pointedPattern_project {m n : ℕ} {p : Equiv.Perm (Fin m)}
    {q : Equiv.Perm (Fin n)} (f : Fin (m+1)→Fin (n+1)) (hf : StrictMono f)
    (hp : ∀ i j, pointedPermutation p i< pointedPermutation p j ↔
      pointedPermutation q (f i)< pointedPermutation q (f j))
    (h0 : f 0=0) :
    ClassicalPattern p q := by
  have hpos (i : Fin m) : f i.succ≠0 := by
    have hi : (0:Fin (m+1)) < i.succ := Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero i)
    have hi := hf hi
    rwa [h0,Fin.pos_iff_ne_zero] at hi
  refine ⟨fun i => (f i.succ).pred (hpos i),?_,?_⟩
  · intro i j hij
    have h := hf (Fin.succ_lt_succ_iff.mpr hij)
    exact Fin.succ_lt_succ_iff.mp (by simpa only [Fin.succ_pred] using h)
  · intro i j
    have h := hp i.succ j.succ
    rw [← Fin.succ_pred (f i.succ) (hpos i),← Fin.succ_pred (f j.succ) (hpos j)] at h
    simpa only [pointed_succ,Fin.castSucc_lt_castSucc_iff] using h

theorem pointedPattern_iff_tail_or_omit {m n : ℕ}
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    ClassicalPattern (pointedPermutation p) (pointedPermutation q) ↔
      ClassicalPattern p q ∨ ClassicalPattern (pointedPermutation p) q := by
  constructor
  · rintro ⟨f,hf,hp⟩
    by_cases h0 : f 0=0
    · exact Or.inl (pointedPattern_project f hf hp h0)
    · apply Or.inr
      apply pointedPattern_omit f hf hp
      intro i
      exact Fin.pos_iff_ne_zero.mp ((Fin.pos_iff_ne_zero.mpr h0).trans_le (hf.monotone (Fin.zero_le i)))
  · rintro (h|⟨f,hf,hp⟩)
    · exact pointedPattern_lift h
    · refine ⟨fun i => (f i).succ,fun _ _ hij => Fin.succ_lt_succ_iff.mpr (hf hij),?_⟩
      intro i j
      simpa only [pointed_succ,Fin.castSucc_lt_castSucc_iff] using hp i j


/-- Explicit 312 occurrence without any appeal to a permutation catalogue. -/
def Has312 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j k, i< j ∧ j< k ∧ p j< p k ∧ p k< p i

theorem Has312.of_pattern {m n : ℕ} {p : Equiv.Perm (Fin m)} {q : Equiv.Perm (Fin n)}
    (hp : Has312 p) (h : ClassicalPattern p q) : Has312 q := by
  obtain ⟨i,j,k,hij,hjk,hval,hmax⟩ := hp
  obtain ⟨f,hf,ho⟩ := h
  exact ⟨f i,f j,f k,hf hij,hf hjk,(ho j k).mp hval,(ho k i).mp hmax⟩

theorem layerPermutation_avoids312 (w : List Bool) : ¬Has312 (layerPermutation w) := by
  rintro ⟨i,j,k,hij,hjk,hvjk,hvki⟩
  let p := codeRank (@posCode w) (posCode_inj w)
  let v := codeRank (@valCode w) (valCode_inj w)
  let a := p.symm i
  let b := p.symm j
  let c := p.symm k
  have pU (x y : LayerPosition w) : p x< p y ↔ positionLT x y :=
    (codeRank_lt_iff _ _ _ _).trans (posCode_lt_iff _ _)
  have vU (x y : LayerPosition w) : v x< v y ↔ valueLT x y :=
    (codeRank_lt_iff _ _ _ _).trans (valCode_lt_iff _ _)
  have h₁ : positionLT a b := (pU _ _).mp (by simpa [a,b] using hij)
  have h₂ : positionLT b c := (pU _ _).mp (by simpa [b,c] using hjk)
  have h₃ : valueLT b c := (vU _ _).mp hvjk
  have h₄ : valueLT c a := (vU _ _).mp hvki
  have hbc : b.1< c.1 := by
    rcases h₂ with h|⟨_,h⟩
    · exact h
    rcases h₃ with h'|⟨_,h'⟩
    · exact h'
    · exact (lt_asymm h h').elim
  have hab : a.1≤ b.1 := h₁.elim le_of_lt (fun h => le_of_eq h.1)
  have hca : c.1≤ a.1 := h₄.elim le_of_lt (fun h => le_of_eq h.1)
  exact (not_lt_of_ge (hca.trans hab)) hbc

theorem pointedLayer_contains312 (w : List Bool) (hw : 2≤ w.length) :
    Has312 (pointedPermutation (layerPermutation w)) := by
  let p := codeRank (@posCode w) (posCode_inj w)
  let v := codeRank (@valCode w) (valCode_inj w)
  let a := firstPosition w ⟨0,by omega⟩
  let b := firstPosition w ⟨1,by omega⟩
  have hp : p a < p b := by
    rw [codeRank_lt_iff,posCode_lt_iff]
    exact Or.inl (by change (0:ℕ) < 1; omega)
  have hv : v a < v b := by
    rw [codeRank_lt_iff,valCode_lt_iff]
    exact Or.inl (by change (0:ℕ) < 1; omega)
  refine ⟨0,(p a).succ,(p b).succ,Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero _),
    Fin.succ_lt_succ_iff.mpr hp,?_,?_⟩
  · rw [pointed_succ,pointed_succ,Fin.castSucc_lt_castSucc_iff]
    change v (p.symm (p a))< v (p.symm (p b))
    simpa only [Equiv.symm_apply_apply] using hv
  · simpa only [pointed_succ,pointed_zero] using Fin.castSucc_lt_last (layerPermutation w (p b))

theorem pointedLayer_pattern_iff_subword {u v : List Bool} (hu : 2≤ u.length) :
    ClassicalPattern (pointedPermutation (layerPermutation u))
      (pointedPermutation (layerPermutation v)) ↔ LayerSubword u v := by
  rw [pointedPattern_iff_tail_or_omit,layerPermutation_pattern_iff_subword]
  exact or_iff_left (fun h => layerPermutation_avoids312 v ((pointedLayer_contains312 u hu).of_pattern h))

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonDirectSum.lean =====
section
namespace McNamaraSteingrimsson

def directSumPermutation {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m+n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr p q).trans finSumFinEquiv)

@[simp] theorem directSum_castAdd {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n))
    (i : Fin m) :
    directSumPermutation p q (Fin.castAdd n i)=Fin.castAdd n (p i) := by
  simp [directSumPermutation]

@[simp] theorem directSum_natAdd {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n))
    (i : Fin n) :
    directSumPermutation p q (Fin.natAdd m i)=Fin.natAdd m (q i) := by
  simp [directSumPermutation]

theorem occurrence_in_left {l m n : ℕ} {p : Equiv.Perm (Fin l)}
    {q : Equiv.Perm (Fin m)} {r : Equiv.Perm (Fin n)} :
    ClassicalPattern p q → ClassicalPattern p (directSumPermutation q r) := by
  rintro ⟨f,hf,ho⟩
  refine ⟨fun i => Fin.castAdd n (f i),fun _ _ h => hf h,?_⟩
  intro i j
  simpa only [directSum_castAdd,Fin.lt_def,Fin.val_castAdd] using ho i j

theorem occurrence_in_right {l m n : ℕ} {p : Equiv.Perm (Fin l)}
    {q : Equiv.Perm (Fin m)} {r : Equiv.Perm (Fin n)} :
    ClassicalPattern p r → ClassicalPattern p (directSumPermutation q r) := by
  rintro ⟨f,hf,ho⟩
  refine ⟨fun i => Fin.natAdd m (f i),?_,?_⟩
  · intro i j hij
    have h := hf hij
    change m+(f i).val< m+(f j).val
    exact Nat.add_lt_add_left h _
  · intro i j
    simp only [directSum_natAdd,Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left]
    exact ho i j

private theorem occurrence_project_left {l m n : ℕ} {p : Equiv.Perm (Fin l)}
    {q : Equiv.Perm (Fin m)} {r : Equiv.Perm (Fin n)} (f : Fin l→Fin (m+n))
    (hf : StrictMono f) (ho : ∀ i j, p i< p j ↔
      directSumPermutation q r (f i)< directSumPermutation q r (f j))
    (h : ∀ i, (f i).val< m) :
    ClassicalPattern p q := by
  let g : Fin l→Fin m := fun i => ⟨(f i).val,h i⟩
  have he (i : Fin l) : f i=Fin.castAdd n (g i) := Fin.ext rfl
  refine ⟨g,fun _ _ hij => hf hij,?_⟩
  intro i j
  have hij := ho i j
  rw [he i,he j,directSum_castAdd,directSum_castAdd] at hij
  exact hij

private theorem occurrence_project_right {l m n : ℕ} {p : Equiv.Perm (Fin l)}
    {q : Equiv.Perm (Fin m)} {r : Equiv.Perm (Fin n)} (f : Fin l→Fin (m+n))
    (hf : StrictMono f) (ho : ∀ i j, p i< p j ↔
      directSumPermutation q r (f i)< directSumPermutation q r (f j))
    (h : ∀ i, m≤(f i).val) :
    ClassicalPattern p r := by
  let g : Fin l→Fin n := fun i => ⟨(f i).val-m,by have hp := (f i).isLt; have hhi := h i; omega⟩
  have he (i : Fin l) : f i=Fin.natAdd m (g i) := Fin.ext (by
    change (f i).val=m+((f i).val-m)
    have hhi := h i
    omega)
  refine ⟨g,?_,?_⟩
  · intro i j hij
    have hf' := hf hij
    rw [he i,he j] at hf'
    simpa only [Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] using hf'
  · intro i j
    have hij := ho i j
    rw [he i,he j,directSum_natAdd,directSum_natAdd] at hij
    simpa only [Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] using hij

theorem pointedPattern_in_directSum_iff {l m n : ℕ} {p : Equiv.Perm (Fin l)}
    {q : Equiv.Perm (Fin m)} {r : Equiv.Perm (Fin n)} :
    ClassicalPattern (pointedPermutation p) (directSumPermutation q r) ↔
      ClassicalPattern (pointedPermutation p) q ∨ ClassicalPattern (pointedPermutation p) r := by
  constructor
  · rintro ⟨f,hf,ho⟩
    by_cases h0 : (f 0).val< m
    · apply Or.inl
      refine occurrence_project_left f hf ho ?_
      intro i
      by_contra! hi
      let a : Fin m := ⟨(f 0).val,h0⟩
      let b : Fin n := ⟨(f i).val-m,by have hp := (f i).isLt; omega⟩
      have ha : f 0=Fin.castAdd n a := Fin.ext rfl
      have hb : f i=Fin.natAdd m b := Fin.ext (by
        change (f i).val=m+((f i).val-m)
        omega)
      have hlt := ho 0 i
      rw [ha,hb,directSum_castAdd,directSum_natAdd,pointed_zero] at hlt
      have hc : Fin.castAdd n (q a)< Fin.natAdd m (r b) := by
        change (q a).val< m+(r b).val
        have hp := (q a).isLt
        omega
      exact (not_lt_of_ge (Fin.le_last _)) (hlt.mpr hc)
    · apply Or.inr
      refine occurrence_project_right f hf ho ?_
      intro i
      exact (Nat.le_of_not_gt h0).trans (hf.monotone (Fin.zero_le i))
  · rintro (h|h)
    · exact occurrence_in_left h
    · exact occurrence_in_right h

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonCuts.lean =====
section
namespace McNamaraSteingrimsson

/-- A cut at m means the first m positions carry exactly the lower values.
Injectivity and the equal cardinalities provide the reverse inclusion. -/
def SumCut {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) : Prop :=
  ∀ i : Fin m, (p (Fin.castAdd n i)).val< m

theorem directSum_is_cut {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    SumCut (m := m) (n := n) (directSumPermutation p q) := by
  intro i
  rw [directSum_castAdd]
  exact (p i).isLt

def leftOfCutFun {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) (h : SumCut (m := m) p) :
    Fin m→Fin m := fun i => ⟨(p (Fin.castAdd n i)).val,h i⟩

theorem leftOfCutFun_inj {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) (h : SumCut (m := m) p) :
    Function.Injective (leftOfCutFun p h) := by
  intro i j hi
  have hh : p (Fin.castAdd n i)=p (Fin.castAdd n j) :=
    Fin.ext (congrArg (fun k : Fin m => k.val) hi)
  exact Fin.ext (congrArg (fun k : Fin (m+n) => k.val) (p.injective hh))

noncomputable def leftOfCut {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) (h : SumCut (m := m) p) :
    Equiv.Perm (Fin m) :=
  Equiv.ofBijective (leftOfCutFun p h)
    ⟨leftOfCutFun_inj p h, Finite.surjective_of_injective (leftOfCutFun_inj p h)⟩

theorem rightOfCut_ge {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) (h : SumCut (m := m) p)
    (i : Fin n) : m≤(p (Fin.natAdd m i)).val := by
  by_contra! hi
  obtain ⟨j,hj⟩ := (leftOfCut p h).surjective ⟨(p (Fin.natAdd m i)).val,hi⟩
  have hj' : p (Fin.castAdd n j)=p (Fin.natAdd m i) := Fin.ext (congrArg (fun k : Fin m => k.val) hj)
  have he := congrArg Fin.val (p.injective hj')
  have hjlt := j.isLt
  change j.val=m+i.val at he
  omega

def rightOfCutFun {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) (h : SumCut (m := m) p) :
    Fin n→Fin n := fun i => ⟨(p (Fin.natAdd m i)).val-m,by
      have hhi := (p (Fin.natAdd m i)).isLt
      have hge := rightOfCut_ge p h i
      omega⟩

theorem rightOfCutFun_inj {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) (h : SumCut (m := m) p) :
    Function.Injective (rightOfCutFun p h) := by
  intro i j he
  have hi := rightOfCut_ge p h i
  have hj := rightOfCut_ge p h j
  have he' := congrArg Fin.val he
  change (p (Fin.natAdd m i)).val-m=(p (Fin.natAdd m j)).val-m at he'
  have hp : p (Fin.natAdd m i)=p (Fin.natAdd m j) := Fin.ext (by omega)
  have h₂ := congrArg Fin.val (p.injective hp)
  change m+i.val=m+j.val at h₂
  exact Fin.ext (by omega)

noncomputable def rightOfCut {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) (h : SumCut (m := m) p) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (rightOfCutFun p h)
    ⟨rightOfCutFun_inj p h,Finite.surjective_of_injective (rightOfCutFun_inj p h)⟩

/-- The two summands of a cut are recovered from the literal permutation. -/
theorem directSum_cut_eq {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) (h : SumCut (m := m) p) :
    directSumPermutation (leftOfCut p h) (rightOfCut p h)=p := by
  apply Equiv.ext
  intro j
  refine Fin.addCases (motive := fun i => directSumPermutation (leftOfCut p h) (rightOfCut p h) i = p i) ?_ ?_ j
  · intro i
    rw [directSum_castAdd]
    exact Fin.ext rfl
  · intro i
    rw [directSum_natAdd]
    apply Fin.ext
    change m+((p (Fin.natAdd m i)).val-m)=(p (Fin.natAdd m i)).val
    have hge := rightOfCut_ge p h i
    omega

theorem cut_iff_exists_directSum {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) :
    SumCut (m := m) p ↔ ∃ (q : Equiv.Perm (Fin m)) (r : Equiv.Perm (Fin n)),
      directSumPermutation q r=p := by
  constructor
  · exact fun h => ⟨leftOfCut p h,rightOfCut p h,directSum_cut_eq p h⟩
  · rintro ⟨q,r,rfl⟩
    exact directSum_is_cut q r

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonPatternSplit.lean =====
section
namespace McNamaraSteingrimsson

theorem sumCut_of_cross_values {m n : ℕ} (p : Equiv.Perm (Fin (m+n)))
    (h : ∀ i : Fin m, ∀ j : Fin n, p (Fin.castAdd n i) < p (Fin.natAdd m j)) :
    SumCut (m := m) p := by
  intro i
  let v := p (Fin.castAdd n i)
  have hv : v.val+1≤ m+n := Nat.succ_le_of_lt v.isLt
  let preimage (x : Fin (v.val+1)) := p.symm (Fin.castLE hv x)
  have hpred (x : Fin (v.val+1)) : (preimage x).val< m := by
    by_contra! hx
    let r : Fin n := ⟨(preimage x).val-m,by have ht := (preimage x).isLt; omega⟩
    have hr : preimage x=Fin.natAdd m r := Fin.ext (by
      change (preimage x).val=m+((preimage x).val-m)
      omega)
    have hlt := h i r
    rw [← hr] at hlt
    change v < p (p.symm (Fin.castLE hv x)) at hlt
    rw [Equiv.apply_symm_apply] at hlt
    have hx := x.isLt
    change v.val < x.val at hlt
    omega
  let f : Fin (v.val+1)→Fin m := fun x => ⟨(preimage x).val,hpred x⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Fin.castLE_injective hv
    apply p.symm.injective
    apply Fin.ext
    exact congrArg (fun k : Fin m => k.val) he
  have hc : v.val+1≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  exact Nat.lt_of_succ_le hc

/-- A pattern occurrence split by the host's direct-sum boundary induces
the corresponding direct-sum cut of the source pattern. -/
theorem pattern_embedding_cut {m n a b : ℕ}
    {p : Equiv.Perm (Fin (m+n))} {q : Equiv.Perm (Fin a)} {r : Equiv.Perm (Fin b)}
    (f : Fin (m+n)→Fin (a+b))
    (ho : ∀ i j, p i < p j ↔
      directSumPermutation q r (f i) < directSumPermutation q r (f j))
    (hl : ∀ i : Fin m, (f (Fin.castAdd n i)).val< a)
    (hr : ∀ j : Fin n, a≤(f (Fin.natAdd m j)).val) :
    SumCut (m := m) p := by
  apply sumCut_of_cross_values p
  intro i j
  let x : Fin a := ⟨(f (Fin.castAdd n i)).val,hl i⟩
  let y : Fin b := ⟨(f (Fin.natAdd m j)).val-a,by
    have hp := (f (Fin.natAdd m j)).isLt
    have hh := hr j
    omega⟩
  have hx : f (Fin.castAdd n i)=Fin.castAdd b x := Fin.ext rfl
  have hy : f (Fin.natAdd m j)=Fin.natAdd a y := Fin.ext (by
    change (f (Fin.natAdd m j)).val=a+((f (Fin.natAdd m j)).val-a)
    have h := hr j
    omega)
  apply (ho _ _).mpr
  rw [hx,hy,directSum_castAdd,directSum_natAdd]
  change (q x).val< a+(r y).val
  have h := (q x).isLt
  omega

/-- Any increasing sequence of selected positions crosses a fixed host
boundary at most once. Empty prefixes and tails are included. -/
theorem embedding_boundary_index {d h : ℕ} (f : Fin d→Fin h) (hf : StrictMono f) (a : ℕ) :
    ∃ k≤ d, ∀ i : Fin d, (f i).val < a ↔ i.val < k := by
  classical
  let R := (Finset.univ : Finset (Fin d)).filter (fun i => a≤(f i).val)
  by_cases hr : R.Nonempty
  · let j := R.min' hr
    have hj : j∈R := Finset.min'_mem _ _
    have hR : a≤(f j).val := (Finset.mem_filter.mp hj).2
    refine ⟨j.val,j.isLt.le,?_⟩
    intro i
    constructor
    · intro hi
      by_contra! hn
      have H : j ≤ i := hn
      exact (not_lt_of_ge (hR.trans (hf.monotone H))) hi
    · intro hi
      by_contra! hn
      have hh : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
      have H : j ≤ i := Finset.min'_le _ _ hh
      exact (not_lt_of_ge H) hi
  · refine ⟨d,le_rfl,?_⟩
    intro i
    refine iff_of_true ?_ i.isLt
    by_contra! hh
    exact hr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩

theorem pattern_embedding_factors {m n a b : ℕ}
    {p : Equiv.Perm (Fin (m+n))} {q : Equiv.Perm (Fin a)} {r : Equiv.Perm (Fin b)}
    (f : Fin (m+n)→Fin (a+b)) (hf : StrictMono f)
    (ho : ∀ i j, p i < p j ↔
      directSumPermutation q r (f i) < directSumPermutation q r (f j))
    (hl : ∀ i : Fin m, (f (Fin.castAdd n i)).val< a)
    (hr : ∀ j : Fin n, a≤(f (Fin.natAdd m j)).val) :
    ∃ (pL : Equiv.Perm (Fin m)) (pR : Equiv.Perm (Fin n)),
      directSumPermutation pL pR=p ∧ ClassicalPattern pL q ∧ ClassicalPattern pR r := by
  have hc := pattern_embedding_cut f ho hl hr
  let pL := leftOfCut p hc
  let pR := rightOfCut p hc
  have hp : directSumPermutation pL pR=p := directSum_cut_eq p hc
  refine ⟨pL,pR,hp,?_,?_⟩
  · let fL : Fin m→Fin a := fun i => ⟨(f (Fin.castAdd n i)).val,hl i⟩
    have he (i : Fin m) : f (Fin.castAdd n i)=Fin.castAdd b (fL i) := Fin.ext rfl
    refine ⟨fL,?_,?_⟩
    · intro i j hij
      exact hf (show Fin.castAdd n i < Fin.castAdd n j from hij)
    · intro i j
      have h := ho (Fin.castAdd n i) (Fin.castAdd n j)
      rw [he i,he j,directSum_castAdd,directSum_castAdd,← hp,
        directSum_castAdd,directSum_castAdd] at h
      exact h
  · let fR : Fin n→Fin b := fun j => ⟨(f (Fin.natAdd m j)).val-a,by
      have h := (f (Fin.natAdd m j)).isLt
      have h' := hr j
      omega⟩
    have he (j : Fin n) : f (Fin.natAdd m j)=Fin.natAdd a (fR j) := Fin.ext (by
      change (f (Fin.natAdd m j)).val=a+((f (Fin.natAdd m j)).val-a)
      have h := hr j
      omega)
    refine ⟨fR,?_,?_⟩
    · intro i j hij
      have hlo : Fin.natAdd m i < Fin.natAdd m j := by
        simpa only [Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] using hij
      have hlt := hf hlo
      rw [he i,he j] at hlt
      simpa only [Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] using hlt
    · intro i j
      have h := ho (Fin.natAdd m i) (Fin.natAdd m j)
      rw [he i,he j,directSum_natAdd,directSum_natAdd,← hp,
        directSum_natAdd,directSum_natAdd] at h
      simpa only [Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] using h

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonSumAssembly.lean =====
section
namespace McNamaraSteingrimsson

theorem castAdd_lt_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i < Fin.natAdd m j := by
  change i.val < m+j.val
  have h := i.isLt
  omega

theorem directSum_cases_injective {m n : ℕ} (p p' : Equiv.Perm (Fin m))
    (q q' : Equiv.Perm (Fin n)) :
    directSumPermutation p q = directSumPermutation p' q' ↔ p=p' ∧ q=q' := by
  constructor
  · intro h
    constructor
    · apply Equiv.ext
      intro i
      have he := congrFun (congrArg Equiv.toFun h) (Fin.castAdd n i)
      change directSumPermutation p q (Fin.castAdd n i) =
        directSumPermutation p' q' (Fin.castAdd n i) at he
      simp only [directSum_castAdd] at he
      exact Fin.ext (congrArg (fun z : Fin (m+n) => z.val) he)
    · apply Equiv.ext
      intro i
      have he := congrFun (congrArg Equiv.toFun h) (Fin.natAdd m i)
      change directSumPermutation p q (Fin.natAdd m i) =
        directSumPermutation p' q' (Fin.natAdd m i) at he
      simp only [directSum_natAdd] at he
      have hm := congrArg (fun z : Fin (m+n) => z.val) he
      change m+(q i).val=m+(q' i).val at hm
      exact Fin.ext (Nat.add_left_cancel hm)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem classicalPattern_directSum {a b c d : ℕ} {p : Equiv.Perm (Fin a)} {q : Equiv.Perm (Fin b)}
    {r : Equiv.Perm (Fin c)} {s : Equiv.Perm (Fin d)}
    (hp : ClassicalPattern p q) (hr : ClassicalPattern r s) :
    ClassicalPattern (directSumPermutation p r) (directSumPermutation q s) := by
  obtain ⟨f,hf,hfo⟩ := hp
  obtain ⟨g,hg,hgo⟩ := hr
  let k : Fin (a+c)→Fin (b+d) :=
    fun i => Fin.addCases (motive := fun _ => Fin (b+d)) (fun i => Fin.castAdd d (f i))
      (fun j => Fin.natAdd b (g j)) i
  have hk₁ (i : Fin a) : k (Fin.castAdd c i)=Fin.castAdd d (f i) := by simp [k]
  have hk₂ (j : Fin c) : k (Fin.natAdd a j)=Fin.natAdd b (g j) := by simp [k]
  refine ⟨k,?_,?_⟩
  · intro i j hij
    refine Fin.addCases (motive := fun i => i< j → k i< k j) ?_ ?_ i hij
    · intro i hi
      refine Fin.addCases (motive := fun j => Fin.castAdd c i < j → k (Fin.castAdd c i) < k j) ?_ ?_ j hi
      · intro j hj
        rw [hk₁,hk₁]
        exact hf hj
      · intro j _
        rw [hk₁,hk₂]
        exact castAdd_lt_natAdd _ _
    · intro i hi
      refine Fin.addCases (motive := fun j => Fin.natAdd a i < j → k (Fin.natAdd a i) < k j) ?_ ?_ j hi
      · intro j hji
        exact (lt_asymm (castAdd_lt_natAdd j i) hji).elim
      · intro j hj
        rw [hk₂,hk₂]
        simp only [Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] at hj ⊢
        exact hg hj
  · intro i j
    let P := directSumPermutation p r
    let Q := directSumPermutation q s
    have hL (i : Fin a) : Q (k (Fin.castAdd c i))=Fin.castAdd d (q (f i)) := by
      rw [hk₁,directSum_castAdd]
    have hR (j : Fin c) : Q (k (Fin.natAdd a j))=Fin.natAdd b (s (g j)) := by
      rw [hk₂,directSum_natAdd]
    change P i < P j ↔ Q (k i) < Q (k j)
    refine Fin.addCases (motive := fun i => P i < P j ↔ Q (k i) < Q (k j)) ?_ ?_ i
    · intro i
      refine Fin.addCases
        (motive := fun j => P (Fin.castAdd c i)< P j ↔ Q (k (Fin.castAdd c i))< Q (k j))
        ?_ ?_ j
      · intro j
        rw [hL,hL]
        rw [show P=directSumPermutation p r from rfl,directSum_castAdd,directSum_castAdd]
        exact hfo _ _
      · intro j
        rw [hL,hR]
        rw [show P=directSumPermutation p r from rfl,directSum_castAdd,directSum_natAdd]
        exact iff_of_true (castAdd_lt_natAdd _ _) (castAdd_lt_natAdd _ _)
    · intro i
      refine Fin.addCases
        (motive := fun j => P (Fin.natAdd a i)< P j ↔ Q (k (Fin.natAdd a i))< Q (k j))
        ?_ ?_ j
      · intro j
        rw [hR,hL]
        rw [show P=directSumPermutation p r from rfl,directSum_natAdd,directSum_castAdd]
        exact iff_of_false (not_lt_of_ge (castAdd_lt_natAdd _ _).le)
          (not_lt_of_ge (castAdd_lt_natAdd _ _).le)
      · intro j
        rw [hR,hR]
        rw [show P=directSumPermutation p r from rfl,directSum_natAdd,directSum_natAdd]
        simpa only [Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] using hgo i j

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonLayerRestriction.lean =====
section
namespace McNamaraSteingrimsson

open Finset

def usedLayerLabels {v : List Bool} (S : Finset (LayerPosition v)) : Finset (Fin v.length) :=
  S.image Sigma.fst

abbrev UsedLayer {v : List Bool} (S : Finset (LayerPosition v)) :=
  {i : Fin v.length // i ∈ usedLayerLabels S}

abbrev LayerFiber {v : List Bool} (S : Finset (LayerPosition v)) (i : UsedLayer S) :=
  {j : Fin (sizedAt v i.val) // (⟨i.val,j⟩ : LayerPosition v) ∈ S}

theorem layerFiber_card_bounds {v : List Bool} (S : Finset (LayerPosition v)) (i : UsedLayer S) :
    1≤ Fintype.card (LayerFiber S i) ∧ Fintype.card (LayerFiber S i)≤2 := by
  classical
  refine ⟨?_,?_⟩
  · obtain ⟨⟨k,j⟩,hj,hk⟩ := Finset.mem_image.mp i.property
    have h : k=i.val := hk
    subst k
    exact Fintype.card_pos_iff.mpr ⟨⟨j,hj⟩⟩
  · exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
      (by simpa using sizedAt_le_two v i.val)

def chosenLayerSlots {v : List Bool} (S : Finset (LayerPosition v)) :
    {p : LayerPosition v // p ∈ S} ≃ (Σ i : UsedLayer S, LayerFiber S i) where
  toFun p := ⟨⟨p.val.fst,mem_image_of_mem Sigma.fst p.property⟩, ⟨p.val.snd,p.property⟩⟩
  invFun q := ⟨⟨q.fst.val,q.snd.val⟩,q.snd.property⟩
  left_inv p := by rcases p with ⟨⟨i,j⟩,h⟩; rfl
  right_inv p := by rcases p with ⟨⟨i,hi⟩,⟨j,hj⟩⟩; rfl

noncomputable def usedLayerOrder {v : List Bool} (S : Finset (LayerPosition v)) :
    Fin (Fintype.card (UsedLayer S)) ≃o UsedLayer S :=
  Fintype.orderIsoFinOfCardEq _ rfl

noncomputable def restrictionWord {v : List Bool} (S : Finset (LayerPosition v)) : List Bool :=
  List.ofFn fun k : Fin (Fintype.card (UsedLayer S)) =>
    decide (Fintype.card (LayerFiber S (usedLayerOrder S k))=2)

theorem restrictionWord_length {v : List Bool} (S : Finset (LayerPosition v)) :
    (restrictionWord S).length=Fintype.card (UsedLayer S) := by simp [restrictionWord]

noncomputable def restrictionLayerOrder {v : List Bool} (S : Finset (LayerPosition v)) :
    Fin (restrictionWord S).length ≃o UsedLayer S :=
  (Fin.castOrderIso (restrictionWord_length S)).trans (usedLayerOrder S)

theorem restrictionWord_sizedAt {v : List Bool} (S : Finset (LayerPosition v))
    (i : Fin (restrictionWord S).length) :
    sizedAt (restrictionWord S) i=Fintype.card (LayerFiber S (restrictionLayerOrder S i)) := by
  let c := Fintype.card (LayerFiber S (restrictionLayerOrder S i))
  have hv : (restrictionWord S).get i=decide (c=2) := by
    exact List.get_ofFn
      (fun k : Fin (Fintype.card (UsedLayer S)) =>
        decide (Fintype.card (LayerFiber S (usedLayerOrder S k))=2)) i
  change layerSize ((restrictionWord S).get i)=c
  rw [hv]
  by_cases h : c=2
  · simp [layerSize,h]
  · obtain ⟨h1,h2⟩ := layerFiber_card_bounds S (restrictionLayerOrder S i)
    change 1≤ c at h1
    change c≤2 at h2
    have hc : c=1 := by omega
    simp [layerSize,hc]

noncomputable def layerFiberOrder {v : List Bool} (S : Finset (LayerPosition v)) (i : UsedLayer S) :
    LayerFiber S i ≃ Fin (Fintype.card (LayerFiber S i)) :=
  codeRank (fun j : LayerFiber S i => j.val.val)
    (fun _ _ h => Subtype.ext (Fin.ext h))

theorem layerFiberOrder_lt_iff {v : List Bool} (S : Finset (LayerPosition v)) (i : UsedLayer S)
    (a b : LayerFiber S i) :
    layerFiberOrder S i a < layerFiberOrder S i b ↔ a.val.val < b.val.val :=
  codeRank_lt_iff _ _ _ _

noncomputable def layerRestrictionEquiv {v : List Bool} (S : Finset (LayerPosition v)) :
    LayerPosition (restrictionWord S) ≃ {p : LayerPosition v // p∈S} :=
  (Equiv.sigmaCongr (restrictionLayerOrder S).toEquiv fun i =>
    (Fin.castOrderIso (restrictionWord_sizedAt S i)).toEquiv.trans
      (layerFiberOrder S (restrictionLayerOrder S i)).symm).trans (chosenLayerSlots S).symm

theorem layerRestriction_fst {v : List Bool} (S : Finset (LayerPosition v))
    (p : LayerPosition (restrictionWord S)) :
    (layerRestrictionEquiv S p).val.fst=(restrictionLayerOrder S p.fst).val := rfl

private theorem layerRestriction_slot_lt {v : List Bool} (S : Finset (LayerPosition v))
    (i : Fin (restrictionWord S).length) (a b : Fin (sizedAt (restrictionWord S) i)) :
    (layerRestrictionEquiv S ⟨i,a⟩).val.snd.val <
      (layerRestrictionEquiv S ⟨i,b⟩).val.snd.val ↔ a.val < b.val := by
  let e := layerFiberOrder S (restrictionLayerOrder S i)
  let k := Fin.cast (restrictionWord_sizedAt S i)
  change (e.symm (k a)).val.val < (e.symm (k b)).val.val ↔ a.val < b.val
  rw [← layerFiberOrder_lt_iff S (restrictionLayerOrder S i)]
  change e (e.symm (k a)) < e (e.symm (k b)) ↔ _
  simp only [Equiv.apply_symm_apply]
  rfl

theorem layerRestriction_preserves_order {v : List Bool} (S : Finset (LayerPosition v))
    (p q : LayerPosition (restrictionWord S)) :
    (positionLT p q ↔ positionLT (layerRestrictionEquiv S p).val (layerRestrictionEquiv S q).val) ∧
      (valueLT p q ↔ valueLT (layerRestrictionEquiv S p).val (layerRestrictionEquiv S q).val) := by
  rcases p with ⟨i,a⟩
  rcases q with ⟨j,b⟩
  by_cases hij : i=j
  · subst j
    constructor
    · simp only [positionLT,layerRestriction_fst,lt_irrefl,false_or,true_and]
      exact (layerRestriction_slot_lt S i a b).symm
    · simp only [valueLT,layerRestriction_fst,lt_irrefl,false_or,true_and]
      exact (layerRestriction_slot_lt S i b a).symm
  · constructor <;> simp [positionLT,valueLT,layerRestriction_fst,hij]

theorem restrictionWord_subword {v : List Bool} (S : Finset (LayerPosition v)) :
    LayerSubword (restrictionWord S) v := by
  apply layerPattern_iff_subword.mp
  refine ⟨fun p => (layerRestrictionEquiv S p).val,
    Subtype.val_injective.comp (layerRestrictionEquiv S).injective, ?_,?_⟩
  · intro p q
    exact (layerRestriction_preserves_order S p q).1
  · intro p q
    exact (layerRestriction_preserves_order S p q).2

/-- An arbitrary selected subpermutation of a layered permutation is layered.
The canonical word comes from the nonempty intersections with host layers. -/
theorem subpattern_of_layered_is_layered {m : ℕ} {v : List Bool} {p : Equiv.Perm (Fin m)}
    (h : ClassicalPattern p (layerPermutation v)) :
    ∃ w : List Bool, LayerSubword w v ∧ ClassicalPattern p (layerPermutation w) ∧
      ClassicalPattern (layerPermutation w) p := by
  classical
  obtain ⟨f,hf,ho⟩ := h
  let pv := codeRank (@posCode v) (posCode_inj v)
  let vv := codeRank (@valCode v) (valCode_inj v)
  let selection : Fin m → LayerPosition v := fun i => pv.symm (f i)
  let S := Finset.univ.image selection
  let w := restrictionWord S
  let e := layerRestrictionEquiv S
  let pw := codeRank (@posCode w) (posCode_inj w)
  let vw := codeRank (@valCode w) (valCode_inj w)
  have hpv (a b : LayerPosition v) : pv a < pv b ↔ positionLT a b :=
    (codeRank_lt_iff _ _ _ _).trans (posCode_lt_iff _ _)
  have hvv (a b : LayerPosition v) : vv a < vv b ↔ valueLT a b :=
    (codeRank_lt_iff _ _ _ _).trans (valCode_lt_iff _ _)
  have hpw (a b : LayerPosition w) : pw a < pw b ↔ positionLT a b :=
    (codeRank_lt_iff _ _ _ _).trans (posCode_lt_iff _ _)
  have hvw (a b : LayerPosition w) : vw a < vw b ↔ valueLT a b :=
    (codeRank_lt_iff _ _ _ _).trans (valCode_lt_iff _ _)
  let sel : Fin m ≃ {z : LayerPosition v // z ∈ S} :=
    Equiv.ofBijective (fun i => ⟨selection i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun _ _ e => hf.injective (pv.symm.injective (congrArg (fun x : {z : LayerPosition v // z ∈ S} => x.val) e)),
      fun ⟨z,hz⟩ => by
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hz
        exact ⟨i,Subtype.ext hi⟩⟩
  let g : Fin m ≃ Fin (Fintype.card (LayerPosition w)) := (sel.trans e.symm).trans pw
  have hg' (i : Fin m) : pw.symm (g i) = e.symm (sel i) := by
    simp [g]
  have he' (i : Fin m) : (e (pw.symm (g i))).val=selection i := by
    rw [hg',Equiv.apply_symm_apply]
    rfl
  have hg : StrictMono g := by
    intro i j hij
    have hpos : positionLT (selection i) (selection j) := by
      apply (hpv _ _).mp
      simpa [selection] using hf hij
    have he := (layerRestriction_preserves_order S (pw.symm (g i)) (pw.symm (g j))).1
    rw [show layerRestrictionEquiv S=e from rfl,he',he'] at he
    have h' := (hpw _ _).mpr (he.mpr hpos)
    simpa only [Equiv.apply_symm_apply] using h'
  have horder (i j : Fin m) :
      p i < p j ↔ layerPermutation w (g i) < layerPermutation w (g j) := by
    change p i < p j ↔ vw (pw.symm (g i)) < vw (pw.symm (g j))
    rw [hvw]
    have he := (layerRestriction_preserves_order S (pw.symm (g i)) (pw.symm (g j))).2
    rw [show layerRestrictionEquiv S=e from rfl,he',he'] at he
    rw [he,← hvv]
    exact ho i j
  refine ⟨w,restrictionWord_subword S,⟨g,hg,horder⟩,g.symm,?_,?_⟩
  · intro i j hi
    apply hg.lt_iff_lt.mp
    simpa only [Equiv.apply_symm_apply] using hi
  · intro i j
    have he := (horder (g.symm i) (g.symm j)).symm
    simpa only [Equiv.apply_symm_apply] using he

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonUnpoint.lean =====
section
namespace McNamaraSteingrimsson

theorem tail_val_lt {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (h : p 0=Fin.last n)
    (i : Fin n) : (p i.succ).val< n := by
  have hle := Fin.le_last (p i.succ)
  have hne : p i.succ≠Fin.last n := fun hi => Fin.succ_ne_zero i (p.injective (hi.trans h.symm))
  exact lt_of_le_of_ne hle (fun he => hne (Fin.ext he))

theorem preimage_tail_ne_zero {n : ℕ} (p : Equiv.Perm (Fin (n+1)))
    (h : p 0=Fin.last n) (j : Fin n) : p.symm j.castSucc≠0 := by
  intro he
  have hc := congrArg p he
  rw [Equiv.apply_symm_apply,h] at hc
  exact (Fin.castSucc_lt_last j).ne hc

def unpoint {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (h : p 0=Fin.last n) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨(p i.succ).val,tail_val_lt p h i⟩
  invFun j := (p.symm j.castSucc).pred (preimage_tail_ne_zero p h j)
  left_inv i := by
    have he : Fin.castSucc (⟨(p i.succ).val,tail_val_lt p h i⟩ : Fin n)=p i.succ :=
      Fin.ext rfl
    simp only [he,Equiv.symm_apply_apply,Fin.pred_succ]
  right_inv j := by
    apply Fin.ext
    simp only [Fin.succ_pred,Equiv.apply_symm_apply,Fin.val_castSucc]

theorem pointed_unpoint {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (h : p 0=Fin.last n) :
    pointedPermutation (unpoint p h)=p := by
  apply Equiv.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [pointed_zero] using h.symm
  · rw [pointed_succ]
    apply Fin.ext
    rfl

theorem pattern_first_maximum_of_has312 {m n : ℕ} {p : Equiv.Perm (Fin (m+1))}
    {q : Equiv.Perm (Fin n)} (hp : Has312 p) (hq : ¬Has312 q)
    (h : ClassicalPattern p (pointedPermutation q)) :
    p 0=Fin.last m := by
  obtain ⟨f,hf,ho⟩ := h
  have h0 : f 0=0 := by
    by_contra! h
    refine hq (hp.of_pattern (pointedPattern_omit f hf ho ?_))
    intro i
    exact Fin.pos_iff_ne_zero.mp ((Fin.pos_iff_ne_zero.mpr h).trans_le (hf.monotone (Fin.zero_le i)))
  apply le_antisymm (Fin.le_last _)
  by_contra! ht
  have hb : p 0< p (p.symm (Fin.last m)) := by rwa [Equiv.apply_symm_apply]
  have hc := (ho _ _).mp hb
  rw [h0,pointed_zero] at hc
  exact (not_lt_of_ge (Fin.le_last _)) hc

theorem pattern_in_pointed_iff {m n : ℕ} {p : Equiv.Perm (Fin (m+1))}
    {q : Equiv.Perm (Fin n)} (hp : Has312 p) (hq : ¬Has312 q) :
    ClassicalPattern p (pointedPermutation q) ↔
      ∃ (h : p 0=Fin.last m), ClassicalPattern (unpoint p h) q := by
  constructor
  · intro h
    have ht := pattern_first_maximum_of_has312 hp hq h
    refine ⟨ht,?_⟩
    rw [← pointed_unpoint p ht,pointedPattern_iff_tail_or_omit] at h
    exact h.resolve_right (fun h => hq ((pointed_unpoint p ht) ▸ hp |>.of_pattern h))
  · rintro ⟨ht,h⟩
    rw [← pointed_unpoint p ht]
    exact pointedPattern_lift h

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonDistinct.lean =====
section
namespace McNamaraSteingrimsson

theorem layerSubword_length_le {u v : List Bool} (h : LayerSubword u v) :
    u.length≤ v.length := by
  induction h with
  | nil => simp
  | cons _ _ ih => exact Nat.succ_le_succ ih
  | cons_right _ ih => exact ih.trans (Nat.le_succ _)

theorem layerSubword_same_length {u v : List Bool} (h : LayerSubword u v)
    (hl : u.length=v.length) : List.Forall₂ (fun a b => layerSize a≤ layerSize b) u v := by
  induction h with
  | @nil l => cases l with
    | nil => exact .nil
    | cons x l => simp at hl
  | cons h₁ _ ih =>
    exact .cons h₁ (ih (Nat.succ.inj hl))
  | cons_right h₁ _ =>
    have hle := layerSubword_length_le h₁
    simp only [List.length_cons] at hl
    omega

theorem layerSubword_antisymm {u v : List Bool} (hu : LayerSubword u v)
    (hv : LayerSubword v u) : u=v := by
  have hl := le_antisymm (layerSubword_length_le hu) (layerSubword_length_le hv)
  have h₁ := layerSubword_same_length hu hl
  have h₂ := layerSubword_same_length hv hl.symm
  clear hu hv hl
  induction h₁ with
  | nil => rfl
  | @cons a b l₁ l₂ hab _ ih =>
    cases h₂ with
    | cons hba htail =>
      have h : a=b := by cases a <;> cases b <;> simp [layerSize] at hab hba ⊢
      subst b
      rw [ih htail]

/-- Two distinct layer words cannot represent the same classical permutation
pattern, even when their lengths are presented by different finiteness proofs. -/
theorem layerPermutation_distinct_of_pattern_both {u v : List Bool}
    (hu : ClassicalPattern (layerPermutation u) (layerPermutation v))
    (hv : ClassicalPattern (layerPermutation v) (layerPermutation u)) : u=v :=
  layerSubword_antisymm (layerPermutation_pattern_iff_subword.mp hu)
    (layerPermutation_pattern_iff_subword.mp hv)

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonContainment.lean =====
section

end

-- ===== from lean/Conjectures/McNamaraSteingrimssonMiddleLayers.lean =====
section
namespace McNamaraSteingrimsson

open Polynomial BigOperators

/-- Every layer is retained; precisely the size-one layers may grow. -/
def layerChoices : List Bool → Finset (List Bool)
  | [] => {[]}
  | true::a => (layerChoices a).map (prefixEmbed true)
  | false::a => (layerChoices a).map (prefixEmbed false) ∪ (layerChoices a).map (prefixEmbed true)

@[simp] private theorem prefixEmbed_apply (b : Bool) (w : List Bool) : prefixEmbed b w=b::w := rfl

theorem mem_layerChoices {a w : List Bool} :
    w∈layerChoices a ↔ List.Forall₂ (fun x y => layerSize x≤ layerSize y) a w := by
  induction a generalizing w with
  | nil =>
    cases w with
    | nil => exact iff_of_true (by simp [layerChoices]) .nil
    | cons i w =>
      simp only [layerChoices,Finset.mem_singleton,List.cons_ne_nil,false_iff]
      intro h
      cases h
  | cons b a ih =>
    cases b <;> cases w with
    | nil =>
      simp [layerChoices]
    | cons c w =>
      cases c <;> simp [layerChoices,ih,layerSize, List.forall₂_cons]

theorem forall₂_layerWeight {a w : List Bool}
    (h : List.Forall₂ (fun x y => layerSize x≤ layerSize y) a w) :
    layerWeight a≤ layerWeight w := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => exact Nat.add_le_add h ih

theorem layerChoices_length {a w : List Bool} (hw : w∈layerChoices a) :
    w.length=a.length :=
  (List.Forall₂.length_eq (mem_layerChoices.mp hw)).symm

theorem forall₂_subword {a w : List Bool}
    (h : List.Forall₂ (fun x y => layerSize x≤ layerSize y) a w) : LayerSubword a w := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem subword_all_twos (w : List Bool) : LayerSubword w (List.replicate w.length true) := by
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    change LayerSubword (a::w) (true::List.replicate w.length true)
    apply List.SublistForall₂.cons _ ih
    cases a <;> decide

theorem layerChoices_iff_layered_interval {a w : List Bool} :
    w∈layerChoices a ↔
      ClassicalPattern (layerPermutation a) (layerPermutation w) ∧
        ClassicalPattern (layerPermutation w) (layerPermutation (List.replicate a.length true)) := by
  simp only [layerPermutation_pattern_iff_subword]
  constructor
  · intro hw
    have hlen := layerChoices_length hw
    exact ⟨forall₂_subword (mem_layerChoices.mp hw), hlen ▸ subword_all_twos w⟩
  · rintro ⟨h₁,h₂⟩
    have hc := layerSubword_length_le h₂
    rw [List.length_replicate] at hc
    exact mem_layerChoices.mpr (layerSubword_same_length h₁ (le_antisymm (layerSubword_length_le h₁) hc))

noncomputable def layerChoicePolynomial (a : List Bool) : ℤ[X] :=
  ∑ w∈layerChoices a, X^(layerWeight w-layerWeight a)

theorem layerChoicePolynomial_cons_true (a : List Bool) :
    layerChoicePolynomial (true::a)=layerChoicePolynomial a := by
  simp only [layerChoicePolynomial,layerChoices,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro w _
  change X^(2+layerWeight w-(2+layerWeight a))=_
  rw [Nat.add_sub_add_left]

theorem layerChoicePolynomial_cons_false (a : List Bool) :
    layerChoicePolynomial (false::a)=(1+X)*layerChoicePolynomial a := by
  have hdis : Disjoint ((layerChoices a).map (prefixEmbed false)) ((layerChoices a).map (prefixEmbed true)) := by
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    obtain ⟨p,_,hp⟩ := Finset.mem_map.mp h₁
    obtain ⟨q,_,hq⟩ := Finset.mem_map.mp h₂
    have he : false::p=true::q := hp.trans hq.symm
    cases he
  simp only [layerChoicePolynomial,layerChoices,Finset.sum_union hdis,Finset.sum_map,add_mul,
    one_mul,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  have hle := forall₂_layerWeight (mem_layerChoices.mp hw)
  change X^(1+layerWeight w-(1+layerWeight a)) +
      X^(2+layerWeight w-(1+layerWeight a)) =
    X^(layerWeight w-layerWeight a)+X*X^(layerWeight w-layerWeight a)
  rw [Nat.add_sub_add_left,
    show 2+layerWeight w-(1+layerWeight a)=1+(layerWeight w-layerWeight a) by omega,
    pow_add,pow_one]

theorem layerChoicePolynomial_is_binomial (a : List Bool) :
    layerChoicePolynomial a=(1+X)^(a.count false) := by
  induction a with
  | nil => simp [layerChoicePolynomial,layerChoices,layerWeight]
  | cons b a ih =>
    cases b
    · rw [layerChoicePolynomial_cons_false,ih]
      simp [pow_succ']
    · rw [layerChoicePolynomial_cons_true,ih]
      simp

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonPointedInterval.lean =====
section
namespace McNamaraSteingrimsson

/-- Every literal intermediate pattern between the two pointed layered
endpoints is itself pointed layered, with the specified tail-word inclusions. -/
theorem pointedInterval_classifies {a b : List Bool} {n : ℕ}
    {p : Equiv.Perm (Fin (n+1))} (ha : 2≤ a.length)
    (hl : ClassicalPattern (pointedPermutation (layerPermutation a)) p)
    (hr : ClassicalPattern p (pointedPermutation (layerPermutation b))) :
    ∃ w : List Bool, LayerSubword a w ∧ LayerSubword w b ∧
      ClassicalPattern p (pointedPermutation (layerPermutation w)) ∧
      ClassicalPattern (pointedPermutation (layerPermutation w)) p := by
  have h312 : Has312 p := (pointedLayer_contains312 a ha).of_pattern hl
  obtain ⟨hmax,htail⟩ := (pattern_in_pointed_iff h312 (layerPermutation_avoids312 b)).mp hr
  obtain ⟨w,hwb,hpw,hwp⟩ := subpattern_of_layered_is_layered htail
  have hright : ClassicalPattern p (pointedPermutation (layerPermutation w)) := by
    rw [← pointed_unpoint p hmax]
    exact pointedPattern_lift hpw
  have hleft : ClassicalPattern (pointedPermutation (layerPermutation w)) p := by
    rw [← pointed_unpoint p hmax]
    exact pointedPattern_lift hwp
  have haw := (pointedLayer_pattern_iff_subword ha).mp (classicalPattern_trans hl hright)
  exact ⟨w,haw,hwb,hright,hleft⟩

theorem pointedInterval_all_twos_classifies {a : List Bool} {n : ℕ}
    {p : Equiv.Perm (Fin (n+1))} (ha : 2≤ a.length)
    (hl : ClassicalPattern (pointedPermutation (layerPermutation a)) p)
    (hr : ClassicalPattern p
      (pointedPermutation (layerPermutation (List.replicate a.length true)))) :
    ∃ w∈layerChoices a, ClassicalPattern p (pointedPermutation (layerPermutation w)) ∧
      ClassicalPattern (pointedPermutation (layerPermutation w)) p := by
  obtain ⟨w,h₁,h₂,h₃,h₄⟩ := pointedInterval_classifies ha hl hr
  refine ⟨w,layerChoices_iff_layered_interval.mpr ⟨?_,?_⟩,h₃,h₄⟩
  · exact layerPermutation_pattern_iff_subword.mpr h₁
  · exact layerPermutation_pattern_iff_subword.mpr h₂

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonPatternSize.lean =====
section
namespace McNamaraSteingrimsson

theorem classicalPattern_size_le {m n : ℕ} {p : Equiv.Perm (Fin m)} {q : Equiv.Perm (Fin n)}
    (h : ClassicalPattern p q) : m≤ n := by
  obtain ⟨f,hf,_⟩ := h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf.injective

theorem classicalPattern_same_size_iff_eq {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    ClassicalPattern p q ↔ p=q := by
  constructor
  · rintro ⟨f,hf,ho⟩
    have he : f=id := hf.eq_id
    subst f
    have ht : StrictMono (q ∘ p.symm) := by
      intro i j h
      have h' : p (p.symm i)< p (p.symm j) := by simpa using h
      exact (ho _ _).mp h'
    have h' := ht.eq_id
    apply Equiv.ext
    intro i
    have h := congrFun h' (p i)
    simpa using h.symm
  · rintro rfl
    exact ⟨id,strictMono_id,fun _ _ => Iff.rfl⟩

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonPointedCount.lean =====
section
namespace McNamaraSteingrimsson

def castPermutation {m n : ℕ} (h : m=n) (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  h ▸ p

theorem classicalPattern_cast_left {m m' n : ℕ} (h : m=m') (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) : ClassicalPattern (castPermutation h p) q ↔ ClassicalPattern p q := by
  subst m'
  rfl

theorem classicalPattern_cast_right {m n n' : ℕ} (h : n=n') (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) : ClassicalPattern p (castPermutation h q) ↔ ClassicalPattern p q := by
  subst n'
  rfl

theorem classicalPattern_refl {m : ℕ} (p : Equiv.Perm (Fin m)) : ClassicalPattern p p :=
  ⟨id,strictMono_id,fun _ _ => Iff.rfl⟩

abbrev ChosenLayerWord (a : List Bool) (n : ℕ) :=
  {w : List Bool // w∈layerChoices a ∧ layerWeight w=n}

abbrev PointedLayerInterval (a : List Bool) (n : ℕ) :=
  {p : Equiv.Perm (Fin (n+1)) //
    ClassicalPattern (pointedPermutation (layerPermutation a)) p ∧
    ClassicalPattern p (pointedPermutation (layerPermutation (List.replicate a.length true)))}

theorem layerWord_size_certificate {a : List Bool} {n : ℕ} (w : ChosenLayerWord a n) :
    Fintype.card (LayerPosition w.val)+1=n+1 := by
  rw [card_layerPosition,w.property.2]

noncomputable def chosenWordToPattern {a : List Bool} {n : ℕ} (w : ChosenLayerWord a n) :
    PointedLayerInterval a n := by
  let h := layerWord_size_certificate w
  let p := pointedPermutation (layerPermutation w.val)
  have hlr := layerChoices_iff_layered_interval.mp w.property.1
  exact ⟨castPermutation h p,
    (classicalPattern_cast_right h _ p).mpr (pointedPattern_lift hlr.1),
    (classicalPattern_cast_left h p _).mpr (pointedPattern_lift hlr.2)⟩

theorem chosenWordToPattern_injective {a : List Bool} (ha : 2≤ a.length) (n : ℕ) :
    Function.Injective (@chosenWordToPattern a n) := by
  intro p q h
  have he := congrArg (fun x : PointedLayerInterval a n => x.val) h
  have gh : ClassicalPattern (chosenWordToPattern p).val (chosenWordToPattern q).val :=
    he ▸ classicalPattern_refl (chosenWordToPattern p).val
  have gh' : ClassicalPattern (chosenWordToPattern q).val (chosenWordToPattern p).val :=
    he.symm ▸ classicalPattern_refl (chosenWordToPattern q).val
  simp only [chosenWordToPattern,classicalPattern_cast_left,classicalPattern_cast_right] at gh gh'
  have hp : 2≤ p.val.length := (layerChoices_length p.property.1).symm ▸ ha
  have hq : 2≤ q.val.length := (layerChoices_length q.property.1).symm ▸ ha
  exact Subtype.ext (layerSubword_antisymm ((pointedLayer_pattern_iff_subword hp).mp gh)
    ((pointedLayer_pattern_iff_subword hq).mp gh'))

theorem chosenWordToPattern_surjective {a : List Bool} (ha : 2≤ a.length) (n : ℕ) :
    Function.Surjective (@chosenWordToPattern a n) := by
  rintro ⟨p,hp,hq⟩
  obtain ⟨w,hw,hl,hr⟩ := pointedInterval_all_twos_classifies ha hp hq
  have hsize := le_antisymm (classicalPattern_size_le hr) (classicalPattern_size_le hl)
  rw [card_layerPosition] at hsize
  have hn : layerWeight w=n := by omega
  let x : ChosenLayerWord a n := ⟨w,hw,hn⟩
  refine ⟨x,Subtype.ext ?_⟩
  apply (classicalPattern_same_size_iff_eq _ _).mp
  let h := layerWord_size_certificate x
  change ClassicalPattern (castPermutation h (pointedPermutation (layerPermutation w))) p
  exact (classicalPattern_cast_left _ _ _).mpr hr

/-- The exact incidence correspondence for the pointed interval, with each
size class counted once as literal permutations of a finite chain. -/
noncomputable def pointedInterval_word_equiv {a : List Bool} (ha : 2≤ a.length) (n : ℕ) :
    ChosenLayerWord a n ≃ PointedLayerInterval a n :=
  Equiv.ofBijective chosenWordToPattern
    ⟨chosenWordToPattern_injective ha n,chosenWordToPattern_surjective ha n⟩

theorem pointedInterval_count_eq_words {a : List Bool} (ha : 2≤ a.length) (n : ℕ) :
    Nat.card (PointedLayerInterval a n)=Nat.card (ChosenLayerWord a n) :=
  Nat.card_congr (pointedInterval_word_equiv ha n).symm

open Polynomial BigOperators

noncomputable def relativeLayerWords (a : List Bool) (r : ℕ) : Finset (List Bool) :=
  (layerChoices a).filter (fun w => layerWeight w-layerWeight a=r)

noncomputable def chosenLayerWord_relative_equiv (a : List Bool) (r : ℕ) :
    ChosenLayerWord a (layerWeight a+r) ≃ ↥(relativeLayerWords a r) where
  toFun p := ⟨p.val,Finset.mem_filter.mpr ⟨p.property.1,
    by have h := p.property.2; omega⟩⟩
  invFun p := ⟨p.val,(Finset.mem_filter.mp p.property).1,by
    have h := (Finset.mem_filter.mp p.property).2
    have hle := forall₂_layerWeight (mem_layerChoices.mp (Finset.mem_filter.mp p.property).1)
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem layerChoicePolynomial_coeff (a : List Bool) (r : ℕ) :
    (layerChoicePolynomial a).coeff r=(relativeLayerWords a r).card := by
  unfold layerChoicePolynomial relativeLayerWords
  simp only [finsetSum_coeff,Polynomial.coeff_X_pow]
  rw [← Finset.sum_filter]
  simp [eq_comm]

/-- Every rank in the literal pointed pattern interval is binomial. -/
theorem pointedInterval_rank_binomial {a : List Bool} (ha : 2≤ a.length) (r : ℕ) :
    Nat.card (PointedLayerInterval a (layerWeight a+r))=(a.count false).choose r := by
  rw [pointedInterval_count_eq_words ha]
  rw [Nat.card_congr (chosenLayerWord_relative_equiv a r),Nat.card_eq_fintype_card,Fintype.card_coe]
  have h := layerChoicePolynomial_coeff a r
  rw [layerChoicePolynomial_is_binomial,coeff_one_add_X_pow] at h
  exact_mod_cast h.symm

/-- The small endpoint's exact tail word from the written counterexample. -/
def alphaCaseWord : List Bool := (List.replicate 8 [false,false,false,true]).flatten++[false]

theorem alpha_weight : layerWeight alphaCaseWord=41 := by decide

theorem pointedWrittenEndpoints_rankCount (r : ℕ) :
    Nat.card (PointedLayerInterval alphaCaseWord (41+r))=(25 : ℕ).choose r := by
  have hh := pointedInterval_rank_binomial (a := alphaCaseWord) (by decide) r
  rw [alpha_weight] at hh
  change Nat.card (PointedLayerInterval alphaCaseWord (41+r))=(25 : ℕ).choose r at hh
  exact hh

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonSplitSound.lean =====
section
namespace McNamaraSteingrimsson

theorem castPermutation_apply {m n : ℕ} (h : m=n) (p : Equiv.Perm (Fin m)) (i : Fin n) :
    castPermutation h p i=Fin.cast h (p (Fin.cast h.symm i)) := by
  subst n
  rfl

theorem castPermutation_symm {m n : ℕ} (h : m=n) (p : Equiv.Perm (Fin n)) :
    castPermutation h (castPermutation h.symm p)=p := by
  subst n
  rfl

/-- A literal subpattern of a direct sum splits, at the first selected
position in the second host summand, into its two canonical subpatterns. -/
theorem classicalPattern_iff_splits {d a b : ℕ} (p : Equiv.Perm (Fin d))
    (q : Equiv.Perm (Fin a)) (r : Equiv.Perm (Fin b)) :
    ClassicalPattern p (directSumPermutation q r) ↔
      ∃ (k l : ℕ) (h : k+l=d) (pL : Equiv.Perm (Fin k)) (pR : Equiv.Perm (Fin l)),
        castPermutation h (directSumPermutation pL pR)=p ∧ ClassicalPattern pL q ∧
          ClassicalPattern pR r := by
  constructor
  · rintro ⟨f,hf,ho⟩
    obtain ⟨k,hk,hcuts⟩ := embedding_boundary_index f hf a
    let l := d-k
    have h : k+l=d := by dsimp [l]; omega
    let p' := castPermutation h.symm p
    let f' : Fin (k+l)→Fin (a+b) := fun i => f (Fin.cast h i)
    have hf' : StrictMono f' := fun _ _ hi => hf hi
    have ho' (i j : Fin (k+l)) : p' i < p' j ↔
        directSumPermutation q r (f' i) < directSumPermutation q r (f' j) := by
      have hh := ho (Fin.cast h i) (Fin.cast h j)
      change castPermutation h.symm p i < castPermutation h.symm p j ↔ _
      rw [castPermutation_apply,castPermutation_apply]
      exact hh
    have hleft (i : Fin k) : (f' (Fin.castAdd l i)).val< a := by
      exact (hcuts _).mpr i.isLt
    have hright (j : Fin l) : a≤(f' (Fin.natAdd k j)).val := by
      apply Nat.le_of_not_gt
      intro hh
      have hlt := (hcuts _).mp hh
      change k+j.val < k at hlt
      omega
    obtain ⟨pL,pR,hp,hL,hR⟩ := pattern_embedding_factors f' hf' ho' hleft hright
    refine ⟨k,l,h,pL,pR,?_,hL,hR⟩
    rw [hp]
    exact castPermutation_symm h p
  · rintro ⟨k,l,h,pL,pR,rfl,hL,hR⟩
    exact (classicalPattern_cast_left h _ _).mpr (classicalPattern_directSum hL hR)

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonTwoSummandInterval.lean =====
section
namespace McNamaraSteingrimsson

theorem castPermutation_trans {ℓ m n : ℕ} (h₁ : ℓ=m) (h₂ : m=n)
    (p : Equiv.Perm (Fin ℓ)) :
    castPermutation h₂ (castPermutation h₁ p)=castPermutation (h₁.trans h₂) p := by
  subst m n
  rfl

theorem castPermutation_directSum_left {m m' n : ℕ} (h : m=m')
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    castPermutation (congrArg (·+n) h) (directSumPermutation p q) =
      directSumPermutation (castPermutation h p) q := by
  subst m'
  rfl

def FullPrefixFamily {m n d : ℕ} (α : Equiv.Perm (Fin (m+1))) (π : Equiv.Perm (Fin n))
    (β : Equiv.Perm (Fin d)) : Prop :=
  ∃ (l : ℕ) (h : m+1+l=d) (pR : Equiv.Perm (Fin l)),
    castPermutation h (directSumPermutation α pR)=β ∧ ClassicalPattern pR π

def ProperPrefixFamily {m n d : ℕ} (α : Equiv.Perm (Fin (m+1))) (π : Equiv.Perm (Fin n))
    (β : Equiv.Perm (Fin d)) : Prop :=
  ∃ (k l : ℕ) (h : k+l=d) (pL : Equiv.Perm (Fin k)) (pR : Equiv.Perm (Fin l)),
    k< m+1 ∧ castPermutation h (directSumPermutation pL pR)=β ∧
      ClassicalPattern pL α ∧ ClassicalPattern α pR ∧ ClassicalPattern pR π

/-- The two families in equation (1) of the written disproof, stated
as an exact classification of actual distinct permutation patterns. -/
theorem classicalPattern_twoSummandInterval_iff {m n d : ℕ}
    (p : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin d)) :
    let α := pointedPermutation p
    (ClassicalPattern α β ∧ ClassicalPattern β (directSumPermutation α π)) ↔
      FullPrefixFamily α π β ∨ ProperPrefixFamily α π β := by
  dsimp only
  let α := pointedPermutation p
  constructor
  · rintro ⟨hl,hr⟩
    obtain ⟨k,l,h,pL,pR,hβ,hL,hR⟩ := (classicalPattern_iff_splits β α π).mp hr
    have hp : ClassicalPattern α (directSumPermutation pL pR) := by
      rw [← hβ] at hl
      exact (classicalPattern_cast_right h _ _).mp hl
    have hk : k≤ m+1 := classicalPattern_size_le hL
    by_cases he : k=m+1
    · apply Or.inl
      have hLp : ClassicalPattern (castPermutation he pL) α :=
        (classicalPattern_cast_left he _ _).mpr hL
      have hh := (classicalPattern_same_size_iff_eq _ _).mp hLp
      let e := congrArg (·+l) he
      refine ⟨l,e.symm.trans h,pR,?_,hR⟩
      change castPermutation (e.symm.trans h) (directSumPermutation α pR)=β
      rw [← hh, ← castPermutation_directSum_left, castPermutation_trans]
      exact hβ
    · apply Or.inr
      have hpR : ClassicalPattern α pR := by
        have hc := pointedPattern_in_directSum_iff.mp hp
        exact hc.resolve_left fun h' => he (le_antisymm hk (classicalPattern_size_le h'))
      exact ⟨k,l,h,pL,pR,lt_of_le_of_ne hk he,hβ,hL,hpR,hR⟩
  · rintro (⟨l,h,pR,rfl,hR⟩|⟨k,l,h,pL,pR,_,rfl,hL,hlo,hR⟩)
    · refine ⟨(classicalPattern_cast_right h _ _).mpr ?_,(classicalPattern_cast_left h _ _).mpr ?_⟩
      · exact occurrence_in_left (classicalPattern_refl _)
      · exact classicalPattern_directSum (classicalPattern_refl _) hR
    · refine ⟨(classicalPattern_cast_right h _ _).mpr ?_,(classicalPattern_cast_left h _ _).mpr ?_⟩
      · exact occurrence_in_right hlo
      · exact classicalPattern_directSum hL hR

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonPrefixFamilies.lean =====
section
namespace McNamaraSteingrimsson

/-- The largest value sits in the first position (when the permutation is
nonempty). This definition is convenient when the length is not written n+1. -/
def BeginsWithMaximum {d : ℕ} (p : Equiv.Perm (Fin d)) : Prop :=
  ∀ i : Fin d, i.val=0 → (p i).val+1=d

theorem rightFactor_beginsWithMaximum {a b : List Bool} {l : ℕ}
    {p : Equiv.Perm (Fin l)} (ha : 2≤ a.length)
    (hl : ClassicalPattern (pointedPermutation (layerPermutation a)) p)
    (hr : ClassicalPattern p (pointedPermutation (layerPermutation b))) :
    0< l ∧ BeginsWithMaximum p := by
  cases l with
  | zero =>
    have h := classicalPattern_size_le hl
    omega
  | succ l =>
    refine ⟨by omega,?_⟩
    intro i hi
    have h312 : Has312 p := (pointedLayer_contains312 a ha).of_pattern hl
    have h0 := pattern_first_maximum_of_has312 h312 (layerPermutation_avoids312 b) hr
    have hi' : i=0 := Fin.ext hi
    rw [hi',h0]
    rfl

theorem castSum_at_rightMaximum {k l d : ℕ} (e : k+l=d)
    (pL : Equiv.Perm (Fin k)) (pR : Equiv.Perm (Fin l))
    (hpos : 0< l) (hmax : BeginsWithMaximum pR) :
    ∃ t : Fin d, t.val=k ∧ ((castPermutation e (directSumPermutation pL pR)) t).val+1=d := by
  let j : Fin l := ⟨0,hpos⟩
  let t := Fin.cast e (Fin.natAdd k j)
  refine ⟨t,by simp [t,j],?_⟩
  have he := hmax j rfl
  rw [castPermutation_apply]
  have hT : Fin.cast e.symm t=Fin.natAdd k j := by simp [t]
  rw [hT,directSum_natAdd]
  change k+(pR j).val+1=d
  omega

theorem FullPrefixFamily_low_value {m n d : ℕ} {α : Equiv.Perm (Fin (m+1))}
    {π : Equiv.Perm (Fin n)} {β : Equiv.Perm (Fin d)}
    (h : FullPrefixFamily α π β) (i : Fin d) (hi : i.val< m+1) :
    (β i).val< m+1 := by
  obtain ⟨l,e,q,rfl,_⟩ := h
  let j : Fin (m+1) := ⟨i.val,hi⟩
  have hj : Fin.cast e.symm i=Fin.castAdd l j := Fin.ext rfl
  rw [castPermutation_apply,hj,directSum_castAdd]
  exact (α j).isLt

/-- At every strictly positive relative rank, the two actual families of
the smaller two-summand interval are disjoint. -/
theorem twoSummand_families_disjoint {a b : List Bool} {d : ℕ}
    {β : Equiv.Perm (Fin d)} (ha : 2≤ a.length) (hd : Fintype.card (LayerPosition a)+1< d)
    (hF : FullPrefixFamily (pointedPermutation (layerPermutation a))
      (pointedPermutation (layerPermutation b)) β) :
    ¬ProperPrefixFamily (pointedPermutation (layerPermutation a))
      (pointedPermutation (layerPermutation b)) β := by
  rintro ⟨k,l,e,pL,pR,hk,hb,_,hl,hr⟩
  obtain ⟨hpos,hmax⟩ := rightFactor_beginsWithMaximum ha hl hr
  obtain ⟨i,hi,hv⟩ := castSum_at_rightMaximum e pL pR hpos hmax
  rw [hb] at hv
  have hl := FullPrefixFamily_low_value hF i (hi.symm ▸ hk)
  omega

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonCanonicalCuts.lean =====
section
namespace McNamaraSteingrimsson

/-- A numerical sum cut of a standard permutation, including the
two trivial cuts. -/
def CanonicalCut {d : ℕ} (p : Equiv.Perm (Fin d)) (k : ℕ) : Prop :=
  k≤ d ∧ ∀ i : Fin d, i.val< k → (p i).val< k

theorem canonicalCut_first_maximum {d : ℕ} {p : Equiv.Perm (Fin d)}
    (hp : BeginsWithMaximum p) {k : ℕ} (hk : CanonicalCut p k) :
    k=0 ∨ k=d := by
  by_cases hz : k=0
  · exact Or.inl hz
  right
  have h0 : 0< d := (Nat.pos_of_ne_zero hz).trans_le hk.1
  let i : Fin d := ⟨0,h0⟩
  have hc := hk.2 i (Nat.pos_of_ne_zero hz)
  have hm := hp i rfl
  have hd := hk.1
  omega

theorem canonicalCut_directSum_left {m n k : ℕ}
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) (hk : k≤ m) :
    CanonicalCut (directSumPermutation p q) k ↔ CanonicalCut p k := by
  constructor
  · intro h
    refine ⟨hk,fun i hi => ?_⟩
    have hx := h.2 (Fin.castAdd n i) hi
    rwa [directSum_castAdd] at hx
  · intro h
    refine ⟨hk.trans (Nat.le_add_right _ _),?_⟩
    intro i hi
    let j : Fin m := ⟨i.val,hi.trans_le hk⟩
    have hi' : i=Fin.castAdd n j := Fin.ext rfl
    rw [hi',directSum_castAdd]
    exact h.2 j hi

theorem canonicalCut_directSum_right {m n k : ℕ}
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    CanonicalCut (directSumPermutation p q) (m+k) ↔ CanonicalCut q k := by
  constructor
  · intro h
    refine ⟨Nat.le_of_add_le_add_left h.1,fun i hi => ?_⟩
    have he : (Fin.natAdd m i).val < m+k := Nat.add_lt_add_left hi _
    have hx := h.2 (Fin.natAdd m i) he
    rw [directSum_natAdd] at hx
    exact Nat.lt_of_add_lt_add_left hx
  · intro h
    refine ⟨Nat.add_le_add_left h.1 _,?_⟩
    intro i
    refine Fin.addCases (motive := fun j => j.val< m+k →
      (directSumPermutation p q j).val< m+k) ?_ ?_ i
    · intro j _
      rw [directSum_castAdd]
      exact (p j).isLt.trans_le (Nat.le_add_right _ _)
    · intro j hj
      rw [directSum_natAdd]
      change m+(q j).val< m+k
      exact Nat.add_lt_add_left (h.2 j (Nat.lt_of_add_lt_add_left hj)) _

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonBlockEmbeddings.lean =====
section
namespace McNamaraSteingrimsson

abbrev BlockOrder {s : ℕ} (lengths : Fin s→ℕ) :=
  (i : Fin s) → Equiv.Perm (Fin (lengths i))

abbrev BlockPosition {s : ℕ} (lengths : Fin s→ℕ) :=
  Σ i : Fin s, Fin (lengths i)

def blockPositionLT {s : ℕ} {lengths : Fin s→ℕ}
    (p q : BlockPosition lengths) : Prop :=
  p.1 < q.1 ∨ p.1=q.1 ∧ p.2.val < q.2.val

def blockValueLT {s : ℕ} {lengths : Fin s→ℕ} (p : BlockOrder lengths)
    (i j : BlockPosition lengths) : Prop :=
  i.1 < j.1 ∨ i.1=j.1 ∧ (p i.1 i.2).val < (p j.1 j.2).val

structure BlockEmbedding {s t : ℕ} {lengths : Fin s→ℕ} {widths : Fin t→ℕ}
    (p : BlockOrder lengths) (q : BlockOrder widths) where
  map : BlockPosition lengths → BlockPosition widths
  injective : Function.Injective map
  position_iff : ∀ i j, blockPositionLT i j ↔ blockPositionLT (map i) (map j)
  value_iff : ∀ i j, blockValueLT p i j ↔ blockValueLT q (map i) (map j)

def blockFirst {s : ℕ} {lengths : Fin s→ℕ} {i : Fin s} (hn : 0< lengths i) :
    BlockPosition lengths := ⟨i,⟨0,hn⟩⟩

/-- An occurrence cannot straddle two host summands if the original
permutation has its largest value at its first position. -/
theorem blockEmbedding_single_label {s t : ℕ} {lengths : Fin s→ℕ} {widths : Fin t→ℕ}
    {p : BlockOrder lengths} {q : BlockOrder widths} (f : BlockEmbedding p q)
    {i : Fin s} (hn : 0< lengths i) (hm : BeginsWithMaximum (p i))
    (j : Fin (lengths i)) :
    (f.map ⟨i,j⟩).fst=(f.map (blockFirst hn)).fst := by
  let h := blockFirst hn
  by_cases hj : j.val=0
  · have he : j=h.snd := Fin.ext hj
    subst j
    rfl
  · have hpos : blockPositionLT h ⟨i,j⟩ := Or.inr ⟨rfl,Nat.pos_of_ne_zero hj⟩
    have hval : ¬blockValueLT p h ⟨i,j⟩ := by
      rintro (hbad|⟨_,hbad⟩)
      · exact lt_irrefl _ hbad
      · have hmax := hm h.snd rfl
        have hjlt := (p i j).isLt
        change (p i h.snd).val < (p i j).val at hbad
        omega
    rcases (f.position_iff _ _).mp hpos with hlt|⟨hs,_⟩
    · exact (hval ((f.value_iff _ _).mpr (Or.inl hlt))).elim
    · exact hs.symm

def blockEmbedding_anchor {s t : ℕ} {lengths : Fin s→ℕ} {widths : Fin t→ℕ}
    {p : BlockOrder lengths} {q : BlockOrder widths} (f : BlockEmbedding p q)
    {i : Fin s} (hn : 0< lengths i) : Fin t :=
  (f.map (blockFirst hn)).fst

def blockEmbedding_slots {s t : ℕ} {lengths : Fin s→ℕ} {widths : Fin t→ℕ}
    {p : BlockOrder lengths} {q : BlockOrder widths} (f : BlockEmbedding p q)
    {i : Fin s} (hn : 0< lengths i) (hm : BeginsWithMaximum (p i)) :
    Fin (lengths i) → Fin (widths (blockEmbedding_anchor f hn)) :=
  fun j => ⟨(f.map ⟨i,j⟩).snd.val,by
    have he := blockEmbedding_single_label f hn hm j
    change (f.map ⟨i,j⟩).fst=blockEmbedding_anchor f hn at he
    rw [← he]
    exact (f.map ⟨i,j⟩).snd.isLt⟩

theorem blockEmbedding_slots_mono {s t : ℕ} {lengths : Fin s→ℕ} {widths : Fin t→ℕ}
    {p : BlockOrder lengths} {q : BlockOrder widths} (f : BlockEmbedding p q)
    {i : Fin s} (hn : 0< lengths i) (hm : BeginsWithMaximum (p i)) :
    StrictMono (blockEmbedding_slots f hn hm) := by
  intro j k hjk
  have hpos : blockPositionLT (⟨i,j⟩ : BlockPosition lengths) ⟨i,k⟩ :=
    Or.inr ⟨rfl,hjk⟩
  rcases (f.position_iff _ _).mp hpos with h|⟨_,h⟩
  · rw [blockEmbedding_single_label f hn hm j,blockEmbedding_single_label f hn hm k] at h
    exact (lt_irrefl _ h).elim
  · exact h

theorem blockEmbedding_size_le {s t : ℕ} {lengths : Fin s→ℕ} {widths : Fin t→ℕ}
    {p : BlockOrder lengths} {q : BlockOrder widths} (f : BlockEmbedding p q)
    {i : Fin s} (hn : 0< lengths i) (hm : BeginsWithMaximum (p i)) :
    lengths i≤ widths (blockEmbedding_anchor f hn) := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective _ (blockEmbedding_slots_mono f hn hm).injective

/-- A selected maximum-sized summand fills its assigned host block. -/
theorem blockEmbedding_slots_surj_of_eq {s t : ℕ} {lengths : Fin s→ℕ} {widths : Fin t→ℕ}
    {p : BlockOrder lengths} {q : BlockOrder widths} (f : BlockEmbedding p q)
    {i : Fin s} (hn : 0< lengths i) (hm : BeginsWithMaximum (p i))
    (he : lengths i=widths (blockEmbedding_anchor f hn)) :
    Function.Surjective (blockEmbedding_slots f hn hm) := by
  let e := Fin.castOrderIso he.symm
  have hi : Function.Injective (fun j => e (blockEmbedding_slots f hn hm j)) :=
    e.injective.comp (blockEmbedding_slots_mono f hn hm).injective
  intro y
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi (e y)
  exact ⟨j,e.injective hj⟩

theorem blockPosition_ext {s : ℕ} {lengths : Fin s→ℕ}
    {p q : BlockPosition lengths} (hi : p.fst=q.fst) (hj : p.snd.val=q.snd.val) :
    p=q := by
  rcases p with ⟨a,p⟩
  rcases q with ⟨b,q⟩
  change a=b at hi
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext hj)

theorem blockEmbedding_anchor_mono {s t : ℕ} {lengths : Fin s→ℕ} {widths : Fin t→ℕ}
    {p : BlockOrder lengths} {q : BlockOrder widths} (f : BlockEmbedding p q)
    {i j : Fin s} (hi : 0< lengths i) (hj : 0< lengths j) (hij : i < j) :
    blockEmbedding_anchor f hi≤ blockEmbedding_anchor f hj := by
  have h : blockPositionLT (blockFirst hi) (blockFirst hj) := Or.inl hij
  exact ((f.position_iff _ _).mp h).elim le_of_lt (fun h => le_of_eq h.1)

theorem blockEmbedding_anchor_ne_of_full {s t : ℕ} {lengths : Fin s→ℕ} {widths : Fin t→ℕ}
    {p : BlockOrder lengths} {q : BlockOrder widths} (f : BlockEmbedding p q)
    {i j : Fin s} (hi : 0< lengths i) (hj : 0< lengths j)
    (hm : BeginsWithMaximum (p i))
    (he : lengths i=widths (blockEmbedding_anchor f hi)) (hij : i≠j) :
    blockEmbedding_anchor f hi≠blockEmbedding_anchor f hj := by
  intro h
  let y := f.map (blockFirst hj)
  let v : Fin (widths (blockEmbedding_anchor f hi)) :=
    ⟨y.snd.val,by rw [h]; exact y.snd.isLt⟩
  obtain ⟨z,hz⟩ := blockEmbedding_slots_surj_of_eq f hi hm he v
  have hfst : (f.map ⟨i,z⟩).fst=y.fst := (blockEmbedding_single_label f hi hm z).trans h
  have hsnd : (f.map ⟨i,z⟩).snd.val=y.snd.val :=
    congrArg (fun x : Fin (widths (blockEmbedding_anchor f hi)) => x.val) hz
  have hmap := f.injective (blockPosition_ext hfst hsnd)
  exact hij (congrArg Sigma.fst hmap)

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonBlockNormalize.lean =====
section
namespace McNamaraSteingrimsson

private theorem lex_code_forward {B i j a b : ℕ} (ha : a< B) (h : i< j) :
    B*i+a< B*j+b := by
  calc
    B*i+a < B*i+B := Nat.add_lt_add_left ha _
    _ = B*(i+1) := (Nat.mul_succ ..).symm
    _ ≤ B*j := Nat.mul_le_mul_left B (Nat.succ_le_of_lt h)
    _ ≤ B*j+b := Nat.le_add_right ..

theorem lex_code_lt_iff {B i j a b : ℕ} (ha : a< B) (hb : b< B) :
    B*i+a < B*j+b ↔ i< j ∨ i=j ∧ a< b := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact iff_of_true (lex_code_forward ha h) (Or.inl h)
  · simp only [lt_irrefl,false_or,true_and,Nat.add_lt_add_iff_left]
  · exact iff_of_false (not_lt_of_ge (lex_code_forward hb h).le)
      (fun H => H.elim (lt_asymm h) (fun e => h.ne e.1.symm))

def blockPositionCode {n : ℕ} {lengths : Fin n→ℕ} (B : ℕ)
    (p : BlockPosition lengths) : ℕ :=
  B*p.fst.val+p.snd.val

def blockValueCode {n : ℕ} {lengths : Fin n→ℕ} (B : ℕ) (f : BlockOrder lengths)
    (p : BlockPosition lengths) : ℕ :=
  B*p.fst.val+(f p.fst p.snd).val

theorem blockPositionCode_lt {n B : ℕ} {lengths : Fin n→ℕ} (hB : ∀ i,lengths i≤ B)
    (p q : BlockPosition lengths) :
    blockPositionCode B p < blockPositionCode B q ↔ blockPositionLT p q := by
  unfold blockPositionCode blockPositionLT
  simpa only [Fin.lt_def,Fin.ext_iff] using
    lex_code_lt_iff (p.snd.isLt.trans_le (hB p.fst)) (q.snd.isLt.trans_le (hB q.fst))

theorem blockValueCode_lt {n B : ℕ} {lengths : Fin n→ℕ} (hB : ∀ i,lengths i≤ B)
    (f : BlockOrder lengths) (p q : BlockPosition lengths) :
    blockValueCode B f p < blockValueCode B f q ↔ blockValueLT f p q := by
  unfold blockValueCode blockValueLT
  simpa only [Fin.lt_def,Fin.ext_iff] using
    lex_code_lt_iff ((f p.fst p.snd).isLt.trans_le (hB p.fst))
      ((f q.fst q.snd).isLt.trans_le (hB q.fst))

theorem blockPositionCode_inj {n B : ℕ} {lengths : Fin n→ℕ} (hB : ∀ i,lengths i≤ B) :
    Function.Injective (blockPositionCode (lengths := lengths) B) := by
  intro p q h
  have hpos : ¬blockPositionLT p q := fun hp => h.not_lt ((blockPositionCode_lt hB _ _).mpr hp)
  have hneg : ¬blockPositionLT q p := fun hq => h.symm.not_lt ((blockPositionCode_lt hB _ _).mpr hq)
  have he : p.fst=q.fst := le_antisymm (le_of_not_gt (fun h => hneg (Or.inl h)))
    (le_of_not_gt (fun h => hpos (Or.inl h)))
  apply blockPosition_ext he
  exact le_antisymm (le_of_not_gt (fun h => hneg (Or.inr ⟨he.symm,h⟩)))
      (le_of_not_gt (fun h => hpos (Or.inr ⟨he,h⟩)))

theorem blockValueCode_inj {n B : ℕ} {lengths : Fin n→ℕ} (hB : ∀ i,lengths i≤ B)
    (f : BlockOrder lengths) : Function.Injective (blockValueCode B f) := by
  intro p q h
  have hpos : ¬blockValueLT f p q := fun hp => h.not_lt ((blockValueCode_lt hB f _ _).mpr hp)
  have hneg : ¬blockValueLT f q p := fun hq => h.symm.not_lt ((blockValueCode_lt hB f _ _).mpr hq)
  have he : p.fst=q.fst := le_antisymm (le_of_not_gt (fun h => hneg (Or.inl h)))
    (le_of_not_gt (fun h => hpos (Or.inl h)))
  have hv : (f p.fst p.snd).val=(f q.fst q.snd).val :=
    le_antisymm (le_of_not_gt (fun h => hneg (Or.inr ⟨he.symm,h⟩)))
      (le_of_not_gt (fun h => hpos (Or.inr ⟨he,h⟩)))
  rcases p with ⟨i,p⟩
  rcases q with ⟨j,q⟩
  change i=j at he
  subst j
  exact congrArg (Sigma.mk i) ((f i).injective (Fin.ext hv))

/-- The literal standard permutation for the ordered direct sum. -/
noncomputable def blockPermutation {n B : ℕ} {lengths : Fin n→ℕ} (hB : ∀ i,lengths i≤ B)
    (f : BlockOrder lengths) : Equiv.Perm (Fin (Fintype.card (BlockPosition lengths))) :=
  (codeRank (blockPositionCode B) (blockPositionCode_inj hB)).symm.trans
    (codeRank (blockValueCode B f) (blockValueCode_inj hB f))

theorem card_blockPosition {n : ℕ} (lengths : Fin n→ℕ) :
    Fintype.card (BlockPosition lengths)=∑ i,lengths i := by
  rw [Fintype.card_sigma]
  simp

/-- Standardization preserves classical containment exactly; the block
embedding is constructed from, and recovers, a literal position injection. -/
theorem blockPermutation_pattern_iff {s t B C : ℕ} {lengths : Fin s→ℕ} {widths : Fin t→ℕ}
    (hB : ∀ i,lengths i≤ B) (hC : ∀ i,widths i≤ C)
    (p : BlockOrder lengths) (q : BlockOrder widths) :
    ClassicalPattern (blockPermutation hB p) (blockPermutation hC q) ↔
      Nonempty (BlockEmbedding p q) := by
  let ps := codeRank (blockPositionCode B) (blockPositionCode_inj hB)
  let pt := codeRank (blockPositionCode C) (blockPositionCode_inj hC)
  let vs := codeRank (blockValueCode B p) (blockValueCode_inj hB p)
  let vt := codeRank (blockValueCode C q) (blockValueCode_inj hC q)
  have hps (i j : BlockPosition lengths) : ps i < ps j ↔ blockPositionLT i j :=
    (codeRank_lt_iff _ _ _ _).trans (blockPositionCode_lt hB _ _)
  have hpt (i j : BlockPosition widths) : pt i < pt j ↔ blockPositionLT i j :=
    (codeRank_lt_iff _ _ _ _).trans (blockPositionCode_lt hC _ _)
  have hvs (i j : BlockPosition lengths) : vs i < vs j ↔ blockValueLT p i j :=
    (codeRank_lt_iff _ _ _ _).trans (blockValueCode_lt hB p _ _)
  have hvt (i j : BlockPosition widths) : vt i < vt j ↔ blockValueLT q i j :=
    (codeRank_lt_iff _ _ _ _).trans (blockValueCode_lt hC q _ _)
  constructor
  · rintro ⟨g,hg,horder⟩
    let f : BlockPosition lengths → BlockPosition widths := fun i => pt.symm (g (ps i))
    refine ⟨⟨f,pt.symm.injective.comp (hg.injective.comp ps.injective),?_,?_⟩⟩
    · intro i j
      rw [← hps,← hpt]
      simpa [f] using (hg.lt_iff_lt (a := ps i) (b := ps j)).symm
    · intro i j
      have he := horder (ps i) (ps j)
      change vs (ps.symm (ps i)) < vs (ps.symm (ps j)) ↔ vt (f i) < vt (f j) at he
      simp only [Equiv.symm_apply_apply] at he
      exact (hvs _ _).symm.trans (he.trans (hvt _ _))
  · rintro ⟨e⟩
    let g := fun i => pt (e.map (ps.symm i))
    refine ⟨g,?_,?_⟩
    · intro i j hij
      have h := (hps (ps.symm i) (ps.symm j)).mp (by simpa using hij)
      exact (hpt _ _).mpr ((e.position_iff _ _).mp h)
    · intro i j
      change vs (ps.symm i) < vs (ps.symm j) ↔ vt (pt.symm (g i)) < vt (pt.symm (g j))
      simp only [g,Equiv.symm_apply_apply]
      exact (hvs _ _).trans ((e.value_iff _ _).trans (hvt _ _).symm)

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonBlockOffsets.lean =====
section
namespace McNamaraSteingrimsson

def blockOffset {s : ℕ} (w : Fin s→ℕ) (i : Fin s) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i),w j

theorem blockOffset_add_le_next {s : ℕ} (w : Fin s→ℕ) {i j : Fin s} (h : i< j) :
    blockOffset w i + w i ≤ blockOffset w j := by
  let S : Finset (Fin s) := Finset.univ.filter (· < i)
  let T : Finset (Fin s) := Finset.univ.filter (· < j)
  have hi : i∉S := by simp [S]
  have hz : insert i S ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · simpa [T] using h
    · have hxi : x < i := by simpa [S] using hx
      simpa [T] using hxi.trans h
  have he := Finset.sum_le_sum_of_subset_of_nonneg hz (fun k _ _ => Nat.zero_le (w k))
  rw [Finset.sum_insert hi,Nat.add_comm] at he
  exact he

theorem blockOffset_add_le_total {s : ℕ} (w : Fin s→ℕ) (i : Fin s) :
    blockOffset w i + w i ≤ ∑ j,w j := by
  let S : Finset (Fin s) := Finset.univ.filter (· < i)
  have hi : i∉S := by simp [S]
  have he := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert i S))
    (fun k _ _ => Nat.zero_le (w k))
  rw [Finset.sum_insert hi,Nat.add_comm] at he
  exact he

def blockOffsetCode {s : ℕ} {w : Fin s→ℕ} (x : BlockPosition w) :
    Fin (Fintype.card (BlockPosition w)) :=
  ⟨blockOffset w x.fst+x.snd.val,by
    rw [card_blockPosition]
    exact (Nat.add_lt_add_left x.snd.isLt _).trans_le (blockOffset_add_le_total w _)⟩

theorem blockOffsetCode_lt {s : ℕ} {w : Fin s→ℕ} (x y : BlockPosition w) :
    blockOffsetCode x< blockOffsetCode y ↔ blockPositionLT x y := by
  rcases lt_trichotomy x.fst y.fst with h|he|h
  · refine iff_of_true ?_ (Or.inl h)
    change blockOffset w x.fst+x.snd.val < blockOffset w y.fst+y.snd.val
    exact (Nat.add_lt_add_left x.snd.isLt _).trans_le
      ((blockOffset_add_le_next w h).trans (Nat.le_add_right ..))
  · change blockOffset w x.fst+x.snd.val < blockOffset w y.fst+y.snd.val ↔ _
    rw [congrArg (blockOffset w) he,Nat.add_lt_add_iff_left]
    exact ⟨fun h => Or.inr ⟨he,h⟩,fun H => H.elim (fun hz => (he.not_lt hz).elim) And.right⟩
  · refine iff_of_false ?_ (fun H => H.elim (lt_asymm h) (fun z => h.ne z.1.symm))
    apply lt_asymm
    change blockOffset w y.fst+y.snd.val < blockOffset w x.fst+x.snd.val
    exact (Nat.add_lt_add_left y.snd.isLt _).trans_le
      ((blockOffset_add_le_next w h).trans (Nat.le_add_right ..))

theorem blockOffsetCode_injective {s : ℕ} {w : Fin s→ℕ} :
    Function.Injective (@blockOffsetCode s w) := by
  intro x y h
  have hxy : ¬blockPositionLT x y := fun H => h.not_lt ((blockOffsetCode_lt _ _).mpr H)
  have hyx : ¬blockPositionLT y x := fun H => h.symm.not_lt ((blockOffsetCode_lt _ _).mpr H)
  have he : x.fst=y.fst := le_antisymm (le_of_not_gt fun h => hyx (Or.inl h))
    (le_of_not_gt fun h => hxy (Or.inl h))
  apply blockPosition_ext he
  exact le_antisymm (le_of_not_gt fun h => hyx (Or.inr ⟨he.symm,h⟩))
    (le_of_not_gt fun h => hxy (Or.inr ⟨he,h⟩))

/-- The normalizing position rank is exactly the sum of earlier widths
plus the local slot, even when some widths vanish. -/
theorem positionRank_eq_blockOffsetCode {s B : ℕ} {w : Fin s→ℕ} (hB : ∀ i,w i≤ B) :
    (codeRank (blockPositionCode B) (blockPositionCode_inj hB) :
      BlockPosition w → Fin (Fintype.card (BlockPosition w)))=blockOffsetCode := by
  let e := codeRank (blockPositionCode B) (blockPositionCode_inj hB)
  have hl (i j : BlockPosition w) : e i< e j ↔ blockPositionLT i j :=
    (codeRank_lt_iff _ _ _ _).trans (blockPositionCode_lt hB _ _)
  have hm : StrictMono (blockOffsetCode ∘ e.symm) := by
    intro i j hij
    apply (blockOffsetCode_lt _ _).mpr
    apply (hl _ _).mp
    simpa only [Equiv.apply_symm_apply] using hij
  funext i
  have he := congrFun hm.eq_id (e i)
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,id_eq] using he.symm

theorem blockPermutation_at_offset {s B : ℕ} {w : Fin s→ℕ} (hB : ∀ i,w i≤ B)
    (p : BlockOrder w) (x : BlockPosition w) :
    blockPermutation hB p (blockOffsetCode x)=blockOffsetCode ⟨x.fst,p x.fst x.snd⟩ := by
  let e := codeRank (blockValueCode B p) (blockValueCode_inj hB p)
  let b (x : BlockPosition w) : BlockPosition w := ⟨x.fst,p x.fst x.snd⟩
  have hm : StrictMono ((blockOffsetCode ∘ b) ∘ e.symm) := by
    intro i j hij
    apply (blockOffsetCode_lt _ _).mpr
    have H : e (e.symm i)< e (e.symm j) := by simpa only [Equiv.apply_symm_apply] using hij
    exact (blockValueCode_lt hB p _ _).mp ((codeRank_lt_iff _ _ _ _).mp H)
  have he := congrFun hm.eq_id (e x)
  have hv : e x=blockOffsetCode (b x) := by
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,id_eq] using he.symm
  have hpos := congrFun (positionRank_eq_blockOffsetCode hB) x
  rw [← hpos]
  change e ((codeRank (blockPositionCode B) (blockPositionCode_inj hB)).symm
    ((codeRank (blockPositionCode B) (blockPositionCode_inj hB)) x)) = _
  rwa [Equiv.symm_apply_apply]

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonBlockCuts.lean =====
section
namespace McNamaraSteingrimsson

theorem blockOffset_mono {s : ℕ} (w : Fin s→ℕ) : Monotone (blockOffset w) := by
  intro i j h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · exact (Nat.le_add_right _ _).trans (blockOffset_add_le_next w h)

theorem blockOffsetCode_surjective {s B : ℕ} {w : Fin s→ℕ} (hB : ∀ i,w i≤ B) :
    Function.Surjective (@blockOffsetCode s w) := by
  rw [← positionRank_eq_blockOffsetCode hB]
  exact (codeRank (blockPositionCode B) (blockPositionCode_inj hB)).surjective

theorem canonicalCut_blockOffset {s B : ℕ} {w : Fin s→ℕ} (hB : ∀ i,w i≤ B)
    (p : BlockOrder w) (i : Fin s) :
    CanonicalCut (blockPermutation hB p) (blockOffset w i) := by
  refine ⟨?_,?_⟩
  · rw [card_blockPosition]
    exact (Nat.le_add_right _ _).trans (blockOffset_add_le_total w i)
  · intro j hj
    obtain ⟨x,rfl⟩ := blockOffsetCode_surjective hB j
    have hx : x.fst < i := by
      by_contra! H
      exact (not_lt_of_ge
        ((blockOffset_mono w H).trans (Nat.le_add_right _ _))) hj
    rw [blockPermutation_at_offset]
    exact (Nat.add_lt_add_left (p x.fst x.snd).isLt _).trans_le (blockOffset_add_le_next w hx)

theorem canonicalCut_blockEnd {s B : ℕ} {w : Fin s→ℕ} (hB : ∀ i,w i≤ B)
    (p : BlockOrder w) (i : Fin s) :
    CanonicalCut (blockPermutation hB p) (blockOffset w i+w i) := by
  refine ⟨?_,?_⟩
  · rw [card_blockPosition]
    exact blockOffset_add_le_total w i
  · intro j hj
    obtain ⟨x,rfl⟩ := blockOffsetCode_surjective hB j
    have hx : x.fst ≤ i := by
      by_contra! H
      exact (not_lt_of_ge
        ((blockOffset_add_le_next w H).trans (Nat.le_add_right _ _))) hj
    rw [blockPermutation_at_offset]
    rcases hx.eq_or_lt with he|hl
    · change blockOffset w x.fst+(p x.fst x.snd).val < blockOffset w i+w i
      have hh := Nat.add_lt_add_left (p x.fst x.snd).isLt (blockOffset w x.fst)
      simpa only [he] using hh
    · exact ((Nat.add_lt_add_left (p x.fst x.snd).isLt _).trans_le
        (blockOffset_add_le_next w hl)).trans_le (Nat.le_add_right _ _)

theorem not_canonicalCut_inside_firstMax_block {s B : ℕ} {w : Fin s→ℕ} (hB : ∀ i,w i≤ B)
    (p : BlockOrder w) {i : Fin s} (hi : BeginsWithMaximum (p i))
    {k : ℕ} (hstart : blockOffset w i < k) (hend : k < blockOffset w i+w i) :
    ¬CanonicalCut (blockPermutation hB p) k := by
  intro hcut
  have hw : 0< w i := by omega
  let x : BlockPosition w := ⟨i,⟨0,hw⟩⟩
  have hx : (blockOffsetCode x).val< k := by
    change blockOffset w i+0< k
    simpa only [Nat.add_zero] using hstart
  have h := hcut.2 (blockOffsetCode x) hx
  rw [blockPermutation_at_offset] at h
  have he := hi x.snd rfl
  change blockOffset w i+(p i x.snd).val< k at h
  omega

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonCanonicalComponents.lean =====
section
namespace McNamaraSteingrimsson

/-- Canonical components are the nonempty intervals bounded by
consecutive sum cuts of the actual permutation. -/
def CanonicalComponent {d : ℕ} (p : Equiv.Perm (Fin d)) (a b : ℕ) : Prop :=
  CanonicalCut p a ∧ CanonicalCut p b ∧ a< b ∧
    ∀ k : ℕ, a< k → k< b → ¬CanonicalCut p k

theorem canonicalComponent_full_firstMax_block {s B : ℕ} {w : Fin s→ℕ}
    (hB : ∀ i,w i≤ B) (p : BlockOrder w) (i : Fin s) (hw : 0< w i)
    (hp : BeginsWithMaximum (p i)) :
    CanonicalComponent (blockPermutation hB p) (blockOffset w i) (blockOffset w i+w i) :=
  ⟨canonicalCut_blockOffset hB p i,canonicalCut_blockEnd hB p i,
    Nat.lt_add_of_pos_right hw,fun _ h1 h2 => not_canonicalCut_inside_firstMax_block hB p hp h1 h2⟩

/-- A full-length canonical component in a block product of uniformly
bounded width must coincide with a full-width host block. In particular,
no proper fragment of a shorter exceptional block can confuse the
record of the full long summands. -/
theorem canonicalComponent_width_max {s B : ℕ} {w : Fin s→ℕ}
    (hB : ∀ i,w i≤ B) (p : BlockOrder w) {a : ℕ}
    (h : CanonicalComponent (blockPermutation hB p) a (a+B)) :
    ∃ i : Fin s, w i=B ∧ blockOffset w i=a := by
  have hbound := h.2.1.1
  have hlt := h.2.2.1
  have ha : a< Fintype.card (BlockPosition w) := hlt.trans_le hbound
  obtain ⟨x,hx⟩ := blockOffsetCode_surjective hB ⟨a,ha⟩
  have he : blockOffset w x.fst+x.snd.val=a := congrArg Fin.val hx
  have hstart : blockOffset w x.fst≤ a := by omega
  have hend : a< blockOffset w x.fst+w x.fst := by
    have hn := x.snd.isLt
    omega
  have hreach : a+B≤ blockOffset w x.fst+w x.fst := by
    by_contra! H
    exact h.2.2.2 _ hend H (canonicalCut_blockEnd hB p x.fst)
  refine ⟨x.fst,?_,?_⟩
  · have Hw := hB x.fst
    omega
  · have Hw := hB x.fst
    omega

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonFirstOmission.lean =====
section
namespace McNamaraSteingrimsson

@[simp] theorem blockOffset_head {s : ℕ} (w : Fin (s+1)→ℕ) : blockOffset w 0=0 := by
  simp [blockOffset]

theorem blockOffset_first_tail {s : ℕ} (w : Fin (s+2)→ℕ) :
    blockOffset w (0 : Fin (s+1)).succ=w 0 := by
  unfold blockOffset
  have h : (Finset.univ.filter (· < (0 : Fin (s+1)).succ) : Finset (Fin (s+2))) = {0} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    rw [Fin.lt_def,Fin.val_succ,Fin.val_zero]
    constructor
    · intro h
      apply Fin.ext
      change j.val=0
      omega
    · rintro rfl
      exact Nat.zero_lt_one
  rw [h,Finset.sum_singleton]

/-- Given a positive interior rank, retaining both variable initial
fibers cannot produce a full long canonical component at the usual
start of the first long block. This separates first-omission elements
from every later-omission family. -/
theorem first_omission_no_component_at_short_width {n A K r : ℕ}
    {w : Fin (n+2)→ℕ} (hB : ∀ i,w i≤ K) (p : BlockOrder w)
    (hAK : A< K) (hr : 0< r) (hK : r< K)
    (hhead : w 0≤ A) (hwidth : w 0+w (0 : Fin (n+1)).succ=A+r) :
    ¬CanonicalComponent (blockPermutation hB p) A (A+K) := by
  intro h
  obtain ⟨i,hi,hstart⟩ := canonicalComponent_width_max hB p h
  let first : Fin (n+2) := (0 : Fin (n+1)).succ
  by_cases h0 : i=0
  · rw [h0] at hi
    omega
  by_cases h1 : i=first
  · rw [h1] at hi hstart
    change blockOffset w (0 : Fin (n+1)).succ=A at hstart
    rw [blockOffset_first_tail] at hstart
    change w (0 : Fin (n+1)).succ=K at hi
    omega
  have hlt : first < i := by
    change 1 < i.val
    have hne : i.val≠0 := fun e => h0 (Fin.ext e)
    have hne' : i.val≠1 := fun e => h1 (Fin.ext e)
    omega
  have hn := blockOffset_add_le_next w hlt
  change blockOffset w (0 : Fin (n+1)).succ+w (0 : Fin (n+1)).succ ≤ _ at hn
  rw [blockOffset_first_tail, hwidth,hstart] at hn
  omega

theorem later_omission_component_at_short_width {n A K : ℕ} {w : Fin (n+2)→ℕ}
    (hB : ∀ i,w i≤ K) (p : BlockOrder w) (hK : 0< K)
    (hhead : w 0=A) (hfirst : w (0 : Fin (n+1)).succ=K)
    (hp : BeginsWithMaximum (p (0 : Fin (n+1)).succ)) :
    CanonicalComponent (blockPermutation hB p) A (A+K) := by
  have h := canonicalComponent_full_firstMax_block hB p (0 : Fin (n+1)).succ
    (hfirst.symm ▸ hK) hp
  rwa [blockOffset_first_tail,hhead,hfirst] at h

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonLaterOffsets.lean =====
section
namespace McNamaraSteingrimsson

theorem blockOffset_tail_eq {s : ℕ} (w : Fin (s+1)→ℕ) (i : Fin s) :
    blockOffset w i.succ=w 0+∑ j ∈ Finset.Iio i,w j.succ := by
  have h : (Finset.univ.filter (· < i) : Finset (Fin s))=Finset.Iio i := by
    ext j
    simp
  unfold blockOffset
  rw [Finset.sum_filter,Fin.sum_univ_succ,if_pos (Fin.succ_pos i)]
  simp only [Fin.succ_lt_succ_iff]
  rw [← Finset.sum_filter,h]

/-- A long block before the exceptional slot starts on the original
arithmetic grid. A block after the exceptional slot has shift equal
to the exceptional width. -/
theorem blockOffset_one_exception {n K : ℕ} (w : Fin (n+2)→ℕ) (miss j : Fin (n+1))
    (hw : ∀ k : Fin (n+1), k≠miss → w k.succ=K) :
    blockOffset w j.succ=w 0+
      (if miss< j then (j.val-1)*K+w miss.succ else j.val*K) := by
  rw [blockOffset_tail_eq]
  congr 1
  by_cases h : miss< j
  · rw [if_pos h]
    have hm : miss∈Finset.Iio j := Finset.mem_Iio.mpr h
    have hs := Finset.sum_erase_add (s := Finset.Iio j) (fun k => w k.succ) hm
    rw [← hs]
    congr 1
    calc
      _ = ∑ _k ∈ (Finset.Iio j).erase miss,K := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hw k (Finset.mem_erase.mp hk).1
      _ = _ := by simp [Finset.card_erase_of_mem hm,Fin.card_Iio]
  · rw [if_neg h]
    calc
      _ = ∑ _k ∈ Finset.Iio j,K := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hw k (fun he => h (he ▸ Finset.mem_Iio.mp hk))
      _ = _ := by simp [Fin.card_Iio]

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonLaterOmission.lean =====
section
namespace McNamaraSteingrimsson

theorem canonicalComponent_cast_iff {m d : ℕ} (e : m=d)
    (p : Equiv.Perm (Fin m)) (a b : ℕ) :
    CanonicalComponent (castPermutation e p) a b ↔ CanonicalComponent p a b := by
  subst d
  rfl

/-- The missing grid-aligned long component is recognizable in the
permutation itself at an interior rank. -/
theorem exceptional_aligned_slot_absent {n A K r : ℕ} {w : Fin (n+2)→ℕ}
    (hB : ∀ i,w i≤ K) (p : BlockOrder w) (miss : Fin (n+1))
    (hAK : A< K) (hr : 0< r) (hrK : r< K) (hhead : w 0=A)
    (he : w miss.succ=r) (hw : ∀ j : Fin (n+1), j≠miss → w j.succ=K) :
    ¬CanonicalComponent (blockPermutation hB p) (A+miss.val*K) (A+miss.val*K+K) := by
  intro h
  obtain ⟨i,hi,hstart⟩ := canonicalComponent_width_max hB p h
  refine Fin.cases (motive := fun i => w i=K → blockOffset w i=A+miss.val*K → False)
    ?_ (fun j => ?_) i hi hstart
  · intro H _
    omega
  · intro hj hp
    rw [blockOffset_one_exception w miss j hw,hhead] at hp
    rcases lt_trichotomy j miss with hlt|rfl|hgt
    · rw [if_neg (not_lt_of_ge hlt.le)] at hp
      have hK := Nat.zero_lt_of_lt hAK
      have hlt' : j.val*K< miss.val*K := Nat.mul_lt_mul_of_pos_right hlt hK
      omega
    · omega
    · rw [if_pos hgt,he] at hp
      have hle : miss.val≤ j.val-1 := by
        have ht : miss.val < j.val := hgt
        omega
      have hm := Nat.mul_le_mul_right K hle
      omega

theorem earlier_aligned_slot_present {n A K : ℕ} {w : Fin (n+2)→ℕ}
    (hB : ∀ i,w i≤ K) (p : BlockOrder w) (miss j : Fin (n+1)) (hj : j< miss)
    (hK : 0< K) (hhead : w 0=A) (hw : ∀ k : Fin (n+1), k≠miss → w k.succ=K)
    (hp : BeginsWithMaximum (p j.succ)) :
    CanonicalComponent (blockPermutation hB p) (A+j.val*K) (A+j.val*K+K) := by
  have hEq := hw j hj.ne
  have h := canonicalComponent_full_firstMax_block hB p j.succ (hEq.symm ▸ hK) hp
  rwa [blockOffset_one_exception w miss j hw,if_neg (not_lt_of_ge hj.le),hhead,hEq] at h

/-- If both exceptional slots are later than the first and both give
the same literal middle permutation, the exceptional indices coincide. -/
theorem later_omission_indices_unique {n A K r d : ℕ}
    {w v : Fin (n+2)→ℕ}
    (hB : ∀ i,w i≤ K) (hC : ∀ i,v i≤ K) (p : BlockOrder w) (q : BlockOrder v)
    (dW : Fintype.card (BlockPosition w)=d) (dV : Fintype.card (BlockPosition v)=d)
    (a b : Fin (n+1)) (hAK : A< K) (hr : 0< r) (hrK : r< K)
    (hW : w 0=A) (hV : v 0=A) (ha : w a.succ=r) (hb : v b.succ=r)
    (wa : ∀ j : Fin (n+1), j≠a → w j.succ=K)
    (vb : ∀ j : Fin (n+1), j≠b → v j.succ=K)
    (hp : ∀ j : Fin (n+1), j≠a → BeginsWithMaximum (p j.succ))
    (hq : ∀ j : Fin (n+1), j≠b → BeginsWithMaximum (q j.succ))
    (he : castPermutation dW (blockPermutation hB p)=castPermutation dV (blockPermutation hC q)) :
    a=b := by
  have hK := Nat.zero_lt_of_lt hAK
  rcases lt_trichotomy a b with hab|heq|hba
  · exfalso
    apply exceptional_aligned_slot_absent hB p a hAK hr hrK hW ha wa
    apply (canonicalComponent_cast_iff dW _ _ _).mp
    rw [he]
    exact (canonicalComponent_cast_iff dV _ _ _).mpr
      (earlier_aligned_slot_present hC q b a hab hK hV vb (hq a hab.ne))
  · exact heq
  · exfalso
    apply exceptional_aligned_slot_absent hC q b hAK hr hrK hV hb vb
    apply (canonicalComponent_cast_iff dV _ _ _).mp
    rw [← he]
    exact (canonicalComponent_cast_iff dW _ _ _).mpr
      (earlier_aligned_slot_present hB p a b hba hK hW wa (hp b hba.ne))

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonBlockUncons.lean =====
section
namespace McNamaraSteingrimsson

theorem head_tail_block_card {s : ℕ} (w : Fin (s+1)→ℕ) :
    Fintype.card (BlockPosition w)=w 0+Fintype.card (BlockPosition (fun i : Fin s => w i.succ)) := by
  rw [card_blockPosition,card_blockPosition,Fin.sum_univ_succ]

theorem blockOffset_succ_eq_head_add_tail {s : ℕ} (w : Fin (s+1)→ℕ) (i : Fin s) :
    blockOffset w i.succ = w 0 + blockOffset (fun i : Fin s => w i.succ) i := by
  have h : (Finset.univ.filter (· < i) : Finset (Fin s))=Finset.Iio i := by
    ext j
    simp
  rw [blockOffset_tail_eq,blockOffset,h]

/-- Peeling off a block in the normalized block product is exactly
the ordinary binary direct sum on rank-standardized permutations. -/
theorem blockPermutation_uncons {s B : ℕ} {w : Fin (s+1)→ℕ}
    (hB : ∀ i,w i≤ B) (p : BlockOrder w) :
    castPermutation (head_tail_block_card w) (blockPermutation hB p) =
      directSumPermutation (p 0)
        (blockPermutation (fun i : Fin s => hB i.succ) (fun i : Fin s => p i.succ)) := by
  let e := head_tail_block_card w
  let N := Fintype.card (BlockPosition (fun i : Fin s => w i.succ))
  let G := blockPermutation (fun i : Fin s => hB i.succ) (fun i : Fin s => p i.succ)
  apply Equiv.ext
  intro z
  obtain ⟨x,hx⟩ := blockOffsetCode_surjective hB (Fin.cast e.symm z)
  have hz : z=Fin.cast e (blockOffsetCode x) := by
    rw [hx,Fin.cast_cast]
    rfl
  obtain ⟨i,x⟩ := x
  change (castPermutation e (blockPermutation hB p)) z=directSumPermutation (p 0) G z
  rw [hz,castPermutation_apply,Fin.cast_cast]
  change Fin.cast e (blockPermutation hB p (blockOffsetCode ⟨i,x⟩)) = _
  rw [blockPermutation_at_offset]
  let claim (i : Fin (s+1)) (x : Fin (w i)) :=
    Fin.cast e (blockOffsetCode ⟨i,p i x⟩) =
      directSumPermutation (p 0) G (Fin.cast e (blockOffsetCode ⟨i,x⟩))
  change claim i x
  refine Fin.cases (motive := fun i => ∀ x,claim i x) ?_ (fun i => ?_) i x
  · intro x
    have H (y : Fin (w 0)) :
        Fin.cast e (blockOffsetCode ⟨(0 : Fin (s+1)),y⟩)=Fin.castAdd N y := by
      apply Fin.ext
      change blockOffset w 0+y.val=y.val
      simp
    change Fin.cast e (blockOffsetCode ⟨0,p 0 x⟩) =
      directSumPermutation (p 0) G (Fin.cast e (blockOffsetCode ⟨0,x⟩))
    rw [H,H,directSum_castAdd]
  · intro x
    let tail := fun i : Fin s => w i.succ
    have H (y : Fin (w i.succ)) :
        Fin.cast e (blockOffsetCode ⟨i.succ,y⟩)=
          Fin.natAdd (w 0) (blockOffsetCode (w := tail) ⟨i,y⟩) := by
      apply Fin.ext
      change blockOffset w i.succ+y.val=w 0+(blockOffset tail i+y.val)
      rw [blockOffset_succ_eq_head_add_tail,Nat.add_assoc]
    change Fin.cast e (blockOffsetCode ⟨i.succ,p i.succ x⟩) =
      directSumPermutation (p 0) G (Fin.cast e (blockOffsetCode ⟨i.succ,x⟩))
    rw [H,H,directSum_natAdd]
    change _ = Fin.natAdd (w 0) (blockPermutation _ _ (blockOffsetCode (w := tail) ⟨i,x⟩))
    rw [blockPermutation_at_offset]

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonOmittedBlock.lean =====
section
namespace McNamaraSteingrimsson

/-- The long copies in a sum-indecomposable source must occupy different
long host blocks. One more host copy means there is exactly one omission. -/
theorem repeatedBlocks_one_omission {n K : ℕ} {lengths : Fin (n+1)→ℕ}
    {widths : Fin (n+2)→ℕ} {p : BlockOrder lengths} {q : BlockOrder widths}
    (f : BlockEmbedding p q) (hK : 0< K) (hhead : widths 0< K)
    (hsize : ∀ i : Fin n,lengths i.succ=K)
    (hhost : ∀ j : Fin (n+1),widths j.succ=K)
    (hmax : ∀ i : Fin n,BeginsWithMaximum (p i.succ)) :
    ∃ (g : Fin n→Fin (n+1)) (miss : Fin (n+1)), StrictMono g ∧
      (∀ j : Fin (n+1), j≠miss ↔ ∃ i : Fin n,g i=j) ∧
      ∀ i : Fin n, ∃ hp : 0< lengths i.succ,
        blockEmbedding_anchor f hp=(g i).succ ∧
          Function.Surjective (blockEmbedding_slots f hp (hmax i)) := by
  classical
  let hp (i : Fin n) : 0< lengths i.succ := (hsize i).symm ▸ hK
  let a (i : Fin n) : Fin (n+2) := blockEmbedding_anchor f (hp i)
  have hne (i : Fin n) : a i≠0 := by
    intro he
    have h := blockEmbedding_size_le f (hp i) (hmax i)
    change lengths i.succ≤ widths (a i) at h
    rw [hsize,he] at h
    exact (not_le_of_gt hhead) h
  let g (i : Fin n) : Fin (n+1) := (a i).pred (hne i)
  have hg (i : Fin n) : (g i).succ=a i := Fin.succ_pred _ _
  have heq (i : Fin n) : lengths i.succ=widths (a i) := by
    rw [← hg i,hsize,hhost]
  have hfull (i : Fin n) : Function.Surjective (blockEmbedding_slots f (hp i) (hmax i)) :=
    blockEmbedding_slots_surj_of_eq f (hp i) (hmax i) (heq i)
  have hmono : StrictMono g := by
    intro i j hij
    have hle := blockEmbedding_anchor_mono f (hp i) (hp j) (Fin.succ_lt_succ_iff.mpr hij)
    have hne' := blockEmbedding_anchor_ne_of_full f (hp i) (hp j) (hmax i) (heq i)
      (fun e => hij.ne (Fin.succ_injective _ e))
    apply Fin.succ_lt_succ_iff.mp
    rw [hg i,hg j]
    exact lt_of_le_of_ne hle hne'
  let used : Finset (Fin (n+1)) := Finset.univ.image g
  have hused : used.card=n := by
    simp [used,Finset.card_image_of_injective,hmono.injective]
  have hc : usedᶜ.card=1 := by
    rw [Finset.card_compl,Fintype.card_fin,hused]
    omega
  obtain ⟨miss,hm⟩ := Finset.card_eq_one.mp hc
  refine ⟨g,miss,hmono,?_,?_⟩
  · intro j
    have h : j∉used ↔ j=miss := by
      rw [← Finset.mem_compl,hm,Finset.mem_singleton]
    have hm' : j∈used ↔ ∃ i,g i=j := by simp [used]
    rw [← hm']
    simpa only [not_not] using (not_congr h.symm)
  · intro i
    exact ⟨hp i,(hg i).symm,hfull i⟩

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonRepeatedPatternShape.lean =====
section
namespace McNamaraSteingrimsson

def repeatedWidths (n A K : ℕ) : Fin (n+1)→ℕ :=
  Fin.cases A (fun _ => K)

@[simp] theorem repeatedWidths_head (n A K : ℕ) : repeatedWidths n A K 0=A := rfl
@[simp] theorem repeatedWidths_tail (n A K : ℕ) (i : Fin n) :
    repeatedWidths n A K i.succ=K := rfl

def repeatedOrders {n A K : ℕ} (a : Equiv.Perm (Fin A)) (p : Equiv.Perm (Fin K)) :
    BlockOrder (repeatedWidths n A K) :=
  fun i => Fin.cases (motive := fun i => Equiv.Perm (Fin (repeatedWidths n A K i)))
    a (fun _ => p) i

@[simp] theorem repeatedOrders_tail {n A K : ℕ} (a : Equiv.Perm (Fin A))
    (p : Equiv.Perm (Fin K)) (i : Fin n) :
    repeatedOrders a p i.succ=p := rfl

theorem repeatedWidths_le {n A K : ℕ} (h : A≤ K) : ∀ i,repeatedWidths n A K i≤ K := by
  intro i
  refine Fin.cases (motive := fun i => repeatedWidths n A K i≤ K) ?_ (fun j => ?_) i
  · exact h
  · exact le_rfl

theorem cardinal_repeatedBlocks (n A K : ℕ) :
    Fintype.card (BlockPosition (repeatedWidths n A K))=A+n*K := by
  rw [card_blockPosition,Fin.sum_univ_succ]
  simp

/-- The literal order-normalized direct sum of the short initial summand
and the specified number of copies of the long summand. -/
noncomputable def repeatedPattern (n : ℕ) {A K : ℕ} (a : Equiv.Perm (Fin A))
    (p : Equiv.Perm (Fin K)) (h : A≤ K) :
    Equiv.Perm (Fin (Fintype.card (BlockPosition (repeatedWidths n A K)))) :=
  blockPermutation (repeatedWidths_le h) (repeatedOrders a p)

theorem pointed_beginsWithMaximum {n : ℕ} (p : Equiv.Perm (Fin n)) :
    BeginsWithMaximum (pointedPermutation p) := by
  intro i hi
  have he : i=0 := Fin.ext hi
  subst i
  rw [pointed_zero]
  rfl

/-- An occurrence of the literal repeated source pattern uses exactly
all but one long host block, and uses every slot of each selected copy. -/
theorem repeatedPattern_exactly_one_omitted {n A K : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)} (hAK : A < K)
    (hm : BeginsWithMaximum p)
    (h : ClassicalPattern (repeatedPattern n a p hAK.le)
      (repeatedPattern (n+1) a p hAK.le)) :
    ∃ (f : BlockEmbedding (repeatedOrders (n := n) a p) (repeatedOrders (n := n+1) a p))
      (g : Fin n→Fin (n+1)) (miss : Fin (n+1)), StrictMono g ∧
      (∀ j : Fin (n+1), j≠miss ↔ ∃ i : Fin n,g i=j) ∧
      ∀ i : Fin n, ∃ (hp : 0 < repeatedWidths n A K i.succ),
        blockEmbedding_anchor f hp=(g i).succ ∧
          Function.Surjective (blockEmbedding_slots f hp (by simpa using hm)) := by
  obtain ⟨f⟩ := (blockPermutation_pattern_iff _ _ _ _).mp h
  have hK : 0< K := Nat.zero_le _ |>.trans_lt hAK
  have hhead : repeatedWidths (n+1) A K 0< K := hAK
  have tail (i : Fin n) : repeatedWidths n A K i.succ=K := rfl
  have host (i : Fin (n+1)) : repeatedWidths (n+1) A K i.succ=K := rfl
  have hmax (i : Fin n) : BeginsWithMaximum (repeatedOrders (n := n) a p i.succ) := hm
  obtain ⟨g,miss,hmono,hmissing,hfill⟩ := repeatedBlocks_one_omission f hK hhead tail host hmax
  exact ⟨f,g,miss,hmono,hmissing,hfill⟩

def piCaseWord : List Bool := List.replicate 33 true

theorem pi_weight : layerWeight piCaseWord=66 := by decide

theorem written_repeated_endpoint_sizes :
    Fintype.card (BlockPosition (repeatedWidths 1627
      (Fintype.card (LayerPosition alphaCaseWord)+1)
      (Fintype.card (LayerPosition piCaseWord)+1))) = 109051 ∧
    Fintype.card (BlockPosition (repeatedWidths 1628
      (Fintype.card (LayerPosition alphaCaseWord)+1)
      (Fintype.card (LayerPosition piCaseWord)+1))) = 109118 := by
  rw [cardinal_repeatedBlocks,cardinal_repeatedBlocks,card_layerPosition,card_layerPosition,
    alpha_weight,pi_weight]
  decide

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonBlockAssembly.lean =====
section
namespace McNamaraSteingrimsson

/-- Ordered block injection and ordinary containment in each selected
block give containment of the actual direct sums. -/
theorem classicalPattern_of_block_matches {s t B C : ℕ}
    {w : Fin s→ℕ} {v : Fin t→ℕ} (hB : ∀ i,w i≤ B) (hC : ∀ j,v j≤ C)
    (p : BlockOrder w) (q : BlockOrder v)
    (g : Fin s→Fin t) (hg : StrictMono g)
    (h : ∀ i,ClassicalPattern (p i) (q (g i))) :
    ClassicalPattern (blockPermutation hB p) (blockPermutation hC q) := by
  classical
  choose f hf ho using h
  let e (x : BlockPosition w) : BlockPosition v := ⟨g x.fst,f x.fst x.snd⟩
  have hI : Function.Injective e := by
    intro x y H
    rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    have hJ : i=j := hg.injective (congrArg Sigma.fst H)
    subst j
    have hF := congrArg (fun z : BlockPosition v => z.snd.val) H
    change (f i x).val=(f i y).val at hF
    exact congrArg (Sigma.mk i) ((hf i).injective (Fin.ext hF))
  apply (blockPermutation_pattern_iff hB hC p q).mpr
  refine ⟨⟨e,hI,?_,?_⟩⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact iff_of_true (Or.inl hij) (Or.inl (hg hij))
    · change i < i ∨ i=i ∧ x.val< y.val ↔
        g i < g i ∨ g i=g i ∧ (f i x).val<(f i y).val
      simp only [lt_irrefl,false_or,true_and]
      exact (hf i).lt_iff_lt.symm
    · exact iff_of_false
        (fun H => H.elim (lt_asymm hji) (fun H => hji.ne H.1.symm))
        (fun H => H.elim (lt_asymm (hg hji)) (fun H => (hg hji).ne H.1.symm))
  · rintro ⟨i,x⟩ ⟨j,y⟩
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact iff_of_true (Or.inl hij) (Or.inl (hg hij))
    · change i < i ∨ i=i ∧ (p i x).val<(p i y).val ↔
        g i < g i ∨ g i=g i ∧ (q (g i) (f i x)).val<(q (g i) (f i y)).val
      simp only [lt_irrefl,false_or,true_and]
      exact ho i x y
    · exact iff_of_false
        (fun H => H.elim (lt_asymm hji) (fun H => hji.ne H.1.symm))
        (fun H => H.elim (lt_asymm (hg hji)) (fun H => (hg hji).ne H.1.symm))

/-- The permutation itself recovers every local ordering once the
sizes and order of the factors are fixed. -/
theorem blockPermutation_orders_injective {s B C : ℕ} {w : Fin s→ℕ}
    (hB : ∀ i,w i≤ B) (hC : ∀ i,w i≤ C) {p q : BlockOrder w}
    (h : blockPermutation hB p=blockPermutation hC q) : p=q := by
  funext i
  apply Equiv.ext
  intro x
  have h₁ := congrArg (fun q : Equiv.Perm (Fin (Fintype.card (BlockPosition w))) =>
    q (blockOffsetCode ⟨i,x⟩)) h
  simp only [blockPermutation_at_offset] at h₁
  have h₂ := blockOffsetCode_injective h₁
  exact Fin.ext (congrArg (fun z : BlockPosition w => z.snd.val) h₂)

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonShortBlockPlacement.lean =====
section
namespace McNamaraSteingrimsson

/-- If a long slot other than the first is omitted, the short initial
source summand must fill the short initial host summand. If the short
summand instead lands in a long host, that host is the omitted first copy. -/
theorem shortBlock_placement_of_long_images {n A K : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)}
    (f : BlockEmbedding (repeatedOrders (n := n) a p) (repeatedOrders (n := n+1) a p))
    (hA : 0< A) (hK : 0< K) (ha : BeginsWithMaximum a) (hp : BeginsWithMaximum p)
    (g : Fin n→Fin (n+1)) (miss : Fin (n+1))
    (hmiss : ∀ j : Fin (n+1), j≠miss ↔ ∃ i : Fin n,g i=j)
    (hmap : ∀ i : Fin n, blockEmbedding_anchor f (i := i.succ) hK=(g i).succ) :
    let α := blockEmbedding_anchor f (i := 0) hA
    (α=0 ∧ Function.Surjective (blockEmbedding_slots f (i := 0) hA ha)) ∨
      (miss=0 ∧ α=(0 : Fin (n+1)).succ) := by
  dsimp only
  let α := blockEmbedding_anchor f (i := 0) hA
  by_cases ha0 : α=0
  · left
    refine ⟨ha0,blockEmbedding_slots_surj_of_eq _ _ _ ?_⟩
    change A=repeatedWidths (n+1) A K α
    rw [ha0,repeatedWidths_head]
  · right
    let j := α.pred ha0
    have hj : j.succ=α := Fin.succ_pred _ _
    have hnot (i : Fin n) : g i≠j := by
      intro he
      have hwidth : repeatedWidths n A K i.succ =
          repeatedWidths (n+1) A K (blockEmbedding_anchor f (i := i.succ) hK) := by
        rw [hmap i,repeatedWidths_tail,repeatedWidths_tail]
      have hn := blockEmbedding_anchor_ne_of_full f (i := i.succ) (j := 0) hK hA hp hwidth
        (Fin.succ_ne_zero i)
      exact hn ((hmap i).trans ((congrArg Fin.succ he).trans hj))
    have hm : j=miss := by
      by_contra! h
      obtain ⟨i,hi⟩ := (hmiss j).mp h
      exact hnot i hi
    have hm0 : miss=0 := by
      by_contra! h
      have h0 : (0 : Fin (n+1))≠miss := Ne.symm h
      obtain ⟨i,hi⟩ := (hmiss (0 : Fin (n+1))).mp h0
      have ha_le := blockEmbedding_anchor_mono f (i := 0) (j := i.succ) hA hK
        (Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero i))
      change α≤ blockEmbedding_anchor f (i := i.succ) hK at ha_le
      rw [hmap i, hi, ← hj,hm,Fin.succ_le_succ_iff] at ha_le
      exact h (Fin.le_zero_iff.mp ha_le)
    refine ⟨hm0,?_⟩
    exact hj.symm.trans (congrArg Fin.succ (hm.trans hm0))

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonMiddleBlockCoverage.lean =====
section
namespace McNamaraSteingrimsson

/-- In a two-stage literal embedding, every fully used block of the
composite lies in the actual middle occurrence, not just a separate copy. -/
theorem repeatedMiddle_covers_all_but_one {n A K d : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)} (hAK : A< K)
    (hA : 0< A) (ha : BeginsWithMaximum a) (hp : BeginsWithMaximum p)
    {b : Equiv.Perm (Fin d)}
    (hs : ClassicalPattern (repeatedPattern n a p hAK.le) b)
    (ht : ClassicalPattern b (repeatedPattern (n+1) a p hAK.le)) :
    ∃ (miss : Fin (n+1)) (selected : Fin d → BlockPosition (repeatedWidths (n+1) A K)),
      (∀ i j, i< j ↔ blockPositionLT (selected i) (selected j)) ∧
      (∀ i j, b i< b j ↔ blockValueLT (repeatedOrders a p) (selected i) (selected j)) ∧
      (∀ j : Fin (n+1), j≠miss → ∀ x : Fin K, ∃ i, selected i=⟨j.succ,x⟩) ∧
      (miss≠0 → ∀ x : Fin A, ∃ i, selected i=⟨0,x⟩) := by
  obtain ⟨s,hsmono,hso⟩ := hs
  obtain ⟨t,htmono,hto⟩ := ht
  let sw := repeatedWidths n A K
  let tw := repeatedWidths (n+1) A K
  let so := repeatedOrders (n := n) a p
  let hoOrd := repeatedOrders (n := n+1) a p
  let hS := repeatedWidths_le (n := n) hAK.le
  let hT := repeatedWidths_le (n := n+1) hAK.le
  let ps := codeRank (blockPositionCode K) (blockPositionCode_inj hS)
  let pt := codeRank (blockPositionCode K) (blockPositionCode_inj hT)
  let vs := codeRank (blockValueCode K so) (blockValueCode_inj hS so)
  let vt := codeRank (blockValueCode K hoOrd) (blockValueCode_inj hT hoOrd)
  let selected : Fin d → BlockPosition tw := fun i => pt.symm (t i)
  have keyPos (i j : Fin d) : i< j ↔ blockPositionLT (selected i) (selected j) := by
    have eq (i : Fin d) : pt (selected i)=t i := Equiv.apply_symm_apply _ _
    have h := (codeRank_lt_iff (blockPositionCode K) (blockPositionCode_inj hT)
      (selected i) (selected j)).trans (blockPositionCode_lt hT _ _)
    change pt (selected i)< pt (selected j) ↔ _ at h
    rw [eq,eq] at h
    exact (htmono.lt_iff_lt).symm.trans h
  have keyVal (i j : Fin d) : b i< b j ↔ blockValueLT hoOrd (selected i) (selected j) := by
    have h := hto i j
    change b i< b j ↔ vt (selected i)< vt (selected j) at h
    exact h.trans ((codeRank_lt_iff _ _ _ _).trans (blockValueCode_lt hT _ _ _))
  have hspos (x y : BlockPosition sw) : ps x< ps y ↔ blockPositionLT x y :=
    (codeRank_lt_iff _ _ _ _).trans (blockPositionCode_lt hS _ _)
  have hsval (x y : BlockPosition sw) : vs x< vs y ↔ blockValueLT so x y :=
    (codeRank_lt_iff _ _ _ _).trans (blockValueCode_lt hS _ _ _)
  let f : BlockEmbedding so hoOrd := ⟨fun x => selected (s (ps x)),
    (pt.symm.injective.comp htmono.injective).comp (hsmono.injective.comp ps.injective), ?_, ?_⟩
  case refine_1 =>
    intro x y
    exact (hspos _ _).symm.trans (hsmono.lt_iff_lt.symm.trans (keyPos _ _))
  case refine_2 =>
    intro x y
    have h := hso (ps x) (ps y)
    change vs (ps.symm (ps x))< vs (ps.symm (ps y)) ↔ _ at h
    simp only [Equiv.symm_apply_apply] at h
    exact (hsval _ _).symm.trans (h.trans (keyVal _ _))
  have hK : 0< K := hA.trans hAK
  have he (i : Fin n) : BeginsWithMaximum (so i.succ) := hp
  obtain ⟨g,miss,_,hmiss,hfill₀⟩ := repeatedBlocks_one_omission f hK hAK
    (fun _ => rfl) (fun _ => rfl) he
  have hfill (i : Fin n) := (hfill₀ i).choose_spec
  have hmap (i : Fin n) : blockEmbedding_anchor f (i := i.succ) hK=(g i).succ := (hfill i).1
  obtain hshort := shortBlock_placement_of_long_images f hA hK ha hp g miss hmiss hmap
  refine ⟨miss,selected,keyPos,keyVal,?_,?_⟩
  · intro j hj x
    obtain ⟨i,hi⟩ := (hmiss j).mp hj
    subst j
    let y : Fin (tw (blockEmbedding_anchor f (i := i.succ) hK)) := Fin.cast ((hmap i).symm ▸ rfl) x
    obtain ⟨z,hz⟩ := (hfill i).2 y
    refine ⟨s (ps ⟨i.succ,z⟩),?_⟩
    change f.map ⟨i.succ,z⟩=⟨(g i).succ,x⟩
    have hf : (f.map ⟨i.succ,z⟩).fst=(g i).succ := by
      calc
        _ = blockEmbedding_anchor f (i := i.succ) hK :=
          blockEmbedding_single_label f (i := i.succ) hK hp z
        _ = _ := hmap i
    refine blockPosition_ext hf ?_
    change ((f.map ⟨i.succ,z⟩).snd).val=x.val
    simpa [blockEmbedding_slots,y] using congrArg Fin.val hz
  · intro hm x
    obtain ⟨hz0,hsurj⟩ := hshort.resolve_right (fun h => hm h.1)
    let y : Fin (tw (blockEmbedding_anchor f (i := 0) hA)) := Fin.cast (hz0.symm ▸ rfl) x
    obtain ⟨z,hz⟩ := hsurj y
    refine ⟨s (ps ⟨0,z⟩),?_⟩
    change f.map ⟨0,z⟩=⟨0,x⟩
    have hf : (f.map ⟨0,z⟩).fst=0 := by
      calc
        _ = blockEmbedding_anchor f (i := 0) hA :=
          blockEmbedding_single_label f (i := 0) hA ha z
        _ = _ := hz0
    refine blockPosition_ext hf ?_
    change ((f.map ⟨0,z⟩).snd).val=x.val
    simpa [blockEmbedding_slots,y] using congrArg Fin.val hz

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonBlockFibers.lean =====
section
namespace McNamaraSteingrimsson

abbrev PositionFiber {s d : ℕ} {w : Fin s→ℕ}
    (selected : Fin d → BlockPosition w) (j : Fin s) :=
  {i : Fin d // (selected i).fst=j}

/-- Each selected slot of a host block appears once. The fiber is the
actual set of positions in the middle occurrence, not an embedding count. -/
theorem selectedFiber_card_eq_of_full {s d : ℕ} {w : Fin s→ℕ}
    (selected : Fin d → BlockPosition w) (hi : Function.Injective selected)
    (j : Fin s) (hj : ∀ x : Fin (w j), ∃ i, selected i=⟨j,x⟩) :
    Fintype.card (PositionFiber selected j)=w j := by
  let f (x : PositionFiber selected j) : Fin (w j) :=
    ⟨(selected x.val).snd.val,by exact (selected x.val).snd.isLt.trans_le (le_of_eq (congrArg w x.property))⟩
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply hi
    exact blockPosition_ext (x.property.trans y.property.symm) (congrArg Fin.val he)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨i,he⟩ := hj x
    have hlabel : (selected i).fst=j := congrArg Sigma.fst he
    refine ⟨⟨i,hlabel⟩,Fin.ext ?_⟩
    change (selected i).snd.val=x.val
    exact congrArg (fun z : BlockPosition w => z.snd.val) he
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)).trans (Fintype.card_fin _)

theorem selectedFiber_card_le {s d : ℕ} {w : Fin s→ℕ}
    (selected : Fin d → BlockPosition w) (hi : Function.Injective selected) (j : Fin s) :
    Fintype.card (PositionFiber selected j)≤ w j := by
  let f (x : PositionFiber selected j) : Fin (w j) :=
    ⟨(selected x.val).snd.val,by exact (selected x.val).snd.isLt.trans_le (le_of_eq (congrArg w x.property))⟩
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply hi
    exact blockPosition_ext (x.property.trans y.property.symm) (congrArg Fin.val he)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- The fiber standardization takes the relative values at the actual
middle positions assigned to one host block. -/
noncomputable def selectedFiberPattern {s d : ℕ} {w : Fin s→ℕ}
    (b : Equiv.Perm (Fin d)) (selected : Fin d → BlockPosition w) (j : Fin s) :
    Equiv.Perm (Fin (Fintype.card (PositionFiber selected j))) :=
  (codeRank (fun x : PositionFiber selected j => x.val.val)
    (Fin.val_injective.comp Subtype.val_injective)).symm.trans
  (codeRank (fun x : PositionFiber selected j => (b x.val).val)
    (Fin.val_injective.comp (b.injective.comp Subtype.val_injective)))

theorem selectedFiberPattern_contains {s d : ℕ} {w : Fin s→ℕ}
    {b : Equiv.Perm (Fin d)} {host : BlockOrder w}
    (selected : Fin d → BlockPosition w)
    (hpos : ∀ i j, i< j ↔ blockPositionLT (selected i) (selected j))
    (hval : ∀ i j, b i< b j ↔ blockValueLT host (selected i) (selected j))
    (j : Fin s) : ClassicalPattern (selectedFiberPattern b selected j) (host j) := by
  let pos := codeRank (fun x : PositionFiber selected j => x.val.val)
    (Fin.val_injective.comp Subtype.val_injective)
  let val := codeRank (fun x : PositionFiber selected j => (b x.val).val)
    (Fin.val_injective.comp (b.injective.comp Subtype.val_injective))
  let toSlot (x : PositionFiber selected j) : Fin (w j) :=
    ⟨(selected x.val).snd.val,by exact (selected x.val).snd.isLt.trans_le (le_of_eq (congrArg w x.property))⟩
  refine ⟨fun i => toSlot (pos.symm i),?_,?_⟩
  · intro i k hik
    let x := pos.symm i
    let y := pos.symm k
    have hp : pos x< pos y := by simpa [x,y] using hik
    have hp' : x.val< y.val := (codeRank_lt_iff _ _ x y).mp hp
    rcases (hpos _ _).mp hp' with h|⟨_,h⟩
    · rw [x.property,y.property] at h
      exact (lt_irrefl _ h).elim
    · exact h
  · intro i k
    let x := pos.symm i
    let y := pos.symm k
    change val x< val y ↔ host j (toSlot x)< host j (toSlot y)
    have hv : val x< val y ↔ b x.val< b y.val := codeRank_lt_iff _ _ _ _
    rw [hv,hval]
    have hx : selected x.val=⟨j,toSlot x⟩ := blockPosition_ext x.property rfl
    have hy : selected y.val=⟨j,toSlot y⟩ := blockPosition_ext y.property rfl
    rw [hx,hy]
    simp only [blockValueLT,lt_irrefl,false_or,true_and]
    rfl

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonFiberProduct.lean =====
section
namespace McNamaraSteingrimsson

noncomputable def fiberPositionRanks {s d : ℕ} {w : Fin s→ℕ}
    (selected : Fin d → BlockPosition w) (j : Fin s) :
    PositionFiber selected j ≃ Fin (Fintype.card (PositionFiber selected j)) :=
  codeRank (fun x => x.val.val) (Fin.val_injective.comp Subtype.val_injective)

noncomputable def fiberValueRanks {s d : ℕ} {w : Fin s→ℕ}
    (b : Equiv.Perm (Fin d)) (selected : Fin d → BlockPosition w) (j : Fin s) :
    PositionFiber selected j ≃ Fin (Fintype.card (PositionFiber selected j)) :=
  codeRank (fun x => (b x.val).val)
    (Fin.val_injective.comp (b.injective.comp Subtype.val_injective))

noncomputable def fiberBlockEquiv {s d : ℕ} {w : Fin s→ℕ}
    (selected : Fin d → BlockPosition w) :
    BlockPosition (fun j => Fintype.card (PositionFiber selected j)) ≃ Fin d :=
  (Equiv.sigmaCongrRight (fun j => (fiberPositionRanks selected j).symm)).trans
    (Equiv.sigmaFiberEquiv (fun i => (selected i).fst))

theorem fiberBlockEquiv_label {s d : ℕ} {w : Fin s→ℕ} (selected : Fin d → BlockPosition w)
    (i : BlockPosition (fun j => Fintype.card (PositionFiber selected j))) :
    (selected (fiberBlockEquiv selected i)).fst=i.fst :=
  ((fiberPositionRanks selected i.fst).symm i.snd).property

theorem fiber_block_card {s d : ℕ} {w : Fin s→ℕ} (selected : Fin d → BlockPosition w) :
    Fintype.card (BlockPosition (fun j => Fintype.card (PositionFiber selected j)))=d :=
  (Fintype.card_congr (fiberBlockEquiv selected)).trans (Fintype.card_fin _)

theorem fiberBlockEquiv_position {s d : ℕ} {w : Fin s→ℕ}
    (selected : Fin d → BlockPosition w)
    (hpos : ∀ i j, i< j ↔ blockPositionLT (selected i) (selected j))
    (x y : BlockPosition (fun j => Fintype.card (PositionFiber selected j))) :
    blockPositionLT x y ↔ fiberBlockEquiv selected x< fiberBlockEquiv selected y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rcases lt_trichotomy i j with hl|rfl|hr
  · exact iff_of_true (Or.inl hl) ((hpos _ _).mpr (Or.inl
      ((fiberBlockEquiv_label selected ⟨i,x⟩).trans_lt
        (hl.trans_eq (fiberBlockEquiv_label selected ⟨j,y⟩).symm))))
  · change i < i ∨ i = i ∧ x.val< y.val ↔ _
    simp only [lt_irrefl,false_or,true_and]
    have h := codeRank_lt_iff (fun x : PositionFiber selected i => x.val.val)
      (Fin.val_injective.comp Subtype.val_injective)
      ((fiberPositionRanks selected i).symm x) ((fiberPositionRanks selected i).symm y)
    change fiberPositionRanks selected i ((fiberPositionRanks selected i).symm x) <
      fiberPositionRanks selected i ((fiberPositionRanks selected i).symm y) ↔ _ at h
    change x < y ↔ ((fiberPositionRanks selected i).symm x).val.val <
      ((fiberPositionRanks selected i).symm y).val.val
    simpa only [Equiv.apply_symm_apply] using h
  · have h := (hpos _ _).mpr (Or.inl
      ((fiberBlockEquiv_label selected ⟨j,y⟩).trans_lt
        (hr.trans_eq (fiberBlockEquiv_label selected ⟨i,x⟩).symm)))
    exact iff_of_false (fun H => H.elim (lt_asymm hr) (fun z => hr.ne z.1.symm))
      (lt_asymm h)

theorem fiberBlockEquiv_value {s d : ℕ} {w : Fin s→ℕ}
    {b : Equiv.Perm (Fin d)} {host : BlockOrder w}
    (selected : Fin d → BlockPosition w)
    (hval : ∀ i j, b i< b j ↔ blockValueLT host (selected i) (selected j))
    (x y : BlockPosition (fun j => Fintype.card (PositionFiber selected j))) :
    blockValueLT (selectedFiberPattern b selected) x y ↔
      b (fiberBlockEquiv selected x)< b (fiberBlockEquiv selected y) := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rcases lt_trichotomy i j with hl|rfl|hr
  · exact iff_of_true (Or.inl hl) ((hval _ _).mpr (Or.inl
      ((fiberBlockEquiv_label selected ⟨i,x⟩).trans_lt
        (hl.trans_eq (fiberBlockEquiv_label selected ⟨j,y⟩).symm))))
  · change i < i ∨ i = i ∧ (selectedFiberPattern b selected i x).val <
      (selectedFiberPattern b selected i y).val ↔ _
    simp only [lt_irrefl,false_or,true_and]
    exact codeRank_lt_iff (fun x : PositionFiber selected i => (b x.val).val)
      (Fin.val_injective.comp (b.injective.comp Subtype.val_injective))
      ((fiberPositionRanks selected i).symm x) ((fiberPositionRanks selected i).symm y)
  · have h := (hval _ _).mpr (Or.inl
      ((fiberBlockEquiv_label selected ⟨j,y⟩).trans_lt
        (hr.trans_eq (fiberBlockEquiv_label selected ⟨i,x⟩).symm)))
    exact iff_of_false (fun H => H.elim (lt_asymm hr) (fun z => hr.ne z.1.symm))
      (lt_asymm h)

/-- The whole middle permutation is precisely the ordered direct sum
of the standardizations of its selected host-block fibers. -/
theorem middle_eq_fiber_blockPermutation {s d : ℕ} {w : Fin s→ℕ}
    {b : Equiv.Perm (Fin d)} {host : BlockOrder w}
    (selected : Fin d → BlockPosition w)
    (hpos : ∀ i j, i< j ↔ blockPositionLT (selected i) (selected j))
    (hval : ∀ i j, b i< b j ↔ blockValueLT host (selected i) (selected j)) :
    castPermutation (fiber_block_card selected)
      (blockPermutation (fun _ => (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin d)) (selectedFiberPattern b selected))=b := by
  let widths := fun j => Fintype.card (PositionFiber selected j)
  let hB : ∀ i,widths i≤ d := fun _ => (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  let p := selectedFiberPattern b selected
  have H : ClassicalPattern (blockPermutation hB p) b := by
    let pos := codeRank (blockPositionCode d) (blockPositionCode_inj hB)
    let val := codeRank (blockValueCode d p) (blockValueCode_inj hB p)
    refine ⟨fun i => fiberBlockEquiv selected (pos.symm i),?_,?_⟩
    · intro i j hij
      apply (fiberBlockEquiv_position selected hpos _ _).mp
      apply (blockPositionCode_lt hB _ _).mp
      apply (codeRank_lt_iff _ _ _ _).mp
      change pos (pos.symm i) < pos (pos.symm j)
      simpa only [Equiv.apply_symm_apply] using hij
    · intro i j
      change val (pos.symm i)< val (pos.symm j) ↔ _
      exact (codeRank_lt_iff _ _ _ _).trans ((blockValueCode_lt hB p _ _).trans
        (fiberBlockEquiv_value selected hval _ _))
  exact (classicalPattern_same_size_iff_eq _ _).mp
    ((classicalPattern_cast_left (fiber_block_card selected) _ _).mpr H)

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonRepeatedActualFactors.lean =====
section
namespace McNamaraSteingrimsson

set_option maxHeartbeats 1000000 in
/-- Every intermediate permutation has a literal direct-sum
factorization. All long factors but the omitted one equal the long
endpoint. If the omission is later than the first, the initial
factor equals the short endpoint. The two possible non-full factors
are genuine patterns of their respective host blocks. -/
theorem repeatedMiddle_actual_factors {n A K d : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)} (hAK : A< K)
    (hA : 0< A) (ha : BeginsWithMaximum a) (hp : BeginsWithMaximum p)
    {b : Equiv.Perm (Fin d)}
    (hs : ClassicalPattern (repeatedPattern n a p hAK.le) b)
    (ht : ClassicalPattern b (repeatedPattern (n+1) a p hAK.le)) :
    ∃ (miss : Fin (n+1)) (w : Fin (n+2)→ℕ) (q : BlockOrder w)
      (hcard : Fintype.card (BlockPosition w)=d) (hB : ∀ j,w j≤ K),
      castPermutation hcard (blockPermutation hB q)=b ∧
      (∀ j, ClassicalPattern (q j) (repeatedOrders a p j)) ∧
      (∀ j : Fin (n+1), j≠miss → ∃ h : w j.succ=K, castPermutation h (q j.succ)=p) ∧
      (miss≠0 → ∃ h : w 0=A, castPermutation h (q 0)=a) := by
  obtain ⟨miss,selected,hpos,hval,hfull,hhead⟩ :=
    repeatedMiddle_covers_all_but_one hAK hA ha hp hs ht
  have hi : Function.Injective selected := by
    intro i j h
    rcases lt_trichotomy i j with hlt|he|hlt
    · have H := (hpos _ _).mp hlt
      rw [h] at H
      exact (H.elim (lt_irrefl _) (fun hk => lt_irrefl _ hk.2)).elim
    · exact he
    · have H := (hpos _ _).mp hlt
      rw [h] at H
      exact (H.elim (lt_irrefl _) (fun hk => lt_irrefl _ hk.2)).elim
  let w := fun j => Fintype.card (PositionFiber selected j)
  let q := selectedFiberPattern b selected
  have hB (j : Fin (n+2)) : w j≤ K :=
    (selectedFiber_card_le selected hi j).trans (repeatedWidths_le hAK.le j)
  have hcontains (j : Fin (n+2)) : ClassicalPattern (q j) (repeatedOrders a p j) :=
    selectedFiberPattern_contains selected hpos hval j
  have hcard := fiber_block_card selected
  refine ⟨miss,w,q,hcard,hB,?_,hcontains,?_,?_⟩
  · have he := middle_eq_fiber_blockPermutation selected hpos hval
    let hD : ∀ j,w j≤ d := fun _ => (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin d)
    have hc : ClassicalPattern (blockPermutation hB q) (blockPermutation hD q) :=
      (blockPermutation_pattern_iff hB hD q q).mpr
        ⟨⟨id,fun _ _ e => e,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩
    have hEq : blockPermutation hB q=blockPermutation hD q :=
      (classicalPattern_same_size_iff_eq _ _).mp hc
    exact (congrArg (castPermutation hcard) hEq).trans he
  · intro j hj
    have hw : w j.succ=K := selectedFiber_card_eq_of_full selected hi j.succ (hfull j hj)
    refine ⟨hw,(classicalPattern_same_size_iff_eq _ _).mp ?_⟩
    exact (classicalPattern_cast_left hw _ _).mpr (hcontains j.succ)
  · intro hm
    have hw : w 0=A := selectedFiber_card_eq_of_full selected hi 0 (hhead hm)
    refine ⟨hw,(classicalPattern_same_size_iff_eq _ _).mp ?_⟩
    exact (classicalPattern_cast_left hw _ _).mpr (hcontains 0)

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonRepeatedRankWidths.lean =====
section
namespace McNamaraSteingrimsson

/-- Removing the exceptional long factor leaves exactly `n` full long
factors. This identifies the exact size contributed by the exceptional
slot, even if the initial short factor is not full. -/
theorem repeatedFactor_sizes {n K d : ℕ} {w : Fin (n+2)→ℕ}
    (miss : Fin (n+1)) (hcard : Fintype.card (BlockPosition w)=d)
    (hfull : ∀ j : Fin (n+1), j≠miss → w j.succ=K) :
    d=w 0 + n*K + w miss.succ := by
  classical
  let others := (Finset.univ : Finset (Fin (n+1))).erase miss
  have hsum : ∑ j ∈ others,w j.succ = n*K := by
    calc
      _ = ∑ _j ∈ others,K := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hfull j (Finset.mem_erase.mp hj).1
      _ = n*K := by
        simp [others,Finset.card_erase_of_mem]
  have hc := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin (n+1))))
    (fun j => w j.succ) (Finset.mem_univ miss)
  change (∑ j ∈ others,w j.succ) + w miss.succ = ∑ j : Fin (n+1),w j.succ at hc
  rw [card_blockPosition,Fin.sum_univ_succ,← hc,hsum] at hcard
  omega

/-- At an interior rank, a later exceptional block contributes a
nonempty proper subpattern of size exactly the relative rank. For
the first exceptional block, the two initial factors together have
the corresponding two-summand size. -/
theorem repeatedFactor_rank_cases {n A K r : ℕ} {w : Fin (n+2)→ℕ}
    (miss : Fin (n+1)) (hr : 0< r) (hK : r< K)
    (hcard : Fintype.card (BlockPosition w)=A+n*K+r)
    (hfull : ∀ j : Fin (n+1), j≠miss → w j.succ=K)
    (hhead : miss≠0 → w 0=A) :
    (miss=0 ∧ w 0+w (0 : Fin (n+1)).succ=A+r) ∨
      (miss≠0 ∧ w 0=A ∧ w miss.succ=r ∧ 0< w miss.succ ∧ w miss.succ< K) := by
  have he := repeatedFactor_sizes miss hcard hfull
  by_cases hm : miss=0
  · left
    rw [hm] at he
    exact ⟨hm,by omega⟩
  · right
    have hh := hhead hm
    have hw : w miss.succ=r := by omega
    exact ⟨hm,hh,hw,hw.symm ▸ hr,hw.symm ▸ hK⟩

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonIntrinsicOmission.lean =====
section
namespace McNamaraSteingrimsson

theorem beginsWithMaximum_cast_iff {m d : ℕ} (e : m=d)
    (p : Equiv.Perm (Fin m)) :
    BeginsWithMaximum (castPermutation e p) ↔ BeginsWithMaximum p := by
  subst d
  rfl

/-- Whether the omitted long slot is the first is intrinsic to the
intermediate permutation, not a choice of embeddings. -/
theorem repeatedMiddle_first_vs_later {n A K r : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)} (hAK : A< K)
    (hA : 0< A) (ha : BeginsWithMaximum a) (hp : BeginsWithMaximum p)
    (hr : 0< r) (hrK : r< K)
    {b : Equiv.Perm (Fin (A+n*K+r))}
    (hs : ClassicalPattern (repeatedPattern n a p hAK.le) b)
    (ht : ClassicalPattern b (repeatedPattern (n+1) a p hAK.le)) :
    ∃ (miss : Fin (n+1)) (w : Fin (n+2)→ℕ) (q : BlockOrder w)
      (hcard : Fintype.card (BlockPosition w)=A+n*K+r) (hB : ∀ j,w j≤ K),
      castPermutation hcard (blockPermutation hB q)=b ∧
      (∀ j, ClassicalPattern (q j) (repeatedOrders a p j)) ∧
      (∀ j : Fin (n+1), j≠miss → ∃ h : w j.succ=K, castPermutation h (q j.succ)=p) ∧
      (miss≠0 → ∃ h : w 0=A, castPermutation h (q 0)=a) ∧
      (CanonicalComponent b A (A+K) ↔ miss≠0) := by
  obtain ⟨miss,w,q,hcard,hB,he,hc,hfull,hhead⟩ :=
    repeatedMiddle_actual_factors hAK hA ha hp hs ht
  refine ⟨miss,w,q,hcard,hB,he,hc,hfull,hhead,?_⟩
  have hu (j : Fin (n+1)) (hj : j≠miss) : w j.succ=K :=
    (hfull j hj).choose
  have hv (hj : miss≠0) : w 0=A := (hhead hj).choose
  have hmax (j : Fin (n+1)) (hj : j≠miss) : BeginsWithMaximum (q j.succ) := by
    obtain ⟨hw,hh⟩ := hfull j hj
    apply (beginsWithMaximum_cast_iff hw _).mp
    rwa [hh]
  rw [← he,canonicalComponent_cast_iff]
  rcases repeatedFactor_rank_cases miss hr hrK hcard hu hv with ⟨hm,hw⟩|⟨hm,h0,_,_,_⟩
  · have h₀ : w 0≤ A := classicalPattern_size_le (hc 0)
    exact iff_of_false (first_omission_no_component_at_short_width hB q hAK hr hrK h₀ hw)
      (fun H => H hm)
  · exact iff_of_true (later_omission_component_at_short_width hB q (hA.trans hAK)
      h0 (hu 0 (Ne.symm hm)) (hmax 0 (Ne.symm hm))) hm

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonReplacedBlocks.lean =====
section
namespace McNamaraSteingrimsson

def replacedWidths {n : ℕ} (miss : Fin (n+1)) (A K r : ℕ) : Fin (n+2)→ℕ :=
  Fin.cases A (fun i => if i=miss then r else K)

@[simp] theorem replacedWidths_head {n A K r : ℕ} (miss : Fin (n+1)) :
    replacedWidths miss A K r 0=A := rfl

theorem replacedWidths_absent {n A K r : ℕ} (miss : Fin (n+1)) :
    replacedWidths miss A K r miss.succ=r := by
  change (if miss=miss then r else K)=r
  exact if_pos rfl

theorem replacedWidths_present {n A K r : ℕ} (miss i : Fin (n+1)) (h : i≠miss) :
    replacedWidths miss A K r i.succ=K := by
  change (if i=miss then r else K)=K
  exact if_neg h

theorem replacedWidths_at_eq {n A K r : ℕ} (miss i : Fin (n+1)) (h : i=miss) :
    replacedWidths miss A K r i.succ=r :=
  (congrArg (fun j => replacedWidths miss A K r j.succ) h).trans (replacedWidths_absent miss)

def replacedOrder {n A K r : ℕ} (miss : Fin (n+1))
    (a : Equiv.Perm (Fin A)) (p : Equiv.Perm (Fin K)) (x : Equiv.Perm (Fin r)) :
    BlockOrder (replacedWidths miss A K r) :=
  Fin.cases (motive := fun i => Equiv.Perm (Fin (replacedWidths miss A K r i))) a
    (fun i =>
      if h : i=miss then castPermutation (replacedWidths_at_eq miss i h).symm x
      else castPermutation (replacedWidths_present miss i h).symm p)

theorem replacedOrder_absent {n A K r : ℕ} (miss : Fin (n+1))
    (a : Equiv.Perm (Fin A)) (p : Equiv.Perm (Fin K)) (x : Equiv.Perm (Fin r)) :
    castPermutation (replacedWidths_absent miss) (replacedOrder miss a p x miss.succ)=x := by
  change castPermutation (replacedWidths_absent miss)
    (if h : miss=miss then castPermutation (replacedWidths_at_eq miss miss h).symm x
      else castPermutation (replacedWidths_present miss miss h).symm p)=x
  rw [dif_pos rfl,castPermutation_symm]

theorem replacedOrder_present {n A K r : ℕ} (miss i : Fin (n+1)) (h : i≠miss)
    (a : Equiv.Perm (Fin A)) (p : Equiv.Perm (Fin K)) (x : Equiv.Perm (Fin r)) :
    castPermutation (replacedWidths_present miss i h) (replacedOrder miss a p x i.succ)=p := by
  change castPermutation (replacedWidths_present miss i h)
    (if he : i=miss then castPermutation (replacedWidths_at_eq miss i he).symm x
      else castPermutation (replacedWidths_present miss i he).symm p)=p
  rw [dif_neg h,castPermutation_symm]

theorem replacedWidths_le {n A K r : ℕ} (miss : Fin (n+1)) (hAK : A≤ K)
    (hrK : r≤ K) : ∀ i,replacedWidths miss A K r i≤ K := by
  intro i
  refine Fin.cases (motive := fun i => replacedWidths miss A K r i≤ K) hAK
    (fun j => ?_) i
  by_cases h : j=miss
  · subst j
    rwa [replacedWidths_absent]
  · rw [replacedWidths_present miss j h]

theorem replacedWidths_card {n A K r : ℕ} (miss : Fin (n+1)) :
    Fintype.card (BlockPosition (replacedWidths miss A K r))=A+n*K+r := by
  have hc := repeatedFactor_sizes miss (rfl :
    Fintype.card (BlockPosition (replacedWidths miss A K r)) =
      Fintype.card (BlockPosition (replacedWidths miss A K r)))
    (fun j hj => replacedWidths_present miss j hj)
  simpa [replacedWidths_absent] using hc

def skipBlockLabel {n : ℕ} (miss : Fin (n+1)) : Fin (n+1)→Fin (n+2) :=
  Fin.cases 0 (fun i => (miss.succAbove i).succ)

theorem skipBlockLabel_strictMono {n : ℕ} (miss : Fin (n+1)) : StrictMono (skipBlockLabel miss) := by
  intro i j
  refine Fin.cases (motive := fun i => i< j → skipBlockLabel miss i< skipBlockLabel miss j) ?_
    (fun i => ?_) i
  · refine Fin.cases (motive := fun j => (0 : Fin (n+1)) < j →
        skipBlockLabel miss 0< skipBlockLabel miss j) (fun h => (lt_irrefl _ h).elim)
      (fun j _ => Fin.succ_pos _) j
  · refine Fin.cases (motive := fun j => i.succ < j →
        skipBlockLabel miss i.succ< skipBlockLabel miss j)
      (fun h => ((not_lt_of_ge (Fin.zero_le _)) h).elim) (fun j h => ?_) j
    exact Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove miss (Fin.succ_lt_succ_iff.mp h))

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonSumAssoc.lean =====
section
namespace McNamaraSteingrimsson

theorem castPermutation_directSum_right {m n n' : ℕ} (h : n=n')
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    castPermutation (congrArg (m+·) h) (directSumPermutation p q) =
      directSumPermutation p (castPermutation h q) := by
  subst n'
  rfl

/-- Reassociation does not change an actual direct-sum permutation. -/
theorem directSumPermutation_assoc {a b c : ℕ}
    (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (r : Equiv.Perm (Fin c)) :
    castPermutation (Nat.add_assoc a b c) (directSumPermutation (directSumPermutation p q) r) =
      directSumPermutation p (directSumPermutation q r) := by
  let e := Nat.add_assoc a b c
  apply Equiv.ext
  intro i
  rw [castPermutation_apply]
  change Fin.cast e (directSumPermutation (directSumPermutation p q) r (Fin.cast e.symm i)) =
    directSumPermutation p (directSumPermutation q r) i
  let goal (i : Fin (a+(b+c))) :=
    Fin.cast e (directSumPermutation (directSumPermutation p q) r (Fin.cast e.symm i)) =
      directSumPermutation p (directSumPermutation q r) i
  change goal i
  refine Fin.addCases (motive := goal) ?_ (fun j => ?_) i
  · intro x
    have h (x : Fin a) :
        Fin.cast e.symm (Fin.castAdd (b+c) x)=Fin.castAdd c (Fin.castAdd b x) := Fin.ext rfl
    dsimp only [goal]
    rw [h,directSum_castAdd,directSum_castAdd,directSum_castAdd]
    exact Fin.ext rfl
  · refine Fin.addCases (motive := fun j => goal (Fin.natAdd a j)) ?_ ?_ j
    · intro x
      have h (x : Fin b) :
          Fin.cast e.symm (Fin.natAdd a (Fin.castAdd c x))=
            Fin.castAdd c (Fin.natAdd a x) := Fin.ext rfl
      dsimp only [goal]
      rw [h,directSum_castAdd,directSum_natAdd,directSum_natAdd,directSum_castAdd]
      exact Fin.ext rfl
    · intro x
      have h (x : Fin c) :
          Fin.cast e.symm (Fin.natAdd a (Fin.natAdd b x))=Fin.natAdd (a+b) x := by
        apply Fin.ext
        change a+(b+x.val)=a+b+x.val
        omega
      dsimp only [goal]
      rw [h,directSum_natAdd,directSum_natAdd,directSum_natAdd]
      apply Fin.ext
      change a+b+(r x).val=a+(b+(r x).val)
      omega

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonFamilyCounts.lean =====
section
namespace McNamaraSteingrimsson

abbrev PatternDownsetAt {n : ℕ} (q : Equiv.Perm (Fin n)) (r : ℕ) :=
  {p : Equiv.Perm (Fin r) // ClassicalPattern p q}

abbrev AbsoluteInterval {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) (d : ℕ) :=
  {s : Equiv.Perm (Fin d) // ClassicalPattern p s ∧ ClassicalPattern s q}

abbrev FullFamilySubtype {m n : ℕ} (α : Equiv.Perm (Fin (m+1)))
    (π : Equiv.Perm (Fin n)) (r : ℕ) :=
  {p : Equiv.Perm (Fin (m+1+r)) // FullPrefixFamily α π p}

abbrev ProperFamilySubtype {m n : ℕ} (α : Equiv.Perm (Fin (m+1)))
    (π : Equiv.Perm (Fin n)) (d : ℕ) :=
  {p : Equiv.Perm (Fin d) // ProperPrefixFamily α π p}

abbrev ProperFamilyData {m n : ℕ} (α : Equiv.Perm (Fin (m+1)))
    (π : Equiv.Perm (Fin n)) (d : ℕ) :=
  Σ k : Fin (m+1), PatternDownsetAt α k.val × AbsoluteInterval α π (d-k.val)

def fullFamilyMap {m n : ℕ} (α : Equiv.Perm (Fin (m+1)))
    (π : Equiv.Perm (Fin n)) (r : ℕ) (pR : PatternDownsetAt π r) :
    FullFamilySubtype α π r :=
  ⟨directSumPermutation α pR.val,⟨r,rfl,pR.val,rfl,pR.property⟩⟩

noncomputable def fullFamilyEquiv {m n : ℕ} (α : Equiv.Perm (Fin (m+1)))
    (π : Equiv.Perm (Fin n)) (r : ℕ) :
    PatternDownsetAt π r ≃ FullFamilySubtype α π r := by
  apply Equiv.ofBijective (fullFamilyMap α π r)
  constructor
  · intro p q h
    apply Subtype.ext
    exact ((directSum_cases_injective α α p.val q.val).mp
      (congrArg (fun p : FullFamilySubtype α π r => p.val) h)).2
  · rintro ⟨β,⟨s,h,pR,hβ,hR⟩⟩
    have hs : s=r := by omega
    subst s
    refine ⟨⟨pR,hR⟩,Subtype.ext ?_⟩
    exact hβ

theorem castPermutation_injective {m n : ℕ} (h : m=n) :
    Function.Injective (castPermutation h) := by
  subst n
  exact fun _ _ h => h

def properFamilyMap {m n d : ℕ} (α : Equiv.Perm (Fin (m+1)))
    (π : Equiv.Perm (Fin n)) (hd : m+1≤ d) (x : ProperFamilyData α π d) :
    ProperFamilySubtype α π d := by
  obtain ⟨k,pL,pR⟩ := x
  have h : k.val+(d-k.val)=d := Nat.add_sub_of_le (k.isLt.le.trans hd)
  refine ⟨castPermutation h (directSumPermutation pL.val pR.val),
    ⟨k.val,d-k.val,h,pL.val,pR.val,k.isLt,rfl,pL.property,pR.property.1,pR.property.2⟩⟩

theorem properFamilyMap_surjective {m n d : ℕ} (α : Equiv.Perm (Fin (m+1)))
    (π : Equiv.Perm (Fin n)) (hd : m+1≤ d) :
    Function.Surjective (properFamilyMap α π hd) := by
  rintro ⟨β,⟨k,l,h,pL,pR,hk,hβ,hL,hlo,hR⟩⟩
  have hl : l=d-k := by omega
  subst l
  exact ⟨⟨⟨k,hk⟩,⟨pL,hL⟩,⟨pR,hlo,hR⟩⟩,Subtype.ext hβ⟩

theorem properFamilyMap_injective {a b : List Bool} {d : ℕ}
    (ha : 2≤ a.length) (hd : Fintype.card (LayerPosition a)+1≤ d) :
    let α := pointedPermutation (layerPermutation a)
    let π := pointedPermutation (layerPermutation b)
    Function.Injective (properFamilyMap α π hd) := by
  dsimp only
  let α := pointedPermutation (layerPermutation a)
  let π := pointedPermutation (layerPermutation b)
  rintro ⟨k,pL,pR⟩ ⟨j,qL,qR⟩ h
  obtain ⟨hp,hpmax⟩ := rightFactor_beginsWithMaximum ha pR.property.1 pR.property.2
  obtain ⟨hq,hqmax⟩ := rightFactor_beginsWithMaximum ha qR.property.1 qR.property.2
  let hk : k.val+(d-k.val)=d := Nat.add_sub_of_le (k.isLt.le.trans hd)
  let hj : j.val+(d-j.val)=d := Nat.add_sub_of_le (j.isLt.le.trans hd)
  obtain ⟨x,hx,hpx⟩ := castSum_at_rightMaximum hk pL.val pR.val hp hpmax
  obtain ⟨y,hy,hqy⟩ := castSum_at_rightMaximum hj qL.val qR.val hq hqmax
  have he := congrArg (fun p : ProperFamilySubtype α π d => p.val) h
  change castPermutation hk (directSumPermutation pL.val pR.val) =
    castPermutation hj (directSumPermutation qL.val qR.val) at he
  rw [← he] at hqy
  have hxy : x=y := by
    apply (castPermutation hk (directSumPermutation pL.val pR.val)).injective
    apply Fin.ext
    omega
  have hkj : k=j := Fin.ext (hx.symm.trans (hxy ▸ hy))
  subst j
  have he' := castPermutation_injective hk he
  obtain ⟨hLeft,hRight⟩ := (directSum_cases_injective pL.val qL.val pR.val qR.val).mp he'
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hLeft) (Subtype.ext hRight)))

noncomputable def properFamilyEquiv {a b : List Bool} {d : ℕ}
    (ha : 2≤ a.length) (hd : Fintype.card (LayerPosition a)+1≤ d) :
    let α := pointedPermutation (layerPermutation a)
    let π := pointedPermutation (layerPermutation b)
    ProperFamilyData α π d ≃ ProperFamilySubtype α π d :=
  Equiv.ofBijective (properFamilyMap _ _ hd)
    ⟨properFamilyMap_injective ha hd,properFamilyMap_surjective _ _ hd⟩

noncomputable def twoSummandFamiliesEquiv {a b : List Bool} (ha : 2≤ a.length)
    {r : ℕ} (hr : 0< r) :
    let α := pointedPermutation (layerPermutation a)
    let π := pointedPermutation (layerPermutation b)
    FullFamilySubtype α π r ⊕ ProperFamilySubtype α π (Fintype.card (LayerPosition a)+1+r) ≃
      AbsoluteInterval α (directSumPermutation α π) (Fintype.card (LayerPosition a)+1+r) := by
  dsimp only
  let α := pointedPermutation (layerPermutation a)
  let π := pointedPermutation (layerPermutation b)
  let n := Fintype.card (LayerPosition a)+1
  let F := FullFamilySubtype α π r
  let P := ProperFamilySubtype α π (n+r)
  let I := AbsoluteInterval α (directSumPermutation α π) (n+r)
  let q : F⊕P → I := fun x => match x with
    | Sum.inl p =>
      ⟨p.val,(classicalPattern_twoSummandInterval_iff (layerPermutation a) π p.val).mpr
        (Or.inl p.property)⟩
    | Sum.inr p =>
      ⟨p.val,(classicalPattern_twoSummandInterval_iff (layerPermutation a) π p.val).mpr
        (Or.inr p.property)⟩
  have hd : Fintype.card (LayerPosition a)+1< n+r := by dsimp [n]; omega
  refine Equiv.ofBijective q ⟨?_,?_⟩
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have he : x.val=y.val := congrArg (fun p : I => p.val) h
        exact congrArg Sum.inl (Subtype.ext he)
      | inr y =>
        have he : x.val=y.val := congrArg (fun p : I => p.val) h
        exact (twoSummand_families_disjoint ha hd x.property (he.symm ▸ y.property)).elim
    | inr x =>
      cases y with
      | inl y =>
        have he : x.val=y.val := congrArg (fun p : I => p.val) h
        exact (twoSummand_families_disjoint ha hd y.property (he ▸ x.property)).elim
      | inr y =>
        have he : x.val=y.val := congrArg (fun p : I => p.val) h
        exact congrArg Sum.inr (Subtype.ext he)
  · rintro ⟨p,hp⟩
    rcases (classicalPattern_twoSummandInterval_iff (layerPermutation a) π p).mp hp with h|h
    · exact ⟨Sum.inl ⟨p,h⟩,Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨p,h⟩,Subtype.ext rfl⟩

/-- The exact positive-rank convolution in the first two-summand
interval, expressed using counts of actual distinct permutations. -/
theorem twoSummand_rank_count {a b : List Bool} (ha : 2≤ a.length) {r : ℕ} (hr : 0< r) :
    let α := pointedPermutation (layerPermutation a)
    let π := pointedPermutation (layerPermutation b)
    let n := Fintype.card (LayerPosition a)+1
    Nat.card (AbsoluteInterval α (directSumPermutation α π) (n+r)) =
      Nat.card (PatternDownsetAt π r) + ∑ k : Fin n,
        Nat.card (PatternDownsetAt α k.val) * Nat.card (AbsoluteInterval α π (n+r-k.val)) := by
  dsimp only
  let α := pointedPermutation (layerPermutation a)
  let π := pointedPermutation (layerPermutation b)
  let n := Fintype.card (LayerPosition a)+1
  have hn : Fintype.card (LayerPosition a)+1≤ n+r := by dsimp [n]; omega
  rw [← Nat.card_congr (twoSummandFamiliesEquiv (b := b) ha hr),Nat.card_sum,
    ← Nat.card_congr (fullFamilyEquiv α π r),← Nat.card_congr (properFamilyEquiv (b := b) ha hn)]
  congr 1
  rw [Nat.card_sigma]
  simp only [Nat.card_prod]
  rfl

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonPrefixProduct.lean =====
section
namespace McNamaraSteingrimsson

theorem blockPermutation_bound_independent {s B C : ℕ} {w : Fin s→ℕ}
    (hB : ∀ i,w i≤ B) (hC : ∀ i,w i≤ C) (q : BlockOrder w) :
    blockPermutation hB q=blockPermutation hC q := by
  have h := classicalPattern_of_block_matches hB hC q q id strictMono_id
    (fun i => (classicalPattern_same_size_iff_eq (q i) (q i)).mpr rfl)
  exact (classicalPattern_same_size_iff_eq _ _).mp h

abbrev afterTwo {s : ℕ} (w : Fin (s+2)→ℕ) (i : Fin s) : ℕ := w i.succ.succ

theorem firstTwo_tail_card {s : ℕ} (w : Fin (s+2)→ℕ) :
    Fintype.card (BlockPosition w) =
      (w 0 + w (0 : Fin (s+1)).succ) + Fintype.card (BlockPosition (afterTwo w)) := by
  rw [head_tail_block_card w,head_tail_block_card (fun i : Fin (s+1) => w i.succ)]
  exact (Nat.add_assoc ..).symm

theorem blockPermutation_two_uncons {s B : ℕ} {w : Fin (s+2)→ℕ}
    (hB : ∀ i,w i≤ B) (q : BlockOrder w) :
    castPermutation (firstTwo_tail_card w) (blockPermutation hB q)=
      directSumPermutation (directSumPermutation (q 0) (q (0 : Fin (s+1)).succ))
        (blockPermutation (fun i : Fin s => hB i.succ.succ) (fun i : Fin s => q i.succ.succ)) := by
  let v : Fin (s+1)→ℕ := fun i => w i.succ
  let p : BlockOrder v := fun i => q i.succ
  let e₁ := head_tail_block_card w
  let e₂ := head_tail_block_card v
  let eR := congrArg (w 0+·) e₂
  let N := Fintype.card (BlockPosition (afterTwo w))
  let eA := Nat.add_assoc (w 0) (w (0 : Fin (s+1)).succ) N
  have step₁ := blockPermutation_uncons hB q
  have step₂ := blockPermutation_uncons (fun i : Fin (s+1) => hB i.succ) p
  have he : castPermutation (e₁.trans eR) (blockPermutation hB q) =
      directSumPermutation (q 0)
        (directSumPermutation (q (0 : Fin (s+1)).succ)
          (blockPermutation (fun i : Fin s => hB i.succ.succ) (fun i : Fin s => q i.succ.succ))) := by
    rw [← castPermutation_trans e₁ eR,step₁]
    change castPermutation (congrArg (w 0+·) e₂)
      (directSumPermutation (q 0) (blockPermutation (fun i : Fin (s+1) => hB i.succ) p)) = _
    rw [castPermutation_directSum_right e₂,step₂]
  apply castPermutation_injective eA
  rw [castPermutation_trans,directSumPermutation_assoc]
  exact he

/-- The literal normalized sum of copies of one fixed permutation. -/
noncomputable def uniformBlockPermutation (s : ℕ) {K : ℕ} (p : Equiv.Perm (Fin K)) :
    Equiv.Perm (Fin (Fintype.card (BlockPosition (fun _ : Fin s => K)))) :=
  blockPermutation (fun _ => le_rfl) (fun _ : Fin s => p)

theorem uniformBlock_card (s K : ℕ) :
    Fintype.card (BlockPosition (fun _ : Fin s => K))=s*K := by
  rw [card_blockPosition]
  simp

theorem blockPermutation_eq_uniform {s B K : ℕ} {w : Fin s→ℕ}
    (hB : ∀ i,w i≤ B) (q : BlockOrder w) (p : Equiv.Perm (Fin K))
    (hW : ∀ i,w i=K) (hQ : ∀ i,castPermutation (hW i) (q i)=p) :
    castPermutation (congrArg (fun v : Fin s→ℕ => Fintype.card (BlockPosition v)) (funext hW))
      (blockPermutation hB q)=uniformBlockPermutation s p := by
  have he : w=(fun _ => K) := funext hW
  subst w
  have hp : q=(fun _ => p) := funext hQ
  subst q
  exact blockPermutation_bound_independent hB _ _

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonShortFactor.lean =====
section
namespace McNamaraSteingrimsson

theorem classicalPattern_into_anchor {s t : ℕ} {l : Fin s→ℕ} {w : Fin t→ℕ}
    {p : BlockOrder l} {q : BlockOrder w} (f : BlockEmbedding p q) {i : Fin s}
    (hi : 0< l i) (hp : BeginsWithMaximum (p i)) :
    ClassicalPattern (p i) (q (blockEmbedding_anchor f hi)) := by
  let g := blockEmbedding_slots f hi hp
  let j := blockEmbedding_anchor f hi
  have hg (x : Fin (l i)) : f.map ⟨i,x⟩=⟨j,g x⟩ :=
    blockPosition_ext (blockEmbedding_single_label f hi hp x) rfl
  refine ⟨g,blockEmbedding_slots_mono f hi hp,?_⟩
  intro x y
  have h := f.value_iff ⟨i,x⟩ ⟨i,y⟩
  rw [hg x,hg y] at h
  change (p i x).val < (p i y).val ↔ (q j (g x)).val < (q j (g y)).val
  simpa only [blockValueLT,lt_irrefl,false_or,true_and] using h

/-- If the repeated lower endpoint occurs in any product with only one
more block and no width exceeding the long length, then its short
summand is a pattern of the first or second factor. -/
theorem repeatedSource_short_in_initial_two {n A K B : ℕ} {w : Fin (n+2)→ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)}
    (hAK : A< K) (hA : 0< A) (ha : BeginsWithMaximum a) (hp : BeginsWithMaximum p)
    (hB : ∀ i,w i≤ B) (hW : ∀ i,w i≤ K) (q : BlockOrder w)
    (h : ClassicalPattern (repeatedPattern n a p hAK.le) (blockPermutation hB q)) :
    ClassicalPattern a (q 0) ∨ ClassicalPattern a (q (0 : Fin (n+1)).succ) := by
  let l := repeatedWidths n A K
  let s := repeatedOrders (n := n) a p
  obtain ⟨f⟩ := (blockPermutation_pattern_iff (repeatedWidths_le hAK.le) hB s q).mp h
  let j : Fin (n+2) := blockEmbedding_anchor f (i := 0) hA
  let ht : 0< K := hA.trans hAK
  let g (i : Fin n) := blockEmbedding_anchor f (i := i.succ) ht
  have hg (i : Fin n) : l i.succ=w (g i) := by
    have he := blockEmbedding_size_le f (i := i.succ) ht hp
    exact le_antisymm he (hW (g i))
  have hgt (i : Fin n) : j < g i := by
    have hmono := blockEmbedding_anchor_mono f (i := 0) (j := i.succ) hA ht (Fin.succ_pos i)
    have hne := blockEmbedding_anchor_ne_of_full f (i := i.succ) (j := 0) ht hA hp (hg i)
      (Fin.succ_ne_zero i)
    exact lt_of_le_of_ne hmono (Ne.symm hne)
  have hinj : Function.Injective g := by
    intro i k he
    by_contra hn
    exact blockEmbedding_anchor_ne_of_full f (i := i.succ) (j := k.succ) ht ht hp (hg i)
      (fun e => hn (Fin.succ_injective _ e)) he
  let f' (i : Fin n) : Fin (n+1-j.val) := ⟨(g i).val-(j.val+1),by
    have h₁ : j.val<(g i).val := hgt i
    have h₂ := (g i).isLt
    omega⟩
  have hf' : Function.Injective f' := by
    intro i k he
    have h₁ : j.val<(g i).val := hgt i
    have h₂ : j.val<(g k).val := hgt k
    have hsub : (g i).val-(j.val+1)=(g k).val-(j.val+1) := congrArg Fin.val he
    exact hinj (Fin.ext (by omega))
  have hcard : n≤ n+1-j.val := by simpa using Fintype.card_le_of_injective f' hf'
  have hslot : j.val≤1 := by omega
  have hpattern : ClassicalPattern a (q j) := classicalPattern_into_anchor f (i := 0) hA ha
  by_cases h0 : j.val=0
  · exact Or.inl ((show j=(0 : Fin (n+2)) from Fin.ext h0) ▸ hpattern)
  · have h1 : j=(0 : Fin (n+1)).succ := Fin.ext (by
      change j.val=1
      omega)
    exact Or.inr (h1 ▸ hpattern)

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonFirstFamilyClass.lean =====
section
namespace McNamaraSteingrimsson

noncomputable def uniformPattern (n : ℕ) {K : ℕ} (p : Equiv.Perm (Fin K)) :
    Equiv.Perm (Fin (n*K)) :=
  castPermutation (uniformBlock_card n K) (uniformBlockPermutation n p)

theorem castPermutation_directSum_both {m n m' n' : ℕ} (hm : m=m') (hn : n=n')
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    castPermutation (congrArg₂ (·+·) hm hn) (directSumPermutation p q) =
      directSumPermutation (castPermutation hm p) (castPermutation hn q) := by
  subst m' n'
  rfl

/-- The first family uses a literal two-summand prefix; deleting the
remaining fixed long suffix recovers exactly that prefix. -/
def FirstOmissionFamily {A K n r : ℕ} (a : Equiv.Perm (Fin A)) (p : Equiv.Perm (Fin K))
    (b : Equiv.Perm (Fin (A+n*K+r))) : Prop :=
  ∃ pref : AbsoluteInterval a (directSumPermutation a p) (A+r),
    castPermutation (by omega : (A+r)+n*K=A+n*K+r)
      (directSumPermutation pref.val (uniformPattern n p))=b

theorem first_omission_of_repeated_middle {n A K r : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)} (hAK : A< K)
    (hA : 0< A) (ha : BeginsWithMaximum a) (hp : BeginsWithMaximum p)
    (hr : 0< r) (hrK : r< K)
    {b : Equiv.Perm (Fin (A+n*K+r))}
    (hs : ClassicalPattern (repeatedPattern n a p hAK.le) b)
    (ht : ClassicalPattern b (repeatedPattern (n+1) a p hAK.le))
    (hmiss : ¬CanonicalComponent b A (A+K)) : FirstOmissionFamily a p b := by
  obtain ⟨miss,w,q,hcard,hB,he,hc,hfull,hhead,hm⟩ :=
    repeatedMiddle_first_vs_later hAK hA ha hp hr hrK hs ht
  have hz : miss=0 := by
    by_contra! hz
    exact hmiss (hm.mpr hz)
  subst miss
  let first : Fin (n+2) := (0 : Fin (n+1)).succ
  have hb (j : Fin (n+1)) (hj : j≠0) : w j.succ=K := (hfull j hj).choose
  have hfirst : w 0+w first=A+r := by
    have hh := repeatedFactor_rank_cases (0 : Fin (n+1)) hr hrK hcard hb
      (fun hn => (hn rfl).elim)
    exact (hh.resolve_right fun h => h.1 rfl).2
  have hs' : ClassicalPattern (repeatedPattern n a p hAK.le) (blockPermutation hB q) := by
    rw [← he] at hs
    exact (classicalPattern_cast_right hcard _ _).mp hs
  have hl : ClassicalPattern a (directSumPermutation (q 0) (q first)) := by
    rcases repeatedSource_short_in_initial_two hAK hA ha hp hB hB q hs' with h|h
    · exact occurrence_in_left h
    · exact occurrence_in_right h
  have hh : ClassicalPattern (directSumPermutation (q 0) (q first)) (directSumPermutation a p) :=
    classicalPattern_directSum (hc 0) (hc first)
  let pref := castPermutation hfirst (directSumPermutation (q 0) (q first))
  let tail : Fin n→ℕ := afterTwo w
  let tailOrders : BlockOrder tail := fun i => q i.succ.succ
  let hTail (i : Fin n) : tail i=K := hb i.succ (Fin.succ_ne_zero i)
  have hTailOrders (i : Fin n) : castPermutation (hTail i) (tailOrders i)=p :=
    (hfull i.succ (Fin.succ_ne_zero i)).choose_spec
  let et := congrArg (fun v : Fin n→ℕ => Fintype.card (BlockPosition v)) (funext hTail)
  let eK := uniformBlock_card n K
  let eBoth := congrArg₂ (·+·) hfirst (et.trans eK)
  let eA : (A+r)+n*K=A+n*K+r := by omega
  have hTailEq : castPermutation (et.trans eK)
      (blockPermutation (fun i : Fin n => hB i.succ.succ) tailOrders)=uniformPattern n p := by
    rw [← castPermutation_trans et eK,
      blockPermutation_eq_uniform (fun i : Fin n => hB i.succ.succ) tailOrders p hTail hTailOrders]
    rfl
  refine ⟨⟨pref,(classicalPattern_cast_right hfirst _ _).mpr hl,
    (classicalPattern_cast_left hfirst _ _).mpr hh⟩,?_⟩
  change castPermutation eA (directSumPermutation pref (uniformPattern n p))=b
  rw [← hTailEq,← castPermutation_directSum_both hfirst (et.trans eK)]
  rw [← blockPermutation_two_uncons hB q]
  rw [castPermutation_trans,castPermutation_trans]
  exact he

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonFirstFamilyConverse.lean =====
section
namespace McNamaraSteingrimsson

theorem repeatedPattern_one_head {n A K : ℕ} (a : Equiv.Perm (Fin A))
    (p : Equiv.Perm (Fin K)) (hAK : A≤ K) :
    castPermutation (cardinal_repeatedBlocks n A K) (repeatedPattern n a p hAK) =
      directSumPermutation a (uniformPattern n p) := by
  let w := repeatedWidths n A K
  let q := repeatedOrders (n := n) a p
  let hB := repeatedWidths_le (n := n) hAK
  let e := head_tail_block_card w
  let ex := congrArg (A+·) (uniformBlock_card n K)
  change castPermutation (e.trans ex) (blockPermutation hB q) = _
  rw [← castPermutation_trans e ex,blockPermutation_uncons hB q]
  change castPermutation (congrArg (A+·) (uniformBlock_card n K))
    (directSumPermutation a (uniformBlockPermutation n p)) = _
  rw [castPermutation_directSum_right (uniformBlock_card n K)]
  rfl

theorem repeatedPattern_two_heads {n A K : ℕ} (a : Equiv.Perm (Fin A))
    (p : Equiv.Perm (Fin K)) (hAK : A≤ K) :
    castPermutation ((firstTwo_tail_card (repeatedWidths (n+1) A K)).trans
      (congrArg (A+K+·) (uniformBlock_card n K))) (repeatedPattern (n+1) a p hAK) =
      directSumPermutation (directSumPermutation a p) (uniformPattern n p) := by
  let w := repeatedWidths (n+1) A K
  let q := repeatedOrders (n := n+1) a p
  let hB := repeatedWidths_le (n := n+1) hAK
  let e := firstTwo_tail_card w
  let ex := congrArg (A+K+·) (uniformBlock_card n K)
  change castPermutation (e.trans ex) (blockPermutation hB q) = _
  rw [← castPermutation_trans e ex,blockPermutation_two_uncons hB q]
  change castPermutation (congrArg (A+K+·) (uniformBlock_card n K))
    (directSumPermutation (directSumPermutation a p) (uniformBlockPermutation n p)) = _
  rw [castPermutation_directSum_right (uniformBlock_card n K)]
  rfl

theorem canonicalCut_cast_iff {m d : ℕ} (e : m=d)
    (p : Equiv.Perm (Fin m)) (k : ℕ) :
    CanonicalCut (castPermutation e p) k ↔ CanonicalCut p k := by
  subst d
  rfl

theorem canonicalCut_directSum {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    CanonicalCut (directSumPermutation p q) m := by
  apply (canonicalCut_directSum_left p q le_rfl).mpr
  exact ⟨le_rfl,fun i _ => (p i).isLt⟩

/-- The first-exception case is exactly the smaller two-summand
interval with a fixed final product attached. -/
theorem repeated_first_family_iff {n A K r : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)} (hAK : A< K)
    (hA : 0< A) (ha : BeginsWithMaximum a) (hp : BeginsWithMaximum p)
    (hr : 0< r) (hrK : r< K) (b : Equiv.Perm (Fin (A+n*K+r))) :
    FirstOmissionFamily a p b ↔
    (ClassicalPattern (repeatedPattern n a p hAK.le) b ∧
      ClassicalPattern b (repeatedPattern (n+1) a p hAK.le)) ∧
    ¬CanonicalComponent b A (A+K) := by
  constructor
  · rintro ⟨pref,he⟩
    rw [← he]
    let U := uniformPattern n p
    let e : (A+r)+n*K=A+n*K+r := by omega
    let q := directSumPermutation pref.val U
    have hU : ClassicalPattern U U := (classicalPattern_same_size_iff_eq _ _).mpr rfl
    have hLo := classicalPattern_directSum pref.property.1 hU
    have hHi := classicalPattern_directSum pref.property.2 hU
    have hLo' := (classicalPattern_cast_right e _ _).mpr hLo
    have hHi' := (classicalPattern_cast_left e _ _).mpr hHi
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [← repeatedPattern_one_head a p hAK.le] at hLo'
      exact (classicalPattern_cast_left _ _ _).mp hLo'
    · rw [← repeatedPattern_two_heads a p hAK.le] at hHi'
      exact (classicalPattern_cast_right _ _ _).mp hHi'
    · intro hc
      have hcut : CanonicalCut (castPermutation e q) (A+r) :=
        (canonicalCut_cast_iff e q (A+r)).mpr (canonicalCut_directSum pref.val U)
      exact hc.2.2.2 (A+r) (by omega) (by omega) hcut
  · rintro ⟨⟨hs,ht⟩,hm⟩
    exact first_omission_of_repeated_middle hAK hA ha hp hr hrK hs ht hm

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonLaterFamilyBasic.lean =====
section
namespace McNamaraSteingrimsson

theorem replacedProduct_pattern_between {n A K r : ℕ}
    (miss : Fin (n+1)) {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)}
    {x : Equiv.Perm (Fin r)} (hAK : A≤ K) (hrK : r≤ K) (hx : ClassicalPattern x p) :
    let b := blockPermutation (replacedWidths_le miss hAK hrK) (replacedOrder miss a p x)
    ClassicalPattern (repeatedPattern n a p hAK) b ∧
      ClassicalPattern b (repeatedPattern (n+1) a p hAK) := by
  let q := replacedOrder miss a p x
  refine ⟨?_,?_⟩
  · apply classicalPattern_of_block_matches (repeatedWidths_le hAK) (replacedWidths_le miss hAK hrK)
      (repeatedOrders a p) q (skipBlockLabel miss) (skipBlockLabel_strictMono miss)
    intro i
    refine Fin.cases (motive := fun i => ClassicalPattern (repeatedOrders (n := n) a p i)
      (q (skipBlockLabel miss i))) ((classicalPattern_same_size_iff_eq a a).mpr rfl) (fun j => ?_) i
    let k := miss.succAbove j
    have hk := Fin.succAbove_ne miss j
    change ClassicalPattern p (q k.succ)
    apply (classicalPattern_cast_right (replacedWidths_present miss k hk) _ _).mp
    rw [replacedOrder_present miss k hk a p x]
    exact (classicalPattern_same_size_iff_eq _ _).mpr rfl
  · apply classicalPattern_of_block_matches (replacedWidths_le miss hAK hrK) (repeatedWidths_le hAK)
      q (repeatedOrders a p) id strictMono_id
    intro i
    refine Fin.cases (motive := fun i => ClassicalPattern (q i) (repeatedOrders (n := n+1) a p i))
      ((classicalPattern_same_size_iff_eq a a).mpr rfl) (fun j => ?_) i
    change ClassicalPattern (q j.succ) p
    by_cases hj : j=miss
    · subst j
      apply (classicalPattern_cast_left (replacedWidths_absent miss) _ _).mp
      rwa [replacedOrder_absent miss a p x]
    · apply (classicalPattern_cast_left (replacedWidths_present miss j hj) _ _).mp
      rw [replacedOrder_present miss j hj a p x]
      exact (classicalPattern_same_size_iff_eq _ _).mpr rfl

abbrev LaterOmissionData (n : ℕ) {K : ℕ} (p : Equiv.Perm (Fin K)) (r : ℕ) :=
  {j : Fin (n+1) // j≠0} × PatternDownsetAt p r

/-- Insert one proper long-block pattern at the chosen nonfirst slot. -/
noncomputable def laterOmissionMap {n A K r : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)}
    (hAK : A≤ K) (hrK : r≤ K) (y : LaterOmissionData n p r) :
    AbsoluteInterval (repeatedPattern n a p hAK) (repeatedPattern (n+1) a p hAK) (A+n*K+r) := by
  let j := y.1.val
  let q := replacedOrder j a p y.2.val
  let e := replacedWidths_card (A := A) (K := K) (r := r) j
  let b := blockPermutation (replacedWidths_le j hAK hrK) q
  have h := replacedProduct_pattern_between (a := a) j hAK hrK y.2.property
  exact ⟨castPermutation e b, (classicalPattern_cast_right e _ _).mpr h.1,
    (classicalPattern_cast_left e _ _).mpr h.2⟩

theorem laterOmissionMap_has_component {n A K r : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)}
    (hAK : A≤ K) (hrK : r≤ K) (hK : 0< K) (hp : BeginsWithMaximum p)
    (y : LaterOmissionData n p r) :
    CanonicalComponent (laterOmissionMap (a := a) hAK hrK y).val A (A+K) := by
  let j := y.1.val
  let q := replacedOrder j a p y.2.val
  let e := replacedWidths_card (A := A) (K := K) (r := r) j
  let hW := replacedWidths_le j hAK hrK
  have hne : (0 : Fin (n+1))≠j := Ne.symm y.1.property
  have he := replacedWidths_present (A := A) (K := K) (r := r) j 0 hne
  have hmax : BeginsWithMaximum (q (0 : Fin (n+1)).succ) := by
    apply (beginsWithMaximum_cast_iff he _).mp
    rwa [replacedOrder_present j 0 hne a p y.2.val]
  change CanonicalComponent (castPermutation e (blockPermutation hW q)) A (A+K)
  apply (canonicalComponent_cast_iff e _ _ _).mpr
  exact later_omission_component_at_short_width hW q hK rfl he hmax

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonLaterFamilyInjective.lean =====
section
namespace McNamaraSteingrimsson

theorem replacedOrder_full_beginsWithMaximum {n A K r : ℕ} (j i : Fin (n+1)) (hi : i≠j)
    (a : Equiv.Perm (Fin A)) {p : Equiv.Perm (Fin K)} (hp : BeginsWithMaximum p)
    (x : Equiv.Perm (Fin r)) : BeginsWithMaximum (replacedOrder j a p x i.succ) := by
  have h := replacedWidths_present (A := A) (K := K) (r := r) j i hi
  apply (beginsWithMaximum_cast_iff h _).mp
  rwa [replacedOrder_present j i hi a p x]

/-- The exceptional slot and the actual inserted permutation can both
be read back from the resulting middle permutation. -/
theorem laterOmissionMap_injective {n A K r : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)}
    (hAK : A< K) (hr : 0< r) (hrK : r< K) (hp : BeginsWithMaximum p) :
    Function.Injective (laterOmissionMap (n := n) (a := a) (p := p) hAK.le hrK.le) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ h
  let w := replacedWidths j.val A K r
  let v := replacedWidths k.val A K r
  let q := replacedOrder j.val a p x.val
  let z := replacedOrder k.val a p y.val
  let hB := replacedWidths_le j.val hAK.le hrK.le
  let hC := replacedWidths_le k.val hAK.le hrK.le
  let eW := replacedWidths_card (A := A) (K := K) (r := r) j.val
  let eV := replacedWidths_card (A := A) (K := K) (r := r) k.val
  have he : castPermutation eW (blockPermutation hB q)=
    castPermutation eV (blockPermutation hC z) := congrArg Subtype.val h
  have hjk : j.val=k.val := later_omission_indices_unique hB hC q z eW eV j.val k.val hAK hr hrK
    rfl rfl (replacedWidths_absent j.val) (replacedWidths_absent k.val)
    (fun i hi => replacedWidths_present j.val i hi)
    (fun i hi => replacedWidths_present k.val i hi)
    (fun i hi => replacedOrder_full_beginsWithMaximum j.val i hi a hp x.val)
    (fun i hi => replacedOrder_full_beginsWithMaximum k.val i hi a hp y.val) he
  have hindex : j=k := Subtype.ext hjk
  subst k
  have hQ : replacedOrder j.val a p x.val=replacedOrder j.val a p y.val := by
    exact blockPermutation_orders_injective hB hC (castPermutation_injective eW he)
  have hR := congrArg (fun e : BlockOrder w =>
    castPermutation (replacedWidths_absent (A := A) (K := K) (r := r) j.val) (e j.val.succ)) hQ
  change castPermutation (replacedWidths_absent j.val) (replacedOrder j.val a p x.val j.val.succ)=
    castPermutation (replacedWidths_absent j.val) (replacedOrder j.val a p y.val j.val.succ) at hR
  rw [replacedOrder_absent,replacedOrder_absent] at hR
  exact Prod.ext rfl (Subtype.ext hR)

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonLaterFamilySurjective.lean =====
section
namespace McNamaraSteingrimsson

theorem widths_eq_replaced {n A K r : ℕ} {w : Fin (n+2)→ℕ}
    (miss : Fin (n+1)) (h0 : w 0=A) (he : w miss.succ=r)
    (hp : ∀ j : Fin (n+1), j≠miss → w j.succ=K) :
    w=replacedWidths miss A K r := by
  funext i
  refine Fin.cases (motive := fun i => w i=replacedWidths miss A K r i) h0 (fun j => ?_) i
  by_cases h : j=miss
  · subst j
    exact he.trans (replacedWidths_absent miss).symm
  · exact (hp j h).trans (replacedWidths_present miss j h).symm

theorem laterOmissionMap_from_factors {n A K r : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)}
    (hAK : A≤ K) (hrK : r≤ K) (miss : Fin (n+1)) (hm : miss≠0)
    {w : Fin (n+2)→ℕ} (q : BlockOrder w)
    (e : Fintype.card (BlockPosition w)=A+n*K+r) (hW : ∀ i,w i≤ K)
    (h0 : w 0=A) (hMiss : w miss.succ=r) (hP : ∀ j : Fin (n+1), j≠miss → w j.succ=K)
    (qa : castPermutation h0 (q 0)=a)
    (qp : ∀ (j : Fin (n+1)) (hj : j≠miss), castPermutation (hP j hj) (q j.succ)=p)
    (hx : ClassicalPattern (q miss.succ) p) :
    ∃ y : LaterOmissionData n p r,
      (laterOmissionMap (a := a) hAK hrK y).val=castPermutation e (blockPermutation hW q) := by
  have hw := widths_eq_replaced miss h0 hMiss hP
  subst w
  let x := castPermutation hMiss (q miss.succ)
  have hx' : ClassicalPattern x p := (classicalPattern_cast_left hMiss _ _).mpr hx
  let y : LaterOmissionData n p r := (⟨miss,hm⟩,⟨x,hx'⟩)
  refine ⟨y,?_⟩
  have hq : replacedOrder miss a p x=q := by
    funext i
    refine Fin.cases (motive := fun i => replacedOrder miss a p x i=q i) ?_ (fun j => ?_) i
    · exact qa.symm
    · by_cases hj : j=miss
      · subst j
        apply castPermutation_injective hMiss
        exact replacedOrder_absent miss a p x
      · apply castPermutation_injective (hP j hj)
        exact (replacedOrder_present miss j hj a p x).trans (qp j hj).symm
  change castPermutation e (blockPermutation (replacedWidths_le miss hAK hrK)
    (replacedOrder miss a p x))=castPermutation e (blockPermutation hW q)
  rw [hq,blockPermutation_bound_independent _ hW q]

/-- Every later-omission middle permutation is obtained by inserting
one actual proper subpattern at its unique exceptional slot. -/
theorem laterOmissionMap_onto_later {n A K r : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)} (hAK : A< K)
    (hA : 0< A) (ha : BeginsWithMaximum a) (hp : BeginsWithMaximum p)
    (hr : 0< r) (hrK : r< K)
    (b : AbsoluteInterval (repeatedPattern n a p hAK.le) (repeatedPattern (n+1) a p hAK.le)
      (A+n*K+r))
    (hcomp : CanonicalComponent b.val A (A+K)) :
    ∃ y : LaterOmissionData n p r, laterOmissionMap (a := a) hAK.le hrK.le y=b := by
  obtain ⟨miss,w,q,hcard,hB,he,hc,hfull,hhead,hm⟩ :=
    repeatedMiddle_first_vs_later hAK hA ha hp hr hrK b.property.1 b.property.2
  have hn := hm.mp hcomp
  let hP (j : Fin (n+1)) (hj : j≠miss) := (hfull j hj).choose
  let h0 := (hhead hn).choose
  have hd : w miss.succ=r := by
    have hsum := repeatedFactor_sizes miss hcard hP
    omega
  obtain ⟨y,hy⟩ := laterOmissionMap_from_factors hAK.le hrK.le miss hn q hcard hB h0 hd hP
    (hhead hn).choose_spec (fun j hj => (hfull j hj).choose_spec) (hc miss.succ)
  exact ⟨y,Subtype.ext (hy.trans he)⟩

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonRepeatedCount.lean =====
section
namespace McNamaraSteingrimsson

/-- The actual intermediate permutations at a positive interior rank
are in bijection with a two-summand interval and a disjoint collection
of insertions of a proper long-block pattern. -/
noncomputable def repeatedInterval_rank_equiv {n A K r : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)} (hAK : A< K)
    (hA : 0< A) (ha : BeginsWithMaximum a) (hp : BeginsWithMaximum p)
    (hr : 0< r) (hrK : r< K) :
    (AbsoluteInterval a (directSumPermutation a p) (A+r) ⊕ LaterOmissionData n p r) ≃
    AbsoluteInterval (repeatedPattern n a p hAK.le) (repeatedPattern (n+1) a p hAK.le)
      (A+n*K+r) := by
  let F := AbsoluteInterval a (directSumPermutation a p) (A+r)
  let L := LaterOmissionData n p r
  let I := AbsoluteInterval (repeatedPattern n a p hAK.le) (repeatedPattern (n+1) a p hAK.le)
    (A+n*K+r)
  let e : (A+r)+n*K=A+n*K+r := by omega
  let u := uniformPattern n p
  let f (x : F) : I :=
    ⟨castPermutation e (directSumPermutation x.val u),
      ((repeated_first_family_iff hAK hA ha hp hr hrK _).mp ⟨x,rfl⟩).1⟩
  let g : L→I := laterOmissionMap (a := a) hAK.le hrK.le
  have hf (x : F) : ¬CanonicalComponent (f x).val A (A+K) :=
    ((repeated_first_family_iff hAK hA ha hp hr hrK _).mp ⟨x,rfl⟩).2
  have hg (x : L) : CanonicalComponent (g x).val A (A+K) :=
    laterOmissionMap_has_component hAK.le hrK.le (hA.trans hAK) hp x
  have hfinj : Function.Injective f := by
    intro x y h
    have he : castPermutation e (directSumPermutation x.val u)=
      castPermutation e (directSumPermutation y.val u) := congrArg Subtype.val h
    apply Subtype.ext
    exact ((directSum_cases_injective x.val y.val u u).mp (castPermutation_injective e he)).1
  have hginj : Function.Injective g := laterOmissionMap_injective hAK hr hrK hp
  refine Equiv.ofBijective (Sum.elim f g) ⟨?_,?_⟩
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (hfinj h)
    · change f x=g y at h
      exact ((hf x) (h.symm ▸ hg y)).elim
    · change g x=f y at h
      exact ((hf y) (h ▸ hg x)).elim
    · exact congrArg Sum.inr (hginj h)
  · intro b
    by_cases h : CanonicalComponent b.val A (A+K)
    · obtain ⟨y,hy⟩ := laterOmissionMap_onto_later hAK hA ha hp hr hrK b h
      exact ⟨Sum.inr y,hy⟩
    · obtain ⟨x,hx⟩ := (repeated_first_family_iff hAK hA ha hp hr hrK b.val).mpr
        ⟨b.property,h⟩
      exact ⟨Sum.inl x,Subtype.ext hx⟩

/-- Lean's exact count refers to literal permutations in the large
interval, not embeddings, words or an assumed rank polynomial. -/
theorem repeatedInterval_rank_count {n A K r : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)} (hAK : A< K)
    (hA : 0< A) (ha : BeginsWithMaximum a) (hp : BeginsWithMaximum p)
    (hr : 0< r) (hrK : r< K) :
    Nat.card (AbsoluteInterval (repeatedPattern n a p hAK.le)
        (repeatedPattern (n+1) a p hAK.le) (A+n*K+r)) =
      Nat.card (AbsoluteInterval a (directSumPermutation a p) (A+r)) +
        n*Nat.card (PatternDownsetAt p r) := by
  rw [← Nat.card_congr (repeatedInterval_rank_equiv hAK hA ha hp hr hrK),
    Nat.card_sum,LaterOmissionData,Nat.card_prod,
    ← Nat.card_congr (finSuccAboveEquiv (0 : Fin (n+1))),Nat.card_fin]

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonWrittenRank.lean =====
section
namespace McNamaraSteingrimsson

abbrev writtenShortLength := Fintype.card (LayerPosition alphaCaseWord)+1
abbrev writtenLongLength := Fintype.card (LayerPosition piCaseWord)+1

theorem writtenShortLength_eq : writtenShortLength=42 := by
  change Fintype.card (LayerPosition alphaCaseWord)+1=42
  rw [card_layerPosition,alpha_weight]

theorem writtenLongLength_eq : writtenLongLength=67 := by
  change Fintype.card (LayerPosition piCaseWord)+1=67
  rw [card_layerPosition,pi_weight]

noncomputable def writtenShort : Equiv.Perm (Fin writtenShortLength) :=
  pointedPermutation (layerPermutation alphaCaseWord)

noncomputable def writtenLong : Equiv.Perm (Fin writtenLongLength) :=
  pointedPermutation (layerPermutation piCaseWord)

theorem writtenShort_lt_long : writtenShortLength< writtenLongLength := by
  rw [writtenShortLength_eq,writtenLongLength_eq]
  decide

/-- The rank of the literal closed interval is the cardinality of its
set of intermediate permutations of the specified absolute length. -/
noncomputable def writtenRankCard (r : ℕ) : ℕ :=
  Nat.card (AbsoluteInterval
    (repeatedPattern 1627 writtenShort writtenLong writtenShort_lt_long.le)
    (repeatedPattern 1628 writtenShort writtenLong writtenShort_lt_long.le)
    (writtenShortLength+1627*writtenLongLength+r))

theorem writtenRankCard_convolution (r : ℕ) (hr : 42≤ r) (hrK : r<67) :
    writtenRankCard r=1628*Nat.card (PatternDownsetAt writtenLong r) +
      ∑ k : Fin writtenShortLength,
        Nat.card (PatternDownsetAt writtenShort k.val) * Nat.choose 25 (r-k.val) := by
  have hA : 0< writtenShortLength := by rw [writtenShortLength_eq]; decide
  have hr' : 0< r := by omega
  have hrK' : r< writtenLongLength := by rwa [writtenLongLength_eq]
  have he := repeatedInterval_rank_count (a := writtenShort) (p := writtenLong) (n := 1627)
    writtenShort_lt_long hA (pointed_beginsWithMaximum _) (pointed_beginsWithMaximum _) hr' hrK'
  change writtenRankCard r = _ at he
  have ht := twoSummand_rank_count (a := alphaCaseWord) (b := piCaseWord) (by decide) hr'
  change Nat.card (AbsoluteInterval writtenShort (directSumPermutation writtenShort writtenLong)
    (writtenShortLength+r)) =
    Nat.card (PatternDownsetAt writtenLong r) + ∑ k : Fin writtenShortLength,
      Nat.card (PatternDownsetAt writtenShort k.val) *
        Nat.card (AbsoluteInterval writtenShort writtenLong (writtenShortLength+r-k.val)) at ht
  rw [he,ht]
  have hw (k : Fin writtenShortLength) :
      Nat.card (AbsoluteInterval writtenShort writtenLong (writtenShortLength+r-k.val)) =
        Nat.choose 25 (r-k.val) := by
    have hk : k.val<42 := k.isLt.trans_le writtenShortLength_eq.le
    have H : writtenShortLength+r-k.val=(41+(r-k.val))+1 := by
      have ha := writtenShortLength_eq
      omega
    rw [H]
    exact pointedWrittenEndpoints_rankCount (r-k.val)
  simp_rw [hw]
  ring

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonBinomialRow.lean =====
section
namespace McNamaraSteingrimsson

/-- The row is checked by recurrence identities and small arithmetic,
without reducing the recursive definition of `Nat.choose`. -/
theorem choose25_0 : Nat.choose 25 0 = 1 := Nat.choose_zero_right 25

theorem choose25_1 : Nat.choose 25 1 = 25 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 1) (by decide)
  calc
    Nat.choose 25 1 * 1 = Nat.choose 25 0 * (25 - 0) :=
      Nat.choose_succ_right_eq 25 0
    _ = 25 * 1 := by
      rw [choose25_0]

theorem choose25_2 : Nat.choose 25 2 = 300 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 2) (by decide)
  calc
    Nat.choose 25 2 * 2 = Nat.choose 25 1 * (25 - 1) :=
      Nat.choose_succ_right_eq 25 1
    _ = 300 * 2 := by
      rw [choose25_1]

theorem choose25_3 : Nat.choose 25 3 = 2300 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 3) (by decide)
  calc
    Nat.choose 25 3 * 3 = Nat.choose 25 2 * (25 - 2) :=
      Nat.choose_succ_right_eq 25 2
    _ = 2300 * 3 := by
      rw [choose25_2]

theorem choose25_4 : Nat.choose 25 4 = 12650 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 4) (by decide)
  calc
    Nat.choose 25 4 * 4 = Nat.choose 25 3 * (25 - 3) :=
      Nat.choose_succ_right_eq 25 3
    _ = 12650 * 4 := by
      rw [choose25_3]

theorem choose25_5 : Nat.choose 25 5 = 53130 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 5) (by decide)
  calc
    Nat.choose 25 5 * 5 = Nat.choose 25 4 * (25 - 4) :=
      Nat.choose_succ_right_eq 25 4
    _ = 53130 * 5 := by
      rw [choose25_4]

theorem choose25_6 : Nat.choose 25 6 = 177100 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 6) (by decide)
  calc
    Nat.choose 25 6 * 6 = Nat.choose 25 5 * (25 - 5) :=
      Nat.choose_succ_right_eq 25 5
    _ = 177100 * 6 := by
      rw [choose25_5]

theorem choose25_7 : Nat.choose 25 7 = 480700 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 7) (by decide)
  calc
    Nat.choose 25 7 * 7 = Nat.choose 25 6 * (25 - 6) :=
      Nat.choose_succ_right_eq 25 6
    _ = 480700 * 7 := by
      rw [choose25_6]

theorem choose25_8 : Nat.choose 25 8 = 1081575 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 8) (by decide)
  calc
    Nat.choose 25 8 * 8 = Nat.choose 25 7 * (25 - 7) :=
      Nat.choose_succ_right_eq 25 7
    _ = 1081575 * 8 := by
      rw [choose25_7]

theorem choose25_9 : Nat.choose 25 9 = 2042975 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 9) (by decide)
  calc
    Nat.choose 25 9 * 9 = Nat.choose 25 8 * (25 - 8) :=
      Nat.choose_succ_right_eq 25 8
    _ = 2042975 * 9 := by
      rw [choose25_8]

theorem choose25_10 : Nat.choose 25 10 = 3268760 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 10) (by decide)
  calc
    Nat.choose 25 10 * 10 = Nat.choose 25 9 * (25 - 9) :=
      Nat.choose_succ_right_eq 25 9
    _ = 3268760 * 10 := by
      rw [choose25_9]

theorem choose25_11 : Nat.choose 25 11 = 4457400 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 11) (by decide)
  calc
    Nat.choose 25 11 * 11 = Nat.choose 25 10 * (25 - 10) :=
      Nat.choose_succ_right_eq 25 10
    _ = 4457400 * 11 := by
      rw [choose25_10]

theorem choose25_12 : Nat.choose 25 12 = 5200300 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 12) (by decide)
  calc
    Nat.choose 25 12 * 12 = Nat.choose 25 11 * (25 - 11) :=
      Nat.choose_succ_right_eq 25 11
    _ = 5200300 * 12 := by
      rw [choose25_11]

theorem choose25_13 : Nat.choose 25 13 = 5200300 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 13) (by decide)
  calc
    Nat.choose 25 13 * 13 = Nat.choose 25 12 * (25 - 12) :=
      Nat.choose_succ_right_eq 25 12
    _ = 5200300 * 13 := by
      rw [choose25_12]

theorem choose25_14 : Nat.choose 25 14 = 4457400 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 14) (by decide)
  calc
    Nat.choose 25 14 * 14 = Nat.choose 25 13 * (25 - 13) :=
      Nat.choose_succ_right_eq 25 13
    _ = 4457400 * 14 := by
      rw [choose25_13]

theorem choose25_15 : Nat.choose 25 15 = 3268760 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 15) (by decide)
  calc
    Nat.choose 25 15 * 15 = Nat.choose 25 14 * (25 - 14) :=
      Nat.choose_succ_right_eq 25 14
    _ = 3268760 * 15 := by
      rw [choose25_14]

theorem choose25_16 : Nat.choose 25 16 = 2042975 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 16) (by decide)
  calc
    Nat.choose 25 16 * 16 = Nat.choose 25 15 * (25 - 15) :=
      Nat.choose_succ_right_eq 25 15
    _ = 2042975 * 16 := by
      rw [choose25_15]

theorem choose25_17 : Nat.choose 25 17 = 1081575 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 17) (by decide)
  calc
    Nat.choose 25 17 * 17 = Nat.choose 25 16 * (25 - 16) :=
      Nat.choose_succ_right_eq 25 16
    _ = 1081575 * 17 := by
      rw [choose25_16]

theorem choose25_18 : Nat.choose 25 18 = 480700 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 18) (by decide)
  calc
    Nat.choose 25 18 * 18 = Nat.choose 25 17 * (25 - 17) :=
      Nat.choose_succ_right_eq 25 17
    _ = 480700 * 18 := by
      rw [choose25_17]

theorem choose25_19 : Nat.choose 25 19 = 177100 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 19) (by decide)
  calc
    Nat.choose 25 19 * 19 = Nat.choose 25 18 * (25 - 18) :=
      Nat.choose_succ_right_eq 25 18
    _ = 177100 * 19 := by
      rw [choose25_18]

theorem choose25_20 : Nat.choose 25 20 = 53130 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 20) (by decide)
  calc
    Nat.choose 25 20 * 20 = Nat.choose 25 19 * (25 - 19) :=
      Nat.choose_succ_right_eq 25 19
    _ = 53130 * 20 := by
      rw [choose25_19]

theorem choose25_21 : Nat.choose 25 21 = 12650 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 21) (by decide)
  calc
    Nat.choose 25 21 * 21 = Nat.choose 25 20 * (25 - 20) :=
      Nat.choose_succ_right_eq 25 20
    _ = 12650 * 21 := by
      rw [choose25_20]

theorem choose25_22 : Nat.choose 25 22 = 2300 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 22) (by decide)
  calc
    Nat.choose 25 22 * 22 = Nat.choose 25 21 * (25 - 21) :=
      Nat.choose_succ_right_eq 25 21
    _ = 2300 * 22 := by
      rw [choose25_21]

theorem choose25_23 : Nat.choose 25 23 = 300 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 23) (by decide)
  calc
    Nat.choose 25 23 * 23 = Nat.choose 25 22 * (25 - 22) :=
      Nat.choose_succ_right_eq 25 22
    _ = 300 * 23 := by
      rw [choose25_22]

theorem choose25_24 : Nat.choose 25 24 = 25 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 24) (by decide)
  calc
    Nat.choose 25 24 * 24 = Nat.choose 25 23 * (25 - 23) :=
      Nat.choose_succ_right_eq 25 23
    _ = 25 * 24 := by
      rw [choose25_23]

theorem choose25_25 : Nat.choose 25 25 = 1 := by
  apply Nat.eq_of_mul_eq_mul_right (m := 25) (by decide)
  calc
    Nat.choose 25 25 * 25 = Nat.choose 25 24 * (25 - 24) :=
      Nat.choose_succ_right_eq 25 24
    _ = 1 * 25 := by
      rw [choose25_24]

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonBinomialValues.lean =====
section
namespace McNamaraSteingrimsson

def choose25Values : List ℤ :=
  [1,25,300,2300,12650,53130,177100,480700,1081575,2042975,3268760,4457400,
  5200300,5200300,4457400,3268760,2042975,1081575,480700,177100,53130,12650,
  2300,300,25,1]

theorem choose25_from_values (k : ℕ) : (Nat.choose 25 k : ℤ)=choose25Values.getD k 0 := by
  by_cases hk : k≤25
  · interval_cases k
    · rw [choose25_0]; decide
    · rw [choose25_1]; decide
    · rw [choose25_2]; decide
    · rw [choose25_3]; decide
    · rw [choose25_4]; decide
    · rw [choose25_5]; decide
    · rw [choose25_6]; decide
    · rw [choose25_7]; decide
    · rw [choose25_8]; decide
    · rw [choose25_9]; decide
    · rw [choose25_10]; decide
    · rw [choose25_11]; decide
    · rw [choose25_12]; decide
    · rw [choose25_13]; decide
    · rw [choose25_14]; decide
    · rw [choose25_15]; decide
    · rw [choose25_16]; decide
    · rw [choose25_17]; decide
    · rw [choose25_18]; decide
    · rw [choose25_19]; decide
    · rw [choose25_20]; decide
    · rw [choose25_21]; decide
    · rw [choose25_22]; decide
    · rw [choose25_23]; decide
    · rw [choose25_24]; decide
    · rw [choose25_25]; decide
  · have hlen : choose25Values.length≤ k := by
      change 26≤ k
      omega
    rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),List.getD_eq_getElem?_getD,List.getElem?_eq_none hlen]
    rfl


end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonRowAlgebra.lean =====
section
namespace McNamaraSteingrimsson

open Polynomial BigOperators

def addRows (p q : List ℤ) : List ℤ :=
  List.zipWithAll (fun a b => a.getD 0 + b.getD 0) p q

def subRows (p q : List ℤ) : List ℤ :=
  List.zipWithAll (fun a b => a.getD 0 - b.getD 0) p q

def mulRows : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p,q => addRows (q.map (a*·)) (0::mulRows p q)

theorem ofCoeffList_addRows (p q : List ℤ) :
    ofCoeffList (addRows p q) = ofCoeffList p + ofCoeffList q :=
  ofCoeffList_zipWithAll_add p q

theorem ofCoeffList_subRows (p q : List ℤ) :
    ofCoeffList (subRows p q) = ofCoeffList p - ofCoeffList q :=
  ofCoeffList_zipWithAll_sub p q

theorem ofCoeffList_mulRows (p q : List ℤ) :
    ofCoeffList (mulRows p q) = ofCoeffList p * ofCoeffList q := by
  induction p with
  | nil => simp [mulRows]
  | cons a p ih =>
    rw [mulRows,ofCoeffList_addRows,ofCoeffList_map_mul,ofCoeffList_zero_cons,
      ih,ofCoeffList_cons,add_mul,mul_assoc]

def rowState : List Bool → List ℤ × List ℤ
  | [] => ([1],[])
  | b::v =>
    let s := rowState v
    let t := if b then 0::0::s.1 else s.2
    (addRows (1::s.1) t,t)

theorem rowState_sound (v : List Bool) :
    ofCoeffList (rowState v).1 = layerPolynomial v ∧
      ofCoeffList (rowState v).2 = startsTwoPolynomial v := by
  induction v with
  | nil => simp [rowState,layerPolynomial_nil,startsTwoPolynomial_nil,ofCoeffList_cons]
  | cons b v ih =>
    have ht : ofCoeffList (rowState (b::v)).2 = startsTwoPolynomial (b::v) := by
      cases b
      · exact ih.2
      · rw [startsTwoPolynomial_true]
        change ofCoeffList (0::0::(rowState v).1)=_
        rw [ofCoeffList_zero_cons,ofCoeffList_zero_cons,ih.1,pow_two,mul_assoc]
    refine ⟨?_,ht⟩
    change ofCoeffList (addRows (1::(rowState v).1) (rowState (b::v)).2)=_
    rw [ofCoeffList_addRows,ofCoeffList_cons,C_1,ih.1,ht,layerPolynomial_cons]

def αWord : List Bool := (List.replicate 8 [false,false,false,true]).flatten ++ [false]
def πWord : List Bool := List.replicate 33 true

noncomputable def pointedLayerFormula (v : List Bool) : ℤ[X] :=
  (1+X)*layerPolynomial v-X-X^2

def pointedLayerRow (v : List Bool) : List ℤ :=
  subRows (mulRows [1,1] (rowState v).1) [0,1,1]

theorem ofCoeffList_pointedLayerRow (v : List Bool) :
    ofCoeffList (pointedLayerRow v)=pointedLayerFormula v := by
  rw [pointedLayerRow,ofCoeffList_subRows,ofCoeffList_mulRows,
    (rowState_sound v).1,pointedLayerFormula]
  simp [ofCoeffList_cons]
  ring

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonAlphaRowEarly.lean =====
section
namespace McNamaraSteingrimsson

open Polynomial BigOperators

private theorem alphaState0 : rowState [] =
    ([1], []) := by
  rfl

private theorem alphaState1 : rowState [false] =
    ([1, 1], []) := by
  rw [rowState,alphaState0]
  rfl

private theorem alphaState2 : rowState [true, false] =
    ([1, 1, 2, 1], [0, 0, 1, 1]) := by
  rw [rowState,alphaState1]
  rfl

private theorem alphaState3 : rowState [false, true, false] =
    ([1, 1, 2, 3, 1], [0, 0, 1, 1]) := by
  rw [rowState,alphaState2]
  rfl

private theorem alphaState4 : rowState [false, false, true, false] =
    ([1, 1, 2, 3, 3, 1], [0, 0, 1, 1]) := by
  rw [rowState,alphaState3]
  rfl

private theorem alphaState5 : rowState [false, false, false, true, false] =
    ([1, 1, 2, 3, 3, 3, 1], [0, 0, 1, 1]) := by
  rw [rowState,alphaState4]
  rfl

private theorem alphaState6 : rowState [true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 6, 6, 4, 1], [0, 0, 1, 1, 2, 3, 3, 3, 1]) := by
  rw [rowState,alphaState5]
  rfl

private theorem alphaState7 : rowState [false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 9, 9, 5, 1], [0, 0, 1, 1, 2, 3, 3, 3, 1]) := by
  rw [rowState,alphaState6]
  rfl

private theorem alphaState8 : rowState [false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 11, 12, 10, 5, 1], [0, 0, 1, 1, 2, 3, 3, 3, 1]) := by
  rw [rowState,alphaState7]
  rfl

private theorem alphaState9 : rowState [false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 11, 14, 13, 10, 5, 1], [0, 0, 1, 1, 2, 3, 3, 3, 1]) := by
  rw [rowState,alphaState8]
  rfl

private theorem alphaState10 : rowState [true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 19, 25, 27, 23, 15, 6, 1], [0, 0, 1, 1, 2, 3, 5, 8, 11, 14, 13, 10, 5, 1]) := by
  rw [rowState,alphaState9]
  rfl

private theorem alphaState11 : rowState [false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 30, 39, 40, 33, 20, 7, 1], [0, 0, 1, 1, 2, 3, 5, 8, 11, 14, 13, 10, 5, 1]) := by
  rw [rowState,alphaState10]
  rfl

private theorem alphaState12 : rowState [false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 32, 44, 52, 50, 38, 21, 7, 1], [0, 0, 1, 1, 2, 3, 5, 8, 11, 14, 13, 10, 5, 1]) := by
  rw [rowState,alphaState11]
  rfl

private theorem alphaState13 : rowState [false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 32, 46, 57, 62, 55, 39, 21, 7, 1], [0, 0, 1, 1, 2, 3, 5, 8, 11, 14, 13, 10, 5, 1]) := by
  rw [rowState,alphaState12]
  rfl

private theorem alphaState14 : rowState [true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 53, 78, 103, 119, 117, 94, 60, 28, 8, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 32, 46, 57, 62, 55, 39, 21, 7, 1]) := by
  rw [rowState,alphaState13]
  rfl

private theorem alphaState15 : rowState [false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 85, 124, 160, 181, 172, 133, 81, 35, 9, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 32, 46, 57, 62, 55, 39, 21, 7, 1]) := by
  rw [rowState,alphaState14]
  rfl

theorem alphaState16 : rowState [false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 87, 131, 181, 222, 236, 211, 154, 88, 36, 9, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 32, 46, 57, 62, 55, 39, 21, 7, 1]) := by
  rw [rowState,alphaState15]
  rfl

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonAlphaRow.lean =====
section
namespace McNamaraSteingrimsson

open Polynomial BigOperators

private theorem alphaState17 : rowState [false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 87, 133, 188, 243, 277, 275, 232, 161, 89, 36, 9, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 32, 46, 57, 62, 55, 39, 21, 7, 1]) := by
  rw [rowState,alphaState16]
  rfl

private theorem alphaState18 : rowState [true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 142, 220, 321, 431, 520, 552, 507, 393, 250, 125, 45, 10, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 87, 133, 188, 243, 277, 275, 232, 161, 89, 36, 9, 1]) := by
  rw [rowState,alphaState17]
  rfl

private theorem alphaState19 : rowState [false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 229, 353, 509, 674, 797, 827, 739, 554, 339, 161, 54, 11, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 87, 133, 188, 243, 277, 275, 232, 161, 89, 36, 9, 1]) := by
  rw [rowState,alphaState18]
  rfl

private theorem alphaState20 : rowState [false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 231, 362, 541, 752, 951, 1072, 1059, 900, 643, 375, 170, 55, 11, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 87, 133, 188, 243, 277, 275, 232, 161, 89, 36, 9, 1]) := by
  rw [rowState,alphaState19]
  rfl

private theorem alphaState21 : rowState [false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 231, 364, 550, 784, 1029, 1226, 1304, 1220, 989, 679, 384, 171, 55, 11, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 87, 133, 188, 243, 277, 275, 232, 161, 89, 36, 9, 1]) := by
  rw [rowState,alphaState20]
  rfl

private theorem alphaState22 : rowState [true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 375, 595, 914, 1334, 1813, 2255, 2530, 2524, 2209, 1668, 1063, 555, 226, 66, 12, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 231, 364, 550, 784, 1029, 1226, 1304, 1220, 989, 679, 384, 171, 55, 11, 1]) := by
  rw [rowState,alphaState21]
  rfl

private theorem alphaState23 : rowState [false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 606, 959, 1464, 2118, 2842, 3481, 3834, 3744, 3198, 2347, 1447, 726, 281, 77, 13, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 231, 364, 550, 784, 1029, 1226, 1304, 1220, 989, 679, 384, 171, 55, 11, 1]) := by
  rw [rowState,alphaState22]
  rfl

private theorem alphaState24 : rowState [false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 608, 970, 1509, 2248, 3147, 4068, 4785, 5054, 4733, 3877, 2731, 1618, 781, 292, 78, 13, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 231, 364, 550, 784, 1029, 1226, 1304, 1220, 989, 679, 384, 171, 55, 11, 1]) := by
  rw [rowState,alphaState23]
  rfl

private theorem alphaState25 : rowState [false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 608, 972, 1520, 2293, 3277, 4373, 5372, 6005, 6043, 5412, 4261, 2902, 1673, 792, 293, 78, 13, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 231, 364, 550, 784, 1029, 1226, 1304, 1220, 989, 679, 384, 171, 55, 11, 1]) := by
  rw [rowState,alphaState24]
  rfl

private theorem alphaState26 : rowState [true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 985, 1580, 2492, 3813, 5570, 7650, 9745, 11377, 12048, 11455, 9673, 7163, 4575, 2465, 1085, 371, 91, 14, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 608, 972, 1520, 2293, 3277, 4373, 5372, 6005, 6043, 5412, 4261, 2902, 1673, 792, 293, 78, 13, 1]) := by
  rw [rowState,alphaState25]
  rfl

private theorem alphaState27 : rowState [false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1593, 2552, 4012, 6106, 8847, 12023, 15117, 17382, 18091, 16867, 13934, 10065, 6248, 3257, 1378, 449, 104, 15, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 608, 972, 1520, 2293, 3277, 4373, 5372, 6005, 6043, 5412, 4261, 2902, 1673, 792, 293, 78, 13, 1]) := by
  rw [rowState,alphaState26]
  rfl

private theorem alphaState28 : rowState [false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1595, 2565, 4072, 6305, 9383, 13220, 17395, 21122, 23425, 23503, 21128, 16836, 11738, 7040, 3550, 1456, 462, 105, 15, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 608, 972, 1520, 2293, 3277, 4373, 5372, 6005, 6043, 5412, 4261, 2902, 1673, 792, 293, 78, 13, 1]) := by
  rw [rowState,alphaState27]
  rfl

private theorem alphaState29 : rowState [false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1595, 2567, 4085, 6365, 9582, 13756, 18592, 23400, 27165, 28837, 27764, 24030, 18509, 12530, 7333, 3628, 1469, 463, 105, 15, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 608, 972, 1520, 2293, 3277, 4373, 5372, 6005, 6043, 5412, 4261, 2902, 1673, 792, 293, 78, 13, 1]) := by
  rw [rowState,alphaState28]
  rfl

private theorem alphaState30 : rowState [true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2582, 4162, 6652, 10450, 15947, 23338, 32348, 41992, 50565, 56002, 56601, 51794, 42539, 31039, 19863, 10961, 5097, 1932, 568, 120, 16, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1595, 2567, 4085, 6365, 9582, 13756, 18592, 23400, 27165, 28837, 27764, 24030, 18509, 12530, 7333, 3628, 1469, 463, 105, 15, 1]) := by
  rw [rowState,alphaState29]
  rfl

private theorem alphaState31 : rowState [false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4177, 6729, 10737, 16815, 25529, 37094, 50940, 65392, 77730, 84839, 84365, 75824, 61048, 43569, 27196, 14589, 6566, 2395, 673, 135, 17, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1595, 2567, 4085, 6365, 9582, 13756, 18592, 23400, 27165, 28837, 27764, 24030, 18509, 12530, 7333, 3628, 1469, 463, 105, 15, 1]) := by
  rw [rowState,alphaState30]
  rfl

private theorem alphaState32 : rowState [false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4179, 6744, 10814, 17102, 26397, 39285, 55686, 74340, 92557, 106567, 112603, 108395, 94333, 73578, 50902, 30824, 16058, 7029, 2500, 688, 136, 17, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1595, 2567, 4085, 6365, 9582, 13756, 18592, 23400, 27165, 28837, 27764, 24030, 18509, 12530, 7333, 3628, 1469, 463, 105, 15, 1]) := by
  rw [rowState,alphaState31]
  rfl

private theorem alphaState33 : rowState [false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4179, 6746, 10829, 17179, 26684, 40153, 57877, 79086, 101505, 121394, 134331, 136633, 126904, 106863, 80911, 54530, 32293, 16521, 7134, 2515, 689, 136, 17, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1595, 2567, 4085, 6365, 9582, 13756, 18592, 23400, 27165, 28837, 27764, 24030, 18509, 12530, 7333, 3628, 1469, 463, 105, 15, 1]) := by
  rw [rowState,alphaState32]
  rfl

def alphaValues : List ℤ := [1, 1, 2, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6763, 10925, 17575, 28008, 43863, 66837, 98030, 136963, 180591, 222899, 255725, 270964, 263537, 233767, 187774, 135441, 86823, 48814, 23655, 9649, 3204, 825, 153, 18, 1]
theorem alphaValues_eq : pointedLayerRow αWord = alphaValues := by
  change subRows (mulRows [1,1] (rowState [false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false]).1) [0,1,1] = _
  rw [alphaState33]
  rfl

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonPiRowEarly.lean =====
section
namespace McNamaraSteingrimsson

open Polynomial BigOperators

private theorem piState0 : rowState [] =
    ([1], []) := by
  rfl

private theorem piState1 : rowState [true] =
    ([1, 1, 1], [0, 0, 1]) := by
  rw [rowState,piState0]
  rfl

private theorem piState2 : rowState [true, true] =
    ([1, 1, 2, 2, 1], [0, 0, 1, 1, 1]) := by
  rw [rowState,piState1]
  rfl

private theorem piState3 : rowState [true, true, true] =
    ([1, 1, 2, 3, 4, 3, 1], [0, 0, 1, 1, 2, 2, 1]) := by
  rw [rowState,piState2]
  rfl

private theorem piState4 : rowState [true, true, true, true] =
    ([1, 1, 2, 3, 5, 7, 7, 4, 1], [0, 0, 1, 1, 2, 3, 4, 3, 1]) := by
  rw [rowState,piState3]
  rfl

private theorem piState5 : rowState [true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 12, 14, 11, 5, 1], [0, 0, 1, 1, 2, 3, 5, 7, 7, 4, 1]) := by
  rw [rowState,piState4]
  rfl

private theorem piState6 : rowState [true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 20, 26, 25, 16, 6, 1], [0, 0, 1, 1, 2, 3, 5, 8, 12, 14, 11, 5, 1]) := by
  rw [rowState,piState5]
  rfl

private theorem piState7 : rowState [true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 33, 46, 51, 41, 22, 7, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 20, 26, 25, 16, 6, 1]) := by
  rw [rowState,piState6]
  rfl

private theorem piState8 : rowState [true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 54, 79, 97, 92, 63, 29, 8, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 33, 46, 51, 41, 22, 7, 1]) := by
  rw [rowState,piState7]
  rfl

private theorem piState9 : rowState [true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 88, 133, 176, 189, 155, 92, 37, 9, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 54, 79, 97, 92, 63, 29, 8, 1]) := by
  rw [rowState,piState8]
  rfl

private theorem piState10 : rowState [true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 143, 221, 309, 365, 344, 247, 129, 46, 10, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 88, 133, 176, 189, 155, 92, 37, 9, 1]) := by
  rw [rowState,piState9]
  rfl

private theorem piState11 : rowState [true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 232, 364, 530, 674, 709, 591, 376, 175, 56, 11, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 143, 221, 309, 365, 344, 247, 129, 46, 10, 1]) := by
  rw [rowState,piState10]
  rfl

private theorem piState12 : rowState [true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 376, 596, 894, 1204, 1383, 1300, 967, 551, 231, 67, 12, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 232, 364, 530, 674, 709, 591, 376, 175, 56, 11, 1]) := by
  rw [rowState,piState11]
  rfl

private theorem piState13 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 609, 972, 1490, 2098, 2587, 2683, 2267, 1518, 782, 298, 79, 13, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 376, 596, 894, 1204, 1383, 1300, 967, 551, 231, 67, 12, 1]) := by
  rw [rowState,piState12]
  rfl

private theorem piState14 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 986, 1581, 2462, 3588, 4685, 5270, 4950, 3785, 2300, 1080, 377, 92, 14, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 609, 972, 1490, 2098, 2587, 2683, 2267, 1518, 782, 298, 79, 13, 1]) := by
  rw [rowState,piState13]
  rfl

private theorem piState15 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1596, 2567, 4043, 6050, 8273, 9955, 10220, 8735, 6085, 3380, 1457, 469, 106, 15, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 986, 1581, 2462, 3588, 4685, 5270, 4950, 3785, 2300, 1080, 377, 92, 14, 1]) := by
  rw [rowState,piState14]
  rfl

theorem piState16 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2583, 4163, 6610, 10093, 14323, 18228, 20175, 18955, 14820, 9465, 4837, 1926, 575, 121, 16, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1596, 2567, 4043, 6050, 8273, 9955, 10220, 8735, 6085, 3380, 1457, 469, 106, 15, 1]) := by
  rw [rowState,piState15]
  rfl

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonPiRow.lean =====
section
namespace McNamaraSteingrimsson

open Polynomial BigOperators

private theorem piState17 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4180, 6746, 10773, 16703, 24416, 32551, 38403, 39130, 33775, 24285, 14302, 6763, 2501, 696, 137, 17, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2583, 4163, 6610, 10093, 14323, 18228, 20175, 18955, 14820, 9465, 4837, 1926, 575, 121, 16, 1]) := by
  rw [rowState,piState16]
  rfl

private theorem piState18 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6764, 10926, 17519, 27476, 41119, 56967, 70954, 77533, 72905, 58060, 38587, 21065, 9264, 3197, 833, 154, 18, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4180, 6746, 10773, 16703, 24416, 32551, 38403, 39130, 33775, 24285, 14302, 6763, 2501, 696, 137, 17, 1]) := by
  rw [rowState,piState17]
  rfl

private theorem piState19 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10945, 17690, 28445, 44995, 68595, 98086, 127921, 148487, 150438, 130965, 96647, 59652, 30329, 12461, 4030, 987, 172, 19, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6764, 10926, 17519, 27476, 41119, 56967, 70954, 77533, 72905, 58060, 38587, 21065, 9264, 3197, 833, 154, 18, 1]) := by
  rw [rowState,piState18]
  rfl

private theorem piState20 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17710, 28635, 46135, 73440, 113590, 166681, 226007, 276408, 298925, 281403, 227612, 156299, 89981, 42790, 16491, 5017, 1159, 191, 20, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10945, 17690, 28445, 44995, 68595, 98086, 127921, 148487, 150438, 130965, 96647, 59652, 30329, 12461, 4030, 987, 172, 19, 1]) := by
  rw [rowState,piState19]
  rfl

private theorem piState21 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28656, 46345, 74770, 119575, 187030, 280271, 392688, 502415, 575333, 580328, 509015, 383911, 246280, 132771, 59281, 21508, 6176, 1350, 211, 21, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17710, 28635, 46135, 73440, 113590, 166681, 226007, 276408, 298925, 281403, 227612, 156299, 89981, 42790, 16491, 5017, 1159, 191, 20, 1]) := by
  rw [rowState,piState20]
  rfl

private theorem piState22 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46367, 75001, 121115, 194345, 306605, 467301, 672959, 895103, 1077748, 1155661, 1089343, 892926, 630191, 379051, 192052, 80789, 27684, 7526, 1561, 232, 22, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28656, 46345, 74770, 119575, 187030, 280271, 392688, 502415, 575333, 580328, 509015, 383911, 246280, 132771, 59281, 21508, 6176, 1350, 211, 21, 1]) := by
  rw [rowState,piState21]
  rfl

private theorem piState23 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75024, 121368, 196116, 315460, 500950, 773906, 1140260, 1568062, 1972851, 2233409, 2245004, 1982269, 1523117, 1009242, 571103, 272841, 108473, 35210, 9087, 1793, 254, 23, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46367, 75001, 121115, 194345, 306605, 467301, 672959, 895103, 1077748, 1155661, 1089343, 892926, 630191, 379051, 192052, 80789, 27684, 7526, 1561, 232, 22, 1]) := by
  rw [rowState,piState22]
  rfl

private theorem piState24 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121392, 196392, 317484, 511576, 816410, 1274856, 1914166, 2708322, 3540913, 4206260, 4478413, 4227273, 3505386, 2532359, 1580345, 843944, 381314, 143683, 44297, 10880, 2047, 277, 24, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75024, 121368, 196116, 315460, 500950, 773906, 1140260, 1568062, 1972851, 2233409, 2245004, 1982269, 1523117, 1009242, 571103, 272841, 108473, 35210, 9087, 1793, 254, 23, 1]) := by
  rw [rowState,piState23]
  rfl

private theorem piState25 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196417, 317784, 513876, 829060, 1327986, 2091266, 3189022, 4622488, 6249235, 7747173, 8684673, 8705686, 7732659, 6037745, 4112704, 2424289, 1225258, 524997, 187980, 55177, 12927, 2324, 301, 25, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121392, 196392, 317484, 511576, 816410, 1274856, 1914166, 2708322, 3540913, 4206260, 4478413, 4227273, 3505386, 2532359, 1580345, 843944, 381314, 143683, 44297, 10880, 2047, 277, 24, 1]) := by
  rw [rowState,piState24]
  rfl

private theorem piState26 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317810, 514201, 831660, 1342936, 2157046, 3419252, 5280288, 7811510, 10871723, 13996408, 16431846, 17390359, 16438345, 13770404, 10150449, 6536993, 3649547, 1750255, 712977, 243157, 68104, 15251, 2625, 326, 26, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196417, 317784, 513876, 829060, 1327986, 2091266, 3189022, 4622488, 6249235, 7747173, 8684673, 8705686, 7732659, 6037745, 4112704, 2424289, 1225258, 524997, 187980, 55177, 12927, 2324, 301, 25, 1]) := by
  rw [rowState,piState25]
  rfl

private theorem piState27 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514228, 832011, 1345861, 2174596, 3499982, 5576298, 8699540, 13091798, 18683233, 24868131, 30428254, 33822205, 33828704, 30208749, 23920853, 16687442, 10186540, 5399802, 2463232, 956134, 311261, 83355, 17876, 2951, 352, 27, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317810, 514201, 831660, 1342936, 2157046, 3419252, 5280288, 7811510, 10871723, 13996408, 16431846, 17390359, 16438345, 13770404, 10150449, 6536993, 3649547, 1750255, 712977, 243157, 68104, 15251, 2625, 326, 26, 1]) := by
  rw [rowState,piState26]
  rfl

private theorem piState28 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832039, 1346239, 2177872, 3520457, 5674578, 9076280, 14275838, 21791338, 31775031, 43551364, 55296385, 64250459, 67650909, 64037453, 54129602, 40608295, 26873982, 15586342, 7863034, 3419366, 1267395, 394616, 101231, 20827, 3303, 379, 28, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514228, 832011, 1345861, 2174596, 3499982, 5576298, 8699540, 13091798, 18683233, 24868131, 30428254, 33822205, 33828704, 30208749, 23920853, 16687442, 10186540, 5399802, 2463232, 956134, 311261, 83355, 17876, 2951, 352, 27, 1]) := by
  rw [rowState,piState27]
  rfl

private theorem piState29 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832040, 1346268, 2178278, 3524111, 5698329, 9195035, 14750858, 23352118, 36067176, 53566369, 75326395, 98847749, 119546844, 131901368, 131688362, 118167055, 94737897, 67482277, 42460324, 23449376, 11282400, 4686761, 1662011, 495847, 122058, 24130, 3682, 407, 29, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832039, 1346239, 2177872, 3520457, 5674578, 9076280, 14275838, 21791338, 31775031, 43551364, 55296385, 64250459, 67650909, 64037453, 54129602, 40608295, 26873982, 15586342, 7863034, 3419366, 1267395, 394616, 101231, 20827, 3303, 379, 28, 1]) := by
  rw [rowState,piState28]
  rfl

private theorem piState30 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832040, 1346269, 2178308, 3524546, 5702389, 9222440, 14893364, 23945893, 38102976, 59419294, 89633545, 128892764, 174174144, 218394593, 251448212, 263589730, 249855417, 212904952, 162220174, 109942601, 65909700, 34731776, 15969161, 6348772, 2157858, 617905, 146188, 27812, 4089, 436, 30, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832040, 1346268, 2178278, 3524111, 5698329, 9195035, 14750858, 23352118, 36067176, 53566369, 75326395, 98847749, 119546844, 131901368, 131688362, 118167055, 94737897, 67482277, 42460324, 23449376, 11282400, 4686761, 1662011, 495847, 122058, 24130, 3682, 407, 29, 1]) := by
  rw [rowState,piState29]
  rfl

private theorem piState31 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832040, 1346269, 2178309, 3524577, 5702854, 9226935, 14924829, 24115804, 38839257, 62048869, 97522270, 149052839, 218526309, 303066908, 392568737, 469842805, 515037942, 513445147, 462760369, 375125126, 272162775, 175852301, 100641476, 50700937, 22317933, 8506630, 2775763, 764093, 174000, 31901, 4525, 466, 31, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832040, 1346269, 2178308, 3524546, 5702389, 9222440, 14893364, 23945893, 38102976, 59419294, 89633545, 128892764, 174174144, 218394593, 251448212, 263589730, 249855417, 212904952, 162220174, 109942601, 65909700, 34731776, 15969161, 6348772, 2157858, 617905, 146188, 27812, 4089, 436, 30, 1]) := by
  rw [rowState,piState30]
  rfl

private theorem piState32 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832040, 1346269, 2178309, 3524578, 5702886, 9227431, 14929789, 24151764, 39040633, 62955061, 100888126, 159571139, 246575109, 367579148, 521593217, 695635645, 862411542, 984880747, 1028483089, 976205516, 837885495, 647287901, 448015076, 276493777, 151342413, 73018870, 30824563, 11282393, 3539856, 938093, 205901, 36426, 4991, 497, 32, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832040, 1346269, 2178309, 3524577, 5702854, 9226935, 14924829, 24115804, 38839257, 62048869, 97522270, 149052839, 218526309, 303066908, 392568737, 469842805, 515037942, 513445147, 462760369, 375125126, 272162775, 175852301, 100641476, 50700937, 22317933, 8506630, 2775763, 764093, 174000, 31901, 4525, 466, 31, 1]) := by
  rw [rowState,piState31]
  rfl

private theorem piState33 : rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] =
    ([1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832040, 1346269, 2178309, 3524578, 5702887, 9227464, 14930317, 24157220, 39081553, 63192397, 101995694, 163843187, 260459265, 406146248, 614154257, 889172365, 1217228862, 1558047187, 1847292289, 2013363836, 2004688605, 1814091011, 1485173396, 1095302977, 724508853, 427836190, 224361283, 103843433, 42106956, 14822249, 4477949, 1143994, 242327, 41417, 5488, 529, 33, 1], [0, 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832040, 1346269, 2178309, 3524578, 5702886, 9227431, 14929789, 24151764, 39040633, 62955061, 100888126, 159571139, 246575109, 367579148, 521593217, 695635645, 862411542, 984880747, 1028483089, 976205516, 837885495, 647287901, 448015076, 276493777, 151342413, 73018870, 30824563, 11282393, 3539856, 938093, 205901, 36426, 4991, 497, 32, 1]) := by
  rw [rowState,piState32]
  rfl

def piValues : List ℤ := [1, 1, 2, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832040, 1346269, 2178309, 3524578, 5702887, 9227465, 14930351, 24157781, 39087537, 63238773, 102273950, 165188091, 265838881, 424302452, 666605513, 1020300505, 1503326622, 2106401227, 2775276049, 3405339476, 3860656125, 4018052441, 3818779616, 3299264407, 2580476373, 1819811830, 1152345043, 652197473, 328204716, 145950389, 56929205, 19300198, 5621943, 1386321, 283744, 46905, 6017, 562, 34, 1]
theorem piValues_eq : pointedLayerRow πWord = piValues := by
  change subRows (mulRows [1,1] (rowState [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]).1) [0,1,1] = _
  rw [piState33]
  rfl

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonLayerDownsetCount.lean =====
section
namespace McNamaraSteingrimsson

open Polynomial

def layerWordsAt (v : List Bool) (r : ℕ) : Finset (List Bool) :=
  (layerWords v).filter fun u => layerWeight u=r

theorem layerWordsAt_mem {v u : List Bool} {r : ℕ} :
    u∈layerWordsAt v r ↔ LayerSubword u v ∧ layerWeight u=r := by
  rw [layerWordsAt,Finset.mem_filter,mem_layerWords]

noncomputable def layerDownsetMap (v : List Bool) (r : ℕ) :
    ↥(layerWordsAt v r) → PatternDownsetAt (layerPermutation v) r := fun u =>
  let hu := layerWordsAt_mem.mp u.property
  let e := (card_layerPosition u.val).trans hu.2
  ⟨castPermutation e (layerPermutation u.val),
    (classicalPattern_cast_left e _ _).mpr (layerPermutation_pattern_iff_subword.mpr hu.1)⟩

/-- Every literal layered subpattern is represented by exactly one
weighted generalized subword, not one choice of embedding. -/
noncomputable def literalLayerDownsetEquiv (v : List Bool) (r : ℕ) :
    ↥(layerWordsAt v r) ≃ PatternDownsetAt (layerPermutation v) r := by
  refine Equiv.ofBijective (layerDownsetMap v r) ⟨?_,?_⟩
  · intro u w he
    apply Subtype.ext
    have hu := layerWordsAt_mem.mp u.property
    have hw := layerWordsAt_mem.mp w.property
    let eu := (card_layerPosition u.val).trans hu.2
    let ew := (card_layerPosition w.val).trans hw.2
    have hf : castPermutation eu (layerPermutation u.val) =
        castPermutation ew (layerPermutation w.val) := congrArg Subtype.val he
    have hf₁ := (classicalPattern_same_size_iff_eq _ _).mpr hf
    have hf₂ := (classicalPattern_same_size_iff_eq _ _).mpr hf.symm
    apply layerPermutation_distinct_of_pattern_both
    · exact (classicalPattern_cast_right ew _ _).mp ((classicalPattern_cast_left eu _ _).mp hf₁)
    · exact (classicalPattern_cast_right eu _ _).mp ((classicalPattern_cast_left ew _ _).mp hf₂)
  · intro p
    obtain ⟨u,hu,h₁,h₂⟩ := subpattern_of_layered_is_layered p.property
    have he : Fintype.card (LayerPosition u)=r :=
      le_antisymm (classicalPattern_size_le h₂) (classicalPattern_size_le h₁)
    let x : ↥(layerWordsAt v r) := ⟨u,layerWordsAt_mem.mpr
      ⟨hu,(card_layerPosition u).symm.trans he⟩⟩
    refine ⟨x,Subtype.ext ?_⟩
    change castPermutation he (layerPermutation u)=p.val
    exact (classicalPattern_same_size_iff_eq _ _).mp ((classicalPattern_cast_left he _ _).mpr h₂)

theorem layerPolynomial_coeff_wordsAt (v : List Bool) (r : ℕ) :
    (layerPolynomial v).coeff r=(layerWordsAt v r).card := by
  rw [layerPolynomial,generatingPolynomial,finsetSum_coeff]
  simp only [coeff_X_pow,layerWordsAt,Finset.sum_boole]
  have h : ((layerWords v).filter fun u => r=layerWeight u)=
      (layerWords v).filter (fun u => layerWeight u=r) := by
    ext u
    simp [eq_comm]
  rw [h]

/-- The generating polynomial coefficient equals the actual cardinality
of distinct length-r permutation patterns of the layered permutation. -/
theorem literalLayerDownset_count (v : List Bool) (r : ℕ) :
    (Nat.card (PatternDownsetAt (layerPermutation v) r) : ℤ) =
      (layerPolynomial v).coeff r := by
  rw [← Nat.card_congr (literalLayerDownsetEquiv v r),Nat.card_eq_fintype_card,Fintype.card_coe,
    layerPolynomial_coeff_wordsAt]

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonLayerFirstMax.lean =====
section
namespace McNamaraSteingrimsson

/-- A pattern starting at its maximum cannot use more than one layer
in a layered permutation, so its size is at most two here. -/
theorem layered_firstMaximum_pattern_size {m : ℕ} {v : List Bool}
    {p : Equiv.Perm (Fin (m+1))} (hp : BeginsWithMaximum p)
    (h : ClassicalPattern p (layerPermutation v)) : m+1≤2 := by
  obtain ⟨f,hf,ho⟩ := h
  let pos := codeRank (@posCode v) (posCode_inj v)
  let val := codeRank (@valCode v) (valCode_inj v)
  let z (i : Fin (m+1)) := pos.symm (f i)
  let k := (z 0).fst
  have hlabel (i : Fin (m+1)) : (z i).fst=k := by
    by_cases h0 : i=0
    · subst i
      rfl
    have hgt : 0 < i := Fin.pos_iff_ne_zero.mpr h0
    have hpr : pos (z 0)< pos (z i) := by
      simpa [z] using hf hgt
    have hpp : positionLT (z 0) (z i) :=
      (posCode_lt_iff _ _).mp ((codeRank_lt_iff _ _ _ _).mp hpr)
    rcases hpp with hlt|⟨he,_⟩
    · have hv : val (z 0)< val (z i) :=
        (codeRank_lt_iff _ _ _ _).mpr ((valCode_lt_iff _ _).mpr (Or.inl hlt))
      have he := (ho 0 i).mpr hv
      have hm := hp (0 : Fin (m+1)) rfl
      have hi := (p i).isLt
      change (p 0).val < (p i).val at he
      omega
    · exact he.symm
  let localIndex (i : Fin (m+1)) : Fin (sizedAt v k) :=
    ⟨(z i).snd.val,(z i).snd.isLt.trans_le (le_of_eq (congrArg (sizedAt v) (hlabel i)))⟩
  have hInj : Function.Injective localIndex := by
    intro i j he
    apply hf.injective
    apply pos.symm.injective
    change z i=z j
    have hs : (z i).fst=(z j).fst := (hlabel i).trans (hlabel j).symm
    have ht : (z i).snd.val=(z j).snd.val := congrArg Fin.val he
    rcases hzi : z i with ⟨a,ia⟩
    rcases hzj : z j with ⟨b,jb⟩
    rw [hzi,hzj] at hs ht
    cases hs
    exact congrArg (Sigma.mk a) (Fin.ext ht)
  have hsize : m+1≤ sizedAt v k := by
    simpa using Fintype.card_le_of_injective localIndex hInj
  exact hsize.trans (sizedAt_le_two v k)

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonPointedDownset.lean =====
section
namespace McNamaraSteingrimsson

theorem firstMaximum_of_selection {m n : ℕ} {p : Equiv.Perm (Fin (m+1))}
    {q : Equiv.Perm (Fin n)} (f : Fin (m+1)→Fin (n+1))
    (ho : ∀ i j, p i < p j ↔ pointedPermutation q (f i) < pointedPermutation q (f j))
    (h0 : f 0=0) :
    p 0=Fin.last m := by
  apply le_antisymm (Fin.le_last _)
  by_contra! ht
  have hb : p 0 < p (p.symm (Fin.last m)) := by rwa [Equiv.apply_symm_apply]
  have hc := (ho _ _).mp hb
  rw [h0,pointed_zero] at hc
  exact (not_lt_of_ge (Fin.le_last _)) hc

/-- A nonempty literal subpattern of a pointed layered permutation either
omits the maximum (and is layered) or starts with the maximum and has a
layered tail. Each tail word is a generalized subword of the host. -/
theorem pointedLayered_subpattern_cases {m : ℕ} {v : List Bool}
    {p : Equiv.Perm (Fin (m+1))}
    (h : ClassicalPattern p (pointedPermutation (layerPermutation v))) :
    (∃ w, LayerSubword w v ∧ ClassicalPattern p (layerPermutation w)
        ∧ ClassicalPattern (layerPermutation w) p) ∨
      (∃ w, LayerSubword w v ∧ ClassicalPattern p (pointedPermutation (layerPermutation w))
        ∧ ClassicalPattern (pointedPermutation (layerPermutation w)) p) := by
  obtain ⟨f,hf,ho⟩ := h
  by_cases h0 : f 0=0
  · apply Or.inr
    have hmax := firstMaximum_of_selection f ho h0
    have ht : ∀ i j,
        pointedPermutation (unpoint p hmax) i < pointedPermutation (unpoint p hmax) j ↔
          pointedPermutation (layerPermutation v) (f i) <
            pointedPermutation (layerPermutation v) (f j) := by
      simpa only [pointed_unpoint] using ho
    have hp := pointedPattern_project f hf ht h0
    obtain ⟨w,hw,hl,hr⟩ := subpattern_of_layered_is_layered hp
    refine ⟨w,hw,?_,?_⟩
    · simpa only [pointed_unpoint] using pointedPattern_lift hl
    · simpa only [pointed_unpoint] using pointedPattern_lift hr
  · apply Or.inl
    apply subpattern_of_layered_is_layered
    refine pointedPattern_omit f hf ho fun i => ?_
    exact Fin.pos_iff_ne_zero.mp ((Fin.pos_iff_ne_zero.mpr h0).trans_le (hf.monotone (Fin.zero_le i)))

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonPointedDownsetCount.lean =====
section
namespace McNamaraSteingrimsson

open Polynomial

theorem pointedPermutation_injective {n : ℕ} : Function.Injective (@pointedPermutation n) := by
  intro p q h
  apply Equiv.ext
  intro i
  have he := congrArg (fun x : Equiv.Perm (Fin (n+1)) => x i.succ) h
  simpa only [pointed_succ,Fin.castSucc_inj] using he

theorem classicalPattern_pointed_target_of_tail {m n : ℕ}
    {p : Equiv.Perm (Fin m)} {q : Equiv.Perm (Fin n)}
    (h : ClassicalPattern p q) : ClassicalPattern p (pointedPermutation q) := by
  obtain ⟨f,hf,ho⟩ := h
  refine ⟨fun i => (f i).succ,fun _ _ hij => Fin.succ_lt_succ_iff.mpr (hf hij),?_⟩
  intro i j
  simpa only [pointed_succ,Fin.castSucc_lt_castSucc_iff] using ho i j

/-- For patterns of length at least three, the middle pattern either
omits the leading maximum or retains it, and the two families of
literal permutations are disjoint. -/
noncomputable def literalPointedDownsetEquiv (v : List Bool) (m : ℕ) (hm : 2≤ m) :
    (PatternDownsetAt (layerPermutation v) (m+1) ⊕ PatternDownsetAt (layerPermutation v) m) ≃
      PatternDownsetAt (pointedPermutation (layerPermutation v)) (m+1) := by
  let f : (PatternDownsetAt (layerPermutation v) (m+1) ⊕
      PatternDownsetAt (layerPermutation v) m) →
        PatternDownsetAt (pointedPermutation (layerPermutation v)) (m+1) :=
    fun x => match x with
    | Sum.inl p => ⟨p.val,classicalPattern_pointed_target_of_tail p.property⟩
    | Sum.inr p => ⟨pointedPermutation p.val,pointedPattern_lift p.property⟩
  have hdis (p : PatternDownsetAt (layerPermutation v) (m+1))
      (q : PatternDownsetAt (layerPermutation v) m) :
      p.val≠pointedPermutation q.val := by
    intro he
    have hp : BeginsWithMaximum p.val := he.symm ▸ pointed_beginsWithMaximum q.val
    have hle := layered_firstMaximum_pattern_size hp p.property
    omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (p|p) (q|q) h
    · have hv := congrArg (fun z :
        PatternDownsetAt (pointedPermutation (layerPermutation v)) (m+1) => z.val) h
      exact congrArg Sum.inl (Subtype.ext hv)
    · exact (hdis p q (congrArg Subtype.val h)).elim
    · exact (hdis q p (congrArg Subtype.val h).symm).elim
    · exact congrArg Sum.inr (Subtype.ext (pointedPermutation_injective (congrArg Subtype.val h)))
  · intro x
    obtain ⟨g,hg,ho⟩ := x.property
    by_cases hz : g 0=0
    · have hm := firstMaximum_of_selection g ho hz
      let p := unpoint x.val hm
      have hep := pointed_unpoint x.val hm
      have hop : ∀ i j, pointedPermutation p i < pointedPermutation p j ↔
          pointedPermutation (layerPermutation v) (g i) < pointedPermutation (layerPermutation v) (g j) := by
        simpa only [p,hep] using ho
      exact ⟨Sum.inr ⟨p,pointedPattern_project g hg hop hz⟩,Subtype.ext hep⟩
    · have h := pointedPattern_omit g hg ho (fun i =>
        Fin.pos_iff_ne_zero.mp ((Fin.pos_iff_ne_zero.mpr hz).trans_le (hg.monotone (Fin.zero_le i))))
      exact ⟨Sum.inl ⟨x.val,h⟩,Subtype.ext rfl⟩

/-- These are the two row coefficients at every length relevant to
the three critical ranks; the small overlap corrections have degree below 3. -/
theorem literalPointedDownset_count_middle (v : List Bool) (m : ℕ) (hm : 2≤ m) :
    (Nat.card (PatternDownsetAt (pointedPermutation (layerPermutation v)) (m+1)) : ℤ) =
      ((1+X)*layerPolynomial v-X-X^2).coeff (m+1) := by
  rw [← Nat.card_congr (literalPointedDownsetEquiv v m hm),Nat.card_sum,Nat.cast_add,
    literalLayerDownset_count,literalLayerDownset_count,add_mul,one_mul]
  simp only [coeff_sub,coeff_add,coeff_X_mul,coeff_X,coeff_X_pow]
  have h0 : m≠0 := by omega
  have h2 : m+1≠2 := by omega
  simp [h0,h2]

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonActualRowsExplicit.lean =====
section
namespace McNamaraSteingrimsson
open Polynomial

/-- Identify the literal count with an explicitly computed row, without
unfolding the closed polynomial expression during rewriting. -/
theorem actual_pointed_downset_row (v : List Bool) (m : ℕ) (hm : 2≤ m) :
    (Nat.card (PatternDownsetAt (pointedPermutation (layerPermutation v)) (m+1)) : ℤ)=
      (pointedLayerRow v).getD (m+1) 0 := by
  have h₁ : (Nat.card (PatternDownsetAt (pointedPermutation (layerPermutation v)) (m+1)) : ℤ)=
      (pointedLayerFormula v).coeff (m+1) := literalPointedDownset_count_middle v m hm
  have h₂ := congrArg (fun p : ℤ[X] => p.coeff (m+1)) (ofCoeffList_pointedLayerRow v).symm
  have h₃ := coeff_ofCoeffList (pointedLayerRow v) (m+1)
  exact h₁.trans (h₂.trans h₃)

theorem alphaCaseWord_model : alphaCaseWord=αWord := rfl
theorem piCaseWord_model : piCaseWord=πWord := rfl

theorem actual_alpha_downset_row (r : ℕ) (hr : 3≤ r) :
    (Nat.card (PatternDownsetAt (pointedPermutation (layerPermutation alphaCaseWord)) r) : ℤ)=
      alphaValues.getD r 0 := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ,r=m+1 := ⟨r-1,by omega⟩
  subst r
  have h := actual_pointed_downset_row alphaCaseWord m (by omega)
  have hrow : pointedLayerRow alphaCaseWord=alphaValues :=
    (congrArg pointedLayerRow alphaCaseWord_model).trans alphaValues_eq
  exact h.trans (congrArg (fun l : List ℤ => l.getD (m+1) 0) hrow)

theorem actual_pi_downset_row (r : ℕ) (hr : 3≤ r) :
    (Nat.card (PatternDownsetAt (pointedPermutation (layerPermutation piCaseWord)) r) : ℤ)=
      piValues.getD r 0 := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ,r=m+1 := ⟨r-1,by omega⟩
  subst r
  have h := actual_pointed_downset_row piCaseWord m (by omega)
  have hrow : pointedLayerRow piCaseWord=piValues :=
    (congrArg pointedLayerRow piCaseWord_model).trans piValues_eq
  exact h.trans (congrArg (fun l : List ℤ => l.getD (m+1) 0) hrow)

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonRankRows.lean =====
section

end

-- ===== from lean/Conjectures/McNamaraSteingrimssonWrittenRankEval.lean =====
section
namespace McNamaraSteingrimsson

def writtenRankNum (r : ℕ) : ℤ :=
  1628*piValues.getD r 0 +
    ((List.range 42).map (fun k => alphaValues.getD k 0 * choose25Values.getD (r-k) 0)).sum

private theorem list_sum_range (f : ℕ→ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range n,f k)=((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ,List.range_succ,ih]

theorem writtenRankCard_exact_arithmetic (r : ℕ) (hr : 42≤ r) (hrK : r<67) :
    (writtenRankCard r : ℤ)=writtenRankNum r := by
  rw [writtenRankCard_convolution r hr hrK,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
  rw [show (Nat.card (PatternDownsetAt writtenLong r) : ℤ)=piValues.getD r 0 from
    actual_pi_downset_row r (by omega)]
  unfold writtenRankNum
  push_cast
  congr 1
  calc
    (∑ k : Fin writtenShortLength,
      (Nat.card (PatternDownsetAt writtenShort k.val) : ℤ) * (Nat.choose 25 (r-k.val) : ℤ)) =
        ∑ k : Fin writtenShortLength,alphaValues.getD k.val 0 * choose25Values.getD (r-k.val) 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : 3≤ k.val
      · rw [show (Nat.card (PatternDownsetAt writtenShort k.val) : ℤ)=alphaValues.getD k.val 0 from
          actual_alpha_downset_row k.val hk,choose25_from_values]
      · have hz : Nat.choose 25 (r-k.val)=0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [← choose25_from_values,hz]
        simp
    _ = ∑ k ∈ Finset.range writtenShortLength,alphaValues.getD k 0 * choose25Values.getD (r-k) 0 :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        alphaValues.getD k 0 * choose25Values.getD (r-k) 0) writtenShortLength
    _ = _ := by rw [writtenShortLength_eq,list_sum_range]

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonRanksExact.lean =====
section
namespace McNamaraSteingrimsson

theorem writtenRankNum_44 : writtenRankNum 44=8598793292661 := by decide
theorem writtenRankNum_45 : writtenRankNum 45=8598464986146 := by decide
theorem writtenRankNum_46 : writtenRankNum 46=8599053474845 := by decide

theorem writtenRankCard_44 : writtenRankCard 44=8598793292661 := by
  have h := (writtenRankCard_exact_arithmetic 44 (by decide) (by decide)).trans writtenRankNum_44
  exact_mod_cast h

theorem writtenRankCard_45 : writtenRankCard 45=8598464986146 := by
  have h := (writtenRankCard_exact_arithmetic 45 (by decide) (by decide)).trans writtenRankNum_45
  exact_mod_cast h

theorem writtenRankCard_46 : writtenRankCard 46=8599053474845 := by
  have h := (writtenRankCard_exact_arithmetic 46 (by decide) (by decide)).trans writtenRankNum_46
  exact_mod_cast h

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonLiteralInterval.lean =====
section
namespace McNamaraSteingrimsson

/-- Distinct permutations in one rank of the closed classical pattern
interval. This is a subtype of permutations, not a subtype of occurrences. -/
def IntervalRank {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) (r : ℕ) :=
  {x : Equiv.Perm (Fin (m+r)) // ClassicalPattern p x ∧ ClassicalPattern x q}

noncomputable def intervalRankCard {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n))
    (r : ℕ) : ℕ :=
  Nat.card (IntervalRank p q r)

/-- Weak unimodality, with adjacent equalities permitted on either side of a mode. -/
def IsRankUnimodal (a : ℕ→ℕ) (d : ℕ) : Prop :=
  ∃ peak : ℕ, peak ≤ d ∧ (∀ i < peak, a i ≤ a (i+1)) ∧
    ∀ i : ℕ, peak ≤ i → i < d → a (i+1) ≤ a i

theorem rank_dip_not_unimodal {a : ℕ→ℕ} {r d : ℕ} (hr : r+2≤ d)
    (hL : a (r+1)< a r) (hR : a (r+1)< a (r+2)) :
    ¬IsRankUnimodal a d := by
  rintro ⟨peak,hpeak,hinc,hdec⟩
  by_cases h : r< peak
  · exact (not_le_of_gt hL) (hinc r h)
  · exact (not_le_of_gt hR) (hdec (r+1) (by omega) (by omega))

def orderedSumPower {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (t : ℕ) → Equiv.Perm (Fin (t*n))
  | 0 => Equiv.refl _
  | t+1 => (Nat.succ_mul t n).symm ▸ directSumPermutation (orderedSumPower p t) p

theorem source_rank_dip {m : ℕ} {p : Equiv.Perm (Fin m)}
    {q : Equiv.Perm (Fin (m+67))}
    (h44 : intervalRankCard p q 44=8598793292661)
    (h45 : intervalRankCard p q 45=8598464986146)
    (h46 : intervalRankCard p q 46=8599053474845) :
    ¬IsRankUnimodal (intervalRankCard p q) 67 := by
  apply rank_dip_not_unimodal (r := 44) (by decide)
  · rw [h44,h45]
    decide
  · rw [h45,h46]
    decide

end McNamaraSteingrimsson
end

-- ===== from lean/Conjectures/McNamaraSteingrimssonRankUnimodalityFalse.lean =====
section
namespace McNamaraSteingrimsson

theorem repeatedEndpoints_comparable {n A K : ℕ} (a : Equiv.Perm (Fin A))
    (p : Equiv.Perm (Fin K)) (hAK : A≤ K) :
    ClassicalPattern (repeatedPattern n a p hAK) (repeatedPattern (n+1) a p hAK) := by
  let miss : Fin (n+1) := 0
  apply classicalPattern_of_block_matches
    (repeatedWidths_le hAK) (repeatedWidths_le hAK) (repeatedOrders a p) (repeatedOrders a p)
    (skipBlockLabel miss) (skipBlockLabel_strictMono miss)
  intro i
  refine Fin.cases (motive := fun i => ClassicalPattern (repeatedOrders (n := n) a p i)
    (repeatedOrders (n := n+1) a p (skipBlockLabel miss i)))
    ((classicalPattern_same_size_iff_eq a a).mpr rfl)
    (fun j => (classicalPattern_same_size_iff_eq p p).mpr rfl) i

noncomputable def writtenSigma :=
  repeatedPattern 1627 writtenShort writtenLong writtenShort_lt_long.le

noncomputable def writtenTau :=
  repeatedPattern 1628 writtenShort writtenLong writtenShort_lt_long.le

theorem writtenRankCard_eq_intervalRankCard (r : ℕ) :
    intervalRankCard writtenSigma writtenTau r=writtenRankCard r := by
  change Nat.card (AbsoluteInterval writtenSigma writtenTau
    (Fintype.card (BlockPosition (repeatedWidths 1627 writtenShortLength writtenLongLength))+r))=_
  exact congrArg (fun m => Nat.card (AbsoluteInterval writtenSigma writtenTau (m+r)))
    (cardinal_repeatedBlocks 1627 writtenShortLength writtenLongLength)

/-- The literal classical permutation interval from the written
counterexample has a strict dip between ranks 44 and 46. -/
theorem writtenInterval_not_rankUnimodal :
    ClassicalPattern writtenSigma writtenTau ∧
    intervalRankCard writtenSigma writtenTau 44=8598793292661 ∧
    intervalRankCard writtenSigma writtenTau 45=8598464986146 ∧
    intervalRankCard writtenSigma writtenTau 46=8599053474845 ∧
    ¬IsRankUnimodal (intervalRankCard writtenSigma writtenTau) 67 := by
  have h44 := (writtenRankCard_eq_intervalRankCard 44).trans writtenRankCard_44
  have h45 := (writtenRankCard_eq_intervalRankCard 45).trans writtenRankCard_45
  have h46 := (writtenRankCard_eq_intervalRankCard 46).trans writtenRankCard_46
  refine ⟨repeatedEndpoints_comparable _ _ _,h44,h45,h46,?_⟩
  apply rank_dip_not_unimodal (r := 44) (by decide)
  · rw [h44,h45]
    decide
  · rw [h45,h46]
    decide

/-- Counterexample to interval rank-unimodality in the classical permutation
pattern poset, in the original all-finite-interval formulation. -/
theorem mcnamaraSteingrimsson_interval_rank_unimodality_false :
    ¬∀ (m n : ℕ) (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)),
      ClassicalPattern p q → IsRankUnimodal (intervalRankCard p q) (n-m) := by
  intro h
  let m := Fintype.card (BlockPosition (repeatedWidths 1627 writtenShortLength writtenLongLength))
  let n := Fintype.card (BlockPosition (repeatedWidths 1628 writtenShortLength writtenLongLength))
  have hf := h m n writtenSigma writtenTau writtenInterval_not_rankUnimodal.1
  obtain ⟨hm,hn⟩ := written_repeated_endpoint_sizes
  have hd : n-m=67 := (congrArg₂ Nat.sub hn hm).trans (show 109118-109051=67 from rfl)
  exact writtenInterval_not_rankUnimodal.2.2.2.2
    ((congrArg (fun d => IsRankUnimodal (intervalRankCard writtenSigma writtenTau) d) hd).mp hf)

end McNamaraSteingrimsson
end

/-! ## Bridge to the platform statement (new for this port) -/



open Prove2MePatternRankUnimodality

/-! ## Bridge between the platform's list encoding and permutations of `Fin n` (new for this port) -/

namespace RDBridge

/-- The one-line notation of a permutation of `Fin n`, as a list of natural numbers. -/
def toList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn (fun i => (σ i : ℕ))

@[simp] theorem length_toList {n : ℕ} (σ : Equiv.Perm (Fin n)) : (toList σ).length = n := by
  simp [toList]

theorem isPermutation_toList {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsPermutation (toList σ) := by
  unfold IsPermutation
  rw [length_toList, List.perm_ext_iff_of_nodup]
  · intro x
    simp only [toList, List.mem_ofFn, List.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact (σ i).isLt
    · intro hx
      exact ⟨σ.symm ⟨x, hx⟩, by simp⟩
  · exact List.nodup_ofFn.mpr (Fin.val_injective.comp σ.injective)
  · exact List.nodup_range

theorem toList_injective {n : ℕ} : Function.Injective (@toList n) := by
  intro σ τ h
  have h' := List.ofFn_injective h
  exact Equiv.ext fun i => Fin.ext (congrFun h' i)

/-- Classical containment of permutations of `Fin m` in permutations of `Fin n` (the same
definition as the source's `ClassicalPattern`). -/
def CP {m n : ℕ} (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin m → Fin n, StrictMono f ∧ ∀ i j, a i<a j ↔ b (f i)<b (f j)

theorem get_toList {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (toList σ).length) :
    (toList σ).get k = (σ (Fin.cast (length_toList σ) k) : ℕ) := by
  rw [List.get_eq_getElem]
  simp only [toList, List.getElem_ofFn]
  rfl

theorem pattern_toList {m n : ℕ} (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) :
    Pattern (toList a) (toList b) ↔ CP a b := by
  have ha := length_toList a
  have hb := length_toList b
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨fun i => Fin.cast hb (f (Fin.cast ha.symm i)), ?_, ?_⟩
    · intro i j hij
      exact hf hij
    · intro i j
      have := h (Fin.cast ha.symm i) (Fin.cast ha.symm j)
      rw [get_toList, get_toList, get_toList, get_toList] at this
      simp only [Fin.cast_cast, Fin.cast_eq_self] at this
      exact this
  · rintro ⟨f, hf, h⟩
    refine ⟨fun i => Fin.cast hb.symm (f (Fin.cast ha i)), ?_, ?_⟩
    · intro i j hij
      exact hf hij
    · intro i j
      have := h (Fin.cast ha i) (Fin.cast ha j)
      rw [get_toList, get_toList, get_toList, get_toList]
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      exact this

theorem exists_perm_of_isPermutation (v : List ℕ) (N : ℕ) (hlen : v.length = N)
    (hv : IsPermutation v) : ∃ x : Equiv.Perm (Fin N), toList x = v := by
  have hlt : ∀ (k : ℕ) (hk : k < v.length), v[k] < N := by
    intro k hk
    have hm : v[k] ∈ List.range v.length := (List.Perm.mem_iff hv).mp (List.getElem_mem hk)
    rw [List.mem_range] at hm
    omega
  have hnd : v.Nodup := (List.Perm.nodup_iff hv).mpr List.nodup_range
  let f : Fin N → Fin N := fun i => ⟨v[i.val]'(by omega), hlt _ _⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h1 : v[i.val]'(by omega) = v[j.val]'(by omega) := congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    simp [toList, f]

theorem rankCount_toList {m n : ℕ} (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) (r : ℕ) :
    rankCount (toList a) (toList b) r =
      Nat.card {x : Equiv.Perm (Fin (m + r)) // CP a x ∧ CP x b} := by
  unfold rankCount
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x => ⟨toList x.1, isPermutation_toList _, by simp,
    (pattern_toList _ _).2 x.2.1, (pattern_toList _ _).2 x.2.2⟩) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (toList_injective (congrArg Subtype.val h))
  · rintro ⟨v, hv, hlen, h1, h2⟩
    have hlen' : v.length = m + r := by simpa using hlen
    obtain ⟨x, hx⟩ := exists_perm_of_isPermutation v (m + r) hlen' hv
    refine ⟨⟨x, (pattern_toList _ _).1 (by rw [hx]; exact h1),
      (pattern_toList _ _).1 (by rw [hx]; exact h2)⟩, ?_⟩
    exact Subtype.ext hx

/-! ### Uniqueness of order isomorphisms onto `Fin N` -/

theorem equiv_eq_of_lt_iff {α : Type*} {N : ℕ} (r : α → α → Prop) (φ ψ : α ≃ Fin N)
    (hφ : ∀ a b, φ a < φ b ↔ r a b) (hψ : ∀ a b, ψ a < ψ b ↔ r a b) : φ = ψ := by
  let χ : Fin N ≃ Fin N := φ.symm.trans ψ
  have hχ : ∀ x y, χ x < χ y ↔ x < y := by
    intro x y
    have h1 := hψ (φ.symm x) (φ.symm y)
    have h2 := hφ (φ.symm x) (φ.symm y)
    simp only [Equiv.apply_symm_apply] at h2
    simp only [χ, Equiv.trans_apply]
    exact h1.trans h2.symm
  let o : Fin N ≃o Fin N := ⟨χ, fun {x y} => by
    simp only [← not_lt]
    exact not_congr (hχ y x)⟩
  have ho : o = OrderIso.refl _ := Subsingleton.elim _ _
  have h1 : χ = Equiv.refl (Fin N) := congrArg RelIso.toEquiv ho
  apply Equiv.ext
  intro a
  have h2 := congrArg (fun e : Fin N ≃ Fin N => e (φ a)) h1
  simp only [χ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply] at h2
  exact h2.symm

/-! ### Left-folded direct sums of blocks -/

/-- Offset of block `i`: the total length of the blocks before it. -/
def off {s : ℕ} (w : Fin s → ℕ) (i : Fin s) : ℕ := ∑ j : Fin s, if j < i then w j else 0

theorem off_castSucc {s : ℕ} (w : Fin (s + 1) → ℕ) (i : Fin s) :
    off w i.castSucc = off (fun j => w j.castSucc) i := by
  unfold off
  rw [Fin.sum_univ_castSucc]
  have hl : ¬ (Fin.last s < i.castSucc) := not_lt.mpr (Fin.castSucc_lt_last i).le
  simp [Fin.castSucc_lt_castSucc_iff, hl]

theorem off_last {s : ℕ} (w : Fin (s + 1) → ℕ) :
    off w (Fin.last s) = ∑ j : Fin s, w j.castSucc := by
  unfold off
  rw [Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last]

theorem off_add_le {s : ℕ} (w : Fin s → ℕ) {i j : Fin s} (h : i < j) : off w i + w i ≤ off w j := by
  unfold off
  have : (∑ k : Fin s, if k < i then w k else 0) + w i
      = ∑ k : Fin s, ((if k < i then w k else 0) + if k = i then w k else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [this]
  apply Finset.sum_le_sum
  intro k _
  by_cases h1 : k < i
  · have h2 : k < j := lt_trans h1 h
    have h3 : k ≠ i := ne_of_lt h1
    simp [h1, h2, h3]
  · by_cases h3 : k = i
    · subst h3
      simp [h]
    · simp [h1, h3]

theorem off_add_le_sum {s : ℕ} (w : Fin s → ℕ) (i : Fin s) : off w i + w i ≤ ∑ j, w j := by
  unfold off
  have : (∑ k : Fin s, if k < i then w k else 0) + w i
      = ∑ k : Fin s, ((if k < i then w k else 0) + if k = i then w k else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [this]
  apply Finset.sum_le_sum
  intro k _
  by_cases h1 : k < i
  · have h3 : k ≠ i := ne_of_lt h1
    simp [h1, h3]
  · by_cases h3 : k = i
    · subst h3
      simp
    · simp [h1, h3]

/-- The folded list of the blocks `g i`. -/
def dsum {s : ℕ} (w : Fin s → ℕ) (g : (i : Fin s) → Fin (w i) → ℕ) : List ℕ :=
  (List.ofFn fun i => List.ofFn (g i)).foldl directSum []

theorem length_directSum (p q : List ℕ) : (directSum p q).length = p.length + q.length := by
  simp [directSum]

theorem dsum_spec : ∀ (s : ℕ) (w : Fin s → ℕ) (g : (i : Fin s) → Fin (w i) → ℕ),
    (dsum w g).length = ∑ i, w i ∧
    ∀ (i : Fin s) (t : Fin (w i)), (dsum w g)[off w i + t]? = some (off w i + g i t) := by
  intro s
  induction s with
  | zero =>
    intro w g
    refine ⟨by simp [dsum], fun i => i.elim0⟩
  | succ s ih =>
    intro w g
    obtain ⟨ih1, ih2⟩ := ih (fun j => w j.castSucc) (fun j => g j.castSucc)
    have hd : dsum w g = directSum (dsum (fun j => w j.castSucc) (fun j => g j.castSucc))
        (List.ofFn (g (Fin.last s))) := by
      unfold dsum
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
      rfl
    rw [hd]
    refine ⟨?_, ?_⟩
    · rw [length_directSum, ih1, List.length_ofFn, Fin.sum_univ_castSucc]
    · intro i
      induction i using Fin.lastCases with
      | last =>
        intro t
        rw [off_last]
        unfold directSum
        rw [List.getElem?_append_right (by omega), List.getElem?_map]
        have h3 : ∑ j : Fin s, w j.castSucc + (t : ℕ) -
            (dsum (fun j => w j.castSucc) (fun j => g j.castSucc)).length = t := by omega
        rw [h3, List.getElem?_ofFn]
        simp [ih1]
      | cast i =>
        intro t
        rw [off_castSucc]
        unfold directSum
        have hb : off (fun j => w j.castSucc) i + t <
            (dsum (fun j => w j.castSucc) (fun j => g j.castSucc)).length := by
          have := off_add_le_sum (fun j => w j.castSucc) i
          have := t.isLt
          omega
        rw [List.getElem?_append_left hb]
        exact ih2 i t

theorem off_lt_sum {s : ℕ} (w : Fin s → ℕ) (i : Fin s) (t : Fin (w i)) : off w i + t < ∑ j, w j := by
  have := off_add_le_sum w i
  have := t.isLt
  omega

/-- Lexicographic position code on block positions. -/
theorem off_lt_iff {s : ℕ} (w : Fin s → ℕ) (a b : Σ i : Fin s, Fin (w i)) :
    off w a.1 + a.2 < off w b.1 + b.2 ↔ (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.val < b.2.val) := by
  rcases a with ⟨i, t⟩
  rcases b with ⟨j, u⟩
  show off w i + t < off w j + u ↔ (i < j ∨ i = j ∧ t.val < u.val)
  have ht := t.isLt
  have hu := u.isLt
  rcases lt_trichotomy i j with h | h | h
  · have := off_add_le w h
    simp only [h, true_or, iff_true]
    omega
  · subst h
    simp
  · have := off_add_le w h
    simp only [not_lt_of_gt h, false_or, ne_of_gt h, false_and, iff_false]
    omega

/-- The position equivalence `⟨i, t⟩ ↦ off i + t`. -/
noncomputable def offEquiv {s : ℕ} (w : Fin s → ℕ) (N : ℕ) (hN : ∑ j, w j = N) :
    (Σ i : Fin s, Fin (w i)) ≃ Fin N := by
  classical
  refine Equiv.ofBijective (fun a => ⟨off w a.1 + a.2, by rw [← hN]; exact off_lt_sum w a.1 a.2⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro a b h
    have h' : off w a.1 + a.2 = off w b.1 + b.2 := congrArg Fin.val h
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · have := (off_lt_iff w a b).2 (Or.inl h1); omega
    · rcases a with ⟨i, t⟩
      rcases b with ⟨j, u⟩
      simp only at h1
      subst h1
      have : t = u := Fin.ext (by simpa using h')
      subst this
      rfl
    · have := (off_lt_iff w b a).2 (Or.inl h1); omega
  · simp [Fintype.card_sigma, hN]

theorem offEquiv_apply {s : ℕ} (w : Fin s → ℕ) (N : ℕ) (hN : ∑ j, w j = N) (a : Σ i : Fin s, Fin (w i)) :
    (offEquiv w N hN a : ℕ) = off w a.1 + a.2 := by
  simp [offEquiv]

/-- The folded block list is the one-line notation of the "position rank, then value rank"
permutation determined by lexicographic position and value orders. -/
theorem ofFn_pair_eq_dsum {s : ℕ} (w : Fin s → ℕ) (N : ℕ) (hN : ∑ j, w j = N)
    (φ ψ : (Σ i : Fin s, Fin (w i)) ≃ Fin N) (g : (i : Fin s) → Equiv.Perm (Fin (w i)))
    (hφ : ∀ a b, φ a < φ b ↔ (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.val < b.2.val))
    (hψ : ∀ a b, ψ a < ψ b ↔ (a.1 < b.1 ∨ a.1 = b.1 ∧ (g a.1 a.2).val < (g b.1 b.2).val)) :
    List.ofFn (fun k => (ψ (φ.symm k) : ℕ)) = dsum w (fun i t => (g i t : ℕ)) := by
  have hE : ∀ a b, offEquiv w N hN a < offEquiv w N hN b ↔
      (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.val < b.2.val) := by
    intro a b
    rw [Fin.lt_def, offEquiv_apply, offEquiv_apply]
    exact off_lt_iff w a b
  have hφE : φ = offEquiv w N hN := equiv_eq_of_lt_iff _ φ _ hφ hE
  have hV : ∀ a b, ((Equiv.sigmaCongrRight g).trans (offEquiv w N hN)) a <
      ((Equiv.sigmaCongrRight g).trans (offEquiv w N hN)) b ↔
      (a.1 < b.1 ∨ a.1 = b.1 ∧ (g a.1 a.2).val < (g b.1 b.2).val) := by
    intro a b
    rw [Equiv.trans_apply, Equiv.trans_apply, hE]
    exact Iff.rfl
  have hψV : ψ = (Equiv.sigmaCongrRight g).trans (offEquiv w N hN) :=
    equiv_eq_of_lt_iff _ ψ _ hψ hV
  obtain ⟨hl, hg⟩ := dsum_spec s w (fun i t => (g i t : ℕ))
  apply List.ext_getElem?
  intro k
  by_cases hk : k < N
  · have hk' : k = off w ((offEquiv w N hN).symm ⟨k, hk⟩).1 + ((offEquiv w N hN).symm ⟨k, hk⟩).2 := by
      have h0 := offEquiv_apply w N hN ((offEquiv w N hN).symm ⟨k, hk⟩)
      rw [Equiv.apply_symm_apply] at h0
      exact h0
    rw [List.getElem?_ofFn, dif_pos hk]
    conv_rhs => rw [hk']
    rw [hg]
    congr 1
    rw [hφE, hψV, Equiv.trans_apply, offEquiv_apply]
    rfl
  · rw [List.getElem?_ofFn, dif_neg hk]
    symm
    apply List.getElem?_eq_none
    rw [hl, hN]
    omega

end RDBridge



open Prove2MePatternRankUnimodality McNamaraSteingrimsson

namespace RDBridge

theorem toList_pointed {n : ℕ} (p : Equiv.Perm (Fin n)) :
    toList (pointedPermutation p) = n :: toList p := by
  simp [toList, List.ofFn_succ, pointedPermutation]

theorem ofFn_rev (n : ℕ) : List.ofFn (fun t : Fin n => ((Fin.rev t : Fin n) : ℕ)) = (List.range n).reverse := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_ofFn, Fin.val_rev, List.getElem_reverse, List.getElem_range, List.length_range]
    simp at h1
    omega

theorem rev_key {v : List Bool} (i j : Fin v.length) (t : Fin (sizedAt v i)) (u : Fin (sizedAt v j)) :
    (i < j ∨ i = j ∧ u.val < t.val) ↔
      (i < j ∨ i = j ∧ (Fin.revPerm t).val < (Fin.revPerm u).val) := by
  have ht := t.isLt
  have hu := u.isLt
  constructor
  · rintro (h | ⟨rfl, h'⟩)
    · exact Or.inl h
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
  · rintro (h | ⟨rfl, h'⟩)
    · exact Or.inl h
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [Fin.revPerm_apply, Fin.val_rev] at h'
      omega

theorem toList_layerPermutation (v : List Bool) :
    toList (layerPermutation v) = layered (v.map layerSize) := by
  have hN : ∑ j, sizedAt v j = Fintype.card (LayerPosition v) := by
    simp [Fintype.card_sigma]
  have h1 : toList (layerPermutation v) =
      dsum (sizedAt v) (fun i t => ((Fin.revPerm t : Fin (sizedAt v i)) : ℕ)) := by
    show List.ofFn (fun k => ((codeRank (@valCode v) (valCode_inj v))
      ((codeRank (@posCode v) (posCode_inj v)).symm k) : ℕ)) = _
    refine ofFn_pair_eq_dsum (sizedAt v) _ hN (codeRank (@posCode v) (posCode_inj v))
      (codeRank (@valCode v) (valCode_inj v)) (fun i => Fin.revPerm) ?_ ?_
    · intro a b
      exact (codeRank_lt_iff _ _ a b).trans (posCode_lt_iff a b)
    · intro a b
      exact (codeRank_lt_iff _ _ a b).trans ((valCode_lt_iff a b).trans (rev_key a.1 b.1 a.2 b.2))
  rw [h1]
  unfold dsum layered
  rw [show (v.map layerSize).foldl (fun p n => directSum p (List.range n).reverse) [] =
      ((v.map layerSize).map (fun n => (List.range n).reverse)).foldl directSum [] from
      List.foldl_map.symm]
  congr 1
  have : (List.ofFn fun i : Fin v.length => List.ofFn fun t : Fin (sizedAt v i) =>
      ((Fin.revPerm t : Fin (sizedAt v i)) : ℕ)) =
      List.ofFn fun i : Fin v.length => (List.range (layerSize v[i])).reverse := by
    congr 1
    funext i
    simp only [Fin.revPerm_apply]
    exact ofFn_rev _
  rw [this]
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp

theorem alpha_sizes : alphaCaseWord.map layerSize = (List.replicate 8 [1,1,1,2]).flatten ++ [1] := by
  decide

theorem pi_sizes : piCaseWord.map layerSize = List.replicate 33 2 := by
  decide

theorem toList_pointedLayer (v : List Bool) :
    toList (pointedPermutation (layerPermutation v)) = pointed (v.map layerSize) := by
  rw [toList_pointed, toList_layerPermutation]
  unfold pointed
  have h := congrArg List.length (toList_layerPermutation v)
  rw [length_toList] at h
  rw [h]

theorem toList_writtenShort :
    toList writtenShort = pointed ((List.replicate 8 [1,1,1,2]).flatten ++ [1]) := by
  rw [← alpha_sizes]
  exact toList_pointedLayer _

theorem toList_writtenLong : toList writtenLong = pointed (List.replicate 33 2) := by
  rw [← pi_sizes]
  exact toList_pointedLayer _

theorem directSum_nil (p : List ℕ) : directSum [] p = p := by
  simp [directSum]

theorem toList_repeatedPattern (n : ℕ) {A K : ℕ} (a : Equiv.Perm (Fin A)) (p : Equiv.Perm (Fin K))
    (h : A ≤ K) :
    toList (repeatedPattern n a p h) = (List.replicate n (toList p)).foldl directSum (toList a) := by
  have hN : ∑ j, repeatedWidths n A K j = Fintype.card (BlockPosition (repeatedWidths n A K)) := by
    simp [Fintype.card_sigma]
  have h1 : toList (repeatedPattern n a p h) =
      dsum (repeatedWidths n A K) (fun i t => ((repeatedOrders a p i t : Fin (repeatedWidths n A K i)) : ℕ)) := by
    show List.ofFn (fun k => ((codeRank (blockValueCode K (repeatedOrders a p))
      (blockValueCode_inj (repeatedWidths_le h) _))
      ((codeRank (blockPositionCode K) (blockPositionCode_inj (repeatedWidths_le h))).symm k) : ℕ)) = _
    refine ofFn_pair_eq_dsum (repeatedWidths n A K) _ hN
      (codeRank (blockPositionCode K) (blockPositionCode_inj (repeatedWidths_le h)))
      (codeRank (blockValueCode K (repeatedOrders a p)) (blockValueCode_inj (repeatedWidths_le h) _))
      (repeatedOrders a p) ?_ ?_
    · intro x y
      exact (codeRank_lt_iff _ _ x y).trans (blockPositionCode_lt (repeatedWidths_le h) x y)
    · intro x y
      exact (codeRank_lt_iff _ _ x y).trans (blockValueCode_lt (repeatedWidths_le h) _ x y)
  rw [h1]
  unfold dsum
  rw [List.ofFn_succ, List.foldl_cons, directSum_nil]
  congr 1
  all_goals first | rfl | (rw [← List.ofFn_const]; rfl)

theorem lower_eq : lowerEndpoint = toList writtenSigma := by
  unfold writtenSigma
  rw [toList_repeatedPattern, toList_writtenShort, toList_writtenLong]
  rfl

theorem upper_eq : upperEndpoint = toList writtenTau := by
  unfold writtenTau
  rw [toList_repeatedPattern, toList_writtenShort, toList_writtenLong]
  rfl

theorem main :
    IsPermutation lowerEndpoint ∧ IsPermutation upperEndpoint ∧
    Pattern lowerEndpoint upperEndpoint ∧
    rankCount lowerEndpoint upperEndpoint 44 = 8598793292661 ∧
    rankCount lowerEndpoint upperEndpoint 45 = 8598464986146 ∧
    rankCount lowerEndpoint upperEndpoint 46 = 8599053474845 := by
  rw [lower_eq, upper_eq]
  obtain ⟨hcp, h44, h45, h46, -⟩ := writtenInterval_not_rankUnimodal
  refine ⟨isPermutation_toList _, isPermutation_toList _, (pattern_toList _ _).2 hcp, ?_, ?_, ?_⟩
  · rw [rankCount_toList]; exact h44
  · rw [rankCount_toList]; exact h45
  · rw [rankCount_toList]; exact h46

end RDBridge


open Prove2MePatternRankUnimodality

open scoped BigOperators
theorem solution :
    IsPermutation lowerEndpoint ∧ IsPermutation upperEndpoint ∧
    Pattern lowerEndpoint upperEndpoint ∧
    rankCount lowerEndpoint upperEndpoint 44 = 8598793292661 ∧
    rankCount lowerEndpoint upperEndpoint 45 = 8598464986146 ∧
    rankCount lowerEndpoint upperEndpoint 46 = 8599053474845 :=
  RDBridge.main
