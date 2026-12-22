import Mathlib
import Definitions.Def_Prove2MeChernThreeStatisticEquidistribution


/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
the 42 modules (BursteinA218225Defs, BursteinA218225TreeX, ChernFuLinThreeStatistic*) in the import
closure of lean/Conjectures/ChernFuLinThreeStatistic.lean
(https://github.com/1337isnot1337/solved-conjectures). The written proof is by OpenAI Codex and
Cinna Davis (discovery issue #439); the Lean formalization was contributed by Adam Benazouz
(@adamben04) and reuses the pattern definitions and maximum-insertion results of Carlos Roberto
Martim Junior's Burstein formalization. The conjecture is Conjecture 6.1 of Chern, Fu and Lin
(arXiv:2209.12137). Used under the MIT License:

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
module wrapped in its own `section`); `set_option autoImplicit false` added; binary operators
written without spaces before a letter (e.g. `i<j`) respaced (202 places), because with all of
Mathlib imported some such tokens are notations; backports `ite_eq_left/right` -> `if_pos/if_neg`
and `dite_eq_left/right` -> `dif_pos/dif_neg`; `Finset.antidiagonal`/`mem_antidiagonal` written as
`Finset.HasAntidiagonal.antidiagonal`/`mem_antidiagonal` (in this Mathlib, with all of Mathlib
imported, `Finset.antidiagonal` names the well-ordered-sets antidiagonal). The single `decide +kernel` check is unchanged (no
`native_decide`). Further fixes for the merged file: five private lemmas of BursteinA218225TreeX that share their names with private lemmas of BursteinA218225Defs are renamed with the prefix `treeX_`; `step` in ChernFuLinThreeStatisticFlagTree declares its ring `{R : Type*}`; and in ChernFuLinThreeStatisticProduct, `partsToCode` and `partsEquiv` build the code from the antidiagonal membership proof directly instead of by `subst`, with a new two-line lemma `inClass_code_iff`, so that both inverse laws hold by `rfl`; in ChernFuLinThreeStatisticFlagTree the private lemma `cnt` closes its last goal
with `simp [flags, ...]`, and in ChernFuLinThreeStatisticLiteralMoment `rwa [hf,he] at h` became
`rw [hf,he] at h; exact h`. New: the namespace `ChernFuLinBridge` (the platform's `Contains` with order
embeddings is the source's `ContainsPattern` with strictly monotone maps; `leftMinima`,
`countRightMaxima` and `inverseDescents` agree with `lmi`, `rma` and `ides`; the platform's
filter count is the source's `fibreCount`, `platform_fibre_eq`) and the final `solution`, which applies
`Conjectures.ChernFuLinThreeStatistic.equidistribution`.
-/

set_option autoImplicit false

-- ===== from lean/Conjectures/BursteinA218225Defs.lean =====
section
/-!
# Burstein's A218225 Enumeration Conjecture — Core Definitions

Literal definitions of pattern avoidance for
- `X = Av(2134, 42153, 24153)`
- `Y = Av(2143, 42135, 24135)`
maximum insertion/deletion on `Equiv.Perm (Fin n)`, occurrence statistics,
and the common generating tree.
-/

namespace Conjectures.BursteinA218225

open Classical

/-! ## Literal Pattern Containment and Avoidance Classes -/

/-- A permutation `π` of `Fin n` contains pattern `τ : Fin k → ℕ` if there is a strictly
increasing sequence of positions whose values under `π` have the same relative order as `τ`. -/
def ContainsPattern {n k : ℕ} (π : Equiv.Perm (Fin n)) (τ : Fin k → ℕ) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i j : Fin k, π (f i) < π (f j) ↔ τ i < τ j

def pat213 : Fin 3 → ℕ := ![2, 1, 3]
def pat4213 : Fin 4 → ℕ := ![4, 2, 1, 3]
def pat2413 : Fin 4 → ℕ := ![2, 4, 1, 3]

def pat2134 : Fin 4 → ℕ := ![2, 1, 3, 4]
def pat42153 : Fin 5 → ℕ := ![4, 2, 1, 5, 3]
def pat24153 : Fin 5 → ℕ := ![2, 4, 1, 5, 3]

def pat2143 : Fin 4 → ℕ := ![2, 1, 4, 3]
def pat42135 : Fin 5 → ℕ := ![4, 2, 1, 3, 5]
def pat24135 : Fin 5 → ℕ := ![2, 4, 1, 3, 5]

/-- The class `X = Av(2134, 42153, 24153)`. -/
def InX {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ContainsPattern π pat2134 ∧ ¬ ContainsPattern π pat42153 ∧ ¬ ContainsPattern π pat24153

/-- The class `Y = Av(2143, 42135, 24135)`. -/
def InY {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ContainsPattern π pat2143 ∧ ¬ ContainsPattern π pat42135 ∧ ¬ ContainsPattern π pat24135

/-- Literal count of length-`n` permutations in `X`. -/
noncomputable def countX (n : ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // InX π}

/-- Literal count of length-`n` permutations in `Y`. -/
noncomputable def countY (n : ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // InY π}

/-- Nonempty ordinary generating series of `X`. -/
noncomputable def seriesX : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (countX n : ℤ)

/-- Nonempty ordinary generating series of `Y`. -/
noncomputable def seriesY : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (countY n : ℤ)

private theorem not_containsPattern_fin0 {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin 0))
    (τ : Fin k → ℕ) : ¬ ContainsPattern π τ := by
  rintro ⟨f, -, -⟩
  exact Fin.elim0 (f ⟨0, hk⟩)

theorem inX_empty : InX (1 : Equiv.Perm (Fin 0)) :=
  ⟨not_containsPattern_fin0 (by decide) _ _,
   not_containsPattern_fin0 (by decide) _ _,
   not_containsPattern_fin0 (by decide) _ _⟩

theorem inY_empty : InY (1 : Equiv.Perm (Fin 0)) :=
  ⟨not_containsPattern_fin0 (by decide) _ _,
   not_containsPattern_fin0 (by decide) _ _,
   not_containsPattern_fin0 (by decide) _ _⟩

theorem countX_zero : countX 0 = 1 := by
  have : Unique {π : Equiv.Perm (Fin 0) // InX π} :=
    { default := ⟨1, inX_empty⟩
      uniq := fun ⟨π, _⟩ => Subtype.ext (Subsingleton.elim π 1) }
  exact Nat.card_unique

theorem countY_zero : countY 0 = 1 := by
  have : Unique {π : Equiv.Perm (Fin 0) // InY π} :=
    { default := ⟨1, inY_empty⟩
      uniq := fun ⟨π, _⟩ => Subtype.ext (Subsingleton.elim π 1) }
  exact Nat.card_unique

/-! ## Maximum Insertion and Deletion -/

/-- Insert the new maximum `Fin.last n` into `π` at gap `g : Fin (n + 1)`. -/
def insertMax {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := g.succAboveCases (Fin.last n) (fun i => (π i).castSucc)
  invFun := Fin.lastCases g (fun y => g.succAbove (π.symm y))
  left_inv := by
    intro x
    refine g.succAboveCases ?_ ?_ x
    · simp
    · intro i
      simp
  right_inv := by
    intro y
    refine Fin.lastCases ?_ ?_ y
    · simp
    · intro i
      simp

/-- Gap index of the maximum entry `Fin.last n` in `σ`. -/
def maxGap {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Fin (n + 1) :=
  σ.symm (Fin.last n)

private theorem apply_succAbove_maxGap_ne_last {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    σ ((maxGap σ).succAbove i) ≠ Fin.last n := by
  intro h
  have h1 : (maxGap σ).succAbove i = maxGap σ := by
    apply σ.injective
    rw [maxGap, Equiv.apply_symm_apply]
    exact h
  exact Fin.succAbove_ne (maxGap σ) i h1

private theorem symm_castSucc_ne_maxGap {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (y : Fin n) :
    σ.symm y.castSucc ≠ maxGap σ := by
  intro h
  have h1 : y.castSucc = Fin.last n := by
    apply σ.symm.injective
    rw [← maxGap]
    exact h
  exact Fin.castSucc_ne_last y h1

/-- Delete the maximum entry `Fin.last n` from `σ : Equiv.Perm (Fin (n + 1))`. -/
noncomputable def deleteMax {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) where
  toFun i :=
    (σ ((maxGap σ).succAbove i)).castPred (apply_succAbove_maxGap_ne_last σ i)
  invFun y :=
    Classical.choose (Fin.exists_succAbove_eq (symm_castSucc_ne_maxGap σ y))
  left_inv := by
    intro i
    have hspec := Classical.choose_spec
      (Fin.exists_succAbove_eq
        (symm_castSucc_ne_maxGap σ
          ((σ ((maxGap σ).succAbove i)).castPred (apply_succAbove_maxGap_ne_last σ i))))
    apply Fin.succAbove_right_injective
    rw [hspec, Fin.castSucc_castPred, Equiv.symm_apply_apply]
  right_inv := by
    intro y
    have hspec := Classical.choose_spec (Fin.exists_succAbove_eq (symm_castSucc_ne_maxGap σ y))
    apply Fin.castSucc_injective
    rw [Fin.castSucc_castPred, hspec, Equiv.apply_symm_apply]

theorem insertMax_apply_self {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1)) :
    insertMax π g g = Fin.last n := by
  simp [insertMax]

theorem insertMax_apply_succAbove {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1)) (i : Fin n) :
    insertMax π g (g.succAbove i) = (π i).castSucc := by
  simp [insertMax]

theorem insertMax_order_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1)) (i j : Fin n) :
    insertMax π g (g.succAbove i) < insertMax π g (g.succAbove j) ↔ π i < π j := by
  rw [insertMax_apply_succAbove, insertMax_apply_succAbove]
  exact Fin.castSucc_lt_castSucc_iff

theorem maxGap_insertMax {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1)) :
    maxGap (insertMax π g) = g := by
  unfold maxGap
  rw [Equiv.symm_apply_eq]
  exact (insertMax_apply_self π g).symm

theorem deleteMax_insertMax {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1)) :
    deleteMax (insertMax π g) = π := by
  ext i
  have h : ((deleteMax (insertMax π g) i).castSucc : Fin (n + 1)) = (π i).castSucc := by
    simp [deleteMax, maxGap_insertMax, insertMax_apply_succAbove]
  exact congrArg Fin.val (Fin.castSucc_injective n h)

theorem insertMax_deleteMax {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    insertMax (deleteMax σ) (maxGap σ) = σ := by
  ext x
  refine (maxGap σ).succAboveCases ?_ ?_ x
  · rw [insertMax_apply_self]
    simp [maxGap]
  · intro i
    rw [insertMax_apply_succAbove]
    simp [deleteMax]

/-- Bijection `(π, g) ↦ insertMax π g` between `S_n × Fin (n + 1)` and `S_{n + 1}`. -/
noncomputable def insertMaxEquiv (n : ℕ) :
    Equiv.Perm (Fin n) × Fin (n + 1) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := insertMax p.1 p.2
  invFun σ := (deleteMax σ, maxGap σ)
  left_inv := by
    rintro ⟨π, g⟩
    exact Prod.ext (deleteMax_insertMax π g) (maxGap_insertMax π g)
  right_inv := by
    intro σ
    exact insertMax_deleteMax σ

theorem containsPattern_of_deleteMax {n k : ℕ} {σ : Equiv.Perm (Fin (n + 1))} {τ : Fin k → ℕ}
    (h : ContainsPattern (deleteMax σ) τ) : ContainsPattern σ τ := by
  rcases h with ⟨f, hf, hord⟩
  refine ⟨fun i => (maxGap σ).succAbove (f i), (Fin.strictMono_succAbove (maxGap σ)).comp hf, ?_⟩
  intro i j
  have h1 : σ ((maxGap σ).succAbove (f i)) = (deleteMax σ (f i)).castSucc := by
    simp [deleteMax]
  have h2 : σ ((maxGap σ).succAbove (f j)) = (deleteMax σ (f j)).castSucc := by
    simp [deleteMax]
  rw [h1, h2, Fin.castSucc_lt_castSucc_iff]
  exact hord i j

theorem inX_deleteMax {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))} (h : InX σ) :
    InX (deleteMax σ) :=
  ⟨fun hc => h.1 (containsPattern_of_deleteMax hc),
   fun hc => h.2.1 (containsPattern_of_deleteMax hc),
   fun hc => h.2.2 (containsPattern_of_deleteMax hc)⟩

theorem inY_deleteMax {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))} (h : InY σ) :
    InY (deleteMax σ) :=
  ⟨fun hc => h.1 (containsPattern_of_deleteMax hc),
   fun hc => h.2.1 (containsPattern_of_deleteMax hc),
   fun hc => h.2.2 (containsPattern_of_deleteMax hc)⟩

/-! ## Explicit Pattern Occurrences (0-based `Fin n` Positions) -/

def Is213 {n : ℕ} (π : Equiv.Perm (Fin n)) (i j c : Fin n) : Prop :=
  i < j ∧ j < c ∧ π j < π i ∧ π i < π c

def Is4213 {n : ℕ} (π : Equiv.Perm (Fin n)) (p q u v : Fin n) : Prop :=
  p < q ∧ q < u ∧ u < v ∧ π u < π q ∧ π q < π v ∧ π v < π p

def Is2413 {n : ℕ} (π : Equiv.Perm (Fin n)) (p q u v : Fin n) : Prop :=
  p < q ∧ q < u ∧ u < v ∧ π u < π p ∧ π p < π v ∧ π v < π q

def IsFourPat {n : ℕ} (π : Equiv.Perm (Fin n)) (p q u v : Fin n) : Prop :=
  Is4213 π p q u v ∨ Is2413 π p q u v

theorem contains_pat213_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ContainsPattern π pat213 ↔ ∃ i j c : Fin n, Is213 π i j c := by
  constructor
  · rintro ⟨f, hf, hord⟩
    exact ⟨f 0, f 1, f 2, hf (by decide), hf (by decide),
      (hord 1 0).2 (by decide), (hord 0 2).2 (by decide)⟩
  · rintro ⟨i, j, c, hij, hjc, hji, hic⟩
    have hij' : i.val < j.val := hij
    have hjc' : j.val < c.val := hjc
    have hji' : (π j).val < (π i).val := hji
    have hic' : (π i).val < (π c).val := hic
    refine ⟨![i, j, c], ?_, ?_⟩
    · intro a b hab
      rw [Fin.lt_def] at hab ⊢
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
    · intro a b
      rw [Fin.lt_def]
      fin_cases a <;> fin_cases b <;> simp [pat213] <;> omega

theorem contains_pat4213_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ContainsPattern π pat4213 ↔ ∃ p q u v : Fin n, Is4213 π p q u v := by
  constructor
  · rintro ⟨f, hf, hord⟩
    exact ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide),
      (hord 2 1).2 (by decide), (hord 1 3).2 (by decide), (hord 3 0).2 (by decide)⟩
  · rintro ⟨p, q, u, v, hpq, hqu, huv, huq, hqv, hvp⟩
    have hpq' : p.val < q.val := hpq
    have hqu' : q.val < u.val := hqu
    have huv' : u.val < v.val := huv
    have huq' : (π u).val < (π q).val := huq
    have hqv' : (π q).val < (π v).val := hqv
    have hvp' : (π v).val < (π p).val := hvp
    refine ⟨![p, q, u, v], ?_, ?_⟩
    · intro a b hab
      rw [Fin.lt_def] at hab ⊢
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
    · intro a b
      rw [Fin.lt_def]
      fin_cases a <;> fin_cases b <;> simp [pat4213] <;> omega

theorem contains_pat2413_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ContainsPattern π pat2413 ↔ ∃ p q u v : Fin n, Is2413 π p q u v := by
  constructor
  · rintro ⟨f, hf, hord⟩
    exact ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide),
      (hord 2 0).2 (by decide), (hord 0 3).2 (by decide), (hord 3 1).2 (by decide)⟩
  · rintro ⟨p, q, u, v, hpq, hqu, huv, hup, hpv, hvq⟩
    have hpq' : p.val < q.val := hpq
    have hqu' : q.val < u.val := hqu
    have huv' : u.val < v.val := huv
    have hup' : (π u).val < (π p).val := hup
    have hpv' : (π p).val < (π v).val := hpv
    have hvq' : (π v).val < (π q).val := hvq
    refine ⟨![p, q, u, v], ?_, ?_⟩
    · intro a b hab
      rw [Fin.lt_def] at hab ⊢
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
    · intro a b
      rw [Fin.lt_def]
      fin_cases a <;> fin_cases b <;> simp [pat2413] <;> omega

/-- Every `4213` or `2413` occurrence with 3rd and 4th positions `u, v` contains a `213`
occurrence sharing middle `u` and end `v`. -/
theorem fourPat_contains_213 {n : ℕ} {π : Equiv.Perm (Fin n)} {p q u v : Fin n}
    (h : IsFourPat π p q u v) : ∃ i : Fin n, Is213 π i u v := by
  rcases h with ⟨_, hqu, huv, huq, hqv, _⟩ | ⟨hpq, hqu, huv, hup, hpv, _⟩
  · exact ⟨q, hqu, huv, huq, hqv⟩
  · exact ⟨p, lt_trans hpq hqu, huv, hup, hpv⟩

private theorem succAbove_val_of_lt {n : ℕ} (g : Fin (n + 1)) (x : Fin n) (h : x.val < g.val) :
    (g.succAbove x).val = x.val := by
  have hx : x.castSucc < g := h
  simp [Fin.succAbove_of_castSucc_lt, hx]

private theorem succAbove_val_of_le {n : ℕ} (g : Fin (n + 1)) (x : Fin n) (h : g.val ≤ x.val) :
    (g.succAbove x).val = x.val + 1 := by
  have hx : g ≤ x.castSucc := h
  simp [Fin.succAbove_of_le_castSucc, hx]

private theorem lt_succAbove_iff_le {n : ℕ} (g : Fin (n + 1)) (x : Fin n) :
    g < g.succAbove x ↔ g.val ≤ x.val := by
  by_cases h : x.val < g.val
  · rw [Fin.lt_def, succAbove_val_of_lt g x h]
    omega
  · have hle : g.val ≤ x.val := by omega
    rw [Fin.lt_def, succAbove_val_of_le g x hle]
    omega

/-- Inserting the new maximum strictly before the middle `u` of a `213` creates a `4213` or
`2413` whose 3rd and 4th positions are the shifted `u` and `v`. -/
theorem insertMax_creates_fourPat {n : ℕ} {π : Equiv.Perm (Fin n)} {g : Fin (n + 1)}
    {i u v : Fin n} (h213 : Is213 π i u v) (hg : g.val ≤ u.val) :
    ∃ p q : Fin (n + 1), IsFourPat (insertMax π g) p q (g.succAbove u) (g.succAbove v) := by
  rcases h213 with ⟨hiu, huv, hui, hiv⟩
  by_cases hgi : g.val ≤ i.val
  · refine ⟨g, g.succAbove i, Or.inl ?_⟩
    refine ⟨(lt_succAbove_iff_le g i).2 hgi,
      Fin.strictMono_succAbove g hiu,
      Fin.strictMono_succAbove g huv, ?_, ?_, ?_⟩
    · exact (insertMax_order_iff π g u i).2 hui
    · exact (insertMax_order_iff π g i v).2 hiv
    · rw [insertMax_apply_succAbove, insertMax_apply_self]
      exact Fin.castSucc_lt_last (π v)
  · have hig : i.val < g.val := by omega
    refine ⟨g.succAbove i, g, Or.inr ?_⟩
    refine ⟨?_, (lt_succAbove_iff_le g u).2 hg,
      Fin.strictMono_succAbove g huv, ?_, ?_, ?_⟩
    · rw [Fin.lt_def, succAbove_val_of_lt g i hig]
      exact hig
    · exact (insertMax_order_iff π g u i).2 hui
    · exact (insertMax_order_iff π g i v).2 hiv
    · rw [insertMax_apply_succAbove, insertMax_apply_self]
      exact Fin.castSucc_lt_last (π v)

private theorem not_insertMax_self_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (g x : Fin (n + 1)) :
    ¬ insertMax π g g < insertMax π g x := by
  rw [insertMax_apply_self]
  exact not_lt.2 (Fin.le_last _)

/-- Any `4213` or `2413` occurrence in `insertMax π g` using the inserted maximum `g` comes from
a `213` occurrence in `π` with middle `u` satisfying `g.val ≤ u.val`. -/
theorem fourPat_insertMax_uses_max {n : ℕ} {π : Equiv.Perm (Fin n)} {g : Fin (n + 1)}
    {p q u' v' : Fin (n + 1)} (h : IsFourPat (insertMax π g) p q u' v')
    (huse : p = g ∨ q = g ∨ u' = g ∨ v' = g) :
    ∃ i u v : Fin n, Is213 π i u v ∧ g.val ≤ u.val ∧
      u' = g.succAbove u ∧ v' = g.succAbove v := by
  rcases h with ⟨hpq, hqu, huv, huq, hqv, hvp⟩ | ⟨hpq, hqu, huv, hup, hpv, hvq⟩
  · have hp : p = g := by
      rcases huse with h1 | h1 | h1 | h1
      · exact h1
      · rw [h1] at hqv; exact False.elim (not_insertMax_self_lt π g v' hqv)
      · rw [h1] at huq; exact False.elim (not_insertMax_self_lt π g q huq)
      · rw [h1] at hvp; exact False.elim (not_insertMax_self_lt π g p hvp)
    rw [hp] at hpq
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hpq)
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (lt_trans hpq hqu))
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (lt_trans (lt_trans hpq hqu) huv))
    refine ⟨i, u, v, ?_, (lt_succAbove_iff_le g u).1 (lt_trans hpq hqu), rfl, rfl⟩
    exact ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 hqu,
      (Fin.strictMono_succAbove g).lt_iff_lt.1 huv,
      (insertMax_order_iff π g u i).1 huq,
      (insertMax_order_iff π g i v).1 hqv⟩
  · have hq : q = g := by
      rcases huse with h1 | h1 | h1 | h1
      · rw [h1] at hpv; exact False.elim (not_insertMax_self_lt π g v' hpv)
      · exact h1
      · rw [h1] at hup; exact False.elim (not_insertMax_self_lt π g p hup)
      · rw [h1] at hvq; exact False.elim (not_insertMax_self_lt π g q hvq)
    rw [hq] at hpq hqu
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt hpq)
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hqu)
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (lt_trans hqu huv))
    refine ⟨i, u, v, ?_, (lt_succAbove_iff_le g u).1 hqu, rfl, rfl⟩
    exact ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 (lt_trans hpq hqu),
      (Fin.strictMono_succAbove g).lt_iff_lt.1 huv,
      (insertMax_order_iff π g u i).1 hup,
      (insertMax_order_iff π g i v).1 hpv⟩

/-! ## 1-based Occurrence Statistics with Sentinel `n + 1` -/

/-- `d`: 1-based bottom index of the first adjacent descent, or `n + 1` if `π` is increasing. -/
noncomputable def firstDescent {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (insert (n + 1)
    ((Finset.univ.filter fun j : Fin n =>
      ∃ h : 0 < j.val, π ⟨j.val - 1, by omega⟩ > π j).image fun j => j.val + 1)).min'
    (Finset.insert_nonempty _ _)

/-- `b`: least 1-based middle index of a `213` occurrence, or `n + 1` if absent. -/
noncomputable def least213Mid {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (insert (n + 1)
    ((Finset.univ.filter fun j : Fin n =>
      ∃ i c : Fin n, Is213 π i j c).image fun j => j.val + 1)).min'
    (Finset.insert_nonempty _ _)

/-- `T_3`: least 1-based ending index of a `213` occurrence, or `n + 1` if absent. -/
noncomputable def least213End {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (insert (n + 1)
    ((Finset.univ.filter fun c : Fin n =>
      ∃ i j : Fin n, Is213 π i j c).image fun c => c.val + 1)).min'
    (Finset.insert_nonempty _ _)

/-- `T_4`: least 1-based ending index of a `4213` or `2413` occurrence, or `n + 1` if absent. -/
noncomputable def leastFourEnd {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (insert (n + 1)
    ((Finset.univ.filter fun v : Fin n =>
      ∃ p q u : Fin n, IsFourPat π p q u v).image fun v => v.val + 1)).min'
    (Finset.insert_nonempty _ _)

theorem firstDescent_pos {n : ℕ} (π : Equiv.Perm (Fin n)) : 1 ≤ firstDescent π := by
  have hmem := Finset.min'_mem _ (Finset.insert_nonempty (n + 1)
    ((Finset.univ.filter fun j : Fin n =>
      ∃ h : 0 < j.val, π ⟨j.val - 1, by omega⟩ > π j).image fun j => j.val + 1))
  change firstDescent π ∈ _ at hmem
  rcases Finset.mem_insert.1 hmem with h | h
  · omega
  · rcases Finset.mem_image.1 h with ⟨j, _, hj⟩
    omega

theorem firstDescent_le {n : ℕ} (π : Equiv.Perm (Fin n)) : firstDescent π ≤ n + 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

private theorem firstDescent_le_of_descent {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n)
    (hj0 : 0 < j.val) (hdesc : π ⟨j.val - 1, by omega⟩ > π j) :
    firstDescent π ≤ j.val + 1 := by
  apply Finset.min'_le
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, ?_, rfl⟩)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hj0, hdesc⟩

private theorem firstDescent_lt_succ_exists {n : ℕ} (π : Equiv.Perm (Fin n))
    (h : firstDescent π < n + 1) :
    ∃ j : Fin n, 0 < j.val ∧ π ⟨j.val - 1, by omega⟩ > π j ∧ firstDescent π = j.val + 1 := by
  have hmem := Finset.min'_mem _ (Finset.insert_nonempty (n + 1)
    ((Finset.univ.filter fun j : Fin n =>
      ∃ h : 0 < j.val, π ⟨j.val - 1, by omega⟩ > π j).image fun j => j.val + 1))
  change firstDescent π ∈ _ at hmem
  rcases Finset.mem_insert.1 hmem with heq | hmem'
  · omega
  · rcases Finset.mem_image.1 hmem' with ⟨j, hj, heq⟩
    rcases (Finset.mem_filter.1 hj).2 with ⟨hj0, hdesc⟩
    exact ⟨j, hj0, hdesc, heq.symm⟩

private theorem firstDescent_step_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n)
    (hk0 : 0 < k.val) (hk : k.val + 1 < firstDescent π) :
    π ⟨k.val - 1, by omega⟩ < π k := by
  have hne : π ⟨k.val - 1, by omega⟩ ≠ π k := by
    intro heq
    have := π.injective heq
    have := congrArg Fin.val this
    dsimp at this
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · have hle := firstDescent_le_of_descent π k hk0 hgt
    omega

theorem firstDescent_prefix_strictMono {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hj : j.val + 1 < firstDescent π) : π i < π j := by
  have key : ∀ m : ℕ, ∀ (a b : Fin n), b.val = a.val + (m + 1) →
      b.val + 1 < firstDescent π → π a < π b := by
    intro m
    induction m with
    | zero =>
      intro a b hab hb
      have hstep := firstDescent_step_lt π b (by omega) hb
      have ha : (⟨b.val - 1, by omega⟩ : Fin n) = a := by
        ext
        dsimp
        omega
      simpa [ha] using hstep
    | succ m ih =>
      intro a b hab hb
      let b' : Fin n := ⟨b.val - 1, by omega⟩
      have h1 : π a < π b' := ih a b' (by simp [b']; omega) (by simp [b']; omega)
      have h2 : π b' < π b := firstDescent_step_lt π b (by omega) hb
      exact lt_trans h1 h2
  have hdiff : j.val = i.val + ((j.val - i.val - 1) + 1) := by
    have : i.val < j.val := hij
    omega
  exact key (j.val - i.val - 1) i j hdiff hj

theorem firstDescent_insertMax_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1))
    (hg : g.val < firstDescent π) :
    firstDescent (insertMax π g) = g.val + 2 := by
  have hle : firstDescent (insertMax π g) ≤ g.val + 2 := by
    by_cases hlast : g.val = n
    · have := firstDescent_le (insertMax π g)
      omega
    · have hgn : g.val < n := by omega
      let j : Fin (n + 1) := ⟨g.val + 1, by omega⟩
      have hjprev : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = g := by
        ext; simp [j]
      have hjcurr : j = g.succAbove ⟨g.val, hgn⟩ := by
        ext
        rw [succAbove_val_of_le g ⟨g.val, hgn⟩ (le_refl _)]
      have hdesc : insertMax π g ⟨j.val - 1, by omega⟩ > insertMax π g j := by
        rw [hjprev, hjcurr, insertMax_apply_self, insertMax_apply_succAbove]
        exact Fin.castSucc_lt_last _
      simpa [j] using firstDescent_le_of_descent (insertMax π g) j (by simp [j]) hdesc
  have hge : g.val + 2 ≤ firstDescent (insertMax π g) := by
    by_contra hlt
    push Not at hlt
    have hlt' : firstDescent (insertMax π g) < (n + 1) + 1 := by omega
    obtain ⟨j, hj0, hdesc, heq⟩ := firstDescent_lt_succ_exists (insertMax π g) hlt'
    have hjle : j.val ≤ g.val := by omega
    rcases lt_or_eq_of_le hjle with hjlt | hjeq
    · have hprev_eq : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = g.succAbove ⟨j.val - 1, by omega⟩ := by
        ext
        rw [succAbove_val_of_lt g ⟨j.val - 1, by omega⟩ (by dsimp; omega)]
      have hcurr_eq : j = g.succAbove ⟨j.val, by omega⟩ := by
        ext
        rw [succAbove_val_of_lt g ⟨j.val, by omega⟩ hjlt]
      have hdesc' : insertMax π g (g.succAbove ⟨j.val - 1, by omega⟩) >
          insertMax π g (g.succAbove ⟨j.val, by omega⟩) := by
        rwa [← hprev_eq, ← hcurr_eq]
      rw [gt_iff_lt, insertMax_order_iff] at hdesc'
      have hinc : π ⟨j.val - 1, by omega⟩ < π ⟨j.val, by omega⟩ :=
        firstDescent_prefix_strictMono π (by show j.val - 1 < j.val; omega) (by dsimp; omega)
      exact lt_asymm hdesc' hinc
    · have hjg : j = g := Fin.ext hjeq
      rw [hjg] at hdesc
      exact not_insertMax_self_lt π g _ hdesc
  omega

theorem firstDescent_insertMax_ge {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1))
    (hg : firstDescent π ≤ g.val) :
    firstDescent (insertMax π g) = firstDescent π := by
  have hd_lt : firstDescent π < n + 1 := by omega
  obtain ⟨j₀, hj₀0, hdesc₀, heq₀⟩ := firstDescent_lt_succ_exists π hd_lt
  have hle : firstDescent (insertMax π g) ≤ firstDescent π := by
    let j : Fin (n + 1) := j₀.castSucc
    have hjlt : j₀.val < g.val := by omega
    have hprev_eq : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = g.succAbove ⟨j₀.val - 1, by omega⟩ := by
      ext
      rw [succAbove_val_of_lt g ⟨j₀.val - 1, by omega⟩ (by dsimp; omega)]
      simp [j]
    have hcurr_eq : j = g.succAbove j₀ := by
      ext
      rw [succAbove_val_of_lt g j₀ hjlt]
      simp [j]
    have hdesc : insertMax π g ⟨j.val - 1, by omega⟩ > insertMax π g j := by
      rw [hprev_eq, hcurr_eq, gt_iff_lt, insertMax_order_iff]
      exact hdesc₀
    have := firstDescent_le_of_descent (insertMax π g) j (by simpa [j] using hj₀0) hdesc
    simpa [j, heq₀] using this
  have hge : firstDescent π ≤ firstDescent (insertMax π g) := by
    by_contra hlt
    push Not at hlt
    have hlt' : firstDescent (insertMax π g) < (n + 1) + 1 := by omega
    obtain ⟨j, hj0, hdesc, heq⟩ := firstDescent_lt_succ_exists (insertMax π g) hlt'
    have hjlt : j.val < g.val := by omega
    have hprev_eq : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = g.succAbove ⟨j.val - 1, by omega⟩ := by
      ext
      rw [succAbove_val_of_lt g ⟨j.val - 1, by omega⟩ (by dsimp; omega)]
    have hcurr_eq : j = g.succAbove ⟨j.val, by omega⟩ := by
      ext
      rw [succAbove_val_of_lt g ⟨j.val, by omega⟩ hjlt]
    have hdesc' : insertMax π g (g.succAbove ⟨j.val - 1, by omega⟩) >
        insertMax π g (g.succAbove ⟨j.val, by omega⟩) := by
      rwa [← hprev_eq, ← hcurr_eq]
    rw [gt_iff_lt, insertMax_order_iff] at hdesc'
    have := firstDescent_le_of_descent π ⟨j.val, by omega⟩ hj0 hdesc'
    dsimp at this
    omega
  omega

/-! ## Abstract Generating Tree and Generic Level-Counting Theorem -/

/-- Labels of the common maximum-insertion generating tree. -/
inductive TreeLabel where
  | A (a m : ℕ)
  | B (a m : ℕ)
  deriving DecidableEq

/-- Children list of each generating-tree label, matching `PROOF.md` lines 23–26. -/
def children : TreeLabel → List TreeLabel
  | .A a m =>
      (List.range' 1 (a + 1)).map (fun h => .A h (m + 1)) ++
      (List.range' (a + 1) (m - a)).map (fun m' => .B a m')
  | .B a m =>
      (List.range' 1 (a + 1)).map (fun h => .A h (a + 1)) ++
      (List.range' (a + 1) (m - a)).map (fun m' => .B a m')

/-- Number of descendants of a generating-tree label `s` at depth `k`. -/
def treeCount : TreeLabel → ℕ → ℕ
  | _, 0 => 1
  | s, k + 1 => ((children s).map fun c => treeCount c k).sum

/-- Generic tree-isomorphism counting theorem: if a hereditary permutation class `C` admits
a labeling with root `A 0 0` whose legal maximum-insertion children match `children`, then
the number of length-`n` permutations in `C` equals `treeCount (.A 0 0) n`. -/
theorem card_eq_treeCount_of_treeIso
    (C : ∀ {n : ℕ}, Equiv.Perm (Fin n) → Prop)
    (h_empty : C (1 : Equiv.Perm (Fin 0)))
    (h_hered : ∀ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))), C σ → C (deleteMax σ))
    (lab : ∀ {n : ℕ}, Equiv.Perm (Fin n) → TreeLabel)
    (h_root : lab (1 : Equiv.Perm (Fin 0)) = TreeLabel.A 0 0)
    (h_step : ∀ {n : ℕ} (π : Equiv.Perm (Fin n)), C π →
      (Finset.univ.filter fun g : Fin (n + 1) => C (insertMax π g)).val.map
        (fun g => lab (insertMax π g)) = (children (lab π) : Multiset TreeLabel)) :
    ∀ n : ℕ, Nat.card {π : Equiv.Perm (Fin n) // C π} = treeCount (TreeLabel.A 0 0) n := by
  have key : ∀ k : ℕ, ∀ n : ℕ,
      (∑ π : {π : Equiv.Perm (Fin n) // C π}, treeCount (lab π.1) k) =
      Nat.card {σ : Equiv.Perm (Fin (n + k)) // C σ} := by
    intro k
    induction k with
    | zero =>
      intro n
      simp [treeCount, Nat.card_eq_fintype_card]
    | succ k ih =>
      intro n
      let eStep : (Σ π : {π : Equiv.Perm (Fin n) // C π},
          {g : Fin (n + 1) // C (insertMax π.1 g)}) ≃
          {σ : Equiv.Perm (Fin (n + 1)) // C σ} :=
        { toFun := fun ⟨π, g⟩ => ⟨insertMax π.1 g.1, g.2⟩
          invFun := fun σ =>
            ⟨⟨deleteMax σ.1, h_hered σ.1 σ.2⟩,
             ⟨maxGap σ.1, by simpa [insertMax_deleteMax] using σ.2⟩⟩
          left_inv := by
            have h_heq : ∀ {a b : Equiv.Perm (Fin n)}
                {x : {g : Fin (n + 1) // C (insertMax a g)}}
                {y : {g : Fin (n + 1) // C (insertMax b g)}},
                a = b → x.1 = y.1 → HEq x y := by
              rintro a _ ⟨gx, _⟩ ⟨gy, _⟩ rfl hxy
              cases hxy
              rfl
            rintro ⟨⟨π, hπ⟩, ⟨g, hg⟩⟩
            exact Sigma.ext (Subtype.ext (deleteMax_insertMax π g))
              (h_heq (deleteMax_insertMax π g) (maxGap_insertMax π g))
          right_inv := by
            rintro ⟨σ, hσ⟩
            exact Subtype.ext (insertMax_deleteMax σ) }
      have hstep_sum :
          (∑ π : {π : Equiv.Perm (Fin n) // C π}, treeCount (lab π.1) (k + 1)) =
          ∑ σ : {σ : Equiv.Perm (Fin (n + 1)) // C σ}, treeCount (lab σ.1) k := by
        calc
          (∑ π : {π : Equiv.Perm (Fin n) // C π}, treeCount (lab π.1) (k + 1))
              = ∑ π : {π : Equiv.Perm (Fin n) // C π},
                  ((Finset.univ.filter fun g : Fin (n + 1) => C (insertMax π.1 g)).val.map
                    (fun g => treeCount (lab (insertMax π.1 g)) k)).sum := by
                refine Finset.sum_congr rfl fun π _ => ?_
                have h1 : treeCount (lab π.1) (k + 1) =
                    ((children (lab π.1) : Multiset TreeLabel).map
                      (fun c => treeCount c k)).sum := by
                  simp [treeCount]
                rw [h1, ← h_step π.1 π.2, Multiset.map_map]
                rfl
          _ = ∑ π : {π : Equiv.Perm (Fin n) // C π},
                ∑ g : {g : Fin (n + 1) // C (insertMax π.1 g)},
                  treeCount (lab (insertMax π.1 g.1)) k := by
                refine Finset.sum_congr rfl fun π _ => ?_
                change ∑ g ∈ Finset.univ.filter (fun g : Fin (n + 1) => C (insertMax π.1 g)),
                    treeCount (lab (insertMax π.1 g)) k = _
                exact Finset.sum_subtype (Finset.univ.filter fun g : Fin (n + 1) =>
                    C (insertMax π.1 g)) (p := fun g => C (insertMax π.1 g)) (by simp)
                    (fun g => treeCount (lab (insertMax π.1 g)) k)
          _ = ∑ p : (Σ π : {π : Equiv.Perm (Fin n) // C π},
                {g : Fin (n + 1) // C (insertMax π.1 g)}),
                  treeCount (lab (eStep p).1) k := by
                rw [Fintype.sum_sigma]
                rfl
          _ = ∑ σ : {σ : Equiv.Perm (Fin (n + 1)) // C σ}, treeCount (lab σ.1) k := by
                exact Fintype.sum_equiv eStep _ _ (fun _ => rfl)
      rw [hstep_sum, ih (n + 1)]
      rw [show (n + 1) + k = n + (k + 1) by omega]
  intro n
  have h0 := key n 0
  rw [Nat.zero_add] at h0
  rw [← h0]
  have : Unique {π : Equiv.Perm (Fin 0) // C π} :=
    { default := ⟨1, h_empty⟩
      uniq := fun ⟨π, _⟩ => Subtype.ext (Subsingleton.elim π 1) }
  rw [Fintype.sum_unique]
  rw [show (default : {π : Equiv.Perm (Fin 0) // C π}).1 = 1 from Subsingleton.elim _ 1, h_root]

end Conjectures.BursteinA218225
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticDefs.lean =====
section
/-! # The two avoidance classes and their joint statistic fibres

The target is Chern–Fu–Lin, Conjecture 6.1. Positions here are indexed from
zero (`Fin n`); translating all positions by one gives the paper's indexing.
-/

namespace Conjectures.ChernFuLinThreeStatistic

open BursteinA218225

def pat3124 : Fin 4 → ℕ := ![3, 1, 2, 4]

def InZ {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ContainsPattern π pat3124 ∧ ¬ ContainsPattern π pat42153 ∧ ¬ ContainsPattern π pat24153

def IsLeftMin {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j < i, π i < π j

def IsRightMax {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j > i, π j < π i

/-- Positions, rather than the values or just the number, of left-to-right minima. -/
def lmi {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ j < i, π i < π j

def rma {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, if ∀ j > i, π j < π i then 1 else 0

/-- Descents of the inverse permutation, comparing consecutive *values*. -/
def ides : {n : ℕ} → Equiv.Perm (Fin n) → ℕ
  | 0, _ => 0
  | n + 1, π => ∑ i : Fin n, if π.symm i.succ < π.symm i.castSucc then 1 else 0

noncomputable def fibreCount {n : ℕ} (P : Equiv.Perm (Fin n) → Prop)
    (L : Finset (Fin n)) (r d : ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // P π ∧ lmi π = L ∧ rma π = r ∧ ides π = d}

/-- The literal equidistribution proposition, including the empty length. -/
def Equidistributed : Prop :=
  ∀ (n : ℕ) (L : Finset (Fin n)) (r d : ℕ),
    fibreCount InX L r d = fibreCount InZ L r d

theorem inZ_deleteMax {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} (h : InZ π) :
    InZ (deleteMax π) :=
  ⟨fun hc => h.1 (containsPattern_of_deleteMax hc),
   fun hc => h.2.1 (containsPattern_of_deleteMax hc),
   fun hc => h.2.2 (containsPattern_of_deleteMax hc)⟩

@[simp] theorem mem_lmi {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ lmi π ↔ IsLeftMin π i := by simp [lmi, IsLeftMin]

/-- Adding a maximum preserves the left-minimum status of each old position. -/
theorem isLeftMin_insertMax_old {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1))
    (i : Fin n) : IsLeftMin (insertMax π g) (g.succAbove i) ↔ IsLeftMin π i := by
  constructor
  · intro h j hji
    exact (insertMax_order_iff π g i j).1 (h _ (Fin.strictMono_succAbove g hji))
  · intro h j
    refine g.succAboveCases ?_ (fun k => ?_) j
    · intro _
      simpa only [insertMax_apply_self, insertMax_apply_succAbove] using Fin.castSucc_lt_last (π i)
    · intro hki
      exact (insertMax_order_iff π g i k).2 (h _ ((Fin.strictMono_succAbove g).lt_iff_lt.1 hki))

theorem isLeftMin_insertMax_new {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1)) :
    IsLeftMin (insertMax π g) g ↔ g = 0 := by
  constructor
  · intro h
    by_contra hg
    have h0 := h 0 (Fin.pos_iff_ne_zero.mpr hg)
    rw [insertMax_apply_self] at h0
    exact (Fin.le_last _).not_gt h0
  · rintro rfl j hj
    exact (Fin.not_lt_zero j hj).elim

/-- Old maxima survive precisely to the right of the inserted maximum. -/
theorem isRightMax_insertMax_old {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1))
    (i : Fin n) : IsRightMax (insertMax π g) (g.succAbove i) ↔
      g < g.succAbove i ∧ IsRightMax π i := by
  constructor
  · intro h
    refine ⟨?_, fun j hij => (insertMax_order_iff π g j i).1
      (h _ (Fin.strictMono_succAbove g hij))⟩
    apply lt_of_le_of_ne _ (Fin.succAbove_ne g i).symm
    by_contra! hlt
    have hm := h _ hlt
    rw [insertMax_apply_self] at hm
    exact (Fin.le_last _).not_gt hm
  · rintro ⟨hg, h⟩ j
    refine g.succAboveCases ?_ (fun k => ?_) j
    · exact fun hij => (lt_asymm hg hij).elim
    · intro hik
      exact (insertMax_order_iff π g k i).2 (h _ ((Fin.strictMono_succAbove g).lt_iff_lt.1 hik))

theorem isRightMax_insertMax_new {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1)) :
    IsRightMax (insertMax π g) g := by
  intro j hj
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj.ne'
  simpa only [insertMax_apply_self, insertMax_apply_succAbove] using Fin.castSucc_lt_last (π k)

theorem rma_insertMax {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1)) :
    rma (insertMax π g) = 1 + ∑ i : Fin n,
      if g < g.succAbove i ∧ (∀ j > i, π j < π i) then 1 else 0 := by
  unfold rma
  rw [Fin.sum_univ_succAbove _ g]
  refine congrArg₂ Nat.add (if_pos (isRightMax_insertMax_new π g)) ?_
  apply Finset.sum_congr rfl
  intro i _
  exact if_congr (isRightMax_insertMax_old π g i) rfl rfl

@[simp] theorem insertMax_symm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1))
    (i : Fin n) : (insertMax π g).symm i.castSucc = g.succAbove (π.symm i) := by
  apply (insertMax π g).injective
  simp [insertMax_apply_succAbove]

/-- Only the comparison between the two largest values can create an inverse descent. -/
theorem ides_insertMax {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (g : Fin (n + 2)) :
    ides (insertMax π g) = ides π + if g < g.succAbove (maxGap π) then 1 else 0 := by
  simp only [ides]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.succ_castSucc, insertMax_symm_castSucc, insertMax_symm_castSucc]
    exact if_congr (Fin.strictMono_succAbove g).lt_iff_lt rfl rfl
  · change (if maxGap (insertMax π g) < _ then 1 else 0) = _
    rw [maxGap_insertMax, insertMax_symm_castSucc]; rfl

end Conjectures.ChernFuLinThreeStatistic
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticWeights.lean =====
section
/-! # Coefficient extraction for the marked distribution

Independent indeterminates for `rma` and `ides` keep equality of the weighted
counts equivalent to equality on every literal fibre, including weight zero.
-/

namespace Conjectures.ChernFuLinThreeStatistic

open BursteinA218225 Polynomial

abbrev WeightRing := Polynomial (Polynomial ℚ)
abbrev WeightField := FractionRing WeightRing

noncomputable def markedPolynomial {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) (L : Finset (Fin n)) :
    WeightRing := by
  classical
  exact ∑ π : Equiv.Perm (Fin n), if P π ∧ lmi π = L then
    Polynomial.monomial (ides π) (Polynomial.monomial (rma π) (1 : ℚ)) else 0

theorem markedPolynomial_coeff {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) (L : Finset (Fin n))
    (r d : ℕ) : ((markedPolynomial P L).coeff d).coeff r = (fibreCount P L r d : ℚ) := by
  classical
  unfold markedPolynomial fibreCount
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_boole]
  simp only [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro π _
  by_cases hP : P π <;> by_cases hL : lmi π = L <;> by_cases hr : rma π = r <;>
    by_cases hd : ides π = d <;> simp [hP,hL,hr,hd,Polynomial.coeff_monomial]

noncomputable def markedWeight {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) (L : Finset (Fin n)) :
    WeightField := algebraMap WeightRing WeightField (markedPolynomial P L)

theorem equidistributed_iff_markedWeight : Equidistributed ↔
    ∀ (n : ℕ) (L : Finset (Fin n)), markedWeight (@InX n) L = markedWeight (@InZ n) L := by
  constructor
  · intro h n L
    apply congrArg (algebraMap WeightRing WeightField)
    apply Polynomial.ext; intro d; apply Polynomial.ext; intro r
    rw [markedPolynomial_coeff,markedPolynomial_coeff,h n L r d]
  · intro h n L r d
    have hp := (IsFractionRing.injective WeightRing WeightField) (h n L)
    have hc := congrArg (fun p : WeightRing => (p.coeff d).coeff r) hp
    simp only [markedPolynomial_coeff,Nat.cast_inj] at hc
    exact hc

end Conjectures.ChernFuLinThreeStatistic
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticMarked.lean =====
section
/-! # Recovering the full marked distribution by length induction

A bit at a position means that the position is a left-to-right minimum. The
last set bit is the position of the global minimum. All terms of the minimum
recurrence use strictly shorter bit strings, including the term that replaces
the final (unmarked) letter of the collapsed core.
-/

namespace Conjectures.ChernFuLinThreeStatistic

open BursteinA218225

variable {R : Type*} [CommRing R]

noncomputable def scalar (F : List Bool → R) (n : ℕ) : R :=
  ∑ w : Fin n → Bool, F (List.ofFn w)

noncomputable def tails (F : List Bool → R) (n : ℕ) : R :=
  scalar F n + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, scalar F p.1 * scalar F p.2

/-- The common marked recurrence, after the identification `T = R + R²`.
`iz` is the reciprocal of the right-maximum weight in the application. -/
structure MarkedRecurrence (F : List Bool → R) (t z iz : R) : Prop where
  unmarked : ∀ n, F (List.replicate n false) = 0
  singleton : F [true] = z
  first : ∀ n, F (true :: List.replicate (n+1) false) = scalar F (n+1)
  last : ∀ u, u ≠ [] → F (u ++ [true]) = t*F u*z
  middle : ∀ u, u ≠ [] → ∀ n, F (u ++ true :: List.replicate (n+1) false) =
    t*F u*scalar F (n+1) + t*iz*F (u ++ [false])*tails F (n+1)

private theorem last_mark (w : List Bool) :
    (∃ n, w = List.replicate n false) ∨ ∃ u n, w = u ++ true :: List.replicate n false := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b w ih =>
    rcases ih with ⟨n,rfl⟩ | ⟨u,n,rfl⟩
    · cases b
      · exact Or.inl ⟨n+1,rfl⟩
      · exact Or.inr ⟨[],n,rfl⟩
    · exact Or.inr ⟨b::u,n,rfl⟩

theorem marked_unique {F G : List Bool → R} {t z iz : R}
    (hF : MarkedRecurrence F t z iz) (hG : MarkedRecurrence G t z iz) : F = G := by
  suffices ∀ n w, w.length = n → F w = G w by exact funext fun w => this _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs (k : ℕ) (hk : k< n) : scalar F k = scalar G k := by
      unfold scalar; exact Finset.sum_congr rfl fun w _ => ih k hk (List.ofFn w) List.length_ofFn
    have ht (k : ℕ) (hk : k< n) : tails F k = tails G k := by
      unfold tails; rw [hs k hk]; congr 1
      apply Finset.sum_congr rfl
      rintro ⟨a,b⟩ hab; have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      change scalar F a * scalar F b = _
      rw [hs a (by omega),hs b (by omega)]
    intro w hw
    rcases last_mark w with ⟨m,rfl⟩ | ⟨u,m,rfl⟩
    · rw [hF.unmarked,hG.unmarked]
    · simp only [List.length_append,List.length_cons,List.length_replicate] at hw
      cases u with
      | nil =>
        cases m with
        | zero => exact hF.singleton.trans hG.singleton.symm
        | succ j => exact (hF.first j).trans ((hs _ (by simp at hw; omega)).trans (hG.first j).symm)
      | cons b u =>
        simp only [List.length_cons] at hw
        have hU : F (b::u) = G (b::u) := ih _ (by simp; omega) _ rfl
        cases m with
        | zero => rw [show List.replicate 0 false = [] from rfl,hF.last (b::u) (by simp),
            hG.last (b::u) (by simp),hU]
        | succ j =>
          rw [hF.middle (b::u) (by simp),hG.middle (b::u) (by simp),hU,
            hs _ (by omega),ht _ (by omega),ih ((b::u)++[false]).length (by simp; omega) _ rfl]

def markedPositions (w : List Bool) : Finset (Fin w.length) :=
  Finset.univ.filter fun i : Fin w.length => w[i.val]

noncomputable def markWeight (zClass : Bool) (w : List Bool) : WeightField :=
  if w = [] then 0 else markedWeight (if zClass then InZ else InX) (markedPositions w)

private theorem cast_marked {n m : ℕ} (h : n=m) (z : Bool) (L : Finset (Fin n)) :
    markedWeight (if z then InZ else InX) L =
      markedWeight (if z then InZ else InX) (L.map (finCongr h).toEmbedding) := by
  subst m
  have hL : L.map (finCongr (rfl : n=n)).toEmbedding = L := Finset.ext fun i => by simp
  rw [hL]

private theorem empty_fibre (L : Finset (Fin 0)) (r d : ℕ) :
    fibreCount InX L r d = fibreCount InZ L r d := by
  have h : @InX 0 = @InZ 0 := by
    funext π; apply propext
    have hno {k} (hk : 0< k) (τ : Fin k → ℕ) : ¬ ContainsPattern π τ :=
      fun ⟨f,_,_⟩ => Fin.elim0 (f ⟨0,hk⟩)
    exact ⟨fun h => ⟨hno (by decide) _,h.2⟩,fun h => ⟨hno (by decide) _,h.2⟩⟩
  rw [h]

theorem equidistributed_of_marked_recurrences {t z iz : WeightField}
    (hX : MarkedRecurrence (markWeight false) t z iz)
    (hZ : MarkedRecurrence (markWeight true) t z iz) : Equidistributed := by
  apply equidistributed_iff_markedWeight.mpr
  intro n L
  cases n with
  | zero =>
    apply congrArg (algebraMap WeightRing WeightField); apply Polynomial.ext; intro d
    apply Polynomial.ext; intro r; rw [markedPolynomial_coeff,markedPolynomial_coeff,empty_fibre]
  | succ n =>
    let w := List.ofFn fun i : Fin (n+1) => decide (i ∈ L)
    have hw : w.length = n+1 := List.length_ofFn
    have hL : (markedPositions w).map (finCongr hw).toEmbedding = L := by
      ext i; rw [Finset.mem_map]; constructor
      · rintro ⟨j,hj,rfl⟩
        change (⟨j.val,by omega⟩ : Fin (n+1)) ∈ L
        simpa only [markedPositions,Finset.mem_filter,Finset.mem_univ,
          true_and,w,List.getElem_ofFn,decide_eq_true_eq] using hj
      · intro hi; refine ⟨Fin.cast hw.symm i,?_,by simp⟩
        simpa only [markedPositions,Finset.mem_filter,Finset.mem_univ,true_and,w,List.getElem_ofFn,
          decide_eq_true_eq,Fin.val_cast,Fin.eta] using hi
    have he := congrFun (marked_unique hX hZ) w
    have hn : w ≠ [] := fun e => by simp [e] at hw
    simp only [markWeight,hn,ite_false,Bool.false_eq_true,ite_true] at he
    calc
      _ = markedWeight InX (markedPositions w) := by simpa [hL] using (cast_marked hw false (markedPositions w)).symm
      _ = markedWeight InZ (markedPositions w) := he
      _ = _ := by simpa [hL] using cast_marked hw true (markedPositions w)

end Conjectures.ChernFuLinThreeStatistic
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticExpansion.lean =====
section
/-! # The minimum-split expansion

The five disjoint value ranges give a permutation of the full length from a
core permutation, a tail permutation, and a cut. `Decode` recovers the cut
and the two permutations from a literal avoider.
-/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

inductive Source where
  | minimum
  | left (q : ℕ)
  | right (v : ℕ)
  deriving DecidableEq

def Valid (m t r : ℕ) : Source → Prop
  | .minimum => True
  | .left q => q ≤ m ∧ q ≠ r
  | .right v => v < t

def enc (a b r : ℕ) : Source → ℕ
  | .minimum => 0
  | .left q => if q < r then a+1+q else a+b+q
  | .right v => if v < a then 1+v else r+1+v

def dec (a b r y : ℕ) : Source :=
  if y=0 then .minimum else if y≤ a then .right (y-1) else
  if y≤ a+r then .left (y-a-1) else if y≤ a+r+b then .right (y-r-1) else .left (y-a-b)

theorem dec_enc {m a b r : ℕ} {s : Source} (h : Valid m (a+b) r s) :
    dec a b r (enc a b r s) = s := by
  cases s <;> simp only [Valid] at h <;> simp only [enc,dec] <;> split_ifs <;> simp_all <;> omega

theorem enc_dec (a b r y : ℕ) : enc a b r (dec a b r y) = y := by
  unfold dec; split_ifs <;> simp only [enc] <;> (try split_ifs) <;> omega

theorem dec_valid {m a b r y : ℕ} (hr : r ≤ m) (hy : y < m+1+(a+b)) :
    Valid m (a+b) r (dec a b r y) := by
  unfold dec; split_ifs <;> simp only [Valid] <;> omega

theorem enc_lt {m a b r : ℕ} (hr : r ≤ m) {s : Source} (h : Valid m (a+b) r s) :
    enc a b r s < m+1+(a+b) := by
  cases s <;> simp only [Valid] at h <;> simp only [enc] <;> (try split_ifs) <;> omega

/-- The five value bands give a lossless reconstruction of all labels. -/
def valueEquiv (m a b r : ℕ) (hr : r ≤ m) : {s // Valid m (a+b) r s} ≃ Fin (m+1+(a+b)) where
  toFun s := ⟨enc a b r s,enc_lt hr s.2⟩
  invFun y := ⟨dec a b r y,dec_valid hr y.isLt⟩
  left_inv s := Subtype.ext (dec_enc s.2)
  right_inv y := Fin.ext (enc_dec a b r y.val)

/-- Use the last core position as the global minimum. -/
def posToSource {m t : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin t)) :
    Fin (m+1) ⊕ Fin t → {s // Valid m t (σ (Fin.last m)).val s}
  | .inl i => if hi : i=Fin.last m then ⟨.minimum,trivial⟩ else
    ⟨.left (σ i).val,Nat.le_of_lt_succ (σ i).isLt,fun e => hi (σ.injective (Fin.ext e))⟩
  | .inr j => ⟨.right (ν j).val,(ν j).isLt⟩

def sourceToPos {m t : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin t)) :
    {s // Valid m t (σ (Fin.last m)).val s} → Fin (m+1) ⊕ Fin t
  | ⟨.minimum,_⟩ => .inl (Fin.last m)
  | ⟨.left q,h⟩ => .inl (σ.symm ⟨q,Nat.lt_succ_of_le h.1⟩)
  | ⟨.right v,h⟩ => .inr (ν.symm ⟨v,h⟩)

def posEquiv {m t : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin t)) :
    Fin (m+1) ⊕ Fin t ≃ {s // Valid m t (σ (Fin.last m)).val s} where
  toFun := posToSource σ ν
  invFun := sourceToPos σ ν
  left_inv p := by
    rcases p with i|j
    · by_cases h : i=Fin.last m <;> simp [posToSource,sourceToPos,h]
    · simp [posToSource,sourceToPos]
  right_inv p := by
    rcases p with ⟨_ | q | v,h⟩
    · simp [sourceToPos,posToSource]
    · have hne : σ.symm (⟨q,Nat.lt_succ_of_le h.1⟩ : Fin (m+1)) ≠ Fin.last m := by
        intro e; apply h.2
        exact congrArg Fin.val (σ.symm_apply_eq.mp e)
      simp [sourceToPos,posToSource,hne]
    · simp [sourceToPos,posToSource]

/-- Expand any core and any right-hand permutation, with a specified low/high
cut, into an actual permutation of the sum length. -/
def expand {m a b : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin (a+b))) :
    Equiv.Perm (Fin (m+1+(a+b))) :=
  finSumFinEquiv.symm.trans ((posEquiv σ ν).trans (valueEquiv m a b _ (Fin.le_last (σ (Fin.last m)))))

theorem expand_minimum {m a b : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin (a+b))) :
    (expand σ ν ((Fin.last m).castAdd (a+b))).val = 0 := by
  simp [expand,posEquiv,valueEquiv,posToSource,enc]

theorem expand_left {m a b : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin (a+b)))
    (i : Fin (m+1)) (hi : i ≠ Fin.last m) : (expand σ ν (i.castAdd (a+b))).val =
      enc a b (σ (Fin.last m)).val (.left (σ i).val) := by
  simp [expand,posEquiv,valueEquiv,posToSource,hi]

theorem expand_right {m a b : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin (a+b)))
    (i : Fin (a+b)) : (expand σ ν (i.natAdd (m+1))).val =
      enc a b (σ (Fin.last m)).val (.right (ν i).val) := by
  simp [expand,posEquiv,valueEquiv,posToSource]

/-- For fixed bands and a prescribed terminal core rank, the data are
recoverable. Apply the decoder pointwise to recover every other core entry
and every tail entry. -/
theorem expand_injective_fixed {m a b : ℕ} {σ σ' : Equiv.Perm (Fin (m+1))}
    {ν ν' : Equiv.Perm (Fin (a+b))} (hr : σ (Fin.last m) = σ' (Fin.last m))
    (h : @expand m a b σ ν = expand σ' ν') : σ = σ' ∧ ν = ν' := by
  let r := (σ (Fin.last m)).val
  have hc {s s' : Source} (hs : Valid m (a+b) r s) (hs' : Valid m (a+b) r s')
      (h : enc a b r s = enc a b r s') : s=s' := by
    simpa only [dec_enc hs,dec_enc hs'] using congrArg (dec a b r) h
  constructor
  · apply Equiv.ext; intro i
    by_cases hi : i=Fin.last m
    · simpa [hi] using hr
    · have hh := congrArg (fun p : Equiv.Perm _ => (p (i.castAdd (a+b))).val) h
      simp only [expand_left _ _ _ hi,← hr] at hh
      have he : Source.left (σ i).val = .left (σ' i).val := hc
        ⟨Nat.le_of_lt_succ (σ i).isLt,fun e => hi (σ.injective (Fin.ext e))⟩
        ⟨Nat.le_of_lt_succ (σ' i).isLt,fun e => hi (σ'.injective ((Fin.ext e).trans hr))⟩ hh
      exact Fin.ext (Source.left.inj he)
  · apply Equiv.ext; intro i
    have hh := congrArg (fun p : Equiv.Perm _ => (p (i.natAdd (m+1))).val) h
    simp only [expand_right,← hr] at hh
    have he : Source.right (ν i).val = .right (ν' i).val := hc (ν i).isLt (ν' i).isLt hh
    exact Fin.ext (Source.right.inj he)

/-- The least value on the nonempty left side determines the low-block size
`a` without a choice of high representative. -/
theorem recover_low {m a b : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin (m+1)))
    (ν : Equiv.Perm (Fin (a+b))) (hc : b=0 ↔ σ (Fin.last m)=0) :
    (∀ i : Fin (m+1), i ≠ Fin.last m → a+1 ≤ (expand σ ν (i.castAdd (a+b))).val) ∧
    ∃ i : Fin (m+1), i ≠ Fin.last m ∧ (expand σ ν (i.castAdd (a+b))).val = a+1 := by
  constructor
  · intro i hi
    rw [expand_left _ _ _ hi]
    have hq : (σ i).val ≠ (σ (Fin.last m)).val := fun e => hi (σ.injective (Fin.ext e))
    simp only [enc]; split_ifs <;> omega
  · by_cases hb : b=0
    · have hr := hc.mp hb
      let q : Fin (m+1) := ⟨1,by omega⟩
      have hne : σ.symm q ≠ Fin.last m := by
        intro e; have h := (σ.symm_apply_eq.mp e).trans hr
        exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val h)
      exact ⟨_,hne,by rw [expand_left _ _ _ hne,Equiv.apply_symm_apply,hr,hb]; simp [enc,q]⟩
    · have hr : σ (Fin.last m) ≠ 0 := fun e => hb (hc.mpr e)
      have hne : σ.symm 0 ≠ Fin.last m := fun e => hr (σ.symm_apply_eq.mp e).symm
      have hpos : 0 < (σ (Fin.last m)).val := by exact Fin.pos_iff_ne_zero.mpr hr
      exact ⟨_,hne,by rw [expand_left _ _ _ hne,Equiv.apply_symm_apply]; simp [enc,hpos]⟩

end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticMinimum.lean =====
section
/-! # The minimum decomposition: restrictions forced by crossing occurrences

Write a nonempty permutation as `u 1 v`, and take a minimum-value entry `l`
of `u`. The right-hand letters below `π l` are the low block `A`; those above
`π l` form the high block `B`. All indices in the lemmas are literal positions
of the original permutation.
-/

namespace Conjectures.ChernFuLinThreeStatistic

open BursteinA218225

private theorem occurs2134 {n : ℕ} {π : Equiv.Perm (Fin n)} {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hba : π b < π a) (hac : π a < π c) (hcd' : π c < π d) :
    ContainsPattern π pat2134 := by
  refine ⟨![a,b,c,d], Fin.strictMono_iff_lt_succ.2 ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [pat2134] <;> omega

private theorem occurs3124 {n : ℕ} {π : Equiv.Perm (Fin n)} {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hbc' : π b < π c) (hca : π c < π a) (had : π a < π d) :
    ContainsPattern π pat3124 := by
  refine ⟨![a,b,c,d], Fin.strictMono_iff_lt_succ.2 ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [pat3124] <;> omega

/-- The two long obstructions differ only in the order of their two tops. -/
private theorem occursFive {n : ℕ} {π : Equiv.Perm (Fin n)} {p q b d c : Fin n}
    (hpb : p < b) (hqb : q < b) (hbd : b < d) (hdc : d < c)
    (hbp : π b < π p) (hpc : π p < π c) (hcq : π c < π q) (hqd : π q < π d) :
    ContainsPattern π pat42153 ∨ ContainsPattern π pat24153 := by
  have hpq : p ≠ q := fun e => (hpc.trans hcq).ne (congrArg π e)
  rcases lt_or_gt_of_ne hpq with h | h
  · right; refine ⟨![p,q,b,d,c], Fin.strictMono_iff_lt_succ.2 ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i j; fin_cases i <;> fin_cases j <;> simp [pat24153] <;> omega
  · left; refine ⟨![q,p,b,d,c], Fin.strictMono_iff_lt_succ.2 ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i j; fin_cases i <;> fin_cases j <;> simp [pat42153] <;> omega

/-- Reading left/right by increasing value never gives a subsequence `LRLR`.
Here `m` can even be any separating position whose value is below the four. -/
theorem noLRLR {n : ℕ} {π : Equiv.Perm (Fin n)} (h : InX π ∨ InZ π)
    {m p q r s : Fin n} (hpm : p < m) (hqm : q < m) (hmr : m < r) (hms : m < s)
    (hmp : π m < π p) (hpr : π p < π r) (hrq : π r < π q) (hqs : π q < π s) : False := by
  have hrs : r ≠ s := fun e => (hrq.trans hqs).ne (congrArg π e)
  rcases lt_or_gt_of_ne hrs with hrs | hsr
  · rcases h with hx | hz
    · exact hx.1 (occurs2134 hpm hmr hrs hmp hpr (hrq.trans hqs))
    · exact hz.1 (occurs3124 hqm hmr hrs (hmp.trans hpr) hrq hqs)
  · have hf := occursFive hpm hqm hms hsr hmp hpr hrq hqs
    rcases h with hx | hz
    · exact hf.elim hx.2.1 hx.2.2
    · exact hf.elim hz.2.1 hz.2.2

/-- The high right values constitute an interval: any entry whose value lies
strictly between two of them is again on the right. -/
theorem highBlock_convex {n : ℕ} {π : Equiv.Perm (Fin n)} (h : InX π ∨ InZ π)
    {l m r i s : Fin n} (hlm : l < m) (hmr : m < r) (hms : m < s)
    (hml : π m < π l) (hlr : π l < π r) (hri : π r < π i) (his : π i < π s) : m < i := by
  rcases lt_trichotomy i m with him | rfl | hmi
  · exact (noLRLR h hlm him hmr hms hml hlr hri his).elim
  · exact (lt_asymm hml (hlr.trans hri)).elim
  · exact hmi

/-- In `X`, the high right block is decreasing in positional order. -/
theorem highBlock_decreasing {n : ℕ} {π : Equiv.Perm (Fin n)} (hx : InX π)
    {l m i j : Fin n} (hlm : l < m) (hmi : m < i) (hij : i < j)
    (hml : π m < π l) (hli : π l < π i) : π j < π i := by
  apply lt_of_not_ge
  intro hv
  exact hx.1 (occurs2134 hlm hmi hij hml hli (lt_of_le_of_ne hv
    (fun e => hij.ne (π.injective e))))

/-- In `Z`, no low right entry precedes a high right entry. -/
theorem lowBlock_trails {n : ℕ} {π : Equiv.Perm (Fin n)} (hz : InZ π)
    {l m a b : Fin n} (hlm : l < m) (hma : m < a) (hmal : π m < π a)
    (hal : π a < π l) (hlb : π l < π b) : b < a := by
  apply lt_of_not_ge
  intro hab
  exact hz.1 (occurs3124 hlm hma (lt_of_le_of_ne hab
    (fun e => (hal.trans hlb).ne (congrArg π e))) hmal hal hlb)

/-- In `X`, every `213` in `A` has its middle strictly after every `B`.
The fourth position of the obstruction can be on either side of its `213` end. -/
theorem middle_after_high {n : ℕ} {π : Equiv.Perm (Fin n)} (hx : InX π)
    {l m p q c b : Fin n} (hlm : l < m) (hmp : m < p) (hpq : p < q) (hqc : q < c)
    (hqp : π q < π p) (hpc : π p < π c) (hcl : π c < π l) (hlb : π l < π b) : b < q := by
  have hqb : π q < π b := ((hqp.trans hpc).trans hcl).trans hlb
  have hcb : π c < π b := hcl.trans hlb
  by_contra! h
  have hqb' : q < b := lt_of_le_of_ne h (fun e => hqb.ne (congrArg π e))
  rcases lt_or_gt_of_ne (fun e : c = b => hcb.ne (congrArg π e)) with h | h
  · exact hx.1 (occurs2134 hpq hqc h hqp hpc hcb)
  · exact (occursFive hpq ((hlm.trans hmp).trans hpq) hqb' h hqp hpc hcl hlb).elim hx.2.1 hx.2.2

end Conjectures.ChernFuLinThreeStatistic
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticCrossing.lean =====
section
/-! # Exhaustion of the crossing cases in the minimum decomposition

An occurrence uses at most five points. Record the value interval containing
each point: `0` = minimum, `1` = low right block, `2` = lower left group,
`3` = high right block, `4` = upper left group. Position order must respect
the coarse decomposition left / minimum / right. The finite lemma below is
about the roles of the four or five *selected points*, not a length bound on
the containing permutation.
-/

namespace Conjectures.ChernFuLinThreeStatistic

open BursteinA218225

namespace Crossing

abbrev Role := Fin 5

def leftRole (c : Role) : Bool := c == 2 || c == 4

def side (c : Role) : Fin 3 := if leftRole c then 0 else if c = 0 then 1 else 2

def sameBlock {k : ℕ} (c : Fin k → Role) : Prop :=
  (∀ i, c i = 1) ∨ (∀ i, c i = 3) ∨
    ((∀ i, leftRole (c i) = true ∨ c i = 3) ∧
     (∀ i j, c i = 3 → c j = 3 → i = j))

def compatible {k : ℕ} (τ : Fin k → ℕ) (c : Fin k → Role) : Prop :=
  (∀ i j, i < j → side (c i) ≤ side (c j) ∧ ¬ (c i = 0 ∧ c j = 0)) ∧
  (∀ i j, τ i < τ j → c i ≤ c j)

def tailRules {k : ℕ} (isZ : Bool) (τ : Fin k → ℕ) (c : Fin k → Role) : Prop :=
  if isZ then ∀ i j, i < j → c i = 1 → c j ≠ 3
  else (∀ i j, i < j → c i = 3 → c j = 3 → τ j < τ i) ∧
    (∀ i j l b, i < j → j < l → j < b → c i = 1 → c j = 1 → c l = 1 → c b = 3 →
      τ j < τ i → ¬ τ i < τ l)

private def Good {k : ℕ} (z : Bool) (τ : Fin k → ℕ) (c : Fin k → Role) : Prop :=
  compatible τ c → tailRules z τ c → sameBlock c

private instance {k} (c : Fin k → Role) : Decidable (sameBlock c) := by
  unfold sameBlock; infer_instance

private instance {k} (τ : Fin k → ℕ) (c : Fin k → Role) : Decidable (compatible τ c) := by
  unfold compatible; infer_instance

set_option synthInstance.maxSize 512 in
private instance {k} (z : Bool) (τ : Fin k → ℕ) (c : Fin k → Role) : Decidable (tailRules z τ c) := by
  cases z <;> unfold tailRules <;> dsimp <;> infer_instance

private instance {k} (z : Bool) (τ : Fin k → ℕ) (c : Fin k → Role) : Decidable (Good z τ c) := by
  unfold Good; infer_instance

private def four (z : Bool) (τ : Fin 4 → ℕ) : Prop :=
  ∀ a b c d : Role, Good z τ ![a,b,c,d]

private def five (z : Bool) (τ : Fin 5 → ℕ) : Prop :=
  ∀ a b c d e : Role, Good z τ ![a,b,c,d,e]

private theorem of_four {z τ} (h : four z τ) (f : Fin 4 → Role) : Good z τ f := by
  have e : ![f 0,f 1,f 2,f 3] = f := by funext i; fin_cases i <;> rfl
  exact e ▸ h (f 0) (f 1) (f 2) (f 3)

private theorem of_five {z τ} (h : five z τ) (f : Fin 5 → Role) : Good z τ f := by
  have e : ![f 0,f 1,f 2,f 3,f 4] = f := by funext i; fin_cases i <;> rfl
  exact e ▸ h (f 0) (f 1) (f 2) (f 3) (f 4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem finite_cases :
    four false pat2134 ∧ four true pat3124 ∧ five false pat42153 ∧
    five true pat42153 ∧ five false pat24153 ∧ five true pat24153 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | unfold four | unfold five
  all_goals decide +kernel

def basis (z : Bool) {k : ℕ} (τ : Fin k → ℕ) : Prop :=
  (⟨k,τ⟩ : (n : ℕ) × (Fin n → ℕ)) = ⟨4, if z then pat3124 else pat2134⟩ ∨
  (⟨k,τ⟩ : (n : ℕ) × (Fin n → ℕ)) = ⟨5,pat42153⟩ ∨
  (⟨k,τ⟩ : (n : ℕ) × (Fin n → ℕ)) = ⟨5,pat24153⟩

theorem sameBlock_of_basis {k : ℕ} {z : Bool} {τ : Fin k → ℕ} (h : basis z τ)
    (c : Fin k → Role) (hc : compatible τ c) (ht : tailRules z τ c) : sameBlock c := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := finite_cases
  have hg : Good z τ c := by
    rcases h with e|e|e <;> cases e <;> cases z <;> first | apply of_four (by assumption) | apply of_five (by assumption)
  exact hg hc ht

/-- Geometric conditions on the value bands and the position of the minimum. -/
structure Layout {n : ℕ} (π : Equiv.Perm (Fin n)) where
  role : Fin n → Role
  pos : Monotone (side ∘ role)
  val : ∀ {i j}, π i < π j → role i ≤ role j
  uniqueMin : ∀ {i j}, role i = 0 → role j = 0 → i = j

def AvoidOn {n : ℕ} (π : Equiv.Perm (Fin n)) (z : Bool) (P : Fin n → Prop) : Prop :=
  ∀ {k : ℕ} {τ : Fin k → ℕ}, basis z τ → ∀ f : Fin k → Fin n, StrictMono f →
    (∀ i j, π (f i) < π (f j) ↔ τ i < τ j) → ¬ ∀ i, P (f i)

/-- Sufficiency of the minimum-decomposition conditions. `core` tests `u`
with at most one high right entry; it also covers an empty right block. -/
theorem avoid_of_layout {n : ℕ} {π : Equiv.Perm (Fin n)} {z : Bool} (L : Layout π)
    (hTail : tailRules z (fun i => (π i).val) L.role)
    (hA : AvoidOn π z (fun i => L.role i = 1)) (hB : AvoidOn π z (fun i => L.role i = 3))
    (hCore : ∀ b : Option (Fin n), AvoidOn π z (fun i => leftRole (L.role i) = true ∨
      (L.role i = 3 ∧ some i = b))) : AvoidOn π z (fun _ => True) := by
  intro k τ hτ f hf hπ _
  let c := L.role ∘ f
  have hc : compatible τ c :=
    ⟨fun i j hij => ⟨L.pos (hf hij).le, fun ⟨hi,hj⟩ => (hf hij).ne (L.uniqueMin hi hj)⟩,
     fun i j hij => L.val ((hπ i j).2 hij)⟩
  have ht : tailRules z τ c := by
    cases z
    · exact ⟨fun i j hij hi hj => (hπ j i).1 (hTail.1 _ _ (hf hij) hi hj),
        fun i j l b hij hjl hjb hi hj hl hb hji hil => hTail.2 _ _ _ _ (hf hij) (hf hjl)
          (hf hjb) hi hj hl hb ((hπ j i).2 hji) ((hπ i l).2 hil)⟩
    · exact fun i j hij hi hj => hTail _ _ (hf hij) hi hj
  rcases sameBlock_of_basis hτ c hc ht with h | h | ⟨hu,hone⟩
  · exact hA hτ f hf hπ h
  · exact hB hτ f hf hπ h
  · by_cases he : ∃ j, c j = 3
    · obtain ⟨j,hj⟩ := he
      apply hCore (some (f j)) hτ f hf hπ
      intro i; rcases hu i with hi | hi
      · exact Or.inl hi
      · exact Or.inr ⟨hi, congrArg (fun a => some (f a)) (hone i j hi hj)⟩
    · exact hCore none hτ f hf hπ (fun i => Or.inl ((hu i).resolve_right (fun e => he ⟨i,e⟩)))

end Crossing

end Conjectures.ChernFuLinThreeStatistic
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticSubword.lean =====
section
/-! # Standardized subwords of a literal permutation -/

namespace Conjectures.ChernFuLinThreeStatistic

open BursteinA218225 Crossing

/-- Read the chosen positions in order, replacing each of their values by its
rank among the chosen values. This includes the empty subword. -/
noncomputable def standardize {n : ℕ} (π : Equiv.Perm (Fin n)) (P : Finset (Fin n)) :
    Equiv.Perm (Fin P.card) :=
  (P.orderIsoOfFin rfl).toEquiv.trans ((Finset.equivMap π.toEmbedding P).trans
    ((P.map π.toEmbedding).orderIsoOfFin (Finset.card_map _)).symm.toEquiv)

theorem standardize_lt_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (P : Finset (Fin n))
    (i j : Fin P.card) : standardize π P i < standardize π P j ↔
      π (P.orderEmbOfFin rfl i) < π (P.orderEmbOfFin rfl j) :=
  ((P.map π.toEmbedding).orderIsoOfFin (Finset.card_map _)).symm.lt_iff_lt

theorem contains_standardize_iff {n k : ℕ} (π : Equiv.Perm (Fin n)) (P : Finset (Fin n))
    (τ : Fin k → ℕ) : ContainsPattern (standardize π P) τ ↔
    ∃ f : Fin k → Fin n, StrictMono f ∧ (∀ i j, π (f i) < π (f j) ↔ τ i < τ j) ∧
      ∀ i, f i ∈ P := by
  constructor
  · rintro ⟨f,hf,ho⟩
    refine ⟨P.orderEmbOfFin rfl ∘ f, (P.orderEmbOfFin rfl).strictMono.comp hf,
      fun i j => (standardize_lt_iff π P _ _).symm.trans (ho i j), fun i => ?_⟩
    exact P.orderEmbOfFin_mem rfl _
  · rintro ⟨f,hf,ho,hP⟩
    let g (i : Fin k) : Fin P.card := (P.orderIsoOfFin rfl).symm ⟨f i,hP i⟩
    have hgf (i : Fin k) : P.orderEmbOfFin rfl (g i) = f i :=
      congrArg Subtype.val ((P.orderIsoOfFin rfl).apply_symm_apply ⟨f i,hP i⟩)
    refine ⟨g, ?_, fun i j => by rw [standardize_lt_iff,hgf,hgf]; exact ho i j⟩
    intro i j hij
    apply (P.orderEmbOfFin rfl).lt_iff_lt.mp
    rw [hgf,hgf]; exact hf hij

/-- `false` selects `X`, `true` selects `Z`. -/
def inClass {n : ℕ} (z : Bool) (π : Equiv.Perm (Fin n)) : Prop := if z then InZ π else InX π

theorem inClass_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (z : Bool) : inClass z π ↔
    ∀ {k : ℕ} {τ : Fin k → ℕ}, basis z τ → ¬ ContainsPattern π τ := by
  constructor
  · intro h k τ hb; rcases hb with he | he | he <;> cases he <;> cases z
    all_goals first | exact h.1 | exact h.2.1 | exact h.2.2
  · intro h; cases z <;> exact ⟨h (Or.inl rfl), h (Or.inr (Or.inl rfl)), h (Or.inr (Or.inr rfl))⟩

theorem inClass_standardize_iff {n : ℕ} (z : Bool) (π : Equiv.Perm (Fin n))
    (P : Finset (Fin n)) : inClass z (standardize π P) ↔ AvoidOn π z (· ∈ P) := by
  rw [inClass_iff]
  constructor
  · intro h k τ hb f hf ho hp
    exact h hb ((contains_standardize_iff π P τ).2 ⟨f,hf,ho,hp⟩)
  · intro h k τ hb hc
    obtain ⟨f,hf,ho,hp⟩ := (contains_standardize_iff π P τ).1 hc
    exact h hb f hf ho hp

theorem inClass_standardize {n : ℕ} {π : Equiv.Perm (Fin n)} {z : Bool}
    (h : inClass z π) (P : Finset (Fin n)) : inClass z (standardize π P) := by
  apply (inClass_standardize_iff ..).2
  intro k τ hb f hf ho _
  exact (inClass_iff π z).1 h hb ⟨f,hf,ho⟩

end Conjectures.ChernFuLinThreeStatistic
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticDecomposition.lean =====
section
/-! # Minimum decomposition as a literal membership equivalence

`m` is the position of the global minimum and `l` a minimum-value position to
its left. The low and high right blocks are defined by comparing with `π l`.
The core tests use the prefix together with zero or one high entry, so the
statement includes the case where no high entry exists.
-/

namespace Conjectures.ChernFuLinThreeStatistic

open BursteinA218225 Crossing

section

variable {n : ℕ} (π : Equiv.Perm (Fin n)) (m l : Fin n)

def low (i : Fin n) : Prop := m < i ∧ π i < π l
def high (i : Fin n) : Prop := m < i ∧ π l < π i

def Divided : Prop := ∀ i j q, high π m l i → high π m l j →
  π i < π q → π q < π j → m < q

def cutRole (i : Fin n) : Role :=
  if i=m then 0 else if i< m then
    if ∃ r : Fin n, m< r ∧ π l<π r ∧ π r<π i then 4 else 2
  else if π i<π l then 1 else 3

theorem role_left (i : Fin n) : leftRole (cutRole π m l i) = true ↔ i < m := by
  unfold cutRole; split_ifs <;> simp_all [leftRole]

private theorem role_zero (i : Fin n) : cutRole π m l i = 0 ↔ i=m := by
  unfold cutRole; split_ifs <;> simp_all

theorem role_low (i : Fin n) : cutRole π m l i = 1 ↔ low π m l i := by
  unfold cutRole low; split_ifs <;> simp_all <;> omega

theorem role_high (hlm : l< m) (i : Fin n) : cutRole π m l i = 3 ↔ high π m l i := by
  rcases lt_trichotomy i m with hi | rfl | hi
  · simp [cutRole,high,hi,hi.ne,hi.not_gt]; split <;> decide
  · simp [cutRole,high]
  · have he : π i ≠ π l := fun e => (hlm.trans hi).ne (π.injective e).symm
    rcases lt_or_gt_of_ne he with hv | hv <;> simp [cutRole,high,hi,hi.ne',hi.not_gt,hv,hv.not_gt]

private theorem role_side (i : Fin n) : side (cutRole π m l i) =
    if i< m then 0 else if i=m then 1 else 2 := by
  unfold cutRole; split_ifs <;> simp_all [side,leftRole]

variable {π m l}

private theorem layout_of_divided (hm : ∀ i, i ≠ m → π m < π i) (hlm : l< m)
    (hl : ∀ i, i< m → π l ≤ π i) (hd : Divided π m l) :
    ∃ L : Layout π, L.role = cutRole π m l := by
  refine ⟨⟨cutRole π m l, ?_, ?_, ?_⟩,rfl⟩
  · intro i j hij
    simp only [Function.comp_apply,role_side]
    split_ifs <;> first | decide | omega
  · intro i j hij
    have hne : i ≠ j := fun e => hij.ne (congrArg π e)
    have upper (i j : Fin n) (hi : i< m) (hj : m< j) (hij : π i<π j)
        (hu : ∃ r, m< r ∧ π l<π r ∧ π r<π i) : False := by
      obtain ⟨r,hmr,hlr,hri⟩ := hu
      exact (lt_asymm hi) (hd r j i ⟨hmr,hlr⟩ ⟨hj,(hlr.trans hri).trans hij⟩ hri hij)
    have step : (∃ r, m< r ∧ π l<π r ∧ π r<π i) → ∃ r, m< r ∧ π l<π r ∧ π r<π j :=
      fun ⟨r,a,b,c⟩ => ⟨r,a,b,c.trans hij⟩
    have lowRight : m < i → π l < π i → ∃ r, m < r ∧ π l < π r ∧ π r < π j :=
      fun a b => ⟨i,a,b,hij⟩
    have eqi : π i = π l → i=l := fun e => π.injective e
    have hmi := hm i
    have hli := hl i
    unfold cutRole
    split_ifs <;> first | decide | omega | grind
  · intro i j hi hj
    exact ((role_zero π m l i).mp hi).trans ((role_zero π m l j).mp hj).symm

private theorem tail_of_mem {z : Bool} (hm : ∀ i, i ≠ m → π m < π i) (hlm : l< m)
    (h : inClass z π) : tailRules z (fun i => (π i).val) (cutRole π m l) := by
  cases z
  · constructor
    · intro i j hij hi _
      obtain ⟨hmi,hli⟩ := (role_high π m l hlm i).mp hi
      exact highBlock_decreasing h hlm hmi hij (hm l hlm.ne) hli
    · intro i j q b hij hjq hjb hi _ hq hb hji hiq
      obtain ⟨hmi,_⟩ := (role_low π m l i).mp hi
      exact (lt_asymm hjb) (middle_after_high h hlm hmi hij hjq hji hiq
        ((role_low π m l q).mp hq).2 ((role_high π m l hlm b).mp hb).2)
  · intro a b hab ha hb
    obtain ⟨hma,hal⟩ := (role_low π m l a).mp ha
    exact (lt_asymm hab) (lowBlock_trails h hlm hma (hm a hma.ne') hal
      ((role_high π m l hlm b).mp hb).2)

/-- Exact test for `u 1 v` with nonempty `u`, stated on standardized literal
permutations of their actual lengths. -/
theorem minimum_iff {z : Bool} (hm : ∀ i, i ≠ m → π m < π i) (hlm : l< m)
    (hl : ∀ i, i< m → π l ≤ π i) : inClass z π ↔
    Divided π m l ∧ tailRules z (fun i => (π i).val) (cutRole π m l) ∧
    inClass z (standardize π (Finset.univ.filter fun i => m < i ∧ π i < π l)) ∧
    inClass z (standardize π (Finset.univ.filter fun i => m < i ∧ π l < π i)) ∧
    (∀ b : Option (Fin n), inClass z (standardize π (Finset.univ.filter fun i =>
      i < m ∨ (m < i ∧ π l < π i) ∧ some i=b))) := by
  constructor
  · intro h
    have hxz : InX π ∨ InZ π := by cases z; exact Or.inl h; exact Or.inr h
    refine ⟨?_,tail_of_mem hm hlm h,inClass_standardize h _,inClass_standardize h _,
      fun _ => inClass_standardize h _⟩
    intro i j q hi hj hiq hqj
    exact highBlock_convex hxz hlm hi.1 hj.1 (hm l hlm.ne) hi.2 hiq hqj
  · rintro ⟨hd,ht,ha,hb,hcore⟩
    obtain ⟨L,hL⟩ := layout_of_divided hm hlm hl hd
    have aux (S : Finset (Fin n)) (h : inClass z (standardize π S)) : AvoidOn π z (· ∈ S) :=
      (inClass_standardize_iff z π S).mp h
    have hA : AvoidOn π z (fun i => L.role i=1) := by
      intro k τ hτ f hf ho hP
      exact aux _ ha hτ f hf ho (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (role_low π m l _).mp (hL ▸ hP i)⟩)
    have hB : AvoidOn π z (fun i => L.role i=3) := by
      intro k τ hτ f hf ho hP
      exact aux _ hb hτ f hf ho (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (role_high π m l hlm _).mp (hL ▸ hP i)⟩)
    have hC (b : Option (Fin n)) : AvoidOn π z (fun i => leftRole (L.role i) = true ∨
        (L.role i=3 ∧ some i=b)) := by
      intro k τ hτ f hf ho hP
      apply aux _ (hcore b) hτ f hf ho
      intro i; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      rcases hP i with hi | ⟨hi,he⟩
      · exact Or.inl ((role_left π m l _).mp (hL ▸ hi))
      · exact Or.inr ⟨(role_high π m l hlm _).mp (hL ▸ hi),he⟩
    have h : AvoidOn π z (fun _ => True) := avoid_of_layout L (hL ▸ ht) hA hB hC
    apply (inClass_iff π z).2
    rintro k τ hτ ⟨f,hf,ho⟩
    exact h hτ f hf ho (fun _ => trivial)

end
end Conjectures.ChernFuLinThreeStatistic
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticBands.lean =====
section
/-! # Recovering the two right-hand value intervals in the minimum split -/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

open Finset

/-- Right-hand labels form the union of a lowest interval and one further
interval, both disjoint from the minimum. A missing second interval has rank 0. -/
def Bands (a b r : ℕ) : Finset ℕ := Ico 1 (1+a) ∪ Ico (1+a+r) (1+a+r+b)

theorem bands_card (a b r : ℕ) : (Bands a b r).card = a+b := by
  unfold Bands
  rw [card_union_of_disjoint (Finset.disjoint_left.mpr (by
    intro i hi hi'; simp only [mem_Ico] at hi hi'; omega)),Nat.card_Ico,Nat.card_Ico]; omega

theorem enc_right_mem {a b r v : ℕ} (hv : v< a+b) : enc a b r (.right v) ∈ Bands a b r := by
  simp only [enc,Bands,mem_union,mem_Ico]; split_ifs <;> omega

theorem enc_left_not_mem {a b r q : ℕ} (hq : q ≠ r) : enc a b r (.left q) ∉ Bands a b r := by
  simp only [enc,Bands,mem_union,mem_Ico]; split_ifs <;> omega

theorem bands_unique {d a b r a' b' r' : ℕ} (hn : a+b=d) (hn' : a'+b'=d)
    (hc : b=0 ↔ r=0) (hc' : b'=0 ↔ r'=0)
    (h : Bands a b r = Bands a' b' r') : a=a' ∧ b=b' ∧ r=r' := by
  have memEq (y : ℕ) := Finset.ext_iff.mp h y
  simp only [Bands,mem_union,mem_Ico] at memEq
  have h₁ := memEq (1+a)
  have h₂ := memEq (1+a')
  have ha : a=a' := by omega
  have hb : b=b' := by omega
  have h₃ := memEq (1+a+r)
  have h₄ := memEq (1+a'+r')
  exact ⟨ha,hb,by omega⟩

def tailSet {m t : ℕ} (π : Equiv.Perm (Fin (m+1+t))) : Finset ℕ :=
  univ.image fun i : Fin t => (π (i.natAdd (m+1))).val

theorem tailSet_card {m t : ℕ} (π : Equiv.Perm (Fin (m+1+t))) : (tailSet π).card=t := by
  rw [tailSet,card_image_of_injective,card_univ,Fintype.card_fin]
  exact Fin.val_injective.comp (π.injective.comp (Fin.strictMono_natAdd _).injective)

theorem val_mem_tailSet {m t : ℕ} (π : Equiv.Perm (Fin (m+1+t))) (i : Fin (m+1+t)) :
    (π i).val ∈ tailSet π ↔ m < i.val := by
  simp only [tailSet,mem_image,mem_univ,true_and,Fin.val_inj,π.injective.eq_iff]
  constructor
  · rintro ⟨j,rfl⟩; change m< m+1+j.val; omega
  · intro hi
    exact ⟨⟨i.val-(m+1),by omega⟩,Fin.ext (by change m+1+(i.val-(m+1))=i.val; omega)⟩

/-- Compress any minimum-split permutation in either avoidance class into
its uniquely determined band parameters. This step uses convexity of the high
block; it does not assume an inverse to the expansion. -/
theorem exists_bands {m t : ℕ} {π : Equiv.Perm (Fin (m+1+t))} {z : Bool}
    (hm : 0< m) (hmn : (π ⟨m,by omega⟩).val=0) (hc : inClass z π) :
    ∃ a b r : ℕ, a+b=t ∧ r≤ m ∧ (b=0 ↔ r=0) ∧ tailSet π = Bands a b r := by
  let mid : Fin (m+1+t) := ⟨m,by omega⟩
  let S := tailSet π
  let N := m+1+t
  have hm0 : (π mid).val=0 := hmn
  have hN (y) (hy : y ∈ S) : y< N := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy; exact (π _).isLt
  have hzero : 0 ∉ S := by
    rw [← hm0]; exact fun e => (show ¬m< mid.val from (lt_irrefl _)) ((val_mem_tailSet π mid).mp e)
  let U := (univ : Finset (Fin m)).image fun i => (π ⟨i.val,by omega⟩).val
  have hu : U.Nonempty := ⟨_, mem_image.mpr ⟨⟨0,hm⟩,mem_univ _,rfl⟩⟩
  let k := U.min' hu
  obtain ⟨l,_,hv⟩ := mem_image.mp (min'_mem U hu)
  let p : Fin N := ⟨l.val,by omega⟩
  have hp : (π p).val=k := hv
  have hkm : k< N := hp ▸ (π p).isLt
  have hks : k ∉ S := by rw [← hp]; exact fun e => (by have := (val_mem_tailSet π p).mp e; dsimp [p] at this; omega)
  have hmne {i : Fin N} (hi : i ≠ mid) : 0<(π i).val := by
    by_contra! hv; exact hi (π.injective (Fin.ext (by omega)))
  have hkp : 0< k := hp ▸ hmne (by intro e; have := congrArg Fin.val e; dsimp [p,mid] at this; omega)
  have below {y : ℕ} (hy : 0< y) (hyk : y< k) : y ∈ S := by
    let i := π.symm ⟨y,by omega⟩
    have hi : (π i).val=y := congrArg Fin.val (π.apply_symm_apply _)
    rw [← hi]; apply (val_mem_tailSet π i).2
    by_contra! hle
    have him : i ≠ mid := fun e => by rw [e,hm0] at hi; omega
    have hi' : i.val< m := by change i ≠ ⟨m,_⟩ at him; exact lt_of_le_of_ne hle (fun e => him (Fin.ext e))
    have hu' : (π i).val ∈ U := mem_image.mpr ⟨⟨i.val,hi'⟩,mem_univ _,rfl⟩
    have := min'_le U _ hu'; change k≤_ at this; omega
  let H := S.filter (k<·)
  have hmemH (y : ℕ) : y∈H ↔ y∈S ∧ k< y := Finset.mem_filter
  have hS : S.card=t := tailSet_card π
  by_cases h : H.Nonempty
  · let lo := H.min' h
    let top := H.max' h
    have hlo := (hmemH lo).mp (min'_mem H h)
    have htop := (hmemH top).mp (max'_mem H h)
    have hle : lo≤ top := min'_le H _ (max'_mem H h)
    have hiN := hN top htop.1
    have convex {y : ℕ} (hy₁ : lo≤ y) (hy₂ : y≤ top) : y∈S := by
      rcases eq_or_lt_of_le hy₁ with rfl|hy₁; · exact hlo.1
      rcases eq_or_lt_of_le hy₂ with rfl|hy₂; · exact htop.1
      let i := π.symm ⟨lo,by omega⟩; let j := π.symm ⟨top,by omega⟩; let q := π.symm ⟨y,by omega⟩
      have hi : (π i).val=lo := congrArg Fin.val (π.apply_symm_apply _)
      have hj : (π j).val=top := congrArg Fin.val (π.apply_symm_apply _)
      have hq : (π q).val=y := congrArg Fin.val (π.apply_symm_apply _)
      have hL : BursteinA218225.InX π ∨ InZ π := by cases z <;> first | exact Or.inl hc | exact Or.inr hc
      have hip : mid < i := (val_mem_tailSet π i).1 (hi ▸ hlo.1)
      have hjp : mid < j := (val_mem_tailSet π j).1 (hj ▸ htop.1)
      rw [← hq]; exact (val_mem_tailSet π q).2 (highBlock_convex hL (show p < mid from l.isLt)
        hip hjp (by change (π mid).val < (π p).val; omega) (by change (π p).val < (π i).val; omega)
        (by change (π i).val < (π q).val; omega) (by change (π q).val < (π j).val; omega))
    let a := k-1; let b := top+1-lo; let r := lo-k
    have he : S=Bands a b r := by
      ext y; simp only [Bands,mem_union,mem_Ico]; dsimp [a,b,r]
      constructor
      · intro hy; have h0 : y≠0 := fun e => hzero (e ▸ hy)
        rcases lt_trichotomy y k with h|rfl|h
        · left; omega
        · exact (hks hy).elim
        · have hh := (hmemH y).2 ⟨hy,h⟩; have h1 : lo≤ y := min'_le _ _ hh; have h2 : y≤ top := le_max' _ _ hh
          right; omega
      · rintro (⟨h1,h2⟩|⟨h1,h2⟩); exact below (by omega) (by omega); exact convex (by omega) (by omega)
    have hab : a+b=t := (bands_card a b r).symm.trans ((congrArg Finset.card he).symm.trans hS)
    refine ⟨a,b,r,hab,?_,?_,he⟩ <;> dsimp [a,b,r,N] at * <;> omega
  · have he : S=Bands (k-1) 0 0 := by
      ext y; simp only [Bands,mem_union,mem_Ico]; constructor
      · intro hy; have h0 : y≠0 := fun e => hzero (e ▸ hy)
        have hk : y≠k := fun e => hks (e ▸ hy)
        have hle : ¬ k< y := fun e => h ⟨y,(hmemH y).2 ⟨hy,e⟩⟩
        left; omega
      · rintro (⟨h1,h2⟩|⟨h1,h2⟩); exact below (by omega) (by omega); omega
    exact ⟨k-1,0,0,(bands_card ..).symm.trans ((congrArg Finset.card he).symm.trans hS),by omega,Iff.rfl,he⟩

end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticDecode.lean =====
section
/-! # Counting equivalence for the core, cut and tail of a divided permutation -/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

open Finset

theorem tailSet_expand {m a b : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin (a+b))) :
    tailSet (expand σ ν) = Bands a b (σ (Fin.last m)).val := by
  apply eq_of_subset_of_card_le _ (by rw [bands_card,tailSet_card])
  rintro y hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  rw [expand_right]; exact enc_right_mem (ν j).isLt

/-- If the actual right values are the two specified bands, decoding the
core and tail always succeeds. The chosen ranks are permutations, rather
than arbitrary functions; injectivity follows from the literal `π`. -/
theorem decode_fixed {m a b r : ℕ} (hr : r≤ m) (π : Equiv.Perm (Fin (m+1+(a+b))))
    (h0 : (π ((Fin.last m).castAdd (a+b))).val=0) (hB : tailSet π = Bands a b r) :
    ∃ (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin (a+b))),
      (σ (Fin.last m)).val=r ∧ expand σ ν=π := by
  classical
  let mid := (Fin.last m).castAdd (a+b)
  have nz {i} (hi : i ≠ mid) : (π i).val ≠ 0 := fun e => hi (π.injective (Fin.ext (e.trans h0.symm)))
  have leftInfo (i : Fin (m+1)) (hi : i ≠ Fin.last m) :
      ∃ q : Fin (m+1), q.val ≠ r ∧ enc a b r (.left q.val) = (π (i.castAdd (a+b))).val := by
    let y := (π (i.castAdd (a+b))).val
    have hyn : y ≠ 0 := nz (fun e => hi ((Fin.strictMono_castAdd _).injective e))
    have hym : y ∉ Bands a b r := by
      rw [← hB,val_mem_tailSet]; change ¬ m < i.val; omega
    have hv : Valid m (a+b) r (dec a b r y) := dec_valid hr (π _).isLt
    have he := enc_dec a b r y
    cases eq : dec a b r y with
    | minimum => rw [eq] at he; exact (hyn he.symm).elim
    | left q => rw [eq] at hv he; exact ⟨⟨q,Nat.lt_succ_of_le hv.1⟩,hv.2,he⟩
    | right v => rw [eq] at hv he; exact (hym (he ▸ enc_right_mem hv)).elim
  have rightInfo (i : Fin (a+b)) :
      ∃ v : Fin (a+b), enc a b r (.right v.val) = (π (i.natAdd (m+1))).val := by
    let y := (π (i.natAdd (m+1))).val
    have hym : y ∈ Bands a b r := by rw [← hB]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have hyn : y ≠ 0 := fun e => by simp [e,Bands] at hym
    have hv : Valid m (a+b) r (dec a b r y) := dec_valid hr (π _).isLt
    have he := enc_dec a b r y
    cases eq : dec a b r y with
    | minimum => rw [eq] at he; exact (hyn he.symm).elim
    | left q => rw [eq] at hv he; exact ((enc_left_not_mem hv.2) (he ▸ hym)).elim
    | right v => rw [eq] at hv he; exact ⟨⟨v,hv⟩,he⟩
  let f (i : Fin (m+1)) := if hi : i=Fin.last m then (⟨r,Nat.lt_succ_of_le hr⟩ : Fin (m+1))
    else (leftInfo i hi).choose
  let g (i : Fin (a+b)) := (rightInfo i).choose
  have hf0 : (f (Fin.last m)).val=r := by simp [f]
  have hf {i : Fin (m+1)} (hi : i≠Fin.last m) : (f i).val ≠ r ∧
      enc a b r (.left (f i).val) = (π (i.castAdd (a+b))).val := by
    simpa only [f,dif_neg hi] using (leftInfo i hi).choose_spec
  have hg (i : Fin (a+b)) : enc a b r (.right (g i).val) = (π (i.natAdd (m+1))).val :=
    (rightInfo i).choose_spec
  have hfI : Function.Injective f := by
    intro i j e
    by_cases hi : i=Fin.last m
    · subst i; by_contra h; exact (hf (Ne.symm h)).1 ((congrArg Fin.val e).symm.trans hf0)
    by_cases hj : j=Fin.last m
    · subst j; exact ((hf hi).1 ((congrArg Fin.val e).trans hf0)).elim
    have H := (hf hi).2.symm.trans ((congrArg (fun v : Fin (m+1) => enc a b r (.left v.val)) e).trans (hf hj).2)
    exact (Fin.strictMono_castAdd _).injective (π.injective (Fin.ext H))
  have hgI : Function.Injective g := by
    intro i j e
    have H := (hg i).symm.trans ((congrArg (fun v : Fin (a+b) => enc a b r (.right v.val)) e).trans (hg j))
    exact (Fin.strictMono_natAdd _).injective (π.injective (Fin.ext H))
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfI,rfl⟩)
  let ν := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hgI,rfl⟩)
  have hσ : (σ (Fin.last m)).val=r := hf0
  refine ⟨σ,ν,hσ,Equiv.ext (fun i => Fin.ext ?_)⟩
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · by_cases hi : i=Fin.last m
    · subst i; exact (expand_minimum σ ν).trans h0.symm
    · rw [expand_left _ _ _ hi,hσ]; exact (hf hi).2
  · rw [expand_right,hσ]; exact hg j

structure Code (m t : ℕ) where
  a : ℕ
  b : ℕ
  total : a+b=t
  core : Equiv.Perm (Fin (m+1))
  tail : Equiv.Perm (Fin (a+b))
  canonical : b=0 ↔ (core (Fin.last m)).val=0

def Code.word {m t : ℕ} (c : Code m t) : Equiv.Perm (Fin (m+1+t)) := c.total ▸ expand c.core c.tail

theorem code_bands {m t : ℕ} (c : Code m t) : tailSet c.word = Bands c.a c.b (c.core (Fin.last m)).val := by
  rcases c with ⟨a,b,rfl,σ,ν,hc⟩; exact tailSet_expand σ ν

theorem code_injective {m t : ℕ} : Function.Injective (@Code.word m t) := by
  rintro ⟨a,b,rfl,σ,ν,hc⟩ ⟨a',b',hs',σ',ν',hc'⟩ hw
  have he := (code_bands _).symm.trans ((congrArg tailSet hw).trans (code_bands _))
  obtain ⟨e,e',hr⟩ := bands_unique rfl hs' hc hc' he
  subst a'; subst b'
  change expand σ ν = expand σ' ν' at hw
  obtain ⟨rfl,rfl⟩ := expand_injective_fixed (Fin.ext hr) hw
  rfl

theorem code_exists_of_mem {m t : ℕ} (hm : 0< m) {π : Equiv.Perm (Fin (m+1+t))} {z : Bool}
    (h0 : (π ⟨m,by omega⟩).val=0) (hc : inClass z π) : ∃ c : Code m t, c.word=π := by
  obtain ⟨a,b,r,hab,hr,hcan,hB⟩ := exists_bands hm h0 hc
  subst t
  obtain ⟨σ,ν,hσ,he⟩ := decode_fixed hr π h0 hB
  exact ⟨⟨a,b,rfl,σ,ν,by rwa [hσ]⟩,he⟩

theorem code_minimum {m t : ℕ} (c : Code m t) : (c.word ⟨m,by omega⟩).val=0 := by
  rcases c with ⟨a,b,rfl,σ,ν,hc⟩; exact expand_minimum σ ν

/-- The canonical minimum-split codes parametrise a literal class fibre. The
extra predicate can specify *any* statistics of the original permutation. -/
noncomputable def classCodeEquiv {m t : ℕ} (hm : 0< m) (z : Bool)
    (P : Equiv.Perm (Fin (m+1+t)) → Prop) :
    {c : Code m t // inClass z c.word ∧ P c.word} ≃
    {π : Equiv.Perm (Fin (m+1+t)) // inClass z π ∧ P π ∧ (π ⟨m,by omega⟩).val=0} :=
  Equiv.ofBijective (fun c => ⟨c.val.word,c.property.1,c.property.2,code_minimum _⟩) <| by
    constructor
    · intro c c' he; exact Subtype.ext (code_injective (congrArg Subtype.val he))
    · rintro ⟨π,hπ,hP,h0⟩
      obtain ⟨c,rfl⟩ := code_exists_of_mem hm h0 hπ
      exact ⟨⟨c,hπ,hP⟩,rfl⟩

end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticSplitStats.lean =====
section
/-! # Marked positions and right maxima of the expanded word -/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

variable {m a b : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin (a+b)))

theorem left_order {i j : Fin (m+1)} (hi : i ≠ Fin.last m) (hj : j ≠ Fin.last m) :
    expand σ ν (i.castAdd (a+b)) < expand σ ν (j.castAdd (a+b)) ↔ σ i < σ j := by
  rw [Fin.lt_def,expand_left _ _ _ hi,expand_left _ _ _ hj,Fin.lt_def]
  have h₁ : (σ i).val ≠ (σ (Fin.last m)).val := fun e => hi (σ.injective (Fin.ext e))
  have h₂ : (σ j).val ≠ (σ (Fin.last m)).val := fun e => hj (σ.injective (Fin.ext e))
  simp only [enc]; split_ifs <;> omega

theorem right_order (i j : Fin (a+b)) :
    expand σ ν (i.natAdd (m+1)) < expand σ ν (j.natAdd (m+1)) ↔ ν i < ν j := by
  rw [Fin.lt_def,expand_right,expand_right,Fin.lt_def]; simp only [enc]; split_ifs <;> omega

private theorem mid_lt {i : Fin (m+1+(a+b))} (hi : i ≠ (Fin.last m).castAdd (a+b)) :
    expand σ ν ((Fin.last m).castAdd (a+b)) < expand σ ν i := by
  have hn := (expand σ ν).injective.ne hi
  rw [Fin.ne_iff_vne,expand_minimum] at hn
  rw [Fin.lt_def,expand_minimum]; omega

theorem leftMin_prefix {i : Fin (m+1)} (hi : i ≠ Fin.last m) :
    IsLeftMin (expand σ ν) (i.castAdd (a+b)) ↔ IsLeftMin σ i := by
  constructor
  · intro h j hji
    have hj : j ≠ Fin.last m := (hji.trans_le (Fin.le_last i)).ne
    exact (left_order σ ν hi hj).1 (h _ ((Fin.strictMono_castAdd _) hji))
  · intro h j
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j
    · have hji : j < i := ((Fin.strictMono_castAdd _).lt_iff_lt).1 hj
      exact (left_order σ ν hi (hji.trans_le (Fin.le_last i)).ne).2 (h j hji)
    · change m+1+j.val < i.val at hj; omega

theorem leftMin_middle : IsLeftMin (expand σ ν) ((Fin.last m).castAdd (a+b)) :=
  fun _ hj => mid_lt σ ν hj.ne

theorem not_leftMin_right (j : Fin (a+b)) : ¬IsLeftMin (expand σ ν) (j.natAdd (m+1)) := by
  have hpos : (Fin.last m).castAdd (a+b) < j.natAdd (m+1) := by change m< m+1+j.val; omega
  exact fun h => lt_asymm (mid_lt σ ν hpos.ne') (h _ hpos)

theorem rightMax_right (i : Fin (a+b)) :
    IsRightMax (expand σ ν) (i.natAdd (m+1)) ↔ IsRightMax ν i := by
  constructor
  · intro h j hij; exact (right_order σ ν j i).1 (h _ ((Fin.strictMono_natAdd _) hij))
  · intro h j
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j
    · change m+1+i.val< j.val at hj; omega
    · exact (right_order σ ν j i).2 (h j ((Fin.strictMono_natAdd _).lt_iff_lt.1 hj))

theorem rightMax_middle : IsRightMax (expand σ ν) ((Fin.last m).castAdd (a+b)) ↔ a+b=0 := by
  constructor
  · intro h; by_contra hn
    let j : Fin (a+b) := ⟨0,by omega⟩
    have hj : (Fin.last m).castAdd (a+b) < j.natAdd (m+1) := by change m< m+1+j.val; omega
    exact lt_asymm (mid_lt σ ν hj.ne') (h _ hj)
  · intro h j hj; change m< j.val at hj; omega

theorem rightMax_prefix (hcan : b=0 ↔ (σ (Fin.last m)).val=0) {i : Fin (m+1)} (hi : i≠Fin.last m) :
    IsRightMax (expand σ ν) (i.castAdd (a+b)) ↔ IsRightMax σ i := by
  let r := (σ (Fin.last m)).val
  have hi' : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hi
  have hq : (σ i).val ≠ r := fun e => hi (σ.injective (Fin.ext e))
  constructor
  · intro h j hij
    by_cases hj : j=Fin.last m
    · subst j
      change r < (σ i).val
      by_contra! hle
      have hb : 0< b := by by_contra! h0; have := hcan.1 (show b=0 by omega); change r=0 at this; omega
      let j := ν.symm (⟨a,by omega⟩ : Fin (a+b))
      have hj : (ν j).val=a := congrArg Fin.val (ν.apply_symm_apply _)
      have hh := h (j.natAdd (m+1)) (by change i.val< m+1+j.val; omega)
      rw [Fin.lt_def,expand_right,expand_left _ _ _ hi,hj] at hh
      simp only [enc] at hh; split_ifs at hh <;> dsimp only [r] at * <;> omega
    · exact (left_order σ ν hj hi).1 (h _ ((Fin.strictMono_castAdd _) hij))
  · intro h j
    have hri := h _ hi'
    refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) j
    · by_cases he : j=Fin.last m
      · subst j; exact mid_lt σ ν ((Fin.strictMono_castAdd _).injective.ne hi)
      · exact (left_order σ ν he hi).2 (h j ((Fin.strictMono_castAdd _).lt_iff_lt.1 hj))
    · rw [Fin.lt_def,expand_right,expand_left _ _ _ hi]
      change (σ (Fin.last m)).val < (σ i).val at hri
      simp only [enc]; split_ifs <;> omega

/-- The terminal core maximum is always counted. In the expanded word its
replacement is a right maximum exactly when the tail is empty. -/
theorem rma_expand (hcan : b=0 ↔ (σ (Fin.last m)).val=0) :
    rma (expand σ ν) + 1 = rma σ + rma ν + if a+b=0 then 1 else 0 := by
  let indicator {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) := if ∀ j > i, π j < π i then 1 else 0
  change (∑ i, indicator (expand σ ν) i) + 1 = (∑ i, indicator σ i) + (∑ j, indicator ν j) + _
  rw [Fin.sum_univ_add,Fin.sum_univ_castSucc (fun i => indicator (expand σ ν) (i.castAdd (a+b))),
    Fin.sum_univ_castSucc (indicator σ)]
  have hp : (∑ i : Fin m, indicator (expand σ ν) (i.castSucc.castAdd (a+b))) =
      ∑ i : Fin m, indicator σ i.castSucc := Finset.sum_congr rfl fun i _ =>
    if_congr (rightMax_prefix σ ν hcan (Fin.castSucc_ne_last i)) rfl rfl
  have ht : (∑ i : Fin (a+b), indicator (expand σ ν) (i.natAdd (m+1))) = ∑ i, indicator ν i :=
    Finset.sum_congr rfl fun i _ => if_congr (rightMax_right σ ν i) rfl rfl
  have hM : indicator (expand σ ν) ((Fin.last m).castAdd (a+b)) = (if a+b=0 then 1 else 0) :=
    if_congr (rightMax_middle σ ν) rfl rfl
  have hs : indicator σ (Fin.last m) = 1 := if_pos (fun j hj => ((Fin.le_last j).not_gt hj).elim)
  rw [hp,ht,hM,hs]; omega

end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticFibre.lean =====
section
/-! # Enumeration on the actual fibre of a prescribed set of minimum positions -/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

open Finset

/-- Transport a prescribed prefix set of marks to the ambient word and mark
the global minimum. Positions after it are unmarked. -/
def marksAt (t : ℕ) {m : ℕ} (U : Finset (Fin m)) : Finset (Fin (m+1+t)) :=
  insert ((Fin.last m).castAdd t) (U.map (Fin.castLEEmb (by omega)))

theorem mem_marksAt {m t : ℕ} {U : Finset (Fin m)} (i : Fin (m+1+t)) :
    i ∈ marksAt t U ↔ i.val=m ∨ ∃ j : Fin m, j ∈ U ∧ j.val=i.val := by
  simp only [marksAt,Finset.mem_insert,Finset.mem_map,Fin.ext_iff]; rfl

theorem min_of_lmi_marks {m t : ℕ} {π : Equiv.Perm (Fin (m+1+t))} {U : Finset (Fin m)}
    (h : lmi π = marksAt t U) : (π ⟨m,by omega⟩).val=0 := by
  let mid : Fin (m+1+t) := ⟨m,by omega⟩
  let i := π.symm (⟨0,by omega⟩ : Fin (m+1+t))
  have hi : (π i).val=0 := congrArg Fin.val (π.apply_symm_apply _)
  have hli : i ∈ lmi π := mem_lmi.mpr fun j hj => lt_of_le_of_ne (by change (π i).val ≤ _; omega)
    (π.injective.ne hj.ne')
  rw [h,mem_marksAt] at hli
  have hm : IsLeftMin π mid := mem_lmi.mp (h ▸ (mem_marksAt mid).2 (Or.inl rfl))
  rcases hli with he|⟨j,_,he⟩
  · change (π mid).val=0; rw [← show i=mid from Fin.ext he]; exact hi
  · have e := hm i (by change i.val< m; omega); change (π mid).val < (π i).val at e; omega

def prefixMarks {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) : Finset (Fin m) :=
  univ.filter fun i => i.castSucc ∈ lmi σ

theorem lmi_expand {m a b : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin (a+b))) :
    lmi (expand σ ν) = marksAt (a+b) (prefixMarks σ) := by
  ext i; rw [mem_lmi,mem_marksAt]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · exact iff_of_true (leftMin_middle σ ν) (Or.inl rfl)
    · rw [leftMin_prefix σ ν (Fin.castSucc_ne_last j)]
      constructor
      · intro hj; right; exact ⟨j,mem_filter.mpr ⟨mem_univ _,mem_lmi.mpr hj⟩,rfl⟩
      · rintro (he|⟨k,hk,hkj⟩)
        · change j.val=m at he; omega
        · have he : k=j := Fin.ext hkj; subst k; exact mem_lmi.mp (mem_filter.mp hk).2
  · rw [iff_false_left (not_leftMin_right σ ν j)]
    rintro (he|⟨k,_,he⟩) <;> change _ = _ at he <;> simp only [Fin.val_natAdd] at he <;> omega

theorem code_lmi {m t : ℕ} (c : Code m t) : lmi c.word = marksAt t (prefixMarks c.core) := by
  rcases c with ⟨a,b,rfl,σ,ν,hcan⟩; exact lmi_expand σ ν

theorem marksAt_injective (m t : ℕ) : Function.Injective (@marksAt t m) := by
  intro U V he; ext j
  let i := (j.castSucc).castAdd t
  have hU (S : Finset (Fin m)) : i ∈ marksAt t S ↔ j ∈ S := by
    rw [mem_marksAt]; constructor
    · rintro (e|⟨k,hk,he⟩); · exact (j.isLt.ne e).elim
      exact (show k=j from Fin.ext he) ▸ hk
    · exact fun hj => Or.inr ⟨j,hj,rfl⟩
  rw [← hU U,he,hU V]

/-- An actual equivalence of marked fibres.
Core marks can be prescribed before constructing the expanded permutation. -/
noncomputable def markedCodeEquiv {m t : ℕ} (hm : 0< m) (z : Bool) (U : Finset (Fin m)) :
    {c : Code m t // inClass z c.word ∧ prefixMarks c.core=U} ≃
      {π : Equiv.Perm (Fin (m+1+t)) // inClass z π ∧ lmi π=marksAt t U} :=
    Equiv.ofBijective (fun c => ⟨c.val.word,c.property.1,(code_lmi _).trans (congrArg _ c.property.2)⟩) <| by
      constructor
      · exact fun _ _ h => Subtype.ext (code_injective (congrArg Subtype.val h))
      · rintro ⟨π,hπ,hL⟩; obtain ⟨c,rfl⟩ := code_exists_of_mem hm (min_of_lmi_marks hL) hπ
        exact ⟨⟨c,hπ,marksAt_injective m t ((code_lmi c).symm.trans hL)⟩,rfl⟩

instance {m t : ℕ} : Finite (Code m t) := Finite.of_injective _ code_injective

noncomputable section
open Classical

/-- Sum any weight over actual permutations with exactly these minima. -/
theorem sum_markedCodes {m t : ℕ} (hm : 0< m) (z : Bool) (U : Finset (Fin m))
    {R : Type*} [AddCommMonoid R] (w : Equiv.Perm (Fin (m+1+t)) → R) :
    letI := Fintype.ofFinite (Code m t)
    (∑ c : {c : Code m t // inClass z c.word ∧ prefixMarks c.core=U}, w c.val.word) =
      ∑ π : {π : Equiv.Perm (Fin (m+1+t)) // inClass z π ∧ lmi π=marksAt t U}, w π.val := by
  let _ := Fintype.ofFinite (Code m t)
  exact Fintype.sum_equiv (markedCodeEquiv hm z U) _ _ (fun _ => rfl)

end

end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticIDes.lean =====
section
/-! # Inverse descents across the value bands of the minimum split -/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

/-- Inverse positions, extended by a sentinel outside the value range. -/
def pos {n : ℕ} (π : Equiv.Perm (Fin n)) (y : ℕ) : ℕ :=
  if h : y< n then (π.symm ⟨y,h⟩).val else n

/-- Consecutive descents *within* an interval of values. -/
def internal (f : ℕ → ℕ) (i len : ℕ) := ∑ j ∈ Finset.range (len-1),
  if f (i+j+1) < f (i+j) then 1 else 0

theorem ides_internal {n : ℕ} (π : Equiv.Perm (Fin n)) : ides π = internal (pos π) 0 n := by
  cases n with
  | zero => simp [ides,internal]
  | succ n =>
    simp only [ides,internal,Nat.add_sub_cancel,zero_add,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro i _
    simp only [pos,dif_pos (by omega : i.val+1< n+1),dif_pos (by omega : i.val< n+1)]
    rfl

def join (f : ℕ → ℕ) (i n m : ℕ) :=
  if 0< n ∧ 0< m ∧ f (i+n)< f (i+n-1) then 1 else 0

theorem internal_add (f : ℕ → ℕ) (i n m : ℕ) : internal f i (n+m) =
    internal f i n + internal f (i+n) m + join f i n m := by
  cases n with
  | zero => simp [internal,join]
  | succ n =>
    cases m with
    | zero => simp [internal,join]
    | succ m =>
      simp only [internal,Nat.succ_sub_one,show n+1+(m+1)-1=(n+1)+m by omega,Finset.sum_range_add,
        Finset.sum_range_succ (n:=n),join,Nat.zero_lt_succ,true_and,Nat.add_succ_sub_one]
      simp only [Nat.add_assoc]; ac_rfl

theorem internal_copy {f g : ℕ → ℕ} {lo old len off : ℕ}
    (h : ∀ j, j< len → f (lo+j)=off+g (old+j)) : internal f lo len = internal g old len := by
  apply Finset.sum_congr rfl; intro j hj
  have hj' := Finset.mem_range.mp hj
  have h' := h (j+1) (by omega)
  rw [← Nat.add_assoc,← Nat.add_assoc] at h'
  rw [h',h j (by omega)]; simp

theorem pos_of_apply {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} {y : ℕ}
    (h : (π i).val=y) : pos π y=i.val := by subst y; simp [pos]

variable {m a b : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin (a+b)))

theorem pos_min : pos (expand σ ν) 0 = m := pos_of_apply (expand_minimum σ ν)

theorem pos_left {q : ℕ} (hq : q< m+1) (hr : q≠(σ (Fin.last m)).val) :
    pos (expand σ ν) (enc a b (σ (Fin.last m)).val (.left q)) = pos σ q := by
  let i := σ.symm (⟨q,hq⟩ : Fin (m+1))
  have hi : i≠Fin.last m := fun e => hr (congrArg Fin.val (σ.symm_apply_eq.mp e))
  have hq' : (σ i).val=q := congrArg Fin.val (σ.apply_symm_apply _)
  have he := expand_left σ ν i hi; rw [hq'] at he
  rw [pos_of_apply he]; simp [pos,hq,i]

theorem pos_right {v : ℕ} (hv : v< a+b) :
    pos (expand σ ν) (enc a b (σ (Fin.last m)).val (.right v)) = m+1+pos ν v := by
  let i := ν.symm (⟨v,hv⟩ : Fin (a+b))
  have hv' : (ν i).val=v := congrArg Fin.val (ν.apply_symm_apply _)
  have he := expand_right σ ν i; rw [hv'] at he
  rw [pos_of_apply he]; simp [pos,hv,i]

/-- Inverse descents from the tail's cut are omitted; the internal descents
of its low and high blocks contribute separately. -/
theorem ides_expand (hcan : b=0 ↔ (σ (Fin.last m)).val=0) :
    ides (expand σ ν) = ides σ + internal (pos ν) 0 a + internal (pos ν) a b + if b=0 then 0 else 1 := by
  let r := (σ (Fin.last m)).val
  let h := m-r
  let f := pos (expand σ ν)
  have hr : r≤ m := Fin.le_last _
  have hmid : pos σ r=m := pos_of_apply (i:=Fin.last m) rfl
  have small (q) (hq : q≤ m) (hne : q≠r) : pos σ q< m := by
    have hlt : q< m+1 := by omega
    have hn : σ.symm (⟨q,hlt⟩ : Fin (m+1)) ≠ Fin.last m := fun e => hne (congrArg Fin.val (σ.symm_apply_eq.mp e))
    rw [show pos σ q = (σ.symm ⟨q,hlt⟩).val by simp [pos,hlt]]
    exact (show σ.symm ⟨q,hlt⟩ < Fin.last m from lt_of_le_of_ne (Fin.le_last _) hn)
  have hA (v) (hv : v< a) : f (1+v)=m+1+pos ν v := by
    simpa only [enc,if_pos hv] using pos_right σ ν (by omega : v< a+b)
  have hL (q) (hq : q< r) : f (1+a+q)=pos σ q := by
    have e := pos_left σ ν (by omega : q< m+1) hq.ne
    change f (enc a b r (.left q)) = _ at e
    simpa only [enc,if_pos hq,Nat.add_comm a 1] using e
  have hB (j) (hj : j< b) : f (1+a+r+j)=m+1+pos ν (a+j) := by
    have he := pos_right σ ν (show a+j< a+b by omega)
    change f (enc a b r (.right (a+j))) = _ at he
    simpa only [enc,if_neg (by omega : ¬ a+j< a),show r+1+(a+j)=1+a+r+j by omega] using he
  have hH (j) (hj : j< h) : f (1+a+r+b+j)=pos σ (r+1+j) := by
    have hh : r+1+j< m+1 := by dsimp [h] at hj; omega
    have he := pos_left σ ν hh (by change r+1+j≠r; omega)
    change f (enc a b r (.left (r+1+j))) = _ at he
    simpa only [enc,if_neg (by omega : ¬r+1+j< r), show a+b+(r+1+j)=1+a+r+b+j by omega] using he
  have total : m+1+(a+b)=(((1+a)+r)+b)+h := by dsimp [h]; omega
  have core : m+1=(r+1)+h := by dsimp [h]; omega
  have pA : internal f 1 a = internal (pos ν) 0 a := internal_copy (off:=m+1) (by simpa using hA)
  have pL : internal f (1+a) r = internal (pos σ) 0 r := internal_copy (off:=0) (by simpa using hL)
  have pB : internal f (1+a+r) b = internal (pos ν) a b := internal_copy (off:=m+1) hB
  have pH : internal f (1+a+r+b) h = internal (pos σ) (r+1) h := internal_copy (off:=0) (by simpa using hH)
  have jmA : join f 0 1 a = 0 := by
    unfold join; have := pos_min σ ν; change f 0=m at this
    by_cases ha : 0< a
    · have eq := hA 0 ha; simp only [Nat.add_zero] at eq
      simp [eq,this]; omega
    · simp [ha]
  have jmL : join f 0 (1+a) r = (if b=0 then 0 else 1) := by
    unfold join; have h0 : f 0=m := pos_min σ ν
    by_cases hb : b=0
    · have hr0 : r=0 := hcan.mp hb; simp [hr0,hb]
    · have hp : 0< r := by have hn := mt hcan.mpr hb; change r ≠ 0 at hn; omega
      have hs := small 0 (by omega) hp.ne; have eq := hL 0 hp; rw [Nat.add_zero] at eq
      cases a with
      | zero => simp [hb,hp,eq,h0,hs]
      | succ a =>
        have e := hA a (Nat.lt_succ_self _)
        simp only [Nat.zero_add,show 1+(a+1)-1=1+a by omega]; split_ifs <;> omega
  have jmB : join f 0 (1+a+r) b = 0 := by
    unfold join; by_cases hb : 0< b
    · have hp : 0< r := by have hn := mt hcan.mpr hb.ne'; change r≠0 at hn; omega
      have e := hB 0 hb; have e' := hL (r-1) (by omega); have es := small (r-1) (by omega) (by omega)
      rw [Nat.add_zero] at e; rw [show 1+a+(r-1)=1+a+r-1 by omega] at e'
      simp [e,e']; omega
    · simp [hb]
  have jmH : join f 0 (1+a+r+b) h = if h=0 then 0 else 1 := by
    unfold join; by_cases hh : h=0 <;> simp [hh]
    have hp : 0< h := Nat.pos_of_ne_zero hh
    have e := hH 0 hp; simp only [Nat.add_zero] at e
    have es := small (r+1) (by dsimp [h] at hp; omega) (by omega)
    have hb0 : b=0 → r=0 := hcan.mp
    by_cases hb : b=0
    · have hr0 := hb0 hb
      by_cases ha : a=0
      · have e' := pos_min σ ν; change f 0=m at e'; simp_all
      · have e' := hA (a-1) (by omega); simp only [show 1+(a-1)=a by omega] at e'
        simp_all; omega
    · have e' := hB (b-1) (by omega); rw [show 1+a+r+(b-1)=1+a+r+b-1 by omega] at e'
      simp_all; omega
  have jC₁ : join (pos σ) 0 r 1 = 0 := by
    unfold join; by_cases hp : 0< r
    · have e := small (r-1) (by omega) (by omega); simp [hmid,e.not_gt]
    · simp [hp]
  have jC₂ : join (pos σ) 0 (r+1) h = if h=0 then 0 else 1 := by
    unfold join; by_cases hh : h=0 <;> simp [hh,hmid]
    have := small (r+1) (by dsimp [h] at hh; omega) (by omega); omega
  rw [ides_internal,ides_internal]; change internal f 0 _ = _
  rw [total, internal_add f 0 (1+a+r+b) h,internal_add f 0 (1+a+r) b,internal_add f 0 (1+a) r,
    internal_add f 0 1 a,congrArg (internal (pos σ) 0) core,internal_add (pos σ) 0 (r+1) h,internal_add (pos σ) 0 r 1]
  simp only [Nat.zero_add,pA,pL,pB,pH,jmA,jmL,jmB,jmH,jC₁,jC₂]
  simp [internal]; omega

end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticEnumerator.lean =====
section
/-! # Actual monomial weights and the scalar obtained by forgetting the marks -/

namespace Conjectures.ChernFuLinThreeStatistic

open Polynomial Finset Expansion
noncomputable section
open Classical

def T : WeightField := algebraMap WeightRing WeightField X
def Z : WeightField := algebraMap WeightRing WeightField (C (X : Polynomial ℚ))
def wt {n : ℕ} (π : Equiv.Perm (Fin n)) : WeightField := T^ides π * Z^rma π

theorem T_ne : T ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective WeightRing WeightField)).mpr X_ne_zero
theorem Z_ne : Z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective WeightRing WeightField)).mpr (C_ne_zero.mpr X_ne_zero)

theorem markedWeight_sum {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) (L : Finset (Fin n)) :
    markedWeight P L = ∑ π : Equiv.Perm (Fin n), if P π ∧ lmi π=L then wt π else 0 := by
  unfold markedWeight markedPolynomial; rw [map_sum]; apply sum_congr rfl; intro π _
  split_ifs
  · rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial]; simp [wt,T,Z,mul_comm]
  · exact map_zero _

theorem markedWeight_subtype {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) (L : Finset (Fin n)) :
    markedWeight P L = ∑ π : {π : Equiv.Perm (Fin n) // P π ∧ lmi π=L}, wt π.val := by
  rw [markedWeight_sum,← sum_filter]
  exact sum_subtype _ (by simp) _

def totalWeight (z : Bool) (n : ℕ) : WeightField :=
  ∑ π : Equiv.Perm (Fin n), if inClass z π then wt π else 0

theorem cast_weight {n m : ℕ} (he : n=m) (z : Bool) (L : Finset (Fin n)) :
    markedWeight (@inClass n z) L = markedWeight (@inClass m z) (L.map (finCongr he).toEmbedding) := by
  subst m; simp

theorem markWeight_ofFn {n : ℕ} (hn : 0< n) (z : Bool) (w : Fin n → Bool) :
    markWeight z (List.ofFn w) = markedWeight (@inClass n z) (univ.filter fun i => w i) := by
  have h : (List.ofFn w).length=n := List.length_ofFn
  have hn' : List.ofFn w ≠ [] := fun e => by rw [e] at h; simp at h; omega
  have hp (k : ℕ) : (if z then @InZ k else @BursteinA218225.InX k) = @inClass k z := by cases z <;> rfl
  simp only [markWeight,if_neg hn',hp]
  rw [cast_weight h]; congr 1; ext i; rw [mem_map]; constructor
  · rintro ⟨j,hj,rfl⟩
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    change w ⟨j.val,by omega⟩ = true
    simpa only [markedPositions,mem_filter,mem_univ,true_and,List.getElem_ofFn] using hj
  · intro hi; refine ⟨Fin.cast h.symm i,?_,by simp⟩
    simpa only [markedPositions,mem_filter,mem_univ,true_and,List.getElem_ofFn,Fin.val_cast,Fin.eta] using hi

theorem scalar_markWeight {n : ℕ} (hn : 0< n) (z : Bool) : scalar (markWeight z) n = totalWeight z n := by
  unfold scalar totalWeight
  simp only [markWeight_ofFn hn z,markedWeight_sum]; rw [sum_comm]
  apply sum_congr rfl; intro π _
  let w : Fin n → Bool := fun i => decide (i∈lmi π)
  have he (v : Fin n → Bool) : lmi π=univ.filter (fun i => v i) ↔ w=v := by
    constructor
    · intro e; funext i; have hi := Finset.ext_iff.mp e i
      simp only [mem_filter,mem_univ,true_and] at hi
      cases h : v i <;> simp_all [w]
    · rintro rfl; ext i; simp [w]
  simp only [he]; by_cases hπ : inClass z π <;> simp [hπ]

theorem wt_expand (m a b : ℕ) (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin (a+b)))
    (hc : b=0 ↔ (σ (Fin.last m)).val=0) :
    wt (expand σ ν) = wt σ * (T^(internal (pos ν) 0 a + internal (pos ν) a b) * Z^rma ν) *
      (if b=0 then 1 else T) * (if a+b=0 then 1 else Z⁻¹) := by
  have hr := rma_expand σ ν hc; have hd := ides_expand σ ν hc
  unfold wt; rw [hd]; by_cases h : a+b=0
  · have hb : b=0 := by omega
    simp only [if_pos hb,if_pos h] at hr ⊢
    have e : rma (expand σ ν) = rma σ + rma ν := by omega
    rw [e]; simp only [pow_add,pow_zero,mul_one]; ring
  · simp only [if_neg h] at hr ⊢
    have e := congrArg (fun j : ℕ => Z^j) hr
    simp only [Nat.add_zero,pow_succ,pow_add] at e
    have e' : Z ^ rma (expand σ ν) = Z ^ rma σ * Z ^ rma ν * Z⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ Z_ne).mpr e
    rw [e']; by_cases hb : b=0 <;> simp [hb,pow_add] <;> ring

end
end Conjectures.ChernFuLinThreeStatistic
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticCopies.lean =====
section
/-! # Transporting pattern avoidance to selected subwords of the expansion -/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

open Crossing

theorem avoidOn_mono {n : ℕ} {π : Equiv.Perm (Fin n)} {z : Bool} {P Q : Fin n → Prop}
    (h : ∀ i, P i → Q i) (hq : AvoidOn π z Q) : AvoidOn π z P :=
  fun hb f hf ho hall => hq hb f hf ho (fun i => h _ (hall i))

structure Copy {n N : ℕ} (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin N)) where
  f : Fin n → Fin N
  mono : StrictMono f
  lt_iff : ∀ i j, π (f i) < π (f j) ↔ σ i < σ j

theorem Copy.avoid_iff {n N : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin N)}
    (e : Copy σ π) (z : Bool) (P : Fin n → Prop) :
    AvoidOn π z (fun y => ∃ x, P x ∧ e.f x=y) ↔ AvoidOn σ z P := by
  constructor
  · intro h k τ hb f hf ho hs
    exact h hb (e.f ∘ f) (e.mono.comp hf) (fun i j => (e.lt_iff _ _).trans (ho i j))
      (fun i => ⟨f i,hs i,rfl⟩)
  · intro h k τ hb f hf ho hs
    choose g hP he using hs
    exact h hb g (fun i j hij => e.mono.lt_iff_lt.mp (by rw [he,he]; exact hf hij))
      (fun i j => (e.lt_iff _ _).symm.trans (by rw [he,he]; exact ho i j)) hP

theorem avoidOn_all {n : ℕ} {π : Equiv.Perm (Fin n)} {z : Bool} :
    AvoidOn π z (fun _ => True) ↔ inClass z π := by
  rw [inClass_iff]; constructor
  · rintro h k τ hb ⟨f,hf,ho⟩; exact h hb f hf ho (fun _ => trivial)
  · intro h k τ hb f hf ho _; exact h hb ⟨f,hf,ho⟩

theorem Copy.mem_of_mem {n N : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin N)}
    (e : Copy σ π) {z : Bool} (h : inClass z π) : inClass z σ :=
  avoidOn_all.mp ((e.avoid_iff z (fun _ => True)).mp (avoidOn_mono (P:=fun y => ∃ x, True ∧ e.f x=y)
    (fun _ _ => trivial) (avoidOn_all.mpr h)))

variable {m a b : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin (a+b)))

def tailCopy : Copy ν (expand σ ν) := ⟨Fin.natAdd _,Fin.strictMono_natAdd _,right_order σ ν⟩

def Rep (v : Fin (m+1+(a+b))) : Prop :=
  (b=0 ∧ v=(Fin.last m).castAdd (a+b)) ∨
    ∃ j : Fin (a+b), a≤(ν j).val ∧ v=j.natAdd (m+1)

theorem rep_exists : ∃ v, Rep (m:=m) ν v := by
  by_cases hb : b=0
  · exact ⟨_,Or.inl ⟨hb,rfl⟩⟩
  · let j := ν.symm (⟨a,by omega⟩ : Fin (a+b))
    exact ⟨_,Or.inr ⟨j,by simp [j],rfl⟩⟩

def corePos (v : Fin (m+1+(a+b))) (i : Fin (m+1)) :=
  if i=Fin.last m then v else i.castAdd (a+b)

theorem corePos_mono {v : Fin (m+1+(a+b))} (hv : Rep ν v) : StrictMono (corePos v) := by
  have hvm : m≤ v.val := by rcases hv with ⟨_,rfl⟩|⟨j,_,rfl⟩ <;> simp; omega
  intro i j hij
  have hi := (hij.trans_le (Fin.le_last j)).ne
  by_cases hj : j=Fin.last m
  · subst j; simp only [corePos,if_neg hi,ite_true]; change i.val < v.val; exact lt_of_lt_of_le hij hvm
  · simpa only [corePos,if_neg hi,if_neg hj] using (Fin.strictMono_castAdd (a+b)) hij

private theorem left_rep_order (hc : b=0 ↔ (σ (Fin.last m)).val=0) {v : Fin (m+1+(a+b))}
    (hv : Rep ν v) {i : Fin (m+1)} (hi : i≠Fin.last m) :
    expand σ ν (i.castAdd (a+b)) < expand σ ν v ↔ σ i < σ (Fin.last m) := by
  have hq : (σ i).val ≠ (σ (Fin.last m)).val := fun e => hi (σ.injective (Fin.ext e))
  rcases hv with ⟨hb,rfl⟩ | ⟨j,hj,rfl⟩
  · rw [Fin.lt_def,expand_minimum,Fin.lt_def,hc.mp hb]; omega
  · rw [Fin.lt_def,expand_left _ _ _ hi,expand_right,Fin.lt_def]
    simp only [enc]; split_ifs <;> omega

def coreCopy (hc : b=0 ↔ (σ (Fin.last m)).val=0) {v : Fin (m+1+(a+b))} (hv : Rep ν v) :
    Copy σ (expand σ ν) where
  f := corePos v
  mono := corePos_mono ν hv
  lt_iff i j := by
    by_cases hi : i=Fin.last m <;> by_cases hj : j=Fin.last m
    · subst i; subst j; simp
    · subst i; simp only [corePos,ite_true,if_neg hj]
      have hneq : j.castAdd (a+b) ≠ v := by
        simpa only [corePos,if_neg hj,ite_true] using (corePos_mono ν hv).injective.ne hj
      have he := left_rep_order σ ν hc hv hj
      exact ⟨fun h => lt_of_not_ge (fun hl => (lt_asymm h (he.mpr (lt_of_le_of_ne hl (σ.injective.ne hj))))),
        fun h => lt_of_not_ge (fun hl => lt_asymm h (he.mp (lt_of_le_of_ne hl ((expand σ ν).injective.ne hneq))))⟩
    · subst j; simpa only [corePos,ite_true,if_neg hi] using left_rep_order σ ν hc hv hi
    · simpa only [corePos,if_neg hi,if_neg hj] using left_order σ ν hi hj

theorem core_mem (hc : b=0 ↔ (σ (Fin.last m)).val=0) {z : Bool} (h : inClass z (expand σ ν)) : inClass z σ := by
  obtain ⟨v,hv⟩ := rep_exists (m:=m) ν
  exact (coreCopy σ ν hc hv).mem_of_mem h

end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticFactor.lean =====
section
/-! # The class test separates into an independent core and decorated tail -/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

open Crossing

def tailRole {a b : ℕ} (ν : Equiv.Perm (Fin (a+b))) (j : Fin (a+b)) : Role :=
  if (ν j).val< a then 1 else 3

def TailOK (z : Bool) (a b : ℕ) (ν : Equiv.Perm (Fin (a+b))) : Prop :=
  tailRules z (fun i => (ν i).val) (@tailRole a b ν) ∧
    AvoidOn ν z (fun j => (ν j).val< a) ∧ AvoidOn ν z (fun j => a≤(ν j).val)

private theorem role_rules_iff {N t : ℕ} {z : Bool} (π : Equiv.Perm (Fin N)) (ν : Equiv.Perm (Fin t))
    (e : Copy ν π) (big : Fin N → Role) (small : Fin t → Role)
    (h : ∀ i c, c=1 ∨ c=3 → (big i=c ↔ ∃ j, small j=c ∧ e.f j=i)) :
    tailRules z (fun i => (π i).val) big ↔ tailRules z (fun i => (ν i).val) small := by
  have emb (j : Fin t) (c : Role) (hc : c=1 ∨ c=3) : big (e.f j)=c ↔ small j=c := by
    rw [h _ _ hc]; exact ⟨fun ⟨k,hk,he⟩ => e.mono.injective he ▸ hk, fun hj => ⟨j,hj,rfl⟩⟩
  have h1 := fun i => h i 1 (Or.inl rfl)
  have h3 := fun i => h i 3 (Or.inr rfl)
  have e1 := fun i => (emb i 1 (Or.inl rfl)).mpr
  have e3 := fun i => (emb i 3 (Or.inr rfl)).mpr
  cases z
  · constructor
    · rintro ⟨decr,cut⟩
      exact ⟨fun i j hij hi hj => (e.lt_iff _ _).1 (decr _ _ (e.mono hij) (e3 _ hi) (e3 _ hj)),
        fun i j l b hij hjl hjb hi hj hl hb hji hil => cut _ _ _ _ (e.mono hij) (e.mono hjl)
          (e.mono hjb) (e1 _ hi) (e1 _ hj) (e1 _ hl) (e3 _ hb) ((e.lt_iff _ _).2 hji) ((e.lt_iff _ _).2 hil)⟩
    · rintro ⟨decr,cut⟩; constructor
      · intro i j hij hi hj
        obtain ⟨i,h₁,rfl⟩ := (h3 _).1 hi; obtain ⟨j,h₂,rfl⟩ := (h3 _).1 hj
        exact (e.lt_iff _ _).2 (decr _ _ (e.mono.lt_iff_lt.1 hij) h₁ h₂)
      · intro i j l b hij hjl hjb hi hj hl hb hji hil
        obtain ⟨i,h₁,rfl⟩ := (h1 _).1 hi; obtain ⟨j,h₂,rfl⟩ := (h1 _).1 hj
        obtain ⟨l,h₃,rfl⟩ := (h1 _).1 hl; obtain ⟨b,h₄,rfl⟩ := (h3 _).1 hb
        exact cut _ _ _ _ (e.mono.lt_iff_lt.1 hij) (e.mono.lt_iff_lt.1 hjl) (e.mono.lt_iff_lt.1 hjb)
          h₁ h₂ h₃ h₄ ((e.lt_iff _ _).1 hji) ((e.lt_iff _ _).1 hil)
  · constructor
    · intro ht i j hij hi hj; exact ht _ _ (e.mono hij) (e1 _ hi) (e3 _ hj)
    · intro ht i j hij hi hj
      obtain ⟨i,h₁,rfl⟩ := (h1 _).1 hi; obtain ⟨j,h₂,rfl⟩ := (h3 _).1 hj
      exact ht _ _ (e.mono.lt_iff_lt.1 hij) h₁ h₂

variable {m a b : ℕ} (σ : Equiv.Perm (Fin (m+1))) (ν : Equiv.Perm (Fin (a+b)))

private theorem in_tail (i : Fin (m+1+(a+b))) : m < i.val ↔ ∃ j : Fin (a+b), j.natAdd (m+1)=i := by
  constructor
  · intro hi; exact ⟨⟨i.val-(m+1),by omega⟩,Fin.ext (by change m+1+(i.val-(m+1))=i.val; omega)⟩
  · rintro ⟨j,rfl⟩; change m < m+1+j.val; omega

private theorem core_pos_cover {v x : Fin (m+1+(a+b))} (hx : x.val< m ∨ x=v) :
    ∃ i, True ∧ corePos v i=x := by
  rcases hx with hx | rfl
  · let i : Fin (m+1) := ⟨x.val,by omega⟩
    have hi : i≠Fin.last m := (show i < Fin.last m from hx).ne
    exact ⟨i,trivial,by simp only [corePos,if_neg hi]; rfl⟩
  · exact ⟨Fin.last m,trivial,by simp [corePos]⟩

/-- `expand` is in the actual class if and only if the core and the decorated
right word satisfy their respective independent tests. -/
theorem inClass_expand_iff {z : Bool} (hm : 0< m) (hc : b=0 ↔ (σ (Fin.last m)).val=0) :
    inClass z (expand σ ν) ↔ inClass z σ ∧ TailOK z a b ν := by
  classical
  let π := expand σ ν
  let M := (Fin.last m).castAdd (a+b)
  obtain ⟨hbound,i,hi,he⟩ := recover_low hm σ ν (by simpa using hc)
  let l := i.castAdd (a+b)
  have hlm : l< M := (Fin.strictMono_castAdd _ ) (lt_of_le_of_ne (Fin.le_last i) hi)
  have hlv : (π l).val=a+1 := he
  have hM : (π M).val=0 := expand_minimum σ ν
  have hmin (j) (hj : j ≠ M) : π M < π j := by
    have hn := π.injective.ne hj; rw [Fin.ne_iff_vne,hM] at hn; rw [Fin.lt_def,hM]; omega
  have hl (j : Fin _) (hj : j< M) : π l ≤ π j := by
    let q : Fin (m+1) := ⟨j.val,by change j.val< m at hj; omega⟩
    have hq : q≠Fin.last m := (show q< Fin.last m from hj).ne
    change (π l).val≤(π j).val; rw [hlv]; exact hbound q hq
  have hside (j) : (low π M l j ↔ ∃ v, (ν v).val< a ∧ v.natAdd (m+1)=j) ∧
      (high π M l j ↔ ∃ v, a≤(ν v).val ∧ v.natAdd (m+1)=j) := by
    have hlp (v : Fin (a+b)) : (π (v.natAdd (m+1)) < π l ↔ (ν v).val< a) ∧
        (π l < π (v.natAdd (m+1)) ↔ a≤(ν v).val) := by
      have hcan : b=0 ↔ (σ (Fin.last m)).val=0 := hc
      simp only [Fin.lt_def,hlv,π,expand_right,enc]; split_ifs <;> omega
    have hh (v : Fin (a+b)) : M< v.natAdd (m+1) := by change m< m+1+v.val; omega
    constructor <;> constructor
    · rintro ⟨hm,hv⟩; obtain ⟨v,rfl⟩ := (in_tail _).1 hm; exact ⟨v,(hlp v).1.mp hv,rfl⟩
    · rintro ⟨v,hv,rfl⟩; exact ⟨hh v,(hlp v).1.mpr hv⟩
    · rintro ⟨hm,hv⟩; obtain ⟨v,rfl⟩ := (in_tail _).1 hm; exact ⟨v,(hlp v).2.mp hv,rfl⟩
    · rintro ⟨v,hv,rfl⟩; exact ⟨hh v,(hlp v).2.mpr hv⟩
  have hdiv : Divided π M l := by
    intro j k q hj hk hjq hqk
    obtain ⟨u,hu,rfl⟩ := (hside _).2.1 hj; obtain ⟨v,hv,rfl⟩ := (hside _).2.1 hk
    apply (val_mem_tailSet π q).1; rw [tailSet_expand]
    change (expand σ ν (u.natAdd _)).val < (π q).val at hjq
    change (π q).val < (expand σ ν (v.natAdd _)).val at hqk
    simp only [expand_right,enc,if_neg hu.not_gt,if_neg hv.not_gt] at hjq hqk
    apply Finset.mem_union_right; apply Finset.mem_Ico.mpr; constructor <;> omega
  have hRole (j c) (H : c=1 ∨ c=3) : cutRole π M l j=c ↔
      ∃ v, @tailRole a b ν v=c ∧ (tailCopy σ ν).f v=j := by
    rcases H with rfl|rfl
    · simp [tailRole,tailCopy,role_low,hside]
    · simp [tailRole,tailCopy,role_high π M l hlm,hside]
  have ht := role_rules_iff (z:=z) π ν (tailCopy σ ν) _ _ hRole
  have part (P : Fin _ → Prop) (S : Finset (Fin _))
      (hS : ∀ i, i∈S ↔ ∃ v, P v ∧ v.natAdd (m+1)=i) : inClass z (standardize π S) ↔ AvoidOn ν z P := by
    rw [inClass_standardize_iff,← (tailCopy σ ν).avoid_iff]
    have e : (fun i => i∈S) = (fun i => ∃ v, P v ∧ (tailCopy σ ν).f v=i) := funext fun i => propext (hS i)
    rw [e]
  have hA := part (fun v => (ν v).val< a) (Finset.univ.filter fun j => M < j ∧ π j < π l)
    (by intro i; simpa only [low,Finset.mem_filter,Finset.mem_univ,true_and] using (hside i).1)
  have hB := part (fun v => a≤(ν v).val) (Finset.univ.filter fun j => M < j ∧ π l < π j)
    (by intro i; simpa only [high,Finset.mem_filter,Finset.mem_univ,true_and] using (hside i).2)
  constructor
  · intro hπ; obtain ⟨_,hT,ha,hb,_⟩ := (minimum_iff hmin hlm hl).mp hπ
    exact ⟨core_mem σ ν (by simpa using hc) hπ,ht.mp hT,hA.mp ha,hB.mp hb⟩
  · rintro ⟨hσ,hT,ha,hb⟩; apply (minimum_iff hmin hlm hl).mpr
    refine ⟨hdiv,ht.mpr hT,hA.mpr ha,hB.mpr hb,fun y => ?_⟩
    apply (inClass_standardize_iff ..).mpr
    by_cases hex : ∃ v : Fin (a+b), some (v.natAdd (m+1))=y ∧ a≤(ν v).val
    · obtain ⟨v,hy,hv⟩ := hex
      let e := coreCopy σ ν (by simpa using hc) (Or.inr ⟨v,hv,rfl⟩)
      apply avoidOn_mono (Q:=fun j => ∃ k, True ∧ e.f k=j) _ ((e.avoid_iff z _).mpr (avoidOn_all.mpr hσ))
      intro j hj; apply core_pos_cover; rcases (Finset.mem_filter.mp hj).2 with h|⟨_,he⟩
      · exact Or.inl h
      · exact Or.inr (Option.some.inj (he.trans hy.symm))
    · obtain ⟨v,hv⟩ := rep_exists (m:=m) ν
      let e := coreCopy σ ν (by simpa using hc) hv
      apply avoidOn_mono (Q:=fun j => ∃ k, True ∧ e.f k=j) _ ((e.avoid_iff z _).mpr (avoidOn_all.mpr hσ))
      intro j hj; apply core_pos_cover; left
      rcases (Finset.mem_filter.mp hj).2 with h|⟨h,he⟩; exact h
      obtain ⟨k,hk,rfl⟩ := (hside _).2.1 h; exact (hex ⟨k,he,hk⟩).elim

end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticProduct.lean =====
section
/-! # Factored weighted sum on codes with prescribed minimum positions -/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

open Finset
noncomputable section
open Classical

abbrev Split (t : ℕ) := {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal t}

def CoreSet (z : Bool) {m : ℕ} (U : Finset (Fin m)) (b : ℕ) :=
  {σ : Equiv.Perm (Fin (m+1)) // inClass z σ ∧ prefixMarks σ=U ∧ (b=0 ↔ (σ (Fin.last m)).val=0)}

def TailSet (z : Bool) (a b : ℕ) := {ν : Equiv.Perm (Fin (a+b)) // TailOK z a b ν}

instance {z m U b} : Finite (@CoreSet z m U b) := inferInstanceAs (Finite (Subtype _))
instance {z a b} : Finite (TailSet z a b) := inferInstanceAs (Finite (Subtype _))

instance {z m U b} : Fintype (@CoreSet z m U b) := Fintype.ofFinite _
instance {z a b} : Fintype (TailSet z a b) := Fintype.ofFinite _
local instance {m t} : Fintype (Code m t) := Fintype.ofFinite _

def tailWeight (a b : ℕ) (ν : Equiv.Perm (Fin (a+b))) : WeightField :=
  T^(internal (pos ν) 0 a + internal (pos ν) a b) * Z^rma ν

def coreSum {m : ℕ} (z : Bool) (U : Finset (Fin m)) (b : ℕ) : WeightField :=
  ∑ σ : CoreSet z U b, wt σ.val

def tailSum (z : Bool) (a b : ℕ) : WeightField := ∑ ν : TailSet z a b, tailWeight a b ν.val

theorem inClass_code_iff {m t : ℕ} (hm : 0< m) (z : Bool) (c : Code m t) :
    inClass z c.word ↔ inClass z c.core ∧ TailOK z c.a c.b c.tail := by
  rcases c with ⟨a,b,rfl,σ,ν,hc⟩; exact inClass_expand_iff σ ν hm hc

def partsToCode {m t : ℕ} (hm : 0< m) (z : Bool) (U : Finset (Fin m))
    (p : Split t) (v : CoreSet z U p.val.2 × TailSet z p.val.1 p.val.2) :
    {c : Code m t // inClass z c.word ∧ prefixMarks c.core=U} :=
  ⟨⟨p.val.1,p.val.2,Finset.HasAntidiagonal.mem_antidiagonal.mp p.property,v.1.val,v.2.val,
      v.1.property.2.2⟩,
    (inClass_code_iff hm z ⟨p.val.1,p.val.2,Finset.HasAntidiagonal.mem_antidiagonal.mp p.property,
      v.1.val,v.2.val,v.1.property.2.2⟩).mpr ⟨v.1.property.1,v.2.property⟩,v.1.property.2.1⟩

def partsEquiv {m t : ℕ} (hm : 0< m) (z : Bool) (U : Finset (Fin m)) :
    (Σ p : Split t, CoreSet z U p.val.2 × TailSet z p.val.1 p.val.2) ≃
      {c : Code m t // inClass z c.word ∧ prefixMarks c.core=U} where
  toFun x := partsToCode hm z U x.1 x.2
  invFun c :=
    ⟨⟨(c.val.a,c.val.b),Finset.HasAntidiagonal.mem_antidiagonal.mpr c.val.total⟩,
      ⟨c.val.core,((inClass_code_iff hm z c.val).mp c.property.1).1,c.property.2,c.val.canonical⟩,
      ⟨c.val.tail,((inClass_code_iff hm z c.val).mp c.property.1).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem parts_weight {m t : ℕ} (hm : 0< m) (z : Bool) (U : Finset (Fin m))
    (p : Split t) (v : CoreSet z U p.val.2 × TailSet z p.val.1 p.val.2) :
    wt (partsToCode hm z U p v).val.word = wt v.1.val * tailWeight p.val.1 p.val.2 v.2.val *
      (if p.val.2=0 then 1 else T) * (if t=0 then 1 else Z⁻¹) := by
  rcases p with ⟨⟨a,b⟩,hp⟩; have e : a+b=t := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; subst t
  rcases v with ⟨⟨σ,hσ,hU,hc⟩,⟨ν,hν⟩⟩; exact wt_expand _ _ _ σ ν hc

/-- No assumptions about either generating series: the literal marked weight
is the sum of products indexed by all possible low/high tail sizes. -/
theorem weighted_minimum_split {m t : ℕ} (hm : 0< m) (z : Bool) (U : Finset (Fin m)) :
    markedWeight (inClass z) (marksAt t U) = ∑ p : Split t,
      coreSum z U p.val.2 * tailSum z p.val.1 p.val.2 * (if p.val.2=0 then 1 else T) *
      (if t=0 then 1 else Z⁻¹) := by
  rw [markedWeight_subtype,← sum_markedCodes hm z U wt,← (partsEquiv (t:=t) hm z U).sum_comp]
  rw [Fintype.sum_sigma]; apply sum_congr rfl; intro p _
  change (∑ v, wt (partsToCode hm z U p v).val.word) = _
  simp only [parts_weight,← sum_mul,Fintype.sum_prod_type,← mul_sum]
  rw [coreSum,tailSum,Finset.sum_mul]

end
end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticBoundary.lean =====
section
/-! # The empty-prefix and empty-high-block boundary cases

Inserting the least value at the beginning or at the end gives bijections
onto the two boundary fibres of the literal avoidance classes.
-/

namespace Conjectures.ChernFuLinThreeStatistic

open BursteinA218225 Crossing Expansion

def putMin {n : ℕ} (g : Fin (n+1)) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' g).trans ((Equiv.optionCongr π).trans (finSuccEquiv n).symm)

@[simp] theorem putMin_self {n : ℕ} (g : Fin (n+1)) (π : Equiv.Perm (Fin n)) : putMin g π g=0 := by simp [putMin]

@[simp] theorem putMin_old {n : ℕ} (g : Fin (n+1)) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    putMin g π (g.succAbove i)=(π i).succ := by simp [putMin]

@[simp] theorem putMin_inv_zero {n : ℕ} (g : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
    (putMin g π).symm 0=g := (putMin g π).symm_apply_eq.mpr (putMin_self g π).symm

@[simp] theorem putMin_inv_succ {n : ℕ} (g : Fin (n+1)) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (putMin g π).symm i.succ = g.succAbove (π.symm i) := by apply (putMin g π).injective; simp

/-- Delete the least value, keeping all other positions and values ordered. -/
noncomputable def putMinEquiv {n : ℕ} (g : Fin (n+1)) :
    Equiv.Perm (Fin n) ≃ {π : Equiv.Perm (Fin (n+1)) // π g = 0} :=
  Equiv.ofBijective (fun π => ⟨putMin g π,putMin_self g π⟩) <| by
    constructor
    · intro σ π he; apply Equiv.ext; intro i
      have e := congrArg (fun x : {p : Equiv.Perm (Fin (n+1)) // p g=0} => x.val (g.succAbove i)) he
      simpa using e
    · rintro ⟨π,h⟩
      let f (i : Fin n) := (π (g.succAbove i)).pred (fun e => Fin.succAbove_ne g i (π.injective (e.trans h.symm)))
      have hf (i : Fin n) : (f i).succ=π (g.succAbove i) := Fin.succ_pred _ _
      have hI : Function.Injective f := fun i j e => (Fin.strictMono_succAbove g).injective
        (π.injective ((hf i).symm.trans ((congrArg Fin.succ e).trans (hf j))))
      let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hI,rfl⟩)
      refine ⟨σ,Subtype.ext (Equiv.ext (fun i => ?_))⟩
      refine g.succAboveCases ((putMin_self g σ).trans h.symm) (fun j => (putMin_old g σ j).trans (hf j)) i

def putMinCopy {n : ℕ} (g : Fin (n+1)) (π : Equiv.Perm (Fin n)) : Copy π (putMin g π) where
  f := g.succAbove
  mono := Fin.strictMono_succAbove g
  lt_iff _ _ := by simp

theorem basis_internal_min {z : Bool} {k : ℕ} {τ : Fin k → ℕ} (h : basis z τ) :
    ∃ p q r : Fin k, p< q ∧ q< r ∧ ∀ i, i≠q → τ q<τ i := by
  rcases h with e|e|e <;> cases e <;> cases z <;> decide

theorem inClass_putMin_boundary {n : ℕ} {z : Bool} (g : Fin (n+1)) (hg : g=0 ∨ g=Fin.last n)
    (π : Equiv.Perm (Fin n)) : inClass z (putMin g π) ↔ inClass z π := by
  refine ⟨(putMinCopy g π).mem_of_mem,?_⟩
  intro h; apply (inClass_iff ..).mpr; rintro k τ hb ⟨f,hf,ho⟩
  obtain ⟨p,q,r,hpq,hqr,hq⟩ := basis_internal_min hb
  have hn (i : Fin k) : f i ≠ g := by
    intro e
    have hi : i=q := by
      by_contra hi; have hlt := (ho q i).2 (hq i hi); rw [e,putMin_self] at hlt; exact (Fin.not_lt_zero _ hlt)
    subst i
    rcases hg with rfl|rfl
    · have := hf hpq; rw [e] at this; exact Fin.not_lt_zero _ this
    · have := hf hqr; rw [e] at this; exact (Fin.le_last _).not_gt this
  choose f' he using fun i => Fin.exists_succAbove_eq (hn i)
  apply (inClass_iff ..).mp h hb
  exact ⟨f',fun i j hij => (Fin.strictMono_succAbove g).lt_iff_lt.mp (by rw [he,he]; exact hf hij),
    fun i j => ((putMinCopy g π).lt_iff _ _).symm.trans (by change putMin g π (g.succAbove (f' i)) < _ ↔ _; rw [he,show (putMinCopy g π).f (f' j)=f j from he j]; exact ho _ _)⟩

theorem ides_putMin {n : ℕ} (g : Fin (n+2)) (π : Equiv.Perm (Fin (n+1))) :
    ides (putMin g π) = (if g.succAbove (π.symm 0) < g then 1 else 0) + ides π := by
  simp only [ides]; rw [Fin.sum_univ_succ]; congr 1
  · simp

theorem rma_putMin {n : ℕ} (g : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
    rma (putMin g π) = (if g=Fin.last n then 1 else 0) + rma π := by
  have hself : IsRightMax (putMin g π) g ↔ g=Fin.last n := by
    constructor
    · intro h; by_contra hn; have := h _ (lt_of_le_of_ne (Fin.le_last _) hn)
      rw [putMin_self] at this; exact Fin.not_lt_zero _ this
    · rintro rfl j hj; exact ((Fin.le_last _).not_gt hj).elim
  have hold (i : Fin n) : IsRightMax (putMin g π) (g.succAbove i) ↔ IsRightMax π i := by
    constructor
    · intro h j hj; exact ((putMinCopy g π).lt_iff _ _).1 (h _ (Fin.strictMono_succAbove _ hj))
    · intro h j; refine g.succAboveCases (by intro _; simp) (fun k hk => ?_) j
      exact ((putMinCopy g π).lt_iff _ _).2 (h _ ((Fin.strictMono_succAbove _).lt_iff_lt.mp hk))
  unfold rma; rw [Fin.sum_univ_succAbove _ g]
  exact congrArg₂ Nat.add (if_congr hself rfl rfl) (Finset.sum_congr rfl fun i _ => if_congr (hold i) rfl rfl)

end Conjectures.ChernFuLinThreeStatistic
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticWords.lean =====
section
/-! # Passing between bit words, boundary permutations, and marked sums -/

namespace Conjectures.ChernFuLinThreeStatistic

open Expansion Finset BursteinA218225

def seen (w : List Bool) {n : ℕ} : Finset (Fin n) := univ.filter fun i : Fin n => w[i.val]? = some true

theorem markWeight_seen {n : ℕ} (w : List Bool) (hw : w.length=n) (hn : 0< n) (z : Bool) :
    markWeight z w = markedWeight (@inClass n z) (seen w) := by
  subst n
  have h : w ≠ [] := by rintro rfl; simp at hn
  cases z <;> simp only [markWeight,if_neg h,Bool.false_eq_true,ite_false,ite_true]
  all_goals congr 1; ext i; simp [seen,markedPositions]

theorem prefixMarks_word (u : List Bool) : @seen u u.length = markedPositions u := by
  ext i; simp [seen,markedPositions]

theorem markWeight_split (z : Bool) (u : List Bool) (t : ℕ) :
    markWeight z (u++true::List.replicate t false) = markedWeight (inClass z) (marksAt t (markedPositions u)) := by
  rw [markWeight_seen _ (show (u++true::List.replicate t false).length = u.length+1+t by simp; omega) (by omega)]
  congr 1; ext i; rw [mem_marksAt]; simp only [seen,mem_filter,mem_univ,true_and]
  by_cases hi : i.val< u.length
  · rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi,Option.some.injEq]
    constructor
    · intro hv; exact Or.inr ⟨⟨i.val,hi⟩,by simpa [markedPositions] using hv,rfl⟩
    · rintro (he|⟨j,hj,he⟩); · omega
      simpa [markedPositions,he] using hj
  · rw [List.getElem?_append_right (by omega)]
    by_cases he : i.val=u.length
    · simp [he]
    · have hd : i.val-u.length=(i.val-u.length-1)+1 := by omega
      have hno : ¬ ∃ j : Fin u.length, j∈markedPositions u ∧ j.val=i.val := fun ⟨j,_,hj⟩ => hi (hj ▸ j.isLt)
      rw [hd,List.getElem?_cons_succ,List.getElem?_replicate]; split_ifs <;> simp [he,hno]

theorem zero_mark {n : ℕ} (π : Equiv.Perm (Fin (n+1))) : (0 : Fin (n+1))∈lmi π :=
  mem_lmi.mpr (fun j hj => (Fin.not_lt_zero j hj).elim)

theorem unmarked_actual (z : Bool) (n : ℕ) : markWeight z (List.replicate n false)=0 := by
  cases n with
  | zero => simp [markWeight]
  | succ n =>
    rw [markWeight_seen _ List.length_replicate (Nat.zero_lt_succ _)]; rw [markedWeight_sum]
    apply sum_eq_zero; intro π _
    have h : lmi π ≠ seen (List.replicate (n+1) false) := by
      intro e; have h := zero_mark π; rw [e] at h; simp [seen,List.getElem?_replicate] at h
    simp [h]

theorem singleton_actual (z : Bool) : markWeight z [true]=Z := by
  classical
  rw [markWeight_seen (n:=1) _ rfl (by decide) z,markedWeight_sum,Fintype.sum_unique]
  let π := (default : Equiv.Perm (Fin 1))
  have hm : lmi π = seen [true] := by ext i; fin_cases i; simp [seen,IsLeftMin]
  have hc : inClass z π := by
    apply (inClass_iff ..).2; rintro k τ hb ⟨f,hf,_⟩
    obtain ⟨p,q,r,hpq,_,_⟩ := basis_internal_min hb
    exact (hf hpq).ne (Subsingleton.elim ..)
  have hR : rma π=1 := by simp [rma]
  have hI : ides π=0 := by simp [ides]
  change (if inClass z π ∧ lmi π=seen [true] then wt π else 0)=Z
  simp [hc,hm,wt,hR,hI]

theorem putMin_prefixMarks {m : ℕ} (π : Equiv.Perm (Fin m)) : prefixMarks (putMin (Fin.last m) π)=lmi π := by
  ext i; simp only [prefixMarks,mem_filter,mem_univ,true_and,mem_lmi]
  constructor
  · intro h j hj
    have hh := h j.castSucc ((Fin.strictMono_castSucc) hj)
    simpa only [← Fin.succAbove_last,putMin_old,Fin.succ_lt_succ_iff] using hh
  · intro h j
    refine Fin.lastCases (fun hj => ((Fin.le_last _).not_gt hj).elim) (fun k hk => ?_) j
    simpa only [← Fin.succAbove_last,putMin_old,Fin.succ_lt_succ_iff] using h k (Fin.castSucc_lt_castSucc_iff.mp hk)

theorem wt_putMin_last {m : ℕ} (hm : 0< m) (π : Equiv.Perm (Fin m)) : wt (putMin (Fin.last m) π)=wt π*T*Z := by
  cases m with
  | zero => omega
  | succ m =>
    have hd := ides_putMin (Fin.last _) π
    have hi : (Fin.last (m+1)).succAbove (π.symm 0) < Fin.last _ := by simp
    simp only [if_pos hi] at hd
    have hr := rma_putMin (Fin.last _) π
    simp [wt,hd,hr,pow_add]; ring

theorem wt_putMin_first {m : ℕ} (hm : 0< m) (π : Equiv.Perm (Fin m)) : wt (putMin 0 π)=wt π := by
  cases m with
  | zero => omega
  | succ m =>
    have hd := ides_putMin 0 π
    have hi : (0 : Fin (m+2))≠Fin.last _ := by intro e; have := congrArg Fin.val e; simp at this
    simp [wt,hd,rma_putMin,hi]

end Conjectures.ChernFuLinThreeStatistic
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticCoreSums.lean =====
section
/-! # Independent core factors in the literal minimum decomposition -/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

open Finset Crossing
noncomputable section
open Classical

theorem prefixMarks_last_iff {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) :
    Fin.last m ∈ lmi σ ↔ (σ (Fin.last m)).val=0 := by
  constructor
  · intro hm; let q := σ.symm (0 : Fin (m+1)); have hq : (σ q).val=0 := congrArg Fin.val (σ.apply_symm_apply _)
    by_cases h : q=Fin.last m; · simpa [h] using hq
    have h' := mem_lmi.mp hm q (lt_of_le_of_ne (Fin.le_last _) h)
    change (σ (Fin.last m)).val < (σ q).val at h'; omega
  · intro h; apply mem_lmi.mpr; intro j hj
    exact lt_of_le_of_ne (by change (σ (Fin.last m)).val ≤ _; omega) (σ.injective.ne hj.ne')

theorem seen_append_false (u : List Bool) (i : Fin (u.length+1)) :
    i ∈ seen (u++[false]) ↔ ∃ j : Fin u.length, j∈markedPositions u ∧ j.castSucc=i := by
  simp only [seen,mem_filter,mem_univ,true_and]
  by_cases hi : i.val< u.length
  · rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi,Option.some.injEq]
    exact ⟨fun hv => ⟨⟨i.val,hi⟩,by simpa [markedPositions] using hv,rfl⟩,
      fun ⟨j,hj,he⟩ => by subst i; simpa [markedPositions] using hj⟩
  · have he : i.val=u.length := by omega
    rw [List.getElem?_append_right (by omega)]; simp [he]; intro j _ hj
    have := congrArg Fin.val hj; change j.val=i.val at this; omega

theorem core_nonzero_iff (u : List Bool) (σ : Equiv.Perm (Fin (u.length+1))) :
    lmi σ=seen (u++[false]) ↔ prefixMarks σ=markedPositions u ∧ (σ (Fin.last u.length)).val≠0 := by
  constructor
  · intro hl; constructor
    · ext j; simp only [prefixMarks,mem_filter,mem_univ,true_and,hl,seen_append_false]; simp
    · intro e; have h := (prefixMarks_last_iff σ).2 e; rw [hl,seen_append_false] at h
      obtain ⟨j,_,hj⟩ := h; exact Fin.castSucc_ne_last j hj
  · rintro ⟨h,hne⟩; ext i; rw [seen_append_false]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [prefixMarks_last_iff]; simp [hne,Fin.castSucc_ne_last]
    · have he := Finset.ext_iff.mp h j; simpa [prefixMarks] using he

theorem coreSum_high (z : Bool) (u : List Bool) {b : ℕ} (hb : 0< b) :
    coreSum z (markedPositions u) b = markWeight z (u++[false]) := by
  rw [markWeight_seen (n:=u.length+1) _ (by simp) (by omega),markedWeight_subtype]
  unfold coreSum
  let e : CoreSet z (markedPositions u) b ≃
      {σ : Equiv.Perm (Fin (u.length+1)) // inClass z σ ∧ lmi σ=seen (u++[false])} :=
    Equiv.subtypeEquivRight (fun σ => by simp only [core_nonzero_iff,show ¬b=0 from hb.ne',false_iff])
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem coreSum_low (z : Bool) {m : ℕ} (hm : 0< m) (U : Finset (Fin m)) :
    coreSum z U 0 = markedWeight (inClass z) U*T*Z := by
  let P := {π : Equiv.Perm (Fin m) // inClass z π ∧ lmi π=U}
  let e : P ≃ CoreSet z U 0 := Equiv.ofBijective (fun p =>
    ⟨putMin (Fin.last m) p.val,(inClass_putMin_boundary _ (Or.inr rfl) _).2 p.property.1,
      (putMin_prefixMarks _).trans p.property.2,by simp⟩) <| by
    constructor
    · intro x y h; apply Subtype.ext; apply (putMinEquiv (Fin.last m)).injective
      exact Subtype.ext (congrArg (fun q : CoreSet z U 0 => q.val) h)
    · rintro ⟨σ,hσ,hU,hc⟩
      let x : {π : Equiv.Perm (Fin (m+1)) // π (Fin.last m)=0} := ⟨σ,Fin.ext (hc.mp rfl)⟩
      obtain ⟨p,hp⟩ := (putMinEquiv (Fin.last m)).surjective x
      have he : putMin (Fin.last m) p=σ := congrArg Subtype.val hp
      subst σ; exact ⟨⟨p,(inClass_putMin_boundary _ (Or.inr rfl) _).1 hσ,(putMin_prefixMarks p).symm.trans hU⟩,rfl⟩
  rw [markedWeight_subtype,Finset.sum_mul,Finset.sum_mul]; unfold coreSum
  exact (Fintype.sum_equiv e (fun p => wt p.val*T*Z) (fun σ => wt σ.val) (fun p => (wt_putMin_last hm p.val).symm)).symm

theorem tailSum_low (z : Bool) (a : ℕ) : tailSum z a 0 = totalWeight z a := by
  have hmem (ν : Equiv.Perm (Fin a)) : TailOK z a 0 ν ↔ inClass z ν := by
    have hall (i : Fin a) : (ν i).val< a := (ν i).isLt
    have hno : AvoidOn ν z (fun j => a≤(ν j).val) := by
      intro k τ hb f _ _ hs; obtain ⟨p,_,_,_,_,_⟩ := basis_internal_min hb
      exact (hall (f p)).not_ge (hs p)
    have ht : Crossing.tailRules z (fun i => (ν i).val) (@tailRole a 0 ν) := by
      cases z <;> simp [Crossing.tailRules,tailRole,hall]
    have hP : (fun i => (ν i).val< a) = (fun _ => True) := funext fun i => propext (iff_true_intro (hall i))
    change (_ ∧ AvoidOn ν z (fun i => (ν i).val< a) ∧ AvoidOn ν z (fun i => a≤(ν i).val)) ↔ _
    rw [hP,avoidOn_all]; tauto
  have hw (ν : Equiv.Perm (Fin a)) : tailWeight a 0 ν=wt ν := by simp [tailWeight,wt,ides_internal,internal]
  let e : TailSet z a 0 ≃ {ν : Equiv.Perm (Fin a) // inClass z ν} := Equiv.subtypeEquivRight hmem
  have hh : totalWeight z a = ∑ ν : {ν : Equiv.Perm (Fin a) // inClass z ν}, wt ν.val := by
    unfold totalWeight; rw [← sum_filter]; exact Finset.sum_subtype _ (by simp) _
  rw [hh,tailSum]; exact Fintype.sum_equiv e _ _ (fun ν => hw ν.val)

end
end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticReduction.lean =====
section
/-! # Reduction of the literal joint distribution to the nonempty-high tail sum -/

namespace Conjectures.ChernFuLinThreeStatistic

open Finset Expansion

noncomputable def nonemptyHigh (z : Bool) (n : ℕ) : WeightField :=
  ∑ p : Split n, if p.val.2=0 then 0 else tailSum z p.val.1 p.val.2

theorem first_marks {m : ℕ} (π : Equiv.Perm (Fin (m+1))) : lmi π={0} ↔ π 0=0 := by
  constructor
  · intro h; let i := π.symm (0 : Fin (m+1))
    have hi : π i=0 := π.apply_symm_apply _
    have hm : i∈lmi π := mem_lmi.mpr (fun j hj => lt_of_le_of_ne (hi ▸ Fin.zero_le _) (π.injective.ne hj.ne'))
    rw [h,mem_singleton] at hm; simpa [hm] using hi
  · intro h; ext i; rw [mem_singleton]; constructor
    · intro hi; by_contra he; have := mem_lmi.mp hi 0 (Fin.pos_iff_ne_zero.mpr he); rw [h] at this
      exact Fin.not_lt_zero _ this
    · rintro rfl; exact zero_mark _

theorem first_actual (z : Bool) (n : ℕ) : markWeight z (true::List.replicate (n+1) false) =
    scalar (markWeight z) (n+1) := by
  classical
  rw [markWeight_seen (n:=n+2) _ (by simp) (by omega),scalar_markWeight (by omega)]
  have hs : @seen (true::List.replicate (n+1) false) (n+2)={0} := by
    ext i; refine Fin.cases (by simp [seen]) (fun j => ?_) i; simp [seen,j.isLt]
  rw [hs,markedWeight_subtype]; unfold totalWeight; rw [← sum_filter]
  let F := {π : Equiv.Perm (Fin (n+1)) // inClass z π}
  have he : (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin (n+1)) => inClass z π), wt π) = ∑ π : F, wt π.val :=
    sum_subtype _ (by simp) _
  rw [he]
  let e : F ≃ {π : Equiv.Perm (Fin (n+2)) // inClass z π ∧ lmi π={0}} := Equiv.ofBijective (fun p =>
    ⟨putMin 0 p.val,(inClass_putMin_boundary _ (Or.inl rfl) _).2 p.property,(first_marks _).2 (putMin_self ..)⟩) <| by
    constructor
    · intro x y h; apply Subtype.ext; apply (putMinEquiv 0).injective; apply Subtype.ext
      exact congrArg (fun q : {π : Equiv.Perm (Fin (n+2)) // inClass z π ∧ lmi π={0}} => q.val) h
    · rintro ⟨π,hπ,hL⟩
      obtain ⟨q,hq⟩ := (putMinEquiv 0).surjective ⟨π,(first_marks π).1 hL⟩
      have he : putMin 0 q=π := congrArg Subtype.val hq
      subst π; exact ⟨⟨q,(inClass_putMin_boundary _ (Or.inl rfl) _).1 hπ⟩,rfl⟩
  exact (Fintype.sum_equiv e (fun x => wt x.val) (fun x => wt x.val) (fun x => (wt_putMin_first (by omega) x.val).symm)).symm

private theorem coreSum_low_word (z : Bool) (u : List Bool) (hu : u≠[]) :
    coreSum z (markedPositions u) 0 = markWeight z u * T * Z := by
  have hP : (if z then @InZ u.length else @BursteinA218225.InX u.length) = inClass z := by cases z <;> rfl
  rw [coreSum_low z (List.length_pos_iff.mpr hu),markWeight,if_neg hu,hP]

theorem last_actual (z : Bool) (u : List Bool) (hu : u≠[]) :
    markWeight z (u++[true]) = T*markWeight z u*Z := by
  change markWeight z (u++true::List.replicate 0 false) = _
  rw [markWeight_split,weighted_minimum_split (List.length_pos_iff.mpr hu)]
  let p : Split 0 := ⟨(0,0),by simp⟩
  rw [sum_eq_single p]; rotate_left
  · intro q _ hq; have h := Finset.HasAntidiagonal.mem_antidiagonal.mp q.property
    exact (hq (Subtype.ext (Prod.ext (by dsimp [p]; omega) (by dsimp [p]; omega)))).elim
  · exact fun h => (h (mem_univ _)).elim
  change coreSum z _ 0 * tailSum z 0 0 * _ * _ = _
  rw [coreSum_low_word z u hu,tailSum_low]
  have h0 : totalWeight z 0=1 := by
    unfold totalWeight; rw [Fintype.sum_unique]
    have c : inClass z (default : Equiv.Perm (Fin 0)) := by
      apply (inClass_iff ..).2; rintro k τ hb ⟨f,_,_⟩; obtain ⟨i,_,_,_,_,_⟩ := basis_internal_min hb; exact Fin.elim0 (f i)
    rw [if_pos c]; simp [wt,rma,ides]
  simp only [p,h0,ite_true,mul_one]; ring

theorem middle_actual (z : Bool) (u : List Bool) (hu : u≠[]) (n : ℕ) :
    markWeight z (u++true::List.replicate (n+1) false) =
      T*markWeight z u*scalar (markWeight z) (n+1) + T*Z⁻¹*markWeight z (u++[false])*nonemptyHigh z (n+1) := by
  rw [markWeight_split,weighted_minimum_split (List.length_pos_iff.mpr hu),scalar_markWeight (by omega)]
  let p : Split (n+1) := ⟨(n+1,0),by simp⟩
  let base := T*markWeight z u*totalWeight z (n+1)
  have hp : ∀ q : Split (n+1), q.val.2=0 ↔ q=p := by
    intro q; have h := Finset.HasAntidiagonal.mem_antidiagonal.mp q.property
    exact ⟨fun e => Subtype.ext (Prod.ext (by dsimp [p]; omega) e),fun e => e ▸ rfl⟩
  have hsplit (q : Split (n+1)) :
      coreSum z (markedPositions u) q.val.2 * tailSum z q.val.1 q.val.2 * (if q.val.2=0 then 1 else T) *
        (if n+1=0 then 1 else Z⁻¹) = (if q=p then base else 0) +
        (T*Z⁻¹*markWeight z (u++[false]))*(if q.val.2=0 then 0 else tailSum z q.val.1 q.val.2) := by
    by_cases hq : q=p
    · subst q; simp [p,coreSum_low_word z u hu,tailSum_low,base]
      calc
        _ = (T*markWeight z u*totalWeight z (n+1))*(Z*Z⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ Z_ne,mul_one]
    · have hb := mt (hp q).mp hq
      simp [hq,hb,coreSum_high z u (Nat.pos_of_ne_zero hb)]; ring
  simp_rw [hsplit]; rw [sum_add_distrib,← mul_sum]; simp [base,nonemptyHigh]

/-- The boundary cases and the weighted minimum decomposition reduce the
marked recurrence to a scalar identity for nonempty high tails. -/
theorem marked_of_tail {z : Bool} (h : ∀ n, nonemptyHigh z (n+1) = tails (markWeight z) (n+1)) :
    MarkedRecurrence (markWeight z) T Z Z⁻¹ :=
  ⟨unmarked_actual z,singleton_actual z,first_actual z,last_actual z,
   fun u hu n => (middle_actual z u hu n).trans (by rw [h])⟩

end Conjectures.ChernFuLinThreeStatistic
end

-- ===== from lean/Conjectures/BursteinA218225TreeX.lean =====
section
/-!
# Burstein's A218225 Enumeration Conjecture — Section 1: Generating Tree for `X`

Proves that `X = Av(2134, 42153, 24153)` has the generating tree of `PROOF.md` §1,
and therefore `countX n = treeCount (.A 0 0) n` for all `n`.
-/

namespace Conjectures.BursteinA218225

open Classical

/-- A gap `g` of `π` is legal for `X` if inserting the new maximum at `g` stays in `X`. -/
def LegalGapX {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1)) : Prop :=
  InX (insertMax π g)

/-- `k`: minimum of `T_3` and all 1-based 3rd positions `u.val + 1` of `4213`/`2413` occurrences. -/
noncomputable def kX {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (insert (least213End π)
    ((Finset.univ.filter fun u : Fin n =>
      ∃ p q v : Fin n, IsFourPat π p q u v).image fun u => u.val + 1)).min'
    (Finset.insert_nonempty _ _)

/-- Generating-tree label for `π ∈ X`: `A (d - 1) (k - 1)` when `b = k`,
and `B (d - 1) (k - 1)` when `b < k`. -/
noncomputable def labelX {n : ℕ} (π : Equiv.Perm (Fin n)) : TreeLabel :=
  if least213Mid π = kX π then
    TreeLabel.A (firstDescent π - 1) (kX π - 1)
  else
    TreeLabel.B (firstDescent π - 1) (kX π - 1)

/-! ### Private Helpers for `succAbove` and `insertMax` -/

private theorem treeX_succAbove_val_of_lt {n : ℕ} (g : Fin (n + 1)) (x : Fin n) (h : x.val < g.val) :
    (g.succAbove x).val = x.val := by
  have hx : x.castSucc < g := h
  simp [Fin.succAbove_of_castSucc_lt, hx]

private theorem treeX_succAbove_val_of_le {n : ℕ} (g : Fin (n + 1)) (x : Fin n) (h : g.val ≤ x.val) :
    (g.succAbove x).val = x.val + 1 := by
  have hx : g ≤ x.castSucc := h
  simp [Fin.succAbove_of_le_castSucc, hx]

private theorem treeX_lt_succAbove_iff_le {n : ℕ} (g : Fin (n + 1)) (x : Fin n) :
    g < g.succAbove x ↔ g.val ≤ x.val := by
  by_cases h : x.val < g.val
  · rw [Fin.lt_def, treeX_succAbove_val_of_lt g x h]
    omega
  · have hle : g.val ≤ x.val := by omega
    rw [Fin.lt_def, treeX_succAbove_val_of_le g x hle]
    omega

private theorem succAbove_lt_iff_lt {n : ℕ} (g : Fin (n + 1)) (x : Fin n) :
    g.succAbove x < g ↔ x.val < g.val := by
  by_cases h : x.val < g.val
  · rw [Fin.lt_def, treeX_succAbove_val_of_lt g x h]
  · have hle : g.val ≤ x.val := by omega
    rw [Fin.lt_def, treeX_succAbove_val_of_le g x hle]
    omega

private theorem treeX_not_insertMax_self_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (g x : Fin (n + 1)) :
    ¬ insertMax π g g < insertMax π g x := by
  rw [insertMax_apply_self]
  exact not_lt.2 (Fin.le_last _)

private theorem insertMax_succAbove_lt_self {n : ℕ} (π : Equiv.Perm (Fin n))
    (g : Fin (n + 1)) (i : Fin n) :
    insertMax π g (g.succAbove i) < insertMax π g g := by
  rw [insertMax_apply_succAbove, insertMax_apply_self]
  exact Fin.castSucc_lt_last (π i)

/-! ### Pattern Characterizations for `2134`, `42153`, `24153` -/

private theorem contains_pat2134_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ContainsPattern π pat2134 ↔
      ∃ i j c d : Fin n, i < j ∧ j < c ∧ c < d ∧ π j < π i ∧ π i < π c ∧ π c < π d := by
  constructor
  · rintro ⟨f, hf, hord⟩
    exact ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide),
      (hord 1 0).2 (by decide), (hord 0 2).2 (by decide), (hord 2 3).2 (by decide)⟩
  · rintro ⟨i, j, c, d, hij, hjc, hcd, hji, hic, hcdv⟩
    have hij' : i.val < j.val := hij
    have hjc' : j.val < c.val := hjc
    have hcd' : c.val < d.val := hcd
    have hji' : (π j).val < (π i).val := hji
    have hic' : (π i).val < (π c).val := hic
    have hcdv' : (π c).val < (π d).val := hcdv
    refine ⟨![i, j, c, d], ?_, ?_⟩
    · intro a b hab
      rw [Fin.lt_def] at hab ⊢
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
    · intro a b
      rw [Fin.lt_def]
      fin_cases a <;> fin_cases b <;> simp [pat2134] <;> omega

private theorem contains_pat42153_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ContainsPattern π pat42153 ↔
      ∃ p q u w v : Fin n, p < q ∧ q < u ∧ u < w ∧ w < v ∧
        π u < π q ∧ π q < π v ∧ π v < π p ∧ π p < π w := by
  constructor
  · rintro ⟨f, hf, hord⟩
    exact ⟨f 0, f 1, f 2, f 3, f 4,
      hf (by decide), hf (by decide), hf (by decide), hf (by decide),
      (hord 2 1).2 (by decide), (hord 1 4).2 (by decide),
      (hord 4 0).2 (by decide), (hord 0 3).2 (by decide)⟩
  · rintro ⟨p, q, u, w, v, hpq, hqu, huw, hwv, huq, hqv, hvp, hpw⟩
    have hpq' : p.val < q.val := hpq
    have hqu' : q.val < u.val := hqu
    have huw' : u.val < w.val := huw
    have hwv' : w.val < v.val := hwv
    have huq' : (π u).val < (π q).val := huq
    have hqv' : (π q).val < (π v).val := hqv
    have hvp' : (π v).val < (π p).val := hvp
    have hpw' : (π p).val < (π w).val := hpw
    refine ⟨![p, q, u, w, v], ?_, ?_⟩
    · intro a b hab
      rw [Fin.lt_def] at hab ⊢
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
    · intro a b
      rw [Fin.lt_def]
      fin_cases a <;> fin_cases b <;> simp [pat42153] <;> omega

private theorem contains_pat24153_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ContainsPattern π pat24153 ↔
      ∃ p q u w v : Fin n, p < q ∧ q < u ∧ u < w ∧ w < v ∧
        π u < π p ∧ π p < π v ∧ π v < π q ∧ π q < π w := by
  constructor
  · rintro ⟨f, hf, hord⟩
    exact ⟨f 0, f 1, f 2, f 3, f 4,
      hf (by decide), hf (by decide), hf (by decide), hf (by decide),
      (hord 2 0).2 (by decide), (hord 0 4).2 (by decide),
      (hord 4 1).2 (by decide), (hord 1 3).2 (by decide)⟩
  · rintro ⟨p, q, u, w, v, hpq, hqu, huw, hwv, hup, hpv, hvq, hqw⟩
    have hpq' : p.val < q.val := hpq
    have hqu' : q.val < u.val := hqu
    have huw' : u.val < w.val := huw
    have hwv' : w.val < v.val := hwv
    have hup' : (π u).val < (π p).val := hup
    have hpv' : (π p).val < (π v).val := hpv
    have hvq' : (π v).val < (π q).val := hvq
    have hqw' : (π q).val < (π w).val := hqw
    refine ⟨![p, q, u, w, v], ?_, ?_⟩
    · intro a b hab
      rw [Fin.lt_def] at hab ⊢
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
    · intro a b
      rw [Fin.lt_def]
      fin_cases a <;> fin_cases b <;> simp [pat24153] <;> omega

private theorem contains_pat2134_insertMax_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hno : ¬ ContainsPattern π pat2134) (g : Fin (n + 1)) :
    ContainsPattern (insertMax π g) pat2134 ↔
      ∃ i j c : Fin n, Is213 π i j c ∧ c.val < g.val := by
  rw [contains_pat2134_iff]
  constructor
  · rintro ⟨i', j', c', d', hij, hjc, hcd, hji, hic, hcdv⟩
    by_cases hd : d' = g
    · subst d'
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (lt_trans (lt_trans hij hjc) hcd))
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (lt_trans hjc hcd))
      obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt hcd)
      refine ⟨i, j, c, ?_, (succAbove_lt_iff_lt g c).1 hcd⟩
      exact ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 hij,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hjc,
        (insertMax_order_iff π g j i).1 hji,
        (insertMax_order_iff π g i c).1 hic⟩
    · have hi : i' ≠ g := fun h => by rw [h] at hic; exact treeX_not_insertMax_self_lt π g c' hic
      have hj : j' ≠ g := fun h => by rw [h] at hji; exact treeX_not_insertMax_self_lt π g i' hji
      have hc : c' ≠ g := fun h => by rw [h] at hcdv; exact treeX_not_insertMax_self_lt π g d' hcdv
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hc
      obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hd
      exfalso
      apply hno
      rw [contains_pat2134_iff]
      exact ⟨i, j, c, d,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hij,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hjc,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hcd,
        (insertMax_order_iff π g j i).1 hji,
        (insertMax_order_iff π g i c).1 hic,
        (insertMax_order_iff π g c d).1 hcdv⟩
  · rintro ⟨i, j, c, ⟨hij, hjc, hji, hic⟩, hcg⟩
    exact ⟨g.succAbove i, g.succAbove j, g.succAbove c, g,
      Fin.strictMono_succAbove g hij,
      Fin.strictMono_succAbove g hjc,
      (succAbove_lt_iff_lt g c).2 hcg,
      (insertMax_order_iff π g j i).2 hji,
      (insertMax_order_iff π g i c).2 hic,
      insertMax_succAbove_lt_self π g c⟩

private theorem contains_pat42153_insertMax_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hno : ¬ ContainsPattern π pat42153) (g : Fin (n + 1)) :
    ContainsPattern (insertMax π g) pat42153 ↔
      ∃ p q u v : Fin n, Is4213 π p q u v ∧ u.val < g.val ∧ g.val ≤ v.val := by
  rw [contains_pat42153_iff]
  constructor
  · rintro ⟨p', q', u', w', v', hpq, hqu, huw, hwv, huq, hqv, hvp, hpw⟩
    by_cases hw : w' = g
    · subst w'
      obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (lt_trans (lt_trans hpq hqu) huw))
      obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (lt_trans hqu huw))
      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt huw)
      obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hwv)
      refine ⟨p, q, u, v, ?_, (succAbove_lt_iff_lt g u).1 huw, (treeX_lt_succAbove_iff_le g v).1 hwv⟩
      exact ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 hpq,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hqu,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 (lt_trans huw hwv),
        (insertMax_order_iff π g u q).1 huq,
        (insertMax_order_iff π g q v).1 hqv,
        (insertMax_order_iff π g v p).1 hvp⟩
    · have hp : p' ≠ g := fun h => by rw [h] at hpw; exact treeX_not_insertMax_self_lt π g w' hpw
      have hq : q' ≠ g := fun h => by rw [h] at hqv; exact treeX_not_insertMax_self_lt π g v' hqv
      have hu : u' ≠ g := fun h => by rw [h] at huq; exact treeX_not_insertMax_self_lt π g q' huq
      have hv : v' ≠ g := fun h => by rw [h] at hvp; exact treeX_not_insertMax_self_lt π g p' hvp
      obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hp
      obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hq
      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hu
      obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq hw
      obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hv
      exfalso
      apply hno
      rw [contains_pat42153_iff]
      exact ⟨p, q, u, w, v,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hpq,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hqu,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 huw,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hwv,
        (insertMax_order_iff π g u q).1 huq,
        (insertMax_order_iff π g q v).1 hqv,
        (insertMax_order_iff π g v p).1 hvp,
        (insertMax_order_iff π g p w).1 hpw⟩
  · rintro ⟨p, q, u, v, ⟨hpq, hqu, _, huq, hqv, hvp⟩, hug, hgv⟩
    exact ⟨g.succAbove p, g.succAbove q, g.succAbove u, g, g.succAbove v,
      Fin.strictMono_succAbove g hpq,
      Fin.strictMono_succAbove g hqu,
      (succAbove_lt_iff_lt g u).2 hug,
      (treeX_lt_succAbove_iff_le g v).2 hgv,
      (insertMax_order_iff π g u q).2 huq,
      (insertMax_order_iff π g q v).2 hqv,
      (insertMax_order_iff π g v p).2 hvp,
      insertMax_succAbove_lt_self π g p⟩

private theorem contains_pat24153_insertMax_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hno : ¬ ContainsPattern π pat24153) (g : Fin (n + 1)) :
    ContainsPattern (insertMax π g) pat24153 ↔
      ∃ p q u v : Fin n, Is2413 π p q u v ∧ u.val < g.val ∧ g.val ≤ v.val := by
  rw [contains_pat24153_iff]
  constructor
  · rintro ⟨p', q', u', w', v', hpq, hqu, huw, hwv, hup, hpv, hvq, hqw⟩
    by_cases hw : w' = g
    · subst w'
      obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (lt_trans (lt_trans hpq hqu) huw))
      obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (lt_trans hqu huw))
      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt huw)
      obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hwv)
      refine ⟨p, q, u, v, ?_, (succAbove_lt_iff_lt g u).1 huw, (treeX_lt_succAbove_iff_le g v).1 hwv⟩
      exact ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 hpq,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hqu,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 (lt_trans huw hwv),
        (insertMax_order_iff π g u p).1 hup,
        (insertMax_order_iff π g p v).1 hpv,
        (insertMax_order_iff π g v q).1 hvq⟩
    · have hp : p' ≠ g := fun h => by rw [h] at hpv; exact treeX_not_insertMax_self_lt π g v' hpv
      have hq : q' ≠ g := fun h => by rw [h] at hqw; exact treeX_not_insertMax_self_lt π g w' hqw
      have hu : u' ≠ g := fun h => by rw [h] at hup; exact treeX_not_insertMax_self_lt π g p' hup
      have hv : v' ≠ g := fun h => by rw [h] at hvq; exact treeX_not_insertMax_self_lt π g q' hvq
      obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hp
      obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hq
      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hu
      obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq hw
      obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hv
      exfalso
      apply hno
      rw [contains_pat24153_iff]
      exact ⟨p, q, u, w, v,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hpq,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hqu,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 huw,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hwv,
        (insertMax_order_iff π g u p).1 hup,
        (insertMax_order_iff π g p v).1 hpv,
        (insertMax_order_iff π g v q).1 hvq,
        (insertMax_order_iff π g q w).1 hqw⟩
  · rintro ⟨p, q, u, v, ⟨hpq, hqu, _, hup, hpv, hvq⟩, hug, hgv⟩
    exact ⟨g.succAbove p, g.succAbove q, g.succAbove u, g, g.succAbove v,
      Fin.strictMono_succAbove g hpq,
      Fin.strictMono_succAbove g hqu,
      (succAbove_lt_iff_lt g u).2 hug,
      (treeX_lt_succAbove_iff_le g v).2 hgv,
      (insertMax_order_iff π g u p).2 hup,
      (insertMax_order_iff π g p v).2 hpv,
      (insertMax_order_iff π g v q).2 hvq,
      insertMax_succAbove_lt_self π g q⟩

/-- Literal forbidden gaps in `X`: a `213` ending at `c` forbids `c.val < g.val`,
and a `4213`/`2413` with 3rd and 4th positions `u, v` forbids `u.val < g.val ≤ v.val`. -/
theorem legalGapX_iff_forbid {n : ℕ} {π : Equiv.Perm (Fin n)} (hX : InX π) (g : Fin (n + 1)) :
    LegalGapX π g ↔
      (∀ i j c : Fin n, Is213 π i j c → g.val ≤ c.val) ∧
      (∀ p q u v : Fin n, IsFourPat π p q u v → ¬ (u.val < g.val ∧ g.val ≤ v.val)) := by
  unfold LegalGapX InX
  rw [contains_pat2134_insertMax_iff hX.1 g,
      contains_pat42153_insertMax_iff hX.2.1 g,
      contains_pat24153_insertMax_iff hX.2.2 g]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · intro i j c h213
      by_contra hlt
      push Not at hlt
      exact h1 ⟨i, j, c, h213, hlt⟩
    · intro p q u v hfp ⟨hug, hgv⟩
      rcases hfp with h4 | h24
      · exact h2 ⟨p, q, u, v, h4, hug, hgv⟩
      · exact h3 ⟨p, q, u, v, h24, hug, hgv⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i, j, c, h213, hcg⟩
      have := h1 i j c h213
      omega
    · rintro ⟨p, q, u, v, h4, hug, hgv⟩
      exact h2 p q u v (Or.inl h4) ⟨hug, hgv⟩
    · rintro ⟨p, q, u, v, h24, hug, hgv⟩
      exact h2 p q u v (Or.inr h24) ⟨hug, hgv⟩

/-! ### Private Helpers for `least213Mid`, `least213End`, `kX` -/

private theorem least213Mid_le_succ {n : ℕ} (π : Equiv.Perm (Fin n)) :
    least213Mid π ≤ n + 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

private theorem least213Mid_le_of_is213 {n : ℕ} (π : Equiv.Perm (Fin n)) {i j c : Fin n}
    (h : Is213 π i j c) : least213Mid π ≤ j.val + 1 := by
  apply Finset.min'_le
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, ?_, rfl⟩)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ j, i, c, h⟩

private theorem least213End_le_succ {n : ℕ} (π : Equiv.Perm (Fin n)) :
    least213End π ≤ n + 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

private theorem least213End_le_of_is213 {n : ℕ} (π : Equiv.Perm (Fin n)) {i j c : Fin n}
    (h : Is213 π i j c) : least213End π ≤ c.val + 1 := by
  apply Finset.min'_le
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨c, ?_, rfl⟩)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ c, i, j, h⟩

private theorem kX_le_least213End {n : ℕ} (π : Equiv.Perm (Fin n)) :
    kX π ≤ least213End π :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

private theorem kX_le_of_fourPat {n : ℕ} (π : Equiv.Perm (Fin n)) {p q u v : Fin n}
    (h : IsFourPat π p q u v) : kX π ≤ u.val + 1 := by
  apply Finset.min'_le
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨u, ?_, rfl⟩)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ u, p, q, v, h⟩

private theorem lt_least213End_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (x : ℕ) :
    x < least213End π ↔ x < n + 1 ∧ ∀ i j c : Fin n, Is213 π i j c → x ≤ c.val := by
  unfold least213End
  rw [Finset.lt_min'_iff]
  constructor
  · intro h
    refine ⟨h (n + 1) (Finset.mem_insert_self _ _), fun i j c h213 => ?_⟩
    have hlt := h (c.val + 1) (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, i, j, h213⟩, rfl⟩))
    omega
  · rintro ⟨hx, h213⟩ y hy
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact hx
    · rcases Finset.mem_image.1 hy' with ⟨c, hc, rfl⟩
      rcases (Finset.mem_filter.1 hc).2 with ⟨i, j, hijc⟩
      have := h213 i j c hijc
      omega

private theorem lt_kX_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (x : ℕ) :
    x < kX π ↔ x < least213End π ∧ ∀ p q u v : Fin n, IsFourPat π p q u v → x ≤ u.val := by
  unfold kX
  rw [Finset.lt_min'_iff]
  constructor
  · intro h
    refine ⟨h (least213End π) (Finset.mem_insert_self _ _), fun p q u v hfp => ?_⟩
    have hlt := h (u.val + 1) (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, p, q, v, hfp⟩, rfl⟩))
    omega
  · rintro ⟨hx, hfp⟩ y hy
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact hx
    · rcases Finset.mem_image.1 hy' with ⟨u, hu, rfl⟩
      rcases (Finset.mem_filter.1 hu).2 with ⟨p, q, v, hpquv⟩
      have := hfp p q u v hpquv
      omega

/-- The forbidden gaps in `X` form a single tail, so the legal gaps are `0, …, k - 1`. -/
theorem legalGapX_iff_lt_kX {n : ℕ} {π : Equiv.Perm (Fin n)} (hX : InX π) (g : Fin (n + 1)) :
    LegalGapX π g ↔ g.val < kX π := by
  rw [legalGapX_iff_forbid hX g, lt_kX_iff, lt_least213End_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨g.isLt, h1⟩, fun p q u v hfp => ?_⟩
    obtain ⟨i, h213⟩ := fourPat_contains_213 hfp
    have hgv : g.val ≤ v.val := h1 i u v h213
    by_contra hlt
    push Not at hlt
    exact h2 p q u v hfp ⟨hlt, hgv⟩
  · rintro ⟨⟨_, h1⟩, h2⟩
    refine ⟨h1, fun p q u v hfp ⟨hug, _⟩ => ?_⟩
    have := h2 p q u v hfp
    omega

/-- Basic ordering invariants `1 ≤ d ≤ b ≤ k ≤ n + 1` for `π ∈ X`. -/
theorem invariantsX_bounds {n : ℕ} (π : Equiv.Perm (Fin n)) :
    1 ≤ firstDescent π ∧
    firstDescent π ≤ least213Mid π ∧
    least213Mid π ≤ kX π ∧
    kX π ≤ n + 1 := by
  refine ⟨firstDescent_pos π, ?_, ?_, le_trans (kX_le_least213End π) (least213End_le_succ π)⟩
  · unfold least213Mid
    rw [Finset.le_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact firstDescent_le π
    · rcases Finset.mem_image.1 hy' with ⟨j, hj, rfl⟩
      rcases (Finset.mem_filter.1 hj).2 with ⟨i, c, hij, _, hji, _⟩
      by_contra hlt
      push Not at hlt
      exact lt_asymm hji (firstDescent_prefix_strictMono π hij hlt)
  · unfold kX
    rw [Finset.le_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · unfold least213End
      rw [Finset.le_min'_iff]
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact least213Mid_le_succ π
      · rcases Finset.mem_image.1 hz' with ⟨c, hc, rfl⟩
        rcases (Finset.mem_filter.1 hc).2 with ⟨i, j, h213⟩
        have hmid := least213Mid_le_of_is213 π h213
        have hjc : j.val < c.val := h213.2.1
        omega
    · rcases Finset.mem_image.1 hy' with ⟨u, hu, rfl⟩
      rcases (Finset.mem_filter.1 hu).2 with ⟨p, q, v, hfp⟩
      obtain ⟨i, h213⟩ := fourPat_contains_213 hfp
      exact least213Mid_le_of_is213 π h213

private theorem treeX_firstDescent_lt_succ_exists {n : ℕ} (π : Equiv.Perm (Fin n))
    (h : firstDescent π < n + 1) :
    ∃ j : Fin n, 0 < j.val ∧ π ⟨j.val - 1, by omega⟩ > π j ∧ firstDescent π = j.val + 1 := by
  have hmem := Finset.min'_mem _ (Finset.insert_nonempty (n + 1)
    ((Finset.univ.filter fun j : Fin n =>
      ∃ h : 0 < j.val, π ⟨j.val - 1, by omega⟩ > π j).image fun j => j.val + 1))
  change firstDescent π ∈ _ at hmem
  rcases Finset.mem_insert.1 hmem with heq | hmem'
  · omega
  · rcases Finset.mem_image.1 hmem' with ⟨j, hj, heq⟩
    rcases (Finset.mem_filter.1 hj).2 with ⟨hj0, hdesc⟩
    exact ⟨j, hj0, hdesc, heq.symm⟩

private theorem least213Mid_cases {n : ℕ} (π : Equiv.Perm (Fin n)) :
    least213Mid π = n + 1 ∨
      ∃ i j c : Fin n, Is213 π i j c ∧ least213Mid π = j.val + 1 := by
  have hmem := Finset.min'_mem _ (Finset.insert_nonempty (n + 1)
    ((Finset.univ.filter fun j : Fin n =>
      ∃ i c : Fin n, Is213 π i j c).image fun j => j.val + 1))
  change least213Mid π ∈ _ at hmem
  rcases Finset.mem_insert.1 hmem with heq | hmem'
  · exact Or.inl heq
  · rcases Finset.mem_image.1 hmem' with ⟨j, hj, heq⟩
    rcases (Finset.mem_filter.1 hj).2 with ⟨i, c, h213⟩
    exact Or.inr ⟨i, j, c, h213, heq.symm⟩

private theorem is213_insertMax_not_uses_max_of_lt_d {n : ℕ} {π : Equiv.Perm (Fin n)}
    {g : Fin (n + 1)} (hg : g.val < firstDescent π)
    {i' j' c' : Fin (n + 1)} (h : Is213 (insertMax π g) i' j' c') :
    i' ≠ g ∧ j' ≠ g ∧ c' ≠ g := by
  rcases h with ⟨hij, hjc, hji, hic⟩
  have hi : i' ≠ g := fun heq => by rw [heq] at hic; exact treeX_not_insertMax_self_lt π g c' hic
  have hj : j' ≠ g := fun heq => by rw [heq] at hji; exact treeX_not_insertMax_self_lt π g i' hji
  have hc : c' ≠ g := by
    intro heq
    subst c'
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
    have hij' : i < j := (Fin.strictMono_succAbove g).lt_iff_lt.1 hij
    have hjg : j.val < g.val := (succAbove_lt_iff_lt g j).1 hjc
    have hji' : π j < π i := (insertMax_order_iff π g j i).1 hji
    exact lt_asymm hji' (firstDescent_prefix_strictMono π hij' (by omega))
  exact ⟨hi, hj, hc⟩

/-- Transition for `g < d`: `(d, b, k) → (g + 2, b + 1, b + 1)`. -/
theorem updateX_lt_d {n : ℕ} {π : Equiv.Perm (Fin n)} (_hX : InX π) (g : Fin (n + 1))
    (hg : g.val < firstDescent π) :
    firstDescent (insertMax π g) = g.val + 2 ∧
    least213Mid (insertMax π g) = least213Mid π + 1 ∧
    kX (insertMax π g) = least213Mid π + 1 := by
  have hbd : firstDescent π ≤ least213Mid π := (invariantsX_bounds π).2.1
  have hmid : least213Mid (insertMax π g) = least213Mid π + 1 := by
    have hle : least213Mid (insertMax π g) ≤ least213Mid π + 1 := by
      rcases least213Mid_cases π with heq | ⟨i, j, c, h213, heq⟩
      · rw [heq]
        exact least213Mid_le_succ (insertMax π g)
      · have h213' : Is213 (insertMax π g) (g.succAbove i) (g.succAbove j) (g.succAbove c) :=
          ⟨Fin.strictMono_succAbove g h213.1, Fin.strictMono_succAbove g h213.2.1,
            (insertMax_order_iff π g j i).2 h213.2.2.1,
            (insertMax_order_iff π g i c).2 h213.2.2.2⟩
        have hgj : g.val ≤ j.val := by omega
        have hval := least213Mid_le_of_is213 (insertMax π g) h213'
        rw [treeX_succAbove_val_of_le g j hgj] at hval
        omega
    have hge : least213Mid π + 1 ≤ least213Mid (insertMax π g) := by
      conv_rhs => unfold least213Mid
      rw [Finset.le_min'_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · have := least213Mid_le_succ π
        omega
      · rcases Finset.mem_image.1 hy' with ⟨j', hj', rfl⟩
        rcases (Finset.mem_filter.1 hj').2 with ⟨i', c', h213'⟩
        obtain ⟨hi, hj, hc⟩ := is213_insertMax_not_uses_max_of_lt_d hg h213'
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
        obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hc
        have h213 : Is213 π i j c :=
          ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 h213'.1,
            (Fin.strictMono_succAbove g).lt_iff_lt.1 h213'.2.1,
            (insertMax_order_iff π g j i).1 h213'.2.2.1,
            (insertMax_order_iff π g i c).1 h213'.2.2.2⟩
        have hjm := least213Mid_le_of_is213 π h213
        have hgj : g.val ≤ j.val := by omega
        rw [treeX_succAbove_val_of_le g j hgj]
        omega
    omega
  have hk : kX (insertMax π g) = least213Mid π + 1 := by
    have hge : least213Mid π + 1 ≤ kX (insertMax π g) := by
      rw [← hmid]
      exact (invariantsX_bounds (insertMax π g)).2.2.1
    have hle : kX (insertMax π g) ≤ least213Mid π + 1 := by
      rcases least213Mid_cases π with heq | ⟨i, j, c, h213, heq⟩
      · rw [heq]
        exact (invariantsX_bounds (insertMax π g)).2.2.2
      · have hgj : g.val ≤ j.val := by omega
        obtain ⟨p, q, hfp⟩ := insertMax_creates_fourPat h213 hgj
        have hval := kX_le_of_fourPat (insertMax π g) hfp
        rw [treeX_succAbove_val_of_le g j hgj] at hval
        omega
    omega
  exact ⟨firstDescent_insertMax_lt π g hg, hmid, hk⟩

/-- Transition for `d ≤ g < k`: `(d, b, k) → (d, d, g + 1)`. -/
theorem updateX_ge_d {n : ℕ} {π : Equiv.Perm (Fin n)} (_hX : InX π) (g : Fin (n + 1))
    (hlo : firstDescent π ≤ g.val) (hhi : g.val < kX π) :
    firstDescent (insertMax π g) = firstDescent π ∧
    least213Mid (insertMax π g) = firstDescent π ∧
    kX (insertMax π g) = g.val + 1 := by
  have hd_eq : firstDescent (insertMax π g) = firstDescent π :=
    firstDescent_insertMax_ge π g hlo
  have hkn : kX π ≤ n + 1 := (invariantsX_bounds π).2.2.2
  have hd_lt : firstDescent π < n + 1 := by omega
  obtain ⟨j₀, hj₀0, hdesc₀, heq₀⟩ := treeX_firstDescent_lt_succ_exists π hd_lt
  let i₀ : Fin n := ⟨j₀.val - 1, by omega⟩
  have hj₀g : j₀.val < g.val := by omega
  have h213_new : Is213 (insertMax π g) (g.succAbove i₀) (g.succAbove j₀) g := by
    refine ⟨Fin.strictMono_succAbove g (by show i₀.val < j₀.val; simp [i₀]; omega),
      (succAbove_lt_iff_lt g j₀).2 hj₀g,
      (insertMax_order_iff π g j₀ i₀).2 hdesc₀,
      insertMax_succAbove_lt_self π g i₀⟩
  have hmid : least213Mid (insertMax π g) = firstDescent π := by
    have hge : firstDescent π ≤ least213Mid (insertMax π g) := by
      rw [← hd_eq]
      exact (invariantsX_bounds (insertMax π g)).2.1
    have hle : least213Mid (insertMax π g) ≤ firstDescent π := by
      have hval := least213Mid_le_of_is213 (insertMax π g) h213_new
      rw [treeX_succAbove_val_of_lt g j₀ hj₀g] at hval
      omega
    omega
  have hk : kX (insertMax π g) = g.val + 1 := by
    have hle : kX (insertMax π g) ≤ g.val + 1 :=
      le_trans (kX_le_least213End (insertMax π g)) (least213End_le_of_is213 (insertMax π g) h213_new)
    have hge : g.val + 1 ≤ kX (insertMax π g) := by
      unfold kX
      rw [Finset.le_min'_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · unfold least213End
        rw [Finset.le_min'_iff]
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · omega
        · rcases Finset.mem_image.1 hz' with ⟨c', hc', rfl⟩
          rcases (Finset.mem_filter.1 hc').2 with ⟨i', j', h213'⟩
          by_cases hcg : c' = g
          · rw [hcg]
          · have hi : i' ≠ g := fun h => by
              rw [h] at h213'; exact treeX_not_insertMax_self_lt π g c' h213'.2.2.2
            have hj : j' ≠ g := fun h => by
              rw [h] at h213'; exact treeX_not_insertMax_self_lt π g i' h213'.2.2.1
            obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
            obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hcg
            have h213 : Is213 π i j c :=
              ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 h213'.1,
                (Fin.strictMono_succAbove g).lt_iff_lt.1 h213'.2.1,
                (insertMax_order_iff π g j i).1 h213'.2.2.1,
                (insertMax_order_iff π g i c).1 h213'.2.2.2⟩
            have hgc : g.val ≤ c.val := by
              have h1 := le_trans (kX_le_least213End π) (least213End_le_of_is213 π h213)
              omega
            rw [treeX_succAbove_val_of_le g c hgc]
            omega
      · rcases Finset.mem_image.1 hy' with ⟨u', hu', rfl⟩
        rcases (Finset.mem_filter.1 hu').2 with ⟨p', q', v', hfp'⟩
        by_cases huse : p' = g ∨ q' = g ∨ u' = g ∨ v' = g
        · obtain ⟨i, u, v, _, hgu, rfl, _⟩ := fourPat_insertMax_uses_max hfp' huse
          rw [treeX_succAbove_val_of_le g u hgu]
          omega
        · push Not at huse
          obtain ⟨hp, hq, hu, hv⟩ := huse
          obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hp
          obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hq
          obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hu
          obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hv
          have hfp : IsFourPat π p q u v := by
            rcases hfp' with h4 | h24
            · exact Or.inl ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 h4.1,
                (Fin.strictMono_succAbove g).lt_iff_lt.1 h4.2.1,
                (Fin.strictMono_succAbove g).lt_iff_lt.1 h4.2.2.1,
                (insertMax_order_iff π g u q).1 h4.2.2.2.1,
                (insertMax_order_iff π g q v).1 h4.2.2.2.2.1,
                (insertMax_order_iff π g v p).1 h4.2.2.2.2.2⟩
            · exact Or.inr ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 h24.1,
                (Fin.strictMono_succAbove g).lt_iff_lt.1 h24.2.1,
                (Fin.strictMono_succAbove g).lt_iff_lt.1 h24.2.2.1,
                (insertMax_order_iff π g u p).1 h24.2.2.2.1,
                (insertMax_order_iff π g p v).1 h24.2.2.2.2.1,
                (insertMax_order_iff π g v q).1 h24.2.2.2.2.2⟩
          have hgu : g.val ≤ u.val := by
            have := kX_le_of_fourPat π hfp
            omega
          rw [treeX_succAbove_val_of_le g u hgu]
          omega
    omega
  exact ⟨hd_eq, hmid, hk⟩

/-- Every `π ∈ X` satisfies either `b = k` (type `A`) or `d = b < k` (type `B`). -/
theorem invariantX_dichotomy {n : ℕ} {π : Equiv.Perm (Fin n)} (hX : InX π) :
    least213Mid π = kX π ∨ (firstDescent π = least213Mid π ∧ least213Mid π < kX π) := by
  cases n with
  | zero =>
    have hb := invariantsX_bounds π
    left
    omega
  | succ m =>
    let σ := deleteMax π
    let g := maxGap π
    have hσ : InX σ := inX_deleteMax hX
    have hπ : insertMax σ g = π := insertMax_deleteMax π
    have hleg : LegalGapX σ g := by
      unfold LegalGapX
      rwa [hπ]
    have hgk : g.val < kX σ := (legalGapX_iff_lt_kX hσ g).1 hleg
    by_cases hgd : g.val < firstDescent σ
    · obtain ⟨_, hmid, hk⟩ := updateX_lt_d hσ g hgd
      rw [hπ] at hmid hk
      left
      omega
    · have hlo : firstDescent σ ≤ g.val := by omega
      obtain ⟨hd, hmid, hk⟩ := updateX_ge_d hσ g hlo hgk
      rw [hπ] at hd hmid hk
      right
      omega

theorem labelX_empty : labelX (1 : Equiv.Perm (Fin 0)) = TreeLabel.A 0 0 := by
  have hb := invariantsX_bounds (1 : Equiv.Perm (Fin 0))
  have hd : firstDescent (1 : Equiv.Perm (Fin 0)) = 1 := by omega
  have hmid : least213Mid (1 : Equiv.Perm (Fin 0)) = 1 := by omega
  have hk : kX (1 : Equiv.Perm (Fin 0)) = 1 := by omega
  simp [labelX, hd, hmid, hk]

private theorem range'_succ_eq_map (s m : ℕ) :
    List.range' (s + 1) m = (List.range' s m).map (· + 1) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp [List.range', ih]

private theorem filter_lt_val_map {n k : ℕ} (hk : k ≤ n + 1) {α : Type*}
    (f : Fin (n + 1) → α) (F : ℕ → α) (hF : ∀ g : Fin (n + 1), g.val < k → f g = F g.val) :
    (Finset.univ.filter fun g : Fin (n + 1) => g.val < k).val.map f =
      ((List.range' 0 k).map F : Multiset α) := by
  have hcongr : (Finset.univ.filter fun g : Fin (n + 1) => g.val < k).val.map f =
      (Finset.univ.filter fun g : Fin (n + 1) => g.val < k).val.map (F ∘ Fin.val) := by
    refine Multiset.map_congr rfl fun g hg => ?_
    have hg' : g ∈ Finset.univ.filter (fun g : Fin (n + 1) => g.val < k) := hg
    exact hF g (Finset.mem_filter.1 hg').2
  rw [hcongr, ← Multiset.map_map]
  have himg : (Finset.univ.filter fun g : Fin (n + 1) => g.val < k).image Fin.val =
      Finset.range k := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hx
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  have hval : (Finset.univ.filter fun g : Fin (n + 1) => g.val < k).val.map Fin.val =
      (List.range' 0 k : Multiset ℕ) := by
    rw [← Finset.image_val_of_injOn Fin.val_injective.injOn, himg, Finset.range_val,
      Multiset.range, List.range_eq_range']
  rw [hval, Multiset.map_coe]

/-- The multiset of child labels of `π ∈ X` equals `children (labelX π)`. -/
theorem childrenX_multiset_eq {n : ℕ} {π : Equiv.Perm (Fin n)} (hX : InX π) :
    (Finset.univ.filter fun g : Fin (n + 1) => InX (insertMax π g)).val.map
      (fun g => labelX (insertMax π g)) = (children (labelX π) : Multiset TreeLabel) := by
  have hb := invariantsX_bounds π
  have hfilt : (Finset.univ.filter fun g : Fin (n + 1) => InX (insertMax π g)) =
      (Finset.univ.filter fun g : Fin (n + 1) => g.val < kX π) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact legalGapX_iff_lt_kX hX g
  rw [hfilt]
  set d := firstDescent π
  set b := least213Mid π
  set k := kX π
  let a := d - 1
  let m := k - 1
  have hda : d = a + 1 := by omega
  have hkm : k = m + 1 := by omega
  let F : ℕ → TreeLabel := fun i =>
    if i < d then TreeLabel.A (i + 1) b else TreeLabel.B a i
  have hF : ∀ g : Fin (n + 1), g.val < k → labelX (insertMax π g) = F g.val := by
    intro g hgk
    dsimp [F]
    by_cases hgd : g.val < d
    · obtain ⟨hd', hb', hk'⟩ := updateX_lt_d hX g hgd
      simp [hgd, labelX, hd', hb', hk', b]
    · have hlo : d ≤ g.val := by omega
      obtain ⟨hd', hb', hk'⟩ := updateX_ge_d hX g hlo hgk
      have hne : firstDescent π ≠ g.val + 1 := by omega
      simp [hgd, labelX, hd', hb', hk', hne, a, d]
  rw [filter_lt_val_map hb.2.2.2 _ F hF]
  have hsplit : List.range' 0 k = List.range' 0 d ++ List.range' d (k - d) := by
    have hk_eq : d + (k - d) = k := by omega
    rw [show List.range' d (k - d) = List.range' (0 + 1 * d) (k - d) by simp,
      List.range'_append, hk_eq]
  have hleft : (List.range' 0 d).map F = (List.range' 1 d).map (fun h => TreeLabel.A h b) := by
    have h1 : (List.range' 0 d).map F = (List.range' 0 d).map (fun i => TreeLabel.A (i + 1) b) := by
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range'] at hi
      have hid : i < d := by omega
      simp [F, hid]
    rw [h1, range'_succ_eq_map 0 d, List.map_map]
    rfl
  have hright : (List.range' d (k - d)).map F =
      (List.range' (a + 1) (m - a)).map (fun m' => TreeLabel.B a m') := by
    have hkd : k - d = m - a := by omega
    rw [hkd, hda]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range'] at hi
    have hid : ¬ i < d := by omega
    simp [F, hid]
  have hlist : (List.range' 0 k).map F =
      (List.range' 1 (a + 1)).map (fun h => TreeLabel.A h b) ++
      (List.range' (a + 1) (m - a)).map (fun m' => TreeLabel.B a m') := by
    rw [hsplit, List.map_append, hleft, hright, hda]
  rw [hlist]
  rcases invariantX_dichotomy hX with hbk | ⟨hdb, hbk⟩
  · have hlab : labelX π = TreeLabel.A a m := by
      simp [labelX, hbk, a, m, d, k]
    have hb_eq : b = m + 1 := by omega
    rw [hlab, children, hb_eq]
  · have hne : least213Mid π ≠ kX π := by omega
    have hlab : labelX π = TreeLabel.B a m := by
      simp [labelX, hne, a, m, d, k]
    have hb_eq : b = a + 1 := by omega
    rw [hlab, children, hb_eq]

/-- Exact enumeration of `X` by the common generating tree. -/
theorem countX_eq_treeCount (n : ℕ) : countX n = treeCount (TreeLabel.A 0 0) n := by
  exact card_eq_treeCount_of_treeIso InX inX_empty (fun _ h => inX_deleteMax h)
    labelX labelX_empty (fun _ h => childrenX_multiset_eq h) n

end Conjectures.BursteinA218225
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticEdges.lean =====
section
/-! # Eligible edges of the maximum-insertion tree of `X` -/

namespace Conjectures.ChernFuLinThreeStatistic

open BursteinA218225

/-- In an `A` node the old maximum ends the initial increasing run; in a `B`
node it follows the active prefix. Indices in `maxGap` are zero-based. -/
theorem max_location {n : ℕ} {π : Equiv.Perm (Fin (n+1))} (hX : InX π) :
    (least213Mid π = kX π ∧ firstDescent π = (maxGap π).val+2) ∨
    (least213Mid π = firstDescent π ∧ firstDescent π < kX π ∧ kX π = (maxGap π).val+1) := by
  let σ := deleteMax π
  let g := maxGap π
  have hs : InX σ := inX_deleteMax hX
  have he : insertMax σ g = π := insertMax_deleteMax π
  have hl : LegalGapX σ g := by change InX (insertMax σ g); rwa [he]
  have hk := (legalGapX_iff_lt_kX hs g).1 hl
  by_cases hg : g.val < firstDescent σ
  · obtain ⟨hd,hb,hk'⟩ := updateX_lt_d hs g hg
    rw [he] at hd hb hk'
    exact Or.inl ⟨hb.trans hk'.symm,hd⟩
  · obtain ⟨hd,hb,hk'⟩ := updateX_ge_d hs g (Nat.le_of_not_gt hg) hk
    rw [he] at hd hb hk'
    exact Or.inr ⟨hb.trans hd.symm,by omega,hk'⟩

theorem noninverse_edge_eligible {n : ℕ} {π : Equiv.Perm (Fin (n+1))} (hX : InX π)
    {g : Fin (n+2)} (hg : LegalGapX π g) (hni : (maxGap π).val < g.val) :
    g.val < least213Mid π := by
  have hk := (legalGapX_iff_lt_kX hX g).1 hg
  rcases max_location hX with ⟨_,_⟩ | ⟨_,_,_⟩ <;> omega

theorem eligible_inverse_edge_low {n : ℕ} {π : Equiv.Perm (Fin (n+1))} (hX : InX π)
    {g : Fin (n+2)} (he : g.val < least213Mid π) (hi : g.val ≤ (maxGap π).val) :
    g.val < firstDescent π := by
  rcases max_location hX with ⟨_,_⟩ | ⟨_,_,_⟩ <;> omega

theorem eligible_inverse_child {n : ℕ} {π : Equiv.Perm (Fin (n+1))} (hX : InX π)
    {g : Fin (n+2)} (he : g.val < least213Mid π) (hi : g.val ≤ (maxGap π).val) :
    InX (insertMax π g) ∧ least213Mid (insertMax π g) = kX (insertMax π g) ∧
    firstDescent (insertMax π g) = g.val+2 := by
  obtain ⟨hd,hb,hk⟩ := updateX_lt_d hX g (eligible_inverse_edge_low hX he hi)
  exact ⟨(legalGapX_iff_lt_kX hX g).2 (he.trans_le (invariantsX_bounds π).2.2.1),hb.trans hk.symm,hd⟩

/-- Inserting before the old maximum removes no right-to-left maxima. -/
theorem rma_inverse_edge {n : ℕ} (π : Equiv.Perm (Fin (n+1))) {g : Fin (n+2)}
    (hi : g.val ≤ (maxGap π).val) : rma (insertMax π g) = 1+rma π := by
  rw [rma_insertMax]; congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply if_congr _ rfl rfl
  refine ⟨And.right, fun hr => ⟨?_,hr⟩⟩
  apply (Fin.lt_succAbove_iff_le_castSucc g i).mpr
  change g.val ≤ i.val
  apply hi.trans
  by_contra! hlt
  have h := hr (maxGap π) hlt
  rw [maxGap, Equiv.apply_symm_apply] at h
  exact (Fin.le_last _).not_gt h

theorem ides_inverse_edge {n : ℕ} (π : Equiv.Perm (Fin (n+1))) {g : Fin (n+2)}
    (hi : g.val ≤ (maxGap π).val) : ides (insertMax π g) = ides π+1 := by
  rw [ides_insertMax, if_pos ((Fin.lt_succAbove_iff_le_castSucc ..).2 hi)]

end Conjectures.ChernFuLinThreeStatistic
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticXCut.lean =====
section
/-! # Marked cuts in the maximum-insertion history of an X tail

The first high letter is inserted at a gap strictly before every 213 middle.
Further high letters must be inserted before the preceding maximum. These
rules are proved for the actual tail predicate of the counting equivalence.
-/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

open BursteinA218225 Crossing Finset

def cutOK (a b : ℕ) (ν : Equiv.Perm (Fin (a+b))) : Prop :=
  (∀ i j, i< j → a≤(ν i).val → a≤(ν j).val → ν j<ν i) ∧
  (∀ i j l s, Is213 ν i j l → (ν l).val< a → a≤(ν s).val → ¬j< s)

theorem cutOK_iff {a b : ℕ} (ν : Equiv.Perm (Fin (a+b))) : cutOK a b ν ↔
    tailRules false (fun i => (ν i).val) (@tailRole a b ν) := by
  unfold tailRules; simp only [Bool.false_eq_true,ite_false]
  have h1 (i) : @tailRole a b ν i=1 ↔ (ν i).val< a := by simp [tailRole]
  have h3 (i) : @tailRole a b ν i=3 ↔ a≤(ν i).val := by simp [tailRole]
  simp only [h1,h3]; constructor
  · rintro ⟨hd,h⟩; exact ⟨hd,fun i j l s hij hjl hjs _ _ hl hs hji hil => h i j l s ⟨hij,hjl,hji,hil⟩ hl hs hjs⟩
  · rintro ⟨hd,h⟩; refine ⟨hd,?_⟩
    rintro i j l s ⟨hij,hjl,hji,hil⟩ hl hs hjs
    exact h i j l s hij hjl hjs ((show (ν i).val < (ν l).val from hil).trans hl)
      ((show (ν j).val < (ν i).val from hji).trans ((show (ν i).val < (ν l).val from hil).trans hl)) hl hs hji hil

private theorem succ213 {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n+1)) (i j l : Fin n) :
    Is213 (insertMax π g) (g.succAbove i) (g.succAbove j) (g.succAbove l) ↔ Is213 π i j l := by
  simp only [Is213,Fin.succAbove_lt_succAbove_iff,insertMax_order_iff]

private theorem midGap {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n+1)) :
    g.val< least213Mid π ↔ ∀ i j l, Is213 π i j l → g.val≤ j.val := by
  classical
  unfold least213Mid; rw [lt_min'_iff]; constructor
  · intro h i j l hijl
    have := h (j.val+1) (mem_insert_of_mem (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,i,l,hijl⟩,rfl⟩)); omega
  · intro h x hx; rcases mem_insert.mp hx with rfl|hx; exact g.isLt
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; obtain ⟨i,l,e⟩ := (mem_filter.mp hj).2
    exact Nat.lt_succ_of_le (h i j l e)

private theorem low_old {a b : ℕ} {ν : Equiv.Perm (Fin (a+b))} {g i : Fin (a+b+1)}
    (h : ((insertMax ν g) i).val< a) : ∃ x, g.succAbove x=i := by
  apply Fin.exists_succAbove_eq; rintro rfl; rw [insertMax_apply_self] at h; change a+b< a at h; omega

theorem cutOK_one {a : ℕ} (ν : Equiv.Perm (Fin a)) (g : Fin (a+1)) :
    cutOK a 1 (insertMax ν g) ↔ g.val < least213Mid ν := by
  rw [midGap]
  have selfhigh (j : Fin (a+1)) : a≤((insertMax ν g) j).val ↔ j=g := by
    refine g.succAboveCases ?_ (fun i => ?_) j
    · simp [insertMax_apply_self]
    · simp only [insertMax_apply_succAbove,Fin.val_castSucc,Fin.succAbove_ne,iff_false]; omega
  constructor
  · intro h i j l e
    have hh := h.2 _ _ _ g ((succ213 ν g i j l).mpr e) (by rw [insertMax_apply_succAbove]; exact (ν l).isLt) ((selfhigh g).mpr rfl)
    exact le_of_not_gt (fun hj => hh ((Fin.succAbove_lt_iff_castSucc_lt g j).mpr hj))
  · intro h; constructor
    · intro i j hij hi hj; exact (hij.ne (((selfhigh i).1 hi).trans ((selfhigh j).1 hj).symm)).elim
    · intro i j l s e hl hs hjs
      have he : s=g := (selfhigh s).1 hs; subst s
      have hi : ((insertMax ν g) i).val< a := Nat.lt_trans e.2.2.2 hl
      have hj : ((insertMax ν g) j).val< a := Nat.lt_trans e.2.2.1 hi
      obtain ⟨i,rfl⟩ := low_old (b:=0) hi; obtain ⟨j,rfl⟩ := low_old (b:=0) hj; obtain ⟨l,rfl⟩ := low_old (b:=0) hl
      exact (h i j l ((succ213 ..).mp e)).not_gt ((Fin.succAbove_lt_iff_castSucc_lt ..).mp hjs)

theorem cutOK_succ {a b : ℕ} (ν : Equiv.Perm (Fin (a+(b+1)))) (g : Fin (a+(b+1)+1)) :
    cutOK a (b+2) (insertMax ν g) ↔ cutOK a (b+1) ν ∧ g.val ≤ (maxGap ν).val := by
  let old := g.succAbove
  let μ := insertMax ν g
  have hnew : a≤(μ g).val := by rw [show μ g=Fin.last _ from insertMax_apply_self ..]; simp
  have hval (i) : (μ (old i)).val=(ν i).val := congrArg Fin.val (insertMax_apply_succAbove ..)
  have hmax : a≤(ν (maxGap ν)).val := by simp [maxGap]
  constructor
  · rintro ⟨hd,hm⟩; refine ⟨⟨?_,?_⟩,?_⟩
    · intro i j hij hi hj; exact (insertMax_order_iff ..).mp (hd _ _ (Fin.strictMono_succAbove _ hij) ((hval i) ▸ hi) ((hval j) ▸ hj))
    · intro i j l s e hl hs hjs
      exact hm _ _ _ _ ((succ213 ..).mpr e) ((hval l) ▸ hl) ((hval s) ▸ hs) (Fin.strictMono_succAbove _ hjs)
    · by_contra! hh
      have h := hd (old (maxGap ν)) g ((Fin.succAbove_lt_iff_castSucc_lt ..).2 hh) ((hval _) ▸ hmax) hnew
      rw [insertMax_apply_self] at h; exact (Fin.le_last _).not_gt h
  · rintro ⟨⟨hd,hm⟩,hg⟩
    have hb (i : Fin (a+(b+1))) (hi : a≤(ν i).val) : g< old i := by
      apply (Fin.lt_succAbove_iff_le_castSucc ..).mpr; apply hg.trans
      by_contra! hh; have h := hd i (maxGap ν) hh hi hmax
      rw [maxGap,Equiv.apply_symm_apply] at h; exact (Fin.le_last _).not_gt h
    constructor
    · intro i j hij hi hj
      by_cases he : i=g
      · subst i; obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hij.ne'; rw [insertMax_apply_self,insertMax_apply_succAbove]; exact Fin.castSucc_lt_last _
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq he
      have hvi : a≤(ν i).val := (hval _) ▸ hi
      by_cases hjg : j=g
      · subst j; exact (lt_asymm hij (hb i hvi)).elim
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjg
      exact (insertMax_order_iff ..).mpr (hd i j ((Fin.strictMono_succAbove _).lt_iff_lt.mp hij) hvi ((hval _) ▸ hj))
    · intro i j l s e hl hs hjs
      have hi : (μ i).val< a := Nat.lt_trans e.2.2.2 hl
      have hj : (μ j).val< a := Nat.lt_trans e.2.2.1 hi
      obtain ⟨i,rfl⟩ := low_old hi; obtain ⟨j,rfl⟩ := low_old hj; obtain ⟨l,rfl⟩ := low_old hl
      have eh := (succ213 ..).mp e
      by_cases hs' : s=g
      · subst s; have h := lt_trans hjs (hb (maxGap ν) hmax)
        exact hm i j l (maxGap ν) eh ((hval _) ▸ hl) hmax ((Fin.strictMono_succAbove _).lt_iff_lt.mp h)
      obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq hs'
      exact hm i j l s eh ((hval _) ▸ hl) ((hval _) ▸ hs) ((Fin.strictMono_succAbove _).lt_iff_lt.mp hjs)

end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticXMarkedTail.lean =====
section
/-! # Permutations counted by a marked maximum-insertion cut -/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

open BursteinA218225 Crossing

private theorem avoidOn_insert_old_iff {a b : ℕ} (ν : Equiv.Perm (Fin (a+b))) (g : Fin (a+b+1)) :
    AvoidOn (insertMax ν g) false (fun i => ((insertMax ν g) i).val< a) ↔
    AvoidOn ν false (fun i => (ν i).val< a) := by
  let e : Copy ν (insertMax ν g) := ⟨g.succAbove, Fin.strictMono_succAbove _,insertMax_order_iff ν g⟩
  have he : (fun i => ((insertMax ν g) i).val< a) = (fun i => ∃ j, (ν j).val< a ∧ e.f j=i) := by
    funext i; apply propext; constructor
    · intro hi; have hn : i≠g := by rintro rfl; rw [insertMax_apply_self] at hi; change a+b< a at hi; omega
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hn
      exact ⟨j,by simpa only [insertMax_apply_succAbove,Fin.val_castSucc] using hi,rfl⟩
    · rintro ⟨j,hj,rfl⟩; change ((insertMax ν g) (g.succAbove j)).val< a; simpa only [insertMax_apply_succAbove,Fin.val_castSucc] using hj
  rw [he,e.avoid_iff]

private theorem high_avoids {a b : ℕ} {ν : Equiv.Perm (Fin (a+b))} (h : cutOK a b ν) :
    AvoidOn ν false (fun i => a≤(ν i).val) := by
  intro k τ hb f hf ho hs
  obtain ⟨_,q,r,_,hqr,hq⟩ := basis_internal_min hb
  exact lt_asymm (h.1 _ _ (hf hqr) (hs q) (hs r)) ((ho _ _).mpr (hq r hqr.ne'))

theorem tailOK_X_iff (a b : ℕ) (ν : Equiv.Perm (Fin (a+b))) :
    TailOK false a b ν ↔ cutOK a b ν ∧ AvoidOn ν false (fun i => (ν i).val< a) := by
  exact ⟨fun h => ⟨(cutOK_iff ..).mpr h.1,h.2.1⟩,
    fun ⟨h,ha⟩ => ⟨(cutOK_iff ..).mp h,ha,high_avoids h⟩⟩

theorem first_cut {a : ℕ} (A : Equiv.Perm (Fin a)) (g : Fin (a+1)) :
    TailOK false a 1 (insertMax A g) ↔ InX A ∧ g.val< least213Mid A := by
  rw [tailOK_X_iff,cutOK_one,avoidOn_insert_old_iff (b:=0)]
  have he : (fun i => (A i).val< a) = fun _ => True := funext fun i => propext (iff_true_intro (A i).isLt)
  have h : AvoidOn A false (fun i => (A i).val< a) ↔ InX A := by rw [he]; exact avoidOn_all
  exact (and_congr_right fun _ => h).trans and_comm

theorem next_cut {a b : ℕ} (ν : Equiv.Perm (Fin (a+(b+1)))) (g : Fin (a+(b+1)+1)) :
    TailOK false a (b+2) (insertMax ν g) ↔ TailOK false a (b+1) ν ∧ g.val≤(maxGap ν).val := by
  rw [tailOK_X_iff,cutOK_succ,tailOK_X_iff]
  have e := avoidOn_insert_old_iff (a:=a) (b:=b+1) ν g
  exact ⟨fun ⟨⟨hx,hg⟩,ha⟩ => ⟨⟨hx,e.mp ha⟩,hg⟩,fun ⟨⟨hx,ha⟩,hg⟩ => ⟨⟨hx,hg⟩,e.mpr ha⟩⟩

theorem inverse_legal {n : ℕ} {ν : Equiv.Perm (Fin (n+1))} (h : InX ν) (g : Fin (n+2))
    (hg : g.val≤(maxGap ν).val) : LegalGapX ν g := by
  apply (legalGapX_iff_lt_kX h g).mpr
  have hb := invariantsX_bounds ν
  rcases max_location h with ⟨_,_⟩|⟨_,_,_⟩ <;> omega

/-- A permitted decorated right word is itself an X permutation. -/
theorem X_of_tail {a b : ℕ} (ν : Equiv.Perm (Fin (a+(b+1)))) (h : TailOK false a (b+1) ν) : InX ν := by
  induction b with
  | zero =>
    rw [← insertMax_deleteMax ν] at h ⊢; obtain ⟨hx,hg⟩ := (first_cut ..).1 h
    exact (legalGapX_iff_lt_kX hx _).2 (hg.trans_le (invariantsX_bounds _).2.2.1)
  | succ b ih =>
    rw [← insertMax_deleteMax ν] at h ⊢; obtain ⟨hx,hg⟩ := (next_cut ..).1 h
    exact inverse_legal (ih _ hx) _ hg

end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticCutWeights.lean =====
section
/-! # Genuine weights of the marked cuts, including the skipped comparison -/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

open BursteinA218225 Finset

private theorem inverse_pos_insert {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n+1)) {v : ℕ} (hv : v< n) :
    pos (insertMax π g) v=(g.succAbove (π.symm ⟨v,hv⟩)).val := by
  have he := insertMax_symm_castSucc π g (⟨v,hv⟩ : Fin n)
  simp only [pos,dif_pos (by omega : v< n+1)]; exact congrArg Fin.val he

private theorem internal_insert {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n+1)) (a b : ℕ) (h : a+b≤ n) :
    internal (pos (insertMax π g)) a b=internal (pos π) a b := by
  apply sum_congr rfl; intro i hi; have := mem_range.mp hi
  rw [inverse_pos_insert π g (by omega : a+i+1< n),inverse_pos_insert π g (by omega : a+i< n)]
  simp only [pos,dif_pos (by omega : a+i+1< n),dif_pos (by omega : a+i< n)]
  exact if_congr ((Fin.strictMono_succAbove g).lt_iff_lt) rfl rfl

theorem tailWeight_one {a : ℕ} (A : Equiv.Perm (Fin a)) (g : Fin (a+1)) :
    tailWeight a 1 (insertMax A g) = T^ides A * Z^rma (insertMax A g) := by
  rw [tailWeight,internal_insert _ _ 0 a (by omega),← ides_internal]; simp [internal]

theorem tailWeight_next {a b : ℕ} (ν : Equiv.Perm (Fin (a+(b+1)))) (g : Fin (a+(b+1)+1))
    (hg : g.val≤(maxGap ν).val) : tailWeight a (b+2) (insertMax ν g) = tailWeight a (b+1) ν*(T*Z) := by
  have h₁ : internal (pos (insertMax ν g)) a (b+2) = internal (pos ν) a (b+1)+1 := by
    rw [internal_add _ a (b+1) 1,internal_insert _ _ a (b+1) (by omega)]
    have hval := pos_of_apply (show ((insertMax ν g) g).val=a+(b+1) by rw [insertMax_apply_self]; rfl)
    have hl := inverse_pos_insert ν g (show a+b< a+(b+1) by omega)
    have he : g.val < (g.succAbove (maxGap ν)).val := (Fin.lt_succAbove_iff_le_castSucc ..).2 hg
    change internal _ _ _ + internal _ _ 1 + join _ _ _ _ = _
    simp only [join,Nat.zero_lt_succ,Nat.lt_add_one,true_and,internal,Nat.sub_self,range_zero,sum_empty,add_zero]
    rw [hval,show a+(b+1)-1=a+b by omega,hl]; change _ + (if g.val < (g.succAbove (maxGap ν)).val then 1 else 0) = _
    rw [if_pos he]
  rw [tailWeight,internal_insert ν g 0 a (show 0+a≤ a+(b+1) by omega),h₁,rma_inverse_edge ν hg,tailWeight]
  simp [pow_add]; ring

end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticKernel.lean =====
section
/-! # Fraction-free elimination for the weighted tail kernel

These are polynomial identities over an integral domain. In particular the
elimination can be used directly in the power series ring: neither a Laurent
series coercion nor division by a positive-order formal series is needed.
Here `k = xtz` in the combinatorial specialization.
-/

namespace Conjectures.ChernFuLinThreeStatistic.Kernel

variable {R : Type*} [CommRing R]

def cubic (s x k z : R) : R :=
  -(k^2*s*(z+1)) - k*s^2*(2*z+1) + 2*k*s*x*z + 2*k*s*z + k*s - k*x*z
    - s^3*z + s^2*x*z + 2*s^2*z - 2*s*x*z - s*z + x*z

def D (s k : R) : R := 1-k-2*s+2*k*s+s^2

def baseNum (s k z : R) : R := k*s*z-k*s-k*z-s*z+z

def momentNum (s k z : R) : R :=
  2*k^2*s*z-k^2*z+2*k*s^2*z-k*s^2-4*k*s*z+k*s+2*k*z-s^2*z+2*s*z-z

/-- Common denominator of the original two-by-two kernel. -/
def H (s k z : R) : R := s*z*(s-1)*(k+s-1)

def k11 (s x k z : R) : R := (s-x)*z*(s-1)*(k+s-1)+k*s*(s-1)-x*z*k*s
def k12 (s x k z : R) : R := x*k*z*(k+s-1)
def k21 (s k z : R) : R := -k*s*(s*z-s+1)
def k22 (s x k z : R) : R := (s-x)*z*(s-1)*(k+s-1)+k*s*z*(k+s-1)

theorem determinant (s x k z : R) :
    k11 s x k z * k22 s x k z - k12 s x k z * k21 s k z =
      (x-s)*z*(s-1)*(k+s-1)*cubic s x k z := by
  unfold k11 k22 k12 k21 cubic; ring

theorem cubic_at_x (x k z : R) : cubic x x k z = -k*x*(k*z+k+x-z-1) := by
  unfold cubic; ring

/-- Kernel equations after multiplying through by `H` and the common terminal
weight denominator `e`. `a,b` are the unknown coefficients at index zero. -/
def System (s x k z a b f g e : R) : Prop :=
  ∃ A B : R,
    e*(k11 s x k z*A+k12 s x k z*B) = H s k z*(x*g-e*a) ∧
    e*(k21 s k z*A+k22 s x k z*B) = H s k z*(f-e*b)

private def elim (s x k z a b f g e : R) : R :=
  k11 s x k z*(f-e*b) - k21 s k z*(x*g-e*a)

private theorem eliminate [IsDomain R] {s x k z a b f g e : R}
    (hs : s = x ∨ cubic s x k z = 0) (hH : H s k z ≠ 0)
    (h : System s x k z a b f g e) : elim s x k z a b f g e = 0 := by
  obtain ⟨A, B, h₁, h₂⟩ := h
  have hd : k11 s x k z*k22 s x k z-k12 s x k z*k21 s k z = 0 := by
    rw [determinant]; rcases hs with rfl | hc <;> simp [*]
  apply (mul_eq_zero.mp (show H s k z * elim s x k z a b f g e = 0 by
    unfold elim
    linear_combination k21 s k z * h₁ - k11 s x k z * h₂ + e*B*hd)).resolve_left hH

private theorem at_x (x k z a b : R) (moment : Bool) :
    elim x x k z a b (if moment then 1-k else 1) 1 (if moment then 1-k-x else 1-x) =
      -k*x*(x*z-x+1)*(if moment then 1-k-x else 1-x)*(a-b+1) := by
  cases moment <;> simp [elim,k11,k21] <;> ring

private theorem at_root_base (s x k z b : R) :
    elim s x k z (b-1) b 1 1 (1-s) = (x-s)*(1-s)*(z*D s k*b-baseNum s k z) := by
  unfold elim k11 k21 D baseNum; ring

private theorem at_root_moment (s x k z b : R) :
    elim s x k z (b-1) b (1-k) 1 (1-k-s) =
      -(x-s)*(z*(k+s-1)*D s k*b-momentNum s k z) := by
  unfold elim k11 k21 D momentNum; ring

theorem moment_certificate (s x k z : R) :
    x*z*D s k*(momentNum s k z-(k+s-1)*baseNum s k z) -
      k*(k+s-1)*(baseNum s k z-z*D s k)^2 =
    k*s*(k*z+k+s*z-z)*cubic s x k z := by
  unfold cubic D baseNum momentNum; ring

private theorem first_root [IsDomain R] {x k z a b : R} (moment : Bool)
    (hH : H x k z ≠ 0) (hk : k ≠ 0) (hc : x*z-x+1 ≠ 0)
    (hs : System x x k z a b (if moment then 1-k else 1) 1 (if moment then 1-k-x else 1-x)) :
    a = b-1 := by
  have he := eliminate (Or.inl rfl) hH hs
  rw [at_x _ _ _ _ _ moment] at he
  have hprod := hH
  simp only [H, ne_eq, mul_eq_zero, not_or] at hprod
  have he' : (if moment then 1-k-x else 1-x) ≠ 0 := by
    cases moment <;> dsimp <;> intro hz
    · apply hprod.1.2; linear_combination -hz
    · apply hprod.2; linear_combination -hz
  have hf := (mul_eq_zero.mp he).resolve_left (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk) hprod.1.1.1) hc) he')
  linear_combination hf

/-- At the two roots, the ordinary and moment systems imply the tail moment
identity. Every cancellation that needs a nonzero factor is explicit. -/
theorem two_root_moment [IsDomain R] {r x k z a b a' m : R}
    (hr : cubic r x k z = 0) (hrx : r ≠ x) (hHr : H r k z ≠ 0) (hHx : H x k z ≠ 0)
    (hk : k ≠ 0) (hc : x*z-x+1 ≠ 0) (hD : D r k ≠ 0)
    (h₁ : System x x k z a b 1 1 (1-x)) (h₂ : System r x k z a b 1 1 (1-r))
    (h₃ : System x x k z a' m (1-k) 1 (1-k-x)) (h₄ : System r x k z a' m (1-k) 1 (1-k-r)) :
    x*(m-b) = k*(b-1)^2 := by
  have ha : a = b-1 := first_root false hHx hk hc h₁
  have ha' : a' = m-1 := first_root true hHx hk hc h₃
  have hB := eliminate (Or.inr hr) hHr h₂
  have hM := eliminate (Or.inr hr) hHr h₄
  rw [ha, at_root_base] at hB
  rw [ha', at_root_moment] at hM
  have hprod := hHr
  simp only [H, ne_eq, mul_eq_zero, not_or] at hprod
  have h1r : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hprod.1.2))
  have hB' := sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hrx.symm) h1r))
  have hM' := sub_eq_zero.mp ((mul_eq_zero.mp hM).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hrx.symm)))
  have h := moment_certificate r x k z
  rw [hr, mul_zero, ← hM', ← hB'] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (r+k-1)*(z*D r k)^2 * (x*(m-b)-k*(b-1)^2) = 0 by
    linear_combination h)).resolve_left
  rw [add_comm r k]
  exact mul_ne_zero hprod.2 (pow_ne_zero _ (mul_ne_zero hprod.1.1.2 hD))

end Conjectures.ChernFuLinThreeStatistic.Kernel
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticRoot.lean =====
section
/-! # The second, positive-order root of the weighted tail kernel -/

namespace Conjectures.ChernFuLinThreeStatistic.Kernel

open PowerSeries

variable {K : Type*} [Field K]

/-- Hensel lifting of the simple root zero of a monic cubic modulo `X`. -/
private theorem lift_cubic (a b c : PowerSeries K) (hb : constantCoeff b = 1)
    (hc : constantCoeff c = 0) :
    ∃ r : PowerSeries K, constantCoeff r = 0 ∧ r^3+a*r^2+b*r+c = 0 := by
  let p : Cubic (PowerSeries K) := ⟨1,a,b,c⟩
  have hmonic : p.toPoly.Monic := p.leadingCoeff_of_a_ne_zero one_ne_zero
  let I := Ideal.span {(X : PowerSeries K)}
  have hc' : p.toPoly.eval 0 ∈ I := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, p.coeff_eq_d, Ideal.mem_span_singleton, X_dvd_iff]
    exact hc
  have hb' : IsUnit (p.toPoly.derivative.eval 0) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simpa [p.coeff_eq_c] using (isUnit_iff_constantCoeff.mpr (by rw [hb]; exact isUnit_one) : IsUnit b)
  obtain ⟨r,hroot,hr⟩ := HenselianRing.is_henselian (I := I) p.toPoly hmonic 0 hc'
    (hb'.map (Ideal.Quotient.mk I))
  refine ⟨r, X_dvd_iff.mp (Ideal.mem_span_singleton.mp (by simpa using hr : r ∈ I)), ?_⟩
  simpa [Polynomial.IsRoot, Cubic.toPoly, p] using hroot

/-- The specialized cubic really has a root distinct from `X`, with all the
nonvanishing required for division-free elimination. -/
theorem formal_root {t z : K} (ht : t ≠ 0) (hz : z ≠ 0) (hz' : z+1 ≠ 0) :
    let x : PowerSeries K := X
    let k := x*C t*C z
    ∃ r : PowerSeries K, constantCoeff r = 0 ∧ cubic r x k (C z) = 0 ∧ r ≠ x ∧
      H r k (C z) ≠ 0 ∧ H x k (C z) ≠ 0 ∧ k ≠ 0 ∧ x*C z-x+1 ≠ 0 ∧ D r k ≠ 0 := by
  let x : PowerSeries K := X
  let k := x*C t*C z
  let v : PowerSeries K := C z⁻¹
  have hx : x ≠ 0 := PowerSeries.X_ne_zero
  have hzC : C z ≠ 0 := fun h => hz (by simpa using congrArg constantCoeff h)
  have htC : C t ≠ 0 := fun h => ht (by simpa using congrArg constantCoeff h)
  have hv : C z * v = 1 := by simp [v, ← map_mul, hz]
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero hx htC) hzC
  have hx0 : constantCoeff x = 0 := constantCoeff_X
  have hk0 : constantCoeff k = 0 := by simp [k,hx0]
  let a := k*(2+v)-x-2
  let b := k^2*(1+v)-2*k*x-2*k-k*v+2*x+1
  let c := k*x-x
  obtain ⟨r,hr0,hroot⟩ := lift_cubic a b c (by simp [b,hk0,hx0]) (by simp [c,hk0,hx0])
  have hr : cubic r x k (C z) = 0 := by
    dsimp [a,b,c] at hroot
    unfold cubic
    linear_combination -(C z)*hroot + (k*r^2+k^2*r-k*r)*hv
  have const_ne {f : PowerSeries K} (h : constantCoeff f ≠ 0) : f ≠ 0 :=
    fun e => h (e ▸ map_zero _)
  have hki : k-1 ≠ 0 := const_ne (by simp [hk0])
  have hrne : r ≠ 0 := by
    rintro rfl
    have hc : (k-1)*x = 0 := by simpa [c,sub_mul] using hroot
    exact mul_ne_zero hki hx hc
  have hrx : r ≠ x := by
    rintro rfl
    rw [cubic_at_x] at hr
    have hn : k*C z+k+x-C z-1 ≠ 0 := const_ne (by
      simp [hk0,hx0]
      intro h; apply hz'; linear_combination -h)
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk) hx) hn hr
  have hH (s : PowerSeries K) (hs : s ≠ 0) (hs0 : constantCoeff s = 0) : H s k (C z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hs hzC) (const_ne (by simp [hs0])))
      (const_ne (by simp [hk0,hs0]))
  exact ⟨r,hr0,hr,hrx,hH r hrne hr0,hH x hx hx0,hk,const_ne (by simp),
    const_ne (by simp [D,hr0])⟩

end Conjectures.ChernFuLinThreeStatistic.Kernel
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticMoment.lean =====
section
/-! # From the two flag-word recurrences to the weighted moment

The cumulative sums `p`, `q`, `w` in the recurrences start at index one;
using their first differences avoids any division by the catalytic variable.
-/

namespace Conjectures.ChernFuLinThreeStatistic.Kernel

open PowerSeries

variable {R : Type*} [CommRing R]

/-- `p n = ∑_{h=1}^n α h u^(n-h)`, `q n = ∑_{h=1}^n α h`, and
`w n = ∑_{h=1}^n β h`. The terminals are `v^n`, `g*v^n`. -/
structure Recurrence (x k u iz v g : R) where
  α : ℕ → R
  β : ℕ → R
  p : ℕ → R
  q : ℕ → R
  w : ℕ → R
  p0 : p 0 = 0
  q0 : q 0 = 0
  w0 : w 0 = 0
  ps : ∀ n, p (n+1) = u*p n + α (n+1)
  qs : ∀ n, q (n+1) = q n + α (n+1)
  ws : ∀ n, w (n+1) = w n + β (n+1)
  αs : ∀ n, α n = x*α (n+1)+k*u*iz*p n+x*(g*v^n+k*w (n+1)+p (n+1)-q (n+1))
  βs : ∀ n, β n = v^n+x*β (n+1)+k*w n+(1+k*u*iz)*p n-q n

private def shift (f : ℕ → R) (n : ℕ) := f (n+1)

private theorem shift_eq (f : ℕ → R) : X*mk (shift f) = mk f-C (f 0) := by
  unfold shift
  simpa using (sub_const_eq_X_mul_shift (mk f)).symm

private theorem mk_add (f g : ℕ → R) : mk (f+g) = mk f + mk g := by ext; simp
private theorem mk_sub (f g : ℕ → R) : mk (f-g) = mk f - mk g := by ext; simp
private theorem mk_scale (a : R) (f : ℕ → R) : mk (fun n => a*f n) = C a * mk f := by
  ext; simp

private theorem geom_eq (v : R) : (1-C v*X)*mk (fun n : ℕ => v^n) = 1 := by
  have h := shift_eq (fun n : ℕ => v^n)
  have hv : shift (fun n : ℕ => v^n) = fun n => v*v^n := funext fun n => pow_succ' ..
  rw [hv, mk_scale, pow_zero, map_one] at h
  linear_combination -h

/-- Evaluate at any admissible `s` with a ring homomorphism that fixes the
coefficient ring and sends the catalytic indeterminate to `s`. -/
theorem system_of_recurrence {x s k u iz z v g : R} (T : Recurrence x k u iz v g)
    (hu : u*(1-k) = 1) (hiz : z*iz = 1) (E : PowerSeries R →+* R)
    (hc : ∀ a, E (C a) = a) (hx : E X = s) :
    System s x k z (T.α 0) (T.β 0) 1 g (1-v*s) := by
  let J (f : ℕ → R) := E (mk f)
  have plus (f g : ℕ → R) : J (f+g) = J f + J g := by simp [J,mk_add]
  have minus (f g : ℕ → R) : J (f-g) = J f - J g := by simp [J,mk_sub]
  have scal (c : R) (f : ℕ → R) : J (fun i => c*f i) = c*J f := by simp [J,mk_scale,hc]
  have sh (f : ℕ → R) : s*J (shift f) = J f-f 0 := by
    simpa [J,hx,hc] using congrArg E (shift_eq f)
  let A := J T.α-T.α 0
  let B := J T.β-T.β 0
  let P := J T.p
  let Q := J T.q
  let W := J T.w
  let F := J fun n : ℕ => v^n
  let e := 1-v*s
  have he : e*F = 1 := by simpa [e,F,J,hc,hx] using congrArg E (geom_eq v)
  have hP : (k+s-1)*P = (k-1)*A := by
    have h : shift T.p = (fun n => u*T.p n) + shift T.α := funext T.ps
    have h' := sh T.p
    rw [h, plus, scal,T.p0,sub_zero,mul_add,sh] at h'
    dsimp only [P,A]; linear_combination (1-k)*h' - s*J T.p*hu
  have hQ : (s-1)*Q = -A := by
    have h : shift T.q = T.q + shift T.α := funext T.qs
    have h' := sh T.q
    rw [h, plus,T.q0,sub_zero,mul_add,sh] at h'
    dsimp [Q,A]; linear_combination h'
  have hW : (s-1)*W = -B := by
    have h : shift T.w = T.w + shift T.β := funext T.ws
    have h' := sh T.w
    rw [h, plus,T.w0,sub_zero,mul_add,sh] at h'
    dsimp [W,B]; linear_combination h'
  have ha : s*(A+T.α 0) = x*A + k*u*iz*s*P + x*(s*g*F + k*W + P-Q) := by
    have h : T.α = (fun n => x*shift T.α n) + (fun n => k*u*iz*T.p n) +
      (fun n => x*((((fun j : ℕ => g*v^j) + (fun j : ℕ => k*shift T.w j) + shift T.p - shift T.q) : ℕ → R) n)) := funext T.αs
    have h' := congrArg J h
    rw [plus,plus,scal,scal,scal,minus,plus,plus,scal,scal] at h'
    dsimp only [A,F,W,P,Q]
    linear_combination s*h' + x*sh T.α + x*k*sh T.w + x*sh T.p - x*sh T.q
      - x*k*T.w0 - x*T.p0 + x*T.q0
  have hb : s*(B+T.β 0) = s*F + x*B + s*k*W + s*(1+k*u*iz)*P-s*Q := by
    have h : T.β = (fun n : ℕ => v^n) + (fun n => x*shift T.β n) +
      (fun n => k*T.w n) + (fun n => (1+k*u*iz)*T.p n) - T.q := funext T.βs
    have h' := congrArg J h
    rw [minus,plus,plus,plus,scal,scal,scal] at h'
    dsimp only [B,F,W,P,Q]
    linear_combination s*h' + x*sh T.β
  have huv : z*(k-1)*u*iz = -1 := by linear_combination -z*iz*hu - hiz
  refine ⟨A,B,?_,?_⟩ <;> change e * _ = _ * _
  · unfold k11 k12 H
    linear_combination e*z*(s-1)*(k+s-1)*ha + x*s*z*(s-1)*(k+s-1)*g*he
      + e*z*(s-1)*(k*u*iz*s+x)*hP - e*x*z*(k+s-1)*hQ + e*x*k*z*(k+s-1)*hW
      + e*k*s*(s-1)*A*huv
  · unfold k21 k22 H
    linear_combination e*z*(s-1)*(k+s-1)*hb + s*z*(s-1)*(k+s-1)*he
      + e*s*z*(s-1)*(1+k*u*iz)*hP - e*s*z*(k+s-1)*hQ + e*s*k*z*(k+s-1)*hW
      + e*s*(s-1)*k*A*huv

private theorem scale_system {s x k z a b f g e : R} (h : System s x k z a b f g e) (d : R) :
    System s x k z a b (d*f) (d*g) (d*e) := by
  obtain ⟨A,B,ha,hb⟩ := h
  exact ⟨A,B,by linear_combination d*ha,by linear_combination d*hb⟩

open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology in
private theorem catalytic_eval {K : Type*} [Field K] (s : PowerSeries K) (hs : constantCoeff s = 0) :
    ∃ E : PowerSeries (PowerSeries K) →+* PowerSeries K, (∀ a, E (C a) = a) ∧ E X = s := by
  let _ : UniformSpace K := ⊥
  let φ := RingHom.id (PowerSeries K)
  have hφ : Continuous φ := continuous_id
  have h : HasEval s := WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero hs
  refine ⟨eval₂Hom hφ h, fun a => ?_, ?_⟩
  · rw [coe_eval₂Hom, eval₂_C]; rfl
  · rw [coe_eval₂Hom, eval₂_X]

/-- The ordinary and weighted recurrences imply `M = R + tR²`, with
`R = z(β₀-1)` and `M = z(β̃₀-1)`. This is an implication about recurrences;
applying it to permutation statistics requires the flag-word counting rules. -/
theorem moment_of_recurrences {K : Type*} [Field K] {t z : K}
    (ht : t ≠ 0) (hz : z ≠ 0) (hz' : z+1 ≠ 0)
    (u : PowerSeries K) (hu : u*(1-X*C t*C z) = 1)
    (T : Recurrence X (X*C t*C z) u (C z⁻¹) 1 1)
    (M : Recurrence X (X*C t*C z) u (C z⁻¹) u u) :
    C z*(M.β 0-1) = C z*(T.β 0-1) + C t*(C z*(T.β 0-1))^2 := by
  let x : PowerSeries K := X
  let k := x*C t*C z
  obtain ⟨r,hr0,hr,hrx,hHr,hHx,hk,hc,hD⟩ := formal_root ht hz hz'
  have hiz : C z*C z⁻¹ = 1 := by simp [← map_mul,hz]
  have systems (s : PowerSeries K) (hs : constantCoeff s = 0) :
      System s x k (C z) (T.α 0) (T.β 0) 1 1 (1-s) ∧
      System s x k (C z) (M.α 0) (M.β 0) (1-k) 1 (1-k-s) := by
    obtain ⟨E,h₁,h₂⟩ := catalytic_eval s hs
    constructor
    · simpa using system_of_recurrence T hu hiz E h₁ h₂
    · have h := scale_system (system_of_recurrence M hu hiz E h₁ h₂) (1-k)
      have hgu : (1-k)*u = 1 := by rwa [mul_comm]
      have hden : (1-k)*(1-u*s) = 1-k-s := by linear_combination -s*hgu
      simpa only [mul_one,hgu,hden] using h
  have h₁ := systems x constantCoeff_X
  have h₂ := systems r hr0
  have h := two_root_moment hr hrx hHr hHx hk hc hD h₁.1 h₂.1 h₁.2 h₂.2
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := K))
  linear_combination C z*h

end Conjectures.ChernFuLinThreeStatistic.Kernel
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticFlagWord.lean =====
section
/-! # The affine dependence of the extension series on the active flags

For fixed `a`, extending a flag word to the right leaves the non-high children
unchanged except for the same suffix. Subtracting the two extension equations
therefore factors out the value of `L` on the added suffix. Uniqueness only
needs reduction modulo successive powers of `X`.
-/

namespace Conjectures.ChernFuLinThreeStatistic.Kernel

open PowerSeries Finset

variable {K : Type*} [Field K]
noncomputable section
local notation "S" => PowerSeries K

def factor (u iz : S) (w : List Bool) : S := u^w.length * iz^(w.count true)

def L (u iz : S) : List Bool → S
  | [] => 0
  | b::w => u*(if b then iz else 1)*(1+L u iz w)

theorem factor_append (u iz : S) (p w : List Bool) : factor u iz (p++w)=factor u iz p*factor u iz w := by
  simp [factor,pow_add]; ring

theorem L_append (u iz : S) (p w : List Bool) : L u iz (p++w)=L u iz p + factor u iz p*L u iz w := by
  induction p with
  | nil => simp [L,factor]
  | cons b p ih => cases b <;> simp [L,factor,ih,pow_succ] <;> ring

theorem L_zeros (u iz k : S) (hu : u*(1-k)=1) (d : ℕ) : k*L u iz (List.replicate d false)=u^d-1 := by
  induction d with
  | zero => simp [L]
  | succ d ih => simp only [List.replicate_succ,L,Bool.false_eq_true,ite_false,mul_one,pow_succ]; linear_combination u*ih - hu

def pre (d : ℕ) := List.replicate d false ++ [true]

theorem factor_pre (u iz : S) (d : ℕ) : factor u iz (pre d)=u^(d+1)*iz := by simp [pre,factor,List.count_replicate]

theorem L_pre (u iz k : S) (hu : u*(1-k)=1) (d : ℕ) :
    k*L u iz (pre d) = (1+k*u*iz)*u^d-1 := by
  rw [pre,L_append]; simp [factor,List.count_replicate,L]; linear_combination L_zeros u iz k hu d

/-- The compressed flag recurrence from the generating tree. `A` is its
extension series; `B0` is the base of the trailing run of B states. -/
structure Flags (k u iz v g : S) where
  A : ℕ → List Bool → S
  B0 : ℕ → S
  base : ∀ a, B0 a = g*v^a+k*∑ j ∈ range (a+1), A (j+1) (List.replicate (a-j) false)
  node : ∀ a W, A a W = v^a + X*A (a+1) W +
    k*(∑ j ∈ range a, A (j+1) (pre (a-1-j) ++ W)) + X*B0 a*L u iz W

private theorem shift_unique {k u iz v g : S} (H : Flags k u iz v g) (hk : X ∣ k)
    (W V : List Bool) (s : S) (hs : L u iz W=s*L u iz V) :
    ∀ a P, H.A a (P++W)-H.A a P = s*(H.A a (P++V)-H.A a P) := by
  let D (a : ℕ) (P : List Bool) := H.A a (P++W)-H.A a P-s*(H.A a (P++V)-H.A a P)
  have step (a P) : D a P = X*D (a+1) P + k*∑ j ∈ range a, D (j+1) (pre (a-1-j)++P) := by
    unfold D
    simp only [List.append_assoc,sum_sub_distrib,← mul_sum]
    have hW := H.node a (P++W); have hV := H.node a (P++V); have hP := H.node a P
    rw [L_append,hs] at hW; rw [L_append] at hV
    linear_combination hW - s*hV + (s-1)*hP
  have divides (n : ℕ) : ∀ a P, X^n ∣ D a P := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a P; rw [step,pow_succ']
      exact dvd_add (mul_dvd_mul (dvd_refl _) (ih ..))
        (mul_dvd_mul hk (Finset.dvd_sum (fun j _ => ih ..)))
  intro a P
  apply sub_eq_zero.mp
  change D a P=0
  apply PowerSeries.ext; intro n
  simpa using (X_pow_dvd_iff.mp (divides (n+1) a P) n (by omega))

theorem flags_affine {k u iz v g : S} (H : Flags k u iz v g) (hk : X ∣ k) (hu : u*(1-k)=1) :
    ∃ α β : ℕ → S, (∀ a, β a = H.A a []) ∧ ∀ a W, H.A a W = α a*L u iz W + β a := by
  let α a := (1-k)*(H.A a [false]-H.A a [])
  refine ⟨α,fun a => H.A a [],fun _ => rfl,?_⟩
  intro a W
  have hs : L u iz W = ((1-k)*L u iz W)*L u iz [false] := by
    simp only [L,Bool.false_eq_true,ite_false,mul_one,add_zero]; linear_combination -(L u iz W)*hu
  have he := shift_unique H hk W [false] _ hs a []
  simp only [List.nil_append] at he; dsimp [α]; linear_combination he

end
end Conjectures.ChernFuLinThreeStatistic.Kernel
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticFlagMoment.lean =====
section
/-! # Evaluation of the moment for the active-flag extension series -/

namespace Conjectures.ChernFuLinThreeStatistic.Kernel

open PowerSeries Finset

variable {K : Type*} [Field K]
local notation "S" => PowerSeries K
noncomputable section

private def conv (u : S) (α : ℕ → S) (a : ℕ) := ∑ j ∈ range a, α (j+1)*u^(a-1-j)
private def cum (α : ℕ → S) (a : ℕ) := ∑ j ∈ range a, α (j+1)

private theorem conv_succ (u : S) (α : ℕ → S) (a : ℕ) : conv u α (a+1) = u*conv u α a + α (a+1) := by
  unfold conv; rw [sum_range_succ,mul_sum]; simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
  congr 1; apply sum_congr rfl; intro j hj
  rw [show a-j=(a-1-j)+1 by have := mem_range.mp hj; omega,pow_succ]; ring

theorem rec_of_flags {k u iz v g : S} (H : Flags k u iz v g) (hk : X∣k) (hu : u*(1-k)=1) :
    ∃ R : Recurrence X k u iz v g, R.β 0 = H.A 0 [] := by
  obtain ⟨α,β,hβ,hval⟩ := flags_affine H hk hu
  let p := conv u α; let q := cum α; let w := cum β
  have hB (a) : H.B0 a = g*v^a + k*w (a+1) + p (a+1) - q (a+1) := by
    rw [H.base]; dsimp [p,q,w,conv,cum]; rw [mul_sum,mul_sum]
    rw [add_assoc,add_sub_assoc,← sum_add_distrib,← sum_sub_distrib]
    congr 1; apply sum_congr rfl; intro j _; rw [hval]
    linear_combination α (j+1)*L_zeros u iz k hu (a-j)
  have rest (a W) : k*(∑ j ∈ range a, H.A (j+1) (pre (a-1-j)++W)) =
      k*w a+(1+k*u*iz)*p a-q a + k*u*iz*p a*L u iz W := by
    dsimp [w,p,q,cum,conv]
    simp only [mul_sum,sum_mul]; rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro j _; rw [hval,L_append,factor_pre,pow_succ]
    linear_combination α (j+1)*L_pre u iz k hu (a-1-j)
  have eqn (a W) := H.node a W
  simp_rw [rest,hval] at eqn
  have hb (a) := eqn a []
  simp only [L,mul_zero,zero_add,add_zero] at hb
  have ha (a) := eqn a [false]
  simp only [L,Bool.false_eq_true,ite_false,mul_one,add_zero] at ha
  let R : Recurrence X k u iz v g :=
    { α := α, β := β, p := p, q := q, w := w
      p0 := by simp [p,conv]
      q0 := by simp [q,cum]
      w0 := by simp [w,cum]
      ps := conv_succ u α
      qs := fun a => by simp [q,cum,sum_range_succ]
      ws := fun a => by simp [w,cum,sum_range_succ]
      βs := fun a => by linear_combination hb a
      αs := fun a => by
        rw [← hB]; apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (show (1-k)*u=1 by rwa [mul_comm]))
        linear_combination ha a - hb a }
  exact ⟨R,hβ 0⟩

theorem moment_of_flags {t z : K} (ht : t≠0) (hz : z≠0) (hz' : z+1≠0) {u : S}
    (hu : u*(1-X*C t*C z)=1)
    (A : Flags (X*C t*C z) u (C z⁻¹) 1 1) (M : Flags (X*C t*C z) u (C z⁻¹) u u) :
    C z*(M.A 0 []-1) = C z*(A.A 0 []-1)+C t*(C z*(A.A 0 []-1))^2 := by
  have hk : X ∣ X*C t*C z := ⟨C t*C z,by ring⟩
  obtain ⟨α,hα⟩ := rec_of_flags A hk hu; obtain ⟨μ,hμ⟩ := rec_of_flags M hk hu
  rw [← hα,← hμ]; exact moment_of_recurrences ht hz hz' u hu α μ

end
end Conjectures.ChernFuLinThreeStatistic.Kernel
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticFlagTree.lean =====
section
/-! # The full flag-word generating tree, with genuine x-adic extension sums

An A state records its increasing prefix length and the flags in its active
tail. A B state needs only the lengths of these portions. Each recursive call
costs one power of `X`, so coefficients of any order are given by a finite
calculation, even for terminal weights which themselves are series.
-/

namespace Conjectures.ChernFuLinThreeStatistic.Kernel

open PowerSeries Finset
noncomputable section
variable {K : Type*} [Field K]
local notation "S" => PowerSeries K

inductive State where
  | A (a : ℕ) (W : List Bool)
  | B (a j : ℕ)
  deriving DecidableEq

def terminal (v g : S) : State → S
  | .A a _ => v^a
  | .B a _ => g*v^a

/-- One extension step; the uniform factor `X` is applied by the caller. -/
def step {R : Type*} [CommRing R] (k iz : R) (F : State → R) : State → R
  | .A a W => F (.A (a+1) W) + k * ∑ j ∈ range a, F (.A (j+1) (pre (a-1-j)++W)) +
      ∑ j ∈ range W.length, iz^((W.take (j+1)).count true) * F (.B a (j+1))
  | .B a j => k * ((∑ h ∈ range (a+1), F (.A (h+1) (List.replicate (a-h) false))) +
      ∑ l ∈ range j, F (.B a (l+1)))

def extCoeff (k iz : K) (v g : S) : ℕ → State → K
  | 0,s => coeff 0 (terminal v g s)
  | n+1,s => coeff (n+1) (terminal v g s) + step k iz (extCoeff k iz v g n) s

def extSeries (k iz : K) (v g : S) (s : State) : S := mk fun n => extCoeff k iz v g n s

theorem ext_eq (k iz : K) (v g : S) (s : State) : extSeries k iz v g s =
    terminal v g s + X*step (C k) (C iz) (extSeries k iz v g) s := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [extSeries,extCoeff]
  | succ n =>
    simp only [extSeries,coeff_mk,extCoeff,map_add,coeff_succ_X_mul]; congr 1
    cases s <;> simp [step,extSeries,← map_pow, map_sum]

/-- The right-hand active suffix can be evaluated as a finite prefix sum. -/
theorem L_eq_sum (u iz : S) (W : List Bool) :
    L u iz W = ∑ j ∈ range W.length, u^(j+1)*iz^((W.take (j+1)).count true) := by
  induction W with
  | nil => simp [L]
  | cons b W ih =>
    simp only [List.length_cons,sum_range_succ']; cases b <;>
      simp [L,ih,mul_add,mul_sum,List.take_succ_cons,pow_succ] <;> ring_nf

theorem tree_flags (t z : K) {u : S} (hu : u*(1-X*C t*C z)=1) (v g : S) :
    ∃ F : Flags (X*C t*C z) u (C z⁻¹) v g, ∀ a W, F.A a W = extSeries (t*z) z⁻¹ v g (.A a W) := by
  let D := extSeries (t*z) z⁻¹ v g
  let k : S := X*C t*C z
  let base a := g*v^a+k*∑ h ∈ range (a+1), D (.A (h+1) (List.replicate (a-h) false))
  have hk : (X:S)*C (t*z)=k := by simp [k,mul_assoc]
  have hu' : (1-k)*u=1 := by rwa [mul_comm]
  have B (a j) : D (.B a j)=base a*u^j := by
    have recur (j) : D (.B a j) = base a + k*∑ l ∈ range j, D (.B a (l+1)) := by
      have h := ext_eq (t*z) z⁻¹ v g (.B a j)
      change _ = g*v^a + X*(C (t*z)*(_+_)) at h
      dsimp only [base]; rw [← mul_assoc,hk,mul_add,← add_assoc] at h; exact h
    induction j with
    | zero => rw [recur 0]; simp
    | succ j ih =>
      have h := recur (j+1); rw [sum_range_succ,mul_add,← add_assoc,← recur j,ih] at h
      rw [pow_succ]; linear_combination u*h + D (.B a (j+1))*hu'.symm
  refine ⟨{ A := fun a W => D (.A a W), B0 := base, base := fun _ => rfl, node := ?_ }, fun _ _ => rfl⟩
  intro a W
  have he := ext_eq (t*z) z⁻¹ v g (.A a W)
  change _ = v^a + X*(D _ + C (t*z)*_ + ∑ j ∈ range W.length, (C z⁻¹)^((W.take (j+1)).count true)*D (.B a (j+1))) at he
  rw [mul_add,mul_add,← mul_assoc,hk] at he
  have ht : (∑ j ∈ range W.length, (C z⁻¹)^((W.take (j+1)).count true)*D (.B a (j+1))) =
      base a*L u (C z⁻¹) W := by
    rw [L_eq_sum,mul_sum]; apply sum_congr rfl; intro j _; rw [B]; ring
  rw [ht,← add_assoc,← add_assoc,← mul_assoc] at he; exact he

end
end Conjectures.ChernFuLinThreeStatistic.Kernel
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticFlagsLiteral.lean =====
section
/-! # Literal right-maximum flags on the active prefix of an X permutation -/

namespace Conjectures.ChernFuLinThreeStatistic.Growth

open BursteinA218225 Expansion Kernel

def rightBit {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Bool :=
  if h : k< n then decide (∀ j > (⟨k,h⟩ : Fin n), π j < π ⟨k,h⟩) else false

def flags {n : ℕ} (π : Equiv.Perm (Fin n)) (start len : ℕ) : List Bool :=
  List.ofFn fun i : Fin len => rightBit π (start+i.val)

theorem flags_add {n : ℕ} (π : Equiv.Perm (Fin n)) (i a b : ℕ) :
    flags π i (a+b) = flags π i a ++ flags π (i+a) b := by
  simp [flags,List.ofFn_add,Nat.add_assoc]

@[simp] theorem flags_length {n : ℕ} (π : Equiv.Perm (Fin n)) (i len : ℕ) : (flags π i len).length=len := List.length_ofFn

@[simp] theorem flags_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : flags π i 0=[] := rfl

private theorem bit_false {n : ℕ} (π : Equiv.Perm (Fin (n+1))) {i : ℕ} (h : i<(maxGap π).val) :
    rightBit π i=false := by
  have hi : i< n+1 := h.trans (maxGap π).isLt
  have hg : ¬ IsRightMax π (⟨i,hi⟩ : Fin (n+1)) := fun H => by
    have hh := H _ (show (⟨i,hi⟩ : Fin (n+1)) < maxGap π from h); rw [maxGap,Equiv.apply_symm_apply] at hh; exact (Fin.le_last _).not_gt hh
  simp only [rightBit,dif_pos hi,decide_eq_false_iff_not]; exact hg

private theorem bit_true {n : ℕ} (π : Equiv.Perm (Fin (n+1))) : rightBit π (maxGap π).val=true := by
  have hm (j : Fin (n+1)) (h : maxGap π< j) : π j < π (maxGap π) := by
    rw [maxGap,Equiv.apply_symm_apply]; apply lt_of_le_of_ne (Fin.le_last _); exact fun e => h.ne' (π.symm_apply_eq.mpr e.symm).symm
  simp [rightBit,(maxGap π).isLt]; exact hm

theorem flags_before {n : ℕ} (π : Equiv.Perm (Fin (n+1))) {i len : ℕ} (h : i+len≤(maxGap π).val) :
    flags π i len = List.replicate len false := by
  unfold flags; rw [← List.ofFn_const]; congr 1; funext j; exact bit_false π (by omega)

theorem flags_at {n : ℕ} (π : Equiv.Perm (Fin (n+1))) : flags π (maxGap π).val 1=[true] := by
  simp [flags,List.ofFn_succ,bit_true]

private theorem bit_after_insert {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n+1)) {i : ℕ}
    (hg : g.val ≤ i) (hi : i < n) : rightBit (insertMax π g) (i+1)=rightBit π i := by
  let j := (⟨i,hi⟩ : Fin n)
  have hs : (g.succAbove j).val=i+1 := by rw [Fin.succAbove_of_le_castSucc _ _ hg]; rfl
  have hbit : IsRightMax (insertMax π g) (g.succAbove j) ↔ IsRightMax π j := by
    rw [isRightMax_insertMax_old]; exact and_iff_right ((Fin.lt_succAbove_iff_le_castSucc ..).mpr hg)
  have he : g.succAbove j = ⟨i+1,by omega⟩ := Fin.ext hs
  rw [he] at hbit; unfold IsRightMax at hbit
  simp only [rightBit,dif_pos (by omega : i+1< n+1),dif_pos hi]; simp only [j] at hbit; simp only [hbit]

theorem flags_after_insert {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n+1)) {i len : ℕ}
    (hg : g.val ≤ i) (hn : i+len ≤ n) : flags (insertMax π g) (i+1) len = flags π i len := by
  unfold flags; congr 1; funext j; rw [show i+1+j.val=(i+j.val)+1 by omega]; exact bit_after_insert π g (by omega) (by omega)

noncomputable def state {n : ℕ} (π : Equiv.Perm (Fin n)) : State :=
  let a := firstDescent π-1
  let j := kX π-firstDescent π
  if least213Mid π=kX π then .A a (flags π a j) else .B a j

theorem state_A_low {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (hX : InX π) (hA : least213Mid π=kX π)
    (g : Fin (n+2)) (hg : g.val< firstDescent π-1) :
    state (insertMax π g) = .A (g.val+1) (pre ((firstDescent π-1)-1-g.val) ++
      flags π (firstDescent π-1) (kX π-firstDescent π)) := by
  have bounds := invariantsX_bounds π
  have loc : firstDescent π=(maxGap π).val+2 := by rcases max_location hX with ⟨_,h⟩|⟨_,_,_⟩; exact h; omega
  obtain ⟨hd,hb,hk⟩ := updateX_lt_d hX g (by omega)
  simp only [state,hd,hb,hk,ite_true,show g.val+2-1=g.val+1 by omega]
  apply congrArg (State.A _)
  rw [show least213Mid π+1-(g.val+2) = (maxGap π).val-g.val + (1+(kX π-firstDescent π)) by omega]
  rw [flags_after_insert π g (by omega) (by omega),flags_add,flags_before π (by omega),
    show g.val+((maxGap π).val-g.val)=(maxGap π).val by omega,flags_add,flags_at,pre,loc]
  simp [List.append_assoc]

theorem state_A_after {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (hX : InX π) (hA : least213Mid π=kX π)
    (g : Fin (n+2)) (hg : g.val=firstDescent π-1) : state (insertMax π g) =
    .A (g.val+1) (flags π (firstDescent π-1) (kX π-firstDescent π)) := by
  have h := invariantsX_bounds π
  obtain ⟨hd,hb,hk⟩ := updateX_lt_d hX g (by omega)
  simp only [state,hd,hb,hk,ite_true,show g.val+2-1=g.val+1 by omega]
  rw [show least213Mid π+1-(g.val+2)=kX π-firstDescent π by omega,flags_after_insert π g (by omega) (by omega),hg]

theorem state_B_low {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (hX : InX π) (hB : least213Mid π≠kX π)
    (g : Fin (n+2)) (hg : g.val< firstDescent π) : state (insertMax π g) =
    .A (g.val+1) (List.replicate (firstDescent π-1-g.val) false) := by
  have h := invariantsX_bounds π
  obtain ⟨hm,hk',hloc⟩ := (max_location hX).resolve_left (fun e => hB e.1)
  obtain ⟨hd,hb,hk⟩ := updateX_lt_d hX g hg
  simp only [state,hd,hb,hk,ite_true,show g.val+2-1=g.val+1 by omega]
  rw [show least213Mid π+1-(g.val+2)=firstDescent π-1-g.val by omega,
    flags_after_insert π g (by omega) (by omega),flags_before π (by omega)]

theorem state_high {n : ℕ} (π : Equiv.Perm (Fin n)) (hX : InX π) (g : Fin (n+1))
    (hlo : firstDescent π≤ g.val) (hhi : g.val< kX π) : state (insertMax π g) =
    .B (firstDescent π-1) (g.val+1-firstDescent π) := by
  obtain ⟨hd,hb,hk⟩ := updateX_ge_d hX g hlo hhi
  simp [state,hd,hb,hk,show firstDescent π≠g.val+1 by omega]

def prefCount {n : ℕ} (π : Equiv.Perm (Fin n)) (g : ℕ) := (flags π 0 g).count true

private theorem cnt {n : ℕ} (π : Equiv.Perm (Fin n)) (s l : ℕ) :
    (flags π s l).count true = ∑ i : Fin l, if rightBit π (s+i.val) then 1 else 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [flags_add π s l 1,List.count_append,ih,Fin.sum_univ_castSucc]; congr 1
    first | rfl | simp [flags, List.ofFn_succ, List.count_singleton] |
      (cases rightBit π (s+l) <;> simp [flags])

theorem count_all {n : ℕ} (π : Equiv.Perm (Fin n)) : (flags π 0 n).count true = rma π := by
  rw [cnt]; unfold rma; apply Finset.sum_congr rfl; intro i _; simp [rightBit,i.isLt]

theorem flags_take {n : ℕ} (π : Equiv.Perm (Fin n)) (s l j : ℕ) (hj : j≤ l) :
    (flags π s l).take j=flags π s j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj; rw [flags_add]; simp

theorem rma_update {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n+1)) :
    rma (insertMax π g) + prefCount π g.val = rma π + 1 := by
  let μ := insertMax π g
  have new0 := flags_before μ (i:=0) (len:=g.val) (by simp [μ,maxGap_insertMax])
  have one := flags_at μ; rw [maxGap_insertMax] at one
  have remain := flags_after_insert π g (i:=g.val) (len:=n-g.val) le_rfl (by omega)
  have e (j : ℕ) (hj : j≤ n) : flags π 0 n=flags π 0 j++flags π j (n-j) := by
    simpa only [Nat.zero_add] using (show flags π 0 n=flags π 0 j++flags π (0+j) (n-j) from
      (congrArg (flags π 0) (show n=j+(n-j) by omega)).trans (flags_add ..))
  have H := flags_add μ 0 g.val (1+(n-g.val))
  rw [show g.val+(1+(n-g.val))=n+1 by omega,Nat.zero_add,flags_add μ g.val 1 (n-g.val),new0,one,remain] at H
  rw [← count_all,← count_all,show flags (insertMax π g) 0 (n+1)=_ from H,e g.val (by omega)]
  simp [prefCount,List.count_replicate]; omega

theorem high_loss {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (hx : InX π) (hA : least213Mid π=kX π)
    {g : Fin (n+2)} (hg : firstDescent π-1≤ g.val) (hk : g.val< kX π) :
    prefCount π g.val = 1 + ((flags π (firstDescent π-1) (kX π-firstDescent π)).take
      (g.val-(firstDescent π-1))).count true := by
  have bounds := invariantsX_bounds π
  have loc : firstDescent π=(maxGap π).val+2 := by rcases max_location hx with ⟨_,h⟩|⟨_,_,_⟩; exact h; omega
  let l := g.val-(firstDescent π-1)
  have hl : l≤ kX π-firstDescent π := by dsimp [l]; omega
  rw [flags_take _ _ _ _ hl]; unfold prefCount
  rw [show g.val=(maxGap π).val+(1+l) by dsimp [l]; omega,flags_add,flags_before π (by omega),Nat.zero_add,
      flags_add,flags_at,List.count_append,List.count_append]
  simp [l,loc,List.count_replicate]

end Conjectures.ChernFuLinThreeStatistic.Growth
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticEdgeWeights.lean =====
section
/-! # Weights for all legal child gaps of the flag-word tree -/

namespace Conjectures.ChernFuLinThreeStatistic.Growth

open BursteinA218225 Kernel Finset

theorem wt_inverse {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (g : Fin (n+2))
    (hg : g.val≤(maxGap π).val) : wt (insertMax π g) = wt π * (T*Z) := by
  simp [wt,ides_inverse_edge π hg,rma_inverse_edge π hg,pow_add]; ring

private theorem wt_after {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (g : Fin (n+2)) (hX : InX π)
    (hA : least213Mid π=kX π) (hg : firstDescent π-1≤ g.val) (hk : g.val< kX π) :
    wt (insertMax π g) = wt π * (Z⁻¹)^(((flags π (firstDescent π-1) (kX π-firstDescent π)).take
      (g.val-(firstDescent π-1))).count true) := by
  have loc : firstDescent π=(maxGap π).val+2 := by rcases max_location hX with ⟨_,h⟩|⟨_,_,_⟩; exact h; omega
  have hd := ides_insertMax π g
  have hn : ¬ g< g.succAbove (maxGap π) := by rw [Fin.lt_succAbove_iff_le_castSucc]; change ¬g.val≤(maxGap π).val; omega
  simp only [if_neg hn,Nat.add_zero] at hd
  have hr := rma_update π g; rw [high_loss π hX hA hg hk] at hr
  let loss := ((flags π (firstDescent π-1) (kX π-firstDescent π)).take (g.val-(firstDescent π-1))).count true
  have hh : rma (insertMax π g)+loss=rma π := by dsimp [loss]; omega
  have hp := congrArg (fun l : ℕ => Z^l) hh; simp only [pow_add] at hp
  unfold wt; rw [hd,inv_pow,← hp]; change _ = _ * (Z^loss)⁻¹
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ Z_ne),mul_one]

noncomputable def childSum {n : ℕ} (π : Equiv.Perm (Fin n)) {R : Type*} [CommRing R]
    (φ : WeightField →+* R) (F : State → R) : R := by
  classical
  exact ∑ g : Fin (n+1), if LegalGapX π g then φ (wt (insertMax π g))*F (state (insertMax π g)) else 0

private theorem gap_sum {n k : ℕ} (hk : k≤ n+1) {R : Type*} [CommRing R] (f : Fin (n+1) → R) :
    (∑ g : Fin (n+1), if g.val< k then f g else 0) =
    ∑ i ∈ range k, (if h : i< n+1 then f ⟨i,h⟩ else 0) := by
  let F (i : ℕ) := if h : i< n+1 then f ⟨i,h⟩ else 0
  change _ = ∑ i ∈ range k, F i
  have eq (g : Fin (n+1)) : f g=F g.val := by simp only [F,dif_pos g.isLt]
  simp_rw [eq]; rw [Fin.sum_univ_eq_sum_range (fun i => if i< k then F i else 0),←sum_filter]
  congr 1; ext i; simp; omega

/-- A weighted sum over genuine children is exactly one step of the abstract
flag-word tree. The coefficient hom permits both scalar and series weights. -/
theorem childSum_eq {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (hx : InX π)
    {R : Type*} [CommRing R] (φ : WeightField →+* R) (F : State → R) :
    childSum π φ F = φ (wt π)*step (φ (T*Z)) (φ Z⁻¹) F (state π) := by
  classical
  let d := firstDescent π; let k := kX π; let a := d-1; let j := k-d; let W := flags π a j
  have ⟨hd,hdb,hbk,hkn⟩ := invariantsX_bounds π
  have had : d=a+1 := by dsimp [a,d]; omega
  have hkd : k=d+j := by dsimp [j,k,d]; omega
  let term (i : ℕ) := if h : i< n+2 then φ (wt (insertMax π ⟨i,h⟩))*F (state (insertMax π ⟨i,h⟩)) else 0
  have tm (g : Fin (n+2)) : term g.val=φ (wt (insertMax π g))*F (state (insertMax π g)) := by
    simp only [term,dif_pos g.isLt]
  have sumEq : childSum π φ F = ∑ i ∈ range k, term i := by
    unfold childSum; simp_rw [legalGapX_iff_lt_kX hx]; exact gap_sum hkn _
  rw [sumEq,hkd,sum_range_add]
  rcases max_location hx with ⟨hA,hmax⟩ | ⟨hB,hlt,hmax⟩
  · have sA : state π=.A a W := by simp [state,hA,a,j,d,k,W]
    have loc : (maxGap π).val+1=a := by dsimp [a,d]; omega
    have he (i) (hi : i< a) : term i = φ (wt π)*φ (T*Z)*F (.A (i+1) (pre (a-1-i)++W)) := by
      let g : Fin (n+2) := ⟨i,by omega⟩
      rw [tm g,wt_inverse π g (by change i≤_; omega),state_A_low π hx hA g hi,map_mul]
    have hm : term a=φ (wt π)*F (.A (a+1) W) := by
      let g : Fin (n+2) := ⟨a,by dsimp [k] at hkd; omega⟩
      rw [tm g,wt_after π g hx hA le_rfl (by change a < k; omega),state_A_after π hx hA g rfl]
      simp [g,a,W,j,k,d]
    have hh (i) (hi : i< j) : term (d+i)=φ (wt π)*((φ Z⁻¹)^((W.take (i+1)).count true))*F (.B a (i+1)) := by
      let g : Fin (n+2) := ⟨d+i,by dsimp [k] at hkd; omega⟩
      have hge : d≤ g.val := by dsimp [g]; omega
      have hke : g.val< k := by dsimp [g]; omega
      rw [tm g,wt_after π g hx hA (by change a≤_; omega) hke,state_high π hx g hge hke,map_mul,map_pow]
      change _ * _^((W.take (g.val-a)).count true) * F (.B a (g.val+1-d)) = _
      rw [show g.val-a=i+1 by dsimp [g]; omega,show g.val+1-d=i+1 by dsimp [g]; omega]
    rw [sA,step,show W.length=j from flags_length ..]
    conv_lhs => lhs; rw [had,sum_range_succ,hm]
    rw [sum_congr rfl (fun i hi => he i (mem_range.mp hi)),sum_congr rfl (fun i hi => hh i (mem_range.mp hi))]
    simp only [mul_add,mul_sum,← mul_assoc]; ring
  · have ne : least213Mid π≠kX π := by omega
    have sB : state π=.B a j := by simp [state,ne,a,j,k,d]
    have he (i) (hi : i< d) : term i=φ (wt π)*φ (T*Z)*F (.A (i+1) (List.replicate (a-i) false)) := by
      let g : Fin (n+2) := ⟨i,by dsimp [k] at hkd; omega⟩
      rw [tm g,wt_inverse π g (by change i≤_; dsimp [k] at hkd; omega),map_mul,state_B_low π hx ne g hi]
    have hh (i) (hi : i< j) : term (d+i)=φ (wt π)*φ (T*Z)*F (.B a (i+1)) := by
      let g : Fin (n+2) := ⟨d+i,by dsimp [k] at hkd; omega⟩
      have hge : d≤ g.val := by dsimp [g]; omega
      have hke : g.val< k := by dsimp [g]; omega
      rw [tm g,wt_inverse π g (by change d+i≤_; dsimp [k] at hkd; omega),map_mul,state_high π hx g hge hke]
      change _ * F (.B a (g.val+1-d)) = _; rw [show g.val+1-d=i+1 by dsimp [g]; omega]
    rw [sum_congr rfl (fun i hi => he i (mem_range.mp hi)),sum_congr rfl (fun i hi => hh i (mem_range.mp hi)),sB,step,← had]
    simp only [mul_add,mul_sum,←mul_assoc]

end Conjectures.ChernFuLinThreeStatistic.Growth
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticMass.lean =====
section
/-! # Length-graded mass and the extension-series telescoping identity

Terminal weights may themselves have positive-degree terms. At coefficient
`d`, only levels `0,...,d` and coefficients at complementary degrees occur.
-/

namespace Conjectures.ChernFuLinThreeStatistic.Mass

open PowerSeries Finset
noncomputable section
variable {K : Type*} [Field K]
local notation "S" => PowerSeries K

def integrate (lev : ℕ → S) : S := mk fun n => ∑ i ∈ range (n+1), coeff (n-i) (lev i)

theorem add (F G : ℕ → S) : integrate (fun i => F i+G i)=integrate F+integrate G := by
  ext; simp [integrate,sum_add_distrib]

theorem sub (F G : ℕ → S) : integrate (fun i => F i-G i)=integrate F-integrate G := by
  ext; simp [integrate,sum_sub_distrib]

theorem scale (c : S) (F : ℕ → S) : integrate (fun i => c*F i)=c*integrate F := by
  apply PowerSeries.ext; intro n
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i c*coeff j (integrate F))]
  simp only [integrate,coeff_mk,mul_sum]
  have triangle (f : ℕ → ℕ → K) : (∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), f i j) =
      ∑ j ∈ range (n+1), ∑ i ∈ range (n-j+1), f i j := by
    have h (g : ℕ → ℕ → K) (i : ℕ) (hi : i< n+1) :
        (∑ j ∈ range (n-i+1), g i j) = ∑ j ∈ range (n+1), if i+j≤ n then g i j else 0 := by
      rw [←sum_filter]; congr 1; ext j; simp; omega
    calc
      _ = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), if i+j≤ n then f i j else 0 :=
        sum_congr rfl fun i hi => h f i (mem_range.mp hi)
      _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro j hj; rw [h (fun j i => f i j) j (mem_range.mp hj)]; simp [Nat.add_comm]
  calc
    _ = ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), coeff j c * coeff (n-j-i) (F i) := by
      apply sum_congr rfl; intro i _; rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l => coeff j c * coeff l (F i))];
      apply sum_congr rfl; intro j _; rw [Nat.sub_sub, Nat.add_comm i j,← Nat.sub_sub]
    _ = _ := triangle _

theorem shift (F : ℕ → S) : integrate F = F 0 + X*integrate (fun i => F (i+1)) := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [integrate]
  | succ n =>
    rw [map_add,coeff_succ_X_mul]; simp only [integrate,coeff_mk]
    rw [sum_range_succ']; simp only [Nat.sub_zero,Nat.add_sub_add_right]; rw [add_comm]

theorem congr (F G : ℕ → S) (h : ∀ i, F i=G i) : integrate F=integrate G := congrArg integrate (funext h)

/-- If summing the child over a whole level gives the next level, the
backward extension recurrence evaluates the ordinary weighted terminal sum. -/
theorem telescope (E T C : ℕ → S) (h₁ : ∀ n, E (n+1)=C n)
    (h₂ : ∀ n, E n=T n+X*C n) : integrate T=E 0 := by
  have h := shift E
  have h' : integrate E=integrate T+X*integrate C := by
    rw [congr E _ h₂,add,scale]
  rw [congr _ _ h₁,h'] at h; exact add_right_cancel h

end
end Conjectures.ChernFuLinThreeStatistic.Mass
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticLiteralMoment.lean =====
section
/-! # Identification of the moment with the weighted literal X class -/

namespace Conjectures.ChernFuLinThreeStatistic.Growth

open PowerSeries BursteinA218225 Kernel Expansion Finset
noncomputable section
open Classical
local notation "S" => PowerSeries WeightField

def level {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Equiv.Perm (Fin n) → R) : R :=
  ∑ π : Equiv.Perm (Fin n), if InX π then f π else 0

theorem level_next {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Equiv.Perm (Fin (n+1)) → R) :
    level (n+1) f = level n (fun π => ∑ g : Fin (n+1), if LegalGapX π g then f (insertMax π g) else 0) := by
  unfold level; rw [← (insertMaxEquiv n).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl; intro π _; by_cases hπ : InX π
  · rw [if_pos hπ]; rfl
  · rw [if_neg hπ]; apply sum_eq_zero; intro g _
    change (if InX (insertMax π g) then _ else 0) = 0
    apply if_neg; intro h; apply hπ; simpa only [deleteMax_insertMax] using inX_deleteMax h

theorem level_congr {R : Type*} [AddCommMonoid R] {n : ℕ} (f g : Equiv.Perm (Fin n) → R)
    (h : ∀ π, InX π → f π=g π) : level n f=level n g := by
  unfold level; apply sum_congr rfl; intro i _; by_cases hi : InX i; simp [hi,h i hi]; simp [hi]

theorem level_add {R : Type*} [AddCommMonoid R] {n : ℕ} (f g : Equiv.Perm (Fin n) → R) :
    level n (fun π => f π+g π)=level n f+level n g := by
  unfold level; rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; split_ifs <;> simp

theorem level_scale {R : Type*} [CommRing R] {n : ℕ} (c : R) (f : Equiv.Perm (Fin n) → R) :
    level n (fun π => c*f π)=c*level n f := by
  unfold level; rw [mul_sum]; apply sum_congr rfl; intro i _; split_ifs <;> simp

/-- The literal series start at length one; the root has no genuine maximum. -/
def positive (V : ∀ {n}, Equiv.Perm (Fin n) → S) : S :=
  X*Mass.integrate (fun n => level (n+1) fun π => C (wt π)*V π)

theorem state_one (π : Equiv.Perm (Fin 1)) : state π=.A 1 [] := by
  have hx : InX π := (inClass_iff π false).2 (by
    rintro k τ hb ⟨f,hf,_⟩; obtain ⟨p,q,_,hpq,_,_⟩ := basis_internal_min hb; exact (hf hpq).ne (Subsingleton.elim ..))
  let σ := deleteMax π; let g := maxGap π
  have hb := invariantsX_bounds σ
  have hg : g.val=0 := Fin.eq_zero g ▸ rfl
  obtain ⟨hd,hm,hk⟩ := updateX_lt_d (inX_deleteMax hx) g (by change g.val < firstDescent σ; omega)
  have he : insertMax σ g=π := insertMax_deleteMax π
  change firstDescent (insertMax σ g)=_ at hd; change least213Mid (insertMax σ g)=_ at hm; change kX (insertMax σ g)=_ at hk
  rw [he] at hd hm hk; have hm' : least213Mid σ=1 := by omega
  change _=least213Mid σ+1 at hm hk
  simp [state,hd,hm,hk,hm',flags]

theorem literal_total (v g : S) :
    positive (fun π => terminal v g (state π)) =
      C Z*(extSeries (T*Z) Z⁻¹ v g (.A 0 [])-1) := by
  let D := extSeries (T*Z) Z⁻¹ v g
  let E (n : ℕ) := level (n+1) (fun π => C (wt π)*D (state π))
  let N (n : ℕ) := level (n+1) (fun π => C (wt π)*terminal v g (state π))
  let H (n : ℕ) := level (n+1) (fun π => childSum π (C : WeightField →+* S) D)
  have h₁ (n) : E (n+1)=H n := level_next ..
  have h₂ (n) : E n=N n + X*H n := by
    dsimp only [E,N,H]; rw [←level_scale,←level_add]; apply level_congr; intro π hx
    rw [childSum_eq π hx]; have he := ext_eq (T*Z) Z⁻¹ v g (state π)
    change D (state π)=_ at he; rw [he]; dsimp only [D]; ring
  have h := Mass.telescope E N H h₁ h₂
  change X*Mass.integrate N = _; rw [h]; dsimp [E,level]; rw [Fintype.sum_unique]
  let π := (default : Equiv.Perm (Fin 1))
  have hx : InX π := (inClass_iff π false).2 (by rintro k τ hb ⟨f,hf,_⟩; obtain ⟨p,q,_,hpq,_,_⟩ := basis_internal_min hb; exact (hf hpq).ne (Subsingleton.elim ..))
  change X*(if InX π then C (wt π)*D (state π) else 0)=_
  rw [if_pos hx,state_one]
  have hw : wt π=Z := by simp [wt,rma,ides]
  rw [hw]; have he := ext_eq (T*Z) Z⁻¹ v g (.A 0 [])
  simp only [step,terminal,pow_zero,range_zero,sum_empty,mul_zero,add_zero,List.length_nil] at he
  change D (.A 0 []) = 1+X*D (.A 1 []) at he
  change _=C Z*(D (.A 0 [])-1); rw [he]; ring

def momentDegree {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := match state π with
  | .A a _ => a
  | .B a _ => a+1

theorem actual_moment {u : S} (hu : u*(1-X*C T*C Z)=1) (hz' : Z+1≠0) :
    positive (fun π => u^momentDegree π) = positive (fun _ => 1) + C T*(positive (fun _ => 1))^2 := by
  obtain ⟨A,hA⟩ := tree_flags T Z hu 1 1; obtain ⟨M,hM⟩ := tree_flags T Z hu u u
  have h := moment_of_flags T_ne Z_ne hz' hu A M
  rw [hA,hM,←literal_total,←literal_total] at h
  have e : (fun {n} (π : Equiv.Perm (Fin n)) => terminal (1:S) 1 (state π)) =
      (fun {n} (_ : Equiv.Perm (Fin n)) => (1:S)) := by funext n π; cases state π <;> simp [terminal]
  have f : (fun {n} (π : Equiv.Perm (Fin n)) => terminal u u (state π)) =
      (fun {n} (π : Equiv.Perm (Fin n)) => u^momentDegree π) := by
    funext n π; unfold momentDegree; cases state π <;> simp [terminal,pow_succ']
  have he := congrArg (@positive) e
  have hf := congrArg (@positive) f
  rw [hf,he] at h
  exact h

end
end Conjectures.ChernFuLinThreeStatistic.Growth
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticCutMass.lean =====
section
/-! # A level-by-level accounting of high-tail cuts

For a fixed nonempty word, `countMass` is the sum of its admissible cut
weights. A new non-inverse edge resets it to the ordinary weight. An inverse
edge propagates all old cuts, optionally adding one cut starting at this edge.
-/

namespace Conjectures.ChernFuLinThreeStatistic.Growth

open BursteinA218225 Expansion Kernel Finset
noncomputable section
open Classical

/-- Index by `(low length, high length minus one)`, excluding empty high blocks by type. -/
def countMass {n : ℕ} (π : Equiv.Perm (Fin (n+1))) : WeightField :=
  ∑ q : Split n,
    let a := q.val.1; let b := q.val.2
    let h : a+(b+1)=n+1 := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp q.property; dsimp [a,b]; omega
    let ν := (finCongr h.symm).permCongr π
    if TailOK false a (b+1) ν then tailWeight a (b+1) ν else 0

private def cutTerm {n} (π : Equiv.Perm (Fin (n+1))) (q : Split n) : WeightField :=
  let a := q.val.1; let b := q.val.2
  let h : a+(b+1)=n+1 := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp q.property; dsimp [a,b]; omega
  let ν := (finCongr h.symm).permCongr π
  if TailOK false a (b+1) ν then tailWeight a (b+1) ν else 0

private theorem cutTerm_mk (a b : ℕ) (π : Equiv.Perm (Fin (a+(b+1)))) :
    cutTerm π (⟨(a,b),Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩ : Split (a+b)) =
      if TailOK false a (b+1) π then tailWeight a (b+1) π else 0 := by rfl

private def splitNext (n : ℕ) : Option (Split n) ≃ Split (n+1) where
  toFun
    | none => ⟨(n+1,0),by simp⟩
    | some q => ⟨(q.val.1,q.val.2+1),Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp q.property; omega)⟩
  invFun q := if h : q.val.2=0 then none else
    some ⟨(q.val.1,q.val.2-1),Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp q.property; omega)⟩
  left_inv x := by cases x with
    | none => rfl
    | some q => simp
  right_inv q := by
    rcases q with ⟨⟨a,b⟩,he⟩; have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp he; cases b <;> simp_all

theorem countMass_insert {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (hx : InX π) (g : Fin (n+2)) :
    countMass (insertMax π g) =
      (if g.val< least213Mid π then T^ides π*Z^rma (insertMax π g) else 0) +
      (if g.val≤(maxGap π).val then countMass π*(T*Z) else 0) := by
  change (∑ q : Split (n+1), cutTerm (insertMax π g) q) = _
  rw [← (splitNext n).sum_comp,Fintype.sum_option]
  have head : cutTerm (insertMax π g) ((splitNext n) none) = _ := cutTerm_mk (n+1) 0 _
  rw [head,first_cut,tailWeight_one]; simp only [hx,true_and]; congr 1
  have step (q : Split n) : cutTerm (insertMax π g) ((splitNext n) (some q)) =
      if g.val≤(maxGap π).val then cutTerm π q*(T*Z) else 0 := by
    rcases q with ⟨⟨a,b⟩,he⟩; have hh : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp he; subst n
    change (if TailOK false a (b+2) (insertMax π g) then tailWeight a (b+2) (insertMax π g) else 0) =
      if g.val≤(maxGap π).val then (if TailOK false a (b+1) π then tailWeight a (b+1) π else 0)*(T*Z) else 0
    rw [next_cut]; split_ifs with h h' h'' <;>
      first | exact tailWeight_next _ _ (by tauto) | simp_all
  simp_rw [step]; by_cases hi : g.val≤(maxGap π).val
  · simp only [if_pos hi,←sum_mul]; rfl
  · simp [hi]

theorem countMass_not_mem {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (h : ¬ InX π) : countMass π=0 := by
  change (∑ q,cutTerm π q)=0; apply sum_eq_zero; rintro ⟨⟨a,b⟩,he⟩ _
  have hh : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp he; subst n
  change (if TailOK false a (b+1) π then _ else 0)=0; exact if_neg (fun hx => h (X_of_tail (a:=a) (b:=b) π hx))

theorem countMass_level (n : ℕ) : level (n+1) countMass = nonemptyHigh false (n+1) := by
  unfold level nonemptyHigh
  have e (π : Equiv.Perm (Fin (n+1))) : (if InX π then countMass π else 0)=countMass π := by
    by_cases h : InX π <;> simp [h,countMass_not_mem]
  simp_rw [e]; change (∑ π : Equiv.Perm (Fin (n+1)), ∑ q : Split n, cutTerm π q)=_
  rw [sum_comm,← (splitNext n).sum_comp,Fintype.sum_option]
  change _ = (if (0:ℕ)=0 then 0 else _) + _; rw [if_pos rfl,zero_add]
  apply sum_congr rfl; rintro ⟨⟨a,b⟩,he⟩ _; have hh : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp he; subst n
  change (∑ π : Equiv.Perm (Fin (a+(b+1))),cutTerm π ⟨(a,b),_⟩) = if b+1=0 then _ else tailSum false a (b+1)
  change (∑ π : Equiv.Perm (Fin (a+(b+1))),if TailOK false a (b+1) π then tailWeight a (b+1) π else 0) = _
  simp only [Nat.succ_ne_zero,ite_false,←sum_filter]; unfold tailSum
  exact Finset.sum_subtype _ (by simp) _

end
end Conjectures.ChernFuLinThreeStatistic.Growth
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticExcess.lean =====
section
/-! # Summing the excess cuts by telescoping

Subtract the ordinary weight of each word from its cut mass. Excess can only
propagate along inverse-descent edges. Outside A it is zero. Multiplication
by `u^degree` sums all inverse-only continuations, and the difference to the
next level is the contribution of the newly marked edges.
-/

namespace Conjectures.ChernFuLinThreeStatistic.Growth

open BursteinA218225 Expansion Kernel PowerSeries Finset
noncomputable section
open Classical
local notation "S" => PowerSeries WeightField

def excess {n : ℕ} (π : Equiv.Perm (Fin (n+1))) := countMass π-wt π

private theorem excess_after {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (hx : InX π) (g : Fin (n+2))
    (hl : LegalGapX π g) (hh : (maxGap π).val< g.val) : excess (insertMax π g)=0 := by
  have hni : ¬ g< g.succAbove (maxGap π) := by rw [Fin.lt_succAbove_iff_le_castSucc]; exact hh.not_ge
  simp [excess,countMass_insert π hx,noninverse_edge_eligible hx hl hh,hh.not_ge,wt,ides_insertMax,hni]

private theorem excess_inverse {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (hx : InX π) (g : Fin (n+2))
    (hi : g.val≤(maxGap π).val) : excess (insertMax π g)=excess π*(T*Z) +
      if g.val< least213Mid π then wt π*Z else 0 := by
  unfold excess; rw [countMass_insert π hx,if_pos hi,wt_inverse π g hi,rma_inverse_edge π hi]
  split_ifs <;> simp [wt,pow_add] <;> ring

theorem excess_B {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (hx : InX π) (hB : least213Mid π ≠ kX π) : excess π=0 := by
  induction n with
  | zero => have he := state_one π; simp [state,hB] at he
  | succ n ih =>
    let σ := deleteMax π; let g := maxGap π
    have he : insertMax σ g=π := insertMax_deleteMax π
    have hs : InX σ := inX_deleteMax hx
    have hl : LegalGapX σ g := by change InX (insertMax σ g); rwa [he]
    rw [← he]; by_cases hi : g.val≤(maxGap σ).val
    · have hne : ¬ g.val< least213Mid σ := by
        intro h; obtain ⟨_,hb,_⟩ := eligible_inverse_child hs h hi; rw [he] at hb; exact hB hb
      have hσ : least213Mid σ ≠ kX σ := fun e => hne (e ▸ (legalGapX_iff_lt_kX hs g).mp hl)
      simp [excess_inverse σ hs g hi,hne,ih σ hs hσ]
    · exact excess_after σ hs g hl (by omega)

theorem excess_one (π : Equiv.Perm (Fin 1)) : excess π=0 := by
  let A := deleteMax π; let g := maxGap π
  have he : insertMax A g=π := insertMax_deleteMax π
  have hA : InX A := (Subsingleton.elim (1 : Equiv.Perm (Fin 0)) A) ▸ inX_empty
  have hf : TailOK false 0 1 π := by rw [←he,first_cut]; refine ⟨hA,?_⟩; have := invariantsX_bounds A; have := g.isLt; omega
  have hR : rma π=1 := by simp [rma]
  have hi : ides π=0 := by simp [ides]
  have hw : tailWeight 0 1 π=wt π := by simp [tailWeight,wt,hi,internal]
  unfold excess countMass
  let p : Split 0 := ⟨(0,0),by simp⟩
  rw [sum_eq_single p]; rotate_left
  · intro q _ hn; have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp q.property; exact (hn (Subtype.ext (Prod.ext (by change _=0; omega) (by change _=0; omega)))).elim
  · exact fun h => (h (mem_univ _)).elim
  change (if TailOK false 0 1 π then tailWeight 0 1 π else 0)-wt π=0
  rw [if_pos hf,hw,sub_self]

private theorem geo {u k : S} (hu : u*(1-k)=1) (a : ℕ) : k*(∑ i ∈ range a, u^(i+1))=u^a-1 := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ,mul_add,ih,pow_succ]; linear_combination -(u^a)*hu

theorem excess_step {n : ℕ} {u : S} (hu : u*(1-X*C T*C Z)=1)
    (π : Equiv.Perm (Fin (n+1))) (hx : InX π) :
    X * (∑ g : Fin (n+2), if LegalGapX π g then C (excess (insertMax π g))*u^momentDegree (insertMax π g) else 0) =
      C (excess π)*(u^momentDegree π-1) + C (wt π)*C T⁻¹*(u^momentDegree π-1) := by
  let d := firstDescent π; let a := d-1; let k := X*C T*C Z
  let k0 := kX π; let f (g : Fin (n+2)) := C (excess (insertMax π g))*u^momentDegree (insertMax π g)
  have hb := invariantsX_bounds π
  have hd : d=a+1 := by dsimp [a,d]; omega
  have eqZ : C T⁻¹*k = X*C Z := by
    calc
      _ = X*C Z*(C (T⁻¹)*C T) := by dsimp [k]; ring
      _ = _ := by rw [←map_mul,inv_mul_cancel₀ T_ne,map_one,mul_one]
  have eligible (g : Fin (n+2)) (he : g.val< least213Mid π) (hi : g.val≤(maxGap π).val) :
      f g = (C (excess π)*C (T*Z)+C (wt π*Z))*u^(g.val+1) := by
    obtain ⟨_,hm,hd'⟩ := eligible_inverse_child hx he hi
    simp [f,momentDegree,state,hm,hd',excess_inverse π hx g hi,he,show g.val+2-1=g.val+1 by omega]
  let e := momentDegree π
  have cnt (g : Fin (n+2)) : (if LegalGapX π g then f g else 0) =
      if g.val< e then (C (excess π)*C (T*Z)+C (wt π*Z))*u^(g.val+1) else 0 := by
    rcases max_location hx with ⟨hA,hm⟩|⟨hB,hm,hm'⟩
    · have heq : e=a := by simp [e,momentDegree,state,hA,a,d]
      by_cases hg : g.val< e
      · have hi : g.val≤(maxGap π).val := by dsimp [a,d] at heq; omega
        have he : g.val< least213Mid π := by dsimp [a,d] at heq; omega
        rw [if_pos ((legalGapX_iff_lt_kX hx g).mpr (by omega)),if_pos hg,eligible g he hi]
      · rw [if_neg hg]; split_ifs with hl; · simp [f,excess_after π hx g hl (by dsimp [a,d] at heq; omega)]
        rfl
    · have hn : least213Mid π ≠ kX π := by omega
      have heq : e=d := by simp [e,momentDegree,state,hn,←hd,a,d]
      have hz := excess_B π hx hn
      by_cases hg : g.val< e
      · have hi : g.val≤(maxGap π).val := by dsimp [d] at heq; omega
        have he : g.val< least213Mid π := by dsimp [d] at heq; omega
        rw [if_pos ((legalGapX_iff_lt_kX hx g).mpr (by omega)),if_pos hg,eligible g he hi]
      · rw [if_neg hg]; split_ifs with hl
        · have hgk := (legalGapX_iff_lt_kX hx g).mp hl
          simp [f,excess_inverse π hx g (by omega),show ¬g.val< least213Mid π by dsimp [d] at heq; omega,hz]
        · rfl
  have heN : e≤ n+2 := by unfold e momentDegree state; split_ifs <;> simp <;> omega
  let c : S := C (excess π)*C (T*Z)+C (wt π*Z)
  change X*(∑ g, if LegalGapX π g then f g else 0)=_
  simp_rw [cnt]; rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i< e then c*u^(i+1) else 0),← sum_filter]
  have filt : (range (n+2)).filter (·< e)=range e := by ext i; simp; omega
  rw [filt,← mul_sum]; change X*(c*_) = C (excess π)*(u^e-1)+C (wt π)*C T⁻¹*(u^e-1)
  rw [← geo (k:=k) hu e]; dsimp [c]; simp only [map_mul]; dsimp [k] at eqZ ⊢
  linear_combination -(C (wt π))*(∑ i ∈ range e, u^(i+1))*eqZ

end
end Conjectures.ChernFuLinThreeStatistic.Growth
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticZTail.lean =====
section
/-! # Z tails: the high block followed by the low block -/

namespace Conjectures.ChernFuLinThreeStatistic.Expansion

open Crossing Finset

def highPos {a b : ℕ} (i : Fin b) : Fin (a+b) := ⟨i.val,by omega⟩
def lowPos {a b : ℕ} (i : Fin a) : Fin (a+b) := ⟨b+i.val,by omega⟩

def skew {a b : ℕ} (A : Equiv.Perm (Fin a)) (B : Equiv.Perm (Fin b)) : Equiv.Perm (Fin (a+b)) :=
  (finCongr (Nat.add_comm a b)).trans (finSumFinEquiv.symm.trans
    ((Equiv.sumCongr B A).trans ((Equiv.sumComm _ _).trans finSumFinEquiv)))

@[simp] theorem skew_high {a b : ℕ} (A : Equiv.Perm (Fin a)) (B : Equiv.Perm (Fin b)) (i : Fin b) :
    skew A B (highPos i)=(B i).natAdd a := by
  have h : (finCongr (Nat.add_comm a b)) (highPos i)=i.castAdd a := rfl
  simp [skew,h]

@[simp] theorem skew_low {a b : ℕ} (A : Equiv.Perm (Fin a)) (B : Equiv.Perm (Fin b)) (i : Fin a) :
    skew A B (lowPos i)=(A i).castAdd b := by
  have h : (finCongr (Nat.add_comm a b)) (lowPos i)=i.natAdd b := rfl
  simp [skew,h]

private theorem allPos {a b : ℕ} (i : Fin (a+b)) : (∃ j : Fin b, highPos j=i) ∨ ∃ j : Fin a, lowPos j=i := by
  by_cases h : i.val< b
  · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
  · exact Or.inr ⟨⟨i.val-b,by omega⟩,Fin.ext (by change b+(i.val-b)=i.val; omega)⟩

theorem tailOK_skew {a b : ℕ} (A : Equiv.Perm (Fin a)) (B : Equiv.Perm (Fin b)) :
    TailOK true a b (skew A B) ↔ inClass true A ∧ inClass true B := by
  let lowC : Copy A (skew A B) := ⟨lowPos,fun i j h => (by change b+i.val < b+j.val; omega),
    fun i j => by simp only [skew_low]; exact (Fin.strictMono_castAdd _).lt_iff_lt⟩
  let highC : Copy B (skew A B) := ⟨highPos,fun _ _ h => h,by simp⟩
  have lo (i : Fin (a+b)) : (skew A B i).val< a ↔ ∃ j, True ∧ lowC.f j=i := by
    constructor
    · intro h; rcases allPos i with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · simp [Fin.val_natAdd] at h
      · exact ⟨j,trivial,rfl⟩
    · rintro ⟨j,_,rfl⟩; change (skew A B (lowPos j)).val< a; rw [skew_low]; exact (A j).isLt
  have hi (i : Fin (a+b)) : a≤(skew A B i).val ↔ ∃ j, True ∧ highC.f j=i := by
    constructor
    · intro h; rcases allPos i with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact ⟨j,trivial,rfl⟩
      · simp at h; omega
    · rintro ⟨j,_,rfl⟩; change a≤(skew A B (highPos j)).val; simp
  have ht : tailRules true (fun i => (skew A B i).val) (@tailRole a b (skew A B)) := by
    intro i j hij h₁ h₂; simp [tailRole] at h₁ h₂
    obtain ⟨i,_,rfl⟩ := (lo i).1 h₁; obtain ⟨j,_,rfl⟩ := (hi j).1 h₂
    change b+i.val < j.val at hij; omega
  unfold TailOK
  rw [funext (fun i => propext (lo i)),funext (fun i => propext (hi i)),lowC.avoid_iff,highC.avoid_iff,avoidOn_all,avoidOn_all]
  tauto

private theorem exists_skew {a b : ℕ} (ν : Equiv.Perm (Fin (a+b)))
    (ht : tailRules true (fun i => (ν i).val) (@tailRole a b ν)) :
    ∃ A B, skew A B = ν := by
  classical
  let H := univ.filter fun i : Fin (a+b) => a≤(ν i).val
  let J := univ.filter fun i : Fin (a+b) => i.val< b
  have eH : Fin b ≃ H := Equiv.ofBijective (fun j => ⟨ν.symm (j.natAdd a),by simp [H,Fin.val_natAdd]⟩) <| by
    constructor
    · exact fun _ _ e => (Fin.strictMono_natAdd _).injective (ν.symm.injective (congrArg Subtype.val e))
    · rintro ⟨i,hi⟩; have ha : a≤(ν i).val := (mem_filter.mp hi).2
      refine ⟨⟨(ν i).val-a,by omega⟩,Subtype.ext (ν.symm_apply_eq.mpr (Fin.ext (by change a+((ν i).val-a)=(ν i).val; omega)))⟩
  have eJ : Fin b ≃ J := Equiv.ofBijective (fun j => ⟨highPos j,mem_filter.mpr ⟨mem_univ _,j.isLt⟩⟩) <| by
    constructor
    · intro i j e; exact Fin.ext (congrArg (fun x : J => x.val.val) e)
    · rintro ⟨i,h⟩; exact ⟨⟨i.val,(mem_filter.mp h).2⟩,rfl⟩
  have hcard : H.card=J.card := by simpa using Fintype.card_congr (eH.symm.trans eJ)
  have lowHigh (i j : Fin (a+b)) (hij : i< j) (hi : i∉H) (hj : j∈H) : False := by
    have hi' : (ν i).val< a := by simp [H] at hi; exact hi
    exact ht i j hij (by simp [tailRole,hi']) (by simp [tailRole,(mem_filter.mp hj).2.not_gt])
  have sub : J⊆H := by
    intro i hi; by_contra h
    have sub' : H⊆J := by
      intro j hj; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      by_contra! hle; have hlt := (mem_filter.mp hi).2
      exact lowHigh i j (by change i.val< j.val; omega) h hj
    exact h ((eq_of_subset_of_card_le sub' hcard.ge) ▸ hi)
  have eq := eq_of_subset_of_card_le sub hcard.le
  have ord (i : Fin (a+b)) : i.val< b ↔ a≤(ν i).val := by
    have he := Finset.ext_iff.mp eq i; simpa [H,J] using he
  let f (i : Fin a) : Fin a := ⟨(ν (lowPos i)).val,by
    have := (ord (lowPos i)).not; change (¬ b+i.val< b) ↔ _ at this; omega⟩
  let g (i : Fin b) : Fin b := ⟨(ν (highPos i)).val-a,by have := (ord (highPos i)).mp i.isLt; omega⟩
  have hf (i : Fin a) : (f i).castAdd b=ν (lowPos i) := rfl
  have hg (i : Fin b) : (g i).natAdd a=ν (highPos i) := Fin.ext (by
    have := (ord (highPos i)).mp i.isLt; change a+((ν (highPos i)).val-a)=_; omega)
  have fi : Function.Injective f := by
    intro i j e; have he := ν.injective ((hf i).symm.trans ((congrArg (Fin.castAdd b) e).trans (hf j)))
    have h := congrArg Fin.val he; change b+i.val=b+j.val at h; exact Fin.ext (by omega)
  have gi : Function.Injective g := by
    intro i j e; have he := ν.injective ((hg i).symm.trans ((congrArg (Fin.natAdd a) e).trans (hg j)))
    exact Fin.ext (congrArg (fun j : Fin (a+b) => j.val) he)
  let A := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨fi,rfl⟩)
  let B := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨gi,rfl⟩)
  refine ⟨A,B,Equiv.ext fun i => ?_⟩; rcases allPos i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact (skew_high A B j).trans (hg j)
  · exact (skew_low A B j).trans (hf j)

theorem rma_skew {a b : ℕ} (A : Equiv.Perm (Fin a)) (B : Equiv.Perm (Fin b)) :
    rma (skew A B)=rma A+rma B := by
  have hL (i : Fin a) : IsRightMax (skew A B) (lowPos i) ↔ IsRightMax A i := by
    constructor
    · intro h j hj; have hh := h (lowPos j) (by change b+i.val < b+j.val; omega)
      exact (Fin.strictMono_castAdd _).lt_iff_lt.mp (by simpa only [skew_low] using hh)
    · intro h j hj; rcases allPos j with ⟨k,rfl⟩|⟨k,rfl⟩
      · change b+i.val < k.val at hj; omega
      · change b+i.val < b+k.val at hj; simp only [skew_low]; exact (Fin.strictMono_castAdd _) (h k (by change i.val < k.val; omega))
  have hH (i : Fin b) : IsRightMax (skew A B) (highPos i) ↔ IsRightMax B i := by
    constructor
    · intro h j hj; have hh := h (highPos j) hj; simpa using hh
    · intro h j hj; rcases allPos j with ⟨k,rfl⟩|⟨k,rfl⟩
      · simpa using h k hj
      · simp only [skew_low,skew_high,Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd]; omega
  let e : Fin (a+b) ≃ Fin b ⊕ Fin a := (finCongr (Nat.add_comm a b)).trans finSumFinEquiv.symm
  let I {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) := if ∀ j>i, π j<π i then 1 else 0
  change (∑ i, I (skew A B) i) = (∑ i, I A i)+(∑ i, I B i)
  rw [← e.symm.sum_comp,Fintype.sum_sum_type,add_comm (∑ i, I A i)]
  exact congrArg₂ Nat.add (Finset.sum_congr rfl fun i _ => if_congr (hH i) rfl rfl)
    (Finset.sum_congr rfl fun i _ => if_congr (hL i) rfl rfl)

theorem tailWeight_skew {a b : ℕ} (A : Equiv.Perm (Fin a)) (B : Equiv.Perm (Fin b)) :
    tailWeight a b (skew A B)=wt A*wt B := by
  have low (v : ℕ) (hv : v< a) : pos (skew A B) v=b+pos A v := by
    let i := A.symm (⟨v,hv⟩ : Fin a)
    have he : ((skew A B) (lowPos i)).val=v := by simp [i]
    rw [pos_of_apply he]; simp [lowPos,i,pos,hv]
  have high (v : ℕ) (hv : v< b) : pos (skew A B) (a+v)=pos B v := by
    let i := B.symm (⟨v,hv⟩ : Fin b)
    have he : ((skew A B) (highPos i)).val=a+v := by simp [i]
    rw [pos_of_apply he]; simp [highPos,i,pos,hv]
  have h₁ : internal (pos (skew A B)) 0 a=internal (pos A) 0 a :=
    internal_copy (off:=b) (by simpa using low)
  have h₂ : internal (pos (skew A B)) a b=internal (pos B) 0 b :=
    internal_copy (off:=0) (by simpa using high)
  rw [tailWeight,h₁,h₂,rma_skew,← ides_internal,← ides_internal]; simp [wt,pow_add]; ring

noncomputable section
open Classical

theorem tailSum_Z (a b : ℕ) : tailSum true a b=totalWeight true a*totalWeight true b := by
  let P (n : ℕ) := {π : Equiv.Perm (Fin n) // inClass true π}
  let e : P a × P b ≃ TailSet true a b := Equiv.ofBijective
    (fun p => ⟨skew p.1.val p.2.val,(tailOK_skew ..).mpr ⟨p.1.property,p.2.property⟩⟩) <| by
    constructor
    · rintro ⟨A,B⟩ ⟨A',B'⟩ e
      have he : skew A.val B.val=skew A'.val B'.val := congrArg Subtype.val e
      apply Prod.ext <;> apply Subtype.ext <;> apply Equiv.ext <;> intro i
      · have hh := congrArg (fun π : Equiv.Perm (Fin (a+b)) => π (lowPos i)) he
        rw [skew_low,skew_low] at hh; exact (Fin.strictMono_castAdd _).injective hh
      · have hh := congrArg (fun π : Equiv.Perm (Fin (a+b)) => π (highPos i)) he
        rw [skew_high,skew_high] at hh; exact (Fin.strictMono_natAdd _).injective hh
    · rintro ⟨ν,h⟩; obtain ⟨A,B,rfl⟩ := exists_skew ν h.1
      obtain ⟨ha,hb⟩ := (tailOK_skew ..).mp h; exact ⟨(⟨A,ha⟩,⟨B,hb⟩),rfl⟩
  have ht (n : ℕ) : totalWeight true n=∑ π : P n, wt π.val := by
    unfold totalWeight; rw [← sum_filter]; exact Finset.sum_subtype _ (by simp) _
  rw [tailSum,← e.sum_comp,Fintype.sum_prod_type,ht,ht,Finset.sum_mul]
  apply sum_congr rfl; intro A _; rw [Finset.mul_sum]; exact sum_congr rfl fun B _ => tailWeight_skew A.val B.val

theorem Z_tail_identity (n : ℕ) : nonemptyHigh true (n+1) = tails (markWeight true) (n+1) := by
  let p : Split (n+1) := ⟨(0,n+1),by simp⟩
  have hs (i : ℕ) : scalar (markWeight true) i = if i=0 then 0 else totalWeight true i := by
    by_cases hi : i=0
    · subst i; simp [scalar,markWeight]
    · simp [hi,scalar_markWeight (Nat.pos_of_ne_zero hi)]
  have h0 : totalWeight true 0=1 := by
    unfold totalWeight; rw [Fintype.sum_unique]; have hc : inClass true (default : Equiv.Perm (Fin 0)) := by
      apply (inClass_iff ..).2; rintro k τ hb ⟨f,_,_⟩; obtain ⟨i,_,_,_,_,_⟩ := basis_internal_min hb; exact Fin.elim0 (f i)
    rw [if_pos hc]; simp [wt,ides,rma]
  have hsum : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n+1), scalar (markWeight true) x.1 * scalar (markWeight true) x.2) =
      ∑ x : Split (n+1), scalar (markWeight true) x.val.1 * scalar (markWeight true) x.val.2 :=
    Finset.sum_subtype _ (by simp) _
  have hsingle : scalar (markWeight true) (n+1) = ∑ q : Split (n+1), if q=p then scalar (markWeight true) (n+1) else 0 := by simp
  unfold nonemptyHigh tails; rw [hsum,hsingle,←sum_add_distrib]; apply sum_congr rfl; intro q _
  by_cases ha : q.val.1=0
  · have he : q=p := Subtype.ext (Prod.ext ha (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp q.property; change _=n+1; omega))
    subst q; simp [p,hs,tailSum_Z,h0]
  · have he : q≠p := fun e => ha (e ▸ rfl)
    by_cases hb : q.val.2=0 <;> simp [ha,hb,he,hs,tailSum_Z]

end

/-- All five equations of the literal Z distribution. -/
theorem markedRecurrence_Z : MarkedRecurrence (markWeight true) T Z Z⁻¹ :=
  marked_of_tail Z_tail_identity

/-- The scalar X tail sum is the sole remaining hypothesis of this reduction. -/
theorem equidistributed_of_X_tail (h : ∀ n, nonemptyHigh false (n+1) = tails (markWeight false) (n+1)) :
    Equidistributed := equidistributed_of_marked_recurrences (marked_of_tail h) markedRecurrence_Z

end Conjectures.ChernFuLinThreeStatistic.Expansion
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatisticXTail.lean =====
section
/-! # From the literal insertion moment to the X tail identity -/

namespace Conjectures.ChernFuLinThreeStatistic.Growth

open BursteinA218225 Expansion PowerSeries Finset
noncomputable section
open Classical
local notation "S" => PowerSeries WeightField

private theorem level_sub {R : Type*} [AddCommGroup R] {n : ℕ} (f g : Equiv.Perm (Fin n) → R) :
    level n (fun π => f π-g π)=level n f-level n g := by
  unfold level; rw [←sum_sub_distrib]; apply sum_congr rfl; intro i _; split_ifs <;> simp

private theorem level_C {n : ℕ} (f : Equiv.Perm (Fin n) → WeightField) :
    level n (fun π => C (f π)) = C (level n f) := by
  unfold level; rw [map_sum]; apply sum_congr rfl; intro i _; split_ifs <;> simp

def Rseries : S := positive fun _ => 1
def tailSeries : S := X*Mass.integrate (fun n => C (nonemptyHigh false (n+1)))

private theorem coeff_int_C (f : ℕ → WeightField) (n : ℕ) :
    coeff n (Mass.integrate (fun j => C (f j))) = f n := by
  rw [Mass.integrate,coeff_mk,sum_eq_single n]; rotate_left
  · intro j hj hn; rw [coeff_C,if_neg (by have := mem_range.mp hj; omega)]
  · simp
  · simp

theorem R_coeff (n : ℕ) : coeff n Rseries=scalar (markWeight false) n := by
  have h : Rseries=X*Mass.integrate (fun n => C (totalWeight false (n+1))) := by
    unfold Rseries positive; congr 1; apply congrArg Mass.integrate; funext n; simp only [mul_one,level_C]; rfl
  rw [h]; cases n with
  | zero => simp [scalar,markWeight]
  | succ n => rw [coeff_succ_X_mul,coeff_int_C,scalar_markWeight (by omega)]

private theorem excess_series {u : S} (hu : u*(1-X*C T*C Z)=1) :
    C T*(tailSeries-Rseries)=positive (fun π => u^momentDegree π)-Rseries := by
  let E (n) := level (n+1) fun π => C (excess π)*u^momentDegree π
  let M (n) := level (n+1) fun π => C (wt π)*u^momentDegree π
  let R (n) := level (n+1) fun π => C (wt π)
  let D (n) := level (n+1) fun π => C (excess π)
  let J (n) := C (T⁻¹)*(M n-R n)
  have hz (n) : X*E (n+1)=E n-D n+J n := by
    dsimp only [E,D,J,M,R]; rw [level_next,← level_scale,← level_sub,← level_sub,←level_scale,←level_add]
    apply level_congr; intro π hx
    have x := excess_step hu π hx
    rw [x]; ring
  have he0 : E 0=0 := by unfold E level; apply sum_eq_zero; intro π _; simp [excess_one]
  have hs := Mass.shift E
  have hEq : Mass.integrate (fun n => X*E (n+1)) = Mass.integrate (fun n => E n-D n+J n) :=
    Mass.congr _ _ hz
  rw [Mass.scale,Mass.add,Mass.sub] at hEq
  rw [he0,zero_add] at hs; rw [← hs] at hEq
  have hDJ : Mass.integrate D = Mass.integrate J := by linear_combination hEq
  have hC : C T * Mass.integrate D = Mass.integrate M - Mass.integrate R := by
    rw [hDJ,show Mass.integrate J = C (T⁻¹)*(Mass.integrate M-Mass.integrate R) by rw [←Mass.sub,←Mass.scale]]
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ T_ne,map_one,one_mul]
  have hR : Rseries=X*Mass.integrate R := by simp only [Rseries,positive,mul_one,R]
  have hD : tailSeries-Rseries = X*Mass.integrate D := by
    rw [tailSeries,hR,←mul_sub,←Mass.sub]; congr 1; apply congrArg Mass.integrate; funext n
    change C (nonemptyHigh false (n+1)) - R n = level (n+1) _
    rw [←countMass_level,←level_C]; dsimp only [R,D]; rw [←level_sub]; apply level_congr; intro π _; simp [excess]
  rw [hD,hR]; change C T*(X*Mass.integrate D)=X*Mass.integrate M-X*Mass.integrate R
  linear_combination X*hC

theorem X_tail_identity (n : ℕ) : nonemptyHigh false (n+1)=tails (markWeight false) (n+1) := by
  let u : S := (1-X*C T*C Z)⁻¹
  have hu : u*(1-X*C T*C Z)=1 := PowerSeries.inv_mul_cancel _ (by simp)
  have zne : Z+1≠0 := by
    intro h
    have e : algebraMap WeightRing WeightField (Polynomial.C (Polynomial.X : Polynomial ℚ)+1)=0 := by simpa [Z] using h
    have h' := (map_eq_zero_iff _ (IsFractionRing.injective WeightRing WeightField)).mp e
    have hh := congrArg (fun p : WeightRing => (p.coeff 0).coeff 1) h'; norm_num [Polynomial.coeff_one] at hh
  have hm := actual_moment hu zne
  change _ = Rseries+C T*Rseries^2 at hm
  have hcut := excess_series hu; rw [hm] at hcut
  have he : tailSeries = Rseries+Rseries^2 := by
    apply mul_left_cancel₀ (show (C T : S) ≠ 0 from fun e => T_ne (by simpa using congrArg constantCoeff e))
    linear_combination hcut
  have hc := congrArg (coeff (n+1)) he
  rw [tailSeries,coeff_succ_X_mul,coeff_int_C,map_add,pow_two,coeff_mul] at hc
  simp only [R_coeff] at hc
  exact hc

end
end Conjectures.ChernFuLinThreeStatistic.Growth
end

-- ===== from lean/Conjectures/ChernFuLinThreeStatistic.lean =====
section
/-! # Chern–Fu–Lin's three-statistic equidistribution (Conjecture 6.1)

The written proof is the minimum decomposition and weighted kernel argument
published in repository issue #439. We use the literal pattern containment
and the X insertion tree from the Burstein formalization (PR #749).
-/

namespace Conjectures.ChernFuLinThreeStatistic

open BursteinA218225

/-- For every length, prescribed *set of positions* of left-to-right minima,
number of right-to-left maxima, and number of inverse descents, the two
literal avoidance classes have equally many permutations in the fibre. -/
theorem equidistribution (n : ℕ) (L : Finset (Fin n)) (r d : ℕ) :
    fibreCount InX L r d = fibreCount InZ L r d :=
  Expansion.equidistributed_of_X_tail Growth.X_tail_identity n L r d

end Conjectures.ChernFuLinThreeStatistic
end

namespace ChernFuLinBridge
open Conjectures.BursteinA218225 Conjectures.ChernFuLinThreeStatistic

lemma contains_iff {n k : ℕ} (p : Equiv.Perm (Fin n)) (pattern : Fin k → ℕ) :
    Prove2MeChernThreeStatisticEquidistribution.Contains p pattern ↔ ContainsPattern p pattern := by
  constructor
  · rintro ⟨pos, h⟩
    exact ⟨pos, pos.strictMono, h⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨OrderEmbedding.ofStrictMono f hf, h⟩

lemma leftMinima_eq {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Prove2MeChernThreeStatisticEquidistribution.leftMinima p = lmi p := by
  classical
  ext i
  simp [Prove2MeChernThreeStatisticEquidistribution.leftMinima, lmi]

lemma rightMaxima_eq {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Prove2MeChernThreeStatisticEquidistribution.countRightMaxima p = rma p := by
  classical
  unfold Prove2MeChernThreeStatisticEquidistribution.countRightMaxima rma
  rw [Finset.sum_boole]
  simp

lemma inverseDescents_eq {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Prove2MeChernThreeStatisticEquidistribution.inverseDescents p = ides p := by
  classical
  cases n with
  | zero =>
    unfold Prove2MeChernThreeStatisticEquidistribution.inverseDescents
    simp [ides]
  | succ n =>
    unfold Prove2MeChernThreeStatisticEquidistribution.inverseDescents
    simp only [ides]
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    symm
    apply Finset.card_bij (fun (i : Fin n) _ => (i.castSucc, i.succ))
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨by simp, hi⟩
    · intro i _ j _ h
      simp only [Prod.mk.injEq] at h
      exact Fin.castSucc_injective _ h.1
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      obtain ⟨hb, hlt⟩ := hab
      have ha : a.val < n := by have := b.isLt; omega
      refine ⟨⟨a.val, ha⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have e1 : (⟨a.val, ha⟩ : Fin n).castSucc = a := Fin.ext rfl
        have e2 : (⟨a.val, ha⟩ : Fin n).succ = b := Fin.ext (by simp [hb])
        rw [e1, e2]; exact hlt
      · exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp [hb]))

lemma fibre_eq {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) (Q : Equiv.Perm (Fin n) → Prop)
    (hPQ : ∀ p, P p ↔ Q p) (L : Finset (Fin n)) (r d : ℕ) [DecidablePred P] :
    (Finset.univ.filter (fun p => P p ∧ Prove2MeChernThreeStatisticEquidistribution.leftMinima p = L ∧
      Prove2MeChernThreeStatisticEquidistribution.countRightMaxima p = r ∧
      Prove2MeChernThreeStatisticEquidistribution.inverseDescents p = d)).card =
      fibreCount Q L r d := by
  classical
  unfold fibreCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, leftMinima_eq, rightMaxima_eq,
    inverseDescents_eq, hPQ]

lemma platform_fibre_eq {n : ℕ} (pattern : Fin 4 → ℕ) (Q : Equiv.Perm (Fin n) → Prop)
    (hPQ : ∀ p, (¬ Prove2MeChernThreeStatisticEquidistribution.Contains p pattern ∧
      ¬ Prove2MeChernThreeStatisticEquidistribution.Contains p ![4,2,1,5,3] ∧
      ¬ Prove2MeChernThreeStatisticEquidistribution.Contains p ![2,4,1,5,3]) ↔ Q p)
    (L : Finset (Fin n)) (r d : ℕ) :
    Prove2MeChernThreeStatisticEquidistribution.fibreCount n pattern L r d = fibreCount Q L r d := by
  classical
  unfold Prove2MeChernThreeStatisticEquidistribution.fibreCount
  rw [← fibre_eq (fun p => ¬ Prove2MeChernThreeStatisticEquidistribution.Contains p pattern ∧
      ¬ Prove2MeChernThreeStatisticEquidistribution.Contains p ![4,2,1,5,3] ∧
      ¬ Prove2MeChernThreeStatisticEquidistribution.Contains p ![2,4,1,5,3]) Q hPQ L r d]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

end ChernFuLinBridge

open Prove2MeChernThreeStatisticEquidistribution

open scoped BigOperators

theorem solution (n : ℕ) (positions : Finset (Fin n)) (r d : ℕ) :
    fibreCount n ![2,1,3,4] positions r d = fibreCount n ![3,1,2,4] positions r d := by
  rw [ChernFuLinBridge.platform_fibre_eq _ Conjectures.BursteinA218225.InX (fun p => by
      simp only [ChernFuLinBridge.contains_iff, Conjectures.BursteinA218225.InX]; rfl),
    ChernFuLinBridge.platform_fibre_eq _ Conjectures.ChernFuLinThreeStatistic.InZ (fun p => by
      simp only [ChernFuLinBridge.contains_iff, Conjectures.ChernFuLinThreeStatistic.InZ]; rfl)]
  exact Conjectures.ChernFuLinThreeStatistic.equidistribution n positions r d
