import Mathlib
import Definitions.Def_Prove2MeBursteinA218225

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/BursteinA218225{Defs,TreeX,TreeY,Series,Kernel,}.lean, curated by OpenAI
Codex and Cinna Davis; the Lean formalization was contributed by Carlos Roberto Martim Junior
(PR #749). The conjecture is Burstein's 2017 conjecture (Chern–Fu–Lin, Conjecture 1.1 and §6;
OEIS A218225). Used under the MIT License:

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

Changes for Prove2Me: the six modules merged into one file in dependency order (imports removed,
each module wrapped in its own `section`); private declarations repeated across modules renamed
with a module suffix (they were module-local); for the platform's Lean v4.33.1 / Mathlib 0df444a,
`ite_eq_left/right` renamed to `if_pos/if_neg` and `Finset.antidiagonal`/`Finset.mem_antidiagonal`
written as `Finset.HasAntidiagonal.antidiagonal`/`.mem_antidiagonal`; a new bridge namespace
`BursteinBridge` (the platform's filter counts equal the repository's subtype counts, and its
nonempty series equals `seriesX`); and the final theorem `solution`, which applies
`countX_eq_countY`, `seriesX_equation` and `series_unique`.
-/

-- ===== from sc/lean/Conjectures/BursteinA218225Defs.lean =====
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

-- ===== from sc/lean/Conjectures/BursteinA218225TreeX.lean =====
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

private theorem succAbove_val_of_lt_BursteinA218225TreeX {n : ℕ} (g : Fin (n + 1)) (x : Fin n) (h : x.val < g.val) :
    (g.succAbove x).val = x.val := by
  have hx : x.castSucc < g := h
  simp [Fin.succAbove_of_castSucc_lt, hx]

private theorem succAbove_val_of_le_BursteinA218225TreeX {n : ℕ} (g : Fin (n + 1)) (x : Fin n) (h : g.val ≤ x.val) :
    (g.succAbove x).val = x.val + 1 := by
  have hx : g ≤ x.castSucc := h
  simp [Fin.succAbove_of_le_castSucc, hx]

private theorem lt_succAbove_iff_le_BursteinA218225TreeX {n : ℕ} (g : Fin (n + 1)) (x : Fin n) :
    g < g.succAbove x ↔ g.val ≤ x.val := by
  by_cases h : x.val < g.val
  · rw [Fin.lt_def, succAbove_val_of_lt_BursteinA218225TreeX g x h]
    omega
  · have hle : g.val ≤ x.val := by omega
    rw [Fin.lt_def, succAbove_val_of_le_BursteinA218225TreeX g x hle]
    omega

private theorem succAbove_lt_iff_lt {n : ℕ} (g : Fin (n + 1)) (x : Fin n) :
    g.succAbove x < g ↔ x.val < g.val := by
  by_cases h : x.val < g.val
  · rw [Fin.lt_def, succAbove_val_of_lt_BursteinA218225TreeX g x h]
  · have hle : g.val ≤ x.val := by omega
    rw [Fin.lt_def, succAbove_val_of_le_BursteinA218225TreeX g x hle]
    omega

private theorem not_insertMax_self_lt_BursteinA218225TreeX {n : ℕ} (π : Equiv.Perm (Fin n)) (g x : Fin (n + 1)) :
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
    · have hi : i' ≠ g := fun h => by rw [h] at hic; exact not_insertMax_self_lt_BursteinA218225TreeX π g c' hic
      have hj : j' ≠ g := fun h => by rw [h] at hji; exact not_insertMax_self_lt_BursteinA218225TreeX π g i' hji
      have hc : c' ≠ g := fun h => by rw [h] at hcdv; exact not_insertMax_self_lt_BursteinA218225TreeX π g d' hcdv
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
      refine ⟨p, q, u, v, ?_, (succAbove_lt_iff_lt g u).1 huw, (lt_succAbove_iff_le_BursteinA218225TreeX g v).1 hwv⟩
      exact ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 hpq,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hqu,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 (lt_trans huw hwv),
        (insertMax_order_iff π g u q).1 huq,
        (insertMax_order_iff π g q v).1 hqv,
        (insertMax_order_iff π g v p).1 hvp⟩
    · have hp : p' ≠ g := fun h => by rw [h] at hpw; exact not_insertMax_self_lt_BursteinA218225TreeX π g w' hpw
      have hq : q' ≠ g := fun h => by rw [h] at hqv; exact not_insertMax_self_lt_BursteinA218225TreeX π g v' hqv
      have hu : u' ≠ g := fun h => by rw [h] at huq; exact not_insertMax_self_lt_BursteinA218225TreeX π g q' huq
      have hv : v' ≠ g := fun h => by rw [h] at hvp; exact not_insertMax_self_lt_BursteinA218225TreeX π g p' hvp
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
      (lt_succAbove_iff_le_BursteinA218225TreeX g v).2 hgv,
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
      refine ⟨p, q, u, v, ?_, (succAbove_lt_iff_lt g u).1 huw, (lt_succAbove_iff_le_BursteinA218225TreeX g v).1 hwv⟩
      exact ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 hpq,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 hqu,
        (Fin.strictMono_succAbove g).lt_iff_lt.1 (lt_trans huw hwv),
        (insertMax_order_iff π g u p).1 hup,
        (insertMax_order_iff π g p v).1 hpv,
        (insertMax_order_iff π g v q).1 hvq⟩
    · have hp : p' ≠ g := fun h => by rw [h] at hpv; exact not_insertMax_self_lt_BursteinA218225TreeX π g v' hpv
      have hq : q' ≠ g := fun h => by rw [h] at hqw; exact not_insertMax_self_lt_BursteinA218225TreeX π g w' hqw
      have hu : u' ≠ g := fun h => by rw [h] at hup; exact not_insertMax_self_lt_BursteinA218225TreeX π g p' hup
      have hv : v' ≠ g := fun h => by rw [h] at hvq; exact not_insertMax_self_lt_BursteinA218225TreeX π g q' hvq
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
      (lt_succAbove_iff_le_BursteinA218225TreeX g v).2 hgv,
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

private theorem firstDescent_lt_succ_exists_BursteinA218225TreeX {n : ℕ} (π : Equiv.Perm (Fin n))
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
  have hi : i' ≠ g := fun heq => by rw [heq] at hic; exact not_insertMax_self_lt_BursteinA218225TreeX π g c' hic
  have hj : j' ≠ g := fun heq => by rw [heq] at hji; exact not_insertMax_self_lt_BursteinA218225TreeX π g i' hji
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
        rw [succAbove_val_of_le_BursteinA218225TreeX g j hgj] at hval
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
        rw [succAbove_val_of_le_BursteinA218225TreeX g j hgj]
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
        rw [succAbove_val_of_le_BursteinA218225TreeX g j hgj] at hval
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
  obtain ⟨j₀, hj₀0, hdesc₀, heq₀⟩ := firstDescent_lt_succ_exists_BursteinA218225TreeX π hd_lt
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
      rw [succAbove_val_of_lt_BursteinA218225TreeX g j₀ hj₀g] at hval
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
              rw [h] at h213'; exact not_insertMax_self_lt_BursteinA218225TreeX π g c' h213'.2.2.2
            have hj : j' ≠ g := fun h => by
              rw [h] at h213'; exact not_insertMax_self_lt_BursteinA218225TreeX π g i' h213'.2.2.1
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
            rw [succAbove_val_of_le_BursteinA218225TreeX g c hgc]
            omega
      · rcases Finset.mem_image.1 hy' with ⟨u', hu', rfl⟩
        rcases (Finset.mem_filter.1 hu').2 with ⟨p', q', v', hfp'⟩
        by_cases huse : p' = g ∨ q' = g ∨ u' = g ∨ v' = g
        · obtain ⟨i, u, v, _, hgu, rfl, _⟩ := fourPat_insertMax_uses_max hfp' huse
          rw [succAbove_val_of_le_BursteinA218225TreeX g u hgu]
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
          rw [succAbove_val_of_le_BursteinA218225TreeX g u hgu]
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

-- ===== from sc/lean/Conjectures/BursteinA218225TreeY.lean =====
section
/-!
# Burstein's A218225 Enumeration Conjecture — Section 2: Identical Generating Tree for `Y`

Proves that `Y = Av(2143, 42135, 24135)` has the exact same generating tree as `X`,
and therefore `countY n = treeCount (.A 0 0) n` for all `n`.
-/

namespace Conjectures.BursteinA218225

open Classical

/-- A gap `g` of `π` is legal for `Y` if inserting the new maximum at `g` stays in `Y`. -/
def LegalGapY {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin (n + 1)) : Prop :=
  InY (insertMax π g)

/-- One-run legal gap set: `{0, …, m}` with `d - 1 ≤ m ≤ n`. -/
def OneRun {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) : Prop :=
  firstDescent π - 1 ≤ m ∧ m ≤ n ∧ ∀ g : Fin (n + 1), LegalGapY π g ↔ g.val ≤ m

/-- Two-run legal gap set: `{0, …, d - 1} ∪ {s, …, s + (m - d)}` with `d < s` and `d - 1 < m`. -/
def TwoRuns {n : ℕ} (π : Equiv.Perm (Fin n)) (s m : ℕ) : Prop :=
  firstDescent π < s ∧
  firstDescent π - 1 < m ∧
  s + (m + 1 - firstDescent π) ≤ n + 1 ∧
  ∀ g : Fin (n + 1), LegalGapY π g ↔
    g.val < firstDescent π ∨ (s ≤ g.val ∧ g.val < s + (m + 1 - firstDescent π))

/-- Number of legal gaps of `π` in `Y`. -/
noncomputable def numLegalY {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun g : Fin (n + 1) => LegalGapY π g).card

/-- Generating-tree label for `π ∈ Y`: `A (d - 1) (|legal| - 1)` for a one-run word,
and `B (d - 1) (|legal| - 1)` for a two-run word. -/
noncomputable def labelY {n : ℕ} (π : Equiv.Perm (Fin n)) : TreeLabel :=
  if OneRun π (numLegalY π - 1) then
    TreeLabel.A (firstDescent π - 1) (numLegalY π - 1)
  else
    TreeLabel.B (firstDescent π - 1) (numLegalY π - 1)

private theorem succAbove_val_of_lt_BursteinA218225TreeY {n : ℕ} (g : Fin (n + 1)) (x : Fin n) (h : x.val < g.val) :
    (g.succAbove x).val = x.val := by
  have hx : x.castSucc < g := h
  simp [Fin.succAbove_of_castSucc_lt, hx]

private theorem succAbove_val_of_le_BursteinA218225TreeY {n : ℕ} (g : Fin (n + 1)) (x : Fin n) (h : g.val ≤ x.val) :
    (g.succAbove x).val = x.val + 1 := by
  have hx : g ≤ x.castSucc := h
  simp [Fin.succAbove_of_le_castSucc, hx]

private theorem lt_succAbove_iff_le_BursteinA218225TreeY {n : ℕ} (g : Fin (n + 1)) (x : Fin n) :
    g < g.succAbove x ↔ g.val ≤ x.val := by
  by_cases h : x.val < g.val
  · rw [Fin.lt_def, succAbove_val_of_lt_BursteinA218225TreeY g x h]
    omega
  · have hle : g.val ≤ x.val := by omega
    rw [Fin.lt_def, succAbove_val_of_le_BursteinA218225TreeY g x hle]
    omega

private theorem succAbove_lt_iff_lt_BursteinA218225TreeY {n : ℕ} (g : Fin (n + 1)) (x : Fin n) :
    g.succAbove x < g ↔ x.val < g.val := by
  by_cases h : x.val < g.val
  · rw [Fin.lt_def, succAbove_val_of_lt_BursteinA218225TreeY g x h]
  · have hle : g.val ≤ x.val := by omega
    rw [Fin.lt_def, succAbove_val_of_le_BursteinA218225TreeY g x hle]
    omega

private theorem not_insertMax_self_lt_BursteinA218225TreeY {n : ℕ} (π : Equiv.Perm (Fin n)) (g x : Fin (n + 1)) :
    ¬ insertMax π g g < insertMax π g x := by
  rw [insertMax_apply_self]
  exact not_lt.2 (Fin.le_last _)

private theorem exists_eq_of_containsPattern_insertMax {n k : ℕ} {π : Equiv.Perm (Fin n)}
    {g : Fin (n + 1)} {τ : Fin k → ℕ}
    (hnot : ¬ ContainsPattern π τ)
    {f : Fin k → Fin (n + 1)} (hf : StrictMono f)
    (hord : ∀ i j : Fin k, insertMax π g (f i) < insertMax π g (f j) ↔ τ i < τ j) :
    ∃ a : Fin k, f a = g := by
  by_contra h
  push Not at h
  have hex : ∀ a : Fin k, ∃ x : Fin n, g.succAbove x = f a :=
    fun a => Fin.exists_succAbove_eq (h a)
  choose f' hf' using hex
  apply hnot
  refine ⟨f', ?_, ?_⟩
  · intro a b hab
    exact (Fin.strictMono_succAbove g).lt_iff_lt.1 (by rw [hf' a, hf' b]; exact hf hab)
  · intro a b
    rw [← insertMax_order_iff π g (f' a) (f' b), hf' a, hf' b]
    exact hord a b

private theorem contains_pat2143_insertMax_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hnot : ¬ ContainsPattern π pat2143) (g : Fin (n + 1)) :
    ContainsPattern (insertMax π g) pat2143 ↔
      ∃ i u v : Fin n, Is213 π i u v ∧ u.val < g.val ∧ g.val ≤ v.val := by
  constructor
  · rintro ⟨f, hf, hord⟩
    obtain ⟨a, ha⟩ := exists_eq_of_containsPattern_insertMax hnot hf hord
    have hf2 : f 2 = g := by
      fin_cases a
      · exfalso; change f 0 = g at ha; have hlt := (hord 0 2).2 (by decide); rw [ha] at hlt; exact not_insertMax_self_lt_BursteinA218225TreeY π g (f 2) hlt
      · exfalso; change f 1 = g at ha; have hlt := (hord 1 0).2 (by decide); rw [ha] at hlt; exact not_insertMax_self_lt_BursteinA218225TreeY π g (f 0) hlt
      · exact ha
      · exfalso; change f 3 = g at ha; have hlt := (hord 3 2).2 (by decide); rw [ha] at hlt; exact not_insertMax_self_lt_BursteinA218225TreeY π g (f 2) hlt
    have h02 : f 0 < g := hf2 ▸ hf (by decide : (0 : Fin 4) < 2)
    have h12 : f 1 < g := hf2 ▸ hf (by decide : (1 : Fin 4) < 2)
    have h23 : g < f 3 := hf2 ▸ hf (by decide : (2 : Fin 4) < 3)
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (ne_of_lt h02)
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq (ne_of_lt h12)
    obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq (ne_of_gt h23)
    refine ⟨i, u, v, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · exact (Fin.strictMono_succAbove g).lt_iff_lt.1 (by rw [hi, hu]; exact hf (by decide))
      · exact (Fin.strictMono_succAbove g).lt_iff_lt.1 (by rw [hu, hv]; exact hf (by decide))
      · exact (insertMax_order_iff π g u i).1 (by rw [hu, hi]; exact (hord 1 0).2 (by decide))
      · exact (insertMax_order_iff π g i v).1 (by rw [hi, hv]; exact (hord 0 3).2 (by decide))
    · exact (succAbove_lt_iff_lt_BursteinA218225TreeY g u).1 (hu.symm ▸ h12)
    · exact (lt_succAbove_iff_le_BursteinA218225TreeY g v).1 (hv.symm ▸ h23)
  · rintro ⟨i, u, v, ⟨hiu, huv, hui, hiv⟩, hug, hgv⟩
    have hi_lt : i.val < g.val := lt_trans hiu hug
    have h01 : (g.succAbove i).val < (g.succAbove u).val := Fin.strictMono_succAbove g hiu
    have h12 : (g.succAbove u).val < g.val := (succAbove_lt_iff_lt_BursteinA218225TreeY g u).2 hug
    have h23 : g.val < (g.succAbove v).val := (lt_succAbove_iff_le_BursteinA218225TreeY g v).2 hgv
    have hui' : (insertMax π g (g.succAbove u)).val < (insertMax π g (g.succAbove i)).val :=
      (insertMax_order_iff π g u i).2 hui
    have hiv' : (insertMax π g (g.succAbove i)).val < (insertMax π g (g.succAbove v)).val :=
      (insertMax_order_iff π g i v).2 hiv
    have hvg' : (insertMax π g (g.succAbove v)).val < (insertMax π g g).val := by
      rw [insertMax_apply_succAbove, insertMax_apply_self]
      exact Fin.castSucc_lt_last (π v)
    refine ⟨![g.succAbove i, g.succAbove u, g, g.succAbove v], ?_, ?_⟩
    · intro a b hab
      rw [Fin.lt_def]
      fin_cases a <;> fin_cases b <;> (try exact False.elim (not_lt.2 (by decide) hab)) <;> dsimp <;> omega
    · intro a b
      rw [Fin.lt_def]
      fin_cases a <;> fin_cases b <;> simp [pat2143] <;> omega

private theorem contains_pat42135_insertMax_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hnot : ¬ ContainsPattern π pat42135) (g : Fin (n + 1)) :
    ContainsPattern (insertMax π g) pat42135 ↔
      ∃ p q u v : Fin n, Is4213 π p q u v ∧ v.val < g.val := by
  constructor
  · rintro ⟨f, hf, hord⟩
    obtain ⟨a, ha⟩ := exists_eq_of_containsPattern_insertMax hnot hf hord
    have hf4 : f 4 = g := by
      fin_cases a
      · exfalso; change f 0 = g at ha; have hlt := (hord 0 4).2 (by decide); rw [ha] at hlt; exact not_insertMax_self_lt_BursteinA218225TreeY π g (f 4) hlt
      · exfalso; change f 1 = g at ha; have hlt := (hord 1 4).2 (by decide); rw [ha] at hlt; exact not_insertMax_self_lt_BursteinA218225TreeY π g (f 4) hlt
      · exfalso; change f 2 = g at ha; have hlt := (hord 2 4).2 (by decide); rw [ha] at hlt; exact not_insertMax_self_lt_BursteinA218225TreeY π g (f 4) hlt
      · exfalso; change f 3 = g at ha; have hlt := (hord 3 4).2 (by decide); rw [ha] at hlt; exact not_insertMax_self_lt_BursteinA218225TreeY π g (f 4) hlt
      · exact ha
    have h04 : f 0 < g := hf4 ▸ hf (by decide : (0 : Fin 5) < 4)
    have h14 : f 1 < g := hf4 ▸ hf (by decide : (1 : Fin 5) < 4)
    have h24 : f 2 < g := hf4 ▸ hf (by decide : (2 : Fin 5) < 4)
    have h34 : f 3 < g := hf4 ▸ hf (by decide : (3 : Fin 5) < 4)
    obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq (ne_of_lt h04)
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (ne_of_lt h14)
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq (ne_of_lt h24)
    obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq (ne_of_lt h34)
    refine ⟨p, q, u, v, ?_, (succAbove_lt_iff_lt_BursteinA218225TreeY g v).1 (hv.symm ▸ h34)⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Fin.strictMono_succAbove g).lt_iff_lt.1 (by rw [hp, hq]; exact hf (by decide))
    · exact (Fin.strictMono_succAbove g).lt_iff_lt.1 (by rw [hq, hu]; exact hf (by decide))
    · exact (Fin.strictMono_succAbove g).lt_iff_lt.1 (by rw [hu, hv]; exact hf (by decide))
    · exact (insertMax_order_iff π g u q).1 (by rw [hu, hq]; exact (hord 2 1).2 (by decide))
    · exact (insertMax_order_iff π g q v).1 (by rw [hq, hv]; exact (hord 1 3).2 (by decide))
    · exact (insertMax_order_iff π g v p).1 (by rw [hv, hp]; exact (hord 3 0).2 (by decide))
  · rintro ⟨p, q, u, v, ⟨hpq, hqu, huv, huq, hqv, hvp⟩, hvg⟩
    have h01 : (g.succAbove p).val < (g.succAbove q).val := Fin.strictMono_succAbove g hpq
    have h12 : (g.succAbove q).val < (g.succAbove u).val := Fin.strictMono_succAbove g hqu
    have h23 : (g.succAbove u).val < (g.succAbove v).val := Fin.strictMono_succAbove g huv
    have h34 : (g.succAbove v).val < g.val := (succAbove_lt_iff_lt_BursteinA218225TreeY g v).2 hvg
    have huq' : (insertMax π g (g.succAbove u)).val < (insertMax π g (g.succAbove q)).val :=
      (insertMax_order_iff π g u q).2 huq
    have hqv' : (insertMax π g (g.succAbove q)).val < (insertMax π g (g.succAbove v)).val :=
      (insertMax_order_iff π g q v).2 hqv
    have hvp' : (insertMax π g (g.succAbove v)).val < (insertMax π g (g.succAbove p)).val :=
      (insertMax_order_iff π g v p).2 hvp
    have hpg' : (insertMax π g (g.succAbove p)).val < (insertMax π g g).val := by
      rw [insertMax_apply_succAbove, insertMax_apply_self]
      exact Fin.castSucc_lt_last (π p)
    refine ⟨![g.succAbove p, g.succAbove q, g.succAbove u, g.succAbove v, g], ?_, ?_⟩
    · intro a b hab
      rw [Fin.lt_def]
      fin_cases a <;> fin_cases b <;> (try exact False.elim (not_lt.2 (by decide) hab)) <;> dsimp <;> omega
    · intro a b
      rw [Fin.lt_def]
      fin_cases a <;> fin_cases b <;> simp [pat42135] <;> omega

private theorem contains_pat24135_insertMax_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hnot : ¬ ContainsPattern π pat24135) (g : Fin (n + 1)) :
    ContainsPattern (insertMax π g) pat24135 ↔
      ∃ p q u v : Fin n, Is2413 π p q u v ∧ v.val < g.val := by
  constructor
  · rintro ⟨f, hf, hord⟩
    obtain ⟨a, ha⟩ := exists_eq_of_containsPattern_insertMax hnot hf hord
    have hf4 : f 4 = g := by
      fin_cases a
      · exfalso; change f 0 = g at ha; have hlt := (hord 0 4).2 (by decide); rw [ha] at hlt; exact not_insertMax_self_lt_BursteinA218225TreeY π g (f 4) hlt
      · exfalso; change f 1 = g at ha; have hlt := (hord 1 4).2 (by decide); rw [ha] at hlt; exact not_insertMax_self_lt_BursteinA218225TreeY π g (f 4) hlt
      · exfalso; change f 2 = g at ha; have hlt := (hord 2 4).2 (by decide); rw [ha] at hlt; exact not_insertMax_self_lt_BursteinA218225TreeY π g (f 4) hlt
      · exfalso; change f 3 = g at ha; have hlt := (hord 3 4).2 (by decide); rw [ha] at hlt; exact not_insertMax_self_lt_BursteinA218225TreeY π g (f 4) hlt
      · exact ha
    have h04 : f 0 < g := hf4 ▸ hf (by decide : (0 : Fin 5) < 4)
    have h14 : f 1 < g := hf4 ▸ hf (by decide : (1 : Fin 5) < 4)
    have h24 : f 2 < g := hf4 ▸ hf (by decide : (2 : Fin 5) < 4)
    have h34 : f 3 < g := hf4 ▸ hf (by decide : (3 : Fin 5) < 4)
    obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq (ne_of_lt h04)
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (ne_of_lt h14)
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq (ne_of_lt h24)
    obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq (ne_of_lt h34)
    refine ⟨p, q, u, v, ?_, (succAbove_lt_iff_lt_BursteinA218225TreeY g v).1 (hv.symm ▸ h34)⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Fin.strictMono_succAbove g).lt_iff_lt.1 (by rw [hp, hq]; exact hf (by decide))
    · exact (Fin.strictMono_succAbove g).lt_iff_lt.1 (by rw [hq, hu]; exact hf (by decide))
    · exact (Fin.strictMono_succAbove g).lt_iff_lt.1 (by rw [hu, hv]; exact hf (by decide))
    · exact (insertMax_order_iff π g u p).1 (by rw [hu, hp]; exact (hord 2 0).2 (by decide))
    · exact (insertMax_order_iff π g p v).1 (by rw [hp, hv]; exact (hord 0 3).2 (by decide))
    · exact (insertMax_order_iff π g v q).1 (by rw [hv, hq]; exact (hord 3 1).2 (by decide))
  · rintro ⟨p, q, u, v, ⟨hpq, hqu, huv, hup, hpv, hvq⟩, hvg⟩
    have h01 : (g.succAbove p).val < (g.succAbove q).val := Fin.strictMono_succAbove g hpq
    have h12 : (g.succAbove q).val < (g.succAbove u).val := Fin.strictMono_succAbove g hqu
    have h23 : (g.succAbove u).val < (g.succAbove v).val := Fin.strictMono_succAbove g huv
    have h34 : (g.succAbove v).val < g.val := (succAbove_lt_iff_lt_BursteinA218225TreeY g v).2 hvg
    have hup' : (insertMax π g (g.succAbove u)).val < (insertMax π g (g.succAbove p)).val :=
      (insertMax_order_iff π g u p).2 hup
    have hpv' : (insertMax π g (g.succAbove p)).val < (insertMax π g (g.succAbove v)).val :=
      (insertMax_order_iff π g p v).2 hpv
    have hvq' : (insertMax π g (g.succAbove v)).val < (insertMax π g (g.succAbove q)).val :=
      (insertMax_order_iff π g v q).2 hvq
    have hqg' : (insertMax π g (g.succAbove q)).val < (insertMax π g g).val := by
      rw [insertMax_apply_succAbove, insertMax_apply_self]
      exact Fin.castSucc_lt_last (π q)
    refine ⟨![g.succAbove p, g.succAbove q, g.succAbove u, g.succAbove v, g], ?_, ?_⟩
    · intro a b hab
      rw [Fin.lt_def]
      fin_cases a <;> fin_cases b <;> (try exact False.elim (not_lt.2 (by decide) hab)) <;> dsimp <;> omega
    · intro a b
      rw [Fin.lt_def]
      fin_cases a <;> fin_cases b <;> simp [pat24135] <;> omega

/-- Literal forbidden gaps in `Y`: a `213` with middle/end `u, v` forbids `u.val < g.val ≤ v.val`,
and a `4213`/`2413` ending at `v` forbids `v.val < g.val`. -/
theorem legalGapY_iff_forbid {n : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π) (g : Fin (n + 1)) :
    LegalGapY π g ↔
      (∀ i u v : Fin n, Is213 π i u v → ¬ (u.val < g.val ∧ g.val ≤ v.val)) ∧
      (∀ p q u v : Fin n, IsFourPat π p q u v → g.val ≤ v.val) := by
  unfold LegalGapY InY
  rw [contains_pat2143_insertMax_iff hY.1 g,
      contains_pat42135_insertMax_iff hY.2.1 g,
      contains_pat24135_insertMax_iff hY.2.2 g]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i u v h213 ⟨hug, hgv⟩ => h1 ⟨i, u, v, h213, hug, hgv⟩, ?_⟩
    intro p q u v h4
    by_contra hlt
    push Not at hlt
    rcases h4 with h42 | h24
    · exact h2 ⟨p, q, u, v, h42, hlt⟩
    · exact h3 ⟨p, q, u, v, h24, hlt⟩
  · rintro ⟨h1, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i, u, v, h213, hug, hgv⟩
      exact h1 i u v h213 ⟨hug, hgv⟩
    · rintro ⟨p, q, u, v, h42, hlt⟩
      have := h4 p q u v (Or.inl h42)
      omega
    · rintro ⟨p, q, u, v, h24, hlt⟩
      have := h4 p q u v (Or.inr h24)
      omega

/-- Every gap `g < d` belongs to the legal initial run in `Y`. -/
theorem initial_run_legalY {n : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π) (g : Fin (n + 1))
    (hg : g.val < firstDescent π) : LegalGapY π g := by
  rw [legalGapY_iff_forbid hY g]
  refine ⟨?_, ?_⟩
  · intro i u v ⟨hiu, _, hui, _⟩ ⟨hug, _⟩
    have hlt := firstDescent_prefix_strictMono π hiu (by omega)
    exact lt_asymm hui hlt
  · intro p q u v h4
    obtain ⟨i, hiu, huv, hui, _⟩ := fourPat_contains_213 h4
    by_contra hlt
    push Not at hlt
    have huv' : u.val < v.val := huv
    have hlt' := firstDescent_prefix_strictMono π hiu (by omega)
    exact lt_asymm hui hlt'

private theorem leastFourEnd_le_of_fourPat {n : ℕ} {π : Equiv.Perm (Fin n)} {p q u v : Fin n}
    (h4 : IsFourPat π p q u v) : leastFourEnd π ≤ v.val + 1 := by
  apply Finset.min'_le
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨v, ?_, rfl⟩)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ v, p, q, u, h4⟩

private theorem leastFourEnd_eq_or_exists {n : ℕ} (π : Equiv.Perm (Fin n)) :
    leastFourEnd π = n + 1 ∨
      ∃ p q u v : Fin n, IsFourPat π p q u v ∧ leastFourEnd π = v.val + 1 := by
  have hmem := Finset.min'_mem _ (Finset.insert_nonempty (n + 1)
    ((Finset.univ.filter fun v : Fin n =>
      ∃ p q u : Fin n, IsFourPat π p q u v).image fun v => v.val + 1))
  change leastFourEnd π ∈ _ at hmem
  rcases Finset.mem_insert.1 hmem with heq | hmem'
  · exact Or.inl heq
  · rcases Finset.mem_image.1 hmem' with ⟨v, hv, heq⟩
    rcases (Finset.mem_filter.1 hv).2 with ⟨p, q, u, h4⟩
    exact Or.inr ⟨p, q, u, v, h4, heq.symm⟩

private theorem firstDescent_lt_succ_exists_BursteinA218225TreeY {n : ℕ} (π : Equiv.Perm (Fin n))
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

/-- Fix a legal gap `g`. Considering old `213` occurrences with 0-based middle `u` satisfying
`g.val ≤ u.val` (i.e., 1-based `u + 1 > g`), either:
- there is at least one such occurrence, and the least middle `u*` and least end `v*` satisfy
  `u* < v*` and `v*.val + 1 ≤ T_4`, with old consecutive legal run from `g` being `g, …, u*`; or
- there is none, in which case there is no old `4213`/`2413` and every gap `≥ g` is legal. -/
theorem next_213_minima_after_gap {n : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π)
    {g : Fin (n + 1)} (hg : LegalGapY π g) :
    (∃ uStar vStar : Fin n,
      g.val ≤ uStar.val ∧
      uStar < vStar ∧
      vStar.val + 1 ≤ leastFourEnd π ∧
      (∃ i v : Fin n, Is213 π i uStar v) ∧
      (∃ i u : Fin n, g.val ≤ u.val ∧ Is213 π i u vStar) ∧
      (∀ i u v : Fin n, g.val ≤ u.val → Is213 π i u v → uStar ≤ u ∧ vStar ≤ v) ∧
      (∀ g' : Fin (n + 1), g.val ≤ g'.val → g'.val ≤ uStar.val → LegalGapY π g') ∧
      (∃ g' : Fin (n + 1), g'.val = uStar.val + 1 ∧ ¬ LegalGapY π g')) ∨
    ((∀ i u v : Fin n, g.val ≤ u.val → ¬ Is213 π i u v) ∧
      (∀ g' : Fin (n + 1), g.val ≤ g'.val → LegalGapY π g')) := by
  have hg_forb := (legalGapY_iff_forbid hY g).1 hg
  let Su : Finset (Fin n) :=
    Finset.univ.filter fun u : Fin n => g.val ≤ u.val ∧ ∃ i v : Fin n, Is213 π i u v
  let Sv : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n => ∃ i u : Fin n, g.val ≤ u.val ∧ Is213 π i u v
  by_cases hne : Su.Nonempty
  · left
    have hSv : Sv.Nonempty := by
      rcases hne with ⟨u, hu⟩
      rcases (Finset.mem_filter.1 hu).2 with ⟨hgu, i, v, h213⟩
      exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, i, u, hgu, h213⟩⟩
    let uStar : Fin n := Su.min' hne
    let vStar : Fin n := Sv.min' hSv
    have huStar_mem : uStar ∈ Su := Finset.min'_mem Su hne
    have hvStar_mem : vStar ∈ Sv := Finset.min'_mem Sv hSv
    rcases (Finset.mem_filter.1 huStar_mem).2 with ⟨hguStar, hiStar, hvEx, h213uStar⟩
    rcases (Finset.mem_filter.1 hvStar_mem).2 with ⟨iV, uV, hguV, h213vStar⟩
    have hu_le : ∀ i u v : Fin n, g.val ≤ u.val → Is213 π i u v → uStar ≤ u ∧ vStar ≤ v := by
      intro i u v hgu h213
      exact ⟨Finset.min'_le Su u (Finset.mem_filter.2 ⟨Finset.mem_univ u, hgu, i, v, h213⟩),
        Finset.min'_le Sv v (Finset.mem_filter.2 ⟨Finset.mem_univ v, i, u, hgu, h213⟩)⟩
    have huvStar : uStar < vStar :=
      lt_of_le_of_lt (hu_le iV uV vStar hguV h213vStar).1 h213vStar.2.1
    have hvStar_le_T4 : vStar.val + 1 ≤ leastFourEnd π := by
      rcases leastFourEnd_eq_or_exists π with heq | ⟨p, q, u, v, h4, heq⟩
      · omega
      · have hgv : g.val ≤ v.val := hg_forb.2 p q u v h4
        obtain ⟨i, h213⟩ := fourPat_contains_213 h4
        have hgu : g.val ≤ u.val := by
          by_contra hlt
          push Not at hlt
          exact hg_forb.1 i u v h213 ⟨hlt, hgv⟩
        have hvle : vStar ≤ v := (hu_le i u v hgu h213).2
        have hvle' : vStar.val ≤ v.val := hvle
        omega
    refine ⟨uStar, vStar, hguStar, huvStar, hvStar_le_T4, ⟨hiStar, hvEx, h213uStar⟩,
      ⟨iV, uV, hguV, h213vStar⟩, hu_le, ?_, ?_⟩
    · intro g' hgg' hg'u
      rw [legalGapY_iff_forbid hY g']
      refine ⟨?_, ?_⟩
      · intro i u v h213 ⟨hug', hg'v⟩
        by_cases hgu : g.val ≤ u.val
        · have hule : uStar.val ≤ u.val := (hu_le i u v hgu h213).1
          omega
        · exact hg_forb.1 i u v h213 ⟨by omega, by omega⟩
      · intro p q u v h4
        have hT4 : leastFourEnd π ≤ v.val + 1 := leastFourEnd_le_of_fourPat h4
        have huv' : uStar.val < vStar.val := huvStar
        omega
    · refine ⟨⟨uStar.val + 1, by omega⟩, rfl, ?_⟩
      intro hleg
      have hforb := (legalGapY_iff_forbid hY ⟨uStar.val + 1, by omega⟩).1 hleg
      have huv' : uStar.val < hvEx.val := h213uStar.2.1
      exact hforb.1 hiStar uStar hvEx h213uStar ⟨by dsimp; omega, by dsimp; omega⟩
  · right
    have hno213 : ∀ i u v : Fin n, g.val ≤ u.val → ¬ Is213 π i u v := by
      intro i u v hgu h213
      exact hne ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hgu, i, v, h213⟩⟩
    refine ⟨hno213, ?_⟩
    intro g' hgg'
    rw [legalGapY_iff_forbid hY g']
    refine ⟨?_, ?_⟩
    · intro i u v h213 ⟨hug', hg'v⟩
      by_cases hgu : g.val ≤ u.val
      · exact hno213 i u v hgu h213
      · exact hg_forb.1 i u v h213 ⟨by omega, by omega⟩
    · intro p q u v h4
      have hgv : g.val ≤ v.val := hg_forb.2 p q u v h4
      obtain ⟨i, h213⟩ := fourPat_contains_213 h4
      have hgu : g.val ≤ u.val := by
        by_contra hlt
        push Not at hlt
        exact hg_forb.1 i u v h213 ⟨hlt, hgv⟩
      exact False.elim (hno213 i u v hgu h213)

/-- After inserting the new maximum at a legal gap `g`, the new legal gaps strictly greater than
`g` are `{g.val + 1, …, uStar.val + 1}` (when an old `213` with `g.val ≤ u.val` exists) or
`{g.val + 1, …, n + 1}` (otherwise). -/
theorem legalGapY_after_insertMax {n : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π)
    {g : Fin (n + 1)} (hg : LegalGapY π g) :
    (∃ uStar : Fin n,
      g.val ≤ uStar.val ∧
      (∀ g' : Fin (n + 1), g.val ≤ g'.val → g'.val ≤ uStar.val → LegalGapY π g') ∧
      (∀ g' : Fin (n + 1), g'.val = uStar.val + 1 → ¬ LegalGapY π g') ∧
      (∀ g' : Fin (n + 2), g.val < g'.val →
        (LegalGapY (insertMax π g) g' ↔ g'.val ≤ uStar.val + 1))) ∨
    ((∀ g' : Fin (n + 1), g.val ≤ g'.val → LegalGapY π g') ∧
      (∀ g' : Fin (n + 2), g.val < g'.val → LegalGapY (insertMax π g) g')) := by
  have hg_forb := (legalGapY_iff_forbid hY g).1 hg
  rcases next_213_minima_after_gap hY hg with
    ⟨uStar, vStar, hguStar, huvStar, hvStar_le_T4, ⟨iU, vU, h213u⟩, ⟨iV, uV, hguV, h213v⟩,
      hmin, hlegRun, ⟨gBlock, hgBlock_val, hgBlock_not⟩⟩ |
    ⟨hno213, hallLeg⟩
  · left
    refine ⟨uStar, hguStar, hlegRun, ?_, ?_⟩
    · intro g' hg'
      have heq : g' = gBlock := Fin.ext (hg'.trans hgBlock_val.symm)
      rwa [heq]
    · intro g' hgg'
      constructor
      · intro hleg'
        have hforb' := (legalGapY_iff_forbid hg g').1 hleg'
        by_contra hgt
        push Not at hgt
        by_cases hleV : g'.val ≤ vStar.val + 1
        · have hvStar_le_vU : vStar.val ≤ vU.val := (hmin iU uStar vU hguStar h213u).2
          have h213_shift : Is213 (insertMax π g)
              (g.succAbove iU) (g.succAbove uStar) (g.succAbove vU) :=
            ⟨Fin.strictMono_succAbove g h213u.1, Fin.strictMono_succAbove g h213u.2.1,
              (insertMax_order_iff π g uStar iU).2 h213u.2.2.1,
              (insertMax_order_iff π g iU vU).2 h213u.2.2.2⟩
          have hu_val : (g.succAbove uStar).val = uStar.val + 1 :=
            succAbove_val_of_le_BursteinA218225TreeY g uStar hguStar
          have hv_val : (g.succAbove vU).val = vU.val + 1 := by
            have huvU : uStar.val < vU.val := h213u.2.1
            exact succAbove_val_of_le_BursteinA218225TreeY g vU (by omega)
          exact hforb'.1 _ _ _ h213_shift ⟨by omega, by omega⟩
        · obtain ⟨p, q, h4⟩ := insertMax_creates_fourPat h213v hguV
          have hle := hforb'.2 p q (g.succAbove uV) (g.succAbove vStar) h4
          have hv_val : (g.succAbove vStar).val = vStar.val + 1 := by
            have huvV : uV.val < vStar.val := h213v.2.1
            exact succAbove_val_of_le_BursteinA218225TreeY g vStar (by omega)
          omega
      · intro hg'le
        rw [legalGapY_iff_forbid hg g']
        refine ⟨?_, ?_⟩
        · intro i' u' v' h213' ⟨hu'g', hg'v'⟩
          have hi'_ne : i' ≠ g := fun h => not_insertMax_self_lt_BursteinA218225TreeY π g v' (h ▸ h213'.2.2.2)
          have hu'_ne : u' ≠ g := fun h => not_insertMax_self_lt_BursteinA218225TreeY π g i' (h ▸ h213'.2.2.1)
          have hv'_ne : v' ≠ g := by
            intro h
            rw [h] at hg'v'
            omega
          obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi'_ne
          obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hu'_ne
          obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hv'_ne
          have h213 : Is213 π i u v :=
            ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 h213'.1,
             (Fin.strictMono_succAbove g).lt_iff_lt.1 h213'.2.1,
             (insertMax_order_iff π g u i).1 h213'.2.2.1,
             (insertMax_order_iff π g i v).1 h213'.2.2.2⟩
          by_cases hgu : g.val ≤ u.val
          · have hule : uStar.val ≤ u.val := (hmin i u v hgu h213).1
            have hu_val : (g.succAbove u).val = u.val + 1 := succAbove_val_of_le_BursteinA218225TreeY g u hgu
            omega
          · have hgv : g.val ≤ v.val := by
              by_contra hlt
              push Not at hlt
              have hv_val : (g.succAbove v).val = v.val := succAbove_val_of_lt_BursteinA218225TreeY g v hlt
              omega
            exact hg_forb.1 i u v h213 ⟨by omega, hgv⟩
        · intro p' q' u' v' h4'
          by_cases huse : p' = g ∨ q' = g ∨ u' = g ∨ v' = g
          · obtain ⟨i, u, v, h213, hgu, _, rfl⟩ := fourPat_insertMax_uses_max h4' huse
            have hule : uStar.val ≤ u.val := (hmin i u v hgu h213).1
            have huv : u.val < v.val := h213.2.1
            have hv_val : (g.succAbove v).val = v.val + 1 := succAbove_val_of_le_BursteinA218225TreeY g v (by omega)
            omega
          · push Not at huse
            obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq huse.1
            obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq huse.2.1
            obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq huse.2.2.1
            obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq huse.2.2.2
            have h4 : IsFourPat π p q u v := by
              rcases h4' with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
              · exact Or.inl ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 h1,
                  (Fin.strictMono_succAbove g).lt_iff_lt.1 h2,
                  (Fin.strictMono_succAbove g).lt_iff_lt.1 h3,
                  (insertMax_order_iff π g u q).1 h4,
                  (insertMax_order_iff π g q v).1 h5,
                  (insertMax_order_iff π g v p).1 h6⟩
              · exact Or.inr ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 h1,
                  (Fin.strictMono_succAbove g).lt_iff_lt.1 h2,
                  (Fin.strictMono_succAbove g).lt_iff_lt.1 h3,
                  (insertMax_order_iff π g u p).1 h4,
                  (insertMax_order_iff π g p v).1 h5,
                  (insertMax_order_iff π g v q).1 h6⟩
            have hT4 : leastFourEnd π ≤ v.val + 1 := leastFourEnd_le_of_fourPat h4
            have huv' : uStar.val < vStar.val := huvStar
            have hv_val : (g.succAbove v).val = v.val + 1 := succAbove_val_of_le_BursteinA218225TreeY g v (by omega)
            omega
  · right
    refine ⟨hallLeg, ?_⟩
    intro g' hgg'
    rw [legalGapY_iff_forbid hg g']
    refine ⟨?_, ?_⟩
    · intro i' u' v' h213' ⟨hu'g', hg'v'⟩
      have hi'_ne : i' ≠ g := fun h => not_insertMax_self_lt_BursteinA218225TreeY π g v' (h ▸ h213'.2.2.2)
      have hu'_ne : u' ≠ g := fun h => not_insertMax_self_lt_BursteinA218225TreeY π g i' (h ▸ h213'.2.2.1)
      have hv'_ne : v' ≠ g := by
        intro h
        rw [h] at hg'v'
        omega
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi'_ne
      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hu'_ne
      obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hv'_ne
      have h213 : Is213 π i u v :=
        ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 h213'.1,
         (Fin.strictMono_succAbove g).lt_iff_lt.1 h213'.2.1,
         (insertMax_order_iff π g u i).1 h213'.2.2.1,
         (insertMax_order_iff π g i v).1 h213'.2.2.2⟩
      have hug : u.val < g.val := by
        by_contra hle
        push Not at hle
        exact hno213 i u v hle h213
      have hvg : v.val < g.val := by
        by_contra hle
        push Not at hle
        exact hg_forb.1 i u v h213 ⟨hug, hle⟩
      have hv_val : (g.succAbove v).val = v.val := succAbove_val_of_lt_BursteinA218225TreeY g v hvg
      omega
    · intro p' q' u' v' h4'
      by_cases huse : p' = g ∨ q' = g ∨ u' = g ∨ v' = g
      · obtain ⟨i, u, v, h213, hgu, _, _⟩ := fourPat_insertMax_uses_max h4' huse
        exact False.elim (hno213 i u v hgu h213)
      · push Not at huse
        obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq huse.1
        obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq huse.2.1
        obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq huse.2.2.1
        obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq huse.2.2.2
        have h4 : IsFourPat π p q u v := by
          rcases h4' with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
          · exact Or.inl ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 h1,
              (Fin.strictMono_succAbove g).lt_iff_lt.1 h2,
              (Fin.strictMono_succAbove g).lt_iff_lt.1 h3,
              (insertMax_order_iff π g u q).1 h4,
              (insertMax_order_iff π g q v).1 h5,
              (insertMax_order_iff π g v p).1 h6⟩
          · exact Or.inr ⟨(Fin.strictMono_succAbove g).lt_iff_lt.1 h1,
              (Fin.strictMono_succAbove g).lt_iff_lt.1 h2,
              (Fin.strictMono_succAbove g).lt_iff_lt.1 h3,
              (insertMax_order_iff π g u p).1 h4,
              (insertMax_order_iff π g p v).1 h5,
              (insertMax_order_iff π g v q).1 h6⟩
        have hgv : g.val ≤ v.val := hg_forb.2 p q u v h4
        obtain ⟨i, h213⟩ := fourPat_contains_213 h4
        have hgu : g.val ≤ u.val := by
          by_contra hlt
          push Not at hlt
          exact hg_forb.1 i u v h213 ⟨hlt, hgv⟩
        exact False.elim (hno213 i u v hgu h213)

/-- For `g < d`, inserting the maximum preserves legality of all gaps `≤ g` and gives a `OneRun`
whose length is the old initial-run length plus one. -/
theorem legalGapY_before_insertMax_lt_d {n : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π)
    {g : Fin (n + 1)} (hg : g.val < firstDescent π) (g' : Fin (n + 2)) (hg' : g'.val ≤ g.val) :
    LegalGapY (insertMax π g) g' := by
  have hY' : InY (insertMax π g) := initial_run_legalY hY g hg
  have hd' : firstDescent (insertMax π g) = g.val + 2 := firstDescent_insertMax_lt π g hg
  exact initial_run_legalY hY' g' (by omega)

/-- For `g ≥ d`, inserting the maximum at a legal gap `g` leaves all gaps `< d` legal and blocks
every gap in `{d, …, g}`. -/
theorem legalGapY_before_insertMax_ge_d {n : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π)
    {g : Fin (n + 1)} (hg : LegalGapY π g) (hge : firstDescent π ≤ g.val)
    (g' : Fin (n + 2)) (hg' : g'.val ≤ g.val) :
    LegalGapY (insertMax π g) g' ↔ g'.val < firstDescent π := by
  have _ := hY
  constructor
  · intro hleg'
    by_contra hge'
    push Not at hge'
    have hforb' := (legalGapY_iff_forbid hg g').1 hleg'
    have hd_lt : firstDescent π < n + 1 := by omega
    obtain ⟨j, hj0, hdesc, heq⟩ := firstDescent_lt_succ_exists_BursteinA218225TreeY π hd_lt
    let i : Fin n := ⟨j.val - 1, by omega⟩
    have hij : i < j := by show j.val - 1 < j.val; omega
    have hjg : j.val < g.val := by omega
    have h213' : Is213 (insertMax π g) (g.succAbove i) (g.succAbove j) g := by
      refine ⟨Fin.strictMono_succAbove g hij, (succAbove_lt_iff_lt_BursteinA218225TreeY g j).2 hjg,
        (insertMax_order_iff π g j i).2 hdesc, ?_⟩
      rw [insertMax_apply_succAbove, insertMax_apply_self]
      exact Fin.castSucc_lt_last (π i)
    have hj_val : (g.succAbove j).val = j.val := succAbove_val_of_lt_BursteinA218225TreeY g j hjg
    exact hforb'.1 _ _ _ h213' ⟨by omega, hg'⟩
  · intro hlt
    have hd' : firstDescent (insertMax π g) = firstDescent π := firstDescent_insertMax_ge π g hge
    exact initial_run_legalY hg g' (by omega)

private theorem card_fin_filter_le {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun g : Fin (n + 1) => g.val ≤ m).card = m + 1 := by
  rw [← Finset.card_range (m + 1)]
  refine Finset.card_bij (fun g _ => g.val) ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_range]
    have := (Finset.mem_filter.1 hg).2
    omega
  · intro g₁ _ g₂ _ h
    exact Fin.ext h
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨⟨k, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩

private theorem card_fin_filter_Ico {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1) :
    (Finset.univ.filter fun g : Fin (n + 1) => a ≤ g.val ∧ g.val < b).card = b - a := by
  rw [← Finset.card_range (b - a)]
  refine Finset.card_bij (fun g _ => g.val - a) ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_range]
    have := (Finset.mem_filter.1 hg).2
    omega
  · intro g₁ hg₁ g₂ hg₂ h
    have h1 := (Finset.mem_filter.1 hg₁).2
    have h2 := (Finset.mem_filter.1 hg₂).2
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨⟨a + k, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩

private theorem numLegalY_of_oneRun {n m : ℕ} {π : Equiv.Perm (Fin n)} (h : OneRun π m) :
    numLegalY π = m + 1 := by
  unfold numLegalY
  have hfilt : (Finset.univ.filter fun g : Fin (n + 1) => LegalGapY π g) =
      Finset.univ.filter fun g : Fin (n + 1) => g.val ≤ m := by
    ext g
    simp [h.2.2 g]
  rw [hfilt]
  exact card_fin_filter_le h.2.1

private theorem labelY_of_oneRun {n m : ℕ} {π : Equiv.Perm (Fin n)} (h : OneRun π m) :
    labelY π = TreeLabel.A (firstDescent π - 1) m := by
  simp [labelY, numLegalY_of_oneRun h, h]

private theorem numLegalY_of_twoRuns {n s m : ℕ} {π : Equiv.Perm (Fin n)} (h : TwoRuns π s m) :
    numLegalY π = m + 1 := by
  have hd_pos := firstDescent_pos π
  rcases h with ⟨hds, hdm, hbound, hiff⟩
  unfold numLegalY
  let S1 : Finset (Fin (n + 1)) := Finset.univ.filter fun g => 0 ≤ g.val ∧ g.val < firstDescent π
  let S2 : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun g => s ≤ g.val ∧ g.val < s + (m + 1 - firstDescent π)
  have hfilt : (Finset.univ.filter fun g : Fin (n + 1) => LegalGapY π g) = S1 ∪ S2 := by
    ext g
    simp [S1, S2, hiff g]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 := (Finset.mem_filter.1 hg1).2
    have h2 := (Finset.mem_filter.1 hg2).2
    omega
  rw [hfilt, Finset.card_union_of_disjoint hdisj,
    card_fin_filter_Ico (by omega) (by omega),
    card_fin_filter_Ico (by omega) hbound]
  omega

private theorem not_oneRun_of_twoRuns {n s m : ℕ} {π : Equiv.Perm (Fin n)} (h : TwoRuns π s m) :
    ¬ OneRun π m := by
  have hd_pos := firstDescent_pos π
  rcases h with ⟨hds, hdm, hbound, hiff⟩
  intro h1
  let g : Fin (n + 1) := ⟨firstDescent π, by omega⟩
  have hleg : LegalGapY π g := (h1.2.2 g).2 (by dsimp [g]; omega)
  have h2 := (hiff g).1 hleg
  dsimp [g] at h2
  omega

private theorem labelY_of_twoRuns {n s m : ℕ} {π : Equiv.Perm (Fin n)} (h : TwoRuns π s m) :
    labelY π = TreeLabel.B (firstDescent π - 1) m := by
  simp [labelY, numLegalY_of_twoRuns h, not_oneRun_of_twoRuns h]

private theorem insertMax_after_of_oneRun {n m : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π)
    (h1 : OneRun π m) {g : Fin (n + 1)} (hg : LegalGapY π g)
    (g' : Fin (n + 2)) (hgg' : g.val < g'.val) :
    LegalGapY (insertMax π g) g' ↔ g'.val ≤ m + 1 := by
  rcases legalGapY_after_insertMax hY hg with
    ⟨uStar, hgu, hlegRun, hblock, hiff⟩ | ⟨hallLeg, hallNew⟩
  · have hu_le : uStar.val ≤ m := (h1.2.2 ⟨uStar.val, by omega⟩).1 (hlegRun ⟨uStar.val, by omega⟩ hgu (le_refl _))
    have hm_le : m ≤ uStar.val := by
      by_contra hlt
      push Not at hlt
      exact hblock ⟨uStar.val + 1, by omega⟩ rfl ((h1.2.2 ⟨uStar.val + 1, by omega⟩).2 (by dsimp; omega))
    have hu_eq : uStar.val = m := by omega
    rw [hiff g' hgg', hu_eq]
  · have hm_eq : m = n := by
      have hlast : LegalGapY π ⟨n, by omega⟩ := hallLeg ⟨n, by omega⟩ (by dsimp; omega)
      have hle := (h1.2.2 ⟨n, by omega⟩).1 hlast
      dsimp at hle
      have := h1.2.1
      omega
    exact ⟨fun _ => by omega, fun _ => hallNew g' hgg'⟩

private theorem insertMax_oneRun_of_oneRun_lt {n m : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π)
    (h1 : OneRun π m) {g : Fin (n + 1)} (hg_lt : g.val < firstDescent π) :
    OneRun (insertMax π g) (m + 1) := by
  have hd_pos := firstDescent_pos π
  have hg : LegalGapY π g := initial_run_legalY hY g hg_lt
  have hd' : firstDescent (insertMax π g) = g.val + 2 := firstDescent_insertMax_lt π g hg_lt
  refine ⟨by have := h1.1; omega, by have := h1.2.1; omega, ?_⟩
  intro g'
  by_cases hle : g'.val ≤ g.val
  · exact ⟨fun _ => by have := h1.1; omega, fun _ => legalGapY_before_insertMax_lt_d hY hg_lt g' hle⟩
  · exact insertMax_after_of_oneRun hY h1 hg g' (by omega)

private theorem insertMax_twoRuns_of_oneRun_ge {n m : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π)
    (h1 : OneRun π m) {g : Fin (n + 1)} (hg : LegalGapY π g) (hge : firstDescent π ≤ g.val) :
    TwoRuns (insertMax π g) (g.val + 1) (firstDescent π + m - g.val) := by
  have hd_pos := firstDescent_pos π
  have hgm : g.val ≤ m := (h1.2.2 g).1 hg
  have hd' : firstDescent (insertMax π g) = firstDescent π := firstDescent_insertMax_ge π g hge
  refine ⟨by omega, by omega, by have := h1.2.1; omega, ?_⟩
  intro g'
  rw [hd']
  by_cases hle : g'.val ≤ g.val
  · rw [legalGapY_before_insertMax_ge_d hY hg hge g' hle]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h1', _⟩)
      · exact h
      · omega
  · rw [insertMax_after_of_oneRun hY h1 hg g' (by omega)]
    constructor
    · intro h; exact Or.inr ⟨by omega, by omega⟩
    · rintro (h | ⟨_, h2'⟩)
      · omega
      · omega

private theorem insertMax_oneRun_of_twoRuns_lt {n s m : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π)
    (h2 : TwoRuns π s m) {g : Fin (n + 1)} (hg_lt : g.val < firstDescent π) :
    OneRun (insertMax π g) (firstDescent π) := by
  have hd_pos := firstDescent_pos π
  have hg : LegalGapY π g := initial_run_legalY hY g hg_lt
  have hd' : firstDescent (insertMax π g) = g.val + 2 := firstDescent_insertMax_lt π g hg_lt
  rcases h2 with ⟨hds, hdm, hbound, hiff⟩
  have hd_not_leg : ¬ LegalGapY π ⟨firstDescent π, by omega⟩ := by
    intro hleg
    have h := (hiff ⟨firstDescent π, by omega⟩).1 hleg
    dsimp at h
    omega
  refine ⟨by omega, by omega, ?_⟩
  intro g'
  by_cases hle : g'.val ≤ g.val
  · exact ⟨fun _ => by omega, fun _ => legalGapY_before_insertMax_lt_d hY hg_lt g' hle⟩
  · have hgg' : g.val < g'.val := by omega
    rcases legalGapY_after_insertMax hY hg with
      ⟨uStar, hgu, hlegRun, hblock, hiff'⟩ | ⟨hallLeg, _⟩
    · have hu_lt : uStar.val < firstDescent π := by
        by_contra hge_d
        push Not at hge_d
        exact hd_not_leg (hlegRun ⟨firstDescent π, by omega⟩ (by dsimp; omega) (by dsimp; omega))
      have hd_le : firstDescent π ≤ uStar.val + 1 := by
        by_contra hlt_d
        push Not at hlt_d
        exact hblock ⟨uStar.val + 1, by omega⟩ rfl ((hiff ⟨uStar.val + 1, by omega⟩).2 (Or.inl (by dsimp; omega)))
      have hu_eq : uStar.val + 1 = firstDescent π := by omega
      rw [hiff' g' hgg', hu_eq]
    · exact False.elim (hd_not_leg (hallLeg ⟨firstDescent π, by omega⟩ (by dsimp; omega)))

private theorem insertMax_twoRuns_of_twoRuns_ge {n s m : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π)
    (h2 : TwoRuns π s m) {g : Fin (n + 1)} (hg : LegalGapY π g) (hge : firstDescent π ≤ g.val) :
    TwoRuns (insertMax π g) (g.val + 1) (s + m - g.val) := by
  have hd_pos := firstDescent_pos π
  rcases h2 with ⟨hds, hdm, hbound, hiff⟩
  have hgs_and : s ≤ g.val ∧ g.val < s + (m + 1 - firstDescent π) := by
    rcases (hiff g).1 hg with hlt | hrun
    · omega
    · exact hrun
  let end2 : ℕ := s + (m + 1 - firstDescent π) - 1
  have hend2_eq : s + (m + 1 - firstDescent π) = end2 + 1 := by omega
  have hafter : ∀ g' : Fin (n + 2), g.val < g'.val →
      (LegalGapY (insertMax π g) g' ↔ g'.val ≤ end2 + 1) := by
    intro g' hgg'
    rcases legalGapY_after_insertMax hY hg with
      ⟨uStar, hgu, hlegRun, hblock, hiff'⟩ | ⟨hallLeg, hallNew⟩
    · have hu_leg : LegalGapY π ⟨uStar.val, by omega⟩ :=
        hlegRun ⟨uStar.val, by omega⟩ hgu (le_refl _)
      have hu_le : uStar.val ≤ end2 := by
        rcases (hiff ⟨uStar.val, by omega⟩).1 hu_leg with hlt | hrun
        · dsimp at hlt; omega
        · dsimp at hrun; omega
      have hend_le : end2 ≤ uStar.val := by
        by_contra hlt
        push Not at hlt
        exact hblock ⟨uStar.val + 1, by omega⟩ rfl
          ((hiff ⟨uStar.val + 1, by omega⟩).2 (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩))
      have hu_eq : uStar.val = end2 := by omega
      rw [hiff' g' hgg', hu_eq]
    · have hend_eq : end2 = n := by
        have hlast : LegalGapY π ⟨n, by omega⟩ := hallLeg ⟨n, by omega⟩ (by dsimp; omega)
        rcases (hiff ⟨n, by omega⟩).1 hlast with hlt | hrun
        · dsimp at hlt; omega
        · dsimp at hrun; omega
      exact ⟨fun _ => by omega, fun _ => hallNew g' hgg'⟩
  have hd' : firstDescent (insertMax π g) = firstDescent π := firstDescent_insertMax_ge π g hge
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro g'
  rw [hd']
  by_cases hle : g'.val ≤ g.val
  · rw [legalGapY_before_insertMax_ge_d hY hg hge g' hle]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h1', _⟩)
      · exact h
      · omega
  · rw [hafter g' (by omega)]
    constructor
    · intro h; exact Or.inr ⟨by omega, by omega⟩
    · rintro (h | ⟨_, h2'⟩)
      · omega
      · omega

private theorem oneRun_empty : OneRun (1 : Equiv.Perm (Fin 0)) 0 := by
  have hd : firstDescent (1 : Equiv.Perm (Fin 0)) = 1 := by
    have h1 := firstDescent_pos (1 : Equiv.Perm (Fin 0))
    have h2 := firstDescent_le (1 : Equiv.Perm (Fin 0))
    omega
  refine ⟨by omega, le_refl 0, ?_⟩
  intro g
  have hleg : LegalGapY (1 : Equiv.Perm (Fin 0)) g :=
    initial_run_legalY inY_empty g (by omega)
  exact ⟨fun _ => by omega, fun _ => hleg⟩

/-- Inductive structure invariant: every `π ∈ Y` has either a one-run or a two-run legal set. -/
theorem invariantY_one_or_two_runs {n : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π) :
    (∃ m, OneRun π m) ∨ (∃ s m, TwoRuns π s m) := by
  induction n with
  | zero =>
    have hπ : π = 1 := Subsingleton.elim π 1
    rw [hπ]
    exact Or.inl ⟨0, oneRun_empty⟩
  | succ n ih =>
    let π0 := deleteMax π
    let g := maxGap π
    have hπ0 : InY π0 := inY_deleteMax hY
    have hins : insertMax π0 g = π := insertMax_deleteMax π
    have hg : LegalGapY π0 g := by unfold LegalGapY; rwa [hins]
    rw [← hins]
    rcases ih hπ0 with ⟨m, h1⟩ | ⟨s, m, h2⟩
    · by_cases hlt : g.val < firstDescent π0
      · exact Or.inl ⟨m + 1, insertMax_oneRun_of_oneRun_lt hπ0 h1 hlt⟩
      · exact Or.inr ⟨g.val + 1, firstDescent π0 + m - g.val,
          insertMax_twoRuns_of_oneRun_ge hπ0 h1 hg (by omega)⟩
    · by_cases hlt : g.val < firstDescent π0
      · exact Or.inl ⟨firstDescent π0, insertMax_oneRun_of_twoRuns_lt hπ0 h2 hlt⟩
      · exact Or.inr ⟨g.val + 1, s + m - g.val,
          insertMax_twoRuns_of_twoRuns_ge hπ0 h2 hg (by omega)⟩

theorem labelY_empty : labelY (1 : Equiv.Perm (Fin 0)) = TreeLabel.A 0 0 := by
  rw [labelY_of_oneRun oneRun_empty]
  have h1 := firstDescent_pos (1 : Equiv.Perm (Fin 0))
  have h2 := firstDescent_le (1 : Equiv.Perm (Fin 0))
  have hd : firstDescent (1 : Equiv.Perm (Fin 0)) - 1 = 0 := by omega
  rw [hd]

private theorem fin_filter_lt_map_succ {n d : ℕ} (hd : d ≤ n + 1) :
    (Finset.univ.filter fun g : Fin (n + 1) => g.val < d).val.map (fun g => g.val + 1) =
      (List.range' 1 d : Multiset ℕ) := by
  have hnd1 : ((Finset.univ.filter fun g : Fin (n + 1) => g.val < d).val.map
      (fun g => g.val + 1)).Nodup := by
    refine Multiset.Nodup.map ?_ (Finset.nodup _)
    intro a b hab
    dsimp at hab
    exact Fin.ext (by omega)
  have hnd2 : ((List.range' 1 d : List ℕ) : Multiset ℕ).Nodup :=
    Multiset.coe_nodup.2 (List.nodup_range')
  refine (Multiset.Nodup.ext hnd1 hnd2).2 ?_
  intro k
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and,
    Multiset.mem_coe, List.mem_range'_1]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hk1, hk2⟩
    exact ⟨⟨k - 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩

private theorem fin_filter_Ico_map_rev {n s len d : ℕ} (hbound : s + len ≤ n + 1) :
    (Finset.univ.filter fun g : Fin (n + 1) => s ≤ g.val ∧ g.val < s + len).val.map
        (fun g => d + s + len - 1 - g.val) =
      (List.range' d len : Multiset ℕ) := by
  have hnd1 : ((Finset.univ.filter fun g : Fin (n + 1) => s ≤ g.val ∧ g.val < s + len).val.map
      (fun g => d + s + len - 1 - g.val)).Nodup := by
    rw [Multiset.nodup_map_iff_inj_on (Finset.nodup _)]
    intro a ha b hb hab
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  have hnd2 : ((List.range' d len : List ℕ) : Multiset ℕ).Nodup :=
    Multiset.coe_nodup.2 (List.nodup_range')
  refine (Multiset.Nodup.ext hnd1 hnd2).2 ?_
  intro k
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and,
    Multiset.mem_coe, List.mem_range'_1]
  constructor
  · rintro ⟨g, ⟨hg1, hg2⟩, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hk1, hk2⟩
    refine ⟨⟨d + s + len - 1 - k, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩

/-- The multiset of child labels of `π ∈ Y` equals `children (labelY π)`. -/
theorem childrenY_multiset_eq {n : ℕ} {π : Equiv.Perm (Fin n)} (hY : InY π) :
    (Finset.univ.filter fun g : Fin (n + 1) => InY (insertMax π g)).val.map
      (fun g => labelY (insertMax π g)) = (children (labelY π) : Multiset TreeLabel) := by
  have hd_pos := firstDescent_pos π
  have hd_le := firstDescent_le π
  rcases invariantY_one_or_two_runs hY with ⟨m, h1⟩ | ⟨s, m, h2⟩
  · rw [labelY_of_oneRun h1]
    simp only [children]
    rw [← Multiset.coe_add]
    let S1 : Finset (Fin (n + 1)) := Finset.univ.filter fun g => g.val < firstDescent π
    let S2 : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun g => firstDescent π ≤ g.val ∧ g.val < firstDescent π + (m + 1 - firstDescent π)
    have hfilt : (Finset.univ.filter fun g : Fin (n + 1) => InY (insertMax π g)) = S1 ∪ S2 := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2]
      change LegalGapY π g ↔ _
      rw [h1.2.2 g]
      have := h1.1
      omega
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      have ha := (Finset.mem_filter.1 hg1).2
      have hb := (Finset.mem_filter.1 hg2).2
      omega
    rw [hfilt, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Multiset.map_add]
    congr 1
    · have hmap1 : S1.val.map (fun g => labelY (insertMax π g)) =
          S1.val.map (fun g => TreeLabel.A (g.val + 1) (m + 1)) := by
        refine Multiset.map_congr rfl fun g hg => ?_
        have hlt : g.val < firstDescent π := (Finset.mem_filter.1 (Finset.mem_val.mp hg)).2
        rw [labelY_of_oneRun (insertMax_oneRun_of_oneRun_lt hY h1 hlt),
          firstDescent_insertMax_lt π g hlt]
        simp
      rw [hmap1, show (fun g : Fin (n + 1) => TreeLabel.A (g.val + 1) (m + 1)) =
          (fun h => TreeLabel.A h (m + 1)) ∘ (fun g : Fin (n + 1) => g.val + 1) from rfl,
        ← Multiset.map_map, fin_filter_lt_map_succ hd_le,
        show firstDescent π = (firstDescent π - 1) + 1 by omega]
      rfl
    · have hmap2 : S2.val.map (fun g => labelY (insertMax π g)) =
          S2.val.map (fun g => TreeLabel.B (firstDescent π - 1)
            (firstDescent π + firstDescent π + (m + 1 - firstDescent π) - 1 - g.val)) := by
        refine Multiset.map_congr rfl fun g hg => ?_
        have hrun := (Finset.mem_filter.1 (Finset.mem_val.mp hg)).2
        have hleg : LegalGapY π g := (h1.2.2 g).2 (by have := h1.1; omega)
        rw [labelY_of_twoRuns (insertMax_twoRuns_of_oneRun_ge hY h1 hleg hrun.1),
          firstDescent_insertMax_ge π g hrun.1]
        congr 1
        have := h1.1
        omega
      rw [hmap2, show (fun g : Fin (n + 1) => TreeLabel.B (firstDescent π - 1)
            (firstDescent π + firstDescent π + (m + 1 - firstDescent π) - 1 - g.val)) =
          (fun m' => TreeLabel.B (firstDescent π - 1) m') ∘
            (fun g : Fin (n + 1) => firstDescent π + firstDescent π + (m + 1 - firstDescent π) - 1 - g.val) from rfl,
        ← Multiset.map_map, fin_filter_Ico_map_rev (by have := h1.1; have := h1.2.1; omega),
        show firstDescent π = (firstDescent π - 1) + 1 by omega,
        show m + 1 - ((firstDescent π - 1) + 1) = m - (firstDescent π - 1) by omega]
      rfl
  · rw [labelY_of_twoRuns h2]
    simp only [children]
    rw [← Multiset.coe_add]
    let S1 : Finset (Fin (n + 1)) := Finset.univ.filter fun g => g.val < firstDescent π
    let S2 : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun g => s ≤ g.val ∧ g.val < s + (m + 1 - firstDescent π)
    have hfilt : (Finset.univ.filter fun g : Fin (n + 1) => InY (insertMax π g)) = S1 ∪ S2 := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2]
      change LegalGapY π g ↔ _
      exact h2.2.2.2 g
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      have ha := (Finset.mem_filter.1 hg1).2
      have hb := (Finset.mem_filter.1 hg2).2
      have := h2.1
      omega
    rw [hfilt, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Multiset.map_add]
    congr 1
    · have hmap1 : S1.val.map (fun g => labelY (insertMax π g)) =
          S1.val.map (fun g => TreeLabel.A (g.val + 1) (firstDescent π)) := by
        refine Multiset.map_congr rfl fun g hg => ?_
        have hlt : g.val < firstDescent π := (Finset.mem_filter.1 (Finset.mem_val.mp hg)).2
        rw [labelY_of_oneRun (insertMax_oneRun_of_twoRuns_lt hY h2 hlt),
          firstDescent_insertMax_lt π g hlt]
        simp
      rw [hmap1, show (fun g : Fin (n + 1) => TreeLabel.A (g.val + 1) (firstDescent π)) =
          (fun h => TreeLabel.A h ((firstDescent π - 1) + 1)) ∘ (fun g : Fin (n + 1) => g.val + 1) from by
            funext g; congr 1; omega,
        ← Multiset.map_map, fin_filter_lt_map_succ hd_le,
        show firstDescent π = (firstDescent π - 1) + 1 by omega]
      rfl
    · have hmap2 : S2.val.map (fun g => labelY (insertMax π g)) =
          S2.val.map (fun g => TreeLabel.B (firstDescent π - 1)
            (firstDescent π + s + (m + 1 - firstDescent π) - 1 - g.val)) := by
        refine Multiset.map_congr rfl fun g hg => ?_
        have hrun := (Finset.mem_filter.1 (Finset.mem_val.mp hg)).2
        have hleg : LegalGapY π g := (h2.2.2.2 g).2 (Or.inr hrun)
        have hge : firstDescent π ≤ g.val := by have := h2.1; omega
        rw [labelY_of_twoRuns (insertMax_twoRuns_of_twoRuns_ge hY h2 hleg hge),
          firstDescent_insertMax_ge π g hge]
        congr 1
        have := h2.2.1
        omega
      rw [hmap2, show (fun g : Fin (n + 1) => TreeLabel.B (firstDescent π - 1)
            (firstDescent π + s + (m + 1 - firstDescent π) - 1 - g.val)) =
          (fun m' => TreeLabel.B (firstDescent π - 1) m') ∘
            (fun g : Fin (n + 1) => firstDescent π + s + (m + 1 - firstDescent π) - 1 - g.val) from rfl,
        ← Multiset.map_map, fin_filter_Ico_map_rev h2.2.2.1,
        show firstDescent π = (firstDescent π - 1) + 1 by omega,
        show m + 1 - ((firstDescent π - 1) + 1) = m - (firstDescent π - 1) by omega]
      rfl

/-- Exact enumeration of `Y` by the common generating tree. -/
theorem countY_eq_treeCount (n : ℕ) : countY n = treeCount (TreeLabel.A 0 0) n :=
  card_eq_treeCount_of_treeIso InY inY_empty (fun _ h => inY_deleteMax h)
    labelY labelY_empty (fun _ h => childrenY_multiset_eq h) n

end Conjectures.BursteinA218225
end

-- ===== from sc/lean/Conjectures/BursteinA218225Series.lean =====
section
/-!
# Burstein's A218225 Enumeration Conjecture — Section 3a: Compressed Tree Recurrence and Ansatz

Compresses consecutive `B`-steps algebraically in `PowerSeries ℤ` to obtain the functional
recurrence for `U(a, m)`, constructs the formal power series `α_a, β_a`, and proves
`U(a, m) = α_a * v^(m - a) + β_a` for all `a ≤ m`.
-/

namespace Conjectures.BursteinA218225

/-- Generating series of descendants of `A(a, m)`. -/
noncomputable def U (a m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => (treeCount (TreeLabel.A a m) k : ℤ)

/-- Generating series of descendants of `B(a, m)`. -/
noncomputable def W (a m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => (treeCount (TreeLabel.B a m) k : ℤ)

/-- Geometric series `v = (1 - X)⁻¹ = ∑_{k ≥ 0} X^k` in `PowerSeries ℤ`. -/
noncomputable def vSeries : PowerSeries ℤ :=
  PowerSeries.mk fun _ => 1

/-- Coefficient `[X^m] (vSeries ^ d)`. -/
noncomputable def vPowCoeff (d m : ℕ) : ℤ :=
  PowerSeries.coeff m (vSeries ^ d)

theorem one_sub_X_mul_vSeries :
    (1 - PowerSeries.X) * vSeries = 1 := by
  ext n
  cases n with
  | zero =>
    simp [sub_mul, vSeries]
  | succ k =>
    simp [sub_mul, PowerSeries.coeff_succ_X_mul, vSeries]

theorem X_mul_vSeries :
    PowerSeries.X * vSeries = vSeries - 1 := by
  have h := one_sub_X_mul_vSeries
  rw [sub_mul, one_mul] at h
  calc PowerSeries.X * vSeries = vSeries - (vSeries - PowerSeries.X * vSeries) := by ring
    _ = vSeries - 1 := by rw [h]

theorem X_mul_sum_vSeries_pow (d : ℕ) :
    PowerSeries.X * ∑ j ∈ Finset.range d, vSeries ^ (j + 1) = vSeries ^ d - 1 := by
  induction d with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ', ← mul_assoc, X_mul_vSeries]
    ring

private theorem list_sum_map_range' (s l : ℕ) (f : ℕ → ℤ) :
    ((List.range' s l).map f).sum = ∑ i ∈ Finset.Ico s (s + l), f i := by
  induction l with
  | zero =>
    simp
  | succ l ih =>
    rw [List.range'_concat, List.map_append, List.sum_append, ih]
    simp [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right s l)]

private theorem Ico_one_add_succ (a : ℕ) :
    Finset.Ico 1 (1 + (a + 1)) = Finset.Icc 1 (a + 1) := by
  ext x
  simp
  omega

private theorem Ico_succ_add_sub (a m : ℕ) :
    Finset.Ico (a + 1) ((a + 1) + (m - a)) = Finset.Icc (a + 1) m := by
  ext x
  simp
  omega

private theorem natCast_list_sum_map {α : Type*} (l : List α) (f : α → ℕ) :
    ((l.map f).sum : ℤ) = (l.map fun x => (f x : ℤ)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Direct generating-tree equation for `U(a, m)`. -/
theorem U_tree_eq (a m : ℕ) :
    U a m = 1 +
      PowerSeries.X * ∑ h ∈ Finset.Icc 1 (a + 1), U h (m + 1) +
      PowerSeries.X * ∑ m' ∈ Finset.Icc (a + 1) m, W a m' := by
  ext k
  cases k with
  | zero =>
    simp [U, treeCount]
  | succ k =>
    simp only [U, W, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte, zero_add, PowerSeries.coeff_succ_X_mul, map_sum]
    simp only [treeCount, children, List.map_append, List.sum_append, List.map_map,
      Nat.cast_add, natCast_list_sum_map]
    change ((List.range' 1 (a + 1)).map fun h => (treeCount (TreeLabel.A h (m + 1)) k : ℤ)).sum +
        ((List.range' (a + 1) (m - a)).map fun m' => (treeCount (TreeLabel.B a m') k : ℤ)).sum = _
    rw [list_sum_map_range', list_sum_map_range', Ico_one_add_succ, Ico_succ_add_sub]

/-- Direct generating-tree equation for `W(a, m)`. -/
theorem W_tree_eq (a m : ℕ) :
    W a m = 1 +
      PowerSeries.X * ∑ h ∈ Finset.Icc 1 (a + 1), U h (a + 1) +
      PowerSeries.X * ∑ m' ∈ Finset.Icc (a + 1) m, W a m' := by
  ext k
  cases k with
  | zero =>
    simp [W, treeCount]
  | succ k =>
    simp only [U, W, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte, zero_add, PowerSeries.coeff_succ_X_mul, map_sum]
    simp only [treeCount, children, List.map_append, List.sum_append, List.map_map,
      Nat.cast_add, natCast_list_sum_map]
    change ((List.range' 1 (a + 1)).map fun h => (treeCount (TreeLabel.A h (a + 1)) k : ℤ)).sum +
        ((List.range' (a + 1) (m - a)).map fun m' => (treeCount (TreeLabel.B a m') k : ℤ)).sum = _
    rw [list_sum_map_range', list_sum_map_range', Ico_one_add_succ, Ico_succ_add_sub]

private theorem vSeries_mul_one_sub_X :
    vSeries * (1 - PowerSeries.X) = 1 := by
  rw [mul_comm]
  exact one_sub_X_mul_vSeries

private theorem W_closed_form_aux (a d : ℕ) :
    W a (a + d + 1) = vSeries ^ (d + 1) *
      (1 + PowerSeries.X * ∑ h' ∈ Finset.Icc 1 (a + 1), U h' (a + 1)) := by
  induction d with
  | zero =>
    have hW := W_tree_eq a (a + 1)
    have hIcc : Finset.Icc (a + 1) (a + 1) = {a + 1} := Finset.Icc_self (a + 1)
    rw [hIcc, Finset.sum_singleton] at hW
    have hsub : (1 - PowerSeries.X) * W a (a + 1) =
        1 + PowerSeries.X * ∑ h' ∈ Finset.Icc 1 (a + 1), U h' (a + 1) := by
      rw [sub_mul, one_mul]
      exact sub_eq_of_eq_add hW
    calc W a (a + 0 + 1) = W a (a + 1) := by simp
      _ = (vSeries * (1 - PowerSeries.X)) * W a (a + 1) := by rw [vSeries_mul_one_sub_X, one_mul]
      _ = vSeries * ((1 - PowerSeries.X) * W a (a + 1)) := by rw [mul_assoc]
      _ = vSeries ^ 1 * (1 + PowerSeries.X * ∑ h' ∈ Finset.Icc 1 (a + 1), U h' (a + 1)) := by
          rw [hsub, pow_one]
  | succ d ih =>
    have hW1 := W_tree_eq a (a + (d + 1) + 1)
    have hW0 := W_tree_eq a (a + d + 1)
    have hsum : ∑ m' ∈ Finset.Icc (a + 1) (a + (d + 1) + 1), W a m' =
        (∑ m' ∈ Finset.Icc (a + 1) (a + d + 1), W a m') + W a (a + (d + 1) + 1) := by
      rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega]
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hsum, mul_add] at hW1
    have hW1' : W a (a + (d + 1) + 1) = W a (a + d + 1) + PowerSeries.X * W a (a + (d + 1) + 1) := by
      conv_lhs => rw [hW1]
      rw [hW0]
      ring
    have hsub : (1 - PowerSeries.X) * W a (a + (d + 1) + 1) = W a (a + d + 1) := by
      rw [sub_mul, one_mul]
      exact sub_eq_of_eq_add hW1'
    calc W a (a + (d + 1) + 1)
        = (vSeries * (1 - PowerSeries.X)) * W a (a + (d + 1) + 1) := by
          rw [vSeries_mul_one_sub_X, one_mul]
      _ = vSeries * ((1 - PowerSeries.X) * W a (a + (d + 1) + 1)) := by rw [mul_assoc]
      _ = vSeries * W a (a + d + 1) := by rw [hsub]
      _ = vSeries ^ (d + 1 + 1) *
            (1 + PowerSeries.X * ∑ h' ∈ Finset.Icc 1 (a + 1), U h' (a + 1)) := by
          rw [ih, ← mul_assoc, ← pow_succ']

/-- Closed form for `W(a, m)` in terms of `vSeries` and `U`. -/
theorem W_closed_form (a m : ℕ) (h : a < m) :
    W a m = vSeries ^ (m - a) *
      (1 + PowerSeries.X * ∑ h' ∈ Finset.Icc 1 (a + 1), U h' (a + 1)) := by
  have hm : m = a + (m - a - 1) + 1 := by omega
  have hd : m - a = (m - a - 1) + 1 := by omega
  conv_lhs => rw [hm]
  rw [hd]
  exact W_closed_form_aux a (m - a - 1)

/-- Compressed recurrence for `U(a, m)` (`PROOF.md` lines 46–48). -/
theorem U_compressed_eq (a m : ℕ) (h : a ≤ m) :
    U a m = vSeries ^ (m - a) +
      PowerSeries.X * ∑ h' ∈ Finset.Icc 1 (a + 1), U h' (m + 1) +
      PowerSeries.X * (vSeries ^ (m - a) - 1) *
        ∑ h' ∈ Finset.Icc 1 (a + 1), U h' (a + 1) := by
  rw [U_tree_eq a m]
  set C : PowerSeries ℤ := 1 + PowerSeries.X * ∑ h' ∈ Finset.Icc 1 (a + 1), U h' (a + 1)
  have hsumW : ∑ m' ∈ Finset.Icc (a + 1) m, W a m' =
      (∑ j ∈ Finset.range (m - a), vSeries ^ (j + 1)) * C := by
    calc ∑ m' ∈ Finset.Icc (a + 1) m, W a m'
        = ∑ m' ∈ Finset.Icc (a + 1) m, vSeries ^ (m' - a) * C := by
          refine Finset.sum_congr rfl fun m' hm' => ?_
          have ham' : a < m' := by
            have := (Finset.mem_Icc.1 hm').1
            omega
          exact W_closed_form a m' ham'
      _ = (∑ m' ∈ Finset.Icc (a + 1) m, vSeries ^ (m' - a)) * C := by
          rw [Finset.sum_mul]
      _ = (∑ j ∈ Finset.range (m - a), vSeries ^ (j + 1)) * C := by
          congr 1
          refine (Finset.sum_bij (fun j _ => a + 1 + j) ?_ ?_ ?_ ?_).symm
          · intro j hj
            rw [Finset.mem_range] at hj
            rw [Finset.mem_Icc]
            omega
          · intro j₁ _ j₂ _ heq
            omega
          · intro m' hm'
            rw [Finset.mem_Icc] at hm'
            exact ⟨m' - (a + 1), Finset.mem_range.2 (by omega), by omega⟩
          · intro j _
            congr 1
            omega
  rw [hsumW, ← mul_assoc, X_mul_sum_vSeries_pow (m - a)]
  simp only [C]
  ring

/-! ## Formal Series `α_a` and `β_a` -/

/-- Mutually recursive coefficients `(α_a(n), β_a(n))`, indexed by degree `n` first. -/
noncomputable def αβSeq (n : ℕ) : (ℕ → ℤ) × (ℕ → ℤ) :=
  Nat.strongRecOn (motive := fun _ => (ℕ → ℤ) × (ℕ → ℤ)) n fun n ih =>
    match n with
    | 0 => (fun _ => 1, fun _ => 0)
    | n + 1 =>
      let βNext : ℕ → ℤ := fun a =>
        - ∑ h ∈ Finset.Icc 1 (a + 1),
            ∑ k ∈ Finset.range (n + 1),
              (if hk : k < n + 1 then (ih k hk).1 h else 0) * vPowCoeff (a + 1 - h) (n - k)
      let αNext : ℕ → ℤ := fun a =>
        - 2 * βNext a + ∑ h ∈ Finset.Icc 1 (a + 1), (ih n (Nat.lt_succ_self n)).2 h
      (αNext, βNext)

noncomputable def αSeries (a : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (αβSeq n).1 a

noncomputable def βSeries (a : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (αβSeq n).2 a

private theorem αβSeq_zero : αβSeq 0 = (fun _ => 1, fun _ => 0) := by
  rw [αβSeq, Nat.strongRecOn, WellFounded.fix_eq]

private theorem αβSeq_succ_snd (n a : ℕ) :
    (αβSeq (n + 1)).2 a =
      - ∑ h ∈ Finset.Icc 1 (a + 1),
          ∑ k ∈ Finset.range (n + 1),
            (αβSeq k).1 h * vPowCoeff (a + 1 - h) (n - k) := by
  conv_lhs => rw [αβSeq, Nat.strongRecOn, WellFounded.fix_eq]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range.1 hk, ↓reduceDIte]
  rfl

private theorem αβSeq_succ_fst (n a : ℕ) :
    (αβSeq (n + 1)).1 a =
      - 2 * (αβSeq (n + 1)).2 a + ∑ h ∈ Finset.Icc 1 (a + 1), (αβSeq n).2 h := by
  conv_lhs => rw [αβSeq, Nat.strongRecOn, WellFounded.fix_eq]
  dsimp only
  rw [αβSeq_succ_snd]
  refine congrArg₂ (· + ·) ?_ rfl
  refine congrArg (-2 * ·) (congrArg (- ·) ?_)
  refine Finset.sum_congr rfl fun h _ => ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range.1 hk, ↓reduceDIte]
  rfl

theorem αSeries_constantCoeff (a : ℕ) : PowerSeries.constantCoeff (αSeries a) = 1 := by
  simp [αSeries, αβSeq_zero]

theorem βSeries_constantCoeff (a : ℕ) : PowerSeries.constantCoeff (βSeries a) = 0 := by
  simp [βSeries, αβSeq_zero]

/-- Recurrence `β_a = -X * ∑_{h=1}^{a+1} α_h * v^{a+1-h}` (`PROOF.md` lines 53–54). -/
theorem βSeries_eq (a : ℕ) :
    βSeries a = - PowerSeries.X *
      ∑ h ∈ Finset.Icc 1 (a + 1), αSeries h * vSeries ^ (a + 1 - h) := by
  ext n
  cases n with
  | zero =>
    simp [βSeries, αβSeq_zero]
  | succ n =>
    rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, map_sum]
    simp only [βSeries, PowerSeries.coeff_mk, αβSeq_succ_snd]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (αSeries h) * PowerSeries.coeff j (vSeries ^ (a + 1 - h)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [αSeries, vPowCoeff]

/-- Recurrence `α_a = 1 - 2 β_a + X * ∑_{h=1}^{a+1} β_h` (`PROOF.md` line 55). -/
theorem αSeries_eq (a : ℕ) :
    αSeries a = 1 - 2 * βSeries a +
      PowerSeries.X * ∑ h ∈ Finset.Icc 1 (a + 1), βSeries h := by
  ext n
  cases n with
  | zero =>
    simp [αSeries, βSeries, αβSeq_zero]
  | succ n =>
    rw [two_mul]
    simp only [αSeries, βSeries, PowerSeries.coeff_mk, map_add, map_sub, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte, zero_sub, PowerSeries.coeff_succ_X_mul, map_sum, αβSeq_succ_fst]
    ring

/-- The ansatz `α_a * v^{m - a} + β_a` satisfies the compressed recurrence for `U`. -/
theorem ansatz_satisfies_U_eq (a m : ℕ) (h : a ≤ m) :
    αSeries a * vSeries ^ (m - a) + βSeries a =
      vSeries ^ (m - a) +
      PowerSeries.X * ∑ h' ∈ Finset.Icc 1 (a + 1),
        (αSeries h' * vSeries ^ (m + 1 - h') + βSeries h') +
      PowerSeries.X * (vSeries ^ (m - a) - 1) *
        ∑ h' ∈ Finset.Icc 1 (a + 1),
          (αSeries h' * vSeries ^ (a + 1 - h') + βSeries h') := by
  set S : PowerSeries ℤ := ∑ h' ∈ Finset.Icc 1 (a + 1), αSeries h' * vSeries ^ (a + 1 - h')
  set T : PowerSeries ℤ := ∑ h' ∈ Finset.Icc 1 (a + 1), βSeries h'
  have hS : PowerSeries.X * S = - βSeries a := by
    have hβ := βSeries_eq a
    rw [neg_mul] at hβ
    calc PowerSeries.X * S = - (-(PowerSeries.X * S)) := by ring
      _ = - βSeries a := by rw [← hβ]
  have hT : PowerSeries.X * T = αSeries a - 1 + 2 * βSeries a := by
    have hα := αSeries_eq a
    calc PowerSeries.X * T = (1 - 2 * βSeries a + PowerSeries.X * T) - 1 + 2 * βSeries a := by ring
      _ = αSeries a - 1 + 2 * βSeries a := by rw [← hα]
  have hsum1 : ∑ h' ∈ Finset.Icc 1 (a + 1),
      (αSeries h' * vSeries ^ (m + 1 - h') + βSeries h') = S * vSeries ^ (m - a) + T := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun h' hh' => ?_
    have hh'le : h' ≤ a + 1 := (Finset.mem_Icc.1 hh').2
    rw [mul_assoc, ← pow_add, show (a + 1 - h') + (m - a) = m + 1 - h' by omega]
  have hsum2 : ∑ h' ∈ Finset.Icc 1 (a + 1),
      (αSeries h' * vSeries ^ (a + 1 - h') + βSeries h') = S + T :=
    Finset.sum_add_distrib
  rw [hsum1, hsum2]
  calc αSeries a * vSeries ^ (m - a) + βSeries a
      = vSeries ^ (m - a) + (αSeries a - 1 + 2 * βSeries a) * vSeries ^ (m - a) +
          (2 * vSeries ^ (m - a) - 1) * (- βSeries a) := by ring
    _ = vSeries ^ (m - a) + (PowerSeries.X * T) * vSeries ^ (m - a) +
          (2 * vSeries ^ (m - a) - 1) * (PowerSeries.X * S) := by rw [hT, hS]
    _ = vSeries ^ (m - a) + PowerSeries.X * (S * vSeries ^ (m - a) + T) +
          PowerSeries.X * (vSeries ^ (m - a) - 1) * (S + T) := by ring

/-- Uniqueness of solutions to the compressed `U` recurrence (coefficient by coefficient). -/
theorem U_eq_unique (F G : ℕ → ℕ → PowerSeries ℤ)
    (hF : ∀ a m, a ≤ m →
      F a m = vSeries ^ (m - a) +
        PowerSeries.X * ∑ h' ∈ Finset.Icc 1 (a + 1), F h' (m + 1) +
        PowerSeries.X * (vSeries ^ (m - a) - 1) *
          ∑ h' ∈ Finset.Icc 1 (a + 1), F h' (a + 1))
    (hG : ∀ a m, a ≤ m →
      G a m = vSeries ^ (m - a) +
        PowerSeries.X * ∑ h' ∈ Finset.Icc 1 (a + 1), G h' (m + 1) +
        PowerSeries.X * (vSeries ^ (m - a) - 1) *
          ∑ h' ∈ Finset.Icc 1 (a + 1), G h' (a + 1)) :
    ∀ a m, a ≤ m → F a m = G a m := by
  have hcoeff : ∀ n : ℕ, ∀ a m, a ≤ m →
      PowerSeries.coeff n (F a m) = PowerSeries.coeff n (G a m) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a m ham
      rw [hF a m ham, hG a m ham]
      cases n with
      | zero =>
        simp [mul_assoc]
      | succ n =>
        simp only [map_add, mul_assoc, PowerSeries.coeff_succ_X_mul]
        congr 1
        · congr 1
          simp only [map_sum]
          refine Finset.sum_congr rfl fun h' hh' => ?_
          have hh'le : h' ≤ a + 1 := (Finset.mem_Icc.1 hh').2
          exact ih n (Nat.lt_succ_self n) h' (m + 1) (by omega)
        · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          congr 1
          simp only [map_sum]
          refine Finset.sum_congr rfl fun h' hh' => ?_
          have hh'le : h' ≤ a + 1 := (Finset.mem_Icc.1 hh').2
          have hp2 : p.2 < n + 1 := by
            have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
            omega
          exact ih p.2 hp2 h' (a + 1) hh'le
  intro a m ham
  ext n
  exact hcoeff n a m ham

/-- Exact ansatz identity `U(a, m) = α_a * v^{m - a} + β_a`. -/
theorem U_eq_ansatz (a m : ℕ) (h : a ≤ m) :
    U a m = αSeries a * vSeries ^ (m - a) + βSeries a :=
  U_eq_unique U (fun a m => αSeries a * vSeries ^ (m - a) + βSeries a)
    U_compressed_eq ansatz_satisfies_U_eq a m h

end Conjectures.BursteinA218225
end

-- ===== from sc/lean/Conjectures/BursteinA218225Kernel.lean =====
section
/-!
# Burstein's A218225 Enumeration Conjecture — Section 3b: Kernel Method and Cubic Equation

Evaluates `P_tree = U(0, 0) - 1` entirely within `PowerSeries ℤ` and `PowerSeries (PowerSeries ℤ)`
(no Laurent series required), using an explicit finite-sum `AlgHom` substitution `evalAt`,
and proves uniqueness of the formal cubic solution.
-/

namespace Conjectures.BursteinA218225

/-- Bivariate series `α(u) = ∑_{a ≥ 0} α_a u^a` in `PowerSeries (PowerSeries ℤ)`. -/
noncomputable def αu : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk αSeries

/-- Bivariate series `β(u) = ∑_{a ≥ 0} β_a u^a` in `PowerSeries (PowerSeries ℤ)`. -/
noncomputable def βu : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk βSeries

/-- The catalytic kernel `K(u)` in `PowerSeries (PowerSeries ℤ)`. -/
noncomputable def kernelU : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.X ^ 2 * (1 - PowerSeries.X) * (PowerSeries.C vSeries * PowerSeries.X - 1) +
  2 * PowerSeries.C PowerSeries.X * PowerSeries.X * (1 - PowerSeries.X) -
  PowerSeries.C (PowerSeries.X ^ 2)

/-- The cubic factor `u^3 + (2x - 2)u^2 + (1 - x)u + (x^2 - x)` in `PowerSeries (PowerSeries ℤ)`. -/
noncomputable def cubicU : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.X ^ 3 +
  PowerSeries.C (2 * PowerSeries.X - 2) * PowerSeries.X ^ 2 +
  PowerSeries.C (1 - PowerSeries.X) * PowerSeries.X +
  PowerSeries.C (PowerSeries.X ^ 2 - PowerSeries.X)

/-- Nonempty generating series of the abstract generating tree: `P = U(0, 0) - 1`. -/
noncomputable def P_tree : PowerSeries ℤ :=
  U 0 0 - 1

private theorem coeff_X_mul_succ {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, n)]
  · simp [PowerSeries.coeff_X]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have ha : a ≠ 1 := by
      intro h1
      subst h1
      exact hne (Prod.ext rfl (by omega))
    simp [PowerSeries.coeff_X, ha]
  · intro hmem
    exact False.elim (hmem (Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)))

private theorem coeff_X_mul_zero {R : Type*} [CommRing R] (f : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  simp [PowerSeries.coeff_mul]

private theorem coeff_two_mul {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (2 * f) = 2 * PowerSeries.coeff n f := by
  rw [two_mul, map_add, two_mul]

private theorem coeff_pow_eq_zero_of_lt {s : PowerSeries ℤ}
    (hs : PowerSeries.constantCoeff s = 0) :
    ∀ {k n : ℕ}, n < k → PowerSeries.coeff n (s ^ k) = 0 := by
  intro k
  induction k with
  | zero =>
    intro n hn
    omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb : b = 0
    · subst hb
      simp [hs]
    · rw [ih (by omega : a < k), zero_mul]

private theorem coeff_mul_pow_eq_zero_of_lt {s : PowerSeries ℤ}
    (hs : PowerSeries.constantCoeff s = 0) (a : PowerSeries ℤ) {k n : ℕ} (hk : n < k) :
    PowerSeries.coeff n (a * s ^ k) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [coeff_pow_eq_zero_of_lt hs (by omega : j < k), mul_zero]

private theorem evalAt_sum_extend {s : PowerSeries ℤ}
    (hs : PowerSeries.constantCoeff s = 0) (f : PowerSeries (PowerSeries ℤ))
    {n N : ℕ} (hN : n ≤ N) :
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k f * s ^ k) =
    ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff n (PowerSeries.coeff k f * s ^ k) := by
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  rw [Finset.mem_range] at hk
  exact coeff_mul_pow_eq_zero_of_lt hs _ (by omega)

/-- Explicit ring homomorphism evaluation `f ↦ f(s)` on `PowerSeries (PowerSeries ℤ)`
for any `s : PowerSeries ℤ` with zero constant term, via finite coefficient sums. -/
noncomputable def evalAt (s : PowerSeries ℤ) (hs : PowerSeries.constantCoeff s = 0) :
    PowerSeries (PowerSeries ℤ) →+* PowerSeries ℤ where
  toFun f := PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k f * s ^ k)
  map_one' := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rw [Finset.sum_eq_single 0]
    · simp [PowerSeries.coeff_one]
    · intro k _ hk
      simp [hk]
    · intro h0
      exact False.elim (h0 (Finset.mem_range.2 (Nat.zero_lt_succ n)))
  map_mul' := by
    intro f g
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    let F : ℕ × ℕ → ℤ := fun p =>
      PowerSeries.coeff n ((PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * s ^ (p.1 + p.2))
    have hR :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (∑ i ∈ Finset.range (p.1 + 1), PowerSeries.coeff p.1 (PowerSeries.coeff i f * s ^ i)) *
          (∑ j ∈ Finset.range (p.2 + 1), PowerSeries.coeff p.2 (PowerSeries.coeff j g * s ^ j)) =
        ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F p := by
      calc
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              (∑ i ∈ Finset.range (n + 1), PowerSeries.coeff p.1 (PowerSeries.coeff i f * s ^ i)) *
              (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff p.2 (PowerSeries.coeff j g * s ^ j)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            rw [evalAt_sum_extend hs f (N := n) (by omega),
              evalAt_sum_extend hs g (N := n) (by omega)]
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
                PowerSeries.coeff p.1 (PowerSeries.coeff i f * s ^ i) *
                PowerSeries.coeff p.2 (PowerSeries.coeff j g * s ^ j) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
                PowerSeries.coeff p.1 (PowerSeries.coeff i f * s ^ i) *
                PowerSeries.coeff p.2 (PowerSeries.coeff j g * s ^ j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), F (i, j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← PowerSeries.coeff_mul]
            dsimp [F]
            congr 1
            rw [pow_add]
            ring
        _ = ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F p := by
            rw [Finset.sum_product]
    have hL :
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k (f * g) * s ^ k) =
        ∑ k ∈ Finset.range (n + 1), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, F q := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PowerSeries.coeff_mul k f g, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      dsimp [F]
      rw [hq]
    rw [hL, hR]
    have hfilt :
        ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F p =
        ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n), F p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      rw [Finset.mem_filter] at hnot
      have hgt : n < p.1 + p.2 := by
        have : ¬ p.1 + p.2 ≤ n := fun hle => hnot ⟨hp, hle⟩
        omega
      exact coeff_mul_pow_eq_zero_of_lt hs _ hgt
    rw [hfilt, ← Finset.sum_sigma (Finset.range (n + 1)) (fun k => Finset.HasAntidiagonal.antidiagonal k)
      (fun x => F x.2)]
    refine Finset.sum_nbij (fun x => x.2) ?_ ?_ ?_ ?_
    · rintro ⟨k, ⟨i, j⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨k₁, q₁⟩ h₁ ⟨k₂, q₂⟩ h₂ hEq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h₁ h₂
      dsimp at hEq
      subst hEq
      have hk : k₁ = k₂ := by rw [← h₁.2, ← h₂.2]
      subst hk
      rfl
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨p.1 + p.2, p⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · intro _ _
      rfl
  map_zero' := by
    apply PowerSeries.ext
    intro n
    simp
  map_add' := by
    intro f g
    apply PowerSeries.ext
    intro n
    simp [add_mul, Finset.sum_add_distrib]

theorem evalAt_X (s : PowerSeries ℤ) (hs : PowerSeries.constantCoeff s = 0) :
    evalAt s hs PowerSeries.X = s := by
  apply PowerSeries.ext
  intro n
  simp only [evalAt, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp [hs]
  | succ n =>
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro k _ hk
      simp [PowerSeries.coeff_X, hk]
    · intro h1
      exact False.elim (h1 (Finset.mem_range.2 (by omega)))

theorem evalAt_C (s : PowerSeries ℤ) (hs : PowerSeries.constantCoeff s = 0) (c : PowerSeries ℤ) :
    evalAt s hs (PowerSeries.C c) = c := by
  apply PowerSeries.ext
  intro n
  simp only [evalAt, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C]
  · intro k _ hk
    simp [PowerSeries.coeff_C, hk]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.2 (Nat.zero_lt_succ n)))

/-! ## Bivariate Kernel Equations -/

theorem β_diff_eq (a : ℕ) :
    βSeries (a + 1) - vSeries * βSeries a = - PowerSeries.X * αSeries (a + 2) := by
  rw [βSeries_eq (a + 1), βSeries_eq a]
  have hsum : ∑ h ∈ Finset.Icc 1 (a + 2), αSeries h * vSeries ^ (a + 2 - h) =
      (∑ h ∈ Finset.Icc 1 (a + 1), αSeries h * vSeries ^ (a + 2 - h)) +
        αSeries (a + 2) * vSeries ^ (a + 2 - (a + 2)) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ a + 2)]
  rw [hsum]
  have hshift : ∑ h ∈ Finset.Icc 1 (a + 1), αSeries h * vSeries ^ (a + 2 - h) =
      vSeries * ∑ h ∈ Finset.Icc 1 (a + 1), αSeries h * vSeries ^ (a + 1 - h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [Finset.mem_Icc] at hh
    have hpow : a + 2 - h = (a + 1 - h) + 1 := by omega
    rw [hpow, pow_succ]
    ring
  rw [hshift, Nat.sub_self, pow_zero, mul_one]
  ring

theorem α_diff_eq (a : ℕ) :
    (αSeries (a + 1) + 2 * βSeries (a + 1)) - (αSeries a + 2 * βSeries a) =
      PowerSeries.X * βSeries (a + 2) := by
  have h1 := αSeries_eq (a + 1)
  have h0 := αSeries_eq a
  have hsum : ∑ h ∈ Finset.Icc 1 (a + 2), βSeries h =
      (∑ h ∈ Finset.Icc 1 (a + 1), βSeries h) + βSeries (a + 2) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ a + 2)]
  rw [show a + 1 + 1 = a + 2 from rfl, hsum] at h1
  linear_combination h1 - h0

theorem βu_eq :
    PowerSeries.X * (1 - PowerSeries.C vSeries * PowerSeries.X) * βu =
      - PowerSeries.C PowerSeries.X * (αu - PowerSeries.C (αSeries 0)) := by
  have hL : PowerSeries.X * (1 - PowerSeries.C vSeries * PowerSeries.X) * βu =
      PowerSeries.X * βu - PowerSeries.C vSeries * (PowerSeries.X * (PowerSeries.X * βu)) := by
    ring
  have hR : - PowerSeries.C PowerSeries.X * (αu - PowerSeries.C (αSeries 0)) =
      PowerSeries.C (- PowerSeries.X) * (αu - PowerSeries.C (αSeries 0)) := by
    rw [map_neg]
  rw [hL, hR]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [αu, βu]
  | succ n =>
    cases n with
    | zero =>
      rw [map_sub, coeff_X_mul_succ, PowerSeries.coeff_C_mul, coeff_X_mul_succ, coeff_X_mul_zero,
        PowerSeries.coeff_C_mul, map_sub]
      simp only [αu, βu, PowerSeries.coeff_mk, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
        sub_zero, mul_zero]
      have h0 := βSeries_eq 0
      simpa using h0
    | succ a =>
      rw [map_sub, coeff_X_mul_succ, PowerSeries.coeff_C_mul, coeff_X_mul_succ, coeff_X_mul_succ,
        PowerSeries.coeff_C_mul, map_sub]
      simp only [αu, βu, PowerSeries.coeff_mk, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
        sub_zero]
      exact β_diff_eq a

theorem αu_eq :
    PowerSeries.X * (1 - PowerSeries.X) * (αu + 2 * βu) =
      PowerSeries.X + PowerSeries.C PowerSeries.X * (βu - PowerSeries.C (βSeries 0)) := by
  have hL : PowerSeries.X * (1 - PowerSeries.X) * (αu + 2 * βu) =
      PowerSeries.X * (αu + 2 * βu) - PowerSeries.X * (PowerSeries.X * (αu + 2 * βu)) := by
    ring
  rw [hL]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [αu, βu]
  | succ n =>
    cases n with
    | zero =>
      rw [map_sub, coeff_X_mul_succ, coeff_X_mul_succ, coeff_X_mul_zero, map_add, map_add,
        PowerSeries.coeff_C_mul, map_sub, coeff_two_mul]
      simp only [αu, βu, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_X,
        Nat.succ_ne_zero, ↓reduceIte, sub_zero]
      have h0 := αSeries_eq 0
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton] at h0
      linear_combination h0
    | succ a =>
      rw [map_sub, coeff_X_mul_succ, coeff_X_mul_succ, coeff_X_mul_succ, map_add, map_add, map_add,
        PowerSeries.coeff_C_mul, map_sub, coeff_two_mul, coeff_two_mul]
      have hne : a + 2 ≠ 1 := by omega
      simp only [αu, βu, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_X,
        Nat.succ_ne_zero, hne, ↓reduceIte, sub_zero, zero_add]
      exact α_diff_eq a

theorem kernel_eq :
    kernelU * βu =
      PowerSeries.C PowerSeries.X * PowerSeries.X -
      PowerSeries.C (PowerSeries.X ^ 2 * βSeries 0) -
      PowerSeries.C PowerSeries.X * PowerSeries.X * (1 - PowerSeries.X) *
        PowerSeries.C (αSeries 0) := by
  have hα := αu_eq
  have hβ := βu_eq
  unfold kernelU
  rw [map_mul, map_pow]
  linear_combination PowerSeries.C PowerSeries.X * hα - PowerSeries.X * (1 - PowerSeries.X) * hβ

theorem kernel_factorization :
    PowerSeries.C (PowerSeries.X - 1) * kernelU =
      (PowerSeries.X - PowerSeries.C PowerSeries.X) * cubicU := by
  have hv : (PowerSeries.C PowerSeries.X - 1) * PowerSeries.C vSeries = -1 := by
    have h1 := one_sub_X_mul_vSeries
    have h2 : (PowerSeries.X - 1) * vSeries = -1 := by linear_combination -h1
    have h3 := congrArg (PowerSeries.C (R := PowerSeries ℤ)) h2
    simpa [map_mul, map_sub, map_one, map_neg] using h3
  unfold kernelU cubicU
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
  linear_combination PowerSeries.X ^ 3 * (1 - PowerSeries.X) * hv

/-! ## Formal Root `r(x)` and Cubic Equation for `P_tree` -/

private noncomputable def rSeq : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (if n = 0 then -1 else 0) +
    rSeq (n + 1) +
    2 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
      (if _ : p.1 < n + 2 then rSeq p.1 else 0) * (if _ : p.2 < n + 2 then rSeq p.2 else 0) -
    2 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
      (if _ : p.1 < n + 2 then rSeq p.1 else 0) * (if _ : p.2 < n + 2 then rSeq p.2 else 0) -
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
        (if _ : q.1 < n + 2 then rSeq q.1 else 0) * (if _ : q.2 < n + 2 then rSeq q.2 else 0)) *
      (if _ : p.2 < n + 2 then rSeq p.2 else 0)

private theorem rSeq_zero : rSeq 0 = 0 := by rw [rSeq]

private theorem rSeq_one : rSeq 1 = 1 := by rw [rSeq]

private theorem rSeq_succ_succ (n : ℕ) :
    rSeq (n + 2) =
      (if n = 0 then -1 else 0) +
      rSeq (n + 1) +
      2 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), rSeq p.1 * rSeq p.2 -
      2 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), rSeq p.1 * rSeq p.2 -
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, rSeq q.1 * rSeq q.2) * rSeq p.2 := by
  have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
      (if _ : p.1 < n + 2 then rSeq p.1 else 0) * (if _ : p.2 < n + 2 then rSeq p.2 else 0) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), rSeq p.1 * rSeq p.2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · simp [hp1, rSeq_zero]
    · by_cases hp2 : p.2 = 0
      · simp [hp2, rSeq_zero]
      · have hlt1 : p.1 < n + 2 := by omega
        have hlt2 : p.2 < n + 2 := by omega
        simp [hlt1, hlt2]
  have h3 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
      (if _ : p.1 < n + 2 then rSeq p.1 else 0) * (if _ : p.2 < n + 2 then rSeq p.2 else 0) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), rSeq p.1 * rSeq p.2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hlt1 : p.1 < n + 2 := by omega
    have hlt2 : p.2 < n + 2 := by omega
    simp [hlt1, hlt2]
  have h4 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
        (if _ : q.1 < n + 2 then rSeq q.1 else 0) * (if _ : q.2 < n + 2 then rSeq q.2 else 0)) *
      (if _ : p.2 < n + 2 then rSeq p.2 else 0) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, rSeq q.1 * rSeq q.2) * rSeq p.2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · simp [hp1, rSeq_zero]
    · by_cases hp2 : p.2 = 0
      · simp [hp2, rSeq_zero]
      · have hlt2 : p.2 < n + 2 := by omega
        have hlt1 : p.1 < n + 2 := by omega
        simp only [hlt2, ↓reduceDIte]
        congr 1
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        have hq1 : q.1 < n + 2 := by omega
        have hq2 : q.2 < n + 2 := by omega
        simp [hq1, hq2]
  conv_lhs => rw [rSeq]
  rw [h2, h3, h4]

/-- Existence of the formal power series root `r = x + 2x^2 + ⋯` of `cubicU` with `r ≠ x`. -/
theorem r_exists :
    ∃ r : PowerSeries ℤ,
      PowerSeries.constantCoeff r = 0 ∧
      r ^ 3 + (2 * PowerSeries.X - 2) * r ^ 2 + (1 - PowerSeries.X) * r +
        (PowerSeries.X ^ 2 - PowerSeries.X) = 0 ∧
      r ≠ PowerSeries.X := by
  let r : PowerSeries ℤ := PowerSeries.mk rSeq
  have hr0 : PowerSeries.constantCoeff r = 0 := by
    simpa [r] using rSeq_zero
  have hr1 : PowerSeries.coeff 1 r = 1 := by
    simpa [r] using rSeq_one
  have hr_fix : r = PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X * r +
      2 * r ^ 2 - 2 * (PowerSeries.X * r ^ 2) - r ^ 3 := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      simp [r, rSeq_zero, pow_succ]
    | succ n =>
      cases n with
      | zero =>
        have hr2_0 : PowerSeries.coeff 0 (r ^ 2) = 0 := by
          simp [pow_two, hr0]
        have hr2_1 : PowerSeries.coeff 1 (r ^ 2) = 0 :=
          coeff_pow_eq_zero_of_lt hr0 (by omega)
        have hr3_1 : PowerSeries.coeff 1 (r ^ 3) = 0 :=
          coeff_pow_eq_zero_of_lt hr0 (by omega)
        rw [map_sub, map_sub, map_add, map_add, map_sub, coeff_X_mul_succ, coeff_two_mul,
          coeff_two_mul, coeff_X_mul_succ]
        simp only [PowerSeries.coeff_X, PowerSeries.coeff_X_pow, hr1, hr2_0, hr2_1, hr3_1]
        have h0' : PowerSeries.coeff 0 r = 0 := by
          simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hr0
        rw [h0']
        norm_num
      | succ n =>
        have hX : PowerSeries.coeff (n + 2) (PowerSeries.X : PowerSeries ℤ) = 0 := by
          rw [PowerSeries.coeff_X]
          simp
        have hX2 : PowerSeries.coeff (n + 2) ((PowerSeries.X : PowerSeries ℤ) ^ 2) =
            if n = 0 then 1 else 0 := by
          rw [PowerSeries.coeff_X_pow]
          by_cases hn : n = 0 <;> simp [hn]
        have hr2 : ∀ m, PowerSeries.coeff m (r ^ 2) =
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, rSeq p.1 * rSeq p.2 := by
          intro m
          rw [pow_two, PowerSeries.coeff_mul]
          simp [r]
        have hr3 : PowerSeries.coeff (n + 2) (r ^ 3) =
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
              (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, rSeq q.1 * rSeq q.2) * rSeq p.2 := by
          rw [show r ^ 3 = r ^ 2 * r by ring, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hr2 p.1]
          simp [r]
        rw [map_sub, map_sub, map_add, map_add, map_sub, coeff_X_mul_succ, coeff_two_mul,
          coeff_two_mul, coeff_X_mul_succ]
        rw [hX, hX2, hr2 (n + 2), hr2 (n + 1), hr3]
        simp only [r, PowerSeries.coeff_mk]
        rw [rSeq_succ_succ n]
        by_cases hn : n = 0 <;> simp [hn]
  have hrcub : r ^ 3 + (2 * PowerSeries.X - 2) * r ^ 2 + (1 - PowerSeries.X) * r +
      (PowerSeries.X ^ 2 - PowerSeries.X) = 0 := by
    linear_combination hr_fix
  have hr2_val : rSeq 2 = 2 := by
    rw [rSeq_succ_succ 0]
    simp [Finset.Nat.sum_antidiagonal_succ, rSeq_zero, rSeq_one]
  have hrne : r ≠ PowerSeries.X := by
    intro hEq
    have h2 := congrArg (PowerSeries.coeff 2) hEq
    simp only [r, PowerSeries.coeff_mk, hr2_val, PowerSeries.coeff_X] at h2
    norm_num at h2
  exact ⟨r, hr0, hrcub, hrne⟩

private theorem X_ne_zero : (PowerSeries.X : PowerSeries ℤ) ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp [PowerSeries.coeff_X] at h1

private theorem X_sub_one_ne_zero : (PowerSeries.X - 1 : PowerSeries ℤ) ≠ 0 := by
  intro h
  have h0 := congrArg PowerSeries.constantCoeff h
  simp at h0

/-- Substituting `u = X` into the kernel identity gives `1 - β_0 = (1 - X) α_0`. -/
theorem eval_at_X_eq :
    1 - βSeries 0 = (1 - PowerSeries.X) * αSeries 0 := by
  have hker := congrArg (fun z => PowerSeries.C (PowerSeries.X - 1) * z) kernel_eq
  rw [← mul_assoc, kernel_factorization] at hker
  have hev := congrArg (evalAt PowerSeries.X (by simp)) hker
  simp only [map_mul, map_sub, map_one, evalAt_X, evalAt_C] at hev
  have h0 : (PowerSeries.X - 1) * PowerSeries.X ^ 2 *
      (1 - βSeries 0 - (1 - PowerSeries.X) * αSeries 0) = 0 := by
    linear_combination -hev
  rcases mul_eq_zero.1 h0 with hfac | hres
  · rcases mul_eq_zero.1 hfac with h1 | h2
    · exact False.elim (X_sub_one_ne_zero h1)
    · exact False.elim (pow_ne_zero 2 X_ne_zero h2)
  · linear_combination hres

/-- Substituting `u = r` into the kernel identity gives `(1 - X - r) α_0 = 1`. -/
theorem eval_at_r_eq (r : PowerSeries ℤ)
    (hr0 : PowerSeries.constantCoeff r = 0)
    (hrcub : r ^ 3 + (2 * PowerSeries.X - 2) * r ^ 2 + (1 - PowerSeries.X) * r +
      (PowerSeries.X ^ 2 - PowerSeries.X) = 0)
    (hrne : r ≠ PowerSeries.X) :
    (1 - PowerSeries.X - r) * αSeries 0 = 1 := by
  have hker := congrArg (fun z => PowerSeries.C (PowerSeries.X - 1) * z) kernel_eq
  rw [← mul_assoc, kernel_factorization] at hker
  have hev := congrArg (evalAt r hr0) hker
  have hcub_ev : evalAt r hr0 cubicU = 0 := by
    unfold cubicU
    simp only [map_add, map_mul, map_pow, evalAt_X, evalAt_C]
    exact hrcub
  simp only [map_mul, map_sub, map_one, evalAt_X, evalAt_C, hcub_ev, mul_zero, zero_mul] at hev
  have hβ0 := eval_at_X_eq
  have hfact : (PowerSeries.X - 1) * (PowerSeries.X * (r - PowerSeries.X)) *
      (1 - (1 - PowerSeries.X - r) * αSeries 0) = 0 := by
    linear_combination -hev - (PowerSeries.X - 1) * PowerSeries.X ^ 2 * hβ0
  rcases mul_eq_zero.1 hfact with hfac | hres
  · rcases mul_eq_zero.1 hfac with h1 | h2
    · exact False.elim (X_sub_one_ne_zero h1)
    · rcases mul_eq_zero.1 h2 with hX | hrX
      · exact False.elim (X_ne_zero hX)
      · exact False.elim (hrne (sub_eq_zero.1 hrX))
  · linear_combination -hres

theorem P_tree_eq_X_mul_α0 :
    P_tree = PowerSeries.X * αSeries 0 := by
  unfold P_tree
  have hu := U_eq_ansatz 0 0 le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at hu
  have hβ0 := eval_at_X_eq
  linear_combination hu - hβ0

/-- `P_tree` satisfies Chern–Fu–Lin equation (1.2) with zero constant term. -/
theorem P_tree_equation :
    PowerSeries.constantCoeff P_tree = 0 ∧
    P_tree = (1 + P_tree) * (PowerSeries.X + (1 - PowerSeries.X) * P_tree ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [P_tree_eq_X_mul_α0]
    simp
  · obtain ⟨r, hr0, hrcub, hrne⟩ := r_exists
    have hrel := eval_at_r_eq r hr0 hrcub hrne
    have hP := P_tree_eq_X_mul_α0
    have hrP : r * P_tree = (1 - PowerSeries.X) * P_tree - PowerSeries.X := by
      linear_combination -(PowerSeries.X * hrel) - (1 - PowerSeries.X - r) * hP
    have hmul : PowerSeries.X ^ 2 *
        (P_tree - (1 + P_tree) * (PowerSeries.X + (1 - PowerSeries.X) * P_tree ^ 2)) = 0 := by
      linear_combination
        P_tree ^ 3 * hrcub -
        ((r * P_tree) ^ 2 + (r * P_tree) * ((1 - PowerSeries.X) * P_tree - PowerSeries.X) +
          ((1 - PowerSeries.X) * P_tree - PowerSeries.X) ^ 2 +
          (2 * PowerSeries.X - 2) * P_tree *
            (r * P_tree + ((1 - PowerSeries.X) * P_tree - PowerSeries.X)) +
          (1 - PowerSeries.X) * P_tree ^ 2) * hrP
    rcases mul_eq_zero.1 hmul with hX2 | hres
    · exact False.elim (pow_ne_zero 2 X_ne_zero hX2)
    · linear_combination hres

/-- Uniqueness of the zero-constant-term solution to `Q = (1 + Q)(X + (1 - X)Q^2)`. -/
theorem cubic_solution_unique (Q₁ Q₂ : PowerSeries ℤ)
    (h10 : PowerSeries.constantCoeff Q₁ = 0)
    (h20 : PowerSeries.constantCoeff Q₂ = 0)
    (h1 : Q₁ = (1 + Q₁) * (PowerSeries.X + (1 - PowerSeries.X) * Q₁ ^ 2))
    (h2 : Q₂ = (1 + Q₂) * (PowerSeries.X + (1 - PowerSeries.X) * Q₂ ^ 2)) :
    Q₁ = Q₂ := by
  have hprod : (Q₁ - Q₂) *
      (1 - PowerSeries.X - (1 - PowerSeries.X) * (Q₁ + Q₂ + Q₁ ^ 2 + Q₁ * Q₂ + Q₂ ^ 2)) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.1 hprod with hdiff | hunit
  · exact sub_eq_zero.1 hdiff
  · have hc := congrArg PowerSeries.constantCoeff hunit
    simp [h10, h20] at hc

end Conjectures.BursteinA218225
end

-- ===== from sc/lean/Conjectures/BursteinA218225.lean =====
section
/-!
# Burstein's A218225 Enumeration Conjecture — Main Theorem

Resolves the two outstanding clauses of Burstein's 2017 conjecture (Chern–Fu–Lin,
Conjecture 1.1 and §6; OEIS A218225):
- `X = Av(2134, 42153, 24153)` and `Y = Av(2143, 42135, 24135)` are equinumerous at every length `n`;
- their common nonempty generating series `P = ∑_{n ≥ 1} |X_n| x^n = ∑_{n ≥ 1} |Y_n| x^n`
  is the unique formal power series with zero constant term satisfying
  `P = (1 + P)(x + (1 - x)P^2)`.
-/

namespace Conjectures.BursteinA218225

theorem seriesX_eq_P_tree : seriesX = P_tree := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [seriesX, P_tree, U, treeCount]
  | succ n =>
    simp [seriesX, P_tree, U, countX_eq_treeCount]

theorem seriesY_eq_P_tree : seriesY = P_tree := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [seriesY, P_tree, U, treeCount]
  | succ n =>
    simp [seriesY, P_tree, U, countY_eq_treeCount]

/-- The classes `X = Av(2134, 42153, 24153)` and `Y = Av(2143, 42135, 24135)` are
equinumerous at every length `n` (including `n = 0`). -/
theorem countX_eq_countY (n : ℕ) : countX n = countY n := by
  rw [countX_eq_treeCount, countY_eq_treeCount]

/-- The nonempty generating series of `X` satisfies Burstein / Chern–Fu–Lin's cubic equation. -/
theorem seriesX_equation :
    PowerSeries.constantCoeff seriesX = 0 ∧
    seriesX = (1 + seriesX) * (PowerSeries.X + (1 - PowerSeries.X) * seriesX ^ 2) := by
  rw [seriesX_eq_P_tree]
  exact P_tree_equation

/-- The nonempty generating series of `Y` coincides with `seriesX` and satisfies the same cubic. -/
theorem seriesY_equation :
    seriesY = seriesX ∧
    PowerSeries.constantCoeff seriesY = 0 ∧
    seriesY = (1 + seriesY) * (PowerSeries.X + (1 - PowerSeries.X) * seriesY ^ 2) := by
  refine ⟨seriesY_eq_P_tree.trans seriesX_eq_P_tree.symm, ?_⟩
  rw [seriesY_eq_P_tree]
  exact P_tree_equation

/-- Uniqueness: any formal power series with zero constant term satisfying the cubic equation
coincides with both `seriesX` and `seriesY`. -/
theorem series_unique (Q : PowerSeries ℤ)
    (h0 : PowerSeries.constantCoeff Q = 0)
    (heq : Q = (1 + Q) * (PowerSeries.X + (1 - PowerSeries.X) * Q ^ 2)) :
    Q = seriesX ∧ Q = seriesY := by
  have hX := seriesX_equation
  have hY := seriesY_equation
  exact ⟨cubic_solution_unique Q seriesX h0 hX.1 heq hX.2,
    cubic_solution_unique Q seriesY h0 hY.2.1 heq hY.2.2⟩

end Conjectures.BursteinA218225
end

open Prove2MeBursteinA218225

open scoped BigOperators


/-! ## Bridge to the Prove2Me statement (new in this port) -/

namespace BursteinBridge

theorem inX_iff (n : ℕ) (p : Equiv.Perm (Fin n)) :
    (¬ Prove2MeBursteinA218225.Contains ![2,1,3,4] p ∧
      ¬ Prove2MeBursteinA218225.Contains ![4,2,1,5,3] p ∧
      ¬ Prove2MeBursteinA218225.Contains ![2,4,1,5,3] p) ↔ Conjectures.BursteinA218225.InX p := Iff.rfl

theorem inY_iff (n : ℕ) (p : Equiv.Perm (Fin n)) :
    (¬ Prove2MeBursteinA218225.Contains ![2,1,4,3] p ∧
      ¬ Prove2MeBursteinA218225.Contains ![4,2,1,3,5] p ∧
      ¬ Prove2MeBursteinA218225.Contains ![2,4,1,3,5] p) ↔ Conjectures.BursteinA218225.InY p := Iff.rfl

theorem countX_eq (n : ℕ) : Prove2MeBursteinA218225.countX n = Conjectures.BursteinA218225.countX n := by
  classical
  unfold Prove2MeBursteinA218225.countX Conjectures.BursteinA218225.countX
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact inX_iff n p

theorem countY_eq (n : ℕ) : Prove2MeBursteinA218225.countY n = Conjectures.BursteinA218225.countY n := by
  classical
  unfold Prove2MeBursteinA218225.countY Conjectures.BursteinA218225.countY
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact inY_iff n p

theorem series_eq : Prove2MeBursteinA218225.nonemptySeries Prove2MeBursteinA218225.countX =
    Conjectures.BursteinA218225.seriesX := by
  ext n
  simp only [Prove2MeBursteinA218225.nonemptySeries, Conjectures.BursteinA218225.seriesX, PowerSeries.coeff_mk, countX_eq]

end BursteinBridge

theorem solution :
    (∀ n, countX n=countY n) ∧ Cubic (nonemptySeries countX) ∧
      (∀ F : PowerSeries ℤ, Cubic F → F=nonemptySeries countX) := by
  rw [BursteinBridge.series_eq]
  refine ⟨fun n => ?_, Conjectures.BursteinA218225.seriesX_equation, fun F hF => ?_⟩
  · rw [BursteinBridge.countX_eq, BursteinBridge.countY_eq, Conjectures.BursteinA218225.countX_eq_countY n]
  · exact (Conjectures.BursteinA218225.series_unique F hF.1 hF.2).1
