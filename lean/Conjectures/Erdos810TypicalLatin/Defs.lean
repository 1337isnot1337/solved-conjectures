import Conjectures.Erdos810TypicalLatin.Expect
import Conjectures.LatinSquareSymbolCoverage.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Definitions: rainbow selections in Latin squares and the finite template invariants

A Latin square of order `n` is an array `L : Fin n → Fin n → Fin n` with no symbol repeated in a
row or a column (`LatinSquareSymbolCoverage.IsLatin`).  The *uniform random Latin square* is the
uniform distribution on the finite set `latinSquares n` of all of them; `prob n P` is the
probability of the event `P`.

A *rectangle* is a choice of two rows `i < i'` and two columns `j < j'`.  It is *bad* if one of
its diagonals repeats a symbol, and an *intercalate* if both do.  For a set `S` of cells,
`B L S` counts the bad rectangles with all four cells in `S`, and `R L` is the largest size of a
selection in which every fully selected rectangle has four different symbols.

A *template* is a subset `F` of a product `X × Y × Z` of finite types.  With all variables
independent and uniform,
`q F = 𝔼 F(x,y,z)` and `h F = 𝔼 F(x,y,z) F(u,v,z) F(x,v,w) F(u,y,t)`.
The invariant `sigma` is the supremum of `log h / log q` over all templates with `0 < q < 1`
and `beta = 2 - 1/(sigma - 1)`; `Pn n` is the finite optimization of `LATIN-PROFILE.md`.
-/

namespace Erdos810TypicalLatin

open Finset LatinSquareSymbolCoverage

/-! ## Latin squares, rectangles and selections -/

/-- A cell of an `n × n` array: a row and a column. -/
abbrev Cell (n : ℕ) := Fin n × Fin n

/-- A rectangle `(i, i', j, j')` with rows `i < i'` and columns `j < j'`. -/
def rects (n : ℕ) : Finset (Fin n × Fin n × Fin n × Fin n) :=
  univ.filter fun r => r.1 < r.2.1 ∧ r.2.2.1 < r.2.2.2

/-- All four cells of the rectangle `r` belong to `S`. -/
def InSel {n : ℕ} (S : Finset (Cell n)) (r : Fin n × Fin n × Fin n × Fin n) : Prop :=
  (r.1, r.2.2.1) ∈ S ∧ (r.1, r.2.2.2) ∈ S ∧ (r.2.1, r.2.2.1) ∈ S ∧ (r.2.1, r.2.2.2) ∈ S

/-- The rectangle is bad: one of its two diagonals repeats a symbol. -/
def IsBad {n : ℕ} (L : Square n) (r : Fin n × Fin n × Fin n × Fin n) : Prop :=
  L r.1 r.2.2.1 = L r.2.1 r.2.2.2 ∨ L r.1 r.2.2.2 = L r.2.1 r.2.2.1

/-- The rectangle is an intercalate: both diagonals repeat a symbol. -/
def IsIntercalate {n : ℕ} (L : Square n) (r : Fin n × Fin n × Fin n × Fin n) : Prop :=
  L r.1 r.2.2.1 = L r.2.1 r.2.2.2 ∧ L r.1 r.2.2.2 = L r.2.1 r.2.2.1

/-- The four symbols of the rectangle are pairwise different. -/
def FourSymbols {n : ℕ} (L : Square n) (r : Fin n × Fin n × Fin n × Fin n) : Prop :=
  L r.1 r.2.2.1 ≠ L r.1 r.2.2.2 ∧ L r.1 r.2.2.1 ≠ L r.2.1 r.2.2.1 ∧
  L r.1 r.2.2.1 ≠ L r.2.1 r.2.2.2 ∧ L r.1 r.2.2.2 ≠ L r.2.1 r.2.2.1 ∧
  L r.1 r.2.2.2 ≠ L r.2.1 r.2.2.2 ∧ L r.2.1 r.2.2.1 ≠ L r.2.1 r.2.2.2

open Classical in
/-- `B(S)`: the number of bad rectangles with all four cells in `S`. -/
noncomputable def B {n : ℕ} (L : Square n) (S : Finset (Cell n)) : ℕ :=
  ((rects n).filter fun r => IsBad L r ∧ InSel S r).card

/-- A rainbow selection: every fully selected rectangle has four different symbols. -/
def Rainbow {n : ℕ} (L : Square n) (S : Finset (Cell n)) : Prop :=
  ∀ r ∈ rects n, InSel S r → FourSymbols L r

open Classical in
/-- `R(L)`: the largest number of cells of a rainbow selection. -/
noncomputable def R {n : ℕ} (L : Square n) : ℕ :=
  ((univ : Finset (Finset (Cell n))).filter (Rainbow L)).sup Finset.card

open Classical in
/-- `I(L)`: the number of intercalates. -/
noncomputable def I {n : ℕ} (L : Square n) : ℕ :=
  ((rects n).filter (IsIntercalate L)).card

open Classical in
/-- The probability of an event for the uniform random Latin square of order `n`. -/
noncomputable def prob (n : ℕ) (P : Square n → Prop) : ℝ :=
  (((latinSquares n).filter P).card : ℝ) / (latinSquares n).card

variable {n : ℕ}

lemma le_R {L : Square n} {S : Finset (Cell n)} (h : Rainbow L S) : S.card ≤ R L := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

lemma R_le (L : Square n) : R L ≤ n * n := by
  classical
  refine Finset.sup_le fun S _ => ?_
  calc S.card ≤ (univ : Finset (Cell n)).card := Finset.card_le_univ S
    _ = n * n := by simp

/-- In a Latin square a rectangle has four different symbols exactly when it is not bad. -/
lemma fourSymbols_iff {L : Square n} (hL : IsLatin L) {r : Fin n × Fin n × Fin n × Fin n}
    (hr : r ∈ rects n) : FourSymbols L r ↔ ¬ IsBad L r := by
  obtain ⟨i, i', j, j'⟩ := r
  simp only [rects, mem_filter, mem_univ, true_and] at hr
  simp only [FourSymbols, IsBad, not_or]
  constructor
  · rintro ⟨-, -, h3, h4, -, -⟩
    exact ⟨h3, h4⟩
  · rintro ⟨h3, h4⟩
    refine ⟨fun h => hr.2.ne ((hL.row i) h), fun h => hr.1.ne ((hL.col j) h), h3, h4,
      fun h => hr.1.ne ((hL.col j') h), fun h => hr.2.ne ((hL.row i') h)⟩

/-- A selection is rainbow exactly when it contains no bad rectangle. -/
lemma rainbow_iff_B_eq_zero {L : Square n} (hL : IsLatin L) (S : Finset (Cell n)) :
    Rainbow L S ↔ B L S = 0 := by
  classical
  simp only [B, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Rainbow, not_and]
  constructor
  · intro h r hr hb hS
    exact (fourSymbols_iff hL hr).1 (h r hr hS) hb
  · intro h r hr hS
    exact (fourSymbols_iff hL hr).2 fun hb => h hr hb hS

/-- Deleting one cell from each fully selected bad rectangle: `|S| - B(S) ≤ R(L)`. -/
lemma card_sub_B_le_R {L : Square n} (hL : IsLatin L) (S : Finset (Cell n)) :
    (S.card : ℝ) - B L S ≤ R L := by
  classical
  set bad := (rects n).filter fun r => IsBad L r ∧ InSel S r
  set T := S \ bad.image fun r => (r.1, r.2.2.1)
  have hT : Rainbow L T := by
    intro r hr hTr
    rw [fourSymbols_iff hL hr]
    intro hb
    have hS : InSel S r := by
      obtain ⟨h1, h2, h3, h4⟩ := hTr
      exact ⟨(Finset.mem_sdiff.1 h1).1, (Finset.mem_sdiff.1 h2).1, (Finset.mem_sdiff.1 h3).1,
        (Finset.mem_sdiff.1 h4).1⟩
    have hmem : r ∈ bad := Finset.mem_filter.2 ⟨hr, hb, hS⟩
    exact (Finset.mem_sdiff.1 hTr.1).2 (Finset.mem_image.2 ⟨r, hmem, rfl⟩)
  have h1 : S.card ≤ T.card + B L S := by
    calc S.card ≤ T.card + (bad.image fun r => (r.1, r.2.2.1)).card :=
          Finset.card_le_card_sdiff_add_card
      _ ≤ T.card + bad.card := by gcongr; exact Finset.card_image_le
      _ = T.card + B L S := rfl
  have h2 : T.card ≤ R L := le_R hT
  have : (S.card : ℝ) ≤ T.card + B L S := by exact_mod_cast h1
  have : (T.card : ℝ) ≤ R L := by exact_mod_cast h2
  linarith

/-! ## Templates -/

section Template

variable {X Y Z : Type*}

/-- The indicator of a template, as a real number. -/
noncomputable def ind (F : Set (X × Y × Z)) (x : X) (y : Y) (z : Z) : ℝ :=
  Set.indicator F 1 (x, y, z)

/-- The product of the four indicators in `h`: the pattern `(x,y,z)`, `(u,v,z)`, `(x,v,w)`,
`(u,y,t)`. -/
noncomputable def hterm (F : Set (X × Y × Z)) (x u : X) (y v : Y) (z w t : Z) : ℝ :=
  ind F x y z * ind F u v z * ind F x v w * ind F u y t

lemma ind_nonneg (F : Set (X × Y × Z)) (x : X) (y : Y) (z : Z) : 0 ≤ ind F x y z := by
  unfold ind; by_cases hp : (x, y, z) ∈ F <;> simp [hp]

lemma ind_le_one (F : Set (X × Y × Z)) (x : X) (y : Y) (z : Z) : ind F x y z ≤ 1 := by
  unfold ind; by_cases hp : (x, y, z) ∈ F <;> simp [hp]

lemma ind_of_mem {F : Set (X × Y × Z)} {x : X} {y : Y} {z : Z} (hp : (x, y, z) ∈ F) :
    ind F x y z = 1 := by
  simp [ind, hp]

lemma ind_of_not_mem {F : Set (X × Y × Z)} {x : X} {y : Y} {z : Z} (hp : (x, y, z) ∉ F) :
    ind F x y z = 0 := by
  simp [ind, hp]

lemma hterm_nonneg (F : Set (X × Y × Z)) (x u : X) (y v : Y) (z w t : Z) :
    0 ≤ hterm F x u y v z w t := by
  unfold hterm
  have := ind_nonneg F
  exact mul_nonneg (mul_nonneg (mul_nonneg (this _ _ _) (this _ _ _)) (this _ _ _)) (this _ _ _)

lemma hterm_le (F : Set (X × Y × Z)) (x u : X) (y v : Y) (z w t : Z) :
    hterm F x u y v z w t ≤ ind F x y z := by
  unfold hterm
  have h0 := ind_nonneg F
  have h1 := ind_le_one F
  have a1 := mul_le_of_le_one_right (h0 x y z) (h1 u v z)
  have a2 := mul_le_of_le_one_right (mul_nonneg (h0 x y z) (h0 u v z)) (h1 x v w)
  have a3 := mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (h0 x y z) (h0 u v z)) (h0 x v w)) (h1 u y t)
  linarith

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- `q(F) = 𝔼 F(x,y,z)`. -/
noncomputable def q (F : Set (X × Y × Z)) : ℝ :=
  ex fun p : X × Y × Z => ind F p.1 p.2.1 p.2.2

/-- `h(F) = 𝔼 F(x,y,z) F(u,v,z) F(x,v,w) F(u,y,t)` over seven independent uniform variables. -/
noncomputable def h (F : Set (X × Y × Z)) : ℝ :=
  ex fun p : X × X × Y × Y × Z × Z × Z =>
    hterm F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2

/-- The intercalate density `𝔼 F(x,y,z) F(u,v,z) F(x,v,w) F(u,y,w)`: both crosses carry the same
symbol. -/
noncomputable def hI (F : Set (X × Y × Z)) : ℝ :=
  ex fun p : X × X × Y × Y × Z × Z =>
    hterm F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 p.2.2.2.2.2

lemma q_nonneg (F : Set (X × Y × Z)) : 0 ≤ q F := ex_nonneg fun _ => ind_nonneg F _ _ _

lemma h_nonneg (F : Set (X × Y × Z)) : 0 ≤ h F := ex_nonneg fun _ => hterm_nonneg F _ _ _ _ _ _ _

lemma hI_nonneg (F : Set (X × Y × Z)) : 0 ≤ hI F :=
  ex_nonneg fun _ => hterm_nonneg F _ _ _ _ _ _ _

/-- The intercalate density is at most the density. -/
lemma hI_le_q (F : Set (X × Y × Z)) : hI F ≤ q F := by
  refine (ex_mono fun (p : X × X × Y × Y × Z × Z) => hterm_le F p.1 p.2.1 p.2.2.1 p.2.2.2.1
    p.2.2.2.2.1 p.2.2.2.2.2 p.2.2.2.2.2).trans (le_of_eq ?_)
  unfold q
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [ex, Fintype.card_eq_zero]
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp [ex, Fintype.card_eq_zero]
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · simp [ex, Fintype.card_eq_zero]
  simp only [ex_prod (Ω := X), ex_prod (Ω := Y), ex_prod (Ω := Z), ex_const]

/-- The `k`-fold coordinatewise power of a template. -/
def tpow (F : Set (X × Y × Z)) (k : ℕ) : Set ((Fin k → X) × (Fin k → Y) × (Fin k → Z)) :=
  {p | ∀ i, (p.1 i, p.2.1 i, p.2.2 i) ∈ F}

omit [Fintype X] [Fintype Y] [Fintype Z] in
lemma ind_tpow (F : Set (X × Y × Z)) (k : ℕ) (x : Fin k → X) (y : Fin k → Y) (z : Fin k → Z) :
    ind (tpow F k) x y z = ∏ i, ind F (x i) (y i) (z i) := by
  by_cases hp : ∀ i, (x i, y i, z i) ∈ F
  · rw [ind_of_mem (show (x, y, z) ∈ tpow F k from hp)]
    exact (Finset.prod_eq_one fun i _ => ind_of_mem (hp i)).symm
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    rw [ind_of_not_mem (show (x, y, z) ∉ tpow F k from fun h => hi (h i))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_of_not_mem (F := F) hi)).symm

/-- Splitting a function into a triple of coordinate functions. -/
def split3 (k : ℕ) : (Fin k → X × Y × Z) ≃ (Fin k → X) × (Fin k → Y) × (Fin k → Z) where
  toFun f := (fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2)
  invFun g := fun i => (g.1 i, g.2.1 i, g.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Splitting a function into seven coordinate functions. -/
def split7 (k : ℕ) : (Fin k → X × X × Y × Y × Z × Z × Z) ≃
    (Fin k → X) × (Fin k → X) × (Fin k → Y) × (Fin k → Y) × (Fin k → Z) × (Fin k → Z) ×
      (Fin k → Z) where
  toFun f := (fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2.1, fun i => (f i).2.2.2.1,
    fun i => (f i).2.2.2.2.1, fun i => (f i).2.2.2.2.2.1, fun i => (f i).2.2.2.2.2.2)
  invFun g := fun i => (g.1 i, g.2.1 i, g.2.2.1 i, g.2.2.2.1 i, g.2.2.2.2.1 i, g.2.2.2.2.2.1 i,
    g.2.2.2.2.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

lemma q_tpow (F : Set (X × Y × Z)) (k : ℕ) : q (tpow F k) = q F ^ k := by
  unfold q
  rw [← ex_pi_prod k (fun p : X × Y × Z => ind F p.1 p.2.1 p.2.2),
    ← ex_equiv (split3 k).symm]
  refine ex_congr fun g => ?_
  rw [ind_tpow]
  rfl

lemma h_tpow (F : Set (X × Y × Z)) (k : ℕ) : h (tpow F k) = h F ^ k := by
  unfold h
  rw [← ex_pi_prod k, ← ex_equiv (split7 k).symm]
  refine ex_congr fun g => ?_
  simp only [hterm, ind_tpow, ← Finset.prod_mul_distrib]
  rfl

end Template

/-! ## The invariants `σ`, `β` and `P_n` -/

/-- The values `log h(F) / log q(F)` over all templates with `0 < q(F) < 1`, the three parts being
arbitrary finite types. -/
def ratios : Set ℝ :=
  {r | ∃ (X Y Z : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z) (F : Set (X × Y × Z)),
    0 < q F ∧ q F < 1 ∧ r = Real.log (h F) / Real.log (q F)}

/-- `σ = sup log h(F) / log q(F)` over templates with `0 < q(F) < 1`. -/
noncomputable def sigma : ℝ := sSup ratios

/-- `β = 2 - 1/(σ - 1)`. -/
noncomputable def beta : ℝ := 2 - 1 / (sigma - 1)

/-- The finite optimization `P_n = max {q(F) : F ⊆ [n]^3, n h(F) ≤ 24 q(F)}`. -/
noncomputable def Pn (n : ℕ) : ℝ :=
  sSup {x | ∃ F : Set (Fin n × Fin n × Fin n), (n : ℝ) * h F ≤ 24 * q F ∧ x = q F}

/-- The maximum defining `P_n` is attained. -/
lemma Pn_mem (n : ℕ) :
    ∃ F : Set (Fin n × Fin n × Fin n), (n : ℝ) * h F ≤ 24 * q F ∧ Pn n = q F := by
  classical
  set s := {x | ∃ F : Set (Fin n × Fin n × Fin n), (n : ℝ) * h F ≤ 24 * q F ∧ x = q F}
  have hfin : s.Finite := by
    refine (Set.finite_range (fun F : Set (Fin n × Fin n × Fin n) => q F)).subset ?_
    rintro x ⟨F, -, rfl⟩
    exact ⟨F, rfl⟩
  have hne : s.Nonempty := by
    refine ⟨q (∅ : Set (Fin n × Fin n × Fin n)), ∅, ?_, rfl⟩
    have h0 : h (∅ : Set (Fin n × Fin n × Fin n)) = 0 := by simp [h, hterm, ind, ex]
    have h1 : q (∅ : Set (Fin n × Fin n × Fin n)) = 0 := by simp [q, ind, ex]
    rw [h0, h1]; simp
  exact hne.csSup_mem hfin

end Erdos810TypicalLatin
