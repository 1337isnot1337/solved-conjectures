import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Symbol coverage in submatrices of Latin squares: definitions and averaging

A Latin square of order `n` is a function `Fin n → Fin n → Fin n` that is injective in each
row and in each column.  `M n a b` is the worst case, over all Latin squares, of the fewest
symbols missed by `a` rows and `b` columns; `G n a b = n - M n a b`; `coverSide L` is `s(L)`,
`s n` is `s(n)` and `colNumber n a` is `b_n(a)`.
-/

namespace LatinSquareSymbolCoverage

open Finset

/-- An `n × n` array with entries (symbols) in `Fin n`. -/
abbrev Square (n : ℕ) := Fin n → Fin n → Fin n

/-- No symbol is repeated in a row or in a column. -/
structure IsLatin {n : ℕ} (L : Square n) : Prop where
  row : ∀ i, Function.Injective (L i)
  col : ∀ j, Function.Injective fun i => L i j

variable {n : ℕ}

/-- The symbols seen at the intersections of the rows `X` and the columns `Y`. -/
def symbols (L : Square n) (X Y : Finset (Fin n)) : Finset (Fin n) :=
  (X ×ˢ Y).image fun p => L p.1 p.2

/-- The number of symbols missed by the rows `X` and the columns `Y`. -/
def missed (L : Square n) (X Y : Finset (Fin n)) : ℕ := (univ \ symbols L X Y).card

open Classical in
/-- All Latin squares of order `n`. -/
noncomputable def latinSquares (n : ℕ) : Finset (Square n) := univ.filter IsLatin

/-- `M_L(a,b)`: the fewest symbols missed by a choice of `a` rows and `b` columns. -/
noncomputable def minMissed (L : Square n) (a b : ℕ) : ℕ :=
  sInf {m | ∃ X Y : Finset (Fin n), X.card = a ∧ Y.card = b ∧ missed L X Y = m}

/-- `M_n(a,b) = max_L M_L(a,b)`. -/
noncomputable def M (n a b : ℕ) : ℕ := (latinSquares n).sup fun L => minMissed L a b

/-- `G_n(a,b) = n - M_n(a,b)`. -/
noncomputable def G (n a b : ℕ) : ℕ := n - M n a b

/-- `s(L)`: the least `s` such that some `s × s` submatrix contains every symbol. -/
noncomputable def coverSide (L : Square n) : ℕ :=
  sInf {s | ∃ X Y : Finset (Fin n), X.card = s ∧ Y.card = s ∧ symbols L X Y = univ}

/-- `s(n) = max_L s(L)`. -/
noncomputable def s (n : ℕ) : ℕ := (latinSquares n).sup fun L => coverSide L

/-- `b_n(a)`: the least `b` such that every Latin square of order `n` has `a` rows and `b`
columns whose intersections contain every symbol. -/
noncomputable def colNumber (n a : ℕ) : ℕ :=
  sInf {b | ∀ L : Square n, IsLatin L →
    ∃ X Y : Finset (Fin n), X.card = a ∧ Y.card = b ∧ symbols L X Y = univ}

lemma mem_latinSquares {L : Square n} : L ∈ latinSquares n ↔ IsLatin L := by
  simp [latinSquares]

lemma mem_symbols {L : Square n} {X Y : Finset (Fin n)} {z : Fin n} :
    z ∈ symbols L X Y ↔ ∃ i ∈ X, ∃ j ∈ Y, L i j = z := by
  simp only [symbols, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, h⟩; exact ⟨i, hi, j, hj, h⟩
  · rintro ⟨i, hi, j, hj, h⟩; exact ⟨i, j, ⟨hi, hj⟩, h⟩

lemma symbols_mono {L : Square n} {X X' Y Y' : Finset (Fin n)} (hX : X ⊆ X') (hY : Y ⊆ Y') :
    symbols L X Y ⊆ symbols L X' Y' :=
  image_subset_image (product_subset_product hX hY)

lemma symbols_eq_univ_iff_missed {L : Square n} {X Y : Finset (Fin n)} :
    symbols L X Y = univ ↔ missed L X Y = 0 := by
  rw [missed, card_eq_zero, sdiff_eq_empty_iff_subset, univ_subset_iff]

lemma minMissed_le {L : Square n} {a b : ℕ} {X Y : Finset (Fin n)} (hX : X.card = a)
    (hY : Y.card = b) : minMissed L a b ≤ missed L X Y :=
  Nat.sInf_le ⟨X, Y, hX, hY, rfl⟩

lemma minMissed_le_M {L : Square n} (hL : IsLatin L) (a b : ℕ) : minMissed L a b ≤ M n a b :=
  Finset.le_sup (f := fun L => minMissed L a b) (mem_latinSquares.2 hL)

/-- At most `a * b` symbols fit in `a × b` cells. -/
lemma card_symbols_le (L : Square n) (X Y : Finset (Fin n)) :
    (symbols L X Y).card ≤ X.card * Y.card :=
  card_image_le.trans (card_product X Y).le

lemma missed_add_card_symbols (L : Square n) (X Y : Finset (Fin n)) :
    missed L X Y + (symbols L X Y).card = n := by
  rw [missed, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]

/-! ## Averaging over the columns -/

/-- `C(n-a,b) / C(n,b) ≤ (1-a/n)^b`, cleared of denominators. -/
lemma choose_sub_mul_pow_le (n a b : ℕ) :
    (n - a).choose b * n ^ b ≤ n.choose b * (n - a) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have key : (n - a - b) * n ≤ (n - b) * (n - a) := by
      rcases Nat.lt_or_ge n (a + b) with h | h
      · have : n - a - b = 0 := by omega
        simp [this]
      · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
        have h1 : n - a - b = c := by omega
        have h2 : n - b = c + a := by omega
        have h3 : n - a = c + b := by omega
        rw [h1, h2, h3, hc]
        nlinarith
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos b)
    calc (n - a).choose (b + 1) * n ^ (b + 1) * (b + 1)
        = ((n - a).choose (b + 1) * (b + 1)) * n ^ (b + 1) := by ring
      _ = ((n - a).choose b * n ^ b) * ((n - a - b) * n) := by
          rw [Nat.choose_succ_right_eq]; ring
      _ ≤ (n.choose b * (n - a) ^ b) * ((n - b) * (n - a)) := Nat.mul_le_mul ih key
      _ = (n.choose b * (n - b)) * (n - a) ^ (b + 1) := by ring
      _ = n.choose (b + 1) * (n - a) ^ (b + 1) * (b + 1) := by
          rw [← Nat.choose_succ_right_eq]; ring

/-- A symbol occupies exactly `X.card` columns on the rows `X`. -/
lemma card_columns_of_symbol {L : Square n} (hL : IsLatin L) (X : Finset (Fin n)) (z : Fin n) :
    (univ.filter fun j => ∃ i ∈ X, L i j = z).card = X.card := by
  have hsurj : ∀ i, ∃ j, L i j = z := fun i => Finite.surjective_of_injective (hL.row i) z
  choose col hcol using hsurj
  have : (univ.filter fun j => ∃ i ∈ X, L i j = z) = X.image col := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, hL.row i ((hcol i).trans h.symm)⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, hcol i⟩
  rw [this, card_image_of_injective]
  intro i i' h
  apply hL.col (col i)
  change L i (col i) = L i' (col i)
  rw [hcol i, h, hcol i']

/-- The sum over all `b`-sets of columns of the number of missed symbols. -/
lemma sum_missed_columns {L : Square n} (hL : IsLatin L) (X : Finset (Fin n)) (b : ℕ) :
    ∑ Y ∈ powersetCard b univ, missed L X Y = n * (n - X.card).choose b := by
  have h1 : ∀ Y : Finset (Fin n), missed L X Y = ∑ z, if z ∉ symbols L X Y then 1 else 0 := by
    intro Y
    rw [missed, card_eq_sum_ones, sum_ite, sum_const_zero, add_zero]
    refine sum_congr ?_ fun _ _ => rfl
    ext z; simp
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ z : Fin n, (∑ Y ∈ powersetCard b univ, if z ∉ symbols L X Y then 1 else 0)
      = (n - X.card).choose b := by
    intro z
    rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
    have : (powersetCard b univ).filter (fun Y => z ∉ symbols L X Y)
        = powersetCard b (univ.filter fun j => ∃ i ∈ X, L i j = z)ᶜ := by
      ext Y
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_symbols]
      rw [and_comm]
      refine and_congr_left fun _ => ?_
      constructor
      · intro h j hj
        simp only [mem_compl, mem_filter, mem_univ, true_and]
        rintro ⟨i, hi, e⟩
        exact h ⟨i, hi, j, hj, e⟩
      · rintro h ⟨i, hi, j, hj, e⟩
        have := h hj
        simp only [mem_compl, mem_filter, mem_univ, true_and] at this
        exact this ⟨i, hi, e⟩
    rw [this, card_powersetCard, card_compl, card_columns_of_symbol hL, Fintype.card_fin]
  rw [sum_congr rfl fun z _ => h2 z, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- For fixed rows `X`, some `b` columns miss at most `n * exp (-(|X| b / n))` symbols. -/
theorem exists_columns_missed_le {L : Square n} (hL : IsLatin L) (X : Finset (Fin n)) {b : ℕ}
    (hb : b ≤ n) : ∃ Y : Finset (Fin n), Y.card = b ∧
      (missed L X Y : ℝ) ≤ n * Real.exp (-((X.card : ℝ) * b / n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, by simp; omega, ?_⟩
    have : missed L X ∅ = 0 := by
      have := missed_add_card_symbols L X ∅
      omega
    simp [this]
  have hne : (powersetCard b (univ : Finset (Fin n))).Nonempty :=
    powersetCard_nonempty.2 (by simpa using hb)
  have hX : X.card ≤ n := by simpa using card_le_univ X
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∑ Y ∈ powersetCard b univ, (missed L X Y : ℝ)
      ≤ ∑ _Y ∈ powersetCard b (univ : Finset (Fin n)),
          (n : ℝ) * Real.exp (-((X.card : ℝ) * b / n)) := by
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Nat.cast_sum, sum_missed_columns hL]
    have h1 : ((n - X.card).choose b : ℝ) * (n : ℝ) ^ b
        ≤ (n.choose b : ℝ) * ((n : ℝ) - X.card) ^ b := by
      rw [← Nat.cast_sub hX]
      exact_mod_cast choose_sub_mul_pow_le n X.card b
    have h2 : ((n : ℝ) - X.card) ^ b ≤ Real.exp (-((X.card : ℝ) * b / n)) * (n : ℝ) ^ b := by
      have h3 : (n : ℝ) - X.card ≤ Real.exp (-((X.card : ℝ) / n)) * n := by
        have := Real.add_one_le_exp (-((X.card : ℝ) / n))
        have := mul_le_mul_of_nonneg_right this hn'.le
        refine le_trans (le_of_eq ?_) this
        field_simp
        ring
      have h4 : (0 : ℝ) ≤ (n : ℝ) - X.card := sub_nonneg.2 (by exact_mod_cast hX)
      refine (pow_le_pow_left₀ h4 h3 b).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    have h5 : ((n - X.card).choose b : ℝ)
        ≤ (n.choose b : ℝ) * Real.exp (-((X.card : ℝ) * b / n)) := by
      refine le_of_mul_le_mul_right (h1.trans ?_) (pow_pos hn' b)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    push_cast
    calc (n : ℝ) * ((n - X.card).choose b : ℝ)
        ≤ n * ((n.choose b : ℝ) * Real.exp (-((X.card : ℝ) * b / n))) :=
          mul_le_mul_of_nonneg_left h5 hn'.le
      _ = _ := by ring
  obtain ⟨Y, hY, h⟩ := exists_le_of_sum_le hne key
  exact ⟨Y, (mem_powersetCard.1 hY).2, h⟩

/-- The easy half of the prescribed-dimensions theorem: `M_n(a,b) ≤ n e^{-ab/n}`. -/
theorem M_le_mul_exp {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (M n a b : ℝ) ≤ n * Real.exp (-((a : ℝ) * b / n)) := by
  have h0 : (0 : ℝ) ≤ n * Real.exp (-((a : ℝ) * b / n)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  rw [← Nat.le_floor_iff h0, M, Finset.sup_le_iff]
  intro L hL
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := a)
    (by simpa using ha)
  obtain ⟨Y, hY, h⟩ := exists_columns_missed_le (mem_latinSquares.1 hL) X hb
  rw [hX] at h
  exact (minMissed_le hX hY).trans ((Nat.le_floor_iff h0).2 h)

/-! ## Completing a rectangle that misses few symbols -/

/-- Add one column for each missed symbol, using one of the chosen rows. -/
lemma exists_columns_cover {L : Square n} (hL : IsLatin L) {X : Finset (Fin n)} (hX : X.Nonempty)
    (Y : Finset (Fin n)) : ∃ Y' : Finset (Fin n), Y ⊆ Y' ∧ Y'.card ≤ Y.card + missed L X Y ∧
      symbols L X Y' = univ := by
  obtain ⟨i, hi⟩ := hX
  choose col hcol using fun z => Finite.surjective_of_injective (hL.row i) z
  refine ⟨Y ∪ (univ \ symbols L X Y).image col, subset_union_left,
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _), ?_⟩
  refine eq_univ_iff_forall.2 fun z => ?_
  by_cases hz : z ∈ symbols L X Y
  · exact symbols_mono subset_rfl subset_union_left hz
  · exact mem_symbols.2 ⟨i, hi, col z,
      mem_union_right _ (mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hz⟩)), hcol z⟩

/-- Add one row for each missed symbol, using one of the chosen columns. -/
lemma exists_rows_cover {L : Square n} (hL : IsLatin L) (X : Finset (Fin n)) {Y : Finset (Fin n)}
    (hY : Y.Nonempty) : ∃ X' : Finset (Fin n), X ⊆ X' ∧ X'.card ≤ X.card + missed L X Y ∧
      symbols L X' Y = univ := by
  obtain ⟨j, hj⟩ := hY
  choose row hrow using fun z => Finite.surjective_of_injective (hL.col j) z
  refine ⟨X ∪ (univ \ symbols L X Y).image row, subset_union_left,
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _), ?_⟩
  refine eq_univ_iff_forall.2 fun z => ?_
  by_cases hz : z ∈ symbols L X Y
  · exact symbols_mono subset_union_left subset_rfl hz
  · exact mem_symbols.2 ⟨row z,
      mem_union_right _ (mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hz⟩)), j, hj, hrow z⟩

/-- A covering choice of at most `p` rows and at most `q` columns can be padded. -/
lemma exists_card_eq_cover {L : Square n} {X Y : Finset (Fin n)} (h : symbols L X Y = univ)
    {p q : ℕ} (hXp : X.card ≤ p) (hp : p ≤ n) (hYq : Y.card ≤ q) (hq : q ≤ n) :
    ∃ X' Y' : Finset (Fin n), X'.card = p ∧ Y'.card = q ∧ symbols L X' Y' = univ := by
  obtain ⟨X', h1, -, h2⟩ := exists_subsuperset_card_eq (subset_univ X) hXp (by simpa using hp)
  obtain ⟨Y', h3, -, h4⟩ := exists_subsuperset_card_eq (subset_univ Y) hYq (by simpa using hq)
  exact ⟨X', Y', h2, h4, univ_subset_iff.1 (h ▸ symbols_mono h1 h3)⟩

end LatinSquareSymbolCoverage
