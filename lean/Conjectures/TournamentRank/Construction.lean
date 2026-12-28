import Conjectures.TournamentRank.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The matrix built from one tournament and reversed arcs

`exists_admissible_of_arcs` is the block construction. Its input is a family of reflexive relations
`E t` whose zero-one matrices have small rank and whose proper arcs are disjoint and never
opposite. `exists_arcs` supplies such a family from tensor powers of the identity plus a directed
four-cycle.
-/

open Matrix

namespace TournamentRank

/-! ### The block construction -/

section Block

variable {W : Type*} {g m : ℕ}

/-- The arcs of the tournament: all proper arcs of the relations `E t`, and the order given by `e`
on the remaining pairs. -/
def Arc (E : Fin m → W → W → Prop) (e : W → ℕ) (x y : W) : Prop :=
  x ≠ y ∧ ((∃ t, E t x y) ∨ ((¬ ∃ t, E t y x) ∧ e x < e y))

theorem arc_swap {E : Fin m → W → W → Prop} {e : W → ℕ} (he : Function.Injective e)
    (hanti : ∀ t t' x y, E t x y → E t' y x → x = y) {x y : W} (hxy : x ≠ y) :
    Arc E e y x ↔ ¬ Arc E e x y := by
  have hne := he.ne hxy
  have h : (∃ t, E t x y) → ¬ ∃ t, E t y x := fun ⟨t, ht⟩ ⟨t', ht'⟩ => hxy (hanti t t' x y ht ht')
  unfold Arc
  by_cases h1 : ∃ t, E t x y
  · have h2 := h h1
    simp [h1, h2, hxy]
  · by_cases h2 : ∃ t, E t y x
    · simp [h1, h2, hxy.symm]
    · simp only [h1, h2, hxy, hxy.symm, ne_eq, not_false_eq_true, false_or, true_and, not_lt]
      omega

open Classical in
/-- Zero-one matrix of a relation. -/
noncomputable def ind {V : Type*} (E : V → V → Prop) : Matrix V V ℝ :=
  of fun x y => if E x y then 1 else 0

/-- The number `b j / (b j - b i)` of relations used in the block `(i, j)`. -/
def mult (b : Fin g → ℕ) (i j : Fin g) : ℕ := b j / (b j - b i)

theorem mult_mul {b : Fin g → ℕ} (hb : StrictMono b) (hdvd : ∀ i j, i < j → b j - b i ∣ b j)
    {i j : Fin g} (hij : i < j) : (mult b i j : ℝ) * ((b j : ℝ) - b i) = b j := by
  have h := Nat.div_mul_cancel (hdvd i j hij)
  rw [← Nat.cast_sub (hb hij).le]
  exact_mod_cast h

variable [Fintype W]

/-- The matrix `(b 1ᵀ) ⊗ D T`. -/
noncomputable def base (E : Fin m → W → W → Prop) (e : W → ℕ) (b : Fin g → ℕ) (s : W → ℕ) :
    Matrix (Fin g × W) (Fin g × W) ℝ :=
  of fun p q => ((b p.1 : ℝ) * s p.2) * ind (Arc E e) p.2 q.2 * 1

/-- The corrections `b j R D - b i D R` above the diagonal. -/
noncomputable def corr (E : Fin m → W → W → Prop) (b : Fin g → ℕ) (s : W → ℕ) :
    Matrix (Fin g × W) (Fin g × W) ℝ :=
  of fun p q => if p.1 < q.1 then ∑ t : Fin m, if (t : ℕ) < mult b p.1 q.1 then
    ((b q.1 : ℝ) * s q.2 - b p.1 * s p.2) * ind (E t) p.2 q.2 else 0 else 0

omit [Fintype W] in
theorem corr_eq_sum (E : Fin m → W → W → Prop) (b : Fin g → ℕ) (s : W → ℕ) :
    corr E b s = ∑ k : (Fin g × Fin g) × Fin m,
      ((of fun p q => (if p.1 = k.1.1 ∧ k.1.1 < k.1.2 ∧ (k.2 : ℕ) < mult b k.1.1 k.1.2 then 1 else 0)
          * ind (E k.2) p.2 q.2 * (if q.1 = k.1.2 then (b q.1 : ℝ) * s q.2 else 0)) +
        of fun p q => (if p.1 = k.1.1 ∧ k.1.1 < k.1.2 ∧ (k.2 : ℕ) < mult b k.1.1 k.1.2 then
          -((b p.1 : ℝ) * s p.2) else 0)
          * ind (E k.2) p.2 q.2 * (if q.1 = k.1.2 then 1 else 0)) := by
  ext p q
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single (p.1, q.1)]
  · simp only [corr, of_apply, Matrix.add_apply, true_and, ite_true]
    by_cases h : p.1 < q.1
    · simp only [h, ite_true, true_and]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    · simp [h]
  · intro k _ hk
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [of_apply, Matrix.add_apply]
    by_cases h1 : p.1 = k.1
    · by_cases h2 : q.1 = k.2
      · exact absurd (Prod.ext h1.symm h2.symm) hk
      · simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem rank_corr_le (E : Fin m → W → W → Prop) (b : Fin g → ℕ) (s : W → ℕ) (r : ℕ)
    (hr : ∀ t, (ind (E t)).rank ≤ r) : (corr E b s).rank ≤ g * g * m * (2 * r) := by
  rw [corr_eq_sum]
  refine (rank_finset_sum_le _ _ (2 * r) fun k _ => ?_).trans (by simp)
  refine (rank_add_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add ((rank_lift_le (ind (E k.2)) _ _ _ _).trans (hr _))
    ((rank_lift_le (ind (E k.2)) _ _ _ _).trans (hr _))

/-- The matrix `M` of the construction. -/
noncomputable def mat (E : Fin m → W → W → Prop) (e : W → ℕ) (b : Fin g → ℕ) (s : W → ℕ) :
    Matrix (Fin g × W) (Fin g × W) ℝ :=
  base E e b s + (base E e b s)ᵀ + (corr E b s + (corr E b s)ᵀ)

theorem rank_mat_le (E : Fin m → W → W → Prop) (e : W → ℕ) (b : Fin g → ℕ) (s : W → ℕ) (r : ℕ)
    (hr : ∀ t, (ind (E t)).rank ≤ r) :
    (mat E e b s).rank ≤ 2 * Fintype.card W + 4 * (g * g * m) * r := by
  have h1 : (base E e b s).rank ≤ Fintype.card W :=
    (rank_lift_le (ind (Arc E e)) _ _ _ _).trans (rank_le_card_width _)
  have h2 := rank_corr_le E b s r hr
  have h3 := rank_add_le (base E e b s + (base E e b s)ᵀ) (corr E b s + (corr E b s)ᵀ)
  have h4 := rank_add_le (base E e b s) (base E e b s)ᵀ
  have h5 := rank_add_le (corr E b s) (corr E b s)ᵀ
  rw [rank_transpose] at h4 h5
  unfold mat
  linarith

omit [Fintype W] in
theorem mat_entry_of_lt {E : Fin m → W → W → Prop} {e : W → ℕ} {b : Fin g → ℕ} (s : W → ℕ)
    (he : Function.Injective e) (hb : StrictMono b)
    (hdvd : ∀ i j, i < j → b j - b i ∣ b j) (hm : ∀ i j, mult b i j ≤ m)
    (hrefl : ∀ t x, E t x x) (hdisj : ∀ t t' x y, x ≠ y → E t x y → E t' x y → t = t')
    (hanti : ∀ t t' x y, E t x y → E t' y x → x = y) {p q : Fin g × W} (hpq : p.1 < q.1) :
    mat E e b s p q = (b p.1 : ℝ) * s p.2 ∨ mat E e b s p q = (b q.1 : ℝ) * s q.2 := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  change i < j at hpq
  change _ = (b i : ℝ) * s x ∨ _ = (b j : ℝ) * s y
  have hform : mat E e b s (i, x) (j, y) = (b i : ℝ) * s x * ind (Arc E e) x y +
      (b j : ℝ) * s y * ind (Arc E e) y x + ∑ t : Fin m, if (t : ℕ) < mult b i j then
        ((b j : ℝ) * s y - b i * s x) * ind (E t) x y else 0 := by
    simp [mat, base, corr, hpq, hpq.not_gt]
  rw [hform]
  by_cases hxy : x = y
  · subst hxy
    right
    have h0 : ind (Arc E e) x x = 0 := by simp [ind, Arc]
    have h1 : ∀ t, ind (E t) x x = 1 := fun t => by simp [ind, hrefl]
    have hcard : (Finset.univ.filter fun t : Fin m => (t : ℕ) < mult b i j).card = mult b i j := by
      rw [Fin.card_filter_val_lt, min_eq_right (hm i j)]
    simp only [h0, h1, mul_one, mul_zero, zero_add]
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    have h := mult_mul hb hdvd hpq
    linear_combination (s x : ℝ) * h
  · have hsw := arc_swap he hanti hxy
    by_cases hE : ∃ t : Fin m, (t : ℕ) < mult b i j ∧ E t x y
    · right
      obtain ⟨t, ht, hEt⟩ := hE
      have hA : Arc E e x y := ⟨hxy, Or.inl ⟨t, hEt⟩⟩
      have h1 : ind (Arc E e) x y = 1 := by simp [ind, hA]
      have h2 : ind (Arc E e) y x = 0 := by simp [ind, hsw, hA]
      rw [Finset.sum_eq_single t]
      · have h3 : ind (E t) x y = 1 := by simp [ind, hEt]
        rw [h1, h2, h3, ite_eq_left ht]
        ring
      · intro t' _ hne
        have h3 : ind (E t') x y = 0 := by
          have : ¬ E t' x y := fun h => hne (hdisj t' t x y hxy h hEt)
          simp [ind, this]
        simp [h3]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have h0 : (∑ t : Fin m, if (t : ℕ) < mult b i j then
          ((b j : ℝ) * s y - b i * s x) * ind (E t) x y else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : (t : ℕ) < mult b i j
        · have h3 : ¬ E t x y := fun h => hE ⟨t, ht, h⟩
          simp [ind, h3]
        · simp [ht]
      rw [h0]
      by_cases hA : Arc E e x y
      · left
        simp [ind, hsw, hA]
      · right
        simp [ind, hsw, hA]

theorem exists_admissible_of_arcs {E : Fin m → W → W → Prop} {e : W → ℕ} {b : Fin g → ℕ}
    (s : W → ℕ) (he : Function.Injective e) (hb : StrictMono b)
    (hdvd : ∀ i j, i < j → b j - b i ∣ b j) (hm : ∀ i j, mult b i j ≤ m)
    (hrefl : ∀ t x, E t x x) (hdisj : ∀ t t' x y, x ≠ y → E t x y → E t' x y → t = t')
    (hanti : ∀ t t' x y, E t x y → E t' y x → x = y) {r : ℕ} (hr : ∀ t, (ind (E t)).rank ≤ r) :
    ∃ M : Matrix (Fin g × W) (Fin g × W) ℝ,
      Admissible (fun p => ((b p.1 * s p.2 : ℕ) : ℝ)) M ∧
        M.rank ≤ 2 * Fintype.card W + 4 * (g * g * m) * r := by
  have hsymm : (mat E e b s).IsSymm := by
    unfold mat
    exact (isSymm_add_transpose_self _).add (isSymm_add_transpose_self _)
  refine ⟨mat E e b s, ⟨hsymm, ?_, ?_⟩, rank_mat_le E e b s r hr⟩
  · intro p
    simp [mat, base, corr, ind, Arc]
  · intro p q hpq
    push_cast
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact mat_entry_of_lt s he hb hdvd hm hrefl hdisj hanti h
    · have hxy : p.2 ≠ q.2 := fun h' => hpq (Prod.ext h h')
      have hsw := arc_swap he hanti hxy
      by_cases hA : Arc E e p.2 q.2
      · left
        simp [mat, base, corr, ind, h, hsw, hA]
      · right
        simp [mat, base, corr, ind, h, hsw, hA]
    · rw [← hsymm.apply p q]
      exact (mat_entry_of_lt s he hb hdvd hm hrefl hdisj hanti h).symm

end Block

/-! ### Tensor powers of the identity plus a four-cycle -/

/-- The identity plus the directed four-cycle `a → a + 1`. -/
def Step (a b : Fin 4) : Prop := b = a ∨ b = a + 1

instance : DecidableRel Step := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem step_antisymm : ∀ a b : Fin 4, Step a b → Step b a → a = b := by decide

/-- A step relation in the coordinates of block `t`, equality in all other coordinates. -/
def TensorArc (m h : ℕ) (t : Fin m) (x y : Fin m × Fin h → Fin 4) : Prop :=
  ∀ c, if c.1 = t then Step (x c) (y c) else x c = y c

/-- A product of matrices over coordinates has rank at most the product of the inner dimensions of
factorizations of the factors. -/
theorem rank_pi_le {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    (F : ι → Matrix (Fin 4) (Fin 4) ℝ)
    (hF : ∀ i, ∃ (B : Matrix (Fin 4) (Fin (d i)) ℝ) (C : Matrix (Fin (d i)) (Fin 4) ℝ),
      F i = B * C) :
    (of fun x y : ι → Fin 4 => ∏ i, F i (x i) (y i)).rank ≤ ∏ i, d i := by
  choose B C hBC using hF
  have h : (of fun x y : ι → Fin 4 => ∏ i, F i (x i) (y i)) =
      (of fun x k => ∏ i, B i (x i) (k i) : Matrix (ι → Fin 4) (∀ i, Fin (d i)) ℝ) *
        (of fun k y => ∏ i, C i (k i) (y i) : Matrix (∀ i, Fin (d i)) (ι → Fin 4) ℝ) := by
    ext x y
    simp only [of_apply, Matrix.mul_apply, hBC, ← Finset.prod_mul_distrib]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
  simp [Fintype.card_pi]

theorem step_factor : ∃ (B : Matrix (Fin 4) (Fin 3) ℝ) (C : Matrix (Fin 3) (Fin 4) ℝ),
    (of fun a b => if Step a b then 1 else 0 : Matrix (Fin 4) (Fin 4) ℝ) = B * C := by
  refine ⟨!![1, 0, 0; 0, 1, 0; 0, 0, 1; 1, -1, 1], !![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 1], ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Step, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The inner dimensions in block `t`. -/
def innerDim (m h : ℕ) (t : Fin m) (c : Fin m × Fin h) : ℕ := if c.1 = t then 3 else 4

theorem prod_innerDim (m h : ℕ) (t : Fin m) :
    (∏ c, innerDim m h t c) * 4 ^ h = 3 ^ h * 4 ^ (m * h) := by
  have h1 : ∀ u : Fin m, (∏ k : Fin h, innerDim m h t (u, k)) * (if u = t then 4 ^ h else 1) =
      (if u = t then 3 ^ h else 1) * 4 ^ h := by
    intro u
    by_cases hu : u = t <;> simp [innerDim, hu]
  have h2 := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin m)) = Finset.univ)
    fun u _ => h1 u
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq',
    ite_eq_left (Finset.mem_univ t), ite_eq_left (Finset.mem_univ t), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, mul_comm h m] at h2
  rw [Fintype.prod_prod_type]
  exact h2

theorem rank_tensorArc_le (m h : ℕ) (t : Fin m) :
    (ind (TensorArc m h t)).rank ≤ ∏ c, innerDim m h t c := by
  classical
  have e : ind (TensorArc m h t) = of fun x y : Fin m × Fin h → Fin 4 => ∏ c,
      (of fun a b => if (if c.1 = t then Step a b else a = b) then 1 else 0 :
        Matrix (Fin 4) (Fin 4) ℝ) (x c) (y c) := by
    ext x y
    simp only [ind, TensorArc, of_apply]
    rw [Finset.prod_boole]
    simp
  rw [e]
  refine rank_pi_le (innerDim m h t) _ fun c => ?_
  by_cases hc : c.1 = t
  · have : innerDim m h t c = 3 := ite_eq_left hc
    rw [this]
    simpa [hc] using step_factor
  · have : innerDim m h t c = 4 := ite_eq_right hc
    rw [this]
    refine ⟨1, 1, ?_⟩
    ext a b
    simp [hc, Matrix.one_apply]

/-- The relation on `r` disjoint copies. -/
def CopyArc (r m h : ℕ) (t : Fin m) (x y : Fin r × (Fin m × Fin h → Fin 4)) : Prop :=
  x.1 = y.1 ∧ TensorArc m h t x.2 y.2

theorem rank_copyArc_le (r m h : ℕ) (t : Fin m) :
    (ind (CopyArc r m h t)).rank ≤ r * ∏ c, innerDim m h t c := by
  classical
  have e : ind (CopyArc r m h t) = ∑ p : Fin r, of fun x y =>
      (if x.1 = p then 1 else 0) * ind (TensorArc m h t) x.2 y.2 * (if y.1 = p then 1 else 0) := by
    ext x y
    rw [Matrix.sum_apply, Finset.sum_eq_single x.1]
    · by_cases h1 : x.1 = y.1
      · simp [ind, CopyArc, h1]
      · simp [ind, CopyArc, h1, Ne.symm h1]
    · intro p _ hp
      simp [hp.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e]
  refine (rank_finset_sum_le _ _ _ fun p _ =>
    (rank_lift_le (ind (TensorArc m h t)) _ _ _ _).trans (rank_tensorArc_le m h t)).trans ?_
  simp

theorem copyArc_refl (r m h : ℕ) (t : Fin m) (x) : CopyArc r m h t x x := by
  refine ⟨rfl, fun c => ?_⟩
  split_ifs
  · exact Or.inl rfl
  · rfl

theorem copyArc_disjoint (r m h : ℕ) (t t' : Fin m) (x y) (hxy : x ≠ y)
    (h1 : CopyArc r m h t x y) (h2 : CopyArc r m h t' x y) : t = t' := by
  by_contra hne
  refine hxy (Prod.ext h1.1 (funext fun c => ?_))
  have a1 := h1.2 c
  have a2 := h2.2 c
  by_cases hc : c.1 = t
  · rwa [ite_eq_right (hc ▸ hne)] at a2
  · rwa [ite_eq_right hc] at a1

theorem copyArc_antisymm (r m h : ℕ) (t t' : Fin m) (x y)
    (h1 : CopyArc r m h t x y) (h2 : CopyArc r m h t' y x) : x = y := by
  refine Prod.ext h1.1 (funext fun c => ?_)
  have a1 := h1.2 c
  have a2 := h2.2 c
  by_cases hc : c.1 = t
  · by_cases hc' : c.1 = t'
    · rw [ite_eq_left hc] at a1
      rw [ite_eq_left hc'] at a2
      exact step_antisymm _ _ a1 a2
    · rw [ite_eq_right hc'] at a2
      exact a2.symm
  · rwa [ite_eq_right hc] at a1

end TournamentRank
