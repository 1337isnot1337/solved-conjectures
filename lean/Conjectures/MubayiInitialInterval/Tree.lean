import Conjectures.MubayiInitialInterval.Comp
import Conjectures.MubayiInitialInterval.Scalar
import Mathlib.Logic.Equiv.Basic

/-!
# The cubic optimization on finite caterpillars

The indices are path vertices, 48 leaf slots at each path vertex and three isolated reserve
indices. Eliminating the children from the end of the path writes the tree polynomial as a root
term plus edge remainders. The controls bound the negative part of every remainder.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace MubayiInitialInterval

/-- Path vertices, leaf slots and reserve indices. -/
abbrev Idx (h : ℕ) := (Fin (h + 1) × Option (Fin 48)) ⊕ Fin 3

abbrev nd {h : ℕ} (i : Fin (h + 1)) : Idx h := .inl (i, none)
abbrev lf {h : ℕ} (i : Fin (h + 1)) (k : Fin 48) : Idx h := .inl (i, some k)

/-- The parent-child relation when path vertex `i` has `d i` leaves. -/
def parB {h : ℕ} (d : ℕ → ℕ) : Idx h → Idx h → Bool
  | .inl (i, none), .inl (j, none) => decide (j.val = i.val + 1)
  | .inl (i, none), .inl (j, some k) => decide (j = i ∧ k.val < d i.val)
  | _, _ => false

def par {h : ℕ} (d : ℕ → ℕ) (x y : Idx h) : Prop := parB d x y = true

instance {h : ℕ} (d : ℕ → ℕ) : DecidableRel (par (h := h) d) := fun _ _ => by
  unfold par; infer_instance

theorem par_asymm {h : ℕ} (d : ℕ → ℕ) (x y : Idx h) (hx : par d x y) : ¬ par d y x := by
  rcases x with ⟨i, _ | k⟩ | r <;> rcases y with ⟨j, _ | l⟩ | r' <;> simp [par, parB] at hx ⊢
  omega

theorem sum_succ_rel {h : ℕ} (F : Fin (h + 1) → Fin (h + 1) → ℝ) :
    ∑ i, ∑ j, (if j.val = i.val + 1 then F i j else 0) = ∑ i : Fin h, F i.castSucc i.succ := by
  rw [Fin.sum_univ_castSucc]
  have h1 : ∑ j : Fin (h + 1), (if j.val = (Fin.last h).val + 1 then F (Fin.last h) j else 0)
      = 0 := by
    refine sum_eq_zero fun j _ => ite_eq_right ?_
    have := j.isLt; simp only [Fin.val_last]; omega
  rw [h1, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i.succ]
  · simp
  · intro j _ hj
    refine ite_eq_right fun h => hj (Fin.ext ?_)
    simpa using h
  · simp

theorem sum_Idx {h : ℕ} (F : Idx h → ℝ) :
    ∑ x, F x = ∑ i, F (nd i) + ∑ i, ∑ k, F (lf i k) + ∑ r : Fin 3, F (.inr r) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, sum_add_distrib]

theorem sum_par {h : ℕ} (d : ℕ → ℕ) (F : Idx h → Idx h → ℝ) :
    ∑ x, ∑ y, (if par d x y then F x y else 0) = ∑ i : Fin h, F (nd i.castSucc) (nd i.succ)
      + ∑ i : Fin (h + 1), ∑ k : Fin 48, if k.val < d i.val then F (nd i) (lf i k) else 0 := by
  rw [sum_Idx]
  have h1 : ∀ i, ∑ y, (if par d (nd i) y then F (nd i) y else 0)
      = ∑ j : Fin (h + 1), (if j.val = i.val + 1 then F (nd i) (nd j) else 0)
        + ∑ k : Fin 48, if k.val < d i.val then F (nd i) (lf i k) else 0 := by
    intro i
    rw [sum_Idx]
    simp only [par, parB, decide_eq_true_eq, Bool.false_eq_true, ite_false, sum_const_zero,
      add_zero]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [ite_and]
    rw [sum_ite_eq' ]; simp
  have h2 : ∀ i k, ∑ y, (if par d (lf i k) y then F (lf i k) y else 0) = 0 := by
    intro i k; exact sum_eq_zero fun y _ => by simp [par, parB]
  have h3 : ∀ r, ∑ y, (if par d (.inr r : Idx h) y then F (.inr r) y else 0) = 0 := by
    intro r; exact sum_eq_zero fun y _ => by simp [par, parB]
  simp only [h1, h2, h3, sum_const_zero, add_zero, sum_add_distrib]
  rw [sum_succ_rel fun i j => F (nd i) (nd j)]

/-! ## Remainders -/

section rem
variable {I : Type} (X : Fin 3 → I → ℝ)

/-- The discrepancy of the types at `j`, weighted by `i`. -/
def DD (i j : I) : ℝ :=
  X 0 i * (X 1 j - X 2 j) ^ 2 + X 1 i * (X 2 j - X 0 j) ^ 2 + X 2 i * (X 0 j - X 1 j) ^ 2

theorem DD_nonneg {X : Fin 3 → I → ℝ} (hX : ∀ τ i, 0 ≤ X τ i) (i j : I) : 0 ≤ DD X i j := by
  have := hX 0 i; have := hX 1 i; have := hX 2 i
  unfold DD; positivity

/-- The edge remainder for a child `j` of `i` with coefficient `a`. -/
noncomputable def Rem (a : ℝ) (i j : I) : ℝ :=
  a * mm X j + psi a * mm X i - 1 / 3 * (sy X i j + sy X j i)

/-- The factored form of a remainder. -/
theorem Rem_eq {a : ℝ} (ha : 0 < a) (i j : I) :
    Rem X a i j = 1 / 3 * (
      (a * X 0 j + (2 * a * cc a - 1) * X 0 i) * ((X 1 j - cc a * X 1 i) * (X 2 j - cc a * X 2 i))
      + (a * X 1 j + (2 * a * cc a - 1) * X 1 i) * ((X 2 j - cc a * X 2 i) * (X 0 j - cc a * X 0 i))
      + (a * X 2 j + (2 * a * cc a - 1) * X 2 i)
        * ((X 0 j - cc a * X 0 i) * (X 1 j - cc a * X 1 i))) := by
  have h1 := cc_eq ha
  have h2 := psi_eq ha
  unfold Rem mm sy
  rw [← h2]
  linear_combination (1 / 3 * (X 0 i * X 1 i * X 2 j + X 0 i * X 2 i * X 1 j
    + X 1 i * X 2 i * X 0 j)) * h1

theorem Rem_ge {X : Fin 3 → I → ℝ} (hX : ∀ τ i, 0 ≤ X τ i) {a : ℝ} (h1 : 1 ≤ a) (h11 : a ≤ 11)
    (i j : I) : -(1 / 3 * DD X i i + 11 / 3 * DD X j j + 4 / 3 * DD X i j + 1 / 3 * DD X j i)
      ≤ Rem X a i j := by
  have ha : 0 < a := by linarith
  rw [Rem_eq X ha]
  have c0 := cc_pos ha
  have c1 : cc a ≤ 1 := cc_le ha one_pos (by linarith)
  have q := cc_eq ha
  have t0 := two_mul_cc ha
  have p1 := psi_le_one h1
  have p2 := psi_eq ha
  set c := cc a
  set t := 2 * a * c - 1 with ht
  -- `t ≤ 4`, because `3 c t = c + 2` and `c ≥ 1/5`
  have c5 : 1 / 5 ≤ c := le_cc ha (by norm_num) (by linarith)
  have t4 : t ≤ 4 := by
    have : 3 * c * t = c + 2 := by rw [ht]; linear_combination 2 * q
    nlinarith
  have ac : a * c ^ 2 ≤ 1 := by linarith
  have key : ∀ x y u v u' v' : ℝ, 0 ≤ x → 0 ≤ y →
      -(a * y * (u - v) ^ 2 + t * x * (u - v) ^ 2 + a * c ^ 2 * y * (u' - v') ^ 2
        + t * c ^ 2 * x * (u' - v') ^ 2)
      ≤ (a * y + t * x) * ((u - c * u') * (v - c * v')) := by
    intro x y u v u' v' hx hy
    have h3 : 0 ≤ a * y + t * x := by positivity
    have h4 : -((u - v) ^ 2 + c ^ 2 * (u' - v') ^ 2) ≤ (u - c * u') * (v - c * v') := by
      nlinarith [sq_nonneg ((u - c * u') + (v - c * v')), sq_nonneg ((u - v) + c * (u' - v')),
        sq_nonneg ((u - c * u')), sq_nonneg ((v - c * v'))]
    have := mul_le_mul_of_nonneg_left h4 h3
    linarith
  have k0 := key (X 0 i) (X 0 j) (X 1 j) (X 2 j) (X 1 i) (X 2 i) (hX _ _) (hX _ _)
  have k1 := key (X 1 i) (X 1 j) (X 2 j) (X 0 j) (X 2 i) (X 0 i) (hX _ _) (hX _ _)
  have k2 := key (X 2 i) (X 2 j) (X 0 j) (X 1 j) (X 0 i) (X 1 i) (hX _ _) (hX _ _)
  have g1 : a * DD X j j ≤ 11 * DD X j j := mul_le_mul_of_nonneg_right h11 (DD_nonneg hX _ _)
  have g2 : t * DD X i j ≤ 4 * DD X i j := mul_le_mul_of_nonneg_right t4 (DD_nonneg hX _ _)
  have g3 : a * c ^ 2 * DD X j i ≤ 1 * DD X j i :=
    mul_le_mul_of_nonneg_right ac (DD_nonneg hX _ _)
  have g4 : t * c ^ 2 * DD X i i ≤ 1 * DD X i i :=
    mul_le_mul_of_nonneg_right (by rw [p2]; exact p1) (DD_nonneg hX _ _)
  unfold DD at g1 g2 g3 g4 ⊢
  linarith

end rem

/-! ## Elimination of the tree -/

section tree
variable {h : ℕ} {d : ℕ → ℕ} {s : ℝ} {e : Fin (h + 1) → ℝ}

/-- The recursion for the effective coefficients on the path. -/
structure EffRec (h : ℕ) (d : ℕ → ℕ) (s : ℝ) (e : Fin (h + 1) → ℝ) : Prop where
  last : e (Fin.last h) = s
  dlast : d h = 0
  le : ∀ i, d i ≤ 48
  step : ∀ i : Fin h, e i.castSucc = s - d i * psi s - psi (e i.succ)
  er : ∀ i, ER (e i)
  sr : SR s

theorem sum_lt (m : ℕ) (hm : m ≤ 48) (r : ℝ) :
    ∑ k : Fin 48, (if k.val < m then r else 0) = m * r := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  have : (univ.filter fun k : Fin 48 => k.val < m) = (univ : Finset (Fin m)).map
      (Fin.castLEEmb hm) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hk => ⟨⟨k, hk⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- The exact decomposition into the root term, edge remainders and isolated products. -/
theorem tree_identity (H : EffRec h d s e) (X : Fin 3 → Idx h → ℝ) :
    s * ∑ x, mm X x - 1 / 3 * ∑ x, ∑ y, (if par d x y then sy X x y + sy X y x else 0)
      = e 0 * mm X (nd 0) + ∑ i : Fin h, Rem X (e i.succ) (nd i.castSucc) (nd i.succ)
        + ∑ i : Fin (h + 1), ∑ k : Fin 48, (if k.val < d i then Rem X s (nd i) (lf i k) else 0)
        + s * (∑ i : Fin (h + 1), ∑ k : Fin 48, (if k.val < d i then 0 else mm X (lf i k))
            + ∑ r : Fin 3, mm X (.inr r)) := by
  rw [sum_Idx, sum_par d fun x y => sy X x y + sy X y x]
  have h1 : ∀ i : Fin (h + 1), ∑ k : Fin 48, (if k.val < d i then Rem X s (nd i) (lf i k) else 0)
      = s * ∑ k : Fin 48, mm X (lf i k)
        - s * ∑ k : Fin 48, (if k.val < d i then 0 else mm X (lf i k))
        + d i * (psi s * mm X (nd i))
        - 1 / 3 * ∑ k : Fin 48, (if k.val < d i then sy X (nd i) (lf i k) + sy X (lf i k) (nd i)
            else 0) := by
    intro i
    rw [← sum_lt (d i) (H.le i), mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold Rem
    split_ifs <;> ring
  have h2 : ∑ i : Fin h, Rem X (e i.succ) (nd i.castSucc) (nd i.succ)
      = ∑ i : Fin h, e i.succ * mm X (nd i.succ)
        + ∑ i : Fin h, (s - e i.castSucc - d i * psi s) * mm X (nd i.castSucc)
        - 1 / 3 * ∑ i : Fin h, (sy X (nd i.castSucc) (nd i.succ)
            + sy X (nd i.succ) (nd i.castSucc)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold Rem
    have := H.step i
    rw [show s - e i.castSucc - d i * psi s = psi (e i.succ) by rw [this]; ring]
  have h3 := Fin.sum_univ_succ fun i : Fin (h + 1) => e i * mm X (nd i)
  have h4 := Fin.sum_univ_castSucc fun i : Fin (h + 1) => e i * mm X (nd i)
  have h5 := Fin.sum_univ_castSucc fun i : Fin (h + 1) => (d i : ℝ) * (psi s * mm X (nd i))
  have h6 := Fin.sum_univ_castSucc fun i : Fin (h + 1) => mm X (nd i)
  have h7 : ∑ i : Fin h, (s - e i.castSucc - d i * psi s) * mm X (nd i.castSucc)
      = s * ∑ i : Fin h, mm X (nd i.castSucc) - ∑ i : Fin h, e i.castSucc * mm X (nd i.castSucc)
        - ∑ i : Fin h, (d i : ℝ) * (psi s * mm X (nd i.castSucc)) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [Fin.val_castSucc, Fin.val_last, H.dlast, H.last, Nat.cast_zero, zero_mul,
    add_zero] at h4 h5
  rw [h2, h7, sum_congr rfl fun i _ => h1 i]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [h5, h6]
  linarith

end tree

/-! ## The control maps -/

/-- Labels of the 51 control maps: identity, next, previous, and 48 leaf exchanges. -/
abbrev Lab := Fin 3 ⊕ Fin 48

def nxt {h : ℕ} (i : Fin (h + 1)) : Fin (h + 1) := if hi : i.val < h then ⟨i + 1, by omega⟩ else i
def prv {h : ℕ} (i : Fin (h + 1)) : Fin (h + 1) := ⟨i - 1, by omega⟩

def fm {h : ℕ} : Lab → Idx h → Idx h
  | .inl 0, x => x
  | .inl 1, .inl (i, none) => .inl (nxt i, none)
  | .inl 2, .inl (i, none) => .inl (prv i, none)
  | .inr k, .inl (i, o) => .inl (i, Equiv.swap none (some k) o)
  | _, x => x

section controls
variable {h : ℕ} {d : ℕ → ℕ} {X : Fin 3 → Idx h → ℝ}

/-- The total control deficit when every type has total weight one. -/
def DefN (X : Fin 3 → Idx h → ℝ) : ℝ := ∑ l : Lab, ∑ x, DD X x (fm l x)

theorem path_le (F : Idx h → ℝ) (hF : ∀ x, 0 ≤ F x) : ∑ i, F (nd i) ≤ ∑ x, F x := by
  rw [sum_Idx]
  have h1 : 0 ≤ ∑ i, ∑ k, F (lf i k) := sum_nonneg fun i _ => sum_nonneg fun k _ => hF _
  have h2 : 0 ≤ ∑ r : Fin 3, F (.inr r) := sum_nonneg fun r _ => hF _
  linarith

theorem leaf_le (F : Idx h → ℝ) (hF : ∀ x, 0 ≤ F x) : ∑ i, ∑ k, F (lf i k) ≤ ∑ x, F x := by
  rw [sum_Idx]
  have h1 : 0 ≤ ∑ i, F (nd i) := sum_nonneg fun i _ => hF _
  have h2 : 0 ≤ ∑ r : Fin 3, F (.inr r) := sum_nonneg fun r _ => hF _
  linarith

/-- All edge losses together are at most `32` times the control deficit. -/
theorem loss_le (hX : ∀ τ i, 0 ≤ X τ i) :
    (∑ i : Fin h, (1 / 3 * DD X (nd i.castSucc) (nd i.castSucc)
        + 11 / 3 * DD X (nd i.succ) (nd i.succ) + 4 / 3 * DD X (nd i.castSucc) (nd i.succ)
        + 1 / 3 * DD X (nd i.succ) (nd i.castSucc)))
      + ∑ i : Fin (h + 1), ∑ k : Fin 48, (1 / 3 * DD X (nd i) (nd i)
        + 11 / 3 * DD X (lf i k) (lf i k) + 4 / 3 * DD X (nd i) (lf i k)
        + 1 / 3 * DD X (lf i k) (nd i)) ≤ 32 * DefN X := by
  have n := fun i j => DD_nonneg hX i j
  have e0 : DefN X = ∑ x, DD X x x + ∑ x, DD X x (fm (.inl 1) x) + ∑ x, DD X x (fm (.inl 2) x)
      + ∑ k : Fin 48, ∑ x, DD X x (fm (.inr k) x) := by
    unfold DefN; rw [Fintype.sum_sum_type, Fin.sum_univ_three]; rfl
  have b0 := path_le (fun x => DD X x x) fun x => n x x
  have b0' := leaf_le (fun x => DD X x x) fun x => n x x
  have b1 := path_le (fun x => DD X x (fm (.inl 1) x)) fun x => n _ _
  have b2 := path_le (fun x => DD X x (fm (.inl 2) x)) fun x => n _ _
  have b3 : ∑ i : Fin (h + 1), ∑ k : Fin 48, (DD X (nd i) (lf i k) + DD X (lf i k) (nd i))
      ≤ ∑ k : Fin 48, ∑ x, DD X x (fm (.inr k) x) := by
    rw [sum_comm]
    refine sum_le_sum fun k _ => ?_
    rw [sum_Idx, sum_add_distrib]
    have h1 : ∑ i, DD X (lf i k) (nd i) ≤ ∑ i, ∑ l, DD X (lf i l) (fm (.inr k) (lf i l)) := by
      refine sum_le_sum fun i _ => ?_
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun l => DD X (lf i l)
        (fm (.inr k) (lf i l))) (fun l _ => n _ _) (mem_univ k))
      simp [fm]
    have h2 : 0 ≤ ∑ r : Fin 3, DD X (.inr r) (fm (.inr k) (.inr r)) := sum_nonneg fun r _ => n _ _
    have h3 : ∑ i, DD X (nd i) (fm (.inr k) (nd i)) = ∑ i, DD X (nd i) (lf i k) := by
      simp [fm]
    rw [h3]; linarith
  have c1 : ∑ i : Fin h, DD X (nd i.castSucc) (nd i.succ)
      ≤ ∑ i, DD X (nd i) (fm (.inl 1) (nd i)) := by
    rw [Fin.sum_univ_castSucc]
    have : ∀ i : Fin h, fm (.inl 1) (nd i.castSucc) = nd i.succ := by
      intro i; simp [fm, nxt, Fin.ext_iff]
    simp only [this]
    linarith [n (nd (Fin.last h)) (fm (.inl 1) (nd (Fin.last h)))]
  have c2 : ∑ i : Fin h, DD X (nd i.succ) (nd i.castSucc)
      ≤ ∑ i, DD X (nd i) (fm (.inl 2) (nd i)) := by
    rw [Fin.sum_univ_succ]
    have : ∀ i : Fin h, fm (.inl 2) (nd i.succ) = nd i.castSucc := by
      intro i; simp [fm, prv, Fin.ext_iff]
    simp only [this]
    linarith [n (nd (0 : Fin (h + 1))) (fm (.inl 2) (nd 0))]
  have c3 : ∑ i : Fin h, DD X (nd i.castSucc) (nd i.castSucc) ≤ ∑ i, DD X (nd i) (nd i) := by
    rw [Fin.sum_univ_castSucc fun i => DD X (nd i) (nd i)]
    linarith [n (nd (Fin.last h)) (nd (Fin.last h))]
  have c4 : ∑ i : Fin h, DD X (nd i.succ) (nd i.succ) ≤ ∑ i, DD X (nd i) (nd i) := by
    rw [Fin.sum_univ_succ fun i => DD X (nd i) (nd i)]
    linarith [n (nd (0 : Fin (h + 1))) (nd 0)]
  have b4 : 0 ≤ ∑ i : Fin (h + 1), ∑ k : Fin 48, DD X (lf i k) (nd i) :=
    sum_nonneg fun i _ => sum_nonneg fun k _ => n _ _
  have b5 : 0 ≤ ∑ i : Fin (h + 1), ∑ k : Fin 48, DD X (nd i) (lf i k) :=
    sum_nonneg fun i _ => sum_nonneg fun k _ => n _ _
  have b6 : 0 ≤ ∑ i : Fin h, DD X (nd i.succ) (nd i.castSucc) := sum_nonneg fun i _ => n _ _
  have b7 : 0 ≤ ∑ i : Fin h, DD X (nd i.castSucc) (nd i.succ) := sum_nonneg fun i _ => n _ _
  have b8 : 0 ≤ ∑ i, DD X (nd i) (nd i) := sum_nonneg fun i _ => n _ _
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    at b3 ⊢
  rw [e0]
  push_cast
  linarith

/-- The tree polynomial is bounded below by its root term. -/
theorem tree_certificate {s : ℝ} {e : Fin (h + 1) → ℝ} (H : EffRec h d s e)
    (hX : ∀ τ i, 0 ≤ X τ i) :
    e 0 * mm X (nd 0) - 32 * DefN X ≤ s * ∑ x, mm X x
      - 1 / 3 * ∑ x, ∑ y, (if par d x y then sy X x y + sy X y x else 0) := by
  rw [tree_identity H]
  have hm : ∀ x, 0 ≤ mm X x := fun x => mul_nonneg (mul_nonneg (hX _ _) (hX _ _)) (hX _ _)
  have n := fun i j => DD_nonneg hX i j
  have h1 : 0 ≤ s * (∑ i : Fin (h + 1), ∑ k : Fin 48, (if k.val < d i then 0 else mm X (lf i k))
            + ∑ r : Fin 3, mm X (.inr r)) := by
    refine mul_nonneg H.sr.er.pos.le (add_nonneg (sum_nonneg fun i _ => sum_nonneg fun k _ => ?_)
      (sum_nonneg fun r _ => hm _))
    split_ifs <;> simp [hm]
  have h2 := loss_le hX
  have h3 : -∑ i : Fin h, (1 / 3 * DD X (nd i.castSucc) (nd i.castSucc)
        + 11 / 3 * DD X (nd i.succ) (nd i.succ) + 4 / 3 * DD X (nd i.castSucc) (nd i.succ)
        + 1 / 3 * DD X (nd i.succ) (nd i.castSucc))
      ≤ ∑ i : Fin h, Rem X (e i.succ) (nd i.castSucc) (nd i.succ) := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun i _ => Rem_ge hX (H.er _).one_le (H.er _).2 _ _
  have h4 : -∑ i : Fin (h + 1), ∑ k : Fin 48, (1 / 3 * DD X (nd i) (nd i)
        + 11 / 3 * DD X (lf i k) (lf i k) + 4 / 3 * DD X (nd i) (lf i k)
        + 1 / 3 * DD X (lf i k) (nd i))
      ≤ ∑ i : Fin (h + 1), ∑ k : Fin 48, (if k.val < d i then Rem X s (nd i) (lf i k) else 0) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_le_sum fun k _ => ?_
    split_ifs
    · exact Rem_ge hX H.sr.er.one_le H.sr.er.2 _ _
    · have := n (nd i) (nd i); have := n (lf i k) (lf i k); have := n (nd i) (lf i k)
      have := n (lf i k) (nd i); linarith
  linarith

end controls

end MubayiInitialInterval
