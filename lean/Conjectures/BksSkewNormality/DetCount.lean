import Conjectures.BksSkewNormality.Transpose
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The determinant for the number of skew tableaux and its first moves

`Fd l v` is the determinant with entries `1 / (l i - i - v j)!`.  At `v j = m j - j` it is the
number of standard tableaux of `l / m` divided by `n!`.  Moves of one, two, three and twice two
units in the coordinates give signed counts of tableaux by the pattern of the first labels.
-/

open scoped Classical
open Finset Matrix

namespace BksSkewNormality

/-- The reciprocal factorial, zero at negative integers. -/
noncomputable def rf (x : ℤ) : ℝ := if x < 0 then 0 else 1 / (x.toNat.factorial : ℝ)

theorem rf_neg {x : ℤ} (h : x < 0) : rf x = 0 := by simp [rf, h]

theorem rf_zero : rf 0 = 1 := by simp [rf]

theorem mul_rf (x : ℤ) : (x : ℝ) * rf x = rf (x - 1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [rf_neg h, rf_neg (by omega), mul_zero]
  · subst h; simp [rf_neg]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = n + 1 := ⟨(x - 1).toNat, by omega⟩
    have h1 : ((n : ℤ) + 1).toNat = n + 1 := by omega
    have h2 : ((n : ℤ) + 1 - 1).toNat = n := by omega
    rw [rf, rf, ite_eq_right (by omega), ite_eq_right (by omega), h1, h2, Nat.factorial_succ]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp

variable {h : ℕ}

/-- The matrix with entries `1 / (l i - i - v j - k)!`. -/
noncomputable def Mk (l : ℕ → ℕ) (v : Fin h → ℤ) (k : ℤ) : Matrix (Fin h) (Fin h) ℝ :=
  Matrix.of fun i j => rf ((l i : ℤ) - i - v j - k)

/-- The determinant as a function of the column coordinates. -/
noncomputable def Fd (l : ℕ → ℕ) (v : Fin h → ℤ) : ℝ := (Mk l v 0).det

/-- The column coordinates of the inner partition. -/
def tv (h : ℕ) (m : ℕ → ℕ) : Fin h → ℤ := fun j => (m j : ℤ) - j

theorem tv_up (m : ℕ → ℕ) (a : Fin h) : tv h (up m a) = tv h m + Pi.single a 1 := by
  funext j
  simp only [tv, up, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> push_cast <;> ring

theorem Fd_perm (l : ℕ → ℕ) (v : Fin h → ℤ) (σ : Equiv.Perm (Fin h)) :
    Fd l (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) * Fd l v := by
  have : Mk l (v ∘ σ) 0 = (Mk l v 0).submatrix id σ := by ext i j; simp [Mk]
  rw [Fd, this, Matrix.det_permute']; simp [Fd]

theorem Fd_tie (l : ℕ → ℕ) {v : Fin h → ℤ} {i j : Fin h} (hij : i ≠ j) (e : v i = v j) :
    Fd l v = 0 :=
  Matrix.det_zero_of_column_eq hij fun k => by simp [Mk, e]

/-- The determinant vanishes when a corner block of the matrix is zero. -/
theorem Fd_block (l : ℕ → ℕ) {v : Fin h → ℤ} (a : Fin h)
    (H : ∀ i j : Fin h, a ≤ i → j ≤ a → (l i : ℤ) - i < v j) : Fd l v = 0 := by
  rw [Fd, Matrix.det_apply]
  refine sum_eq_zero fun σ _ => ?_
  have : ∃ j, j ≤ a ∧ a ≤ σ j := by
    by_contra hc
    push Not at hc
    have h1 : (Iic a).image σ ⊆ Iio a := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      exact mem_Iio.2 (hc j (mem_Iic.1 hj))
    have h2 := card_le_card h1
    rw [card_image_of_injective _ σ.injective, Fin.card_Iic, Fin.card_Iio] at h2; omega
  obtain ⟨j, hj, hj'⟩ := this
  rw [prod_eq_zero (mem_univ j), smul_zero]
  have := H (σ j) j hj' hj
  simp only [Mk, Matrix.of_apply]
  exact rf_neg (by omega)

theorem Fd_sum (l : ℕ → ℕ) {v : Fin h → ℤ}
    (H : ∑ i : Fin h, ((l i : ℤ) - i) < ∑ j, v j) : Fd l v = 0 := by
  rw [Fd, Matrix.det_apply]
  refine sum_eq_zero fun σ _ => ?_
  have : ∃ j, (l (σ j) : ℤ) - (σ j : ℕ) < v j := by
    by_contra hc
    push Not at hc
    have h1 := sum_le_sum fun j (_ : j ∈ univ) => hc j
    rw [Equiv.sum_comp σ fun i : Fin h => (l i : ℤ) - i] at h1; omega
  obtain ⟨j, hj⟩ := this
  rw [prod_eq_zero (mem_univ j), smul_zero]
  simp only [Mk, Matrix.of_apply]
  exact rf_neg (by omega)

/-- Replacing one column at a time gives the trace of the product with the adjugate. -/
theorem sum_det_updateCol (A B : Matrix (Fin h) (Fin h) ℝ) :
    ∑ j, (A.updateCol j fun i => B i j).det = (A.adjugate * B).trace := by
  rw [Matrix.trace]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

theorem Fd_single (l : ℕ → ℕ) (v : Fin h → ℤ) (a : Fin h) (k : ℤ) :
    Fd l (v + Pi.single a k) = ((Mk l v 0).updateCol a fun i => Mk l v k i a).det := by
  rw [Fd]; congr 1; ext i j
  rw [Matrix.updateCol_apply]
  split_ifs with hj
  · subst hj; simp only [Mk, Matrix.of_apply, Pi.add_apply, Pi.single_eq_same]; congr 1; ring
  · simp only [Mk, Matrix.of_apply, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]

theorem sum_Fd_single (l : ℕ → ℕ) (v : Fin h → ℤ) (k : ℤ) :
    ∑ a, Fd l (v + Pi.single a k) = ((Mk l v 0).adjugate * Mk l v k).trace := by
  simp only [Fd_single]
  exact sum_det_updateCol _ _

/-- The one-step recursion for all coordinate vectors. -/
theorem Mk_succ (l : ℕ → ℕ) (v : Fin h → ℤ) (k : ℤ) : Mk l v (k + 1) =
    Matrix.diagonal (fun i : Fin h => (l i : ℝ) - i) * Mk l v k -
      Mk l v k * Matrix.diagonal (fun j => (v j : ℝ)) - (k : ℝ) • Mk l v k := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul]
  simp only [Mk, Matrix.of_apply]
  rw [show (l i : ℤ) - i - v j - (k + 1) = (l i : ℤ) - i - v j - k - 1 by ring, ← mul_rf]
  push_cast; ring

theorem sum_Fd_one (l : ℕ → ℕ) (v : Fin h → ℤ) : ∑ a, Fd l (v + Pi.single a 1) =
    ((∑ i : Fin h, ((l i : ℤ) - i) - ∑ j, v j : ℤ) : ℝ) * Fd l v := by
  rw [sum_Fd_single, show (1 : ℤ) = 0 + 1 by ring, Mk_succ]
  simp only [Int.cast_zero, zero_smul, sub_zero, Matrix.mul_sub, Matrix.trace_sub]
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate, ← Matrix.mul_assoc,
    Matrix.adjugate_mul, Fd]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_diagonal, smul_eq_mul]
  push_cast; ring

/-! ## The first letter of a row word -/

/-- The rows in which the label `1` can be placed. -/
def Adm (m l : ℕ → ℕ) (a : ℕ) : Prop := m a < l a ∧ Antitone (up m a)

theorem Prof.sum_first {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l) (hh : ∀ i, h ≤ i → l i = 0)
    (hs : 0 < s.card) (g : List ℕ → ℝ) : ∑ w ∈ RW s, g w =
      ∑ a : Fin h, if Adm m l a then ∑ w ∈ RW (s.erase (a.val, m a)), g (a.val :: w) else 0 := by
  rw [← sum_filter, sum_sigma']
  symm
  refine sum_bij (fun x _ => x.1.val :: x.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, w⟩ hx
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have h4 := (hp.step h1 h2).mem_RW.1 h3
    exact hp.mem_RW.2 ⟨⟨h2, h4.1⟩, fun i => by rw [← up_count]; exact h4.2 i⟩
  · rintro ⟨a, w⟩ _ ⟨b, w'⟩ _ e
    obtain ⟨e1, rfl⟩ := List.cons.inj e
    obtain rfl := Fin.ext e1
    rfl
  · intro w hw
    have h1 := hp.mem_RW.1 hw
    cases w with
    | nil =>
      exfalso
      obtain ⟨⟨i, j⟩, hij⟩ := card_pos.1 hs
      have := (hp.mem i j).1 hij; have := h1.2 i; simp at this; omega
    | cons a w =>
      have h2 : m a < l a := by rw [← h1.2 a]; simp
      have h3 : a < h := by by_contra hc; have := hh a (by omega); omega
      refine ⟨⟨⟨a, h3⟩, w⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_filter, mem_univ, true_and]
      exact ⟨⟨h2, h1.1.1⟩, (hp.step h2 h1.1.1).mem_RW.2 ⟨h1.1.2, fun i => by
        rw [up_count]; exact h1.2 i⟩⟩
  · intros; rfl

theorem Prof.card_eq {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l) (hh : ∀ i, h ≤ i → l i = 0) :
    (s.card : ℤ) = ∑ i : Fin h, ((l i : ℤ) - i) - ∑ j, tv h m j := by
  rw [← sum_sub_distrib, card_eq_sum_card_fiberwise (f := Prod.fst) (t := range h)]
  · rw [sum_range]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    have h1 := hp.rowSize i; have h2 := hp.le i
    unfold BksSkewNormality.rowSize at h1
    rw [h1]; simp only [tv]; push_cast [h2]; ring
  · rintro ⟨i, j⟩ hij
    have := (hp.mem i j).1 (mem_coe.1 hij)
    simp only [coe_range, Set.mem_Iio]
    by_contra hc
    have := hh i (by omega); omega

/-- A row that cannot receive the label `1` gives a tie or a zero block. -/
theorem not_adm {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l) {a : Fin h} (ha : ¬ Adm m l a) :
    (∃ b : Fin h, b.val + 1 = a.val ∧ tv h (up m a) b = tv h (up m a) a) ∨
      ∀ i j : Fin h, a ≤ i → j ≤ a → (l i : ℤ) - i < tv h (up m a) j := by
  by_cases h1 : m a < l a
  · left
    have h2 : ¬ Antitone (up m a) := fun h2 => ha ⟨h1, h2⟩
    rw [antitone_iff_succ] at h2
    push Not at h2
    obtain ⟨i, hi⟩ := h2
    have h3 := hp.am (Nat.le_succ i)
    simp only [up, Nat.succ_eq_add_one] at hi h3
    have h4 : i + 1 = a.val := by by_contra hc; simp only [hc, ite_false] at hi; omega
    refine ⟨⟨i, by omega⟩, h4, ?_⟩
    have h5 : i ≠ a.val := by omega
    simp only [h4, h5, ite_true, ite_false] at hi
    simp only [tv, up, h5, ite_true, ite_false]
    rw [h4] at h3; omega
  · right
    intro i j hi hj
    have h2 := hp.al (show a.val ≤ i.val from hi)
    have h3 := hp.am (show j.val ≤ a.val from hj)
    have h4 : a.val ≤ i.val := hi
    have h5 : j.val ≤ a.val := hj
    simp only [tv, up]
    split_ifs with h6
    · omega
    · omega

/-- The number of standard tableaux is `n!` times the determinant. -/
theorem Prof.card_RW_eq {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l)
    (hh : ∀ i, h ≤ i → l i = 0) : ((RW s).card : ℝ) = (s.card.factorial : ℝ) * Fd l (tv h m) := by
  induction hn : s.card generalizing s m with
  | zero =>
    obtain rfl := card_eq_zero.1 hn
    have h1 : RW ∅ = {[]} := by
      ext w
      rw [mem_singleton]
      constructor
      · intro hw
        obtain ⟨L, hL, rfl⟩ := mem_image.1 hw
        have := (mem_LX.1 hL).length
        simp at this; simp [this]
      · rintro rfl
        exact mem_image.2 ⟨[], mem_LX.2 ⟨rfl, List.Pairwise.nil⟩, rfl⟩
    have h2 : ∀ i, l i = m i := fun i => by
      by_contra hc
      have := hp.le i
      exact absurd ((hp.mem i (m i)).2 ⟨le_rfl, by omega⟩) (notMem_empty _)
    rw [h1, Fd, Matrix.det_of_isUpperTriangular]
    · simp [Mk, tv, h2, rf_zero]
    · intro i j hij
      have h3 := hp.am (show j.val ≤ i.val from le_of_lt hij)
      have h4 : j.val < i.val := hij
      simp only [Mk, Matrix.of_apply]
      exact rf_neg (by simp only [tv, h2]; omega)
  | succ n ih =>
    have h1 := hp.sum_first hh (by omega) fun _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : ∀ a : Fin h, (if Adm m l a then ((RW (s.erase (a.val, m a))).card : ℝ) else 0) =
        (n.factorial : ℝ) * Fd l (tv h m + Pi.single a 1) := by
      intro a
      rw [← tv_up]
      split_ifs with ha
      · refine ih (hp.step ha.1 ha.2) ?_
        rw [card_erase_of_mem ((hp.mem _ _).2 ⟨le_rfl, ha.1⟩)]; omega
      · rcases not_adm hp ha with ⟨b, hb, e⟩ | H
        · rw [Fd_tie l (by rintro rfl; omega) e, mul_zero]
        · rw [Fd_block l a H, mul_zero]
    rw [h1, sum_congr rfl fun a _ => h2 a, ← mul_sum, sum_Fd_one, ← hp.card_eq hh, hn,
      Nat.factorial_succ]
    push_cast; ring

/-! ## Two and three steps -/

/-- The sign of the first step of a pattern: `-1` for a descent. -/
noncomputable def sg : List Bool → ℝ
  | b :: _ => if b then -1 else 1
  | [] => 1

/-- `1` if the first two steps agree and `-1/2` otherwise. -/
noncomputable def rib : List Bool → ℝ
  | b :: c :: _ => if b = c then 1 else -1 / 2
  | _ => 1

theorem swap_tie {v : Fin h → ℤ} {i j : Fin h} (e : v i = v j) : v ∘ Equiv.swap i j = v := by
  funext x
  rcases eq_or_ne x i with rfl | hi
  · simp [e]
  rcases eq_or_ne x j with rfl | hj
  · simp [e]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem single_swap (i j b : Fin h) (k : ℤ) : (Pi.single b k : Fin h → ℤ) ∘ Equiv.swap i j =
    Pi.single (Equiv.swap i j b) k := by
  funext x
  simp only [Function.comp, Pi.single_apply]
  congr 1
  rw [eq_iff_iff]; exact ⟨fun h => by rw [← h, Equiv.swap_apply_self], fun h => by
    rw [h, Equiv.swap_apply_self]⟩

/-- Alternating functions of the coordinates that vanish on zero blocks. -/
structure Alt (l : ℕ → ℕ) (Γ : (Fin h → ℤ) → ℝ) : Prop where
  perm : ∀ (v : Fin h → ℤ) (σ : Equiv.Perm (Fin h)), Γ (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) * Γ v
  block : ∀ (v : Fin h → ℤ) (a : Fin h),
    (∀ i j : Fin h, a ≤ i → j ≤ a → (l i : ℤ) - i < v j) → Γ v = 0

theorem Alt.tie {l : ℕ → ℕ} {Γ : (Fin h → ℤ) → ℝ} (H : Alt l Γ) {v : Fin h → ℤ} {i j : Fin h}
    (hij : i ≠ j) (e : v i = v j) : Γ v = 0 := by
  have h1 := H.perm v (Equiv.swap i j)
  rw [swap_tie e, Equiv.Perm.sign_swap hij] at h1
  push_cast at h1; linarith

theorem Alt.block_add {l : ℕ → ℕ} {Γ : (Fin h → ℤ) → ℝ} (H : Alt l Γ) {v : Fin h → ℤ} (a : Fin h)
    (hv : ∀ i j : Fin h, a ≤ i → j ≤ a → (l i : ℤ) - i < v j) {u : Fin h → ℤ} (hu : 0 ≤ u) :
    Γ (v + u) = 0 :=
  H.block _ a fun i j hi hj => by
    have := hv i j hi hj; have := hu j; simp only [Pi.zero_apply, Pi.add_apply] at *; omega

theorem alt_Fd (l : ℕ → ℕ) : Alt l (Fd (h := h) l) := ⟨Fd_perm l, fun _ a H => Fd_block l a H⟩

theorem Alt.smul {l : ℕ → ℕ} {Γ : (Fin h → ℤ) → ℝ} (H : Alt l Γ) (c : ℝ) :
    Alt l fun v => c * Γ v :=
  ⟨fun v σ => by rw [H.perm]; ring, fun v a hv => by rw [H.block v a hv, mul_zero]⟩

theorem Alt.sum_single {l : ℕ → ℕ} {Γ : (Fin h → ℤ) → ℝ} (H : Alt l Γ) (k : ℕ) :
    Alt l fun v => ∑ a, Γ (v + Pi.single a (k : ℤ)) := by
  refine ⟨fun v σ => ?_, fun v a hv => sum_eq_zero fun b _ => H.block_add a hv ?_⟩
  · rw [mul_sum]
    conv_rhs => rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun a _ => ?_
    rw [← H.perm]
    congr 1
    funext x
    simp only [Pi.add_apply, Function.comp, Pi.single_apply, σ.injective.eq_iff]
  · exact Pi.single_nonneg.2 (by positivity)

/-- A sum over one more step from a tie vanishes. -/
theorem Alt.sum_tie {l : ℕ → ℕ} {Γ : (Fin h → ℤ) → ℝ} (H : Alt l Γ) {v : Fin h → ℤ} {i j : Fin h}
    (hij : i ≠ j) (e : v i = v j) (g : Fin h → ℝ) (hg : g i = g j) :
    ∑ b, g b * Γ (v + Pi.single b 1) = 0 := by
  have h1 := Equiv.sum_comp (Equiv.swap i j) fun b => g b * Γ (v + Pi.single b 1)
  have h2 : ∀ b, g (Equiv.swap i j b) * Γ (v + Pi.single (Equiv.swap i j b) 1) =
      -(g b * Γ (v + Pi.single b 1)) := by
    intro b
    have h3 : v + Pi.single (Equiv.swap i j b) 1 = (v + Pi.single b 1) ∘ Equiv.swap i j := by
      rw [Pi.add_comp, swap_tie e, single_swap]
    have h4 : g (Equiv.swap i j b) = g b := by
      rcases eq_or_ne b i with rfl | hi
      · simp [hg]
      rcases eq_or_ne b j with rfl | hj
      · simp [hg]
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    rw [h3, H.perm, Equiv.Perm.sign_swap hij, h4]; push_cast; ring
  rw [sum_congr rfl fun b _ => h2 b, sum_neg_distrib] at h1
  linarith

/-- A sum over two more steps from a tie vanishes. -/
theorem Alt.sum_tie_two {l : ℕ → ℕ} {Γ : (Fin h → ℤ) → ℝ} (H : Alt l Γ) {v : Fin h → ℤ}
    {i j : Fin h} (hij : i ≠ j) (e : v i = v j) (g : Fin h → Fin h → ℝ)
    (hg : ∀ b c, ¬ (b = i ∧ c = j) → ¬ (b = j ∧ c = i) →
      g (Equiv.swap i j b) (Equiv.swap i j c) = g b c) :
    ∑ b, ∑ c, g b c * Γ (v + Pi.single b 1 + Pi.single c 1) = 0 := by
  have h1 := Equiv.sum_comp (Equiv.swap i j) fun b =>
    ∑ c, g b c * Γ (v + Pi.single b 1 + Pi.single c 1)
  have h2 : ∀ b, ∑ c, g (Equiv.swap i j b) c *
        Γ (v + Pi.single (Equiv.swap i j b) 1 + Pi.single c 1) =
      -∑ c, g b c * Γ (v + Pi.single b 1 + Pi.single c 1) := by
    intro b
    conv_lhs => rw [← Equiv.sum_comp (Equiv.swap i j)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    have h3 : v + Pi.single (Equiv.swap i j b) 1 + Pi.single (Equiv.swap i j c) 1 =
        (v + Pi.single b 1 + Pi.single c 1) ∘ Equiv.swap i j := by
      rw [Pi.add_comp, Pi.add_comp, swap_tie e, single_swap, single_swap]
    rw [h3, H.perm, Equiv.Perm.sign_swap hij]
    by_cases h4 : b = i ∧ c = j
    · obtain ⟨rfl, rfl⟩ := h4
      rw [H.tie hij (v := v + Pi.single b 1 + Pi.single c 1)
        (by simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, e])]; ring
    by_cases h5 : b = j ∧ c = i
    · obtain ⟨rfl, rfl⟩ := h5
      rw [H.tie hij (v := v + Pi.single b 1 + Pi.single c 1)
        (by simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, e])]; ring
    rw [hg b c h4 h5]; push_cast; ring
  rw [sum_congr rfl fun b _ => h2 b, sum_neg_distrib] at h1
  linarith

/-- One admissible step; the inadmissible ones contribute zero. -/
theorem Prof.step_sum {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l) {Γ : (Fin h → ℤ) → ℝ}
    (H : Alt l Γ) (g : Fin h → ℝ) :
    ∑ a : Fin h, (if Adm m l a then g a * Γ (tv h (up m a)) else 0) =
      ∑ a : Fin h, g a * Γ (tv h m + Pi.single a 1) := by
  refine sum_congr rfl fun a _ => ?_
  rw [← tv_up]
  split_ifs with ha
  · rfl
  · rcases not_adm hp ha with ⟨b, hb, e⟩ | hB
    · rw [H.tie (by rintro rfl; omega) e, mul_zero]
    · rw [H.block _ a hB, mul_zero]

theorem Adm.erase {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l) {a : ℕ} (ha : Adm m l a) :
    Prof (s.erase (a, m a)) (up m a) l ∧ (s.erase (a, m a)).card = s.card - 1 :=
  ⟨hp.step ha.1 ha.2, card_erase_of_mem ((hp.mem _ _).2 ⟨le_rfl, ha.1⟩)⟩

/-- The sign of a pair of letters. -/
noncomputable def sg' (a b : Fin h) : ℝ := if a.val < b.val then -1 else 1

/-- Two steps with the sign of the comparison. -/
theorem Prof.sum_sg {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l) (hh : ∀ i, h ≤ i → l i = 0)
    (hs : 2 ≤ s.card) (G : List ℕ → ℝ) {Γ : (Fin h → ℤ) → ℝ} (H : Alt l Γ)
    (hG : ∀ s' m', Prof s' m' l → s'.card = s.card - 2 → ∑ w ∈ RW s', G w = Γ (tv h m')) :
    ∑ w ∈ RW s, sg (dsc w) * G (w.drop 2) = ∑ a, Γ (tv h m + Pi.single a 2) := by
  have h1 : ∑ w ∈ RW s, sg (dsc w) * G (w.drop 2) = ∑ a : Fin h, if Adm m l a then
      ∑ b, sg' a b * Γ (tv h m + Pi.single a 1 + Pi.single b 1) else 0 := by
    rw [hp.sum_first hh (by omega)]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · obtain ⟨p1, c1⟩ := ha.erase hp
      rw [p1.sum_first hh (by omega), ← tv_up, ← p1.step_sum H]
      refine sum_congr rfl fun b _ => ?_
      split_ifs with hb
      · obtain ⟨p2, c2⟩ := hb.erase p1
        rw [← hG _ _ p2 (by omega), mul_sum]
        refine sum_congr rfl fun w _ => ?_
        simp [dsc, sg, sg']
      · rfl
    · rfl
  have h2 : ∑ w ∈ RW s, sg (dsc w) * G (w.drop 2) = ∑ a : Fin h,
      ∑ b, sg' a b * Γ (tv h m + Pi.single a 1 + Pi.single b 1) := by
    rw [h1]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rfl
    · symm
      rw [← tv_up]
      rcases not_adm hp ha with ⟨b, hb, e⟩ | hB
      · refine H.sum_tie (by rintro rfl; omega) e _ ?_
        simp only [sg']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · exact sum_eq_zero fun b _ => by
          rw [H.block_add a hB (Pi.single_nonneg.2 (by norm_num)), mul_zero]
  have h3 : ∑ a : Fin h, ∑ b, sg' a b * Γ (tv h m + Pi.single a 1 + Pi.single b 1) =
      ∑ a : Fin h, ∑ b, sg' b a * Γ (tv h m + Pi.single a 1 + Pi.single b 1) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [add_right_comm]
  have h4 : ∑ a : Fin h, ∑ b, (sg' a b + sg' b a) * Γ (tv h m + Pi.single a 1 + Pi.single b 1) =
      2 * ∑ a, Γ (tv h m + Pi.single a 2) := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single a]
    · rw [add_assoc, ← Pi.single_add]; norm_num [sg']
    · intro b _ hb
      have : b.val ≠ a.val := fun h => hb (Fin.ext h)
      have h5 : sg' a b + sg' b a = 0 := by
        simp only [sg']; split_ifs <;> first | omega | norm_num
      rw [h5, zero_mul]
    · simp
  simp only [add_mul, sum_add_distrib] at h4
  rw [← h3] at h4
  rw [h2]; linarith

/-- The pattern of three letters. -/
noncomputable def rib' (a b c : Fin h) : ℝ :=
  if (a.val < b.val ↔ b.val < c.val) then 1 else -1 / 2

/-- Three steps with the ribbon weight. -/
theorem Prof.sum_rib {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l) (hh : ∀ i, h ≤ i → l i = 0)
    (hs : 3 ≤ s.card) {Γ : (Fin h → ℤ) → ℝ} (H : Alt l Γ)
    (hG : ∀ s' m', Prof s' m' l → s'.card = s.card - 3 → ((RW s').card : ℝ) = Γ (tv h m')) :
    ∑ w ∈ RW s, rib (dsc w) = ∑ a, Γ (tv h m + Pi.single a 3) := by
  let T : Fin h → Fin h → Fin h → ℝ := fun a b c =>
    Γ (tv h m + Pi.single a 1 + Pi.single b 1 + Pi.single c 1)
  have h1 : ∑ w ∈ RW s, rib (dsc w) = ∑ a : Fin h, if Adm m l a then
      ∑ b, ∑ c, rib' a b c * T a b c else 0 := by
    rw [hp.sum_first hh (by omega)]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · obtain ⟨p1, c1⟩ := ha.erase hp
      rw [p1.sum_first hh (by omega)]
      refine sum_congr rfl fun b _ => ?_
      simp only [T]
      rw [← tv_up, ← tv_up]
      split_ifs with hb
      · obtain ⟨p2, c2⟩ := hb.erase p1
        rw [p2.sum_first hh (by omega), ← p2.step_sum H]
        refine sum_congr rfl fun c _ => ?_
        split_ifs with hc
        · obtain ⟨p3, c3⟩ := hc.erase p2
          rw [← hG _ _ p3 (by omega), card_eq_sum_ones, Nat.cast_sum, mul_sum]
          refine sum_congr rfl fun w _ => ?_
          simp [dsc, rib, rib']
        · rfl
      · symm
        rcases not_adm p1 hb with ⟨d, hd, e⟩ | hB
        · refine H.sum_tie (by rintro rfl; omega) e _ ?_
          simp only [rib']
          congr 1
          rw [eq_iff_iff]
          rw [iff_false_right (show ¬ b.val < d.val by omega), iff_false_right (lt_irrefl _)]
        · exact sum_eq_zero fun c _ => by
            rw [H.block_add b hB (Pi.single_nonneg.2 (by norm_num)), mul_zero]
    · rfl
  have h2 : ∑ w ∈ RW s, rib (dsc w) = ∑ a : Fin h, ∑ b, ∑ c, rib' a b c * T a b c := by
    rw [h1]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rfl
    · symm
      simp only [T]
      rw [← tv_up]
      rcases not_adm hp ha with ⟨d, hd, e⟩ | hB
      · have hda : d ≠ a := by rintro rfl; omega
        refine H.sum_tie_two hda e _ fun b c hbc hcb => ?_
        have hw : ∀ x : Fin h, (Equiv.swap d a x = a ∧ x = d) ∨ (Equiv.swap d a x = d ∧ x = a) ∨
            (Equiv.swap d a x = x ∧ x ≠ d ∧ x ≠ a) := by
          intro x
          rcases eq_or_ne x d with rfl | h1
          · left; simp
          rcases eq_or_ne x a with rfl | h2
          · right; left; simp
          · right; right; exact ⟨Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2⟩
        have hw' : ∀ x y : Fin h, x ≠ y → x.val ≠ y.val := fun x y h h' => h (Fin.ext h')
        simp only [rib']
        congr 1
        rw [eq_iff_iff]
        rcases hw b with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e2'⟩ <;>
        rcases hw c with ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4, e4'⟩ <;> rw [e1, e3] <;>
          first
          | (subst e2; subst e4; exact absurd ⟨rfl, rfl⟩ hbc)
          | (subst e2; subst e4; exact absurd ⟨rfl, rfl⟩ hcb)
          | (subst e2; subst e4; omega)
          | (have := hw' _ _ e4; have := hw' _ _ e4'; subst e2; omega)
          | (have := hw' _ _ e2; have := hw' _ _ e2'; subst e4; omega)
      · exact sum_eq_zero fun b _ => sum_eq_zero fun c _ => by
          rw [add_assoc, H.block_add a hB (add_nonneg (Pi.single_nonneg.2 (by norm_num))
            (Pi.single_nonneg.2 (by norm_num))), mul_zero]
  -- symmetrization over the orders of three letters
  have t1 : ∀ a b c, T a b c = T b a c := fun a b c => by
    simp only [T]; congr 2; exact add_right_comm _ _ _
  have t2 : ∀ a b c, T a b c = T a c b := fun a b c => by
    simp only [T]; congr 1; exact add_right_comm _ _ _
  have s1 : ∀ g : Fin h → Fin h → Fin h → ℝ, ∑ a, ∑ b, ∑ c, g a b c * T a b c =
      ∑ a, ∑ b, ∑ c, g b a c * T a b c := fun g => by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by rw [t1]
  have s2 : ∀ g : Fin h → Fin h → Fin h → ℝ, ∑ a, ∑ b, ∑ c, g a b c * T a b c =
      ∑ a, ∑ b, ∑ c, g a c b * T a b c := fun g => by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by rw [t2]
  have a1 := s1 rib'
  have a2 := s2 rib'
  have a3 := s2 fun a b c => rib' b a c
  have a4 := s1 fun a b c => rib' a c b
  have a5 := s2 fun a b c => rib' b c a
  have h4 : ∑ a : Fin h, ∑ b, ∑ c, (rib' a b c + rib' b a c + rib' a c b + rib' c a b +
      rib' b c a + rib' c b a) * T a b c = 6 * ∑ a, Γ (tv h m + Pi.single a 3) := by
    have h5 : ∀ a b c : Fin h, ¬ (b = a ∧ c = a) → rib' a b c + rib' b a c + rib' a c b +
        rib' c a b + rib' b c a + rib' c b a = 0 := by
      intro a b c hne
      have : ¬ (b.val = a.val ∧ c.val = a.val) := fun h => hne ⟨Fin.ext h.1, Fin.ext h.2⟩
      simp only [rib']
      by_cases p1 : a.val < b.val <;> by_cases p2 : b.val < c.val <;>
      by_cases p3 : a.val < c.val <;> by_cases p4 : b.val < a.val <;>
      by_cases p5 : c.val < b.val <;> by_cases p6 : c.val < a.val <;>
      first
      | (exfalso; omega)
      | norm_num [p1, p2, p3, p4, p5, p6]
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single a, sum_eq_single a]
    · simp only [T]
      rw [add_assoc (tv h m), add_assoc (tv h m), ← Pi.single_add, ← Pi.single_add]
      norm_num [rib']
    · intro c _ hc; rw [h5 a a c fun h => hc h.2, zero_mul]
    · simp
    · intro b _ hb; exact sum_eq_zero fun c _ => by rw [h5 a b c fun h => hb h.1, zero_mul]
    · simp
  simp only [add_mul, sum_add_distrib] at h4
  rw [h2]
  linarith

end BksSkewNormality
