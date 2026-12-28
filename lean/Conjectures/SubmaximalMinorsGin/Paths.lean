import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rank one matrices on lattice paths

Fix `p ≤ k < q` and `p ≤ l < q`. We remove the four cells `(p, p)`, `(q, q)`, `(k + 1, k)`,
`(l, l + 1)` from an `n × n` square and cover the remaining cells by disjoint sets, one for each
`i` different from `p` and `q`. The set of `i` contains `(i, i)`. For each `i` and all nonzero
values on the set we construct a matrix `U x * V y * s ^ (A x + B y)` of rank one whose
exponents are larger than `- x * y` outside the set and equal to `- x * y` on it.
-/

namespace SubmaximalMinorsGin

variable {K : Type*} [Field K]

/-- The index of the set that contains the cell `(x, y)` with `y ≤ x`. -/
def lowerCenter (p q k x y : ℕ) : ℕ :=
  if y = x then x else if y < p then y else if y < k then y + 1 else if x ≤ q then x - 1 else x

/-- The index of the set that contains the cell `(x, y)`. -/
def center (p q k l x y : ℕ) : ℕ :=
  if y ≤ x then lowerCenter p q k x y else lowerCenter p q l y x

/-- The four removed cells. -/
def Removed (p q k l x y : ℕ) : Prop :=
  (x = p ∧ y = p) ∨ (x = q ∧ y = q) ∨ (x = k + 1 ∧ y = k) ∨ (x = l ∧ y = l + 1)

instance (p q k l x y : ℕ) : Decidable (Removed p q k l x y) := by
  unfold Removed; infer_instance

/-- The construction for the cells below the diagonal. -/
theorem exists_lower {p q k i : ℕ} (hpk : p ≤ k) (hkq : k < q) (hip : i ≠ p) (hiq : i ≠ q)
    (a : ℕ → ℕ → K) (ha : ∀ x y, a x y ≠ 0) :
    ∃ (u v : ℕ → K) (A B : ℕ → ℤ), u i = a i i ∧ v i = 1 ∧ A i = -(i * i) ∧ B i = 0 ∧
      ∀ x y, i ≤ x → y ≤ i → y < x →
        (lowerCenter p q k x y = i ∧ ¬ (x = k + 1 ∧ y = k) →
          u x * v y = a x y ∧ A x + B y + x * y = 0) ∧
        (¬ (lowerCenter p q k x y = i ∧ ¬ (x = k + 1 ∧ y = k)) →
          u x * v y = 0 ∨ 0 < A x + B y + x * y) := by
  rcases lt_or_ge i p with h1 | h1
  · refine ⟨fun x => a x i, fun y => if y = i then 1 else 0, fun x => -(x * i), fun _ => 0,
      rfl, by simp, rfl, rfl, fun x y hx hy hxy => ⟨?_, ?_⟩⟩
    · rintro ⟨h, -⟩
      have : y = i := by unfold lowerCenter at h; split_ifs at h <;> omega
      subst this
      simp
    · intro h
      left
      have : y ≠ i := by
        rintro rfl
        refine h ⟨?_, by omega⟩
        unfold lowerCenter
        rw [ite_eq_right (by omega), ite_eq_left h1]
      simp [this]
  rcases le_or_gt i k with h2 | h2
  · have hi : p < i := by omega
    refine ⟨fun x => if x = i then a i i else a x (i - 1) / (a i (i - 1) / a i i),
      fun y => if y = i then 1 else if y + 1 = i then a i (i - 1) / a i i else 0,
      fun x => if x = i then -(i * i) else -(x * (i - 1)) - i,
      fun y => if y = i then 0 else i, by simp, by simp, by simp, by simp,
      fun x y hx hy hxy => ⟨?_, ?_⟩⟩
    · rintro ⟨h, h'⟩
      have hy1 : y + 1 = i := by unfold lowerCenter at h; split_ifs at h <;> omega
      subst hy1
      have h3 := ha (y + 1) (y + 1)
      have h4 := ha (y + 1) y
      by_cases hxi : x = y + 1
      · subst hxi
        constructor
        · simp; field_simp
        · simp; ring
      · constructor
        · simp [hxi]; field_simp
        · simp [hxi]
    · intro h
      by_cases hyi : y = i
      · subst hyi
        right
        have : (y : ℤ) < x := by exact_mod_cast hxy
        simp [show x ≠ y by omega]
        nlinarith
      · left
        have : y + 1 ≠ i := by
          rintro rfl
          refine h ⟨?_, by omega⟩
          unfold lowerCenter
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        simp [hyi, this]
  rcases lt_or_ge i q with h3 | h3
  · refine ⟨fun x => if x = i then a i i else if x = i + 1 then a (i + 1) i else 0,
      fun y => if k ≤ y then if y = i then 1 else a (i + 1) y / a (i + 1) i else 0,
      fun x => -(x * i), fun y => (i + 1) * (i - y), by simp, by simp [h2.le], rfl, by simp,
      fun x y hx hy hxy => ⟨?_, ?_⟩⟩
    · rintro ⟨h, h'⟩
      have hxi : x = i + 1 ∧ k ≤ y := by unfold lowerCenter at h; split_ifs at h <;> omega
      obtain ⟨rfl, hky⟩ := hxi
      have h4 := ha (i + 1) i
      constructor
      · by_cases hyi : y = i
        · subst hyi; simp [hky]
        · simp [hky, hyi]; field_simp
      · push_cast; ring
    · intro h
      by_cases hxi : x = i
      · subst hxi
        right
        have : (y : ℤ) < x := by exact_mod_cast hxy
        push_cast
        nlinarith
      · left
        by_cases hxi' : x = i + 1
        · have hky : ¬ k ≤ y := by
            intro hky
            refine h ⟨?_, by omega⟩
            unfold lowerCenter
            split_ifs <;> omega
          simp [hky]
        · simp [hxi, hxi']
  · refine ⟨fun x => if x = i then a i i else 0,
      fun y => if k ≤ y then if y = i then 1 else a i y / a i i else 0,
      fun x => -(x * i), fun y => i * (i - y), by simp, by simp [h2.le], rfl, by simp,
      fun x y hx hy hxy => ⟨?_, ?_⟩⟩
    · rintro ⟨h, h'⟩
      have hxi : x = i ∧ k ≤ y := by unfold lowerCenter at h; split_ifs at h <;> omega
      obtain ⟨rfl, hky⟩ := hxi
      have h4 := ha x x
      constructor
      · simp [hky, show y ≠ x by omega]; field_simp
      · push_cast; ring
    · intro h
      left
      by_cases hxi : x = i
      · subst hxi
        have hky : ¬ k ≤ y := by
          intro hky
          refine h ⟨?_, by omega⟩
          unfold lowerCenter
          split_ifs <;> omega
        simp [hky]
      · simp [hxi]

/-- The rank one matrix of the set with the index `i`. -/
theorem exists_rank_one {p q k l i : ℕ} (hpk : p ≤ k) (hkq : k < q) (hpl : p ≤ l) (hlq : l < q)
    (hip : i ≠ p) (hiq : i ≠ q) (a : ℕ → ℕ → K) (ha : ∀ x y, a x y ≠ 0) :
    ∃ (U V : ℕ → K) (A B : ℕ → ℤ), ∀ x y,
      (center p q k l x y = i ∧ ¬ Removed p q k l x y →
        U x * V y = a x y ∧ A x + B y + x * y = 0) ∧
      (¬ (center p q k l x y = i ∧ ¬ Removed p q k l x y) →
        U x * V y = 0 ∨ 0 < A x + B y + x * y) := by
  obtain ⟨u, v, A, B, hu, hv, hA, hB, h⟩ := exists_lower hpk hkq hip hiq a ha
  obtain ⟨u', v', A', B', hu', hv', hA', hB', h'⟩ :=
    exists_lower hpl hlq hip hiq (fun x y => a y x) fun x y => ha y x
  have hai := ha i i
  -- the lower and the upper region
  have low : ∀ x y, i ≤ x → y ≤ i → y < x →
      (center p q k l x y = i ∧ ¬ Removed p q k l x y →
        u x * v y = a x y ∧ A x + B y + x * y = 0) ∧
      (¬ (center p q k l x y = i ∧ ¬ Removed p q k l x y) →
        u x * v y = 0 ∨ 0 < A x + B y + x * y) := by
    intro x y hx hy hxy
    have e : (center p q k l x y = i ∧ ¬ Removed p q k l x y) ↔
        (lowerCenter p q k x y = i ∧ ¬ (x = k + 1 ∧ y = k)) := by
      rw [center, ite_eq_left hxy.le, Removed]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    rw [e]
    exact h x y hx hy hxy
  have up : ∀ x y, x ≤ i → i ≤ y → x < y →
      (center p q k l x y = i ∧ ¬ Removed p q k l x y →
        u' y * v' x = a x y ∧ A' y + B' x + x * y = 0) ∧
      (¬ (center p q k l x y = i ∧ ¬ Removed p q k l x y) →
        u' y * v' x = 0 ∨ 0 < A' y + B' x + x * y) := by
    intro x y hx hy hxy
    have e : (center p q k l x y = i ∧ ¬ Removed p q k l x y) ↔
        (lowerCenter p q l y x = i ∧ ¬ (y = l + 1 ∧ x = l)) := by
      rw [center, ite_eq_right (by omega), Removed]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    rw [e, mul_comm (x : ℤ)]
    exact h' y x hy hx hxy
  -- nonnegativity on the axes through `(i, i)`
  have ax1 : ∀ x, i < x → u x = 0 ∨ 0 ≤ A x + x * i := by
    intro x hx
    have h1 := low x i hx.le le_rfl hx
    rw [hv, hB, mul_one, add_zero] at h1
    by_cases hc : center p q k l x i = i ∧ ¬ Removed p q k l x i
    · exact .inr (h1.1 hc).2.ge
    · exact (h1.2 hc).imp_right le_of_lt
  have ax2 : ∀ y, y < i → v y = 0 ∨ 0 ≤ -(i * i) + B y + i * y := by
    intro y hy
    have h1 := low i y le_rfl hy.le hy
    rw [hu, hA] at h1
    by_cases hc : center p q k l i y = i ∧ ¬ Removed p q k l i y
    · exact .inr (h1.1 hc).2.ge
    · exact (h1.2 hc).imp (fun h => (mul_eq_zero.mp h).resolve_left hai) le_of_lt
  have ax3 : ∀ y, i < y → u' y = 0 ∨ 0 ≤ A' y + i * y := by
    intro y hy
    have h1 := up i y le_rfl hy.le hy
    rw [hv', hB', mul_one, add_zero] at h1
    by_cases hc : center p q k l i y = i ∧ ¬ Removed p q k l i y
    · exact .inr (h1.1 hc).2.ge
    · exact (h1.2 hc).imp_right le_of_lt
  have ax4 : ∀ x, x < i → v' x = 0 ∨ 0 ≤ -(i * i) + B' x + x * i := by
    intro x hx
    have h1 := up x i hx.le le_rfl hx
    rw [hu', hA'] at h1
    by_cases hc : center p q k l x i = i ∧ ¬ Removed p q k l x i
    · exact .inr (h1.1 hc).2.ge
    · exact (h1.2 hc).imp (fun h => (mul_eq_zero.mp h).resolve_left hai) le_of_lt
  have off : ∀ x y, (i < x ∧ i < y) ∨ (x < i ∧ y < i) →
      ¬ (center p q k l x y = i ∧ ¬ Removed p q k l x y) := by
    rintro x y hxy ⟨h1, h2⟩
    rw [Removed] at h2
    unfold center lowerCenter at h1
    split_ifs at h1 <;> omega
  refine ⟨fun x => if x < i then a i i * v' x else u x,
    fun y => if i < y then u' y / a i i else v y,
    fun x => if x < i then B' x - i * i else A x, fun y => if i < y then A' y + i * i else B y,
    fun x y => ?_⟩
  rcases lt_trichotomy x i with hx | hx | hx <;> rcases lt_trichotomy y i with hy | hy | hy
  · refine ⟨fun hc => absurd hc (off x y (.inr ⟨hx, hy⟩)), fun _ => ?_⟩
    simp only [hx, ite_true, not_lt_of_gt hy, ite_false]
    rcases ax4 x hx with h1 | h1
    · exact .inl (by rw [h1]; ring)
    rcases ax2 y hy with h2 | h2
    · exact .inl (by rw [h2]; ring)
    right
    have hx' : (x : ℤ) < i := by exact_mod_cast hx
    have hy' : (y : ℤ) < i := by exact_mod_cast hy
    nlinarith [mul_pos (sub_pos.mpr hx') (sub_pos.mpr hy')]
  · subst hy
    simp only [hx, ite_true, lt_irrefl, ite_false, hv, hB]
    have h1 := up x y hx.le le_rfl hx
    rw [hu', hA'] at h1
    constructor
    · intro hc
      obtain ⟨h2, h3⟩ := h1.1 hc
      exact ⟨by rw [mul_one, h2], by linarith⟩
    · intro hc
      rcases h1.2 hc with h2 | h2
      · exact .inl (by rw [mul_one, h2])
      · exact .inr (by linarith)
  · simp only [hx, ite_true, hy]
    have h1 := up x y hx.le hy.le (hx.trans hy)
    constructor
    · intro hc
      obtain ⟨h2, h3⟩ := h1.1 hc
      exact ⟨by rw [← h2]; field_simp, by linarith⟩
    · intro hc
      rcases h1.2 hc with h2 | h2
      · left
        rcases mul_eq_zero.mp h2 with h3 | h3 <;> rw [h3] <;> ring
      · exact .inr (by linarith)
  · subst hx
    simp only [lt_irrefl, not_lt_of_gt hy, ite_false]
    exact low x y le_rfl hy.le hy
  · subst hx
    subst hy
    simp only [lt_irrefl, ite_false, hu, hv, hA, hB]
    refine ⟨fun _ => ⟨mul_one _, by ring⟩, fun hc => absurd ⟨?_, ?_⟩ hc⟩
    · simp [center, lowerCenter]
    · unfold Removed; omega
  · subst hx
    simp only [lt_irrefl, ite_false, hy, ite_true, hu, hA]
    have h1 := up x y le_rfl hy.le hy
    rw [hv', hB'] at h1
    constructor
    · intro hc
      obtain ⟨h2, h3⟩ := h1.1 hc
      exact ⟨by rw [← h2]; field_simp, by linarith⟩
    · intro hc
      rcases h1.2 hc with h2 | h2
      · left
        rw [mul_one] at h2
        rw [h2]; ring
      · exact .inr (by linarith)
  · simp only [not_lt_of_gt hx, not_lt_of_gt hy, ite_false]
    exact low x y hx.le hy.le (hy.trans hx)
  · subst hy
    simp only [not_lt_of_gt hx, lt_irrefl, ite_false]
    exact low x y hx.le le_rfl hx
  · refine ⟨fun hc => absurd hc (off x y (.inl ⟨hx, hy⟩)), fun _ => ?_⟩
    simp only [not_lt_of_gt hx, hy, ite_true, ite_false]
    rcases ax1 x hx with h1 | h1
    · exact .inl (by rw [h1]; ring)
    rcases ax3 y hy with h2 | h2
    · exact .inl (by rw [h2]; ring)
    right
    have hx' : (i : ℤ) < x := by exact_mod_cast hx
    have hy' : (i : ℤ) < y := by exact_mod_cast hy
    nlinarith [mul_pos (sub_pos.mpr hx') (sub_pos.mpr hy')]

/-- A cell that is not removed lies in a set with an index different from `p` and `q`. -/
theorem center_ne {p q k l x y : ℕ} (hpk : p ≤ k) (hkq : k < q) (hpl : p ≤ l) (hlq : l < q)
    (h : ¬ Removed p q k l x y) :
    center p q k l x y ≠ p ∧ center p q k l x y ≠ q ∧ center p q k l x y ≤ max x y := by
  unfold Removed at h
  unfold center lowerCenter
  split_ifs <;> omega

end SubmaximalMinorsGin
