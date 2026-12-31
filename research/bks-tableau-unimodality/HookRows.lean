import HookSporadic
import HookFamilies
import HookRectangles
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Four small tails, directly from major indices of tableaux

All shapes use four slots, with zeroes permitted at the end. A row word
records the rows containing the entries, from largest to smallest. Keep
the row p of the next larger entry as in HookSporadic.lean. We derive the
product identities by removing corners, with no input hook formula.
-/

noncomputable section
namespace HookAudit.Rows
open Sporadic Polynomial

abbrev R := Polynomial ℤ
def q : R := X
def z (i : ℕ) := 1 - q^i

def g (n : ℕ) (a : Shape) (p : ℕ) : R :=
  ((tableaux n a).map fun w => q ^ maj p w).sum

def edge (n p i : ℕ) : R := if i < p then q^n else 1

theorem corners (n : ℕ) (a : Shape) (p : ℕ) :
    g (n+1) a p = ((children a).map fun v => edge (n+1) p v.2 * g n v.1 v.2).sum := by
  have row (v : Key) :
      (((tableaux n v.1).map fun w => v.2 :: w).map fun w => q ^ maj p w).sum =
       edge (n+1) p v.2 * g n v.1 v.2 := by
    unfold g
    rw [← List.sum_map_mul_left]
    simp only [List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [maj, word_length ht, pow_add, edge]
    split <;> simp
  unfold g at *
  rw [tableaux]
  generalize children a = l
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      row, ih]

private theorem choices (l : List ℕ) (ok : ℕ → Bool) (f : ℕ → R) :
    ((l.filter ok).map f).sum = (l.map fun i => if ok i then f i else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : ok x = true <;> simp [h, ih]

private def raw (n a b c p : ℕ) := g (n+a+b+c) [n,a,b,c] p

-- Assign zero to a first row which is too short.
private def P (n a b c : ℕ) := if a ≤ n then raw n a b c 0 else 0

private theorem go (n a b c p : ℕ) :
    raw (n+1) a b c p =
      edge (n+1+a+b+c) p 0 * P n a b c +
      ((if b < a then edge (n+1+a+b+c) p 1 * raw (n+1) (a-1) b c 1 else 0) +
      ((if c < b then edge (n+1+a+b+c) p 2 * raw (n+1) a (b-1) c 2 else 0) +
       (if 0 < c then edge (n+1+a+b+c) p 3 * raw (n+1) a b (c-1) 3 else 0))) := by
  unfold P raw
  rw [show n+1+a+b+c=n+a+b+c+1 by omega, corners, children, List.map_map, choices]
  have four : List.range [n+1,a,b,c].length = [0,1,2,3] := rfl
  rw [four]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some,
    Option.getD_none, decide_eq_true_eq, Function.comp_apply, List.modify_zero_cons,
    List.modify_succ_cons, Nat.add_sub_cancel, add_zero, Nat.lt_succ_iff]
  congr 1
  · split <;> simp
  congr 1
  · split
    · rw [show n+1+(a-1)+b+c=n+a+b+c by omega]
    · rfl
  congr 1
  · split
    · rw [show n+1+a+(b-1)+c=n+a+b+c by omega]
    · rfl
  · split
    · rw [show n+1+a+b+(c-1)=n+a+b+c by omega]
    · rfl

private theorem top (n a b c : ℕ) (le : a ≤ n+1) :
    raw (n+1) a b c 1 =
      P (n+1) a b c - z (n+1+a+b+c) * P n a b c := by
  rw [P, ite_eq_left le, go, go n a b c 0]
  simp [edge, z]
  ring

private theorem bottom (n a b : ℕ) (le : a ≤ n+1) :
    raw (n+1) a b 0 3 = q^(n+1+a+b) * P (n+1) a b 0 := by
  rw [P, ite_eq_left le, go, go n a b 0 0]
  simp [edge]
  split_ifs <;> ring

private theorem second (n a : ℕ) (le : a ≤ n+1) :
    raw (n+1) a 0 0 2 = q^(n+1+a) * P (n+1) a 0 0 := by
  rw [P, ite_eq_left le, go, go n a 0 0 0]
  simp [edge]
  split_ifs <;> ring

private theorem second21 (n : ℕ) (le : 2 ≤ n+1) :
    raw (n+1) 2 1 0 2 = q^(n+1+3) * P (n+1) 2 1 0 +
      z (n+1+3) * (q^(n+1+2) * P (n+1) 2 0 0) := by
  rw [P, ite_eq_left le, go, go n 2 1 0 0, second n 2 le]
  simp [edge, z, Nat.add_assoc]
  ring

-- Use the same denominator for every tail of size up to four.
private def W := z 1 * z 2 * z 3 * z 4
private def M (n a b c : ℕ) := W * P n a b c
private def H (n a b c i : ℕ) := W * raw n a b c i

private theorem row (n a b c : ℕ) (le : a ≤ n+1) :
    M (n+1) a b c = M n a b c +
    ((if b < a then H (n+1) (a-1) b c 1 else 0) +
    ((if c < b then H (n+1) a (b-1) c 2 else 0) +
     (if 0 < c then H (n+1) a b (c-1) 3 else 0))) := by
  unfold M H
  rw [P, ite_eq_left le, go]
  simp [edge, mul_add, mul_ite]

private theorem H1 (n a b c : ℕ) (le : a ≤ n+1) :
    H (n+1) a b c 1 = M (n+1) a b c - z (n+1+a+b+c) * M n a b c := by
  unfold H M
  rw [top n a b c le]
  ring

private theorem H2 (n a : ℕ) (le : a ≤ n+1) :
    H (n+1) a 0 0 2 = q^(n+1+a) * M (n+1) a 0 0 := by
  unfold H M
  rw [second n a le]
  ring

private theorem H3 (n a b : ℕ) (le : a ≤ n+1) :
    H (n+1) a b 0 3 = q^(n+1+a+b) * M (n+1) a b 0 := by
  unfold H M
  rw [bottom n a b le]
  ring

private theorem H21 (n : ℕ) (le : 2 ≤ n+1) :
    H (n+1) 2 1 0 2 = q^(n+1+3) * M (n+1) 2 1 0 +
      z (n+1+3) * (q^(n+1+2) * M (n+1) 2 0 0) := by
  unfold H M
  rw [second21 n le]
  ring

private theorem m0 (n : ℕ) : M n 0 0 0 = W := by
  induction n with
  | zero => simp [M, P, raw, g, tableaux, maj]
  | succ n ih => rw [row n 0 0 0 (by omega)]; simp [ih]

private theorem m1 (n : ℕ) : M n 1 0 0 = q*z n*z 2*z 3*z 4 := by
  induction n with
  | zero => simp [M, P, z]
  | succ n ih =>
    rw [row n 1 0 0 (by omega)]
    simp [H1 n 0 0 0 (by omega), ih, m0]
    simp only [W, z, pow_add]
    ring

private theorem m2 (n : ℕ) : M (n+1) 2 0 0 = q^2*z n*z (n+3)*z 3*z 4 := by
  induction n with
  | zero => simp [M, P, z]
  | succ n ih =>
    rw [row (n+1) 2 0 0 (by omega)]
    simp [H1 (n+1) 1 0 0 (by omega), ih, m1]
    simp only [z, pow_add]
    ring

private theorem m3 (n : ℕ) :
    M (n+2) 3 0 0 = q^3*z n*z (n+4)*z (n+5)*z 4 := by
  induction n with
  | zero => simp [M, P, z]
  | succ n ih =>
    rw [row (n+2) 3 0 0 (by omega)]
    simp [H1 (n+2) 2 0 0 (by omega), ih, m2 (n+2), m2 (n+1)]
    simp only [z, pow_add]
    ring

private theorem m4 (n : ℕ) :
    M (n+3) 4 0 0 = q^4*z n*z (n+5)*z (n+6)*z (n+7) := by
  induction n with
  | zero => simp [M, P, z]
  | succ n ih =>
    rw [row (n+3) 4 0 0 (by omega)]
    simp [H1 (n+3) 3 0 0 (by omega), ih, m3 (n+2), m3 (n+1)]
    simp only [z, pow_add]
    ring

private theorem m11 (n : ℕ) :
    M n 1 1 0 = q^3*z n*z (n+1)*z 3*z 4 := by
  induction n with
  | zero => simp [M, P, z]
  | succ n ih =>
    rw [row n 1 1 0 (by omega)]
    simp [H2 n 1 (by omega), ih, m1]
    simp only [z, pow_add]
    ring

private theorem m111 (n : ℕ) :
    M n 1 1 1 = q^6*z n*z (n+1)*z (n+2)*z 4 := by
  induction n with
  | zero => simp [M, P, z]
  | succ n ih =>
    rw [row n 1 1 1 (by omega)]
    simp [H3 n 1 1 (by omega), ih, m11]
    simp only [z, pow_add]
    ring

private theorem m21 (n : ℕ) :
    M (n+1) 2 1 0 = q^4*(1+q)*z n*z (n+2)*z (n+4)*z 4 := by
  induction n with
  | zero => simp [M, P, z]
  | succ n ih =>
    rw [row (n+1) 2 1 0 (by omega)]
    simp [H1 (n+1) 1 1 0 (by omega), H2 (n+1) 2 (by omega), ih, m11, m2 (n+1)]
    simp only [z, pow_add]
    ring

private theorem m211 (n : ℕ) :
    M (n+1) 2 1 1 = q^7*(1+q+q^2)*z n*z (n+2)*z (n+3)*z (n+5) := by
  induction n with
  | zero => simp [M, P, z]
  | succ n ih =>
    rw [row (n+1) 2 1 1 (by omega)]
    simp [H1 (n+1) 1 1 1 (by omega), H3 (n+1) 2 1 (by omega), ih, m111, m21 (n+1)]
    simp only [z, pow_add]
    ring

private theorem m22 (n : ℕ) :
    M (n+1) 2 2 0 = q^6*(1+q^2)*z n*z (n+1)*z (n+4)*z (n+5) := by
  induction n with
  | zero => simp [M, P, z]
  | succ n ih =>
    rw [row (n+1) 2 2 0 (by omega)]
    simp [H21 (n+1) (by omega), ih, m21 (n+1), m2 (n+1)]
    simp only [z, pow_add]
    ring

-- Multiplication by a list of factors on the polynomial and on its
-- coefficient sequence.
def blocks : List ℕ → R
  | [] => 1
  | h :: l => blocks l * z h

theorem liftFactors (l : List ℕ) (f : R) :
    (blocks l * f).coeff = factors l f.coeff := by
  induction l generalizing f with
  | nil => simp [blocks, factors]
  | cons h l ih =>
    have e : (z h * f).coeff = diff h f.coeff := by
      funext i
      rw [z, sub_mul, one_mul, coeff_sub, q, coeff_X_pow_mul', diff]
    rw [blocks, mul_assoc, ih, e, factors]

theorem countPoly (l : List ℕ) (i : ℕ) :
    ((l.map fun n => q^n).sum).coeff i = (l.count i : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, coeff_add, ih, q, coeff_X_pow]
    by_cases e : i = a
    · simp [e, add_comm]
    · simp [e, Ne.symm e]

private theorem poly (n a b c : ℕ) :
    (raw n a b c 0).coeff = coefficients [n,a,b,c] := by
  funext i
  unfold coefficients indices
  rw [← countPoly, List.map_map]
  simp only [raw, g, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc, Function.comp_def]

-- If the first s coefficients vanish after multiplication, they also
-- vanished before multiplication. In that case dropping them commutes
-- with all the factors.
theorem slice (l : List ℕ) (f : Seq) (s : ℕ) (pos : ∀ i ∈ l, 0 < i)
    (h : ∀ i < s, factors l f i = 0) :
    (∀ i < s, f i = 0) ∧
    factors l (fun i => f (i+s)) = fun i => factors l f (i+s) := by
  induction l generalizing f with
  | nil => exact ⟨h, rfl⟩
  | cons a l ih =>
    have ha := pos a List.mem_cons_self
    obtain ⟨h₀, h₁⟩ := ih (diff a f) (fun i hi => pos i (List.mem_cons_of_mem _ hi)) h
    have hf : ∀ i < s, f i = 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i rec =>
        intro hi
        have e := h₀ i hi
        rw [diff] at e
        split at e
        · rw [rec (i-a) (by omega) (by omega)] at e
          omega
        · omega
    refine ⟨hf, ?_⟩
    have e : diff a (fun i => f (i+s)) = fun i => diff a f (i+s) := by
      funext i
      simp only [diff]
      split_ifs <;> first | omega | rw [show i-a+s=i+s-a by omega] | rw [hf (i+s-a) (by omega)]
    rw [factors, e, h₁]
    rfl

def shifted (shape : Shape) (s : ℕ) : Seq := fun i => coefficients shape (i+s)

private theorem identity (n a b c s : ℕ) (H N : List ℕ) (K : R)
    (le : a ≤ n) (pos : ∀ i ∈ H, 0 < i) (nz : K ≠ 0) (hw : K * blocks H = W)
    (hm : M n a b c = K * (q^s * blocks N)) :
    factors H (shifted [n,a,b,c] s) = factors N start := by
  have e : blocks H * raw n a b c 0 = q^s * blocks N := by
    apply mul_left_cancel₀ nz
    rw [← mul_assoc, hw, ← hm, M, P, ite_eq_left le]
  have eq := congrArg (fun r : R => (r.coeff : Seq)) e
  rw [liftFactors, poly, q] at eq
  have h : ∀ i < s, factors H (coefficients [n,a,b,c]) i = 0 := by
    intro i hi
    rw [eq, coeff_X_pow_mul', ite_eq_right (by omega)]
  unfold shifted
  rw [(slice H _ s pos h).2, eq]
  have init : (1 : R).coeff = start := by
    funext i
    simp [coeff_one, start]
  rw [← init, ← liftFactors, mul_one]
  exact funext fun i => coeff_X_pow_mul _ _ _

private theorem nz (f : R) (e : f.eval 0 = 1) : f ≠ 0 := by
  intro h
  simp [h] at e

theorem product_two (n : ℕ) (hn : 1 ≤ n) :
    factors [1,2] (shifted [n+1,2,0,0] 2) = factors [n,n+3] start := by
  apply identity _ _ _ _ _ _ _ (z 3 * z 4) (by omega) (by simp) (nz _ (by simp [z,q]))
  · simp only [blocks, W]; ring
  · rw [m2]; simp only [blocks]; ring

theorem product_four (n : ℕ) (hn : 1 ≤ n) :
    factors [1,4,3,2] (shifted [n+3,4,0,0] 4) = factors [n,n+5,n+6,n+7] start := by
  apply identity _ _ _ _ _ _ _ 1 (by omega) (by simp) one_ne_zero
  · simp only [blocks, W]; ring
  · rw [m4]; simp only [blocks]; ring

theorem product_hook (n : ℕ) (hn : 1 ≤ n) :
    factors [1,4,2,1] (shifted [n+1,2,1,1] 7) = factors [n,n+2,n+3,n+5] start := by
  apply identity _ _ _ _ _ _ _ (1+q+q^2) (by omega) (by simp) (nz _ (by simp [q]))
  · simp only [blocks, W, z]; ring
  · rw [m211]; simp only [blocks]; ring

theorem product_square (n : ℕ) (hn : 1 ≤ n) :
    factors [1,3,2,2] (shifted [n+1,2,2,0] 6) = factors [n,n+1,n+4,n+5] start := by
  apply identity _ _ _ _ _ _ _ (1+q^2) (by omega) (by simp) (nz _ (by simp [q]))
  · simp only [blocks, W, z]; ring
  · rw [m22]; simp only [blocks]; ring

private theorem finite (a : Shape) (s : ℕ) : Families.Polynomial (shifted a s) :=
  ⟨limit a, fun i hi => beyond a (i+s) (by omega)⟩

theorem full {a : Shape} {s D : ℕ} (reach : D+s ≤ limit a)
    (bad : ¬Unimodal D (shifted a s)) : ¬Unimodal (limit a) (coefficients a) := by
  rintro ⟨t, _, inc, dec⟩
  apply bad
  refine ⟨min D (t-s), by omega, ?_, ?_⟩
  · intro i hi ht
    change coefficients a (i-1+s) ≤ coefficients a (i+s)
    rw [show i-1+s=i+s-1 by omega]
    exact inc _ (by omega) (by omega)
  · intro i hi hd
    change coefficients a (i+s) ≤ coefficients a (i-1+s)
    rw [show i-1+s=i+s-1 by omega]
    exact dec _ (by omega) (by omega)

def exception (a : Shape) := ¬Unimodal (limit a) (coefficients a)

/-- No hypothesis about the generating polynomial. Zeroes are empty rows. -/
theorem families (t : ℕ) :
    exception [2*t+4,2,0,0] ∧ exception [2*t+6,4,0,0] ∧
    exception [2*t+2,2,1,1] ∧ exception [t+6,2,2,0] := by
  refine ⟨full ?_ (Families.two t _ (product_two (2*t+3) (by omega)) (finite _ _)).2,
    full ?_ (Families.four t _ (product_four (2*t+3) (by omega)) (finite _ _)).2,
    full ?_ (Families.hook t _ (product_hook (2*t+1) (by omega)) (finite _ _)).2,
    full ?_ (Families.square t _ (product_square (t+5) (by omega)) (finite _ _)).2⟩
  all_goals
    simp only [limit, List.sum_cons, List.sum_nil, Nat.add_zero, ← Nat.add_assoc]
    rw [Nat.le_div_iff_mul_le (by decide)]
    first
    | rw [show 2*t+4+2-1=2*t+5 by omega]
    | rw [show 2*t+6+4-1=2*t+9 by omega]
    | rw [show t+6+2+2-1=t+9 by omega]
    ring_nf
    omega

-- The same corner choices can instead record column numbers, with a
-- column height in each slot of a. In that reading the next entry is
-- below the current one exactly when it is weakly to the left.
private def byColumn (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: w => (if p ≤ i then w.length + 1 else 0) + byColumn i w

def columnMajor : List ℕ → ℕ
  | [] => 0
  | i :: w => byColumn i w

def columnCoefficients (a : Shape) : Seq := fun k =>
  (((tableaux a.sum a).map columnMajor).count k : ℤ)

private theorem complementary (w : List ℕ) :
    maj 0 w + columnMajor w = w.length * (w.length-1) / 2 := by
  have aux (l : List ℕ) (p : ℕ) :
      2 * (maj p l + byColumn p l) = l.length * (l.length+1) := by
    induction l generalizing p with
    | nil => rfl
    | cons i l ih =>
      rw [maj, byColumn, List.length_cons]
      have e : (l.length+1)*(l.length+1+1) = l.length*(l.length+1)+2*(l.length+1) := by ring
      have := ih i
      split_ifs <;> omega
  cases w with
  | nil => rfl
  | cons i l =>
    have h := aux l i
    simp only [maj, Nat.not_lt_zero, ite_false, zero_add, columnMajor, List.length_cons,
      Nat.add_sub_cancel, Nat.mul_comm (l.length+1)]
    omega

theorem reflect (a : Shape) (k : ℕ) (hk : k ≤ limit a) :
    coefficients a k = columnCoefficients a (limit a - k) := by
  suffices ∀ l : List (List ℕ), (∀ w ∈ l, w.length = a.sum) →
      (l.map (maj 0)).count k = (l.map columnMajor).count (limit a-k) from
    congrArg Nat.cast (this _ (fun _ hw => word_length hw))
  intro l
  induction l with
  | nil => intro; rfl
  | cons w l ih =>
    intro hw
    have h := complementary w
    rw [hw w List.mem_cons_self] at h
    change maj 0 w + columnMajor w = limit a at h
    rw [List.map_cons, List.map_cons, List.count_cons, List.count_cons,
      ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))]
    simp only [beq_iff_eq]
    split_ifs <;> omega

theorem column_exception (a : Shape) (h : exception a) :
    ¬Unimodal (limit a) (columnCoefficients a) := by
  rintro ⟨t,ht,inc,dec⟩
  apply h
  refine ⟨limit a-t, by omega, ?_, ?_⟩
  · intro k hk mid
    rw [reflect a _ (by omega), reflect a _ (by omega),
      show limit a-(k-1)=limit a-k+1 by omega]
    exact dec (limit a-k+1) (by omega) (by omega)
  · intro k mid le
    rw [reflect a _ (by omega), reflect a _ (by omega),
      show limit a-(k-1)=limit a-k+1 by omega]
    exact inc (limit a-k+1) (by omega) (by omega)

/-- The exception direction of BKS 8.1, in the three representations
used for the proof. A short list records row lengths for the ordinary
major index and column heights for the column major index. -/
theorem listed :
    (∀ h w : ℕ, 2 ≤ h → 2 ≤ w →
      ¬Unimodal (∑ j : Fin (h*w), j.val) (Rect.distribution h w)) ∧
    (∀ t : ℕ, ∀ a ∈ [[2*t+4,2,0,0], [2*t+6,4,0,0], [2*t+2,2,1,1], [t+6,2,2,0]],
      ¬Unimodal (limit a) (coefficients a) ∧ ¬Unimodal (limit a) (columnCoefficients a)) ∧
    (∀ a ∈ orientations, ¬Unimodal (limit a) (coefficients a)) := by
  refine ⟨fun _ _ hh hw => Rect.nonunimodal hh hw, ?_, Sporadic.nonunimodal⟩
  intro t a ha
  have bad : exception a := by
    obtain ⟨h₂,h₄,hh,hs⟩ := families t
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact h₂
    · exact h₄
    · exact hh
    · exact hs
  exact ⟨bad, column_exception a bad⟩

end HookAudit.Rows
