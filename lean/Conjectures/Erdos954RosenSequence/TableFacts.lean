import Conjectures.Erdos954RosenSequence.Table

/-!
# What the two kernel checks say

`terms_count` translates the first check into bounds for the pair count of the listed terms, and
`terms_weight` translates the second into the weighted square-root inequality up to `10 ^ 6`.
-/

namespace Erdos954RosenSequence

open Finset

/-! ### The pair count -/

theorem total_pairUp (X : ℕ) (l : List (ℕ × ℕ)) : total X (pairUp X l) = total X l := by
  fun_induction pairUp X l with
  | case1 a p b q l h ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h, add_assoc]
  | case2 a p b q l h ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
  | case3 => rfl

theorem gen_eq (X : ℕ) (l : List ℕ) : gen X l = (l.map (X ^ ·)).sum := by
  have h : ∀ k (l : List (ℕ × ℕ)), total X ((pairUp X)^[k] l) = total X l := by
    intro k
    induction k with
    | zero => intro l; rfl
    | succ k ih => intro l; rw [Function.iterate_succ_apply, ih, total_pairUp]
  rw [gen, h, total, List.map_map]
  simp [Function.comp_def]

/-- The arithmetic behind `bigCheck`, for an arbitrary finite set. -/
theorem check_sound (S : Finset ℕ) {k X Y N N₁ K P Pd Z XN c G C low M D : ℕ}
    (hK : 2 * (#S * #S + 3 * #S) < 2 ^ k) (hX : X = 2 ^ (k + 1)) (hY : Y = 2 ^ k)
    (hN₁ : N₁ = N + 1) (hS : ∀ x ∈ S, x ≤ N) (hN : 5 * N < 2 ^ k)
    (eP : P = ∑ x ∈ S, X ^ x) (ePd : Pd = ∑ x ∈ S, X ^ (2 * x))
    (eK : K = #S) (eZ : Z = P * P + Pd + 2 * P) (eXN : XN = X ^ N₁)
    (ec : c = (XN * XN * (K * K + 3 * K) - Z) / (X - 1))
    (eG : G = (XN - 1) / (X - 1))
    (eC : C = (XN * (N₁ - 1) - (G - 1)) / (X - 1))
    (elow : low = c % XN) (eM : M = G * Y) (eD : D = low - 2 * C)
    (h1 : 2 * C ≤ low) (h2 : D &&& M = 0) (h3 : D &&& (P * (X - 1)) = 0)
    (h4 : 2 * low ≤ 5 * C) (h5 : (5 * C - 2 * low) &&& M = 0) :
    (∀ n ≤ N, 2 * n ≤ cnt2 S n ∧ 2 * cnt2 S n ≤ 5 * n) ∧ ∀ x ∈ S, cnt2 S x = 2 * x := by
  subst hN₁ hY
  rw [Nat.add_sub_cancel] at eC
  replace hS : ∀ x ∈ S, x < N + 1 := fun x hx => Nat.lt_succ_of_le (hS x hx)
  have hXk : X = 2 ^ k * 2 := by rw [hX, pow_succ]
  have hk : 0 < 2 ^ k := by positivity
  have hX0 : 0 < X := by omega
  have hX1 : 0 < X - 1 := by omega
  have hq : ∀ n, cnt2 S n < 2 ^ k := fun n => by have := cnt2_le S n; omega
  have hq2 : ∀ n, 2 * cnt2 S n < 2 ^ k := fun n => by have := cnt2_le S n; omega
  have hqX : ∀ n, cnt2 S n < X := fun n => (hq n).trans (by omega)
  have vc : c = val X (cnt2 S) (N + 1 + (N + 1)) := by
    have := val_cnt2 hX0 S (N := N + 1 + (N + 1)) (fun x hx => by have := hS x hx; omega)
    rw [← eP, ← ePd, ← eZ, ← eK, pow_add, ← eXN] at this
    rw [ec, ← this, Nat.add_sub_cancel, Nat.mul_div_cancel _ hX1]
  have vlow : low = val X (cnt2 S) (N + 1) := by rw [elow, vc, eXN, val_mod hqX]
  have vG : G = val X (fun _ => 1) (N + 1) := by
    rw [eG, eXN, ← val_one hX0, Nat.add_sub_cancel, Nat.mul_div_cancel _ hX1]
  have vC : C = val X (fun n => n) (N + 1) := by
    have h := val_id hX0 N
    have hG : 1 ≤ G := by
      have := val_split (X := X) (fun _ => 1) 1 N
      rw [vG, add_comm N 1, this]; simp [val]
    rw [← vG, ← eXN] at h
    have : XN * N - (G - 1) = val X (fun n => n) (N + 1) * (X - 1) := by omega
    rw [eC, this, Nat.mul_div_cancel _ hX1]
  have vM : M = val X (fun _ => 2 ^ k) (N + 1) := by
    rw [eM, vG, val_mul]; simp
  have lowlt : low < X ^ (N + 1) := by rw [vlow]; exact val_lt hqX _
  -- first difference
  obtain ⟨d, dX, vD⟩ := exists_val hX0 (N + 1) D (by omega)
  have dX' : ∀ n, d n < 2 ^ (k + 1) := fun n => hX ▸ dX n
  have dk : ∀ n < N + 1, d n < 2 ^ k := fun n hn =>
    lt_of_and (dX' n) (digit_and (k := k + 1) (s := d) (t := fun _ => 2 ^ k) dX'
      (fun _ => by omega) (by rw [← hX, ← vD, ← vM]; exact h2) hn)
  have e1 : ∀ n < N + 1, cnt2 S n = 2 * n + d n := fun n hn => by
    refine val_congr_iff (X := X) (N := N + 1) hqX (t := fun n => 2 * n + d n)
      (fun n hn => ?_) ?_ hn
    · have := dk n hn; omega
    · have : val X (fun n => n) (N + 1) * 2 + val X d (N + 1) = low := by
        rw [← vC, ← vD]; omega
      rw [← vlow, ← this, val_mul, val_add]
      simp only [mul_comm]
  -- second difference
  have Clt : 5 * C < X ^ (N + 1) := by
    have h5 : 5 * C = val X (fun n => if n < N + 1 then n * 5 else 0) (N + 1) := by
      rw [vC, mul_comm, val_mul]
      exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
    rw [h5]
    refine val_lt (fun n => ?_) _
    split_ifs <;> omega
  obtain ⟨f, fX, vF⟩ := exists_val hX0 (N + 1) (5 * C - 2 * low) (by omega)
  have fX' : ∀ n, f n < 2 ^ (k + 1) := fun n => hX ▸ fX n
  have fk : ∀ n < N + 1, f n < 2 ^ k := fun n hn =>
    lt_of_and (fX' n) (digit_and (k := k + 1) (s := f) (t := fun _ => 2 ^ k) fX'
      (fun _ => by omega) (by rw [← hX, ← vF, ← vM]; exact h5) hn)
  have e2 : ∀ n < N + 1, 2 * cnt2 S n + f n = 5 * n := fun n hn => by
    have h5 : 5 * C = val X (fun n => if n < N + 1 then n * 5 else 0) (N + 1) := by
      rw [vC, mul_comm, val_mul]
      exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
    have := val_congr_iff (X := X) (N := N + 1) (s := fun n => if n < N + 1 then n * 5 else 0)
      (t := fun n => 2 * cnt2 S n + f n) (fun n => by split_ifs <;> omega)
      (fun n hn => by have := fk n hn; have := hq2 n; omega) (by
        have : low * 2 + val X f (N + 1) = 5 * C := by rw [← vF]; omega
        rw [← h5, ← this, vlow, val_mul, val_add]
        simp only [mul_comm]) hn
    simp only [hn, ite_true] at this
    omega
  refine ⟨fun n hn => ⟨by have := e1 n (by omega); omega, by have := e2 n (by omega); omega⟩,
    fun x hx => ?_⟩
  -- zero digits at the terms
  have vP : P * (X - 1) = val X (fun n => if n ∈ S then X - 1 else 0) (N + 1) := by
    rw [eP, sum_mul, val]
    simp only [ite_mul, zero_mul]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => mul_comm _ _
    ext y
    simp only [mem_filter, mem_range]
    exact ⟨fun h => ⟨hS y h, h⟩, fun h => h.2⟩
  have := digit_and (k := k + 1) (s := d) (t := fun n => if n ∈ S then X - 1 else 0) dX'
      (fun n => by rw [← hX]; split_ifs <;> omega)
      (by rw [← hX, ← vD, ← vP]; exact h3) (hS x hx)
  rw [ite_eq_left hx, hX, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (dX' x)] at this
  have := e1 x (hS x hx)
  omega

/-! ### The weighted inequality -/

theorem rootCheck_bounds {l : List ℕ} : ∀ {m u b r : ℕ}, rootCheck m u b r l = true →
    (b :: l).Pairwise (· < ·) ∧ ∀ a ∈ l, a ≤ 1000000 := by
  induction l with
  | nil => intros; simp
  | cons a l ih =>
    intro m u b r h
    simp only [rootCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, h6⟩ := h
    obtain ⟨p, q⟩ := ih h6
    refine ⟨List.pairwise_cons.mpr ⟨fun c hc => ?_, p⟩, ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact h1
      · exact h1.trans ((List.pairwise_cons.mp p).1 c hc)
    · simpa using ⟨h2, q⟩

/-- A concave quadratic that is nonnegative at two points is nonnegative between them. -/
theorem quad_nonneg {p q z₀ z₁ z : ℝ} (h0 : 0 ≤ p * z₀ - q - 10 / 13 * z₀ ^ 2)
    (h1 : 0 ≤ p * z₁ - q - 10 / 13 * z₁ ^ 2) (a : z₀ ≤ z) (b : z ≤ z₁) :
    0 ≤ p * z - q - 10 / 13 * z ^ 2 := by
  rcases a.eq_or_lt with rfl | a
  · exact h0
  have : 0 ≤ (z₁ - z₀) * (p * z - q - 10 / 13 * z ^ 2) := by
    have e : (z₁ - z₀) * (p * z - q - 10 / 13 * z ^ 2) =
        (z₁ - z) * (p * z₀ - q - 10 / 13 * z₀ ^ 2) + (z - z₀) * (p * z₁ - q - 10 / 13 * z₁ ^ 2)
          + 10 / 13 * ((z₁ - z) * (z - z₀) * (z₁ - z₀)) := by ring
    rw [e]
    have i1 : 0 ≤ z₁ - z := by linarith
    have i2 : 0 ≤ z - z₀ := by linarith
    have i3 : 0 ≤ z₁ - z₀ := by linarith
    positivity
  exact nonneg_of_mul_nonneg_right this (by linarith)

theorem rootCheck_sound {l : List ℕ} : ∀ {m u b r : ℕ} {σ : ℝ}, rootCheck m u b r l = true →
    1000 * σ ≤ u → 0 ≤ ((m : ℝ) + 1) * √b - σ - 10 / 13 * √b ^ 2 →
    ∀ s : ℝ, b ≤ s → s ≤ 1000000 →
      10 / 13 * s ≤ ((m : ℝ) + 1) * √s - σ + (l.map fun a : ℕ => max 0 (√s - √a)).sum := by
  induction l with
  | nil =>
    intro m u b r σ h hu hb s hs hs'
    simp only [rootCheck, decide_eq_true_eq] at h
    have h' : (13 * u + 10000 * 1000000 : ℝ) ≤ 13 * ((m + 1) * 1000000) := by
      have := (Nat.cast_le (α := ℝ)).mpr h
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using this
    have s0 : 0 ≤ s := le_trans (by positivity) hs
    have hz : √s ≤ 1000 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have := quad_nonneg hb (z₁ := 1000) (by linarith only [h', hu]) (Real.sqrt_le_sqrt hs) hz
    rw [Real.sq_sqrt s0] at this
    simp only [List.map_nil, List.sum_nil]
    linarith
  | cons a l ih =>
    intro m u b r σ h hu hb s hs hs'
    simp only [rootCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    set t := root (1000000 * a) r
    have s0 : 0 ≤ s := le_trans (by positivity) hs
    have e : √((1000000 * a : ℕ) : ℝ) = 1000 * √a := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), show (1000000 : ℝ) = 1000 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have t1 : (t : ℝ) ≤ 1000 * √a := by
      rw [← e]; apply Real.le_sqrt_of_sq_le; rw [sq]; exact_mod_cast h3
    have t2 : 1000 * √a ≤ t + 1 := by
      rw [← e, Real.sqrt_le_left (by positivity), sq]; exact_mod_cast h4.le
    have h5' : (13 * u + 10000 * a : ℝ) ≤ 13 * ((m + 1) * t) := by exact_mod_cast h5
    have ha : 0 ≤ ((m : ℝ) + 1) * √a - σ - 10 / 13 * √a ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have : ((m : ℝ) + 1) * t ≤ (m + 1) * (1000 * √a) := by gcongr
      nlinarith
    rw [List.map_cons, List.sum_cons]
    rcases le_total s a with hsa | hsa
    · have := quad_nonneg hb ha (Real.sqrt_le_sqrt hs) (Real.sqrt_le_sqrt hsa)
      rw [Real.sq_sqrt s0] at this
      have p1 : 0 ≤ (l.map fun a : ℕ => max 0 (√s - √a)).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact le_max_left _ _
      have p2 := le_max_left (0 : ℝ) (√s - √a)
      linarith
    · have := ih (σ := σ + √a) h6 (by push_cast; linarith) (by push_cast; linarith) s hsa hs'
      rw [max_eq_right (by have := Real.sqrt_le_sqrt hsa; linarith)]
      push_cast at this
      linarith

/-! ### The listed terms -/

theorem terms_sorted : (0 :: terms).Pairwise (· < ·) := (rootCheck_bounds rootCheck_eq).1

theorem terms_nodup : terms.Nodup :=
  (List.pairwise_cons.mp terms_sorted).2.imp fun h => h.ne

/-- The listed terms as a finite set. -/
def table : Finset ℕ := terms.toFinset

theorem table_pos {x : ℕ} (h : x ∈ table) : 0 < x :=
  (List.pairwise_cons.mp terms_sorted).1 x (List.mem_toFinset.mp h)

theorem table_le {x : ℕ} (h : x ∈ table) : x ≤ 1000000 :=
  (rootCheck_bounds rootCheck_eq).2 x (List.mem_toFinset.mp h)

theorem length_terms : terms.length = 1593 := by decide +kernel

theorem card_table : #table = 1593 := by
  rw [table, List.toFinset_card_of_nodup terms_nodup, length_terms]

theorem sum_table {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ x ∈ table, f x = (terms.map f).sum := List.sum_toFinset f terms_nodup

/-- The check `(4)` at every real `s` up to `10 ^ 6`, for the listed terms. -/
theorem terms_weight {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ 1000000) :
    10 / 13 * s - √s ≤ ∑ x ∈ table, max 0 (√s - √x) := by
  have := rootCheck_sound (σ := 0) rootCheck_eq (by simp) (by simp) s (by simpa using h0) h
  rw [sum_table]
  simp only [Nat.cast_zero, zero_add, one_mul, sub_zero] at this
  linarith

theorem bigP_eq : bigP = ∑ x ∈ table, bigX ^ x := by
  rw [bigP, gen_eq, sum_table]

theorem bigPd_eq : bigPd = ∑ x ∈ table, bigX ^ (2 * x) := by
  rw [bigPd, gen_eq, sum_table, List.map_map, Function.comp_def]

theorem bigK_eq : bigK = #table := by rw [card_table, bigK, length_terms]

theorem bigC_eq : bigC = (bigXN * (bigN - 1) - (bigG - 1)) / (bigX - 1) := bigC.eq_1

theorem land_eq_zero {a b : ℕ} (h : Nat.beq (Nat.land a b) 0 = true) : a &&& b = 0 :=
  Nat.eq_of_beq_eq_true h

theorem bigN_eq : bigN = 1000000 + 1 := by simp only [bigN, Nat.reduceAdd]

theorem bigCheck_parts : 2 * bigC ≤ bigLow ∧ bigD &&& bigM = 0 ∧
    bigD &&& (bigP * (bigX - 1)) = 0 ∧ 2 * bigLow ≤ 5 * bigC ∧
    (5 * bigC - 2 * bigLow) &&& bigM = 0 := by
  have h := bigCheck_eq
  rw [bigCheck, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨Nat.le_of_ble_eq_true h1, land_eq_zero h2, land_eq_zero h3,
    Nat.le_of_ble_eq_true h4, land_eq_zero h5⟩

theorem terms_count : (∀ n ≤ 1000000, 2 * n ≤ cnt2 table n ∧ 2 * cnt2 table n ≤ 5 * n) ∧
    ∀ x ∈ table, cnt2 table x = 2 * x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := bigCheck_parts
  have hc : 2 * (#table * #table + 3 * #table) < 2 ^ 23 := by rw [card_table]; norm_num
  have hn : 5 * 1000000 < 2 ^ 23 := by norm_num
  have ec : bigc = (bigXN * bigXN * (bigK * bigK + 3 * bigK) - bigZ) / (bigX - 1) := bigc.eq_1
  have eG : bigG = (bigXN - 1) / (bigX - 1) := bigG.eq_1
  have eZ : bigZ = bigP * bigP + bigPd + 2 * bigP := bigZ.eq_1
  have eL : bigLow = bigc % bigXN := bigLow.eq_1
  have eM : bigM = bigG * bigY := bigM.eq_1
  have eD : bigD = bigLow - 2 * bigC := bigD.eq_1
  exact check_sound table hc bigX.eq_1 bigY.eq_1 bigN_eq (fun x hx => table_le hx) hn
    bigP_eq bigPd_eq bigK_eq eZ bigXN.eq_1 ec eG bigC_eq eL eM eD h1 h2 h3 h4 h5

end Erdos954RosenSequence
