import Conjectures.FullStarMatching.Linear
import Conjectures.FullStarMatching.ThreeA
import Mathlib.Data.Finset.Sum

/-!
# Word constructions

The lower-bound construction of Section 2: noncenters carry words, two noncenters are joined at a
center when their letters there differ, and each noncenter uses an allowed graph on the centers.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {s q : ℕ}

/-- The link of a noncenter is `K_{q+1}`-free when its graph on the centers is `K_q`-free. -/
theorem linkB_free {A B : Type*} (S : Sys A B) (x : B) {n : ℕ} (h : (S.D x).CliqueFree n) :
    (S.linkB x).CliqueFree (n + 1) := by
  intro K hK
  have h1 := K.card_toLeft_add_card_toRight
  rw [hK.card_eq] at h1
  have h2 : K.toRight.card ≤ 1 := by
    rw [card_le_one]
    intro y hy z hz
    by_contra hne
    rw [mem_toRight] at hy hz
    exact hK.isClique hy hz (fun h => hne (Sum.inr_injective h))
  refine (h.mono (show n ≤ K.toLeft.card by omega)) K.toLeft ⟨?_, rfl⟩
  intro a ha c hc hac
  have ha' := mem_toLeft.1 ha
  have hc' := mem_toLeft.1 hc
  exact hK.isClique ha' hc' (fun h => hac (Sum.inl_injective h))

/-- The word construction. -/
def wordSys {B : Type*} (v : B → Word s q) (T : B → SimpleGraph (Fin s)) : Sys (Fin s) B where
  G a :=
    { Adj := fun x y => v x a ≠ v y a
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  D := T
  C := ∅
  hC := by intro e he; simp at he

theorem wordSys_free {B : Type*} {b : Fin s → Fin s → Fin q} {v : B → Word s q}
    {T : B → SimpleGraph (Fin s)} (h : ∀ x, Allowed b (v x) (T x)) : (wordSys v T).Free q := by
  constructor
  · intro a
    refine ofLabel_cliqueFree _ (Sum.elim (fun c => b a c) (fun y => v y a)) ?_
    rintro (c | x) (d | y) hxy
    · simp [Sys.linkA, Sys.relA, wordSys] at hxy
    · exact ((h y).1 hxy).2.1.symm
    · exact ((h x).1 hxy).2.1
    · exact hxy
  · exact fun x => linkB_free _ _ (h x).2

/-- Part sizes and doubles determine the value of the word construction. -/
theorem wordSys_val {B : Type*} [Fintype B] (hq : 1 ≤ q) (v : B → Word s q)
    (T : B → SimpleGraph (Fin s)) :
    ((wordSys v T).val : ℝ) = s * (lam q * (Fintype.card B : ℝ) ^ 2 / 2) -
      ∑ a, (∑ j, dev (fun x => v x a) j ^ 2) / 2 + ∑ x, (ne (T x) : ℝ) := by
  have h : ∀ a, (ne ((wordSys v T).G a) : ℝ) = lam q * (Fintype.card B : ℝ) ^ 2 / 2 -
      (∑ j, dev (fun x => v x a) j ^ 2) / 2 := by
    intro a
    have h1 := defect_eq hq ((wordSys v T).G a) (fun x => v x a) (fun _ _ h => h)
    have h2 : ∀ x, miss ((wordSys v T).G a) (fun x => v x a) x = 0 := by
      intro x
      rw [miss, card_eq_zero, filter_eq_empty_iff]
      exact fun y _ hy => hy.2 hy.1
    simp only [h2, Nat.cast_zero, sum_const_zero, zero_div, zero_add] at h1
    linarith
  rw [Sys.val]; push_cast
  simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp [wordSys]

/-- Part sizes of a blow-up. -/
theorem sz_sigma {B : Type*} [Fintype B] (x : B → ℕ) (c : B → Fin q) (j : Fin q) :
    sz (fun y : Σ i, Fin (x i) => c y.1) j = ∑ i ∈ univ.filter (fun i => c i = j), x i := by
  rw [sz, card_filter, Fintype.sum_sigma, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : c i = j <;> simp [h]

/-- The lower bound in (17), valid for every `m`. -/
theorem lower_bound (hs : 1 ≤ s) (hq : 2 ≤ q) (m : ℕ) :
    s * (lam q * m ^ 2 / 2) + rho s q * m - s ^ 3 * q ^ 3 ≤ E s q m := by
  obtain ⟨b, p, g, hp, hr, -, -, -, hsupp⟩ := exists_rho hs hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsum := sum_dist hs (by omega) hp
  set N : ℕ := (univ.filter fun v => p v ≠ 0).card with hN
  have hNsq : N ≤ s * q := by
    refine hsupp.trans ?_
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; nlinarith
  have hNR : (N : ℝ) = ∑ v, if p v ≠ 0 then 1 else 0 := by
    rw [hN, card_filter]; push_cast; rfl
  let y : Word s q → ℕ := fun v => ⌊m * p v⌋₊
  have hy1 : ∀ v, (y v : ℝ) ≤ m * p v := fun v =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hp.1 v))
  have hy2 : ∀ v, m * p v - (if p v ≠ 0 then 1 else 0) ≤ y v := by
    intro v
    by_cases h : p v = 0
    · simp [h]
    · have := Nat.lt_floor_add_one (m * p v : ℝ)
      simp only [h, ne_eq, not_false_eq_true, ite_true]
      linarith
  have hYm : (∑ v, y v : ℕ) ≤ m := by
    have : ((∑ v, y v : ℕ) : ℝ) ≤ m := by
      push_cast
      refine (sum_le_sum fun v _ => hy1 v).trans ?_
      rw [← mul_sum, hsum, mul_one]
    exact_mod_cast this
  have hYN : (m : ℝ) - N ≤ (∑ v, y v : ℕ) := by
    push_cast
    refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => hy2 v)
    rw [sum_sub_distrib, ← mul_sum, hsum, mul_one, ← hNR]
  let v0 : Word s q := fun _ => ⟨0, by omega⟩
  let r := m - ∑ v, y v
  have hrN : (r : ℝ) ≤ N := by
    simp only [r]; rw [Nat.cast_sub hYm]; linarith
  let x : Word s q → ℕ := fun v => y v + if v = v0 then r else 0
  have hxm : ∑ v, x v = m := by
    simp only [x, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, r]
    omega
  choose T hT hTg using exists_gVal hq b
  let v : (Σ w : Word s q, Fin (x w)) → Word s q := fun i => i.1
  let S := wordSys v fun i => T i.1
  have hcard : Fintype.card (Σ w : Word s q, Fin (x w)) = m := by simp [hxm]
  have h1 := S.val_le_E' (m := m) (by omega) (wordSys_free (b := b) fun i => hT i.1)
    (Fintype.card_fin s) hcard
  have h2 : (S.val : ℝ) ≤ E s q m := by exact_mod_cast h1
  refine le_trans ?_ h2
  rw [wordSys_val (by omega), hcard]
  have hNsq' : (N : ℝ) ≤ s * q := by exact_mod_cast hNsq
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hdev : ∀ a j, dev (fun i => v i a) j ^ 2 ≤ ((s : ℝ) * q) ^ 2 := by
    intro a j
    have h3 : sz (fun i => v i a) j = ∑ w ∈ univ.filter (fun w : Word s q => w a = j), x w :=
      sz_sigma x (fun w => w a) j
    have h4 := hp.2 a j
    have h5 : dev (fun i => v i a) j = ∑ w ∈ univ.filter (fun w : Word s q => w a = j), (x w : ℝ) -
        m * ∑ w ∈ univ.filter (fun w : Word s q => w a = j), p w := by
      rw [dev, h3, hcard, h4]; push_cast; ring
    have h6 : dev (fun i => v i a) j ≤ s * q := by
      rw [h5, mul_sum, ← sum_sub_distrib]
      calc _ ≤ ∑ w ∈ univ.filter (fun w : Word s q => w a = j), (if w = v0 then (r : ℝ) else 0) := by
            refine sum_le_sum fun w _ => ?_
            have := hy1 w
            simp only [x]; push_cast; split_ifs <;> simp <;> linarith
        _ ≤ ∑ w, (if w = v0 then (r : ℝ) else 0) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by split_ifs <;> positivity
        _ = r := by simp
        _ ≤ _ := hrN.trans hNsq'
    have h7 : -(s * q : ℝ) ≤ dev (fun i => v i a) j := by
      rw [h5, mul_sum, ← sum_sub_distrib]
      calc -(s * q : ℝ) ≤ -(N : ℝ) := neg_le_neg hNsq'
        _ = ∑ w, -(if p w ≠ 0 then (1 : ℝ) else 0) := by rw [sum_neg_distrib, ← hNR]
        _ ≤ ∑ w ∈ univ.filter (fun w : Word s q => w a = j), -(if p w ≠ 0 then (1 : ℝ) else 0) := by
            rw [sum_neg_distrib, sum_neg_distrib]
            exact neg_le_neg (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun _ _ _ => by split_ifs <;> norm_num)
        _ ≤ _ := by
            refine sum_le_sum fun w _ => ?_
            have := hy2 w
            have h8 : (0 : ℝ) ≤ if w = v0 then (r : ℝ) else 0 := by split_ifs <;> positivity
            simp only [x]; push_cast; linarith
    exact sq_le_sq' h7 h6
  have hdev2 : ∑ a : Fin s, (∑ j, dev (fun i => v i a) j ^ 2) / 2 ≤ (s : ℝ) ^ 3 * q ^ 3 / 2 := by
    calc _ ≤ ∑ _a : Fin s, (∑ _j : Fin q, ((s : ℝ) * q) ^ 2) / 2 := by
          refine sum_le_sum fun a _ => ?_
          have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin q))) => hdev a j
          linarith
      _ = _ := by simp; ring
  have hdbl : rho s q * m - s ^ 3 * q ^ 3 / 2 ≤ ∑ i : (Σ w : Word s q, Fin (x w)), (ne (T i.1) : ℝ) := by
    rw [Fintype.sum_sigma]
    have e1 : ∀ w : Word s q, ∑ _i : Fin (x w), (ne (T w) : ℝ) = x w * gVal b w := by
      intro w; simp [hTg]
    rw [sum_congr rfl fun w _ => e1 w, hr, sum_mul]
    have h3 : (N : ℝ) * (s * (s - 1) / 2) ≤ s ^ 3 * q ^ 3 / 2 := by
      have hs2 : (0 : ℝ) ≤ s * (s - 1) / 2 := by nlinarith
      have hq' : (1 : ℝ) ≤ q := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
      have hq3 : (q : ℝ) ≤ q ^ 3 := by nlinarith [sq_nonneg (q : ℝ)]
      calc (N : ℝ) * (s * (s - 1) / 2) ≤ s * q * (s * (s - 1) / 2) := by gcongr
        _ ≤ s * q * (s * s / 2) := by gcongr; linarith
        _ = s ^ 3 * q / 2 := by ring
        _ ≤ _ := by gcongr
    have h4 : ∀ w, p w * gVal b w * m - (if p w ≠ 0 then 1 else 0) * (s * (s - 1) / 2) ≤
        x w * gVal b w := by
      intro w
      have h5 := gVal_le_half hq b w
      have h6 : (0 : ℝ) ≤ gVal b w := Nat.cast_nonneg _
      have h7 : m * p w - (if p w ≠ 0 then 1 else 0) ≤ x w := by
        have := hy2 w
        have h8 : (0 : ℝ) ≤ if w = v0 then (r : ℝ) else 0 := by split_ifs <;> positivity
        simp only [x]; push_cast; linarith
      have h8 := mul_le_mul_of_nonneg_right h7 h6
      have h9 : (0 : ℝ) ≤ if p w ≠ 0 then 1 else 0 := by split_ifs <;> norm_num
      have h10 := mul_le_mul_of_nonneg_left h5 h9
      linarith
    have h5 := sum_le_sum fun w (_ : w ∈ (univ : Finset (Word s q))) => h4 w
    rw [sum_sub_distrib, ← sum_mul (s := univ) (f := fun w => if p w ≠ 0 then (1 : ℝ) else 0),
      ← hNR] at h5
    linarith
  linarith

end FullStarMatching
