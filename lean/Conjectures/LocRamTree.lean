import Conjectures.LocRamDominate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.Positivity

/-!
# Random colourings from a binary tree

Leaves of the binary tree of depth `T` are vectors of `T` bits. At each depth a
coin for each pair of branches reverses all the colours between them. The last
level is a coin for each pair of leaves.
-/

namespace LocRam

open Finset

abbrev Leaf (T : ℕ) := Fin T → Bool

/-- The branch at depth `j` that contains `x`, written as its first leaf. -/
def pre {T : ℕ} (j : ℕ) (x : Leaf T) : Leaf T := fun i => if i.1 < j then x i else false

/-- Coins are indexed by a level and an unordered pair of branches. -/
abbrev Coin (T : ℕ) := Fin (T+1) × Sym2 (Leaf T)

variable {T : ℕ}

theorem pre_pre {i j : ℕ} (h : i ≤ j) (x : Leaf T) : pre i (pre j x) = pre i x := by
  funext k; simp only [pre]; split_ifs <;> first | rfl | omega

theorem pre_self {j : ℕ} (h : T ≤ j) (x : Leaf T) : pre j x = x := by
  funext k; exact ite_eq_left (k.2.trans_le h)

/-- The coin used at level `i` for a pair of leaves. -/
def key (i : ℕ) (x y : Leaf T) : Coin T := (Fin.ofNat (T+1) i, s(pre (i+1) x, pre (i+1) y))

/-- The colour of a pair of leaves after the first `n` levels. -/
def col : ℕ → (Coin T → Bool) → Leaf T → Leaf T → Bool
  | 0, _, _, _ => false
  | n+1, x, a, b => xor (col n x a b) (x (key n a b))

theorem key_symm (i : ℕ) (a b : Leaf T) : key i a b = key i b a := by
  simp only [key, Sym2.eq_swap]

theorem col_symm (n : ℕ) (x : Coin T → Bool) (a b : Leaf T) : col n x a b = col n x b a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [col, ih, key_symm n a b]

theorem key_val {i : ℕ} (hi : i ≤ T) (a b : Leaf T) : (key i a b).1.1 = i :=
  Nat.mod_eq_of_lt (by omega)

/-- Colours only depend on the coins used. -/
theorem col_congr {n : ℕ} {x y : Coin T → Bool} {a b : Leaf T}
    (h : ∀ i < n, x (key i a b) = y (key i a b)) : col n x a b = col n y a b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [col, ih fun i hi => h i (by omega), h n (by omega)]

theorem col_pre {j n : ℕ} (h : j ≤ n) (x : Coin T → Bool) (a b : Leaf T) :
    col j x (pre n a) (pre n b) = col j x a b := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [col, ih (by omega), key, pre_pre h]

/-- The probabilities of the coins: `p` in the tree and `w` for single pairs. -/
def bias (T : ℕ) (p w : ℝ) (k : Coin T) : ℝ := if k.1.1 = T then w else p

/-- The coins at levels from `j` on between two branches at depth `j+1`. -/
def block (j : ℕ) (β γ : Leaf T) : Finset (Coin T) :=
  {k | j ≤ k.1.1 ∧ k.2.map (pre (j+1)) = s(β, γ)}

theorem key_mem_block {j i : ℕ} (hj : j ≤ i) (hi : i ≤ T) (a b : Leaf T) (β γ : Leaf T) :
    key i a b ∈ block j β γ ↔ s(pre (j+1) a, pre (j+1) b) = s(β, γ) := by
  rw [block, mem_filter, key_val hi]
  simp only [mem_univ, hj, true_and]
  rw [key, Sym2.map_mk, pre_pre (by omega), pre_pre (by omega)]

theorem key_not_mem_block {j i : ℕ} (hj : i < j) (hi : i ≤ T) (a b : Leaf T) (β γ : Leaf T) :
    key i a b ∉ block j β γ := by
  rw [block, mem_filter, key_val hi]; omega

theorem one_sub_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) : 1-∑ i ∈ s, f i ≤ ∏ i ∈ s, (1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h2 : ∏ i ∈ s, (1-f i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (h1 i)) fun i _ => by linarith [h0 i]
    nlinarith [h0 a, h1 a, mul_nonneg (sub_nonneg.mpr (h1 a)) (sub_nonneg.mpr ih)]

theorem sum_image_le {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (g : ι → κ) (f : κ → ℝ)
    (h0 : ∀ k, 0 ≤ f k) : ∑ k ∈ s.image g, f k ≤ ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases h : g a ∈ s.image g
    · rw [insert_eq_of_mem h]; linarith [h0 (g a)]
    · rw [sum_insert h]; linarith

section Pair

variable {p w : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1/2) (w0 : 0 ≤ w) (w1 : w ≤ 1)
include p0 p1 w0 w1

theorem bias_mem (k : Coin T) : 0 ≤ bias T p w k ∧ bias T p w k ≤ 1 := by
  unfold bias; split <;> constructor <;> linarith

/-- Whatever the other coins are, a few pairs between two branches all get a
prescribed colour with probability at least `p/2`. -/
theorem pair_prob {j n : ℕ} (hjn : j < n) (hn : n ≤ T+1) (hjT : j < T) (β γ : Leaf T)
    (R : Finset (Leaf T × Leaf T))
    (hR : ∀ r ∈ R, pre (j+1) r.1 = pre (j+1) β ∧ pre (j+1) r.2 = pre (j+1) γ) (c : Bool)
    (hs : #R*∑ i ∈ Ico (j+1) n, (if i = T then w else p) ≤ 1/2) (y : Coin T → Bool) :
    p/2 ≤ ex (bias T p w) fun x =>
      if ∀ r ∈ R, col n (mix (block j (pre (j+1) β) (pre (j+1) γ)) x y) r.1 r.2 = c
        then 1 else 0 := by
  have b0 (k) := (bias_mem (T := T) p0 p1 w0 w1 k).1
  have b1 (k) := (bias_mem (T := T) p0 p1 w0 w1 k).2
  let B := block j (pre (j+1) β) (pre (j+1) γ)
  let v := xor (col j y β γ) c
  let k₀ := key j β γ
  let Z := (Ico (j+1) n ×ˢ R).image fun a => key a.1 a.2.1 a.2.2
  have hk₀ : k₀ ∉ Z := fun h => by
    obtain ⟨⟨i, r⟩, hi, h⟩ := mem_image.mp h
    have hi := mem_Ico.mp (mem_product.mp hi).1
    have := congrArg (fun k : Coin T => k.1.1) h
    simp only [k₀, key_val (show i ≤ T by omega), key_val hjT.le] at this
    omega
  have good (x : Coin T → Bool)
      (hx : ∀ k ∈ insert k₀ Z, x k = if k = k₀ then v else false) :
      ∀ r ∈ R, col n (mix B x y) r.1 r.2 = c := by
    intro r hr
    have hrB (i) (hi : j ≤ i) (hi' : i ≤ T) : key i r.1 r.2 ∈ B := by
      rw [key_mem_block hi hi', (hR r hr).1, (hR r hr).2]
    have main (m : ℕ) (hm : j+1+m ≤ n) : col (j+1+m) (mix B x y) r.1 r.2 = c := by
      induction m with
      | zero =>
        have e1 : col j (mix B x y) r.1 r.2 = col j y β γ := by
          rw [← col_pre (Nat.le_succ j) y β γ, Nat.succ_eq_add_one, ← (hR r hr).1,
            ← (hR r hr).2, col_pre (Nat.le_succ j)]
          exact col_congr fun i hi => ite_eq_right (key_not_mem_block hi (by omega) _ _ _ _)
        have e2 : key j r.1 r.2 = k₀ := by
          simp only [key, k₀, (hR r hr).1, (hR r hr).2]
        have e3 : mix B x y k₀ = v := by
          rw [← e2, mix, ite_eq_left (hrB j le_rfl hjT.le), e2, hx k₀ (mem_insert_self _ _),
            ite_eq_left rfl]
        rw [add_zero, col, e1, e2, e3]
        simp only [v]; cases col j y β γ <;> cases c <;> rfl
      | succ m ih =>
        have hZ : key (j+1+m) r.1 r.2 ∈ Z :=
          mem_image.mpr ⟨(j+1+m, r), mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hr⟩, rfl⟩
        have e3 : mix B x y (key (j+1+m) r.1 r.2) = false := by
          rw [mix, ite_eq_left (hrB _ (by omega) (by omega)), hx _ (mem_insert_of_mem hZ),
            ite_eq_right fun h : key (j+1+m) r.1 r.2 = k₀ => hk₀ (h ▸ hZ)]
        rw [← add_assoc, col, ih (by omega), e3, Bool.xor_false]
    have := main (n-(j+1)) (by omega)
    rwa [show j+1+(n-(j+1)) = n by omega] at this
  have h1 : ex (bias T p w) (fun x => if ∀ k ∈ insert k₀ Z, x k = if k = k₀ then v else false
      then 1 else 0) ≤ ex (bias T p w) fun x =>
        if ∀ r ∈ R, col n (mix B x y) r.1 r.2 = c then 1 else 0 := by
    refine ex_mono b0 b1 fun x => ?_
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (good x h2) h3
    · exact zero_le_one
    · exact le_rfl
  refine le_trans ?_ h1
  rw [ex_cylinder, prod_insert hk₀]
  have e4 : p ≤ if (if k₀ = k₀ then v else false) then bias T p w k₀ else 1-bias T p w k₀ := by
    have : bias T p w k₀ = p := ite_eq_right (by rw [key_val hjT.le]; omega)
    rw [this, ite_eq_left rfl]
    split <;> linarith
  have e5 : (∏ k ∈ Z, if (if k = k₀ then v else false) then bias T p w k else 1-bias T p w k) =
      ∏ k ∈ Z, (1-bias T p w k) := prod_congr rfl fun k hk => by
    have : k ≠ k₀ := fun h => hk₀ (h ▸ hk)
    simp [this]
  have e6 : ∑ k ∈ Z, bias T p w k ≤ 1/2 := by
    refine le_trans ?_ hs
    refine (sum_image_le _ _ _ b0).trans (le_of_eq ?_)
    rw [sum_product, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_Ico.mp hi
    simp only [bias, key_val (show i ≤ T by omega), sum_const, nsmul_eq_mul]
  rw [e5]
  have e7 := one_sub_sum_le Z (bias T p w) b0 b1
  calc p/2 = p*(1/2) := by ring
    _ ≤ _ := mul_le_mul e4 (by linarith) (by norm_num) (p0.trans e4)

end Pair

end LocRam
