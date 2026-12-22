import Conjectures.LocRamFour
import Conjectures.LocRamTree

/-!
# Random graphs on a list of branches

Take distinct branches at one depth and, for each two of them, a small set of
pairs of leaves. Two branches are joined when all these pairs have the chosen
colour. This graph is at least as dense as one with independent edges.
-/

namespace LocRam

open Finset

variable {T : ℕ} {I : Type*}

/-- A family of tests between distinct branches at depth `j+1`. -/
structure Tests (T j h : ℕ) (I : Type*) where
  branch : I → Leaf T
  inj : ∀ a b, pre (j+1) (branch a) = pre (j+1) (branch b) → a = b
  rel : I → I → Finset (Leaf T × Leaf T)
  mem : ∀ a b, ∀ r ∈ rel a b, pre (j+1) r.1 = pre (j+1) (branch a) ∧
    pre (j+1) r.2 = pre (j+1) (branch b)
  symm : ∀ a b, ∀ r ∈ rel a b, r.swap ∈ rel b a
  card : ∀ a b, #(rel a b) ≤ h

open Classical in
/-- All tests between the two members of `e` have colour `c`. -/
noncomputable def Tests.joined {j h : ℕ} (F : Tests T j h I) (n : ℕ) (c : Bool) (e : Finset I)
    (x : Coin T → Bool) : Bool :=
  decide (#e = 2 → ∀ a ∈ e, ∀ b ∈ e, a ≠ b → ∀ r ∈ F.rel a b, col n x r.1 r.2 = c)

theorem Tests.joined_iff {j h : ℕ} (F : Tests T j h I) {n : ℕ} {c : Bool} {e : Finset I}
    {x : Coin T → Bool} : F.joined n c e x = true ↔
      (#e = 2 → ∀ a ∈ e, ∀ b ∈ e, a ≠ b → ∀ r ∈ F.rel a b, col n x r.1 r.2 = c) := by
  simp only [Tests.joined, decide_eq_true_eq]

variable [DecidableEq I]

theorem Tests.of_joined {j h : ℕ} (F : Tests T j h I) {n : ℕ} {c : Bool} {a b : I}
    {x : Coin T → Bool} (hab : a ≠ b) (hj : F.joined n c {a, b} x = true) :
    ∀ r ∈ F.rel a b, col n x r.1 r.2 = c :=
  F.joined_iff.mp hj (card_pair hab) a (mem_insert_self _ _) b
    (mem_insert_of_mem (mem_singleton_self _)) hab

variable [Fintype I]

/-- The total probability of the coins tested below level `j`. -/
def lower (T : ℕ) (p w : ℝ) (j n : ℕ) : ℝ := ∑ i ∈ Ico (j+1) n, if i = T then w else p

theorem Tests.dominate {j h n : ℕ} (F : Tests T j h I) {p w : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1/2)
    (w0 : 0 ≤ w) (w1 : w ≤ 1) (hjn : j < n) (hn : n ≤ T+1) (hjT : j < T)
    (hs : h*lower T p w j n ≤ 1/2) (c : Bool) {G : (Finset I → Bool) → ℝ} (hG : Antitone G) :
    ex (bias T p w) (fun x => G fun e => F.joined n c e x) ≤ ex (fun _ : Finset I => p/2) G := by
  classical
  have b0 (k) := (bias_mem (T := T) p0 p1 w0 w1 k).1
  have b1 (k) := (bias_mem (T := T) p0 p1 w0 w1 k).2
  have l0 : 0 ≤ lower T p w j n := sum_nonneg fun i _ => by split <;> assumption
  let β (a : I) := pre (j+1) (F.branch a)
  let B (e : Finset I) : Finset (Coin T) :=
    if #e = 2 then univ.filter fun k => ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧ k ∈ block j (β a) (β b) else ∅
  -- a pair `{a, b}` has exactly one block
  have hB {a b : I} (hab : a ≠ b) : B {a, b} = block j (β a) (β b) := by
    simp only [B, card_pair hab, ite_true]
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a', rfl | rfl, b', rfl | rfl, h, hk⟩
      · exact absurd rfl h
      · exact hk
      · rwa [block, Sym2.eq_swap] at hk
      · exact absurd rfl h
    · exact fun hk => ⟨a, .inl rfl, b, .inr rfl, hab, hk⟩
  refine LocRam.dominate b0 b1 (by linarith) (by linarith) B (fun e x => F.joined n c e x)
    (fun e a hea x y => ?_) (fun e y => ?_) hG
  · unfold Tests.joined
    refine decide_eq_decide.mpr (forall_congr' fun he => ?_)
    refine forall₂_congr fun a₁ h₁ => forall₂_congr fun a₂ h₂ => forall_congr' fun h12 =>
      forall₂_congr fun r hr => ?_
    have hk (i) (hi : i < n) : key i r.1 r.2 ∉ B a := by
      simp only [B]
      split_ifs with ha
      · simp only [mem_filter, mem_univ, true_and, not_exists, not_and]
        intro a₃ h₃ a₄ h₄ h34 hk
        by_cases hij : i < j
        · exact key_not_mem_block hij (by omega) _ _ _ _ hk
        · rw [key_mem_block (by omega) (by omega), (F.mem _ _ r hr).1, (F.mem _ _ r hr).2,
            Sym2.eq_iff] at hk
          have e1 : e = {a₁, a₂} := (eq_of_subset_of_card_le
            (insert_subset h₁ (singleton_subset_iff.mpr h₂)) (by rw [card_pair h12, he])).symm
          have e2 : a = {a₃, a₄} := (eq_of_subset_of_card_le
            (insert_subset h₃ (singleton_subset_iff.mpr h₄)) (by rw [card_pair h34, ha])).symm
          rcases hk with ⟨h, h'⟩ | ⟨h, h'⟩
          · exact hea (by rw [e1, e2, F.inj _ _ h, F.inj _ _ h'])
          · exact hea (by rw [e1, e2, F.inj _ _ h, F.inj _ _ h', pair_comm])
      · exact notMem_empty _
    rw [col_congr (y := y) fun i hi => ite_eq_right (hk i hi)]
  · by_cases he : #e = 2
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he
      have hR : (#(F.rel a b) : ℝ)*lower T p w j n ≤ 1/2 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (F.card a b)) l0).trans hs
      refine (pair_prob p0 p1 w0 w1 hjn hn hjT (F.branch a) (F.branch b) (F.rel a b)
        (F.mem a b) c hR y).trans (ex_mono b0 b1 fun x => ?_)
      rw [hB hab]
      split_ifs with h2 h3 h3
      · exact le_rfl
      · refine absurd (F.joined_iff.mpr fun _ a₁ h₁ a₂ h₂ h12 r hr => ?_) h3
        simp only [mem_insert, mem_singleton] at h₁ h₂
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
        · exact absurd rfl h12
        · exact h2 r hr
        · rw [col_symm]; exact h2 _ (F.symm _ _ r hr)
        · exact absurd rfl h12
      · exact zero_le_one
      · exact le_rfl
    · have : (fun x => if F.joined n c e (mix (B e) x y) = true then (1:ℝ) else 0) =
          fun _ => 1 := by
        funext x
        have : F.joined n c e (mix (B e) x y) = true :=
          F.joined_iff.mpr fun h => absurd h he
        exact ite_eq_left this
      rw [this, ex_const]; linarith

/-- Among enough branches, some four have all their tests right. -/
theorem Tests.four {j h n : ℕ} (F : Tests T j h I) {p w : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1/2)
    (w0 : 0 ≤ w) (w1 : w ≤ 1) (hjn : j < n) (hn : n ≤ T+1) (hjT : j < T)
    (hs : h*lower T p w j n ≤ 1/2) (c : Bool) {l : ℝ} (hq : 4 ≤ Fintype.card I)
    (h1 : l ≤ (Fintype.card I:ℝ)^2*(p/2)) (h2 : l ≤ (Fintype.card I:ℝ)^3*(p/2)^3)
    (h3 : l ≤ (Fintype.card I:ℝ)^4*(p/2)^6) :
    ex (bias T p w) (fun x => noFour fun e => F.joined n c e x) ≤ Real.exp (-(l/100000)) :=
  (F.dominate p0 p1 w0 w1 hjn hn hjT hs c noFour_anti).trans
    (no_four (by linarith) (by linarith) hq h1 h2 h3)

/-- The indicator that no edge is present. -/
def noTwo (x : Finset I → Bool) : ℝ :=
  if ∀ e ∈ powersetCard 2 (univ : Finset I), x e = false then 1 else 0

/-- Among enough branches, some two have all their tests right. -/
theorem Tests.two {j h n : ℕ} (F : Tests T j h I) {p w : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1/2)
    (w0 : 0 ≤ w) (w1 : w ≤ 1) (hjn : j < n) (hn : n ≤ T+1) (hjT : j < T)
    (hs : h*lower T p w j n ≤ 1/2) (c : Bool) :
    ex (bias T p w) (fun x => noTwo fun e => F.joined n c e x) ≤
      Real.exp (-(p/2*(Fintype.card I).choose 2)) := by
  have anti : Antitone (noTwo (I := I)) := by
    intro x y hxy
    unfold noTwo
    split_ifs with h1 h2 h2
    · exact le_rfl
    · refine absurd (fun e he => ?_) h2
      have := hxy e
      rw [h1 e he] at this
      exact le_bot_iff.mp this
    · exact zero_le_one
    · exact le_rfl
  refine (F.dominate p0 p1 w0 w1 hjn hn hjT hs c anti).trans ?_
  have e : ex (fun _ : Finset I => p/2) noTwo = (1-p/2)^(Fintype.card I).choose 2 := by
    have := ex_cylinder (p := fun _ : Finset I => p/2) (powersetCard 2 univ) fun _ => false
    simp only [Bool.false_eq_true, ite_false, prod_const, card_powersetCard, card_univ] at this
    exact this
  rw [e, ← mul_neg, neg_eq_neg_one_mul, ← mul_assoc, mul_comm _ ((_ : ℕ) : ℝ), Real.exp_nat_mul]
  refine pow_le_pow_left₀ (by linarith) ?_ _
  have := Real.add_one_le_exp (p/2*-1)
  linarith

end LocRam
