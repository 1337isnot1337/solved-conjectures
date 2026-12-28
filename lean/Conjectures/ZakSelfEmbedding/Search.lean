import Conjectures.ZakSelfEmbedding.Checker
import Conjectures.ZakSelfEmbedding.Basic

/-!
# Soundness of the search for packings

`codePacks_of_run`: a successful depth-first search gives a self-packing of the coded graph.
-/

namespace ZakSelfEmbedding

/-! ## Bit patterns -/

/-- `b` is a neighbour of `a` in the code. -/
def Adj' (T a b : ℕ) : Prop := (rowOf T a).testBit b = true

lemma adj'_iff {T a b : ℕ} : Adj' T a b ↔ b < 16 ∧ T.testBit (32 + (16 * a + b)) = true := by
  have : rowOf T a = (T >>> (32 + 16 * a)) &&& (2 ^ 16 - 1) := rfl
  rw [Adj', this, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.add_assoc]
  simp [and_comm]

lemma rowOf_lt (T a : ℕ) : rowOf T a < 2 ^ 16 :=
  lt_of_le_of_lt (Nat.and_le_right (n := T >>> (32 + 16 * a)) (m := 65535)) (by norm_num)

/-- The number with 16-bit digits `g 0, …, g (t - 1)`. -/
private def pack (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => 2 ^ 16 * pack (fun k => g (k + 1)) t + g 0

private lemma testBit_pack {g : ℕ → ℕ} (hg : ∀ k, g k < 2 ^ 16) (t k : ℕ) {r : ℕ} (hr : r < 16) :
    (pack g t).testBit (16 * k + r) = (decide (k < t) && (g k).testBit r) := by
  induction t generalizing g k with
  | zero => simp [pack]
  | succ t ih =>
    rw [pack, Nat.testBit_two_pow_mul_add _ (hg 0)]
    cases k with
    | zero => simp [hr]
    | succ k =>
      rw [ite_eq_right (by omega), show 16 * (k + 1) + r - 16 = 16 * k + r by omega,
        ih (fun k => hg (k + 1))]
      simp

private lemma pack_mul (g : ℕ → ℕ) (t r : ℕ) : pack g t * r = pack (fun k => g k * r) t := by
  induction t generalizing g with
  | zero => simp [pack]
  | succ t ih => rw [pack, pack, ← ih, Nat.add_mul, Nat.mul_assoc]

private lemma testBit_one' (r : ℕ) : Nat.testBit 1 r = decide (r = 0) := by
  cases r <;> simp [Nat.testBit_succ]

private lemma ones_eq : ones = pack (fun _ => 1) 16 := by decide +kernel

lemma testBit_ones (k : ℕ) {r : ℕ} (hr : r < 16) :
    ones.testBit (16 * k + r) = (decide (k < 16) && decide (r = 0)) := by
  rw [ones_eq, testBit_pack (by norm_num) _ _ hr]
  rw [testBit_one']

/-- `t` copies of `m` at distance 15. -/
private def rep (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => 2 ^ 15 * rep m t + m

private lemma testBit_rep {m : ℕ} (hm : m < 2 ^ 15) (t k : ℕ) {r : ℕ} (hr : r < 15) :
    (rep m t).testBit (15 * k + r) = (decide (k < t) && m.testBit r) := by
  induction t generalizing k with
  | zero => simp [rep]
  | succ t ih =>
    rw [rep, Nat.testBit_two_pow_mul_add _ hm]
    cases k with
    | zero => simp [hr]
    | succ k =>
      rw [ite_eq_right (by omega), show 15 * (k + 1) + r - 15 = 15 * k + r by omega, ih]
      simp

lemma testBit_spread {m : ℕ} (hm : m < 2 ^ 15) (k : ℕ) {r : ℕ} (hr : r < 16) :
    (spread m).testBit (16 * k + r) = (m.testBit k && decide (r = 0)) := by
  have e : spread m = rep m 16 &&& ones := by
    have : m * 0x200040008001000200040008001000200040008001000200040008001 = rep m 16 := by
      simp only [rep]; ring
    rw [← this]; rfl
  rw [e, Nat.testBit_and, testBit_ones k hr]
  by_cases h0 : r = 0
  swap
  · simp [h0]
  subst h0
  rcases lt_trichotomy k 15 with hk | rfl | hk
  · rw [show 16 * k + 0 = 15 * k + k by omega, testBit_rep hm _ _ hk]
    simp [show k < 16 by omega]
  · rw [show 16 * 15 + 0 = 15 * 16 + 0 by norm_num, testBit_rep hm _ _ (by norm_num),
      Nat.testBit_lt_two_pow hm]
    simp
  · rw [Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num) hk.le))]
    simp [show ¬ k < 16 by omega]

private lemma spread_eq {m : ℕ} (hm : m < 2 ^ 15) :
    spread m = pack (fun k => (m.testBit k).toNat) 16 := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  have h1 : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rw [show t = 16 * (t / 16) + t % 16 by omega, testBit_spread hm _ h1,
    testBit_pack (fun k => by cases m.testBit k <;> norm_num) _ _ h1]
  by_cases hk : t / 16 < 16
  · cases m.testBit (t / 16) <;> simp [hk, testBit_one']
  · rw [Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp

/-- Slot `k` of the product contains `r` if bit `k` of `m` is set. -/
lemma testBit_spread_mul {m r : ℕ} (hm : m < 2 ^ 15) (hr : r < 2 ^ 16) {k b : ℕ} (hk : k < 16)
    (hb : b < 16) (h1 : m.testBit k = true) (h2 : r.testBit b = true) :
    (spread m * r).testBit (16 * k + b) = true := by
  rw [spread_eq hm, pack_mul,
    testBit_pack (fun k => by cases m.testBit k <;> simp; exact hr) _ _ hb]
  simp [hk, h1, h2]

/-- Every slot below 16 of `2 ^ j * ones` contains `j`. -/
lemma testBit_pow_mul_ones (j : ℕ) {k : ℕ} (hk : k < 16) :
    (2 ^ j * ones).testBit (16 * k + j) = true := by
  rw [Nat.testBit_two_pow_mul, Nat.add_sub_cancel, show 16 * k = 16 * k + 0 by rfl,
    testBit_ones k (by norm_num)]
  simp [hk]

/-! ## The search -/

/-- The coded graph on `0, …, n - 1` embeds in its complement. -/
def CodePacks (n T : ℕ) : Prop := ∃ φ : ℕ → ℕ, (∀ a < n, φ a < n) ∧
  (∀ a < n, ∀ b < n, φ a = φ b → a = b) ∧
  ∀ a b, a < b → b < n → Adj' T a b → ¬ Adj' T (φ a) (φ b)

/-- The state `(i, p, A)` comes from a partial packing of the vertices below `i`. -/
def Valid (n T i p A : ℕ) : Prop := i < n ∧ ∃ φ : ℕ → ℕ, (∀ a < i, φ a < n) ∧
  (∀ a < i, ∀ b < i, φ a = φ b → a = b) ∧
  (∀ a b, a < b → b < i → Adj' T a b → ¬ Adj' T (φ a) (φ b)) ∧
  (∀ k b, i + k < n → b < 16 → A.testBit (16 * k + b) = true →
    b < n ∧ ∀ a < i, φ a ≠ b ∧ (Adj' T a (i + k) → ¬ Adj' T (φ a) b)) ∧
  ∀ b, p.testBit b = true → b < 16 ∧ A.testBit b = true

/-- All saved states are valid. -/
def ValidStk (n T : ℕ) : Stk → Prop
  | Stk.nil => True
  | Stk.cons i p A tl => Valid n T i p A ∧ ValidStk n T tl

lemma testBit_pick {p : ℕ} (hp : p ≠ 0) (lo : ℕ) : p.testBit (pick p lo) = true := by
  rw [pick]
  split_ifs with h
  · exact Nat.testBit_log2 hp
  · have := Nat.testBit_log2 h
    rw [Nat.testBit_and, Bool.and_eq_true] at this
    exact this.1

/-- Placing vertex `i` on `j`. -/
lemma Valid.step {n T i p A j : ℕ} (hn : n ≤ 15) (h : Valid n T i p A)
    (hj : p.testBit j = true) : ∃ φ : ℕ → ℕ, (∀ a < i + 1, φ a < n) ∧
      (∀ a < i + 1, ∀ b < i + 1, φ a = φ b → a = b) ∧
      (∀ a b, a < b → b < i + 1 → Adj' T a b → ¬ Adj' T (φ a) (φ b)) ∧
      ∀ k b, i + 1 + k < n → b < 16 → (next T i j A).testBit (16 * k + b) = true →
        b < n ∧ ∀ a < i + 1, φ a ≠ b ∧ (Adj' T a (i + 1 + k) → ¬ Adj' T (φ a) b) := by
  obtain ⟨hi, φ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨hj16, hjA⟩ := h5 j hj
  have hj' := h4 0 j (by omega) hj16 (by simpa using hjA)
  have old : ∀ a < i, Function.update φ i j a = φ a := fun a ha =>
    Function.update_of_ne (by omega) _ _
  have new : Function.update φ i j i = j := Function.update_self _ _ _
  refine ⟨Function.update φ i j, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
    · rw [old a ha]; exact h1 a ha
    · rw [new]; exact hj'.1
  · intro a ha b hb hab
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · rw [old a ha, old b hb] at hab; exact h2 a ha b hb hab
    · rw [old a ha, new] at hab; exact absurd hab (hj'.2 a ha).1
    · rw [old b hb, new] at hab; exact absurd hab.symm (hj'.2 b hb).1
    · rfl
  · intro a b hab hb hadj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · rw [old a (by omega), old b hb]; exact h3 a b hab hb hadj
    · rw [old a hab, new]; exact (hj'.2 a hab).2 (by simpa using hadj)
  · intro k b hk hb hbit
    have hk16 : k < 16 := by omega
    set X := spread (rowOf T i >>> (i + 1)) * rowOf T j ||| 2 ^ j * ones with hX
    have e : next T i j A = (A >>> 16) ^^^ (A >>> 16 &&& X) := rfl
    rw [e, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight] at hbit
    have hA : A.testBit (16 * (k + 1) + b) = true ∧ X.testBit (16 * k + b) = false := by
      rw [show 16 * (k + 1) + b = 16 + (16 * k + b) by ring]
      revert hbit
      cases A.testBit (16 + (16 * k + b)) <;> cases X.testBit (16 * k + b) <;> simp
    obtain ⟨hb1, hb2⟩ := h4 (k + 1) b (by omega) hb hA.1
    have hX' := hA.2
    rw [hX, Nat.testBit_or, Bool.or_eq_false_iff] at hX'
    refine ⟨hb1, fun a ha => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
    · rw [old a ha, show i + 1 + k = i + (k + 1) by ring]
      exact hb2 a ha
    · rw [new]
      constructor
      · rintro rfl
        rw [testBit_pow_mul_ones _ hk16] at hX'
        exact absurd hX'.2 (by simp)
      · intro hadj hadj'
        have hm : rowOf T a >>> (a + 1) < 2 ^ 15 := by
          rw [Nat.shiftRight_eq_div_pow]
          refine Nat.div_lt_of_lt_mul ((rowOf_lt T a).trans_le ?_)
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [testBit_spread_mul hm (rowOf_lt T j) hk16 hb
          (by rw [Nat.testBit_shiftRight]; exact hadj) hadj'] at hX'
        exact absurd hX'.1 (by simp)

/-- A successful search gives a packing. -/
theorem codePacks_of_run {n T lo : ℕ} (hn : n ≤ 15) (fuel : ℕ) {i p A : ℕ} {stk : Stk}
    (h : Valid n T i p A) (hs : ValidStk n T stk) (hrun : run n T lo fuel i p A stk = true) :
    CodePacks n T := by
  induction fuel generalizing i p A stk with
  | zero => exact absurd hrun (by simp [run_zero])
  | succ f ih =>
    by_cases hp : p = 0
    · subst hp
      cases stk with
      | nil => exact absurd hrun (by simp [run_succ_nil])
      | cons i' p' A' tl => exact ih hs.1 hs.2 (run_succ_cons .. ▸ hrun)
    · obtain ⟨φ, h1, h2, h3, h4⟩ := h.step hn (testBit_pick hp lo)
      have hi := h.1
      rw [run_succ _ _ _ _ _ _ _ _ hp] at hrun
      split_ifs at hrun with hlast
      · obtain rfl : n = i + 1 := by omega
        exact ⟨φ, h1, h2, h3⟩
      · refine ih (stk := Stk.cons i (p ^^^ 2 ^ pick p lo) A stk)
          ⟨by omega, φ, h1, h2, h3, h4, fun b hb => ?_⟩ ⟨?_, hs⟩ hrun
        · rw [show 65535 = 2 ^ 16 - 1 by norm_num, Nat.testBit_and,
            Nat.testBit_two_pow_sub_one] at hb
          simpa [and_comm] using hb
        · obtain ⟨-, ψ, g1, g2, g3, g4, g5⟩ := h
          refine ⟨hi, ψ, g1, g2, g3, g4, fun b hb => g5 b ?_⟩
          rw [Nat.testBit_xor, Nat.testBit_two_pow] at hb
          by_cases hb' : pick p lo = b
          · rw [← hb']; exact testBit_pick hp lo
          · simpa [hb'] using hb

/-- The initial state is valid when every slot lies in `{0, …, n - 1}`. -/
lemma valid_zero {n T h : ℕ} (hn0 : 0 < n) (hn : n ≤ 15) :
    let A := h &&& ((2 ^ n - 1) * ones)
    Valid n T 0 (A &&& 65535) A := by
  intro A
  have hA : ∀ k b, b < 16 → A.testBit (16 * k + b) = true → b < n := by
    intro k b hb h1
    have h2 : (2 ^ n - 1) < 2 ^ 16 :=
      (Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_and, Bool.and_eq_true, ones_eq, Nat.mul_comm (2 ^ n - 1), pack_mul,
      testBit_pack (by simpa using h2) _ _ hb, one_mul, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true] at h1
    simpa using h1.2.2
  refine ⟨hn0, id, by simp, by simp, by simp, fun k b _ hb h1 => ⟨hA k b hb h1, by simp⟩,
    fun b hb => ?_⟩
  rw [show 65535 = 2 ^ 16 - 1 by norm_num, Nat.testBit_and, Nat.testBit_two_pow_sub_one] at hb
  simpa [and_comm] using hb

lemma codePacks_of_tries {n T : ℕ} (hn0 : 0 < n) (hn : n ≤ 15) (l : List ℕ)
    (h : tries n T ((2 ^ n - 1) * ones) l = true) : CodePacks n T := by
  induction l with
  | nil => exact absurd h (by simp [tries])
  | cons lo l ih =>
    change ifb _ _ _ = true at h
    rw [ifb_eq] at h
    split_ifs at h with h1
    · have := valid_zero (T := T) (h := (2 ^ n - 1) * ones) hn0 hn
      simp only [Nat.and_self] at this
      exact codePacks_of_run hn 25 this (stk := Stk.nil) trivial h1
    · exact ih h

lemma codePacks_of_hints {n T : ℕ} (hn0 : 0 < n) (hn : n ≤ 15) (l : List ℕ)
    (h : hints n T ((2 ^ n - 1) * ones) l = true) : CodePacks n T := by
  induction l with
  | nil => exact absurd h (by simp [hints])
  | cons lo l ih =>
    change ifb _ _ _ = true at h
    rw [ifb_eq, force_eq] at h
    split_ifs at h with h1
    · exact codePacks_of_run hn n (valid_zero hn0 hn) (stk := Stk.nil) trivial h1
    · exact ih h

lemma mem_of_memb {T : ℕ} (l : List ℕ) (h : memb T l = true) : T ∈ l := by
  induction l with
  | nil => exact absurd h (by simp [memb])
  | cons a l ih =>
    change ifb _ _ _ = true at h
    rw [ifb_eq] at h
    split_ifs at h with h1
    · rw [Nat.eq_of_beq_eq_true h1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- A successful leaf packs or belongs to the list. -/
theorem leaf_sound {P : Par} (hn0 : 0 < P.n) (hn : P.n ≤ 15) {T : ℕ} (h : leaf P T = true) :
    CodePacks P.n T ∨ T ∈ P.L := by
  change force _ _ = true at h
  rw [force_eq, force_eq, ifb_eq, ifb_eq] at h
  split_ifs at h with h1 h2
  · exact Or.inl (codePacks_of_tries hn0 hn _ h1)
  · exact Or.inr (mem_of_memb _ h2)
  · exact Or.inl (codePacks_of_hints hn0 hn _ h)

end ZakSelfEmbedding
