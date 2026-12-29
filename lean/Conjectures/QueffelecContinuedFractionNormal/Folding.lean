import Conjectures.QueffelecContinuedFractionNormal.Normal

/-!
# Folded continued fractions

If `M (i + 1) ≥ 2 * M i + 2`, then the partial quotients of the sum of all `b ^ (-M i)` are at most
`b ^ M 0` or of the form `b ^ k - 1`.
-/

namespace QueffelecContinuedFractionNormal

open Finset

/-- The folding identity for a word that ends with a letter `c ≥ 2`. -/
theorem fold_step {V : List ℕ} {c Z : ℕ} (hc : 2 ≤ c) (hZ : 2 ≤ Z)
    (he : (V ++ [c]).length % 2 = 0) :
    den (V ++ [c] ++ (Z - 1) :: 1 :: (c - 1) :: V.reverse) = Z * den (V ++ [c]) ^ 2 ∧
      num (V ++ [c] ++ (Z - 1) :: 1 :: (c - 1) :: V.reverse) =
        num (V ++ [c]) * Z * den (V ++ [c]) + 1 := by
  have h1 : den (V ++ [c]) = c * den V.reverse + num V.reverse := by
    rw [← den_reverse, List.reverse_append]; simp
  have h2 : den' (V ++ [c]) = den V.reverse := by
    rw [← num_reverse, List.reverse_append]; simp
  have hdet := det_eq (V ++ [c])
  rw [(Nat.even_iff.2 he).neg_one_pow] at hdet
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ c)
  obtain ⟨Z, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ Z)
  constructor
  · rw [den_append]
    simp only [Nat.add_sub_cancel, den_cons, num_cons]
    rw [h1, h2]; ring
  · rw [num_append]
    simp only [Nat.add_sub_cancel, den_cons, num_cons]
    zify at h1 h2 ⊢
    rw [h1, h2] at hdet
    rw [h1]
    linear_combination hdet

/-- The letters allowed in the folded words. -/
def Allowed (b a c : ℕ) : Prop := c ≤ 1 + a ∨ ∃ k, c + 1 = b ^ k

/-- The folded word of the `i`th partial sum. -/
theorem fold_words {b : ℕ} (hb : 2 ≤ b) {M : ℕ → ℕ} (h0 : 2 ≤ M 0)
    (hM : ∀ i, 2 * M i + 2 ≤ M (i + 1)) (i : ℕ) :
    ∃ (V : List ℕ) (c : ℕ), 2 ≤ c ∧ c ≤ 1 + (b ^ M 0 - 1) ∧
      Pos ((b ^ M 0 - 1) :: V ++ [c]) ∧ ((b ^ M 0 - 1) :: V ++ [c]).length % 2 = 0 ∧ i ≤ V.length ∧
      den ((b ^ M 0 - 1) :: V ++ [c]) = b ^ M (i + 1) ∧
      (num ((b ^ M 0 - 1) :: V ++ [c]) : ℝ) / (b : ℝ) ^ M (i + 1) =
        ∑ k ∈ range (i + 2), 1 / (b : ℝ) ^ M k ∧
      ∀ e ∈ (b ^ M 0 - 1) :: V ++ [c], Allowed b (b ^ M 0 - 1) e := by
  have hbR : (0 : ℝ) < b := by positivity
  have hZ : ∀ i, 2 ≤ b ^ (M (i + 1) - 2 * M i) := fun i =>
    hb.trans (Nat.le_self_pow (by have := hM i; omega) b)
  have hZb : ∀ i, b ^ (M (i + 1) - 2 * M i) * (b ^ M i) ^ 2 = b ^ M (i + 1) := fun i => by
    rw [← pow_mul, ← pow_add]; congr 1; have := hM i; omega
  -- the change of the partial sum
  have sum : ∀ {i N : ℕ}, (N : ℝ) / (b : ℝ) ^ M i = ∑ k ∈ range (i + 1), 1 / (b : ℝ) ^ M k →
      ((N * b ^ (M (i + 1) - 2 * M i) * b ^ M i + 1 : ℕ) : ℝ) / (b : ℝ) ^ M (i + 1) =
        ∑ k ∈ range (i + 1 + 1), 1 / (b : ℝ) ^ M k := by
    intro i N h
    rw [sum_range_succ, ← h]
    have e : (b : ℝ) ^ M (i + 1) = (b : ℝ) ^ (M (i + 1) - 2 * M i) * ((b : ℝ) ^ M i) ^ 2 := by
      exact_mod_cast (hZb i).symm
    rw [e]
    push_cast
    field_simp
  set a := b ^ M 0 - 1 with ha
  have ha1 : a + 1 = b ^ M 0 := Nat.sub_add_cancel (Nat.pos_of_ne_zero (by positivity))
  have ha3 : 3 ≤ a := by
    have : 2 ^ 2 ≤ b ^ M 0 := (Nat.pow_le_pow_left hb 2).trans (Nat.pow_le_pow_right (by omega) h0)
    omega
  have hZ1 : ∀ i, Allowed b a (b ^ (M (i + 1) - 2 * M i) - 1) := fun i =>
    Or.inr ⟨_, Nat.sub_add_cancel (by have := hZ i; omega)⟩
  induction i with
  | zero =>
    set Z := b ^ (M (0 + 1) - 2 * M 0) with hZdef
    have hZ2 : 2 ≤ Z := hZ 0
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ Z)
    refine ⟨[1, Z - 1], 1 + a, by omega, le_rfl, ?_, by simp, by simp, ?_, ?_, ?_⟩
    · intro e he
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
      omega
    · rw [← hZb 0, ← hZdef, ← ha1, hz]
      simp; ring
    · have h1 : num (a :: [1, Z - 1] ++ [1 + a]) = 1 * Z * b ^ M 0 + 1 := by
        rw [← ha1, hz]; simp; ring
      rw [h1]
      exact sum (i := 0) (N := 1) (by simp)
    · intro e he
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact hZ1 0
      · exact Or.inl le_rfl
  | succ i ih =>
    obtain ⟨V, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    set Z := b ^ (M (i + 1 + 1) - 2 * M (i + 1)) with hZdef
    have hZ2 : 2 ≤ Z := hZ (i + 1)
    obtain ⟨f1, f2⟩ := fold_step (V := a :: V) (Z := Z) h1 hZ2 h4
    have e : a :: V ++ [c] ++ (Z - 1) :: 1 :: (c - 1) :: (a :: V).reverse =
        a :: (V ++ [c] ++ (Z - 1) :: 1 :: (c - 1) :: V.reverse) ++ [a] := by simp
    rw [e] at f1 f2
    refine ⟨V ++ [c] ++ (Z - 1) :: 1 :: (c - 1) :: V.reverse, a, by omega, by omega, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · rw [← e]
      refine h3.append (Pos.cons (by omega) (Pos.cons one_pos (Pos.cons (by omega) ?_)))
      exact Pos.reverse h3.left
    · rw [← e]
      simp only [List.length_append, List.length_cons, List.length_reverse, List.length_nil] at h4 ⊢
      omega
    · simp only [List.length_append, List.length_cons, List.length_reverse, List.length_nil]
      omega
    · rw [f1, h6]; exact hZb (i + 1)
    · rw [f2, h6]
      exact sum h7
    · rw [← e]
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h8 x hx
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact hZ1 (i + 1)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact h8 x (List.mem_append_left _ (List.mem_reverse.1 hx))

/-- All partial quotients of the sum are allowed. -/
theorem fold_letters {b : ℕ} (hb : 2 ≤ b) {M : ℕ → ℕ} (h0 : 2 ≤ M 0)
    (hM : ∀ i, 2 * M i + 2 ≤ M (i + 1)) {y : ℝ} (hy : Irrational y)
    (h : ∀ i, 0 ≤ y - ∑ k ∈ range (i + 1), 1 / (b : ℝ) ^ M k ∧
      y - ∑ k ∈ range (i + 1), 1 / (b : ℝ) ^ M k ≤ 2 / (b : ℝ) ^ M (i + 1)) :
    y ∈ Irr ∧ ∀ n, Allowed b (b ^ M 0 - 1) (cf y n) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have key : ∀ i, ∃ V : List ℕ, i ≤ V.length ∧ y ∈ cyl V ∧
      ∀ e ∈ V, Allowed b (b ^ M 0 - 1) e := by
    intro i
    obtain ⟨V, c, _, _, h3, h4, h5, h6, h7, h8⟩ := fold_words hb h0 hM i
    set U := (b ^ M 0 - 1) :: V ++ [c] with hU
    refine ⟨U, by simp [hU]; omega, mem_cyl_of_Icc h3 hy ?_, h8⟩
    obtain ⟨g1, g2⟩ := h (i + 1)
    rw [← h7] at g1 g2
    have hden : (den U : ℝ) = (b : ℝ) ^ M (i + 1) := by rw [h6]; push_cast; rfl
    have e0 : ev U 0 = num U / (b : ℝ) ^ M (i + 1) := by rw [ev_zero h3, hden]
    refine ⟨by rw [e0]; linarith, ?_⟩
    have e1 := ev_sub h3 le_rfl zero_le_one
    rw [(Nat.even_iff.2 h4).neg_one_pow, e0, hden] at e1
    have hq : (den' U : ℝ) ≤ (b : ℝ) ^ M (i + 1) := by
      rw [← hden]; exact_mod_cast den'_le_den h3
    set Q := (b : ℝ) ^ M (i + 1) with hQ
    have hQ0 : 0 < Q := by positivity
    have g3 : 2 / (b : ℝ) ^ M (i + 1 + 1) ≤
        1 * (1 - 0) / ((Q + den' U * 1) * (Q + den' U * 0)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), sub_zero, one_mul, one_mul, mul_zero,
        add_zero, mul_one]
      have g4 : (b : ℝ) ^ (2 + 2 * M (i + 1)) ≤ (b : ℝ) ^ M (i + 1 + 1) :=
        pow_le_pow_right₀ hb1.le (by have := hM (i + 1); omega)
      refine le_trans ?_ g4
      have g5 : (2 : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hb2 2
      rw [pow_add, two_mul (M (i + 1)), pow_add, ← hQ]
      calc 2 * ((Q + den' U) * Q) ≤ 2 * ((Q + Q) * Q) := by gcongr
        _ = 2 ^ 2 * (Q * Q) := by ring
        _ ≤ _ := by gcongr
    linarith
  refine ⟨(key 0).choose_spec.2.1.1, fun n => ?_⟩
  obtain ⟨V, h1, h2, h3⟩ := key (n + 1)
  refine h3 _ ?_
  rw [← h2.2]
  exact List.mem_map.2 ⟨n, List.mem_range.2 (by omega), rfl⟩

end QueffelecContinuedFractionNormal
