import Mathlib.Algebra.Order.Floor.Semiring
import Conjectures.IntersectingFamilyDegree.Shadow
import Conjectures.IntersectingFamilyDegree.Numeric

/-!
# The deficit of a family with many large degrees

Section 1 of the written proof. An intersecting family of `k`-sets with `k+2` degrees above
`(n-2 choose k-2)` has size within a factor `1 - O(1/n)` of the Erdős-Ko-Rado bound, uniformly for
`2k+2 ≤ n ≤ ck`.
-/

open Finset

namespace IntersectingFamilyDegree

/-- An intersecting family of `k`-sets in which every point of the `(k+2)`-set `T` has degree
larger than in a star centred at another point. -/
structure Counterexample {α : Type*} [DecidableEq α] [Fintype α] (F : Finset (Finset α))
    (T : Finset α) (k : ℕ) : Prop where
  sized : F ⊆ powersetCard k univ
  inter : (F : Set (Finset α)).Intersecting
  card_T : #T = k + 2
  large : ∀ i ∈ T, (Fintype.card α - 2).choose (k - 2) < degree F i

/-- The discrete tangent inequality for binomial coefficients. -/
lemma choose_tangent (y y₁ s : ℕ) :
    y₁.choose (s + 1) + y * y₁.choose s ≤ y.choose (s + 1) + y₁ * y₁.choose s := by
  have up : ∀ d a : ℕ, a.choose (s + 1) + d * a.choose s ≤ (a + d).choose (s + 1) := by
    intro d a
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Nat.choose_succ_succ', add_mul, one_mul]
      have := Nat.choose_le_choose s (Nat.le_add_right a d)
      omega
  have down : ∀ d a : ℕ, (a + d).choose (s + 1) ≤ a.choose (s + 1) + d * (a + d).choose s := by
    intro d a
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Nat.choose_succ_succ', add_mul, one_mul]
      have h1 : (a + d).choose s ≤ (a + d + 1).choose s := Nat.choose_le_choose s (Nat.le_succ _)
      have h2 := Nat.mul_le_mul_left d h1
      omega
  rcases le_total y₁ y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := up d y₁
    rw [add_mul]; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := down d y
    rw [add_mul]; omega

namespace Counterexample

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {T : Finset α} {k : ℕ}

lemma mem_card (h : Counterexample F T k) {K : Finset α} (hK : K ∈ F) : #K = k :=
  (mem_powersetCard.1 (h.sized hK)).2

lemma card_le (h : Counterexample F T k) (hn : 2 * k ≤ Fintype.card α) :
    #F ≤ (Fintype.card α - 1).choose (k - 1) := by
  have := ekr h.sized h.inter (by rwa [card_univ])
  rwa [card_univ] at this

/-- Display (2): averaging the Erdős-Ko-Rado theorem over deletions of `s` points outside `T`. -/
lemma sum_choose_le (h : Counterexample F T k) {s : ℕ} (hn : 2 * k + s ≤ Fintype.card α)
    (hs : 2 ≤ s) :
    ∑ K ∈ F, (Fintype.card α - 2 * k - 2 + #(T ∩ K)).choose s
      ≤ (Fintype.card α - k - 2).choose s * (Fintype.card α - s - 1).choose (k - 1) := by
  classical
  have hB : #(univ \ T) = Fintype.card α - k - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, h.card_T]; omega
  have e1 : ∀ K ∈ F, (Fintype.card α - 2 * k - 2 + #(T ∩ K)).choose s
      = #((powersetCard s (univ \ T)).filter (fun S => Disjoint S K)) := by
    intro K hK
    have : (powersetCard s (univ \ T)).filter (fun S => Disjoint S K)
        = powersetCard s ((univ \ T) \ K) := by
      ext S
      simp only [mem_filter, mem_powersetCard, subset_sdiff]
      tauto
    rw [this, card_powersetCard]
    congr 1
    have e2 := card_sdiff_add_card_inter (univ \ T) K
    have e3 : (univ \ T) ∩ K = K \ T := by ext a; simp [and_comm]
    have e4 := card_sdiff_add_card_inter K T
    rw [e3, hB] at e2
    rw [h.mem_card hK, inter_comm] at e4
    have := card_le_card (inter_subset_right : T ∩ K ⊆ K)
    rw [h.mem_card hK] at this
    omega
  rw [sum_congr rfl e1]
  simp_rw [card_filter]
  rw [sum_comm, ← hB, ← card_powersetCard, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun S hS => ?_
  rw [← card_filter]
  have hSc := (mem_powersetCard.1 hS).2
  have hW : #(univ \ S) = Fintype.card α - s := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hSc]
  have := ekr (W := univ \ S) (𝒜 := F.filter (fun K => Disjoint S K)) (k := k) ?_ ?_ (by omega)
  · rwa [hW] at this
  · intro K hK
    rw [mem_filter] at hK
    exact mem_powersetCard.2 ⟨subset_sdiff.2 ⟨subset_univ _, hK.2.symm⟩, h.mem_card hK.1⟩
  · exact h.inter.mono (by intro K hK; exact (mem_filter.1 hK).1)

/-- The sum of the intersections with `T`. -/
lemma sum_inter_ge (h : Counterexample F T k) :
    (k + 2) * (Fintype.card α - 2).choose (k - 2) ≤ ∑ K ∈ F, #(T ∩ K) := by
  rw [← sum_degree, ← h.card_T, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => (h.large i hi).le

end Counterexample

/-- The product estimate for the right side of (2). -/
lemma deletion_product {n k b y : ℕ} {e : ℝ} (he : 0 ≤ e) (hk : 1 ≤ k) (s : ℕ)
    (hs : s + k ≤ n) (hb : s ≤ b) (hy : s ≤ y)
    (hstep : ∀ i < s, ((n : ℝ) - k - i) * (b - i) ≤ (1 + e) * ((n - 1 - i) * (y - i))) :
    (b.choose s : ℝ) * (n - s - 1).choose (k - 1)
      ≤ (1 + e) ^ s * (y.choose s * (n - 1).choose (k - 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 := ih (by omega) (by omega) (by omega) (fun i hi => hstep i (by omega))
    have h2 := hstep s (by omega)
    have c1 : (b.choose (s + 1) : ℝ) * (s + 1) = b.choose s * (b - s) := by
      have := Nat.choose_succ_right_eq b s
      rw [← Nat.cast_sub (by omega)]; exact_mod_cast this
    have c2 : (y.choose (s + 1) : ℝ) * (s + 1) = y.choose s * (y - s) := by
      have := Nat.choose_succ_right_eq y s
      rw [← Nat.cast_sub (by omega)]; exact_mod_cast this
    have c3 : ((n - (s + 1) - 1).choose (k - 1) : ℝ) * (n - 1 - s)
        = (n - s - 1).choose (k - 1) * (n - k - s) := by
      have := Nat.choose_mul_succ_eq (n - (s + 1) - 1) (k - 1)
      rw [show n - (s + 1) - 1 + 1 = n - s - 1 by omega,
        show n - s - 1 - (k - 1) = n - k - s by omega] at this
      have e1 : ((n - s - 1 : ℕ) : ℝ) = n - 1 - s := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have e2 : ((n - k - s : ℕ) : ℝ) = n - k - s := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      rw [← e1, ← e2]; exact_mod_cast this
    have hn : (0 : ℝ) < n - 1 - s := by
      have : ((s + 1 + k : ℕ) : ℝ) ≤ n := by exact_mod_cast hs
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast at this
      -- `n ≥ s + 2`
      rcases Nat.lt_or_ge (s + 1) n with h' | h'
      · have : ((s + 1 : ℕ) : ℝ) < n := by exact_mod_cast h'
        push_cast at this; linarith
      · omega
    refine le_of_mul_le_mul_right ?_ (mul_pos (by positivity : (0 : ℝ) < s + 1) hn)
    have hbs : (0 : ℝ) ≤ b - s := by
      have : ((s + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hb
      push_cast at this; linarith
    have hys : (0 : ℝ) ≤ y - s := by
      have : ((s + 1 : ℕ) : ℝ) ≤ y := by exact_mod_cast hy
      push_cast at this; linarith
    calc (b.choose (s + 1) : ℝ) * (n - (s + 1) - 1).choose (k - 1) * ((s + 1) * (n - 1 - s))
        = (b.choose (s + 1) * (s + 1)) * ((n - (s + 1) - 1).choose (k - 1) * (n - 1 - s)) := by ring
      _ = (b.choose s * (n - s - 1).choose (k - 1)) * ((n - k - s) * (b - s)) := by
          rw [c1, c3]; ring
      _ ≤ (b.choose s * (n - s - 1).choose (k - 1)) * ((1 + e) * ((n - 1 - s) * (y - s))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ ((1 + e) ^ s * (y.choose s * (n - 1).choose (k - 1)))
            * ((1 + e) * ((n - 1 - s) * (y - s))) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 + e) ^ (s + 1) * ((y.choose s * (y - s)) * (n - 1).choose (k - 1)) * (n - 1 - s) := by
          ring
      _ = _ := by rw [← c2]; ring

/-- `(1+e)^s ≤ 1 + 2se` when `se ≤ 1`. -/
lemma one_add_pow_le {e : ℝ} (he : 0 ≤ e) (s : ℕ) (h : s * e ≤ 1) :
    (1 + e) ^ s ≤ 1 + 2 * (s * e) := by
  have h0 : 0 ≤ s * e := by positivity
  calc (1 + e) ^ s ≤ Real.exp e ^ s :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp e]) _
    _ = Real.exp (s * e) := by rw [Real.exp_nat_mul]
    _ ≤ 1 + 2 * (s * e) := by
        have := Real.abs_exp_sub_one_le (x := s * e) (by rwa [abs_of_nonneg h0])
        rw [abs_of_nonneg h0] at this
        linarith [(abs_le.1 this).2]

namespace Counterexample

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {T : Finset α} {k : ℕ}

set_option maxHeartbeats 600000 in
/-- The deficit bound for a fixed number `s` of deleted points. -/
lemma deficit_aux (h : Counterexample F T k) {s : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    (hn : 2 * k + s ≤ Fintype.card α) (hnl : 40 * s * (1 + s) + 100 ≤ Fintype.card α)
    (hx : 5 * ((Fintype.card α : ℝ) - 2 * k - 2 + (k + 2) * (k - 1) / (Fintype.card α - 1))
      ≤ 4 * (s * ((k + 2) * (k - 1) / (Fintype.card α - 1)))) :
    ((Fintype.card α - 1).choose (k - 1) - #F : ℝ) * Fintype.card α
      ≤ 20 * (s + 40 * s * (1 + s)) * (Fintype.card α - 1).choose (k - 1) := by
  obtain ⟨n, hnd⟩ : ∃ n, n = Fintype.card α := ⟨_, rfl⟩
  have hsum := h.sum_choose_le hn hs
  have hint := h.sum_inter_ge
  have hM := h.card_le (by omega)
  rw [← hnd] at hn hnl hx hsum hint hM ⊢
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : 2 * (k : ℝ) + s ≤ n := by exact_mod_cast hn
  have hnlR : 40 * (s : ℝ) * (1 + s) + 100 ≤ n := by exact_mod_cast hnl
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = (k + 2) * (k - 1) / (n - 1) := ⟨_, rfl⟩
  rw [← hxd] at hx
  have hx0 : 0 ≤ x := by rw [hxd]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hn1.le
  have hxn : x * (n - 1) = (k + 2) * (k - 1) := by rw [hxd]; field_simp
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = n - 2 * k - 2 + x := ⟨_, rfl⟩
  rw [← hY] at hx
  have hYn : (n - 1) * Y = (n - k) * (n - k - 3) := by rw [hY]; linear_combination hxn
  have hxle : x ≤ n := by
    rw [hxd, div_le_iff₀ hn1]; nlinarith
  have hYle : Y ≤ n := by
    have : (n - 1) * Y ≤ (n - 1) * n := by rw [hYn]; nlinarith
    exact le_of_mul_le_mul_left this hn1
  have hYge : (n : ℝ) / 5 ≤ Y := by
    have : (n - 1) * (n / 5 : ℝ) ≤ (n - 1) * Y := by rw [hYn]; nlinarith
    exact le_of_mul_le_mul_left this hn1
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℕ, x₁ = ⌈x⌉₊ := ⟨_, rfl⟩
  have hx₁l : x ≤ x₁ := by rw [hx₁]; exact Nat.le_ceil x
  have hx₁u : (x₁ : ℝ) ≤ x + 1 := by rw [hx₁]; exact (Nat.ceil_lt_add_one hx0).le
  obtain ⟨y, hy⟩ : ∃ y : ℕ, y = n - 2 * k - 2 + x₁ := ⟨_, rfl⟩
  have hyR : (y : ℝ) = n - 2 * k - 2 + x₁ := by
    have : y + 2 * k + 2 = n + x₁ := by omega
    have : (y : ℝ) + 2 * k + 2 = n + x₁ := by exact_mod_cast this
    linarith
  have hyl : Y ≤ y := by rw [hyR, hY]; linarith
  have hyu : (y : ℝ) ≤ Y + 1 := by rw [hyR, hY]; linarith
  have hs10 : (s : ℝ) ≤ n / 40 := by nlinarith
  -- the right side of (2)
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 20 * (1 + s) / n := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) < n := by linarith
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hen : e * n = 20 * (1 + s) := by rw [he]; field_simp
  have hysn : s ≤ y := by
    have : (s : ℝ) ≤ y := by linarith
    exact_mod_cast this
  have hstep : ∀ i < s, ((n : ℝ) - k - i) * ((n - k - 2 : ℕ) - i) ≤ (1 + e) * ((n - 1 - i) * (y - i)) := by
    intro i hi
    have hiR : (i : ℝ) ≤ s := by exact_mod_cast hi.le
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hb : ((n - k - 2 : ℕ) : ℝ) = n - k - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    rw [hb]
    have p1 : ((n : ℝ) - 1 - i) * (Y - i) ≤ (n - 1 - i) * (y - i) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have p2 : ((n : ℝ) - k - i) * (n - k - 2 - i) - (n - 1 - i) * (Y - i) ≤ (1 + s) * n := by
      have : ((n : ℝ) - k - i) * (n - k - 2 - i) - (n - 1 - i) * (Y - i)
          = (n - k) + i * (x - 1) := by
        rw [hY]
        linear_combination -hxn
      rw [this]
      have : (i : ℝ) * (x - 1) ≤ s * n := by
        calc (i : ℝ) * (x - 1) ≤ i * n := mul_le_mul_of_nonneg_left (by linarith) hi0
          _ ≤ s * n := mul_le_mul_of_nonneg_right hiR hn0.le
      linarith
    have p3 : (n / 2 : ℝ) * (n / 10) ≤ (n - 1 - i) * (Y - i) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have p4 : (1 + s) * n ≤ e * ((n - 1 - i) * (Y - i)) := by
      calc (1 + (s : ℝ)) * n = (e * n) * (n / 20) := by rw [hen]; ring
        _ = e * ((n / 2 : ℝ) * (n / 10)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left p3 he0
    have p5 := mul_le_mul_of_nonneg_left p1 (by linarith : 0 ≤ 1 + e)
    linarith
  have hprod := deletion_product he0 (by omega : 1 ≤ k) s (by omega) (by omega) hysn hstep
  have hse : (s : ℝ) * e ≤ 1 := by
    rw [he, mul_div_assoc', div_le_one hn0]; nlinarith
  have hpow := one_add_pow_le he0 s hse
  -- the left side of (2)
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have htan : #F * y.choose (s' + 1) + (∑ K ∈ F, (n - 2 * k - 2 + #(T ∩ K))) * y.choose s'
      ≤ ∑ K ∈ F, (n - 2 * k - 2 + #(T ∩ K)).choose (s' + 1) + #F * (y * y.choose s') := by
    rw [sum_mul, ← smul_eq_mul (#F), ← smul_eq_mul (#F), ← sum_const, ← sum_const,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun K _ => choose_tangent _ _ _
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = #F := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = (n - 1).choose (k - 1) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = y.choose (s' + 1) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = y.choose s' := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hSd]; exact_mod_cast Nat.choose_pos (by omega)
  have ha0 : 0 < a := by rw [ha]; exact_mod_cast Nat.choose_pos hysn
  have ha'0 : 0 < a' := by rw [ha']; exact_mod_cast Nat.choose_pos (by omega)
  have hMS : M ≤ S := by rw [hMd, hSd]; exact_mod_cast hM
  have hM0 : 0 ≤ M := by rw [hMd]; positivity
  have haa : a * (s' + 1) = a' * (y - s') := by
    have := Nat.choose_succ_right_eq y s'
    rw [ha, ha', ← Nat.cast_sub (by omega)]; exact_mod_cast this
  have hd0 : ((n - 2).choose (k - 2) : ℝ) * (n - 1) = S * (k - 1) := by
    have := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at this
    have e1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have e2 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hSd, ← e1, ← e2, mul_comm]; exact_mod_cast this
  have hSx : S * x ≤ ((∑ K ∈ F, #(T ∩ K) : ℕ) : ℝ) := by
    have : ((k : ℝ) + 2) * (n - 2).choose (k - 2) ≤ ((∑ K ∈ F, #(T ∩ K) : ℕ) : ℝ) := by
      exact_mod_cast hint
    refine le_trans (le_of_eq ?_) this
    refine mul_right_cancel₀ hn1.ne' ?_
    linear_combination S * hxn - ((k : ℝ) + 2) * hd0
  have hsumy : (((∑ K ∈ F, (n - 2 * k - 2 + #(T ∩ K)) : ℕ)) : ℝ)
      = M * (y - x₁) + ((∑ K ∈ F, #(T ∩ K) : ℕ) : ℝ) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, hMd, hy]; push_cast; ring
  have key : M * a + a' * (S * x - M * x₁) ≤ (1 + 2 * ((s' + 1 : ℕ) * e)) * (a * S) := by
    have t1 : (#F : ℝ) * y.choose (s' + 1)
        + ((∑ K ∈ F, (n - 2 * k - 2 + #(T ∩ K)) : ℕ) : ℝ) * y.choose s'
        ≤ ((∑ K ∈ F, (n - 2 * k - 2 + #(T ∩ K)).choose (s' + 1) : ℕ) : ℝ)
          + #F * (y * y.choose s') := by exact_mod_cast htan
    have t2 : ((∑ K ∈ F, (n - 2 * k - 2 + #(T ∩ K)).choose (s' + 1) : ℕ) : ℝ)
        ≤ (n - k - 2).choose (s' + 1) * (n - (s' + 1) - 1).choose (k - 1) := by
      exact_mod_cast hsum
    rw [hsumy, ← hMd, ← ha, ← ha'] at t1
    rw [← ha, ← hSd] at hprod
    have t3 : (1 + e) ^ (s' + 1) * (a * S) ≤ (1 + 2 * ((s' + 1 : ℕ) * e)) * (a * S) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    have t4 : a' * (S * x) ≤ a' * ((∑ K ∈ F, #(T ∩ K) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hSx ha'0.le
    linarith
  -- multiply by `y - s'` and use `a (s'+1) = a' (y-s')`
  push_cast at hs10 hsR hx hen hse key hnlR ⊢
  rw [← hMd, ← hSd]
  have hw0 : (0 : ℝ) < y - s' := by linarith
  have k1 : M * (y - s') + (s' + 1) * (S * x - M * x₁)
      ≤ (1 + 2 * ((s' + 1) * e)) * (S * (y - s')) := by
    refine le_of_mul_le_mul_left ?_ ha0
    calc a * (M * (y - s') + (s' + 1) * (S * x - M * x₁))
        = (M * a) * (y - s') + (a * (s' + 1)) * (S * x - M * x₁) := by ring
      _ = (M * a + a' * (S * x - M * x₁)) * (y - s') := by rw [haa]; ring
      _ ≤ ((1 + 2 * ((s' + 1) * e)) * (a * S)) * (y - s') :=
          mul_le_mul_of_nonneg_right key hw0.le
      _ = _ := by ring
  have k2 : (S - M) * x - S ≤ S * x - M * x₁ := by
    have := mul_le_mul_of_nonneg_left hx₁u hM0
    linarith
  have hSM : 0 ≤ S - M := by linarith
  have k3 : (S - M) * ((s' + 1) * x - (y - s')) ≤ S * ((s' + 1) + 2 * ((s' + 1) * e) * (y - s')) := by
    have := mul_le_mul_of_nonneg_left k2 (by linarith : (0 : ℝ) ≤ s' + 1)
    linarith
  have k4 : (y : ℝ) - s' ≤ Y := by linarith
  have k5 : (S - M) * (Y / 4) ≤ (S - M) * ((s' + 1) * x - (y - s')) :=
    mul_le_mul_of_nonneg_left (by linarith) hSM
  have k6 : 2 * ((s' + 1) * e) * (y - s') ≤ 40 * (s' + 1) * (1 + (s' + 1)) := by
    calc 2 * ((s' + 1) * e) * (y - s') ≤ 2 * ((s' + 1) * e) * n :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (s' + 1) * (e * n) := by ring
      _ = _ := by rw [hen]; ring
  have k7 : (S - M) * (n / 20) ≤ (S - M) * (Y / 4) := mul_le_mul_of_nonneg_left (by linarith) hSM
  have k8 := mul_le_mul_of_nonneg_left k6 hS0.le
  linarith

/-- **Section 1.** The deficit is `O(1/n)`, uniformly for `2k+2 ≤ n ≤ ck`. -/
theorem deficit (c : ℕ) : ∃ D : ℝ, 0 < D ∧ ∃ k₀ : ℕ, ∀ {α : Type} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {T : Finset α} {k : ℕ}, k₀ ≤ k → 2 * k + 2 ≤ Fintype.card α →
    Fintype.card α ≤ c * k → Counterexample F T k →
    ((Fintype.card α - 1).choose (k - 1) - #F : ℝ) * Fintype.card α
      ≤ D * (Fintype.card α - 1).choose (k - 1) := by
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * c ^ 2 + 2 := ⟨_, rfl⟩
  refine ⟨20 * (s + 40 * s * (1 + s)) + 20 * (2 + 40 * 2 * (1 + 2)), by positivity,
    40 * s * (1 + s) + 400, ?_⟩
  intro α _ _ F T k hk hn hnc h
  have hs2 : 2 ≤ s := by omega
  have hkR : (400 : ℝ) ≤ k := by exact_mod_cast (by omega : 400 ≤ k)
  have hnR : 2 * (k : ℝ) + 2 ≤ Fintype.card α := by exact_mod_cast hn
  have hncR : (Fintype.card α : ℝ) ≤ c * k := by exact_mod_cast hnc
  have hn1 : (0 : ℝ) < Fintype.card α - 1 := by linarith
  have hsq : (k : ℝ) ^ 2 ≤ (k + 2) * (k - 1) := by nlinarith
  have hC0 : (0 : ℝ) ≤ (Fintype.card α - 1).choose (k - 1) := Nat.cast_nonneg _
  by_cases hm : 10 * (Fintype.card α - 2 * k) ≤ k
  · have hm' : 10 * ((Fintype.card α : ℝ) - 2 * k) ≤ k := by
      have : ((Fintype.card α - 2 * k : ℕ) : ℝ) = Fintype.card α - 2 * k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast hm
    have hx : (k : ℝ) / 2.1 ≤ (k + 2) * (k - 1) / (Fintype.card α - 1) := by
      rw [div_le_div_iff₀ (by norm_num) hn1]; nlinarith
    have := h.deficit_aux (s := 2) le_rfl (by omega) hn (by nlinarith)
      (by
        generalize (k + 2 : ℝ) * (k - 1) / (Fintype.card α - 1) = X at hx ⊢
        norm_num at hx ⊢
        linarith)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hC0)
    push_cast
    have : (0 : ℝ) ≤ 20 * (s + 40 * s * (1 + s)) := by positivity
    linarith
  · have hc0 : (0 : ℝ) < c := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · omega
      · exact_mod_cast hc
    have hx : (k : ℝ) / c ≤ (k + 2) * (k - 1) / (Fintype.card α - 1) := by
      rw [div_le_div_iff₀ hc0 hn1]
      nlinarith
    have hYu : (Fintype.card α : ℝ) - 2 * k - 2 + (k + 2) * (k - 1) / (Fintype.card α - 1)
        ≤ Fintype.card α := by
      have : (k + 2 : ℝ) * (k - 1) / (Fintype.card α - 1) ≤ k := by
        rw [div_le_iff₀ hn1]; nlinarith
      linarith
    have hsx : (2 * c ^ 2 : ℝ) * (k / c) ≤ s * ((k + 2) * (k - 1) / (Fintype.card α - 1)) := by
      refine mul_le_mul ?_ hx (by positivity) (by positivity)
      rw [hs]; push_cast; linarith
    have e1 : (2 * c ^ 2 : ℝ) * (k / c) = 2 * (c * k) := by field_simp
    have hsk : 10 * s ≤ 40 * s * (1 + s) := by nlinarith
    have := h.deficit_aux (s := s) hs2 (by omega) (by omega) (by omega) (by linarith)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hC0)
    linarith

end Counterexample

end IntersectingFamilyDegree
