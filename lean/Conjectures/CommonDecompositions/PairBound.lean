import Conjectures.CommonDecompositions.Dense
import Mathlib.Data.Sym.Card

/-!
# The pair bound (Section 4)

For large `n`, any two graphs with the same number of edges have a common decomposition into at
most `⌊(2n - 1) / 3⌋` parts.
-/

namespace CommonDecompositions

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

set_option linter.unusedSectionVars false

/-! ### A random vertex bijection -/

/-- Some permutation maps one edge to another. -/
lemma exists_perm_edge {a b : Sym2 V} (ha : ¬ a.IsDiag) (hb : ¬ b.IsDiag) :
    ∃ σ : Equiv.Perm V, Sym2.map σ a = b := by
  induction a with
  | _ x y =>
    induction b with
    | _ u w =>
      rw [Sym2.mk_isDiag_iff] at ha hb
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : Bool => bif i then x else y)
        (fun i : Bool => bif i then u else w)
        (by rintro (_ | _) (_ | _) h <;> simp_all [eq_comm])
        (by rintro (_ | _) (_ | _) h <;> simp_all [eq_comm])
      have h1 := hσ true
      have h2 := hσ false
      simp only [Bool.cond_true, Bool.cond_false] at h1 h2
      exact ⟨σ, by rw [Sym2.map_mk, h1, h2]⟩

/-- Some vertex bijection overlays at least the expected number of edges. -/
lemma exists_overlap {A B : Finset (Sym2 V)} (hA : Loopless A) (hB : Loopless B)
    (h : A.card = B.card) :
    ∃ σ : Equiv.Perm V,
      A.card * A.card ≤ (Fintype.card V).choose 2 * (A.image (Sym2.map σ) ∩ B).card := by
  classical
  rcases A.eq_empty_or_nonempty with h0 | ⟨a₀, ha₀⟩
  · exact ⟨Equiv.refl V, by simp [h0]⟩
  set N := (Fintype.card V).choose 2 with hN
  set E : Finset (Sym2 V) := univ.filter fun e => ¬ e.IsDiag with hE
  have hEc : E.card = N := by
    rw [hE, hN, ← Sym2.card_subtype_not_diag, Fintype.card_subtype]
  set cnt : Sym2 V → Sym2 V → ℕ := fun a b =>
    (univ.filter fun σ : Equiv.Perm V => Sym2.map σ a = b).card with hcnt
  set c := cnt a₀ a₀ with hc
  have hconst : ∀ a b, ¬ a.IsDiag → ¬ b.IsDiag → cnt a b = c := by
    intro a b ha hb
    obtain ⟨τ, hτ⟩ := exists_perm_edge (hA a₀ ha₀) ha
    obtain ⟨ρ, hρ⟩ := exists_perm_edge hb (hA a₀ ha₀)
    have hcomp : ∀ (σ : Equiv.Perm V) (z : Sym2 V),
        Sym2.map ((τ.trans σ).trans ρ) z = Sym2.map ρ (Sym2.map σ (Sym2.map τ z)) := by
      intro σ z
      rw [Sym2.map_map, Sym2.map_map]
      rfl
    refine card_bij' (fun σ _ => (τ.trans σ).trans ρ)
      (fun σ _ => (τ.symm.trans σ).trans ρ.symm) (fun σ hσ => ?_) (fun σ hσ => ?_)
      (fun σ _ => by ext; simp) (fun σ _ => by ext; simp)
    · rw [mem_filter] at hσ ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [hcomp, hτ, hσ.2, hρ]
    · rw [mem_filter] at hσ ⊢
      refine ⟨mem_univ _, ?_⟩
      have h1 : Sym2.map τ.symm a = a₀ := by
        rw [← hτ, Sym2.map_map]
        simp
      have h2 : Sym2.map ρ.symm a₀ = b := by
        rw [← hρ, Sym2.map_map]
        simp
      have : Sym2.map ((τ.symm.trans σ).trans ρ.symm) a =
          Sym2.map ρ.symm (Sym2.map σ (Sym2.map τ.symm a)) := by
        rw [Sym2.map_map, Sym2.map_map]
        rfl
      rw [this, h1, hσ.2, h2]
  have htot : N * c = Fintype.card (Equiv.Perm V) := by
    have h1 : ∑ b ∈ E, cnt a₀ b = Fintype.card (Equiv.Perm V) := by
      rw [← card_univ]
      refine (card_eq_sum_card_fiberwise fun σ _ => ?_).symm
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [Sym2.isDiag_map σ.injective]
      exact hA a₀ ha₀
    rw [← h1, sum_congr rfl fun b hb => hconst a₀ b (hA a₀ ha₀) (mem_filter.1 hb).2,
      sum_const, hEc, smul_eq_mul]
  set f : Equiv.Perm V → ℕ := fun σ => (A.image (Sym2.map σ) ∩ B).card with hf
  have hsum : ∑ σ, f σ = A.card * A.card * c := by
    have h1 : ∀ σ : Equiv.Perm V, f σ = ∑ a ∈ A, ∑ b ∈ B, if Sym2.map σ a = b then 1 else 0 := by
      intro σ
      have h2 : f σ = (A.filter fun a => Sym2.map σ a ∈ B).card := by
        have : A.image (Sym2.map σ) ∩ B = (A.filter fun a => Sym2.map σ a ∈ B).image
            (Sym2.map σ) := by
          rw [← filter_mem_eq_inter, filter_image]
        simp only [hf, this, card_image_of_injective _ (Sym2.map.injective σ.injective)]
      rw [h2, card_filter]
      exact sum_congr rfl fun a _ => by rw [sum_ite_eq]
    simp_rw [h1]
    rw [sum_comm]
    have h3 : ∀ a ∈ A, ∑ σ : Equiv.Perm V, ∑ b ∈ B, (if Sym2.map σ a = b then 1 else 0)
        = B.card * c := by
      intro a ha
      rw [sum_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun b hb => ?_
      rw [← card_filter]
      exact hconst a b (hA a ha) (hB b hb)
    rw [sum_congr rfl h3, sum_const, smul_eq_mul, ← h, mul_assoc]
  by_contra hcon
  push Not at hcon
  have h1 : ∑ σ, N * f σ < ∑ _σ : Equiv.Perm V, A.card * A.card :=
    sum_lt_sum_of_nonempty univ_nonempty fun σ _ => hcon σ
  rw [← mul_sum, hsum, sum_const, card_univ, smul_eq_mul, ← htot] at h1
  exact lt_irrefl _ (h1.trans_eq (by ring))

/-! ### The pair bound -/

/-- `⌊(2n - 1) / 3⌋`. -/
lemma two_thirds (n : ℕ) : 2 * n ≤ 3 * T n + 3 ∧ 3 * T n + 1 ≤ 2 * n + 1 := by
  unfold T
  omega

/-- Section 4 for `m ≤ 4n`. -/
lemma matched_sparse [Nonempty V] {A B : Finset (Sym2 V)} (hA : Loopless A) (hB : Loopless B)
    {m : ℕ} (hAm : A.card = m) (hBm : B.card = m) (hm : m ≤ 4 * Fintype.card V)
    (hn : 10000 ≤ Fintype.card V) {r : ℕ} (hr : r = (Fintype.card V).sqrt.sqrt)
    (hbig : 1000 * (100 * (r + 1) ^ 3 + 3) + 1000 * (r + 1) ^ 2 ≤ Fintype.card V) :
    Matched A B (T (Fintype.card V)) := by
  obtain ⟨X, Y, hXY, D, M, k, hM, hDM, hMm, -, ⟨v, hv⟩, h1, h2, hdeg⟩ :=
    sparse_bound hA hB hAm hBm hm hr
  set n := Fintype.card V with hn'
  have hXm : X.card = m := by rcases hXY with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have hYm : Y.card = m := by rcases hXY with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hXl : Loopless X := by rcases hXY with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have hYl : Loopless Y := by rcases hXY with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have goal : Matched X Y (T n) → Matched A B (T n) := by
    intro h
    rcases hXY with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rwa [hx, hy] at h
    · rw [hx, hy] at h
      exact h.symm
  rcases le_or_gt k (T n) with hk | hk
  · exact hM.mono hk
  have hT := two_thirds n
  have hdX : deg X v ≤ m := hXm ▸ card_filter_le _ _
  have hdn : deg X v ≤ n - 1 := deg_le_pred hXl v
  set E := 100 * (r + 1) ^ 3 with hE
  set K := (r + 1) ^ 2 with hK
  -- the three consequences of `k > T`
  have hnr : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hEr : 1000 * ((E : ℝ) + 3) + 1000 * K ≤ n := by exact_mod_cast hbig
  have hKr : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hEr0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hkr : 2 * (n : ℝ) ≤ 3 * k := by exact_mod_cast (show 2 * n ≤ 3 * k by omega)
  have hx : 665 / 1000 * (n : ℝ) ≤ k - (E + 2) := by linarith
  have e2 : ((k : ℝ) - (E + 2)) * (2 * m + n) ≤ 2 * n * min (m : ℝ) n := by
    have : (k : ℝ) * (2 * m + n) ≤ 2 * n * min (m : ℝ) n + (E + 2) * (2 * m + n) := by
      exact_mod_cast h2
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmn : (m : ℝ) ≤ 104 / 100 * n := by
    by_contra hcon
    have h3 := mul_le_mul_of_nonneg_right hx (show (0 : ℝ) ≤ 2 * m + n by positivity)
    have h4 := mul_le_mul_of_nonneg_left (min_le_right (m : ℝ) n)
      (show (0 : ℝ) ≤ 2 * n by positivity)
    have h5 : (n : ℝ) * (665 / 1000 * (2 * m + n) - 2 * n) ≤ 0 := by linarith
    have h6 : 0 < 665 / 1000 * (2 * (m : ℝ) + n) - 2 * n := by linarith
    have h7 : (0 : ℝ) < n := by linarith
    exact absurd (mul_pos h7 h6) (not_lt.2 h5)
  have e1 : ((k : ℝ) - E) * (2 * M + n) ≤ 2 * n * D := by
    have : (k : ℝ) * (2 * M + n) ≤ 2 * n * D + E * (2 * M + n) := by exact_mod_cast h1
    linarith
  have hD : 665 / 1000 * (2 * (M : ℝ) + n) ≤ 2 * D := by
    have h3 := mul_le_mul_of_nonneg_right (show 665 / 1000 * (n : ℝ) ≤ k - E by linarith)
      (show (0 : ℝ) ≤ 2 * M + n by positivity)
    have h4 : (n : ℝ) * (665 / 1000 * (2 * M + n)) ≤ n * (2 * D) := by linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  have hDMr : (D : ℝ) ≤ M := by exact_mod_cast hDM
  have hMr : 99 / 100 * (n : ℝ) ≤ M := by linarith
  have hDr : 99 / 100 * (n : ℝ) ≤ D := by
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  have hvr : (D : ℝ) ≤ deg X v := by exact_mod_cast hv
  -- restart from the vertex `v`
  refine goal (matched_star hXl hYl (hXm.trans hYm.symm) v (Δ := m - M + K) (T := T n) hdeg
    hT.1 ?_)
  have h3 : ((2 * (X.card - deg X v) + 2 * (m - M + K) + 2 : ℕ) : ℝ) ≤ (T n + 1 : ℕ) := by
    have h4 : (2 * n : ℝ) ≤ 3 * T n + 3 := by exact_mod_cast hT.1
    rw [hXm]
    push_cast [Nat.cast_sub hdX, Nat.cast_sub hMm]
    linarith
  exact_mod_cast h3

/-- For large `n` the parts needed by two graphs number at most `⌊(2n - 1) / 3⌋`. -/
theorem matched_pair : ∃ N : ℕ, ∀ (V : Type*) [DecidableEq V] [Fintype V], N ≤ Fintype.card V →
    ∀ A B : Finset (Sym2 V), Loopless A → Loopless B → A.card = B.card →
      Matched A B (T (Fintype.card V)) := by
  refine ⟨1000000 ^ 4, fun V _ _ hN A B hA hB hAB => ?_⟩
  set n := Fintype.card V with hn
  set r := n.sqrt.sqrt with hr
  have hn4 : 10 ^ 9 ≤ n := le_trans (by norm_num) hN
  have hr0 : 1000000 ≤ r := by
    rw [hr, Nat.le_sqrt, Nat.le_sqrt]
    exact le_trans (by ring_nf; exact le_rfl) hN
  have hr4 : r ^ 4 ≤ n := by
    have h1 : r * r ≤ n.sqrt := Nat.sqrt_le _
    have h2 : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le _
    calc r ^ 4 = (r * r) * (r * r) := by ring
      _ ≤ n.sqrt * n.sqrt := Nat.mul_le_mul h1 h1
      _ ≤ n := h2
  have hbig : 1000 * (100 * (r + 1) ^ 3 + 3) + 1000 * (r + 1) ^ 2 ≤ n := by
    have h1 : (r + 1) ^ 3 ≤ 8 * r ^ 3 := by
      calc (r + 1) ^ 3 ≤ (2 * r) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 8 * r ^ 3 := by ring
    have h2 : (r + 1) ^ 2 ≤ (r + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h4 : 1000000 * r ^ 3 ≤ r ^ 4 := by
      rw [pow_succ r 3, mul_comm (r ^ 3)]
      exact Nat.mul_le_mul_right _ hr0
    omega
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  -- induction on the number of edges above `4n`
  set N2 := n.choose 2 with hN2
  have hN2r : (N2 : ℝ) ≤ n * n / 2 := by
    have h1 := Nat.choose_le_pow_div (α := ℝ) 2 n
    rw [← hN2, sq] at h1
    simpa using h1
  set E := 100 * (r + 1) ^ 3 with hE
  have claim : ∀ x : ℕ, ∀ A B : Finset (Sym2 V), Loopless A → Loopless B → A.card = x →
      B.card = x → 4 * n ≤ x → ∃ k : ℕ, Matched A B k ∧
        (k : ℝ) ≤ 2 * n / 9 + E + 2 + if x = 4 * n then 0 else
          (N2 : ℝ) / (4 * n) - N2 / x + 1 := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpot : ∀ x : ℕ, 4 * n ≤ x → (N2 : ℝ) / x ≤ N2 / (4 * n) := by
      intro x hx
      have : (4 * n : ℝ) ≤ x := by exact_mod_cast hx
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) this
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro A B hA hB hAx hBx hx
      rcases eq_or_lt_of_le hx with hx4 | hx4
      · obtain ⟨-, -, -, D, M, k, hM, -, -, -, -, -, h2, -⟩ :=
          sparse_bound hA hB hAx hBx (by omega) hr
        rw [← hn, ← hx4, min_eq_right (by omega)] at h2
        refine ⟨k, hM, ?_⟩
        rw [ite_eq_left hx4.symm, add_zero]
        have h3 : (k : ℝ) * (2 * (4 * n) + n) ≤ 2 * n * n + (E + 2) * (2 * (4 * n) + n) := by
          exact_mod_cast h2
        have h4 : ((k : ℝ) - (E + 2)) * (9 * n) ≤ (2 * n / 9) * (9 * n) := by
          linarith
        have := le_of_mul_le_mul_right h4 (by positivity)
        linarith
      obtain ⟨σ, hσ⟩ := exists_overlap hA hB (hAx.trans hBx.symm)
      rw [hAx, ← hn, ← hN2] at hσ
      set C := A.image (Sym2.map σ) ∩ B with hC
      set h := min C.card (x - 4 * n) with hh
      have hC0 : 0 < C.card := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [h0, mul_zero, Nat.le_zero, mul_eq_zero] at hσ
        omega
      obtain ⟨Q, hQC, hQc⟩ := exists_subset_card_eq (min_le_left C.card (x - 4 * n))
      rw [← hh] at hQc
      set P := A.filter fun e => Sym2.map σ e ∈ Q with hP
      have hPQ : P.image (Sym2.map σ) = Q := by
        ext z
        rw [mem_image]
        constructor
        · rintro ⟨e, he, rfl⟩
          exact (mem_filter.1 he).2
        · intro hz
          obtain ⟨e, he, rfl⟩ := mem_image.1 (mem_inter.1 (hQC hz)).1
          exact ⟨e, mem_filter.2 ⟨he, hz⟩, rfl⟩
      have hPA : P ⊆ A := filter_subset _ _
      have hQB : Q ⊆ B := hQC.trans inter_subset_right
      have hPc : P.card = h := by
        rw [← hQc, ← hPQ, card_image_of_injective _ (Sym2.map.injective σ.injective)]
      have hh0 : 0 < h := lt_min hC0 (by omega)
      have hhx : h ≤ x - 4 * n := min_le_right _ _
      obtain ⟨k, hk, hkb⟩ := ih (x - h) (by omega) (A \ P) (B \ Q) (hA.mono sdiff_subset)
        (hB.mono sdiff_subset) (by rw [card_sdiff_of_subset hPA, hAx, hPc])
        (by rw [card_sdiff_of_subset hQB, hBx, hQc]) (by omega)
      refine ⟨1 + k, ?_, ?_⟩
      · have := (Matched.single (P := P) (Q := Q) ⟨σ, hPQ⟩).add hk
          (show Disjoint P (A \ P) from disjoint_sdiff)
          (show Disjoint Q (B \ Q) from disjoint_sdiff)
        rwa [union_sdiff_of_subset hPA, union_sdiff_of_subset hQB] at this
      rw [ite_eq_right hx4.ne']
      have hxr : (0 : ℝ) < x := by
        exact_mod_cast (show 0 < x by omega)
      have hN0 : (0 : ℝ) ≤ N2 := Nat.cast_nonneg _
      push_cast
      by_cases hlast : x - h = 4 * n
      · rw [ite_eq_left hlast] at hkb
        have := hpot x hx
        linarith
      rw [ite_eq_right hlast] at hkb
      have hhC : h = C.card := by
        rw [hh]
        refine min_eq_left (le_of_lt (not_le.1 fun hle => hlast ?_))
        rw [hh, min_eq_right hle]
        omega
      have hyr : (0 : ℝ) < ((x - h : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < x - h by omega)
      have key : (N2 : ℝ) / x + 1 ≤ N2 / ((x - h : ℕ) : ℝ) := by
        have h1 : (x : ℝ) * x ≤ N2 * h := by
          rw [hhC]
          exact_mod_cast hσ
        have h2 : ((x - h : ℕ) : ℝ) = x - h := by rw [Nat.cast_sub (by omega)]
        rw [le_div_iff₀ hyr, h2, div_add_one hxr.ne', div_mul_eq_mul_div, div_le_iff₀ hxr]
        have h3 : (0 : ℝ) ≤ x * h := by positivity
        linarith
      linarith
  rcases le_or_gt A.card (4 * n) with hm | hm
  · exact matched_sparse hA hB rfl hAB.symm (hn ▸ hm) (by omega) hr (hn ▸ hbig)
  obtain ⟨k, hk, hkb⟩ := claim A.card A B hA hB rfl hAB.symm hm.le
  rw [ite_eq_right hm.ne'] at hkb
  refine hk.mono ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (N2 : ℝ) / (4 * n) ≤ n / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : (0 : ℝ) ≤ N2 / A.card := by positivity
  have h3 : 1000 * ((E : ℝ) + 3) ≤ n := by
    exact_mod_cast (le_trans (Nat.le_add_right _ _) hbig)
  have h4 : (2 * n : ℝ) ≤ 3 * T n + 3 := by exact_mod_cast (two_thirds n).1
  have h5 : (10 ^ 9 : ℝ) ≤ n := by exact_mod_cast hn4
  have : (k : ℝ) ≤ T n := by linarith
  exact_mod_cast this

end CommonDecompositions
