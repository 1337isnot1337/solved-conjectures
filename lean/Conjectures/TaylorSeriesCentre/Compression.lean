import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The arrangement of lines used in Lemma 2

Finitely many integers `b d` and slopes `a d` such that, for all `c` with `η ≤ |c| ≤ B`, the
numbers `b d - c * a d` lie in few intervals `[m, m + 1)`.
-/

namespace TaylorSeriesCentre

open Finset

private lemma digit_sum_le {n Q : ℕ} (hQ : 1 ≤ Q) (i : Fin n) (d : Fin n → Fin Q) :
    ∑ l with l < i, ((d l : ℕ) : ℝ) * (Q : ℝ) ^ (l : ℕ) ≤ (Q : ℝ) ^ (i : ℕ) := by
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h1 : ∀ l : Fin n, ((d l : ℕ) : ℝ) ≤ Q - 1 := fun l => by
    have : ((d l : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast (d l).isLt
    linarith
  calc ∑ l with l < i, ((d l : ℕ) : ℝ) * (Q : ℝ) ^ (l : ℕ)
      ≤ ∑ l with l < i, ((Q : ℝ) - 1) * (Q : ℝ) ^ (l : ℕ) :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (h1 l) (by positivity)
    _ = ∑ k ∈ range i, ((Q : ℝ) - 1) * (Q : ℝ) ^ k := by
        refine sum_bij (fun l _ => (l : ℕ)) ?_ ?_ ?_ ?_
        · intro l hl; exact Finset.mem_range.2 (Finset.mem_filter.1 hl).2
        · intro l _ l' _ h; exact Fin.ext h
        · intro k hk
          have hk' := Finset.mem_range.1 hk
          exact ⟨⟨k, hk'.trans i.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'⟩, rfl⟩
        · intro l _; rfl
    _ = (Q : ℝ) ^ (i : ℕ) - 1 := by
        rw [← mul_sum, mul_comm, geom_sum_mul]
    _ ≤ _ := by linarith

private lemma card_floor_le {ι : Type*} [Fintype ι] (y : ι → ℝ) {κ : Type*} [Fintype κ]
    (h : ι → κ) (base : κ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ d, |y d - base (h d)| ≤ r) :
    ((Finset.univ.image fun d => ⌊y d⌋).card : ℝ) ≤ Fintype.card κ * (2 * r + 2) := by
  classical
  have hsub : (Finset.univ.image fun d => ⌊y d⌋) ⊆
      univ.biUnion fun k => Finset.Icc ⌊base k - r⌋ ⌊base k + r⌋ := by
    intro m hm
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hm
    have := abs_le.1 (hr d)
    exact Finset.mem_biUnion.2 ⟨h d, mem_univ _, Finset.mem_Icc.2
      ⟨Int.floor_le_floor (by linarith), Int.floor_le_floor (by linarith)⟩⟩
  have hc : ∀ k : κ, ((Finset.Icc ⌊base k - r⌋ ⌊base k + r⌋).card : ℝ) ≤ 2 * r + 2 := by
    intro k
    rw [Int.card_Icc]
    have h1 := Int.floor_le (base k + r)
    have h2 := Int.lt_floor_add_one (base k - r)
    have h3 : ⌊base k - r⌋ ≤ ⌊base k + r⌋ := Int.floor_le_floor (by linarith)
    have h4 : (((⌊base k + r⌋ + 1 - ⌊base k - r⌋).toNat : ℤ) : ℝ) =
        ⌊base k + r⌋ + 1 - ⌊base k - r⌋ := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [Int.cast_natCast] at h4
    rw [h4]; linarith
  calc ((Finset.univ.image fun d => ⌊y d⌋).card : ℝ)
      ≤ ((univ.biUnion fun k => Finset.Icc ⌊base k - r⌋ ⌊base k + r⌋).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ k, ((Finset.Icc ⌊base k - r⌋ ⌊base k + r⌋).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _k : κ, (2 * r + 2) := sum_le_sum fun k _ => hc k
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

private lemma exists_net {η B δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ (n : ℕ) (γ : Fin n → ℝ), (∀ i, η ≤ |γ i|) ∧
      ∀ c : ℝ, η ≤ |c| → |c| ≤ B → ∃ i, |1 - c / γ i| ≤ δ := by
  have hK : IsCompact {c : ℝ | η ≤ |c| ∧ |c| ≤ B} := by
    refine (isCompact_Icc (a := -B) (b := B)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)
    · intro c hc; exact abs_le.1 hc.2
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun c => Metric.ball c (δ * η))
    fun c _ => Metric.ball_mem_nhds _ (by positivity)
  refine ⟨t.card, fun i => t.equivFin.symm i, fun i => (htK _ (t.equivFin.symm i).2).1, ?_⟩
  intro c h1 h2
  obtain ⟨g, hg, hcg⟩ := Set.mem_iUnion₂.1 (ht ⟨h1, h2⟩)
  refine ⟨t.equivFin ⟨g, hg⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  have hg1 : η ≤ |g| := (htK _ hg).1
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg1; linarith
  have : 1 - c / g = (g - c) / g := by field_simp
  rw [this, abs_div, div_le_iff₀ (by linarith), abs_sub_comm]
  have := Metric.mem_ball.1 hcg
  rw [Real.dist_eq] at this
  nlinarith

/-- **Compression.** The combinatorial part of the proof of Lemma 2. -/
theorem compression {η B δ : ℝ} (hη : 0 < η) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ (n Q : ℕ) (_ : 0 < Q) (b : (Fin n → Fin Q) → ℤ) (a : (Fin n → Fin Q) → ℝ),
      Function.Injective b ∧ ∀ c : ℝ, η ≤ |c| → |c| ≤ B →
        ((Finset.univ.image fun d => ⌊(b d : ℝ) - c * a d⌋).card : ℝ) ≤ 6 * δ * (Q : ℝ) ^ n := by
  obtain ⟨n, γ, hγ, hnet⟩ := exists_net (B := B) hη hδ
  set C₀ : ℝ := 1 + B / η with hC₀
  have hC₀1 : 1 ≤ C₀ := by have : 0 ≤ B / η := by positivity
                           linarith
  obtain ⟨Q, hQ⟩ := exists_nat_ge (C₀ / δ)
  have hQδ : C₀ ≤ δ * Q := by rw [div_le_iff₀ hδ] at hQ; linarith
  have hQpos : (0 : ℝ) < Q := by
    by_contra h
    nlinarith
  have hQ0 : 0 < Q := by exact_mod_cast hQpos
  refine ⟨n, Q, hQ0, fun d => ((finFunctionFinEquiv d : ℕ) : ℤ),
    fun d => ∑ l, ((d l : ℕ) : ℝ) * (Q : ℝ) ^ (l : ℕ) / γ l, ?_, ?_⟩
  · intro d d' h
    exact finFunctionFinEquiv.injective (Fin.ext (Int.ofNat.inj h))
  intro c hc1 hc2
  obtain ⟨i, hi⟩ := hnet c hc1 hc2
  set u : (Fin n → Fin Q) → Fin n → ℝ :=
    fun d l => ((d l : ℕ) : ℝ) * (Q : ℝ) ^ (l : ℕ) * (1 - c / γ l) with hu
  have hy : ∀ d : Fin n → Fin Q, (((finFunctionFinEquiv d : ℕ) : ℤ) : ℝ) -
      c * ∑ l, ((d l : ℕ) : ℝ) * (Q : ℝ) ^ (l : ℕ) / γ l = ∑ l, u d l := by
    intro d
    rw [finFunctionFinEquiv_apply, mul_sum]
    push_cast
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by simp only [hu]; ring
  simp only [hy]
  have hco : ∀ l, |1 - c / γ l| ≤ C₀ := by
    intro l
    have h1 : |c / γ l| ≤ B / η := by
      rw [abs_div]; exact div_le_div₀ hB hc2 hη (hγ l)
    calc |1 - c / γ l| ≤ |(1 : ℝ)| + |c / γ l| := abs_sub _ _
      _ ≤ C₀ := by rw [abs_one]; linarith
  have hone : ∀ (d : Fin n → Fin Q), |∑ l, u d l - ∑ l with i < l, u d l| ≤
      2 * δ * (Q : ℝ) ^ ((i : ℕ) + 1) := by
    intro d
    have hsplit : ∑ l, u d l - ∑ l with i < l, u d l = u d i + ∑ l with l < i, u d l := by
      rw [← sum_filter_add_sum_filter_not univ (fun l => i < l) (u d), add_sub_cancel_left]
      have : (univ.filter fun l => ¬ i < l) = insert i (univ.filter fun l => l < i) := by
        ext l; simp [le_iff_eq_or_lt]
      rw [this, sum_insert (by simp)]
    rw [hsplit]
    have h1 : |u d i| ≤ δ * (Q : ℝ) ^ ((i : ℕ) + 1) := by
      have h0 : ((d i : ℕ) : ℝ) ≤ Q := by exact_mod_cast (d i).isLt.le
      simp only [hu]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((d i : ℕ) : ℝ) * (Q : ℝ) ^ (i : ℕ) * |1 - c / γ i|
          ≤ (Q : ℝ) * (Q : ℝ) ^ (i : ℕ) * δ := by gcongr
        _ = _ := by ring
    have h2 : |∑ l with l < i, u d l| ≤ C₀ * (Q : ℝ) ^ (i : ℕ) := by
      calc |∑ l with l < i, u d l| ≤ ∑ l with l < i, |u d l| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ l with l < i, C₀ * (((d l : ℕ) : ℝ) * (Q : ℝ) ^ (l : ℕ)) := by
            refine sum_le_sum fun l _ => ?_
            simp only [hu]
            rw [abs_mul, abs_of_nonneg (by positivity), mul_comm]
            exact mul_le_mul_of_nonneg_right (hco l) (by positivity)
        _ ≤ _ := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (digit_sum_le hQ0 i d) (by linarith)
    have h3 : C₀ * (Q : ℝ) ^ (i : ℕ) ≤ δ * (Q : ℝ) ^ ((i : ℕ) + 1) := by
      rw [pow_succ']
      have : (0 : ℝ) ≤ (Q : ℝ) ^ (i : ℕ) := by positivity
      nlinarith
    calc |u d i + ∑ l with l < i, u d l| ≤ |u d i| + |∑ l with l < i, u d l| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hcount := card_floor_le (fun d => ∑ l, u d l)
    (κ := {l // i < l} → Fin Q) (fun d l => d l)
    (fun k => ∑ l : {l // i < l}, ((k l : ℕ) : ℝ) * (Q : ℝ) ^ (l.1 : ℕ) * (1 - c / γ l))
    (r := 2 * δ * (Q : ℝ) ^ ((i : ℕ) + 1)) (by positivity) (by
      intro d
      have : ∑ l with i < l, u d l =
          ∑ l : {l // i < l}, ((d l : ℕ) : ℝ) * (Q : ℝ) ^ (l.1 : ℕ) * (1 - c / γ l) :=
        sum_subtype _ (by simp) _
      rw [← this]; exact hone d)
  refine hcount.trans ?_
  have hcard : Fintype.card ({l // i < l} → Fin Q) = Q ^ (n - 1 - i) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype, show (univ.filter fun l => i < l) = Finset.Ioi i by ext; simp,
      Fin.card_Ioi]
  rw [hcard]
  push_cast
  have hi' := i.isLt
  have e1 : (Q : ℝ) ^ (n - 1 - (i : ℕ)) * (Q : ℝ) ^ ((i : ℕ) + 1) = (Q : ℝ) ^ n := by
    rw [← pow_add]; congr 1; omega
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ0
  have e2 : (Q : ℝ) ^ (n - 1 - (i : ℕ)) ≤ δ * (Q : ℝ) ^ n := by
    calc (Q : ℝ) ^ (n - 1 - (i : ℕ)) ≤ (Q : ℝ) ^ (n - 1) :=
          pow_le_pow_right₀ hQ1 (by omega)
      _ ≤ (δ * Q) * (Q : ℝ) ^ (n - 1) := by
          have : (0 : ℝ) ≤ (Q : ℝ) ^ (n - 1) := by positivity
          nlinarith
      _ = δ * (Q : ℝ) ^ n := by
          rw [mul_assoc, ← pow_succ']; congr 2; omega
  nlinarith

end TaylorSeriesCentre
