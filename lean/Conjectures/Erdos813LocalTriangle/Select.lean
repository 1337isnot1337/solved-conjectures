import Conjectures.Erdos813LocalTriangle.Scale

/-!
# The second selection at one scale

From the ordered edges of one scale we delete vertices of large degree and then make the remaining
sets expand. The cost is measured in the square sum.
-/

open Finset Classical

noncomputable section

namespace Erdos813LocalTriangle

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A : ℕ}

/-- Markov's inequality for the deletion of vertices of large degree. -/
theorem trim_le (G : SimpleGraph V) (R : V → Finset V) (D : ℕ) (d E : ℝ) (hd : d ≤ D + 1)
    (hE : ((∑ v, ∑ u ∈ R v, #(nb G u ∩ R v) : ℕ) : ℝ) ≤ E) :
    ((∑ v, #((R v).filter fun u => ¬ #(nb G u ∩ R v) ≤ D) : ℕ) : ℝ) * d ≤ E := by
  refine le_trans ?_ hE
  push_cast
  rw [sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun u hu => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _)
  have := not_le.1 (mem_filter.1 hu).2
  have h2 : (D : ℝ) + 1 ≤ #(nb G u ∩ R v) := by exact_mod_cast this
  exact hd.trans h2

theorem Good.select (h : Good G A) {X : V → Finset V} (hX : ∀ u, X u ⊆ nb G u) {p L : ℕ}
    (hL : ∀ u, ∀ z ∈ X u, LL G X u z ≤ L) {q g μ N : ℝ} (hq : 1 ≤ q) (hg : 1 ≤ g) (hμ : 1 ≤ μ)
    (hA : (A : ℝ) = q ^ 8) (hN : N = Fintype.card V) (hN0 : 0 < N)
    (hΛ : (L : ℝ) ≤ q ^ 7 * g ^ 49) (hT : (TT G X : ℝ) ≤ N * (q ^ 18 * g ^ 48)) :
    ∃ (Y : V → Finset V) (r D : ℕ), 1 ≤ D ∧ q ^ 2 * μ ^ 11 ≤ r ∧ (D : ℝ) ≤ q ^ 6 * g ^ 48 * μ ^ 9 ∧
      (∀ v, Y v ⊆ scaleRows G X p A q g μ v) ∧ (∀ v, Expands G r (Y v)) ∧
      (∀ v, ∀ z ∈ Y v, #(Y v ∩ nb G z) ≤ D) ∧
      ((∑ v, ∑ u ∈ scaleRows G X p A q g μ v \ Y v, tt X v u ^ 2 : ℕ) : ℝ) ≤
        N * (3400000 * (q ^ 18 * g ^ 34) / μ) := by
  set R := scaleRows G X p A q g μ with hRdef
  have hμ0 : 0 < μ := by linarith
  have hq0 : 0 < q := by linarith
  have hg0 : 0 < g := by linarith
  set θ := q ^ 4 * g ^ 12 / (64 * μ ^ 6) with hθ
  have hθ0 : 0 < θ := by positivity
  set d := q ^ 6 * g ^ 48 * μ ^ 9 with hd
  have hd1 : 1 ≤ d := by
    have : (1 : ℝ) * 1 * 1 ≤ d := by rw [hd]; gcongr <;> exact one_le_pow₀ ‹_›
    linarith
  set e := q ^ 2 * μ ^ 11 with he
  have he1 : 1 ≤ e := by
    have : (1 : ℝ) * 1 ≤ e := by rw [he]; gcongr <;> exact one_le_pow₀ ‹_›
    linarith
  set D := ⌊d⌋₊ with hD
  set r := ⌈e⌉₊ with hr
  have hr2 : (r : ℝ) ≤ e + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hE := h.scale_edges (p := p) hX hL hq hg hμ hA hN hN0 hΛ hT
  rw [← hRdef, ← hθ] at hE
  set E : ℕ := ∑ v, ∑ u ∈ R v, #(nb G u ∩ R v) with hEdef
  let Y₀ : V → Finset V := fun v => (R v).filter fun u => #(nb G u ∩ R v) ≤ D
  have hY : ∀ v, ∃ Y ⊆ Y₀ v, Expands G r Y ∧ #(Y₀ v \ Y) ≤ (r + 1) * A :=
    fun v => exists_expands G r A (Y₀ v) h.ind
  choose Y hYs hYe hYc using hY
  have hYR : ∀ v, Y v ⊆ R v := fun v => (hYs v).trans (filter_subset _ _)
  have htrim := trim_le G R D d E (Nat.lt_floor_add_one d).le le_rfl
  refine ⟨Y, r, D, Nat.le_floor (by exact_mod_cast hd1), Nat.le_ceil _,
    Nat.floor_le (by linarith), hYR, hYe, ?_, ?_⟩
  · intro v z hz
    refine le_trans (card_le_card ?_) (mem_filter.1 (hYs v hz)).2
    rw [inter_comm]
    exact inter_subset_inter_left (hYR v)
  set F : ℕ := ∑ v, #((R v).filter fun u => ¬ #(nb G u ∩ R v) ≤ D) with hF
  have hdel : ((∑ v, #(R v \ Y v) : ℕ) : ℝ) ≤ F + N * (3 * e * q ^ 8) := by
    have h1 : ∑ v, #(R v \ Y v) ≤ F + Fintype.card V * ((r + 1) * A) := by
      rw [hF, ← card_univ, ← smul_eq_mul (#univ), ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      refine le_trans (card_le_card fun u hu => ?_)
        ((card_union_le _ _).trans (Nat.add_le_add_left (hYc v) _))
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hu
      by_cases h3 : #(nb G u ∩ R v) ≤ D
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_filter.2 ⟨h1, h3⟩, h2⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨h1, h3⟩)
    calc ((∑ v, #(R v \ Y v) : ℕ) : ℝ) ≤ F + N * ((r + 1) * q ^ 8) := by
          rw [← hA, hN]; exact_mod_cast h1
      _ ≤ _ := by gcongr; linarith
  have hsum : ((∑ v, ∑ u ∈ R v \ Y v, tt X v u ^ 2 : ℕ) : ℝ) ≤
      ((∑ v, #(R v \ Y v) : ℕ) : ℝ) * (q ^ 4 * g ^ 12 / μ ^ 6) ^ 2 := by
    push_cast
    rw [sum_mul]
    refine sum_le_sum fun v _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun u hu => ?_
    have := (mem_filter.1 (mem_sdiff.1 hu).1).2.2.2.2
    gcongr
  have hτ : q ^ 4 * g ^ 12 / μ ^ 6 = 64 * θ := by rw [hθ]; field_simp
  have hpart1 : (F : ℝ) * (64 * θ) ^ 2 ≤ N * (3375104 * (q ^ 18 * g ^ 34) / μ) := by
    have h1 : (F : ℝ) * d * θ ^ 2 ≤ N * (824 * (q ^ 24 * g ^ 82 * μ ^ 8)) :=
      (mul_le_mul_of_nonneg_right htrim (by positivity)).trans hE
    refine le_of_mul_le_mul_right ?_ (lt_of_lt_of_le one_pos hd1)
    calc (F : ℝ) * (64 * θ) ^ 2 * d = 4096 * (F * d * θ ^ 2) := by ring
      _ ≤ 4096 * (N * (824 * (q ^ 24 * g ^ 82 * μ ^ 8))) := by gcongr
      _ = _ := by rw [hd]; field_simp; ring
  have hpart2 : N * (3 * e * q ^ 8) * (64 * θ) ^ 2 ≤ N * (3 * (q ^ 18 * g ^ 34) / μ) := by
    calc N * (3 * e * q ^ 8) * (64 * θ) ^ 2 = N * (3 * (q ^ 18 * g ^ 24) / μ) := by
          rw [← hτ, he]; field_simp
      _ ≤ _ := by gcongr; norm_num
  rw [hτ] at hsum
  calc _ ≤ _ := hsum
    _ ≤ (F + N * (3 * e * q ^ 8)) * (64 * θ) ^ 2 := by gcongr
    _ = F * (64 * θ) ^ 2 + N * (3 * e * q ^ 8) * (64 * θ) ^ 2 := by ring
    _ ≤ N * (3375104 * (q ^ 18 * g ^ 34) / μ) + N * (3 * (q ^ 18 * g ^ 34) / μ) :=
        add_le_add hpart1 hpart2
    _ = N * (3375107 * (q ^ 18 * g ^ 34) / μ) := by ring
    _ ≤ _ := by gcongr; norm_num

end Erdos813LocalTriangle
