import Conjectures.ErdosPurdyIsoscelesTriangles.Index

/-!
# Concentration of near-extremal sets on circles and a line

The parameters depend only on the dimension, and `ordCnt` is six times the number of triples.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `x` lies on the circle of radius `ρ` about `o` in the plane `o + P`. -/
def OnCirc (o : E) (P : Submodule ℝ E) (ρ : ℝ) (x : E) : Prop := x - o ∈ P ∧ ‖x - o‖ = ρ

/-- The points of `S` on the circle of radius `ρ` about `o` in the plane `o + P`. -/
noncomputable def circ (S : Finset E) (o : E) (P : Submodule ℝ E) (ρ : ℝ) : Finset E :=
  {x ∈ S | OnCirc o P ρ x}

/-- The points of `S` on the line `o + W`. -/
noncomputable def lin (S : Finset E) (o : E) (W : Submodule ℝ E) : Finset E :=
  {x ∈ S | x - o ∈ W}

variable [FiniteDimensional ℝ E]

variable (E) in
theorem exists_weights {L : ℝ} {η₁ δ₂ : ℝ} (hη₁ : 0 < η₁) (hδ₂ : 0 < δ₂) (hδ₂' : δ₂ < 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ (b : Prop) (S : Finset E), N ≤ #S →
      (L - η) * (#S : ℝ) ^ 3 ≤ ordCnt b S →
      ∃ (Q : Finset (Finset E)) (w : Finset E → ℝ), (∀ X, 0 ≤ w X) ∧ (∀ X ∈ Q, 3 ≤ #X) ∧
        ∑ X ∈ Q, w X = 1 ∧ L - η₁ ≤ vol w {t ∈ Q ×ˢ Q ×ˢ Q | PId t} ∧
        ∀ C ⊆ Q, ∀ R : E → Prop, (∀ X ∈ C, ∀ x ∈ X, R x) →
          (1 - δ₂) * #S * ∑ X ∈ C, w X ≤ #{x ∈ S | R x} := by
  set D : ℝ := (Module.finrank ℝ (ℝ × E × ℝ) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  set ε : ℝ := min (η₁ / (2 * (9 + 3 * D))) (δ₂ / (D + 1)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : (9 + 3 * D) * ε ≤ η₁ / 2 := by
    have : ε ≤ η₁ / (2 * (9 + 3 * D)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hε2 : D * ε ≤ δ₂ := by
    have : ε ≤ δ₂ / (D + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨γ, hγ, hpart⟩ := exists_partition (ev (E := E)) hε0
  refine ⟨η₁ / 2, by positivity, ⌈3 / γ⌉₊ + 1, fun b S hN hS => ?_⟩
  obtain ⟨Q, hQ, hd, hcov⟩ := hpart S
  have hn : 3 / γ ≤ (#S : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  have hnpos : (0 : ℝ) < #S := by
    have : 0 < #S := by omega
    exact_mod_cast this
  rw [div_le_iff₀ hγ] at hn
  set N0 : ℝ := ∑ X ∈ Q, (#X : ℝ) with hN0
  have hle := ordCnt_le hε0 b (κ := D * ε) (fun X hX => ⟨(hQ X hX).1, (hQ X hX).2.2.1⟩) hd hcov
  have hN0l : (1 - δ₂) * #S ≤ N0 := by nlinarith
  have hN0pos : 0 < N0 := lt_of_lt_of_le (mul_pos (by linarith) hnpos) hN0l
  have hN0u : N0 ≤ #S := by
    have h1 : #(Q.biUnion id) ≤ #S := card_le_card (biUnion_subset.2 fun X hX => (hQ X hX).1)
    rw [card_biUnion hd] at h1
    simp only [id] at h1
    rw [hN0]; exact_mod_cast h1
  clear_value N0
  refine ⟨Q, fun X => #X / N0, fun X => div_nonneg (Nat.cast_nonneg _) hN0pos.le, fun X hX => ?_, ?_, ?_, ?_⟩
  · have h1 := (hQ X hX).2.2.2
    have : (3 : ℝ) ≤ #X := by linarith
    exact_mod_cast this
  · rw [← sum_div, ← hN0, div_self hN0pos.ne']
  · have e : vol (fun X => (#X : ℝ) / N0) {t ∈ Q ×ˢ Q ×ˢ Q | PId t} =
        (∑ t ∈ Q ×ˢ Q ×ˢ Q with TripleId t.1 t.2.1 t.2.2,
          ((#t.1 : ℝ) * #t.2.1 * #t.2.2)) / N0 ^ 3 := by
      rw [vol, sum_div]
      refine sum_congr rfl fun t _ => ?_
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h1 : (L - η₁) * (#S : ℝ) ^ 3 ≤ ∑ t ∈ Q ×ˢ Q ×ˢ Q with TripleId t.1 t.2.1 t.2.2,
          ((#t.1 : ℝ) * #t.2.1 * #t.2.2) := by
      have : 0 < (#S : ℝ) ^ 3 := by positivity
      nlinarith
    rcases le_total 0 (L - η₁) with h2 | h2
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0pos.le hN0u 3) h2).trans h1
    · refine (mul_nonpos_of_nonpos_of_nonneg h2 (by positivity)).trans
        (sum_nonneg fun t _ => by positivity)
  · intro C hC R hR
    have h1 : #(C.biUnion id) ≤ #{x ∈ S | R x} := by
      refine card_le_card fun x hx => ?_
      obtain ⟨X, hX, hxX⟩ := mem_biUnion.1 hx
      exact mem_filter.2 ⟨(hQ X (hC hX)).1 hxX, hR X hX x hxX⟩
    rw [card_biUnion (hd.subset (by exact_mod_cast hC))] at h1
    simp only [id] at h1
    have h2 : (∑ X ∈ C, (#X : ℝ)) ≤ #{x ∈ S | R x} := by exact_mod_cast h1
    refine le_trans ?_ h2
    rw [← sum_div]
    calc _ ≤ N0 * ((∑ X ∈ C, (#X : ℝ)) / N0) :=
          mul_le_mul_of_nonneg_right hN0l
            (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) hN0pos.le)
      _ = _ := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hN0pos.ne']

lemma scale_bound {n y s δ δ₂ : ℝ} (hn : 0 ≤ n) (hy : y ≤ 1) (h1 : s ≤ δ / 2)
    (hδ₂ : 0 ≤ δ₂) (h2 : δ₂ ≤ δ / 2) (h1' : δ₂ ≤ 1) {c W : ℝ}
    (hW : y - s ≤ W) (h : (1 - δ₂) * n * W ≤ c) : (y - δ) * n ≤ c := by
  refine le_trans ?_ h
  have h3 : y - δ ≤ (1 - δ₂) * W := by nlinarith
  calc (y - δ) * n ≤ (1 - δ₂) * W * n := mul_le_mul_of_nonneg_right h3 hn
    _ = _ := by ring

variable (E) in
/-- Near-extremal sets in dimension `2p+1`. -/
theorem stability_odd {p : ℕ} (hp : 0 < p) (hE : Module.finrank ℝ E = 2 * p + 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ (b : Prop) (S : Finset E), N ≤ #S →
      (alpha p ^ 2 - η) * (#S : ℝ) ^ 3 ≤ ordCnt b S →
      ∃ (P : Fin p → Submodule ℝ E) (W : Submodule ℝ E) (o : E) (ρ : ℝ),
        IsFrame P ∧ Module.finrank ℝ W = 1 ∧ (∀ l, P l ⟂ W) ∧ 0 < ρ ∧
        (∀ l, (alpha p / p - δ) * #S ≤ #(circ S o (P l) ρ)) ∧
        (1 - alpha p - δ) * #S ≤ #(lin S o W) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨al1, al2, al3⟩ := alpha_bounds hp
  set κ : ℝ := min (1 / (32 * (p : ℝ) ^ 3)) (δ / (20 * p)) with hκd
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ2 : κ * (20 * p) ≤ δ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  set δ₂ := min (1 / 2) (δ / 2)
  have hδ₂ : 0 < δ₂ := lt_min (by norm_num) (by positivity)
  have hδ₂1 : δ₂ ≤ 1 / 2 := min_le_left _ _
  have hδ₂2 : δ₂ ≤ δ / 2 := min_le_right _ _
  obtain ⟨η, hη, N, H⟩ := exists_weights E (L := alpha p ^ 2) (η₁ := κ ^ 3) (δ₂ := δ₂)
    (by positivity) hδ₂ (by linarith)
  refine ⟨η, hη, N, fun b S hN hS => ?_⟩
  obtain ⟨Q, w, hw, h3, h1, hvol, hcount⟩ := H b S hN hS
  obtain ⟨P, W, o, ρ, Cg, Lg, hP, hW, hPW, hρ, hC, hLQ, hLw, hL⟩ :=
    odd_index hw hp hE h3 h1 hκ (min_le_left _ _) hvol
  refine ⟨P, W, o, ρ, hP, hW, hPW, hρ, fun l => ?_, ?_⟩
  · refine scale_bound (Nat.cast_nonneg _) ?_ ?_ hδ₂.le hδ₂2 (by linarith) (hC l).2.1
      (hcount _ (hC l).1 (OnCirc o (P l) ρ) (hC l).2.2)
    · rw [div_le_one (by linarith)]; linarith
    · nlinarith
  · refine scale_bound (Nat.cast_nonneg _) (by linarith) ?_ hδ₂.le hδ₂2 (by linarith) hLw
      (hcount _ hLQ (fun x => x - o ∈ W) hL)
    · nlinarith

variable (E) in
/-- Near-extremal sets in dimension `2p`, `p ≥ 2`. -/
theorem stability_even {p : ℕ} (hp : 2 ≤ p) (hE : Module.finrank ℝ E = 2 * p) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ (b : Prop) (S : Finset E), N ≤ #S →
      (1 - 1 / (p : ℝ) ^ 2 - η) * (#S : ℝ) ^ 3 ≤ ordCnt b S →
      ∃ (P : Fin p → Submodule ℝ E) (o : E) (ρ : Fin p → ℝ),
        IsFrame P ∧ (∀ l, 0 < ρ l) ∧
        (∀ l, (1 / (p : ℝ) - δ) * #S ≤ #(circ S o (P l) (ρ l))) ∧
        ∀ l m k, l ≠ m → l ≠ k → m ≠ k → ρ l = ρ m ∨ ρ l = ρ k ∨ ρ m = ρ k := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hg := gapE_pos hp
  set κ : ℝ := min (min (1 / (32 * (p : ℝ) ^ 3)) (gapE p)) (δ / (20 * p)) with hκd
  have hκ : 0 < κ := lt_min (lt_min (by positivity) hg) (by positivity)
  have hκ2 : κ * (20 * p) ≤ δ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hκ3 : κ ≤ 1 / (32 * (p : ℝ) ^ 3) := (min_le_left _ _).trans (min_le_left _ _)
  have hκ4 : κ ≤ gapE p := (min_le_left _ _).trans (min_le_right _ _)
  have hκ1 : κ ≤ 1 := by
    have := (small_param (by omega : 0 < p) hκ hκ3).1
    linarith
  have hκ8 : κ ^ 8 ≤ κ := by
    calc κ ^ 8 ≤ κ ^ 1 := pow_le_pow_of_le_one hκ.le hκ1 (by norm_num)
      _ = κ := pow_one κ
  set δ₂ := min (1 / 2) (δ / 2)
  have hδ₂ : 0 < δ₂ := lt_min (by norm_num) (by positivity)
  have hδ₂1 : δ₂ ≤ 1 / 2 := min_le_left _ _
  have hδ₂2 : δ₂ ≤ δ / 2 := min_le_right _ _
  obtain ⟨η, hη, N, H⟩ := exists_weights E (L := 1 - 1 / (p : ℝ) ^ 2) (η₁ := κ ^ 8 / 2)
    (δ₂ := δ₂) (by positivity) hδ₂ (by linarith)
  refine ⟨η, hη, N, fun b S hN hS => ?_⟩
  obtain ⟨Q, w, hw, h3, h1, hvol, hcount⟩ := H b S hN hS
  obtain ⟨P, o, ρ, Cg, hP, hρ, hC, h3r⟩ :=
    even_index hw hp hE h3 h1 hκ hκ3 (by linarith) hvol
  refine ⟨P, o, ρ, hP, hρ, fun l => ?_, h3r⟩
  refine scale_bound (Nat.cast_nonneg _) ?_ ?_ hδ₂.le hδ₂2 (by linarith) (hC l).2.1
    (hcount _ (hC l).1 (OnCirc o (P l) (ρ l)) (hC l).2.2)
  · rw [div_le_one (by linarith)]; linarith
  · nlinarith

end ErdosPurdyIsoscelesTriangles
