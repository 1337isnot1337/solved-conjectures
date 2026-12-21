import Conjectures.PerturbedSquaresPrune
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose

/-! The finite sumset estimate, raised to the tenth power. -/

namespace PerturbedSquares
open Finset
noncomputable section

lemma raise_bound {h m n F G D K : ℝ}
    (hh : 0 < h) (hm : 0 ≤ m) (hn : 0 ≤ n) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hu : m*h ≤ 4*F^2) (hv : n*h ≤ 4*G^2)
    (hk : (h/2)^4 ≤ D^2*(m*n)^3) (hc : (F*G)^2 ≤ 2*D*K^3) :
    h^10 ≤ 4^10*D^5*K^9 := by
  have hmn : m*n*h^2 ≤ 32*D*K^3 := by
    calc
      _ = m*h*(n*h) := by ring
      _ ≤ 4*F^2*(4*G^2) := mul_le_mul hu hv (by positivity) (by positivity)
      _ = 16*(F*G)^2 := by ring
      _ ≤ 16*(2*D*K^3) := by gcongr
      _ = _ := by ring
  calc
    _ = 16*(h/2)^4*h^6 := by ring
    _ ≤ 16*(D^2*(m*n)^3)*h^6 := by gcongr
    _ = 16*D^2*(m*n*h^2)^3 := by ring
    _ ≤ 16*D^2*(32*D*K^3)^3 := by gcongr
    _ = 524288*D^5*K^9 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem finite_bound {S U V C : Finset ℕ} {D : ℕ} {a b : ℕ → ℕ}
    (hD : Sparse S D) (hd : 1 ≤ D)
    (ha : ∀ s ∈ S, a s ∈ U) (hb : ∀ s ∈ S, b s ∈ V)
    (he : ∀ s ∈ S, a s + b s = s) (hc : ∀ i ∈ U, ∀ j ∈ V, i+j ∈ C) :
    (S.card - U.card - V.card)^10 ≤ 4^10*D^5*C.card^9 := by
  by_cases h : S.card ≤ U.card + V.card
  · rw [show S.card - U.card - V.card = 0 by omega]
    simp
  let r := S.card - U.card - V.card
  have hr : (r : ℝ) + U.card + V.card = S.card := by
    exact_mod_cast (show r + U.card + V.card = S.card by unfold r; omega)
  have hp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by unfold r; omega)
  let M := keep S U a r
  let N := keep S V b r
  let E := S.filter fun s => a s ∈ M ∧ b s ∈ N
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h₁ : ((S.filter fun s => a s ∉ M).card : ℝ) ≤ r/4 := loss hs ha hp
  have h₂ : ((S.filter fun s => b s ∉ N).card : ℝ) ≤ r/4 := loss hs hb hp
  have ht : S ⊆ E ∪ (S.filter fun s => a s ∉ M) ∪ (S.filter fun s => b s ∉ N) := by
    intro s h'
    simp only [mem_union,E,mem_filter,h',true_and]
    tauto
  have ht' : (S.card : ℝ) ≤ (E.card : ℝ) + (S.filter fun s => a s ∉ M).card +
      (S.filter fun s => b s ∉ N).card := by
    exact_mod_cast (card_le_card ht).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hm : (M.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card (show M ⊆ U from filter_subset _ _)
  have hn : (N.card : ℝ) ≤ V.card := by exact_mod_cast card_le_card (show N ⊆ V from filter_subset _ _)
  have hz : (r : ℝ)/2 ≤ E.card - (M.card : ℝ) - N.card := by linarith only [h₁,h₂,ht',hm,hn,hr]
  have hk := kst (by positivity : 0 ≤ (r : ℝ)/2) hD (show E ⊆ S from filter_subset _ _)
    (a := a) (b := b) (U := M) (V := N) (fun _ hx => (mem_filter.mp hx).2.1)
    (fun _ hx => (mem_filter.mp hx).2.2) (fun _ hx => he _ (mem_filter.mp hx).1) hz
  have hfin := raise_bound hp (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (kept S U a r) (kept S V b r) hk
    (table_mass hD hd ha hb he hc)
  exact_mod_cast hfin

theorem table_bound {S U V C : Finset ℕ} {D : ℕ}
    (hD : Sparse S D) (hd : 1 ≤ D)
    (hs : ∀ s ∈ S, ∃ i ∈ U, ∃ j ∈ V, i+j = s)
    (hc : ∀ i ∈ U, ∀ j ∈ V, i+j ∈ C) :
    (S.card - U.card - V.card)^10 ≤ 4^10*D^5*C.card^9 := by
  have aux : ∀ s, ∃ p : Pair, s ∈ S → p.1 ∈ U ∧ p.2 ∈ V ∧ p.1+p.2 = s := by
    intro s
    by_cases h : s ∈ S
    · obtain ⟨i,hi,j,hj,e⟩ := hs s h
      exact ⟨(i,j),fun _ => ⟨hi,hj,e⟩⟩
    · exact ⟨(0,0),fun e => (h e).elim⟩
  choose p hp using aux
  exact finite_bound (a := fun s => (p s).1) (b := fun s => (p s).2) hD hd
    (fun s h => (hp s h).1) (fun s h => (hp s h).2.1) (fun s h => (hp s h).2.2) hc

end
end PerturbedSquares
