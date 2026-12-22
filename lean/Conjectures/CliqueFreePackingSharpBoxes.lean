import Conjectures.CliqueFreePackingSharpRectangle
import Conjectures.CliqueFreePackingRectangleUnion

/-! Simultaneous control of all old rectangles on one board. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V S : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V} {q : Cell B k V → ℝ}
    {a : Rates} {U μ p g : ℝ} {b : B}

def boxesGood {A : Type} (G : SimpleGraph V) (D : B → Board k V)
    (f : Weights B k V) (q : Cell B k V → ℝ) (Z : Cell B k V → (A → S) → ℝ)
    (a : Rates) (b : B) (u : Trial A (Cell B k V) S) : Prop :=
  ∀ X ⊆ (D b).rows, ∀ Y ⊆ (D b).cols,
    |rawBox (trimmed G D) f.w q Z (box (support D b) row col X Y) u -
      ∑ i ∈ box (support D b) row col X Y, f.w i| ≤ a.E/20*(max X.card Y.card : ℕ)

omit [Fintype B] [Fintype V] in
theorem rows_le (D : B → Board k V) (b : B) : ((D b).rows.card:ℝ) ≤ k := by
  exact_mod_cast (card_le_univ (D b).rows).trans_eq (Fintype.card_fin _)

theorem box_sub {I J K : Type} (T : Finset K) (r : K → I) (s : K → J)
    (X : Finset I) (Y : Finset J) : box T r s X Y ⊆ T := filter_subset _ _

namespace Safety
variable (safe : Safety D f q a U μ)
include safe

private theorem weight_cell (hx : ∀ i, 0 ≤ f.x i) {i : Cell B k V} (hi : i ∈ support D b) :
    f.w i ≤ f.πr b (row i) * f.x i ∧ f.w i ≤ μ := by
  obtain ⟨e,hr,hc,_⟩ := supported_iff.mp hi
  have r : (Sum.inl (row i)) ∈ sites D b := inl_mem_disjSum.mpr hr
  have c : (Sum.inr (col i)) ∈ sites D b := inr_mem_disjSum.mpr hc
  have pr : 0 < f.πr b (row i) := safe.positive r
  have ur : f.πr b (row i) ≤ 1 := safe.upper b _ r
  have uc : f.πc b (col i) ≤ 1 := safe.upper b _ c
  have h : f.w i ≤ f.πr b (row i) * f.x i := by
    rw [Weights.w,e]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pr.le uc) (hx i)
  exact ⟨h,h.trans ((mul_le_of_le_one_left (hx i) ur).trans (safe.tiny i))⟩

private theorem weight_row (hx : ∀ i, 0 ≤ f.x i) (r : Fin k) (hr : r ∈ (D b).rows) :
    ∑ i ∈ resource (support D b) row r, f.w i ≤ 2 := by
  refine le_trans ?_ (safe.line b (.inl r) (inl_mem_disjSum.mpr hr)).upper
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hs,e⟩ := resource_iff.mp hi
  rw [← e]
  exact (safe.weight_cell hx hs).1

variable [Fintype S] [Nonempty S] [DecidableEq B] [DecidableEq V]
    {F : Finset (Finset (Cell B k V))} {π : S → ℝ} {Z : Cell B k V → (↥F → S) → ℝ}

theorem boxes_tail (h : Raw F π Z U) (rare : Rare (trimmed G D) q D a.θ)
    (hn : Neighbors (trimmed G D) D) (hg : Groups (trimmed G D) f.x p g F)
    (hx : ∀ i, 0 ≤ f.x i) (hw : ∀ i, 0 ≤ f.w i)
    (small : (k:ℝ)^2*tailBase U μ a.E ≤ 1) (b : B) :
    prob (trialLaw π q) (univ.filter fun u => ¬boxesGood G D f q Z a b u) ≤
      ((k:ℝ)+1)^2 * (2*((k:ℝ)^2*tailBase U μ a.E)) := by
  let failure (X : Finset (Fin k)) (Y : Finset V) :=
    univ.filter fun u => a.E/20*(max X.card Y.card : ℕ) <
      |rawBox (trimmed G D) f.w q Z (box (support D b) row col X Y) u -
        ∑ i ∈ box (support D b) row col X Y, f.w i|
  have hp : 0 ≤ tailBase U μ a.E := (Real.exp_pos _).le
  have hm := rows_le D b
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) hp
  refine le_trans (rectangle_union (trialLaw_nonneg h.nonneg rare.nonneg
    (fun i => (rare.lt_one i).le)) (D b).square failure _ ?_ hp (hs.trans small) ?_) ?_
  · intro u hu
    have bad := (mem_filter.mp hu).2
    unfold boxesGood at bad
    push Not at bad
    obtain ⟨X,hX,Y,hY,miss⟩ := bad
    refine ⟨X,hX,Y,hY,?_,mem_filter.mpr ⟨mem_univ _,miss⟩⟩
    by_contra! zero
    have e : X = ∅ := card_eq_zero.mp (by omega)
    have e' : Y = ∅ := card_eq_zero.mp (by omega)
    simp [e,e',rawBox,box] at miss
  · intro X hX Y _ ht
    have sub : box (support D b) row col X Y ⊆ support D b := box_sub _ _ _ _ _
    exact h.rectangle_tail rare hn hg safe.tails hw sub
      (fun _ hi => (safe.weight_cell hx (sub hi)).2) ht
      (box_weight hw row col X Y (fun r hr => safe.weight_row hx r (hX hr)))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_left hm _) 2)
    (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity) (by positivity)

end Safety
end
end CliqueFreePacking.Sharp
