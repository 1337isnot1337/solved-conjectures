import HookListSystem

/-!
# Transfer through a regular sequence

Multiply the nonnegative Hilbert series from the gap count by
a second series, whose signs are only required on the given prefix.
-/

namespace HookAudit.Forms
open Finset Formula Rows Gaps Sporadic Cells

def conv (b c : Seq) : Seq := fun k => ∑ i ∈ range (k+1), b i * c (k-i)

theorem conv_comm (b c : Seq) : conv b c = conv c b := by
  funext k
  rw [conv,conv,← sum_range_reflect (fun i => c i * b (k-i))]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show k + 1 - 1 = k by omega,show k-(k-i) = i by omega,mul_comm]

theorem conv_start (a : Seq) : conv a HookAudit.start = a := by
  rw [conv_comm]
  funext k
  simp [conv,HookAudit.start]

theorem conv_diff (a b : Seq) (d : ℕ) : conv a (diff d b) = diff d (conv a b) := by
  funext k
  simp only [conv,diff,mul_sub,sum_sub_distrib]
  congr 1
  by_cases l : d ≤ k
  · rw [ite_eq_left l]
    have sub : range (k-d+1) ⊆ range (k+1) := range_mono (by omega)
    rw [← sum_subset sub (f := fun i => a i * (if d ≤ k-i then b (k-i-d) else 0)) ?_]
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [ite_eq_left (by omega : d ≤ k-i),show k-i-d = k-d-i by omega]
    intro i m hi
    have l₀ := mem_range.mp m
    have := mt mem_range.mpr hi
    rw [ite_eq_right (by omega : ¬ d ≤ k-i),mul_zero]
  rw [ite_eq_right l]
  exact sum_eq_zero fun i _ => by rw [ite_eq_right (by omega : ¬ d ≤ k-i),mul_zero]

theorem conv_factors (a b : Seq) (ds : List ℕ) :
    conv a (factors ds b) = factors ds (conv a b) := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih => rw [factors,ih,conv_diff,factors]

theorem hits_indexed (G : Finset ℕ) (w : List ℕ) :
    hits G w = (univ.filter fun i => w.get i ∈ G).card := by
  induction w with
  | nil => simp [hits]
  | cons x t ih =>
    simp only [hits,card_filter,List.length_cons] at ih ⊢
    rw [Fin.sum_univ_succ]
    by_cases h : x ∈ G <;> simp [h] at ih ⊢ <;> omega

theorem quotient {a : Shape} {k : ℕ} {ds : List ℕ}
    (low : ∀ d ∈ ds, d ≤ k)
    (gap : ∀ G : Finset ℕ, Closed G → (∀ j ∈ G, j ≤ k) → hits G ds ≤ tally G a) :
    ∃ C : Seq, (∀ j, 0 ≤ C j) ∧ factors (hooks a) C = factors ds HookAudit.start := by
  have c : Enough (hooks a).get k ds := by
    intro G sem bound
    rw [← hits_indexed]
    exact gap G sem bound
  have hw (i) : (hooks a).get i ≠ 0 := (hooks_pos a _ (List.get_mem _ i)).ne'
  obtain ⟨fs,s⟩ := build_list low c
  refine ⟨_,nonnegative hw (Ideal.ofList fs),?_⟩
  rw [(series hw s).2,interchange,Forms.denominator _ hw]

theorem transfer {a : Shape} (shape : a.Pairwise (· ≥ ·)) {p k : ℕ}
    {common rest extra : List ℕ} {A : Seq}
    (num : numbers a.sum = common ++ rest)
    (low : ∀ d ∈ common ++ 1 :: extra, d ≤ p)
    (gap : ∀ G : Finset ℕ, Closed G → (∀ j ∈ G, j ≤ p) →
      hits G (common ++ 1 :: extra) ≤ tally G a)
    (product : factors extra A = factors rest HookAudit.start)
    (sign : ∀ j ≤ k, 0 ≤ A j) :
    ∀ j, 1 ≤ j → j ≤ k →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) := by
  obtain ⟨C,pos,eq⟩ := quotient low gap
  have form := (normalized (decreasing shape)).2
  have aux : factors (hooks a) (conv A C) =
      factors (hooks a) (diff 1 (shifted a (shift a))) := by
    rw [← conv_factors,eq,conv_factors,conv_start,← factors_comm,form,num]
    rw [factors_append,factors_append,interchange (1::extra),factors,← factors_comm,
      product,← factors_comm,interchange common rest]
  have same : Agree 0 k (conv A C) (diff 1 (shifted a (shift a))) := by
    exact cancel_all (hooks_pos a) (fun _ _ => Int.modEq_zero_iff.mpr (congrFun aux _))
  intro j lo hi
  have h : 0 ≤ conv A C j := by
    exact sum_nonneg fun i m => mul_nonneg (sign i (by have := mem_range.mp m; omega)) (pos _)
  rw [Int.modEq_zero_iff.mp (same _ hi),diff,ite_eq_left lo] at h
  rw [original shape,add_comm (shift a),add_comm (shift a)]
  exact sub_nonneg.mp h

end HookAudit.Forms
