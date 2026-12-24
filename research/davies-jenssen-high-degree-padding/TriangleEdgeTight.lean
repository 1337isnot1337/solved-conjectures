import TriangleEdgeSplit

/-! Equality and one unit of slack for square-free graphs of maximum degree four. -/

open Finset SimpleGraph
open scoped Classical
namespace TriangleFreeIndependenceRatio.Edge
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {S T A B : Finset V} {v w x y z : V}

def Tight (G : SimpleGraph V) (S : Finset V) : Prop :=
  0 ≤ score G 6 S ∧ (score G 6 S ≤ 0 → MinDegreeAtLeast G S 4) ∧
    (score G 6 S ≤ 1 → MinDegreeAtLeast G S 2 ∧ Paired G S ∧
      ((∃ v ∈ S, d G S v = 2) →
        deficit G 4 S = 10 ∧ ∀ x ∈ S, d G S x ≠ 3))

/-- Seven edges leave the deleted star. If no residual vertex has degree
three, each edge lost in the remainder accounts for at least two units of
degree deficit there, forcing deficit at least fourteen. -/
theorem seven_edges (ht : G.CliqueFree 3) (sq : NoSquare G S) (high : MaxDegreeAtMost G S 4)
    (hv : v ∈ S) (dv : d G S v = 3) (wt : weight G S v = 10)
    (none : ∀ x ∈ rest G S v, d G (rest G S v) x ≠ 3) :
    14 ≤ deficit G 4 (rest G S v) := by
  let R := rest G S v
  have cmp : ∀ x ∈ R, 2 * d G S x ≤ d G R x + 4 := by
    intro x hx
    have a := high x (mem_rest.mp hx).1
    have b : d G S x ≤ d G R x + 1 := sq.drop hv hx
    have c : d G R x ≠ 3 := none x hx
    omega
  have s := sum_le_sum cmp
  rw [← mul_sum, sum_add_distrib, sum_d, sum_const, smul_eq_mul] at s
  have e₁ : e G R + weight G S v = e G S := step_edges ht hv
  have n₁ : #R + (d G S v + 1) = #S := step_size G hv
  have sub : insert v (nb G S v) ⊆ S := insert_subset hv (filter_subset ..)
  have c := sum_sdiff (f := d G S) sub
  have hn : v ∉ nb G S v := fun h => G.irrefl (mem_nb.mp h).2
  rw [sum_insert hn, sum_d] at c
  change (∑ x ∈ R, d G S x) + (d G S v + weight G S v) = 2 * e G S at c
  change 14 ≤ deficit G 4 R
  unfold deficit
  omega

theorem low_four (ht : G.CliqueFree 3) (sq : NoSquare G S) (high : MaxDegreeAtMost G S 4)
    (ih : ∀ T ⊂ S, Tight G T) (h : score G 6 S ≤ 0) : MinDegreeAtLeast G S 4 := by
  have pr : Prior G 6 S := fun T t => (ih T t).1
  have low := min_three ht pr (fun T t p x hx =>
    le_trans (by decide : 3 ≤ 4) ((ih T t).2.1 p x hx)) h
  have cap : ∀ v ∈ S, d G S v = 3 → weight G S v ≤ 10 := by
    intro v hv dv
    by_contra! hn
    have k := step ht hv (b := 6) (by decide)
    exact cannot_stay_four ht (restrict_two low) high hv
      ((ih _ (smaller G hv)).2.1 (by omega))
  have closed : ∀ v ∈ S, d G S v = 3 → ∀ x ∈ nb G S v, d G S x = 3 := by
    intro v hv dv x hx
    by_contra ne
    obtain ⟨wt, y, hy, dy⟩ := mixed low dv (cap _ hv dv) hx ne
    have fail := mixed_child ht cap hv dv hy dy
    unfold MinDegreeAtLeast at fail
    push Not at fail
    obtain ⟨a, ha, da⟩ := fail
    have k := step ht hv (b := 6) (by decide)
    obtain ⟨lo, _, shape⟩ := (ih _ (smaller G hv)).2.2 (by omega)
    have := lo a ha
    obtain ⟨df, no⟩ := shape ⟨a, ha, by omega⟩
    have := seven_edges ht sq high hv dv wt no
    omega
  intro x hx
  by_contra! hn
  have := low x hx
  have p := regular_part (k := 3) pr ⟨x, hx, by omega⟩ closed
    (fun _ sub ne reg => cubic_strict ht (sq.down sub) reg ne)
  omega

theorem tight (ht : G.CliqueFree 3) (S : Finset V) :
    NoSquare G S → MaxDegreeAtMost G S 4 → Tight G S := by
  induction S using Finset.strongInductionOn with
  | _ S ind =>
    intro sq high
    have ih : ∀ T ⊂ S, Tight G T :=
      fun T t => ind T t (sq.down t.1) (high.down t.1)
    have pr : Prior G 6 S := fun T t => (ih T t).1
    refine ⟨?_, low_four ht sq high ih, ?_⟩
    · by_contra! neg
      have low := low_four ht sq high ih neg.le
      rcases S.eq_empty_or_nonempty with he|⟨v, hv⟩
      · rw [he, empty_score] at neg
        omega
      have reg : ∀ x ∈ S, d G S x = 4 := fun x hx => le_antisymm (high x hx) (low x hx)
      have dv := reg _ hv
      have wt := wt_regular reg v
      have k := step ht hv (b := 6) (by decide)
      exact cannot_stay_four ht (fun x hx => le_trans (by decide : 2 ≤ 4) (low x hx))
        high hv ((ih _ (smaller G hv)).2.1 (by omega))
    intro h
    have low := min_two ht (b := 6) (by decide) pr (by omega)
    have paired : Paired G S := by
      apply pairing ht sq low
      · intro v hv dv
        by_contra! hn
        have k := step ht hv (b := 6) (by decide)
        exact cannot_stay_four ht low high hv ((ih _ (smaller G hv)).2.1 (by omega))
      · intro v hv dv wv
        have k := step ht hv (b := 6) (by decide)
        obtain ⟨l, p, _⟩ := (ih _ (smaller G hv)).2.2 (by omega)
        exact ⟨l, p⟩
    refine ⟨low, paired, ?_⟩
    rintro ⟨v, hv, dv⟩
    obtain ⟨T, t, n, m, p⟩ := (three_twos ht (by decide) pr low hv dv (paired _ hv dv)).2
      (by omega)
    have l := (ih T t).2.1 p
    have reg : ∀ x ∈ T, d G T x = 4 := fun x hx =>
      le_antisymm (high.down t.1 x hx) (l x hx)
    have k := regular_count reg
    obtain ⟨inside, out⟩ := closed_five low t.1 n m
    constructor
    · unfold deficit
      omega
    · intro x hx
      by_cases a : x ∈ T
      · rw [← inside x a, reg x a]
        decide
      · rw [out _ (mem_sdiff.mpr ⟨hx, a⟩)]
        decide

end
end TriangleFreeIndependenceRatio.Edge
