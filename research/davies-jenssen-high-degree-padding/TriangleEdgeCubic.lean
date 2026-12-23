import TriangleEdgeSquare

/-! A second linear potential for subcubic graphs of girth at least five. -/

open Finset SimpleGraph
open scoped Classical
namespace TriangleFreeIndependenceRatio.Edge
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {S T A B : Finset V} {v w x y z : V}

theorem wt_regular {k : ℕ} (h : ∀ x ∈ S, d G S x = k) (v : V) :
    weight G S v = d G S v * k :=
  sum_const_nat (fun x hx => h x (mem_nb.mp hx).1)

theorem deficit_step (ht : G.CliqueFree 3) (hv : v ∈ S) (k : ℤ) :
    deficit G k (rest G S v) = deficit G k S + 2 * weight G S v -
      k * (d G S v + (1 : ℤ)) := by
  have e₁ : (e G (rest G S v) : ℤ) + weight G S v = e G S := by
    exact_mod_cast step_edges ht hv
  have n₁ : (#(rest G S v) : ℤ) + (d G S v + 1) = #S := by
    exact_mod_cast step_size G hv
  unfold deficit
  rw [← e₁, ← n₁]
  ring

/-- At equality the subcubic deficit is a multiple of five.
A cubic closed-neighbourhood deletion has deficit six. -/
theorem subcubic_five (ht : G.CliqueFree 3) (S : Finset V) :
    NoSquare G S → MaxDegreeAtMost G S 3 →
    0 ≤ score G 5 S ∧ (score G 5 S ≤ 0 → Paired G S ∧ deficit G 3 S % 5 = 0) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sq high
    by_cases h : score G 5 S ≤ 0
    · have pr : Prior G 5 S :=
        fun T t => (ih T t (sq.down t.1) (high.down t.1)).1
      have low := min_two ht (b := 5) (by decide) pr (by omega)
      have paired : Paired G S := by
        apply pairing ht sq low
        · intro v hv dv
          have k := step ht hv (b := 5) (by decide)
          have := pr _ (smaller G hv)
          omega
        · intro v hv dv wv
          have k := step ht hv (b := 5) (by decide)
          have sub := smaller G hv
          have p : score G 5 (rest G S v) ≤ 0 := by omega
          exact ⟨min_two ht (by decide) (pr.down sub) (by omega),
            ((ih _ sub (sq.down sub.1) (high.down sub.1)).2 p).1⟩
      by_cases ex : ∃ v ∈ S, d G S v = 2
      · obtain ⟨v, hv, dv⟩ := ex
        obtain ⟨p, k⟩ := three_twos ht (by decide) pr low hv dv (paired _ hv dv)
        obtain ⟨T, t, n, m, sm⟩ := k (by omega)
        have r := ((ih _ t (sq.down t.1) (high.down t.1)).2 sm).2
        unfold deficit at *
        exact ⟨by omega, fun _ => ⟨paired, by omega⟩⟩
      · have reg : ∀ x ∈ S, d G S x = 3 := by
          intro x hx
          have n : d G S x ≠ 2 := fun e => ex ⟨x, hx, e⟩
          have := low x hx
          have := high x hx
          omega
        have zero : deficit G 3 S = 0 := by
          have := regular_count reg
          unfold deficit
          omega
        refine ⟨?_, fun _ => ⟨paired, by omega⟩⟩
        by_contra! neg
        rcases S.eq_empty_or_nonempty with e|⟨v, hv⟩
        · rw [e, empty_score] at neg
          omega
        have dv := reg v hv
        have wv := wt_regular reg v
        have sub := smaller G hv
        have k := step ht hv (b := 5) (by decide)
        have p : score G 5 (rest G S v) ≤ 0 := by omega
        have r := ((ih _ sub (sq.down sub.1) (high.down sub.1)).2 p).2
        have := deficit_step ht hv 3
        omega
    · exact ⟨by omega, fun k => (h k).elim⟩

theorem cubic_strict (ht : G.CliqueFree 3) (sq : NoSquare G S)
    (reg : ∀ x ∈ S, d G S x = 3) (ne : S.Nonempty) : 0 < score G 6 S := by
  have p := (subcubic_five ht S sq (fun x hx => (reg x hx).le)).1
  have k := regular_count reg
  have := Finset.card_pos.mpr ne
  unfold score at *
  omega

end
end TriangleFreeIndependenceRatio.Edge
