import Conjectures.UlamEmbedHits
import Conjectures.UlamEmbedClear
import Conjectures.UlamEmbedCut

namespace Ulam.Embed
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {R : System V}
    {l : Finset V → Finset V} {N t L z W b : ℝ} {T Y U D : Finset V}

theorem Spread.ready_prob (a : Spread R U N t z b) (s : Scale V N t L z W b)
    (hl : L = log (Fintype.card V)) (lab : Labels R l N)
    (size : (T.card:ℝ) ≤ N^336) (low : b*t/L ≤ D.card) (high : (D.card:ℝ) ≤ t) :
    1/2 ≤ prob (Ready R l U T D N (quota t L W b D.card)) := by
  let r := quota t L W b D.card
  let E (f : V → V) := ¬Set.InjOn f ↑T
  let F (f : V → V) := ((candidates R U D r f).card:ℝ) < 2*N^940
  let G (f : V → V) := N^940 < ((univ.filter fun x => ¬ clear R l D f x).card:ℝ)
  have e : prob E ≤ 1/8 := inj_probability s size
  have c : prob F ≤ 1/8 := a.enough s hl low high
  have g : prob G ≤ 1/8 := clear_probability s a.pairs lab high
  have h : prob (fun f => ¬Ready R l U T D N r f) ≤
      prob (fun f => E f ∨ F f ∨ G f) := by
    apply prob_mono
    intro f bad
    by_contra! ne
    exact bad ⟨of_not_not ne.1,eligible_size f (le_of_not_gt ne.2.1) (le_of_not_gt ne.2.2)⟩
  rw [prob_not] at h
  change 1/2 ≤ prob (Ready R l U T D N r)
  linarith only [e,c,g,h,prob_or E (fun f => F f ∨ G f),prob_or F G]

theorem Spread.weight (a : Spread R U N t z b) (s : Scale V N t L z W b)
    (hl : L = log (Fintype.card V)) (lab : Labels R l N)
    (size : (T.card:ℝ) ≤ N^336) (B : V → Finset V)
    (rows : ∀ y ∈ Y, b*t/L ≤ (B y).card ∧ ((B y).card:ℝ) ≤ t)
    (mass : b*t^2 ≤ ∑ y ∈ Y, ((B y).card:ℝ)) :
    ∃ (f : V → V) (S : Finset V), S ⊆ Y ∧
      (∀ y ∈ S, Ready R l U T (B y) N (quota t L W b (B y).card) f) ∧
      b*t^2/2 ≤ ∑ y ∈ S, ((B y).card:ℝ) := by
  let E (y : V) := Ready R l U T (B y) N (quota t L W b (B y).card)
  let F (y : V) (f : V → V) := ((B y).card:ℝ)*(if E y f then 1 else 0)
  obtain ⟨f,h⟩ := at_least (fun w => ∑ y ∈ Y, F y w)
  rw [avg_sum Y F] at h
  refine ⟨f,Y.filter (fun y => E y f),filter_subset _ _,fun _ m => (mem_filter.mp m).2,?_⟩
  calc
    _ ≤ (∑ y ∈ Y, ((B y).card:ℝ)) * (1/2) := by linarith only [mass]
    _ = ∑ y ∈ Y, ((B y).card:ℝ)*(1/2) := sum_mul _ _ _
    _ ≤ ∑ y ∈ Y, avg (F y) := by
      refine sum_le_sum fun y hy => ?_
      unfold F
      rw [avg_mul]
      exact mul_le_mul_of_nonneg_left (a.ready_prob s hl lab size (rows y hy).1
        (rows y hy).2) (Nat.cast_nonneg _)
    _ ≤ ∑ y ∈ Y, F y f := h
    _ = _ := by rw [sum_filter]; simp [F]

end
end Ulam.Embed
