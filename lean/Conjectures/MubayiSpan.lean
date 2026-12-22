import Conjectures.MubayiCrossing

/-! Uniform gaps in a bounded family persist when the chains are
refined. Take the infimum of all levels reached by left endpoints at
arbitrarily fine scales. -/
namespace LiuMubayiNonjump.Canopy

theorem span_interval {ι : Type} {f : ι → ℝ} {s : ℝ → ι → ι → Prop}
    {l u δ : ℝ} (hl : 0 ≤ l)
    (range : ∀ i, l ≤ f i ∧ f i ≤ u)
    (real : ∀ i, Realized (f i))
    (step : ∀ {ε i j}, 0 < ε → s ε i j → f j - f i ≤ ε)
    (chain : ∀ ε, 0 < ε → ∃ a b, δ ≤ f b - f a ∧ Relation.ReflTransGen (s ε) a b) :
    ∃ y : ℝ, l ≤ y ∧ y + δ ≤ u ∧ ∀ x : ℝ, y < x → x < y + δ → ¬ IsJump 3 (6*x) := by
  let S : Set ℝ := {r | ∀ η : ℝ, 0 < η → ∃ ε a b, 0 < ε ∧ ε ≤ η ∧ f a ≤ r ∧
    δ ≤ f b - f a ∧ Relation.ReflTransGen (s ε) a b}
  have endpt : u - δ ∈ S := by
    intro ε he
    obtain ⟨a,b,gap,h⟩ := chain ε he
    exact ⟨ε,a,b,he,le_rfl,by linarith only [gap,(range b).2],gap,h⟩
  have bottom : ∀ r ∈ S, l ≤ r := by
    intro r hr
    obtain ⟨_,a,_,_,_,le,_⟩ := hr 1 zero_lt_one
    exact (range a).1.trans le
  have bd : BddBelow S := ⟨l,bottom⟩
  let y := sInf S
  have low : l ≤ y := le_csInf ⟨_,endpt⟩ bottom
  have high : y + δ ≤ u := (le_sub_iff_add_le.mp (csInf_le bd endpt))
  refine ⟨y,low,high,?_⟩
  intro x h₁ h₂
  apply no_jump (hl.trans (low.trans h₁.le))
  intro η hη
  have cut : x-δ ∉ S := by
    intro hr
    have : y ≤ x-δ := csInf_le bd hr
    linarith
  change ¬ ∀ η : ℝ, 0 < η → ∃ ε a b, 0 < ε ∧ ε ≤ η ∧ f a ≤ x-δ ∧
    δ ≤ f b - f a ∧ Relation.ReflTransGen (s ε) a b at cut
  obtain ⟨η',h'⟩ := not_forall.mp cut
  have hp := not_imp.mp h'
  obtain ⟨r,hr,lt⟩ := exists_lt_of_csInf_lt (s := S) ⟨_,endpt⟩ h₁
  obtain ⟨ε,a,b,he,le,fa,gap,h⟩ := hr (min η η') (lt_min hη hp.1)
  obtain ⟨e₁,e₂⟩ := le_min_iff.mp le
  have fb : x < f b := by
    by_contra! bad
    exact hp.2 ⟨ε,a,b,he,e₂,by linarith only [bad,gap],gap,h⟩
  obtain ⟨i,hi,hi'⟩ := cross h (step he) (fa.trans lt.le) fb
  exact ⟨f i,real i,hi,hi'.trans (add_le_add le_rfl e₁)⟩

end LiuMubayiNonjump.Canopy
