import Conjectures.MubayiRoot

/-! Crossing a specified level along a chain of finite maxima supplies
the finite witnesses needed by the blow-up criterion for non-jumps. -/
namespace LiuMubayiNonjump.Canopy

def Realized (x : ℝ) : Prop :=
  ∃ R : Rooted, (∃ a ∈ Simp R.V, Pol R.edges a = x) ∧
    ∀ a ∈ Simp R.V, Pol R.edges a ≤ x

theorem cross {ι : Type} {f : ι → ℝ} {s : ι → ι → Prop} {ε x : ℝ} {a b : ι}
    (h : Relation.ReflTransGen s a b) (step : ∀ {i j}, s i j → f j - f i ≤ ε)
    (lo : f a ≤ x) (hi : x < f b) : ∃ i, x < f i ∧ f i ≤ x+ε := by
  induction h with
  | refl => exact (hi.not_ge lo).elim
  | @tail b c _ h ih =>
    rcases lt_or_ge x (f b) with e|e
    · exact ih e
    exact ⟨c,hi,by linarith only [step h,e]⟩

theorem no_jump {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, Realized y ∧ x < y ∧ y ≤ x+ε) :
    ¬ IsJump 3 (6*x) := by
  apply not_jump_of_seq _ (by linarith)
  intro δ hδ
  obtain ⟨y,⟨R,⟨a,ha,e⟩,top⟩,lo,hi⟩ := h (δ/12) (by linarith)
  exact ⟨R.V,R.ft,R.de,R.edges,6*y,R.uniform,by linarith,
    fun b hb => by linarith only [top b hb], a,ha,by linarith⟩

end LiuMubayiNonjump.Canopy
