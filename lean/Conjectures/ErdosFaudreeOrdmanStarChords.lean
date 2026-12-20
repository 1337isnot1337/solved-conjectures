import Conjectures.ErdosFaudreeOrdmanWeightedCap

/-! Sixteen rational chords for the weighted cap. Use the smaller
square root as numerator to choose a ratio interval in [0,1]. -/

namespace ErdosFaudreeOrdmanRectangle
noncomputable section

private def chord (u v : ℕ) : ℕ × ℕ × ℕ :=
  let d := 100*(u+v)
  (d+20000,d+2*u*v,2*d)

private def flipChord (c : ℕ × ℕ × ℕ) := (c.2.1,c.1,c.2.2)

def chords : List (ℕ × ℕ × ℕ) :=
  [(0,43),(43,58),(58,71),(71,80),(80,89),(89,95),(95,98),(98,100)].flatMap
    (fun p => [chord p.1 p.2,flipChord (chord p.1 p.2)])

private theorem interval {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∃ u v : ℕ, chord u v ∈ chords ∧ 0 < (u:ℝ)+v ∧ u*y ≤ 100*x ∧ 100*x ≤ v*y := by
  rcases le_total (100*x) (43*y) with h|h
  · exact ⟨0,43,by decide,by norm_num,by push_cast; linarith,by push_cast; exact h⟩
  rcases le_total (100*x) (58*y) with a|a
  · exact ⟨43,58,by decide,by norm_num,by push_cast; exact h,by push_cast; exact a⟩
  rcases le_total (100*x) (71*y) with b|b
  · exact ⟨58,71,by decide,by norm_num,by push_cast; exact a,by push_cast; exact b⟩
  rcases le_total (100*x) (80*y) with c|c
  · exact ⟨71,80,by decide,by norm_num,by push_cast; exact b,by push_cast; exact c⟩
  rcases le_total (100*x) (89*y) with d|d
  · exact ⟨80,89,by decide,by norm_num,by push_cast; exact c,by push_cast; exact d⟩
  rcases le_total (100*x) (95*y) with e|e
  · exact ⟨89,95,by decide,by norm_num,by push_cast; exact d,by push_cast; exact e⟩
  rcases le_total (100*x) (98*y) with f|f
  · exact ⟨95,98,by decide,by norm_num,by push_cast; exact e,by push_cast; exact f⟩
  exact ⟨98,100,by decide,by norm_num,by push_cast; exact f,by push_cast; linarith⟩

private theorem chord_ordered (r s t : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s)
    (bound : ∀ c ∈ chords, (c.2.2:ℝ)*t ≤ (c.1:ℝ)*r + (c.2.1:ℝ)*s) :
    t ≤ halfSum r s := by
  obtain ⟨u,v,hm,hp,hl,hu⟩ := interval (Real.sqrt_nonneg r) (Real.sqrt_le_sqrt hrs)
  have key := bound _ hm
  simp only [chord] at key
  push_cast at key
  have q := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have qr := Real.sq_sqrt hr
  have qs := Real.sq_sqrt hs
  rw [halfSum,add_sq,qr,qs]
  apply le_of_mul_le_mul_left _ hp
  linarith only [key,q,qr,congrArg (fun a => (u:ℝ)*v*a) qs]

theorem chord_bound (r s t : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (bound : ∀ c ∈ chords, (c.2.2:ℝ)*t ≤ (c.1:ℝ)*r + (c.2.1:ℝ)*s) :
    t ≤ halfSum r s := by
  rcases le_total r s with he|he
  · exact chord_ordered r s t hr hs he bound
  have closed : ∀ c ∈ chords, flipChord c ∈ chords := by decide
  rw [show halfSum r s = halfSum s r by unfold halfSum; rw [add_comm]]
  refine chord_ordered s r t hs hr he ?_
  intro c hc
  rw [add_comm]
  exact bound _ (closed c hc)

end
end ErdosFaudreeOrdmanRectangle
