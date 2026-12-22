import Conjectures.CompoundTraceSection

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {A B : Matrix I I ℝ} {z : ℂ} {d : I → ℝ} {t : ℕ} {L : ℝ}

variable {p : I → J} {q : J}


omit [Fintype J] in
theorem cut_in (h : Split p A) (hz : z ∈ spectrum ℂ (complex (cut p q A))) :
    z ∈ spectrum ℂ (complex A) := by
  obtain ⟨w,hw,he⟩ := eigen.mp hz
  let v (i : I) := if hi : p i = q then w ⟨i,hi⟩ else 0
  have hv (i : Slice p q) : v i.val = w i := by simp [v,i.property]
  refine eigen.mpr ⟨v,?_,?_⟩
  · intro h0
    apply hw
    funext i
    rw [← hv,h0]
    rfl
  intro i
  by_cases hi : p i = q
  · let k : Slice p q := ⟨i,hi⟩
    change (∑ j, (A k.val j : ℂ) * v j) = z * v k.val
    rw [← cut_vector h v k,hv]
    simpa only [hv] using he k
  rw [show v i = 0 from dite_eq_right hi,mul_zero]
  apply sum_eq_zero
  intro j _
  by_cases hj : p j = q
  · rw [h _ _ (fun h => hi (h.trans hj)),Complex.ofReal_zero,zero_mul]
  rw [show v j = 0 from dite_eq_right hj,mul_zero]

omit [Fintype J] in
theorem cut_out (h : Split p A) (hz : z ∈ spectrum ℂ (complex A)) :
    ∃ q, z ∈ spectrum ℂ (complex (cut p q A)) := by
  obtain ⟨w,hw,he⟩ := eigen.mp hz
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! he'
    exact hw (funext he')
  refine ⟨p i,eigen.mpr ⟨fun j => w j.val,?_,?_⟩⟩
  · exact fun hh => hi (congrFun hh (⟨i,rfl⟩ : Slice p (p i)))
  exact fun j => (cut_vector h w j).trans (he _)

omit [Fintype J] in
theorem cut_le (h : Split p A) (q : J) : radius (cut p q A) ≤ radius A :=
  radius_le (radius_nn _) (fun _ hz => mem_le (cut_in h hz))

omit [Fintype J] in
theorem cut_max (h : Split p A) (hl : 0 ≤ L) (hb : ∀ q, radius (cut p q A) ≤ L) :
    radius A ≤ L := by
  apply radius_le hl
  intro z hz
  obtain ⟨q,hq⟩ := cut_out h hz
  exact (mem_le hq).trans (hb q)

end
end CompoundTrace
