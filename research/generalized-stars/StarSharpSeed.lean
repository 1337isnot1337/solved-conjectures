import StarSharpWidth
import StarSharpMarch

/-! # Starting the reciprocal product and controlling its denominators -/

namespace Stars.Extras.Sharp
variable {q j h n s : ℕ}

private theorem excess {E : ℕ} (st : Step q j h n s) (wide : Wide q j h n s)
    (hs : 2 ≤ s) (many : n = h+q+j+E) (lo : q ≤ 3*j) : E+2 ≤ 2*s := by
  by_cases small : E ≤ 1
  · omega
  have width := (wide st.hj (by omega) hs).2 (by omega)
  have heavy := st.heavy
  rw [show n-(h+q+j) = E by omega, show n-h = q+j+E by omega] at heavy
  by_contra! big
  linarith only [heavy, Nat.mul_le_mul_right (E+1) width, Nat.mul_le_mul_left s lo,
    Nat.mul_le_mul_left (2*j) (show 2*s ≤ E+1 by omega), hs]

private theorem seed_row (st : Step q j h n s) (wide : Wide q j h n s)
    (hm : j = q/3) : j*num q j h n s ≤ q*den h s := by
  by_cases one : s = 1
  · subst s; exact single st
  have ps := st.ps
  have hs : 2 ≤ s := by omega
  have hj := st.hj
  obtain ⟨short,long⟩ := wide hj (by omega) hs
  let E := n-(h+q+j)
  have many := st.many
  have eq : n = h+q+j+E := by unfold E; omega
  have heavy := st.heavy
  rw [show n-h = q+j+E by omega] at heavy
  unfold num den
  change j*(s*n+E) ≤ _
  rw [eq]
  by_cases small : E ≤ 1
  · have low : 2*j+1 ≤ h := by omega
    linarith only [Nat.mul_le_mul_left (j*(s+1)) small, Nat.mul_le_mul_left j ps,
      Nat.mul_le_mul_left (2*j*s) low, Nat.mul_le_mul_left (s*h) (show 3*j ≤ q by omega),
      Nat.mul_le_mul_left s (Nat.mul_le_mul_left (q-3*j) (show j ≤ h by omega)),
      congrArg (fun x => x*(s*h)) (show q-3*j+3*j=q by omega),
      congrArg (fun x => x*(s*j)) (show q-3*j+3*j=q by omega)]
  have width := long (by omega)
  rcases eq_or_lt_of_le (show 3*j ≤ q by omega) with rfl | gap
  · have cap := excess st wide hs eq le_rfl
    linarith only [Nat.mul_le_mul_left (j*(s+1)) cap, Nat.mul_le_mul_left (2*j*s) width,
      Nat.zero_le j]
  have cap : 2*j*(E+1)+s ≤ s*(q+j) := by
    linarith only [heavy, Nat.mul_le_mul_right (E+1) width]
  have slack := Nat.mul_le_mul_left (s*(2*j+1)) (show 3*j+1 ≤ q by omega)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le gap.le
  subst q
  linarith only [Nat.mul_le_mul_left (s+1) cap, Nat.mul_le_mul_left (2*s*(2*j+t)) width,
    slack, Nat.zero_le (s*s), Nat.zero_le j, Nat.zero_le s,
    Nat.mul_le_mul_left (t*s) hs]

theorem seed (hq : 12 ≤ q) (hm : j = q/3) : Level Wide q j q (q-j) := by
  have fill : j+(q-j)=q := by omega
  constructor
  · unfold Gain; linarith only [congrArg (fun b => q*b) fill]
  intro h n s path
  induction path with
  | base => omega
  | mono fit extra child score prior ih =>
    exact (ih hm fill).weaken (positive_num (by omega) child) score
  | @row j h n s h' n' s' st wide =>
    unfold Gain
    linarith only [seed_row st wide hm, congrArg (fun b => num q j h n s*b) fill]

/-- At s ≥ 2, the first range uses E ≤ 2s−2.
Once 1+x ≤ 2, the integer excess improves to E ≤ s−2. -/
theorem cost {a : ℕ} (hq : 12 ≤ q) (lo : q ≤ 3*j) (st : Step q j h n s)
    (wide : Wide q j h n s) (hs : 2 ≤ s)
    (mode : a = 3 ∨ a = 0 ∧ num q j h n s ≤ 2*den h s) :
    2*num q j h n s ≤ 2*den h s + (q+j+a)*s^2 := by
  let E := n-(h+q+j)
  have many := st.many
  have eq : n = h+q+j+E := by unfold E; omega
  have heavy := st.heavy
  rw [show n-h = q+j+E by omega] at heavy
  have big := excess st wide hs eq lo
  unfold num den at mode ⊢
  change 2*(s*n+E) ≤ _
  rw [eq]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 3 ≤ q+j by omega)
  rw [Nat.add_assoc h q j,hr]
  rcases mode with rfl | ⟨rfl,small⟩
  · have cap : E ≤ 2+2*t := by omega
    apply le_trans (Nat.mul_le_mul_left 2
      (add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left cap _)) cap))
    ring_nf; omega
  have cap : E ≤ t := by
    by_contra! gt
    change (2+t)*n+E ≤ _ at small
    linarith only [heavy, small, Nat.mul_le_mul_left h (show t+2 ≤ E+1 by omega),
      congrArg (fun b => (2+t)*b) eq, show 0 < E by omega]
  apply le_trans (Nat.mul_le_mul_left 2
    (add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left cap _)) cap))
  ring_nf; omega

end Stars.Extras.Sharp
