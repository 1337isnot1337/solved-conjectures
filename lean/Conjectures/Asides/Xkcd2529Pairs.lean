import Conjectures.Asides.Xkcd2529EdgeCases

/-! # Recurrences for a single arm, a pair and the whole walk -/

namespace MarbleWalk.Sweep.Track
noncomputable section
variable (g : Track) (e f : ℕ → Tile) {r l : ℕ}

private theorem killed {a b c d : Series} (h : a*c = 0) :
    a*b*(c*d) = 0 := by rw [mul_mul_mul_comm,h,zero_mul]

private theorem meet (s t : Finset ℕ) (i : ℕ) :
    g.F s e i * g.F t f i = 0 := by
  rw [expand,expand _ t f]
  exact killed (g.W_nil i)

private theorem sameA (r l : ℕ) : g.A e r l * g.A f r l = 0 := g.meet _ _ _ _ _
private theorem sameJ (r l : ℕ) : g.J e r l * g.J f r l = 0 := g.meet _ _ _ _ _

private theorem push₁ (h : l+3 ≤ r) :
    g.front e r l * g.A f r (l+1) =
    liftT (e l)*g.A f r (l+1) + g.E l (l+2)*(g.J e r (l+1)*g.A f r (l+1)) := by
  have t : g.E l (l+3) * g.A f r (l+1) = 0 := g.starts _ _ _ (long₁ g l)
  rw [front_eq g _ h,add_mul,add_mul,add_mul,mul_assoc,sameA,mul_zero,zero_add,
    mul_assoc,mul_right_comm (g.E l (l+3)),t,zero_mul,add_zero]

private theorem push₂ (h : l+3 ≤ r) :
    g.front e r l * g.J f r (l+1) =
    liftT (e l)*g.J f r (l+1) + g.E l (l+1)*(g.A e r (l+1)*g.J f r (l+1)) := by
  have t : g.E l (l+3) * g.J f r (l+1) = 0 := g.starts _ _ _ (long₂ g l)
  rw [front_eq g _ h,add_mul,add_mul,add_mul,mul_assoc,mul_assoc (g.E l (l+2)),sameJ,
    mul_zero,add_zero,mul_right_comm (g.E l (l+3)),t,zero_mul,add_zero]

private theorem push₃ (h : l+3 ≤ r) :
    g.E l (l+3) * g.front e r l * g.A f r (l+3) =
    g.E l (l+3)*liftT (e l)*g.A f r (l+3) := by
  have a : g.E l (l+3)*g.A e r (l+1) = 0 := g.starts _ _ _ (long₁ g l)
  have b : g.E l (l+3)*g.J e r (l+1) = 0 := g.starts _ _ _ (long₂ g l)
  rw [front_eq g _ h,mul_add,mul_add,mul_add,mul_left_comm (g.E l (l+3)) (g.E l (l+1)),
    mul_left_comm (g.E l (l+3)) (g.E l (l+2)),a,b,mul_zero,zero_add,mul_zero,zero_add,add_mul,
    ← mul_assoc (g.E l (l+3)) (g.E l (l+3)),mul_assoc _ (g.A e r (l+3)),sameA,
    mul_zero,add_zero]

theorem jump_eq (h : l+3 ≤ r) : g.J e r l = g.A e r (l+1) +
    g.L r l * liftT (e l) +
    g.W l * (g.W (l+1) * (g.E l (l+1) * g.E l (l+2))) * g.A e r (l+2) := by
  have a : g.L r l * g.A e r (l+1) = 0 := by
    rw [L,reverse g _ (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
    exact g.meet _ _ _ _ _
  have b : g.L r (l+1) * g.J e r (l+1) = 0 := by
    rw [L,reverse g _ (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
    exact g.meet _ _ _ _ _
  have c : g.L r l * g.E l (l+3) = 0 := by
    rw [L,reverse g _ (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),mul_comm]
    exact g.starts _ _ _ (long₁ g l)
  have d : g.W (l+1)*g.J e r (l+1) = g.W (l+1)*g.A e r (l+2) :=
    g.trim _ (by omega) _ (g.W_nil (l+1))
  rw [jump g e h,front_eq g _ h,mul_add,mul_add,mul_add,mul_left_comm (g.L r l) (g.E l (l+1)),
    a,mul_zero,zero_add,← mul_assoc (g.L r l) (g.E l (l+3)),c,zero_mul,add_zero,
    mul_left_comm (g.L r l) (g.E l (l+2)),link_eq g h]
  rw [mul_assoc (g.W l) _ (g.J e r (l+1)),add_mul,
    mul_assoc (g.E l (l+1)),d,mul_assoc (g.E l (l+2)) (g.L r (l+1)),b]
  ring

private theorem pair_half (h : l+3 ≤ r) :
    g.A e r l * g.J f r l = g.W l * (g.front e r l * g.A f r (l+1)) := by
  rw [jump g _ h,A_front g _ (by omega),mul_add,link_eq g h,← mul_assoc _ _ (g.front f r l),
    killed (g.W_nil l),zero_mul,add_zero,mul_assoc]

theorem pair_eq (h : l+3 ≤ r) : g.D e f r l =
    g.W l * (liftT (e l)*g.A f r (l+1) + liftT (f l)*g.A e r (l+1) +
      g.E l (l+2)*g.D e f r (l+1)) := by
  rw [D,pair_half g _ _ h,pair_half g _ _ h,push₁ g _ _ h,push₁ g _ _ h,D]
  ring

theorem root_eq (h : l+3 ≤ r) : g.root e f r l = g.W l *
    (liftT (e l) * g.front f r l +
     liftT (f l) * (g.E l (l+1)*g.A e r (l+1) + g.E l (l+2)*g.J e r (l+1) +
       g.E l (l+3)*g.A e r (l+3)) +
     (g.E l (l+1)*g.E l (l+2)) * g.D e f r (l+1)) := by
  rw [root,mul_assoc,front_eq g f h,mul_add (g.front e r l),mul_add (g.front e r l),
    mul_add (g.front e r l),
    mul_left_comm (g.front e r l) (g.E l (l+1)),push₁ g _ _ h,
    mul_left_comm (g.front e r l) (g.E l (l+2)),push₂ g _ _ h,
    ← mul_assoc (g.front e r l) (g.E l (l+3)),mul_comm (g.front e r l) (g.E l (l+3)),
    push₃ g _ _ h,front_eq g e h,D]
  ring

end
end MarbleWalk.Sweep.Track
