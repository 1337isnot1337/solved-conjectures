import Conjectures.CillerueloQuasiSidon.StageGenFree
import Conjectures.CillerueloQuasiSidon.StageSchedule
import Mathlib.Tactic

/-!
# The cycle of generations as a schedule

`GenCur` is the state of a generation (label prime `p`, plane `P`, options `q`, `Rd`, `R`, `lam`,
`A`, ...), `GenCur.Ready` the ready options stages with that state, `GenCur.Free C e c` the
hypotheses and free parameters of the step of generation `e` from `c` (`GenFree`), and
`GenCur.IsNext` the relation between `c`, those parameters and the state `c'` of the next
generation (the conclusions of `generation_step`).

`GenCur.exists_next` is `generation_step`: the next state `c'` does not depend on the stage or on
the extra waiting `Nw`. A `CycleData` is a predicate `Valid` on pairs (generation, state) which
holds at the start, supplies the parameters of every valid state and is preserved by `IsNext`.
`CycleData.schedule` is the `GenerationSchedule` it gives: a good stage of generation `e` is the
exchange of a ready stage of a valid state at a level above the threshold of that state; the
threshold of the next state is met by choosing the waiting `Nw` of the step against it.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

lemma Step0.mono {e e' : ℕ} {s t : Stage} (he : e ≤ e') (h : Step0 e' s t) : Step0 e s t := by
  obtain ⟨hh, R, hv, hi, hb⟩ := h
  refine ⟨hh, R, hv, hi, fun a b ha hb' h2 => (hb a b ha hb' h2).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ he)

lemma Path0.mono {C C' : ℝ} {e e' : ℕ} {s t : Stage} (hC : C ≤ C') (he : e ≤ e')
    (h : Path0 C e' s t) : Path0 C' e s t :=
  Relation.TransGen.mono (fun _ _ h => ⟨h.1.mono he, h.2.mono hC he⟩) _ _ h

end Stage

/-- The state of a generation. -/
structure GenCur where
  p : ℕ
  hp : Fact p.Prime
  a : ℕ
  P : ℕ
  M : ℕ
  Z : ℕ
  hP : Fact P.Prime
  d : ℕ → ℤ × ℤ
  W : ℕ
  n : ℕ
  K : ℕ
  ε : ℝ
  q : ℕ
  hq : Fact q.Prime
  Rd : ℕ
  R : ℕ
  k : ℕ
  lam : ZMod q
  A : ℕ → ℕ
  Hs : ℕ
  Nd : ℕ

/-- The ready options stages of the state `c`, of the label class `j` and with the steps `c.A`. -/
def GenCur.Ready (c : GenCur) (j : ℕ) (bs w : Stage) : Prop :=
  @ReadyStageOpt c.p c.a c.P c.M c.Z c.hP c.d c.W c.ε c.n j c.q c.Rd c.R c.k c.hq c.lam c.A bs w

/-- The free parameters and the hypotheses of the step from the state `c` at generation `e`. -/
abbrev GenCur.Free (C : ℝ) (e : ℕ) (c : GenCur) : Type :=
  @GenFree C e c.p c.a c.P c.M c.Z c.hp c.hP c.d c.W c.n c.K c.ε c.q c.Rd c.R c.k c.hq c.lam c.A
    c.Hs c.Nd

/-- The state `c'` is what the step with the parameters `f` leaves behind. -/
def GenCur.IsNext {C : ℝ} {e : ℕ} (c : GenCur) (f : c.Free C e) (c' : GenCur) : Prop :=
  letI := c.hp; letI := c.hP; letI := c.hq
  c'.p = f.L ∧ c'.a = f.a' ∧ c'.W = f.W' ∧ c'.n = f.m ∧ c'.K = f.Kn ∧ c'.ε = f.ε' ∧
    c'.k = f.kF ∧ c'.Hs = f.Hs₂ ∧ c'.Nd = f.Nd₂ ∧ c.P < c'.P ∧ f.Bd < c'.P ∧
    (haveI := c'.hP; SecPlane c'.P c'.M c'.Z c'.d c'.W c'.ε c'.Hs c'.Nd) ∧
    (haveI := c'.hP; ∀ i < c'.Nd, ∀ j < c'.Nd, i ≠ j →
      det2 (dirZ c'.P c'.d i) (dirZ c'.P c'.d j) ≠ 0) ∧
    c'.lam ≠ 0 ∧ OptSteps c'.q c'.R c'.k c'.A ∧ 2 * c'.q ≤ c'.Rd ∧ 256 * c'.R ^ 2 ≤ c'.Rd ∧
    c'.Rd ≤ 512 * c'.R ^ 2 ∧ c'.R ≤ c'.q ∧ 0 < c'.R ∧ c'.R = 4 * (c.p * c.P * c.R) ∧
    c'.Rd = 16 * c.p ^ 2 * c.P ^ 2 * c.Rd ∧ 64 * c'.R ^ 2 < c'.q ∧
    (∀ r < c'.k, 8 * c'.R < c'.A r ∧ c'.A r ≤ 32 * c'.R ∧ (c'.A r).Prime)

/-- **One generation in terms of states.** -/
theorem GenCur.exists_next {C : ℝ} {e : ℕ} (c : GenCur) (f : c.Free C e) :
    ∃ c' : GenCur, c.IsNext f c' ∧ ∃ H : ℕ, ∀ (Nw j : ℕ) (bs s : Stage), c.Ready j bs s →
      H ≤ s.h → ∃ b w : Stage, s.h + Nw ≤ w.h ∧ c'.Ready 2 b w ∧
        Stage.Path0 C e s.swap02 w.swap02 := by
  have := c.hp
  have := c.hP
  have := c.hq
  obtain ⟨P', M', Z', d', hP', q', hq', Rd', R1, lam', A', h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, H, hH⟩ := GenFree.step f
  refine ⟨⟨f.L, f.instL, f.a', P', M', Z', ⟨hP'⟩, d', f.W', f.m, f.Kn, f.ε', q', ⟨hq'⟩, Rd', R1,
    f.kF, lam', A', f.Hs₂, f.Nd₂⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, lt_of_le_of_lt (le_max_left _ _) h1,
    lt_of_le_of_lt (le_max_right _ _) h1, h2, h3, h4, h5,
    h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, H, fun Nw j bs s hs hs' => ?_⟩
  obtain ⟨b, w, hw1, hw2, hw3⟩ := hH Nw j bs s hs hs'
  exact ⟨b, w, hw1, hw2, hw3⟩

end CillerueloQuasiSidon
