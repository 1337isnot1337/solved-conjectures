import Conjectures.CillerueloQuasiSidon.StageCycle
import Mathlib.Tactic

/-!
# The schedule of generations from a valid family of states

`CycleData C E0`: a predicate `Valid` on pairs (generation, state), true at the start (with ready
stages of the starting state at every level), supplying the parameters `GenCur.Free` of the step
of every valid state (at quality `E0 + e`), and preserved by `GenCur.IsNext`.
`CycleData.schedule` is the `GenerationSchedule C` it gives, and `CycleData.goal` the goal.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The data of a family of valid states, one for every generation. -/
structure CycleData (C : ℝ) (E0 : ℕ) where
  Valid : ℕ → GenCur → Prop
  /-- the choices made for the parameters of the step (what `next` may use of them) -/
  Spec : ∀ (e : ℕ) (c : GenCur), c.Free C (E0 + e) → Prop
  start : ∃ c, Valid 0 c ∧ ∀ H : ℕ, ∃ (j : ℕ) (bs w : Stage), c.Ready j bs w ∧ H ≤ w.h
  free : ∀ e c, Valid e c → ∃ f : c.Free C (E0 + e), Spec e c f
  next : ∀ e c (f : c.Free C (E0 + e)) c', Valid e c → Spec e c f → c.IsNext f c' →
    Valid (e + 1) c'

namespace CycleData

variable {C : ℝ} {E0 : ℕ} (D : CycleData C E0)

/-- The parameters chosen for a valid state. -/
noncomputable def par (e : ℕ) (c : GenCur) (h : D.Valid e c) : c.Free C (E0 + e) :=
  Classical.choose (D.free e c h)

lemma par_spec (e : ℕ) (c : GenCur) (h : D.Valid e c) : D.Spec e c (D.par e c h) :=
  Classical.choose_spec (D.free e c h)

/-- The next state. -/
noncomputable def nxt (e : ℕ) (c : GenCur) (h : D.Valid e c) : GenCur :=
  (c.exists_next (D.par e c h)).choose

lemma nxt_isNext (e : ℕ) (c : GenCur) (h : D.Valid e c) : c.IsNext (D.par e c h) (D.nxt e c h) :=
  (c.exists_next (D.par e c h)).choose_spec.1

lemma valid_nxt (e : ℕ) (c : GenCur) (h : D.Valid e c) : D.Valid (e + 1) (D.nxt e c h) :=
  D.next e c (D.par e c h) _ h (D.par_spec e c h) (D.nxt_isNext e c h)

/-- The level above which a ready stage of the state can be continued. -/
noncomputable def thr (e : ℕ) (c : GenCur) (h : D.Valid e c) : ℕ :=
  (c.exists_next (D.par e c h)).choose_spec.2.choose

/-- The stages from which generation `e` starts: the exchange of a ready stage of a valid state
above its threshold. -/
def Good (e : ℕ) (s : Stage) : Prop :=
  ∃ (c : GenCur) (h : D.Valid e c) (j : ℕ) (bs w : Stage), c.Ready j bs w ∧ s = w.swap02 ∧
    D.thr e c h ≤ w.h

/-- **The schedule of generations.** -/
noncomputable def schedule : GenerationSchedule C :=
  GenerationSchedule.ofPaths D.Good
    (by
      obtain ⟨c, hc, hr⟩ := D.start
      obtain ⟨j, bs, w, hw, hh⟩ := hr (D.thr 0 c hc)
      exact ⟨w.swap02, c, hc, j, bs, w, hw, rfl, hh⟩)
    (by
      rintro e s ⟨c, h, j, bs, w, hw, rfl, hthr⟩
      have hspec := (c.exists_next (D.par e c h)).choose_spec.2.choose_spec
      obtain ⟨b, w', hlev, hr', hp⟩ := hspec (D.thr (e + 1) (D.nxt e c h) (D.valid_nxt e c h)) j bs w
        hw hthr
      exact ⟨w'.swap02, (hp.mono le_rfl (by omega)), D.nxt e c h, D.valid_nxt e c h, 2, b, w', hr',
        rfl, by omega⟩)

/-- **The goal from a family of valid states.** -/
theorem goal {C : ℝ} {E0 : ℕ} (D : CycleData C E0) : Goal := goal_of_schedule D.schedule

end CycleData


end CillerueloQuasiSidon
