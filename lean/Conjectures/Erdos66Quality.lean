module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Quality.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Factory
public import Conjectures.Erdos66Word
public import Conjectures.Erdos66Compact

/-! Each width chooses its own accuracy, independently of the schedule.
    Every fixed accuracy and cost target is attained for all larger widths. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66
open Remote Digit

def precision (d : ℕ) := exp (-((2:ℝ)^(512*d))) / 4

theorem precision_pos (d : ℕ) : 0 < precision d := by unfold precision; positivity
theorem precision_le (d : ℕ) : precision d ≤ exp (-((2:ℝ)^(512*d))) :=
  div_le_self (exp_pos _).le (by norm_num)
theorem precision_lt (d : ℕ) : precision d < 1/2 := by
  have h : exp (-((2:ℝ)^(512*d))) ≤ 1 := exp_le_one_iff.mpr (by simp)
  unfold precision
  linarith

theorem precision_anti : Antitone precision := by
  intro a b hab
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hab)))) (by norm_num)

theorem Digit.Tile.Good.relax {q : ℕ} {A : Tile q} {δ δ' C C' : ℝ}
    (h : A.Good δ C) (hδ : δ ≤ δ') (hc : C ≤ C') : A.Good δ' C' where
  lo := h.lo
  hi := h.hi.trans hc
  det := h.det
  edge := h.edge
  flat t ht := (h.flat t ht).trans (mul_le_mul_of_nonneg_right hδ (A.table A).mean_nonneg)
  repeats t ht := (h.repeats t ht).trans (mul_le_mul_of_nonneg_right hδ (A.table A).mean_nonneg)
  records := h.records.trans (mul_le_mul_of_nonneg_right hδ
    (log_nonneg (by exact_mod_cast (show 1 ≤ q from A.pos))))

namespace Word

def fiber (W : Word) (a : ℕ) := W.D.filter (fun x ↦ W.code x = W.code a)

theorem fiber_sub (W : Word) (a : ℕ) : W.fiber a ⊆ W.D := filter_subset _ _

theorem mem_fiber (W : Word) (a x : ℕ) :
    x ∈ W.fiber a ↔ x ∈ W.D ∧ W.code x = W.code a := mem_filter

def cost (W : Word) := log (log W.q)
def coarse (W : Word) := W.cost * (log W.q)^3
def fine (W : Word) := 20 * W.cost^2

structure Tested (W : Word) (P : Finset ℕ) : Prop where
  full : CyclicBound W.q P W.D (W.coarse * (1+(P.card:ℝ)/√(W.q:ℝ)))
  label : ∀ a, CyclicBound W.q P (W.fiber a)
    (W.fine + 20*((P.card:ℝ)/√(W.q:ℝ)/(hashSize W.q:ℝ)))

structure Quality (W : Word) (d : ℕ) (S : Finset (Finset ℕ)) : Prop where
  core : W.tile.Good (precision d) W.cost
  old : ∀ P ∈ S, W.Tested P

theorem Quality.weaken {W : Word} {d d' : ℕ} {S : Finset (Finset ℕ)}
    (h : W.Quality d S) (hd : d' ≤ d) : W.Quality d' S :=
  ⟨h.core.relax (precision_anti hd) le_rfl,h.old⟩

end Word

def Admissible (q : ℕ) (S : Finset (Finset ℕ)) : Prop :=
  (S.card:ℝ) ≤ (log q)^5 ∧ ∀ P ∈ S, P ⊆ range q

theorem quality_eventually (hf : FiniteInput) (d : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ S, Admissible (2^w) S →
      ∃ W : Word, W.q = 2^w ∧ W.Quality d S := by
  obtain ⟨C,_,hC⟩ := hf (precision d) (precision_pos d) (precision_lt d)
  have hp : Tendsto (fun w : ℕ ↦ (2:ℕ)^w) atTop atTop :=
    tendsto_atTop_mono (fun w ↦ ((show w < (2:ℕ)^w from Nat.lt_two_pow_self)).le) tendsto_id
  filter_upwards [hp.eventually hC, hp.eventually
    (loglog_nat_atTop.eventually (eventually_ge_atTop C))] with w hw hcost
  intro S hs
  obtain ⟨A,ha,hfull,hlabel⟩ := hw S hs.1 hs.2
  let W : Word := ⟨2^w,A.modulo,A.periodic_modulo⟩
  refine ⟨W,rfl,ha.modulo.relax le_rfl hcost,?_⟩
  intro P hP
  constructor
  · have hl : 0 ≤ log ((2^w : ℕ) : ℝ) :=
      log_nonneg (by exact_mod_cast (show 1 ≤ (2:ℕ)^w by exact A.pos))
    exact (hfull P hP).weaken (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcost (pow_nonneg hl _)) (by positivity))
  · intro a
    have he : W.fiber a = A.D.filter (fun x ↦ A.τ x = A.modulo.τ a) := by
      refine filter_congr fun x hx ↦ ?_
      change (A.modulo.τ x).val = (A.modulo.τ a).val ↔ _
      rw [A.modulo_eq hx, Fin.val_inj]
    rw [he]
    exact hlabel P hP _

structure Supply where
  threshold : ℕ → ℕ
  select : ℕ → Finset (Finset ℕ) → Word
  radix : ∀ w S, (select w S).q = 2^w
  quality : ∀ d w, threshold d ≤ w → ∀ S, Admissible (2^w) S → (select w S).Quality d S

theorem supply_exists (hf : FiniteInput) : Nonempty Supply := by
  obtain ⟨k,hk,hk'⟩ := choose_slow (quality_eventually hf)
  let Works (w : ℕ) (S : Finset (Finset ℕ)) :=
    ∃ W : Word, W.q = 2^w ∧ W.Quality (k w) S
  let select := fun w S ↦ if h : Works w S then h.choose else Word.free w
  have hselect (w S) : (select w S).q = 2^w := by
    unfold select
    split_ifs with h
    · exact h.choose_spec.1
    · rfl
  have he (d : ℕ) := eventually_atTop.mp (hk'.and (hk.eventually (eventually_ge_atTop d)))
  choose T hT using he
  refine ⟨⟨T,select,hselect,?_⟩⟩
  intro d w hw S hS
  obtain ⟨hne,hge⟩ := hT d w hw
  have h : Works w S := hne S hS
  rw [show select w S = h.choose by unfold select; rw [dite_eq_left h]]
  exact h.choose_spec.2.weaken hge

end Erdos66
