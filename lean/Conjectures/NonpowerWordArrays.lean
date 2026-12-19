import Conjectures.NonpowerWordStability

/-! Finite arrays and the discrepancy caused by the wrap at the last phase. -/

namespace FerayNonpower

open Finset
open scoped Classical
noncomputable section

variable {I C V : Type*} [Fintype I] [Fintype C] [Fintype V]

/-- Uniform empirical distribution of the rows. -/
def empirical (a : V → I → C) (x : I → C) : ℝ :=
  (∑ v, if a v = x then (1 : ℝ) else 0) / Fintype.card V

omit [Fintype C] in
theorem empirical_nonneg (a : V → I → C) (x : I → C) : 0 ≤ empirical a x :=
  div_nonneg (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (Nat.cast_nonneg _)

theorem empirical_total [Nonempty V] (a : V → I → C) : totalMass (empirical a) = 1 := by
  unfold totalMass empirical
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp [Fintype.card_ne_zero]

theorem empirical_cylinder (a : V → I → C) (x : I → C) (s : Finset I) :
    cylinder (empirical a) x s =
      (∑ v, if ∀ i ∈ s, a v i = x i then (1 : ℝ) else 0) / Fintype.card V := by
  unfold cylinder empirical
  have pull (P : Prop) [Decidable P] (a b : ℝ) : (if P then a * b else 0) =
      (if P then a else 0) * b := by simp [ite_mul]
  simp only [div_eq_mul_inv, pull, ← sum_mul]
  congr 1
  have expand (y : I → C) :
      (if ∀ i ∈ s, y i = x i then ∑ v, if a v = y then (1 : ℝ) else 0 else 0) =
        ∑ v, if a v = y then (if ∀ i ∈ s, y i = x i then (1 : ℝ) else 0) else 0 := by
    by_cases h : ∀ i ∈ s, y i = x i
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, ite_self, sum_const_zero]
  simp only [expand]
  rw [sum_comm]
  simp

/-- A block test need only fail at an exceptional set for its own letter. -/
def Admissible (a : V → I → C) (w : I → Bool) (step : Equiv.Perm I)
    (g : Bool → Equiv.Perm V) (B : ℕ) : Prop :=
  ∀ b, ∃ E : Finset V, E.card ≤ B ∧
    ∀ v ∉ E, ∀ i, w i = b → a v i = a (g b v) (step i)

omit [Fintype I] [Fintype C] in
private theorem event_difference (f h : V → Prop) [DecidablePred f] [DecidablePred h]
    (E : Finset V)
    (he : ∀ v ∉ E, f v ↔ h v) :
    |(∑ v, if f v then (1 : ℝ) else 0) - (∑ v, if h v then (1 : ℝ) else 0)| ≤ E.card := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v, if v ∈ E then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro v _
      by_cases hv : v ∈ E
      · by_cases hf : f v <;> by_cases hh : h v <;> simp [hv, hf, hh]
      · simp [hv, he v hv]
    _ = E.card := by simp

theorem nearMatches_of_admissible {a : V → I → C} {w : I → Bool} {step : Equiv.Perm I}
    {g : Bool → Equiv.Perm V} {B : ℕ} (h : Admissible a w step g B) :
    NearMatches (empirical a) w step ((B : ℝ) / Fintype.card V) := by
  intro x s b
  obtain ⟨E,hcard,he⟩ := h b
  let t := s.filter fun i => w i = b
  let f := fun v => ∀ i ∈ t, a v i = x i
  let h' := fun v => ∀ j ∈ t.map step.toEmbedding, a v j = (x ∘ step.symm) j
  have same (v : V) (hv : v ∉ E) : f v ↔ h' (g b v) := by
    simp only [f, h', Finset.forall_mem_map, Function.comp, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [he v hv i (mem_filter.mp hi).2]
  have bound := event_difference (fun v => ∀ i ∈ t, a v i = x i) (fun v => h' (g b v)) E same
  have perm := Equiv.sum_comp (g b) (fun v => if h' v then (1 : ℝ) else 0)
  rw [empirical_cylinder, empirical_cylinder, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← perm]
  exact bound.trans (Nat.cast_le.mpr hcard)

section Word

open scoped Fin.NatCast
variable {n : ℕ} [NeZero n]

/-- P k is the product of the first k letters in order of application.
Evaluation of the whole word uses k = n. -/
def prefixPerm (w : Fin n → Bool) (g : Bool → Equiv.Perm V) : ℕ → Equiv.Perm V
  | 0 => 1
  | k + 1 => g (w k) * prefixPerm w g k

/-- At each phase, pull the coloring back along its prefix permutation. -/
def phaseArray (w : Fin n → Bool) (g : Bool → Equiv.Perm V) (c : V → C) (v : V) (i : Fin n) : C :=
  c ((prefixPerm w g i.val).symm v)

omit [Fintype C] [Fintype V] in
theorem phaseArray_zero (w : Fin n → Bool) (g : Bool → Equiv.Perm V) (c : V → C) (v : V) :
    phaseArray w g c v 0 = c v := by
  rfl

omit [Fintype C] [Fintype V] in
theorem phaseArray_admissible (w : Fin n → Bool) (g : Bool → Equiv.Perm V) (c : V → C)
    (E : Finset V) (hc : ∀ x ∉ E, c (prefixPerm w g n x) = c x) :
    Admissible (phaseArray w g c) w (finRotate n) g E.card := by
  intro b
  refine ⟨E.map (prefixPerm w g (n - 1)).toEmbedding, (card_map _).le, ?_⟩
  intro v hv i hi
  let x := (prefixPerm w g i.val).symm v
  have e : prefixPerm w g (i.val + 1) x = g b v := by
    rw [prefixPerm, Fin.cast_val_eq_self, hi, Equiv.Perm.mul_apply]
    exact congrArg (g b) ((prefixPerm w g i.val).apply_symm_apply v)
  have step : finRotate n i = ((i.val + 1 : ℕ) : Fin n) := by
    rw [finRotate_apply, Nat.cast_add, Fin.cast_val_eq_self, Nat.cast_one]
  change c x = c ((prefixPerm w g (finRotate n i).val).symm (g b v))
  rw [step, ← e]
  rcases Nat.lt_or_eq_of_le i.isLt with hl | hl
  · rw [Fin.val_natCast, Nat.mod_eq_of_lt hl, Equiv.symm_apply_apply]
  · have hx : x ∉ E := by
      intro hm
      apply hv
      refine mem_map.mpr ⟨x,hm,?_⟩
      rw [show n - 1 = i.val by omega, Equiv.toEmbedding_apply]
      exact (prefixPerm w g i.val).apply_symm_apply v
    rw [show i.val + 1 = n from hl, Fin.natCast_self, Fin.val_zero]
    exact (hc x hx).symm

/-- The product in the distance uses the empirical color frequencies of c itself. -/
theorem phaseArray_distance (w : Fin n → Bool) (g : Bool → Equiv.Perm V) (c : V → C) :
    phaseDistance (empirical (phaseArray w g c)) 0 =
      (∑ x : Fin n → C, |empirical (phaseArray w g c) x -
        ∏ i : Fin n, ((∑ v, if c v = x i then (1 : ℝ) else 0) / Fintype.card V)|) / 2 := by
  unfold phaseDistance
  simp only [empirical_cylinder, mem_singleton, forall_eq, phaseArray_zero]
  congr!

/-- The threshold depends on the word, the alphabet and the tolerance only.
It is uniform in the degree, the permutations, the coloring and its exceptional set. -/
theorem phaseArray_stability [Nonempty C] {w : Fin n → Bool} (hw : NonPower w) {ε : ℝ}
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X : Type*} [Fintype X] [Nonempty X]
      (g : Bool → Equiv.Perm X) (c : X → C) (E : Finset X),
      (∀ x ∉ E, c (prefixPerm w g n x) = c x) →
      (E.card : ℝ) / Fintype.card X ≤ δ →
      deficit (empirical (phaseArray w g c)) (w ∘ (finRotate n).symm) ≤ δ →
      phaseDistance (empirical (phaseArray w g c)) 0 < ε := by
  obtain ⟨δ,hδ,hs⟩ := phase_stability (C := C) hw he
  refine ⟨δ,hδ,?_⟩
  intro X _ _ g c E hc hE hd
  apply hs _ (empirical_total _) (empirical_nonneg _) hd
  intro x s b
  exact (nearMatches_of_admissible (phaseArray_admissible w g c E hc) x s b).trans hE

end Word

end
end FerayNonpower
