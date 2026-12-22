import Conjectures.MubayiRoot

/-! A stop consists of one root and its six leaves, with all pairs at the root. -/

namespace LiuMubayiNonjump.Canopy

open Finset

private def pairs : Finset (Fin 6 × Fin 6) := univ.filter fun p => p.1 < p.2

private lemma ordered {p : Fin 6 × Fin 6} (h : p ∈ pairs) : p.1 < p.2 :=
  (mem_filter.mp h).2

private def petals : Finset (Finset (Option (Fin 6))) :=
  pairs.image fun p => {none, some p.1, some p.2}

def leaf : Rooted where
  V := Option (Fin 6)
  ft := inferInstance
  de := inferInstance
  top := none
  edges := petals
  uniform := Unif3_image_triple pairs (fun _ => none) (fun p => some p.1)
    (fun p => some p.2) (by simp) (by simp)
    (fun _ h => by simp [(ordered h).ne])

private theorem pair_sum (z : Fin 6 → ℝ) :
    2 * (∑ p ∈ pairs, z p.1 * z p.2) =
      (∑ i, z i)^2 - ∑ i, z i ^ 2 := by
  let f : Fin 6 → Fin 6 → ℝ := fun i j => if i < j then z i * z j else 0
  have eq (i j : Fin 6) : z i*z j = f i j + f j i + (if i=j then z i^2 else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f, h, h.ne, h.asymm]
    · subst j
      simp [f, sq]
    · simp [f, h, h.ne', h.asymm, mul_comm]
  have cross : (∑ i, z i)^2 = (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) + ∑ i, z i^2 := by
    rw [sq, sum_mul_sum]
    simp_rw [eq, sum_add_distrib]
    simp
  rw [← sum_comm (f := f)] at cross
  rw [pairs, sum_filter, Fintype.sum_prod_type]
  change 2 * (∑ i, ∑ j, f i j) = _
  linarith

private theorem petals_pol (w : Option (Fin 6) → ℝ) :
    Pol petals w = w none / 2 * ((∑ i, w (some i))^2 - ∑ i, w (some i)^2) := by
  have inj : ∀ p ∈ pairs, ∀ q ∈ pairs,
      ({none, some p.1, some p.2} : Finset (Option (Fin 6))) =
      {none, some q.1, some q.2} → p = q := by
    intro p hp q hq eq
    have lt := ordered hp
    have gt := ordered hq
    have a : some p.1 ∈ ({none, some q.1, some q.2} : Finset (Option (Fin 6))) :=
      eq ▸ (by simp)
    have b : some p.2 ∈ ({none, some q.1, some q.2} : Finset (Option (Fin 6))) :=
      eq ▸ (by simp)
    simp at a b
    exact Prod.ext (by omega) (by omega)
  rw [petals, Pol_image_triple pairs (fun _ => none) (fun p => some p.1)
    (fun p => some p.2) w (by simp) (by simp)
    (fun _ h => by simp [(ordered h).ne]) inj]
  simp_rw [mul_assoc, ← mul_sum]
  rw [← pair_sum (fun i => w (some i))]
  ring

theorem leaf_realizes : Realizes .stop leaf := by
  constructor
  · intro w hw
    change Option (Fin 6) → ℝ at w
    change w ∈ Simp (Option (Fin 6)) at hw
    change Feasible .stop (w none) (Pol petals w)
    have m := hw.2
    rw [Fintype.sum_option] at m
    have s : (∑ i, w (some i)) = 1 - w none := by linarith
    have nonneg := sum_nonneg (s := univ) (fun i _ => hw.1 (some i))
    rw [Feasible]
    refine ⟨hw.1 _, by linarith, Pol_nonneg _ _ hw.1, ?_⟩
    have cs : (∑ i, w (some i))^2 ≤ 6 * ∑ i, w (some i)^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun i => w (some i))
    rw [petals_pol, H, ← s]
    nlinarith only [mul_le_mul_of_nonneg_left cs (hw.1 none)]
  · intro t v h
    rw [Feasible] at h
    obtain ⟨ht, ht', -, hv⟩ := h
    let w : Option (Fin 6) → ℝ := fun i => i.elim t (fun _ => (1-t)/6)
    refine ⟨w, ?_, rfl, hv.trans_eq ?_⟩
    · change w ∈ Simp (Option (Fin 6))
      constructor
      · rintro (_|i) <;> simp [w] <;> linarith
      · rw [Fintype.sum_option]
        simp [w]
        ring
    · change H t = Pol petals w
      rw [petals_pol]
      simp [H, w]
      ring

end LiuMubayiNonjump.Canopy
