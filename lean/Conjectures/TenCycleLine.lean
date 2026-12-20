import Conjectures.TenCycleSlope

/-! Affine lines with an integer parameter and vector intercepts and slopes. -/

namespace DukeErdosRodlTenCycles.Sample

open Finset

abbrev Ground (k r T : ℕ) := Fin r × Vec k (2*T)

variable {k M T r : ℕ}

abbrev Beam (T : ℕ) (S : Finset (Vec k M)) := Vec k T × ↥S

variable {S : Finset (Vec k M)} (ht : r*M ≤ T)

/-- The line with intercept `L.1` and slope `L.2`, evaluated at time `i`. -/
def visit (ht : r*M ≤ T) (L : Beam T S) (i : Fin r) : Ground k r T :=
  (i, fun j => ⟨(L.1 j).val + i.val * (L.2.val j).val, by
    have bound := (Nat.mul_le_mul i.isLt.le (L.2.val j).isLt.le).trans ht
    have := (L.1 j).isLt
    omega⟩)

def linePts (L : Beam T S) : Finset (Ground k r T) :=
  univ.image (visit ht L)

variable {L K : Beam T S} {a b : Ground k r T}

theorem line_size (L : Beam T S) : (linePts ht L).card = r := by
  rw [linePts, card_image_of_injective, card_univ, Fintype.card_fin]
  exact fun _ _ e => congrArg Prod.fst e

variable {ht}

theorem value (ha : a ∈ linePts ht L) (j : Fin k) :
    (a.2 j).val = (L.1 j).val + a.1.val * (L.2.val j).val := by
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  rfl

theorem time_ne (ha : a ∈ linePts ht L) (hb : b ∈ linePts ht L) (hne : a ≠ b) :
    a.1.val ≠ b.1.val := by
  intro eq
  apply hne
  refine Prod.ext (Fin.ext eq) (funext fun j => Fin.ext ?_)
  rw [value ha, value hb, eq]

theorem same_beam (ha : a ∈ linePts ht L) (ha' : a ∈ linePts ht K)
    (eq : L.2.val = K.2.val) : L = K := by
  refine Prod.ext (funext fun j => Fin.ext ?_) (Subtype.ext eq)
  have e := (value ha j).symm.trans (value ha' j)
  rw [eq] at e
  exact Nat.add_right_cancel e

theorem difference (ha : a ∈ linePts ht L) (hb : b ∈ linePts ht L)
    (lt : a.1.val < b.1.val) (j : Fin k) :
    (a.2 j).val + (b.1.val-a.1.val) * (L.2.val j).val = (b.2 j).val := by
  rw [value ha, value hb, add_assoc, ← add_mul, Nat.add_sub_of_le lt.le]

private theorem ordered_linear (ha : a ∈ linePts ht L) (hb : b ∈ linePts ht L)
    (ha' : a ∈ linePts ht K) (hb' : b ∈ linePts ht K)
    (lt : a.1.val < b.1.val) : L = K := by
  apply same_beam ha ha'
  funext j
  apply Fin.ext
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt lt)
  exact Nat.add_left_cancel ((difference ha hb lt j).trans (difference ha' hb' lt j).symm)

theorem line_linear (hne : a ≠ b) (ha : a ∈ linePts ht L) (hb : b ∈ linePts ht L)
    (ha' : a ∈ linePts ht K) (hb' : b ∈ linePts ht K) : L = K := by
  rcases lt_or_gt_of_ne (time_ne ha hb hne) with lt | gt
  · exact ordered_linear ha hb ha' hb' lt
  · exact ordered_linear hb ha hb' ha' gt

theorem line_degree (ht : r*M ≤ T) (S : Finset (Vec k M)) (a : Ground k r T) :
    (univ.filter (fun L : Beam T S => a ∈ linePts ht L)).card ≤ S.card := by
  rw [← Fintype.card_coe S, ← card_univ]
  apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
  intro L hL K hK e
  exact same_beam (mem_filter.mp hL).2 (mem_filter.mp hK).2 (congrArg Subtype.val e)

end DukeErdosRodlTenCycles.Sample
