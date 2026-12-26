import Conjectures.CillerueloQuasiSidon.StageSwap02Def
import Mathlib.Tactic

/-!
# Marks and digits of the exchanged stage `Stage.swap02`
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

variable (s : Stage)

/-- The permutation of the choices that goes with `swap02`. -/
def swapFin02 : Equiv.Perm (Fin s.T) := Equiv.swap ⟨0, by have := s.three_le_T; omega⟩
  ⟨2, by have := s.three_le_T; omega⟩

lemma swapFin02_val (k : Fin s.T) : (s.swapFin02 k).val = sw k.val :=
  (Fin.val_injective.swap_apply _ _ _).symm

lemma swapFin02_swapFin02 (k : Fin s.T) : s.swapFin02 (s.swapFin02 k) = k :=
  Equiv.swap_apply_self _ _ _

/-- The mark of `s` corresponding to a mark of `s.swap02`. -/
def unswap02 (m : s.swap02.Mk) : s.Mk :=
  (m.1, m.2.1, m.2.2.1, m.2.2.2.1, fun k => m.2.2.2.2 (s.swapFin02 k))

/-- The mark of `s.swap02` corresponding to a mark of `s`. -/
def reswap02 (m : s.Mk) : s.swap02.Mk :=
  (m.1, m.2.1, m.2.2.1, m.2.2.2.1, fun k => m.2.2.2.2 (s.swapFin02 k))

lemma unswap02_reswap02 (m : s.Mk) : s.unswap02 (s.reswap02 m) = m := by
  unfold unswap02 reswap02
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k => ?_))))
  exact congrArg m.2.2.2.2 (s.swapFin02_swapFin02 k)

lemma reswap02_unswap02 (m : s.swap02.Mk) : s.reswap02 (s.unswap02 m) = m := by
  unfold unswap02 reswap02
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k => ?_))))
  exact congrArg m.2.2.2.2 (s.swapFin02_swapFin02 k)

/-- The marks of `s.swap02` and `s` correspond. -/
def mkEquiv02 : s.swap02.Mk ≃ s.Mk where
  toFun := s.unswap02
  invFun := s.reswap02
  left_inv := s.reswap02_unswap02
  right_inv := s.unswap02_reswap02

lemma unswap02_injective : Function.Injective s.unswap02 := s.mkEquiv02.injective

lemma mem_marks_unswap02 {a : ℕ} (m : s.swap02.Mk) :
    m ∈ s.swap02.marks a ↔ s.unswap02 m ∈ s.marks a := by
  have hb : ∀ k : Fin s.T, s.swap02.b k.val = s.b (s.swapFin02 k).val := by
    intro k
    rw [swapFin02_val]
    rfl
  have key : (∀ k : Fin s.T, m.2.2.2.2 k < s.swap02.b k.val) ↔
      ∀ k : Fin s.T, m.2.2.2.2 (s.swapFin02 k) < s.b k.val := by
    constructor
    · intro h k
      have := h (s.swapFin02 k)
      rwa [hb, swapFin02_swapFin02] at this
    · intro h k
      have := h (s.swapFin02 k)
      rw [swapFin02_swapFin02] at this
      rwa [hb]
  rw [mem_marks, mem_marks]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl key))))

lemma valid_unswap02 {m : s.swap02.Mk} (hm : s.swap02.Valid m) : s.Valid (s.unswap02 m) := by
  obtain ⟨a, ha, h⟩ := hm
  exact ⟨a, ha, (s.mem_marks_unswap02 m).1 h⟩

lemma valid_unswap02_iff (m : s.swap02.Mk) : s.swap02.Valid m ↔ s.Valid (s.unswap02 m) := by
  constructor
  · exact s.valid_unswap02
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, (s.mem_marks_unswap02 m).2 h⟩

/-- The marks of a level of `s.swap02` and `s` are in bijection. -/
lemma card_marks_swap02 (a : ℕ) : (s.swap02.marks a).card = (s.marks a).card := by
  refine Finset.card_bij (fun m _ => s.unswap02 m) (fun m hm => ?_) (fun m _ m' _ h =>
    s.unswap02_injective h) (fun m hm => ⟨s.reswap02 m, ?_, s.unswap02_reswap02 m⟩)
  · exact (s.mem_marks_unswap02 m).1 hm
  · rw [s.mem_marks_unswap02, s.unswap02_reswap02]; exact hm

lemma pt_swap02 (m : s.swap02.Mk) : s.swap02.pt m = s.pt (s.unswap02 m) := rfl

/-- The digits of the exchanged stage are those of `s` with the positions `0` and `2` exchanged. -/
lemma digit_swap02 (m : s.swap02.Mk) {k : ℕ} (hk : k < s.T) :
    s.swap02.digit m k = s.digit (s.unswap02 m) (sw k) := by
  have hk' : sw k < s.T := sw_lt s.three_le_T hk
  have e : ∀ x, (sw k = x ↔ k = sw x) := fun x => sw_eq_iff
  have hdg : s.swap02.dg k m.1.1 (m.2.2.2.2 ⟨k, hk⟩) =
      s.dg (sw k) m.1.1 (m.2.2.2.2 (s.swapFin02 ⟨sw k, hk'⟩)) := by
    have : s.swapFin02 ⟨sw k, hk'⟩ = ⟨k, hk⟩ := Fin.ext (by rw [swapFin02_val]; exact sw_sw k)
    rw [this]
    rfl
  unfold Stage.digit
  show (if k = sw s.jL then s.labDig m.1.1 else if k = sw s.jA then ptPack s.P (s.pt (s.unswap02 m))
      else if k = sw s.jS then s.secDig m.1.2.1
      else if hk : k < s.T then s.dg (sw k) m.1.1 (m.2.2.2.2 ⟨k, hk⟩) else 0) =
    if sw k = s.jL then s.labDig m.1.1 else if sw k = s.jA then ptPack s.P (s.pt (s.unswap02 m))
      else if sw k = s.jS then s.secDig m.1.2.1
      else if hk : sw k < s.T then s.dg (sw k) m.1.1 (m.2.2.2.2 (s.swapFin02 ⟨sw k, hk⟩)) else 0
  simp only [e, hk, hk', dite_true]
  split_ifs <;> first | rfl | exact hdg

end Stage

end CillerueloQuasiSidon
