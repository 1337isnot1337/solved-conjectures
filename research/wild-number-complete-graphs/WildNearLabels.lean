import WildNearPalette
import WildSupportSquares

/-!
# Exactly 310 distinct rooted labels

Count the commuting pairs at 33. Every such square is completed
by a third matching, so there are no labels of multiplicity two.
-/

namespace WildExchange.Boundary
open Finset WildFour WildFour.Factorization.Rooted WildFour.Factorization.Rooted.Design

set_option maxHeartbeats 4000000 in
private theorem count : (squares palette 33).card = 327 := by decide +kernel

private noncomputable def third (a b : Fin 33) : Fin 33 :=
  ⟨(palette.mate a (palette.mate b 33)).val % 33, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 4000000 in
private theorem completion : ∀ a b : Fin 33, a ≠ b →
    palette.mate a (palette.mate b 33) = palette.mate b (palette.mate a 33) →
    let c := third a b
    c ≠ a ∧ c ≠ b ∧ palette.mate c 33 = palette.mate a (palette.mate b 33) ∧
      palette.mate c (palette.mate a 33) = palette.mate b 33 := by
  decide +kernel

private theorem no_double : hist palette 33 2 = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro T ht
  obtain ⟨ht,two⟩ := mem_filter.mp ht
  obtain ⟨a,b,ne,pair⟩ := card_eq_two.mp two
  have ha : a ∈ palette.doubles (insert 33 T) := by rw [pair]; simp
  have hb : b ∈ palette.doubles (insert 33 T) := by rw [pair]; simp
  have repr := determined palette 33 ne ht ha hb
  have sq := (square_iff palette 33 ne).mpr
    ⟨T,⟨ht,ha,hb⟩,fun U h => (determined palette 33 ne h.1 h.2.1 h.2.2).trans repr.symm⟩
  obtain ⟨na,nb,r,s⟩ := completion a b ne sq
  have c : third a b ∈ palette.doubles (insert 33 T) := by
    rw [closes _ _ (mem_filter.mp ht).1,repr,← r]
    have g := congrArg (palette.mate (third a b)) s.symm
    rw [palette.invol] at g
    simp [palette.invol,s,g]
  rw [pair] at c
  exact (mem_insert.mp c).elim na (fun e => nb (mem_singleton.mp e))

theorem support : (blocks palette 33).card = 310 ∧ hist palette 33 2 = 0 ∧
    hist palette 33 1 = 201 ∧ hist palette 33 3 = 109 := by
  have v := histogram palette 33 (by simp)
  dsimp only at v
  rw [count,no_double] at v
  have := no_double
  omega

end WildExchange.Boundary
