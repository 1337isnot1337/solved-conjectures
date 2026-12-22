import Conjectures.PCFJoint
import Conjectures.PCFConstants
import Conjectures.PCFBlockCover

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

theorem per_test {a α ε : ℝ} {R q m r J : ℕ} (z : Scale a α ε R q m r J) :
    TestBound a α ε R r J := by
  have : NeZero R := ⟨z.rpos.ne'⟩
  obtain ⟨c,hc,d,hd,fine⟩ := fine_tail (R:=R) z.apos z.asmall z.pos z.small z.alpha
  obtain ⟨c',hc',d',hd',bound⟩ := tail_constants z.rpos z.apos z.pos hc hd
  refine ⟨c',d',hc',hd',3,?_⟩
  intro V C W _ _ _ _ _ _ _ N A T D Q L M K ξ draw data law big budget S hs
  obtain ⟨I,B,blocks⟩ := blocks_exist data.simple data.degree data.lists z.apos z.asmall big
  have small := (data.tests S hs).2
  refine (test_prob z law data budget small blocks).trans ?_
  have f := fine law data.simple data.degree blocks S small
  exact (add_le_add_left (add_le_add_left f _) _).trans (bound Q S.card law.pos small)

end
end PCF
