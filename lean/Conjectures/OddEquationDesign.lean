import Conjectures.OddEquationProfile

/-! Parameters common to all equations and all interval sizes. -/
namespace OddEquation
open Finset
noncomputable section

variable {B : Type} [Fintype B]

structure Design (E : B → Law) where
  k : ℕ
  odd : Odd k
  large : ∀ b, (E b).d < k
  z : Center E → ℝ
  reg : regular E z
  η : ℝ
  etaQ : Q η
  eta : ∀ b (m : (E b).I), 0 < η * mass (E b).a (univ.erase m) ∧
    η * mass (E b).a (univ.erase m) < 2
  ρ : ℝ
  radiusQ : Q ρ
  pos : 0 < ρ
  stable : Stable E z k η ρ

theorem design_exists (E : B → Law) : Nonempty (Design E) := by
  let k := 2*(∑ b, (E b).d)+1
  have hk : ∀ b, (E b).d < k := by
    intro b
    have := single_le_sum (f:=fun c => (E c).d) (fun i _ => Nat.zero_le _) (mem_univ b)
    unfold k
    omega
  obtain ⟨z,hz⟩ := regular_exists E
  obtain ⟨η,hq,_,hη⟩ := small_eta E
  obtain ⟨ρ,hr,hρ,hs⟩ := stability hz.2.1 k η
  exact ⟨⟨k,⟨_,rfl⟩,hk,z,hz,η,hq,hη,ρ,hr,hρ,hs⟩⟩

namespace Design
variable {E : B → Law} (P : Design E) {b c : B} {s : Choice E (E b)}

def center := moved P.z P.k P.η P.ρ

def term (b : B) (s : Choice E (E b)) : ℝ := signProduct (E b).a *
  signed P.k (E b).d (E b).a (marks s) P.ρ (score (E b).a s P.center)

omit [Fintype B] in
theorem matched_term (p : Match (e:=E b) s c) : P.term b s < 0 := by
  have hp : 0 < (E b).d := by have := (E b).lower;omega
  rw [term,center,p.at_moved P.reg.1,p.toSelection.marks_eq]
  exact saving (E b).nz ((E b).erase_card p.m) (E b).even hp (P.large b)
    P.odd P.pos (P.eta b p.m).1 (P.eta b p.m).2

omit [Fintype B] in
theorem missed (hs : (marks s).Nonempty) (hn : score (E b).a s P.z ≠ 0) :
    P.term b s = 0 := by
  have hp : 0 < (E b).d := by have := (E b).lower;omega
  rw [term,center,away_cut _ hs (E b).even hp (P.large b) (P.stable.2 b s hn),mul_zero]

theorem constant_knot [DecidableEq B] (hs : (marks s).Nonempty) (he : Even (marks s).card)
    (hz : score (E b).a s P.z = 0) (h : ∀ v, grouped (E b).a s v = 0) : P.term b s = 0 := by
  have hp : 0 < (E b).d := by have := (E b).lower;omega
  rw [term,score_constant h hz P.center,symmetric_cut _ hs (E b).even hp (P.large b)
    P.odd he,mul_zero]

end Design
end
end OddEquation
