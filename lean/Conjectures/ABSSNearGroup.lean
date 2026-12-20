import Conjectures.ABSSNearSymmetric
import Conjectures.ABSSTests

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
namespace Round
variable (A : Round S) {τ γ t r : ℝ} {b : Bool} {x i j C D : V}

def groupRisk (B d r : ℝ) := 2*(2*r + 2*B*(2*r + (2*(1+2*B*d)*r + 2*B*r)))

def rowTest (γ : ℝ) (x : V) (ω : V → Option V) :=
  A.track γ false (S.neighbors x) A.d ω

def colTest (γ : ℝ) (i : V) (ω : V → Option V) :=
  (∀ D, G.linked (G.g i) D → A.track γ true (S.foes i D) A.Q ω) ∧
  ∀ j ∈ S.part true (G.g i), (A.gram i j).near A γ ω

def nodeTest (γ : ℝ) (b : Bool) (x : V) (ω : V → Option V) :=
  ((A.strength b x).near A γ ω ∧ (A.pairsTest b x).near A γ ω) ∧
  if b then A.colTest γ x ω else A.rowTest γ x ω

def sideTest (γ : ℝ) (C : V) (b : Bool) (ω : V → Option V) :=
  A.track γ b (S.part b C) (2*A.B) ω ∧ ∀ x ∈ S.part b C, A.nodeTest γ b x ω

def groupTest (γ : ℝ) (C : V) (ω : V → Option V) :=
  A.sideTest γ C false ω ∧ A.sideTest γ C true ω

theorem tests_good {ω : V → Option V} (h : ∀ C, A.groupTest γ C ω) : A.Good γ ω := by
  have sideOK (C b) : A.sideTest γ C b ω := by
    cases b
    · exact (h C).1
    · exact (h C).2
  have nodeOK (b x) (m : x ∈ S.live b) : A.nodeTest γ b x ω :=
    (sideOK (G.g x) b).2 x (G.mem_pool.mpr ⟨m,rfl⟩)
  have col (i) (m : i ∈ S.I) : A.colTest γ i ω := (nodeOK true i m).2
  exact ⟨fun C b => (sideOK C b).1,
    fun x m => (nodeOK false x m).2,
    fun i m => (col i m).1,
    fun b x m => (nodeOK b x m).1.1,
    fun b x m => (nodeOK b x m).1.2,
    fun i m => (col i m).2⟩

end Round

end
end ABSS
