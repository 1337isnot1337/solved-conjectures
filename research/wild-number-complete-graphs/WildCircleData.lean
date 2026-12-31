import WildCircleAffine

/-!
# One marked circle and the six missed split matchings

The check uses all 363 parameter triples, including the ordinary
round-robin matchings with equal row parameters. Each bit calculation
tests all 4096 cuts of the contracted graph.
-/

namespace WildExchange.Cyclic
open Finset WildFour

private def out (p : Port) : Port :=
  [(0,1),(0,2),(6,2),
    (1,0),(1,2),(0,0),
    (2,0),(2,1),(1,1),
    (3,0),(3,1),(10,1),
    (4,0),(4,1),(7,0),
    (5,1),(5,2),(3,2),
    (6,0),(6,1),(9,1),
    (7,1),(7,2),(2,2),
    (8,1),(8,2),(4,2),
    (9,0),(9,2),(5,0),
    (10,0),(10,2),(8,0)][3*p.1.val+p.2.val]?.getD (0,0)

private def back (p : Port) : Port :=
  [(1,2),(0,0),(0,1),
    (1,0),(2,2),(1,1),
    (2,0),(2,1),(7,2),
    (3,0),(3,1),(5,2),
    (4,0),(4,1),(8,2),
    (9,2),(5,0),(5,1),
    (6,0),(6,1),(0,2),
    (4,2),(7,0),(7,1),
    (10,2),(8,0),(8,1),
    (9,0),(6,2),(9,1),
    (10,0),(3,2),(10,1)][3*p.1.val+p.2.val]?.getD (0,0)

def base : Line :=
  Equiv.optionCongr (⟨out,back,
    show ∀ p, back (out p) = p from by decide +kernel,
    show ∀ p, out (back p) = p from by decide +kernel⟩ : Equiv.Perm Port)

theorem form : circular base := by decide +kernel

def missed : Finset (Block × Block × Layer) :=
  {(0,6,0),(9,0,0),(1,7,0),(6,1,2),(7,5,2),(10,0,2)}

theorem six : missed.card = 6 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem split_table : ∀ a b z,
    mapTest base (splitMate a b z) = true ↔ (a,b,z) ∈ missed := by decide +kernel

noncomputable def lost {C : Type*} (F : Factorization Point C) (c : C) :
    Finset Action := by
  classical
  exact univ.filter fun g => Fails F (base.trans (relabel g)) c

theorem mem_lost {C : Type*} (F : Factorization Point C) (c : C) (g : Action) :
    g ∈ lost F c ↔ Fails F (base.trans (relabel g)) c := by
  classical
  simp [lost]

theorem lost_le {C : Type*} (F : Factorization Point C) (c : C)
    (ok : allowed (F.mate c)) : (lost F c).card ≤ 6 := by
  rcases ok with ⟨h,shape⟩ | ⟨a,b,z,ne,matchOn⟩
  · have empty : lost F c = ∅ := by
      apply eq_empty_of_forall_notMem
      intro g hg
      exact regular_ok F c base (relabel g) form (regular_pull shape g) ((mem_lost F c g).mp hg)
    simp [empty]
  rw [← six]
  refine card_le_card_of_injOn (params a b z) ?_ (unique_params ne z).injOn
  intro g hg
  have bad := (mapTest_iff F c base (relabel g)).mpr ((mem_lost F c g).mp hg)
  rw [matchOn,split_pull] at bad
  exact (split_table _ _ _).mp bad

end WildExchange.Cyclic
