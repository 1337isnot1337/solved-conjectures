import WildFourthMass
import WildRepairDistance

/-! # From the accounting inequality to distinct wins and two exchanges -/

namespace WildExchange.Teams.Fourth
open Finset Cyclic WildFour

def minimum (margin : ℕ) : ℕ := (432081216000 * margin + 999999)/1000000

theorem small_block : minimum 120000 = 51849745920 := by decide
theorem large_block : minimum 23926119 = 10338026591681 := by decide

variable {S C : Type*} [Fintype C] (F : Factorization Point C)

open scoped Classical in
def Conclusion (margin : ℕ) : Prop :=
    (∃ Z : Finset Line, minimum margin ≤ (Z.image together).card ∧
      ∀ P ∈ Z, P none = none ∧ bad F P = ∅ ∧
        ∃ L : Finset Line, 100 ≤ (L.image Double.together).card ∧
          ∀ Q ∈ L, Double.square F P Q) ∧
    (∃ L : Finset Line, 100 ≤ (L.image Double.together).card ∧
      ∀ Q ∈ L, Q none = none ∧ bad F Q ≠ ∅ ∧ ¬ Double.immediate F Q ∧
        ∃ s t, Double.separated s t ∧ bad F (change (change Q s) t) = ∅ ∧
          change (change Q s) t = change (change Q t) s) ∧
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (some x) (some y)) 22

private theorem arithmetic {n w margin : ℕ} (a : margin * fillings ≤ unitCost * w)
    (b : w ≤ n * 110592) : minimum margin ≤ n := by
  have h : fillings = 432081216000 * 110592 := by decide
  rw [h] at a
  unfold unitCost at a
  unfold minimum
  omega

private theorem agree {L : Finset Line} {d e : DecidableEq (Point → Point → Prop)}
    (h : 100 ≤ (@image _ _ d Double.together L).card) :
    100 ≤ (@image _ _ e Double.together L).card := by
  rwa [Subsingleton.elim e d]

variable {F} {G : Finset S} {L : S → Finset Line}
    {keyOf : (Point → Point → Prop) → S} {d : ℕ} {p : Colour → S → ℕ}

theorem repair {margin : ℕ} (mpos : 0 < margin) (a : Filling F G L keyOf d p) (nc : Fintype.card C = 33)
    (budget : Bill margin G.card d (∑ i, ∑ s ∈ G, p i s)) : Conclusion F margin := by
  classical
  let Z := G.biUnion fun s => wins F (L s)
  have dis : (G : Set S).PairwiseDisjoint (fun s => wins F (L s)) := by
    intro s hs t ht ne
    refine disjoint_left.mpr ?_
    intro P h k
    exact ne ((a.read s hs P ((mem_wins F _ _).mp h).1).symm.trans
      (a.read t ht P ((mem_wins F _ _).mp k).1))
  have all (P) (hp : P ∈ Z) : Ordered a.team a.mark P ∧ bad F P = ∅ := by
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp hp
    obtain ⟨u,v⟩ := (mem_wins F _ _).mp h
    exact ⟨a.ordered s hs _ u,v⟩
  have size := distinct_count Z (fun P hp => (all P hp).1)
  have eq : Z.card = ∑ s ∈ G, (wins F (L s)).card := card_biUnion dis
  rw [eq] at size
  have n := arithmetic (amount a budget) size
  have pos : Z.Nonempty := card_pos.mp (by
    have := card_image_le (s := Z) (f := together)
    unfold minimum at n
    omega)
  obtain ⟨P,hp⟩ := pos
  obtain ⟨M,m,v⟩ := Double.at_distance_two F P (all P hp).2
  refine ⟨⟨Z,n,fun Q hq => ⟨(all Q hq).1.root,(all Q hq).2,?_⟩⟩,
    ⟨M,agree m,?_⟩,
    sharp_both (U := Port) F (Equiv.refl Point) (by simp [Port,Block]) nc
      P (all P hp).1.root (all P hp).2⟩
  · obtain ⟨N,k,b⟩ := Double.one_hundred F Q (all Q hq).2
    exact ⟨N,agree k,b⟩
  · intro Q h
    obtain ⟨r,u⟩ := (v Q h).1
    exact ⟨r.trans (all P hp).1.root,u⟩

end WildExchange.Teams.Fourth
