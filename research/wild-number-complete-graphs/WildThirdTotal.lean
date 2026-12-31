import WildThirdAverage

/-!
# Distinct partitions across several choices of fixed marks

The cyclic orientation may depend on the fixed marks. We use
the multiplicity bound separately in each family, then recover
the marks from the unlabelled partitions.
-/

namespace WildExchange.Teams.Third
open Finset WildFour Cyclic

variable {I S C : Type*} [Fintype C] (F : Factorization Point C)
    (G : Finset S) (key : (Point → Point → Prop) → I × S)

structure Fillings (i : I) (mode : Mode) (p : ListOfJobs mode) where
  L : S → Finset Line
  a : Point
  T : Point → ℕ
  assignment : Allocation F G L mode p
  ordered : ∀ s ∈ G, ∀ P ∈ L s, Ordered T a P
  read : ∀ s ∈ G, ∀ P ∈ L s, key (together P) = (i,s)

variable {mode : Mode} {p : ListOfJobs mode} {i : I}

open scoped Classical in
theorem fixed (r : Rates) (A : Fillings F G key i mode p) :
    ∃ Z : Finset Line, (∀ P ∈ Z, P none = none ∧ bad F P = ∅ ∧ (key (together P)).1 = i) ∧
      creditTotal mode ≤ unitCost * ((Z.image together).card * 110592) +
        minimum mode * invoice (b := mode) p * fillings := by
  let Z := G.biUnion fun s => wins F (A.L s)
  have all (P) (hp : P ∈ Z) : Ordered A.T A.a P ∧ bad F P = ∅ ∧
      (key (together P)).1 = i := by
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp hp
    obtain ⟨u,v⟩ := (mem_wins F _ _).mp h
    exact ⟨A.ordered s hs _ u,v,congrArg Prod.fst (A.read s hs _ u)⟩
  refine ⟨Z,fun P hp => ⟨(all P hp).1.root,(all P hp).2⟩,?_⟩
  have dis : (G : Set S).PairwiseDisjoint (fun s => wins F (A.L s)) := by
    intro s hs t ht ne
    refine disjoint_left.mpr ?_
    intro P h k
    exact ne (congrArg Prod.snd ((A.read s hs P ((mem_wins F _ _).mp h).1).symm.trans
      (A.read t ht P ((mem_wins F _ _).mp k).1)))
  have size := distinct_count Z (fun P hp => (all P hp).1)
  have eq : Z.card = ∑ s ∈ G, (wins F (A.L s)).card := card_biUnion dis
  rw [eq] at size
  exact (average F G A.L r A.assignment).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _)

private theorem convert {y z : ℕ} (n : z ≤ choices mode * cap mode)
    (density : choices mode * creditTotal mode ≤
       unitCost * (y * 110592) + minimum mode * z * fillings) :
    winsBound mode ≤ y := by
  have eq : fillings = 432081216000 * 110592 := by decide
  cases mode <;> simp only [choices,margin,cap,creditTotal,eq,minimum,unitCost,
    winsBound] at n density ⊢ <;> omega

variable (H : Fin (choices mode) → Finset S)
    (idKey : (Point → Point → Prop) → Fin (choices mode) × S)

open scoped Classical in
theorem distinct (r : Rates) (t : Checks) (w : Schedule mode)
    (A : ∀ i, Fillings F (H i) idKey i mode (w.plan i)) :
    ∃ Z : Finset Line, (∀ P ∈ Z, P none = none ∧ bad F P = ∅) ∧
      winsBound mode ≤ (Z.image together).card := by
  choose Y cover count using fun i => fixed F _ _ r (A i)
  have dis : (↑(univ : Finset (Fin (choices mode))) : Set (Fin (choices mode))).PairwiseDisjoint
      fun i => (Y i).image together := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro y hy gy
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hy
    obtain ⟨Q,hQ,eq⟩ := mem_image.mp gy
    have h := (cover j Q hQ).2.2
    rw [eq] at h
    exact ne ((cover i P hP).2.2.symm.trans h)
  refine ⟨univ.biUnion Y,?_,?_⟩
  · intro P hp
    obtain ⟨i,_,q⟩ := mem_biUnion.mp hp
    exact ⟨(cover i P q).1,(cover i P q).2.1⟩
  have total := sum_le_sum (s := univ) fun i _ => count i
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,sum_add_distrib,← mul_sum,
    ← sum_mul,← sum_mul,← mul_sum,← card_biUnion dis] at total
  rw [biUnion_image]
  exact convert (combined t w) total

theorem sharp (r : Rates) (t : Checks) (w : Schedule mode)
    (A : ∀ i, Fillings F (H i) idKey i mode (w.plan i))
    (nc : Fintype.card C = 33) :
    HasWildNumber F.colour 22 ∧
      HasWildNumber (fun x y => F.colour (some x) (some y)) 22 := by
  classical
  obtain ⟨Z,success,n⟩ := distinct F H idKey r t w A
  have posN : 0 < winsBound mode := by cases mode <;> decide
  have pos : Z.Nonempty := card_pos.mp (by have := card_image_le (s := Z) (f := together); omega)
  obtain ⟨P,hP⟩ := pos
  exact sharp_both (U := Port) F (Equiv.refl Point) (by simp [Port,Block]) nc
    P (success _ hP).1 (success _ hP).2

end WildExchange.Teams.Third
