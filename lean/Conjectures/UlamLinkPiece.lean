import Conjectures.UlamPair

/-! Dense pair systems contain a matching and a star. A smaller pair
system must have at least one of these two shapes. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {V : Type} [DecidableEq V] {A B F G : System V} {x y : V}
  {p q : Equiv.Perm V} {T U : Finset V} {w z : ℝ} {n m s h j : ℕ}

def Pairs (A : System V) := ∀ e ∈ A, e.card = 2

theorem link_pairs (a : Triple A) (v : V) : Pairs (Ulam.link A v) :=
  fun _ he => a.pair he

theorem Pairs.single (a : Pairs A) {e : Finset V} (he : e ∈ link A x) : e.card = 1 := by
  obtain ⟨outside,edge⟩ := mem_link.mp he
  have := a _ edge
  rw [card_insert_of_notMem outside] at this
  omega

theorem Pairs.disjoint (a : Pairs A) (v : V) : Matching (link A v) := by
  intro e he f hf ne
  obtain ⟨x,rfl⟩ := card_eq_one.mp (a.single he)
  obtain ⟨y,rfl⟩ := card_eq_one.mp (a.single hf)
  exact disjoint_singleton.mpr (fun eq => ne (by rw [eq]))

theorem Pairs.star_hit (a : Pairs A) (b : Pairs B)
    (left : h ≤ degree A x) (right : h ≤ degree B y) : Hit A B h := by
  rw [degree_link] at left right
  exact Hit.lift (hit_match (by decide : 0 < 1) (fun _ he => a.single he)
    (fun _ he => b.single he) Subset.rfl Subset.rfl (a.disjoint x) (b.disjoint y) left right)

theorem Pairs.size (a : Pairs A) {d : ℕ} (cap : ∀ v, degree A v ≤ d)
    (sub : F ⊆ A) (dis : Matching F) (maximal : ∀ N ⊆ A, Matching N → N.card ≤ F.card) :
    A.card ≤ F.card*2*d := by
  have none : avoid A (supp F) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨mem,apart⟩ := mem_avoid.mp he
    obtain ⟨v,hv,hf⟩ := matching_cover sub dis maximal mem
      (card_pos.mp (by rw [a e mem]; decide))
    exact disjoint_left.mp apart hv hf
  have loss := avoid_loss A (supp F)
  rw [none,card_empty,zero_add] at loss
  refine loss.trans ((sum_le_sum (s:=supp F) (fun v _ => cap v)).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (support_bound (fun _ he => a _ (sub he)))

theorem Pairs.cap [Fintype V] (a : Pairs A) (v : V) : degree A v ≤ Fintype.card V := by
  rw [degree_link]
  have sub : link A v ⊆ powersetCard 1 univ :=
    fun _ he => mem_powersetCard.mpr ⟨subset_univ _,a.single he⟩
  simpa [card_powersetCard] using card_le_card sub

theorem link_piece [Fintype V] [Nonempty V] (a : Pairs A) (b : Pairs B)
    (dense : 2*Fintype.card V*h ≤ A.card) (many : 2*h*h ≤ B.card) : Hit A B h := by
  obtain ⟨F,sub,dis,maximal⟩ := maximum_matching A
  obtain ⟨G,sub',dis',maximal'⟩ := maximum_matching B
  by_cases star : ∃ y, h ≤ degree B y
  · obtain ⟨y,hy⟩ := star
    have left : ∃ x, h ≤ degree A x := by
      by_contra! miss
      have sum := sum_lt_sum_of_nonempty univ_nonempty (fun v _ => miss v)
      rw [sum_const,smul_eq_mul,card_univ] at sum
      have none : avoid A univ = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨mem,apart⟩ := mem_avoid.mp he
        obtain ⟨v,hv⟩ := card_pos.mp (by rw [a e mem]; decide)
        exact disjoint_left.mp apart hv (mem_univ _)
      have loss := avoid_loss A univ
      rw [none,card_empty,zero_add] at loss
      nlinarith only [sum,loss,dense]
    obtain ⟨x,hx⟩ := left
    exact a.star_hit b hx hy
  push Not at star
  have fa := a.size a.cap sub dis maximal
  have gb := b.size (fun v => (star v).le) sub' dis' maximal'
  refine hit_match (r:=2) (by decide) (fun _ he => a _ (sub he))
    (fun _ he => b _ (sub' he)) sub sub' dis dis' ?_ ?_
  · nlinarith only [fa,dense,Fintype.card_pos (α:=V)]
  · nlinarith only [gb,many]

end
end Ulam.Duo
