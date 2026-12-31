import WildTeamsSwaps
import WildTeamsAverage

/-!
# From density to three repairs

The argument needs a finite nonempty set of fillings closed under the
99 swaps and the placement of each root mate for a repeated team.
-/

namespace WildExchange.Teams
open Finset WildFour Cyclic

variable {C : Type*} [Fintype C] (F : Factorization Point C)

noncomputable def wins (L : Finset Line) : Finset Line := by
  classical
  exact L.filter fun P => bad F P = ∅

noncomputable def afterOne (P : Line) : Finset Move := by
  classical
  exact swaps.filter fun s => bad F (change P s) = ∅

theorem mem_wins (L : Finset Line) (P : Line) :
    P ∈ wins F L ↔ P ∈ L ∧ bad F P = ∅ := by
  classical
  exact mem_filter

theorem mem_afterOne (P : Line) (s : Move) :
    s ∈ afterOne F P ↔ legal s ∧ bad F (change P s) = ∅ := by
  classical
  simp [afterOne,swaps]

def stable (L : Finset Line) := ∀ P ∈ L, ∀ s, legal s → change P s ∈ L

private theorem tally {A : Type*} (U : Finset A) (p : A → Prop) [DecidablePred p] :
    (U.filter p).card = ∑ a ∈ U, if p a then 1 else 0 := by
  rw [← sum_filter, sum_const,Nat.nsmul_eq_mul,mul_one]

theorem neighbours {L : Finset Line} (closed : stable L)
    (pos : L.Nonempty) (dense : 54000*L.card ≤ unitCost*(wins F L).card) :
    ∃ P ∈ L, 6 ≤ (afterOne F P).card := by
  classical
  have hit (s : Move) (hs : s ∈ swaps) :
      (L.filter fun P => bad F (change P s) = ∅).card = (wins F L).card := by
    have h := (mem_filter.mp hs).2
    apply card_bij' (fun P _ => change P s) (fun P _ => change P s)
    · intro P hP
      have a := mem_filter.mp hP
      exact (mem_wins F L _).mpr ⟨closed _ a.1 _ h,a.2⟩
    · intro P hP
      have a := (mem_wins F L P).mp hP
      exact mem_filter.mpr ⟨closed _ a.1 _ h,by rw [undo,a.2]⟩
    · exact fun P _ => undo P s
    · exact fun P _ => undo P s
  have eq : (∑ P ∈ L, (afterOne F P).card) = 99*(wins F L).card := by
    unfold afterOne
    simp_rw [tally]
    rw [sum_comm]
    simp_rw [← tally]
    rw [sum_congr rfl hit,sum_const,Nat.nsmul_eq_mul,numbers.1]
  by_contra! no
  have sharper : 99*(wins F L).card ≤ L.card*5 := by
    rw [← eq]
    refine (sum_le_sum fun P hP => Nat.le_of_lt_succ (no P hP)).trans ?_
    rw [sum_const,Nat.nsmul_eq_mul]
  have := card_pos.mpr pos
  unfold unitCost at dense
  omega

private theorem four (U : Finset Move) (h : ∀ s ∈ U, legal s) (large : 6 ≤ U.card) :
    ∃ b ∈ nine, 3 ≤ (U.filter fun s => avoids s b).card := by
  have lower : 24 ≤ ∑ s ∈ U, (nine.filter (avoids s)).card := by
    refine le_trans ?_ (sum_le_sum (s := U) fun s hs => compatible s (h s hs))
    rw [sum_const,Nat.nsmul_eq_mul]
    omega
  by_contra! no
  have upper : (∑ b ∈ nine, (U.filter fun s => avoids s b).card) ≤ 18 := by
    refine (sum_le_sum (s := nine) fun b hb => Nat.le_of_lt_succ (no b hb)).trans ?_
    rw [sum_const,Nat.nsmul_eq_mul,numbers.2]
  simp_rw [tally] at lower upper
  rw [sum_comm] at lower
  omega

def position (P : Line) := ∀ b ∈ nine, ∃ y, placed b y ∧
    F.mate (edgeAt F P b) (P none) = P (some y)

def Three : Prop :=
  ∃ (Q : Line) (u : Move) (U : Finset Move), Q none = none ∧ bad F Q ≠ ∅ ∧
    simple u ∧ 3 ≤ U.card ∧
    (∀ s ∈ U, simple s ∧ Separate u s ∧ bad F (change (change Q u) s) = ∅) ∧
    ∀ s ∈ U, ∀ t ∈ U, (∀ x y, together (change (change Q u) s) x y ↔
        together (change (change Q u) t) x y) → s = t

theorem three {L : Finset Line} (closed : stable L) (pos : L.Nonempty)
    (root : ∀ P ∈ L, P none = none) (placedAt : ∀ P ∈ L, position F P)
    (dense : 54000*L.card ≤ unitCost*(wins F L).card) : Three F := by
  obtain ⟨P,hP,big⟩ := neighbours F closed pos dense
  have bound : ∀ s ∈ afterOne F P, legal s :=
    fun s hs => ((mem_afterOne F P s).mp hs).1
  obtain ⟨b,hb,three⟩ := four _ bound big
  obtain ⟨y,loc,eq⟩ := placedAt P hP b hb
  obtain ⟨s,hs⟩ := card_pos.mp (lt_of_lt_of_le (by decide) three)
  obtain ⟨hw,free⟩ := mem_filter.mp hs
  obtain ⟨u,su,failed,good⟩ :=
    force_row F P ((mem_afterOne F P s).mp hw).2 b y free.1 eq
  refine ⟨change P u,u,_,(change_root _ _).trans (root P hP),failed,su,three,?_,?_⟩
  · intro t ht
    obtain ⟨m,k⟩ := mem_filter.mp ht
    obtain ⟨ok,win⟩ := (mem_afterOne F P t).mp m
    obtain ⟨x,z⟩ := untouched ok k loc
    exact ⟨ok.1,good t k.1 x z,by rw [undo,win]⟩
  intro t ht r hr
  rw [undo]
  exact identified P (bound _ (mem_filter.mp ht).1) (bound _ (mem_filter.mp hr).1)
end WildExchange.Teams
