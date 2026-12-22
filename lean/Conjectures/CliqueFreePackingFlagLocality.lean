import Conjectures.CliqueFreePackingBoardFailure

/-!
# Which flags determine a board test?

Multipliers enter the tests on the board and its neighbors. Proposal
flags can also be read one board farther away, including when a
competing proposal witnesses a rejection. This gives the same radius
for the penalty, the order and all rectangles.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {A B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {t : B}
    {ω ω' : Cell B k V → Bool} {i : Cell B k V}

def NearAgrees (G : SimpleGraph V) (D : B → Board k V) (t : B)
    (ω ω' : Cell B k V → Bool) :=
  ∀ s ∈ closed G D t, ∀ i : Cell B k V, i.1 ∈ closed G D s → ω i = ω' i

namespace NearAgrees

variable (h : NearAgrees G D t ω ω')
include h

theorem conflict (hi : i.1 ∈ closed G D t) :
    quiet (boardNeighbors G D i) ω ↔ quiet (boardNeighbors G D i) ω' :=
  forall_congr' fun j => forall_congr' fun hj => by
    rw [h i.1 hi j (board_neighbor_iff.mp hj).1]

theorem same_board (hi : i.1 ∈ closed G D t) {S : Finset (Cell B k V)}
    (sub : S ⊆ support D i.1) : quiet S ω ↔ quiet S ω' :=
  forall_congr' fun j => forall_congr' fun hj => by
    have he := (supported_iff.mp (sub hj)).1
    rw [h i.1 hi j (by rw [he]; exact closed_self _ _ _)]

theorem rivals_eq (hi : i.1 ∈ closed G D t) (j) (hj : j ∈ rivals G D i) :
    ω j = ω' j := by
  apply h i.1 hi
  rcases (mem_rivals.mp hj).2.2.2 with ⟨he,_⟩|ha
  · rw [← he]
    exact closed_self _ _ _
  exact (board_neighbor_iff.mp ha).1

theorem rejected_iff (hi : i.1 ∈ closed G D t) :
    rejected (rivals G D) ω i ↔ rejected (rivals G D) ω' i := by
  unfold rejected
  rw [h i.1 hi i (closed_self G D i.1)]
  exact and_congr_right fun _ => exists_congr fun j =>
    and_congr_right fun hj => by rw [h.rivals_eq hi j hj]

theorem remaining : leftRows G D ω t = leftRows G D ω' t := by
  have eq : chosen G D ω t = chosen G D ω' t := by
    ext i
    rw [mem_chosen,mem_chosen]
    refine and_congr_right fun he => ?_
    have hi : i.1 ∈ closed G D t := by rw [he]; exact closed_self _ _ _
    unfold accepted
    rw [h i.1 hi i (closed_self G D i.1)]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => forall_congr' fun hj => by rw [h.rivals_eq hi j hj]
  rw [leftRows,leftRows,eq]

end NearAgrees

variable [DecidableEq B] [DecidableEq V] {q x : Cell B k V → ℝ}
    {R : Finset (Cell B k V)} {T : Cell B k V → Finset (Cell B k V)}
    {p θ Λ r u K : ℝ} {M : Cell B k V → (A → Bool) → ℝ} {z z' : A → Bool}

private theorem far_zero (sub : R ⊆ support D t) (home : ∀ i ∈ R, T i ⊆ support D i.1)
    {a : Cell B k V} (far : a.1 ∉ closed G D t) :
    influence R (boardNeighbors G D) T (both D) x p a = 0 := by
  have miss (i) (hi : i ∈ R) : a ∉ T i := by
    intro ha
    have he := (supported_iff.mp (home i hi ha)).1.trans (supported_iff.mp (sub hi)).1
    exact far (by rw [he]; exact closed_self _ _ _)
  have miss' (i) (hi : i ∈ R) (j) (hj : j ∈ boardNeighbors G D i) : a ∉ both D j := by
    intro ha
    have hs : a ∈ support D j.1 := (mem_union.mp ha).elim
      (fun h => (resource_iff.mp h).1) (fun h => (resource_iff.mp h).1)
    have hn := (board_neighbor_iff.mp hj).1
    rw [(supported_iff.mp (sub hi)).1] at hn
    exact far (by rw [(supported_iff.mp hs).1]; exact hn)
  have h₁ : ∑ i ∈ R, x i * incident (T i) a = 0 :=
    sum_eq_zero fun i hi => by rw [incident,ite_eq_right (miss i hi),mul_zero]
  have h₂ (i) (hi : i ∈ R) : ∑ j ∈ boardNeighbors G D i, x j * incident (both D j) a = 0 :=
    sum_eq_zero fun j hj => by rw [incident,ite_eq_right (miss' i hi j hj),mul_zero]
  unfold influence firstCost secondCost
  rw [h₁,mul_zero,zero_add]
  exact mul_eq_zero_of_right _ (sum_eq_zero fun i hi => by rw [h₂ i hi,mul_zero])

theorem NearAgrees.cost (h : NearAgrees G D t ω ω')
    (sub : R ⊆ support D t) (home : ∀ i ∈ R, T i ⊆ support D i.1) :
    let c := influence R (boardNeighbors G D) T (both D) x p
    rejectedCost (rivals G D) c ω = rejectedCost (rivals G D) c ω' := by
  intro c
  unfold rejectedCost
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.1 ∈ closed G D t
  · rw [h.rejected_iff hi]
  have hz : c i = 0 := far_zero sub home hi
  rw [hz,ite_self,ite_self]

def MultAgree (G : SimpleGraph V) (D : B → Board k V) (t : B)
    (M : Cell B k V → (A → Bool) → ℝ) (z z' : A → Bool) :=
  ∀ i ∈ support D i.1, i.1 ∈ closed G D t → M i z = M i z'

variable [Fintype A] [DecidableEq A]

theorem NearAgrees.resource (h : NearAgrees G D t ω ω') (hm : MultAgree G D t M z z')
    (sub : R ⊆ support D t) (home : ∀ i ∈ R, T i ⊆ support D i.1)
    {v : A → ℝ} (ok : resourceGood G D R T v q x M K θ p Λ r u z ω) :
    resourceGood G D R T v q x M K θ p Λ r u z' ω' := by
  let N := boardNeighbors G D
  have near (i) (hi : i ∈ R) : i.1 ∈ closed G D t := by
    rw [(supported_iff.mp (sub hi)).1]
    exact closed_self _ _ _
  have first (i) (hi : i ∈ R) : M i z = M i z' := by
    refine hm i ?_ (near i hi)
    rw [(supported_iff.mp (sub hi)).1]
    exact sub hi
  have test (i) (hi : i ∈ R) :
      resourceTest q θ (N i) (T i) ω = resourceTest q θ (N i) (T i) ω' := by
    unfold resourceTest clear N
    rw [h.conflict (near i hi),h.same_board (near i hi) (home i hi)]
  have mass : massTest N T q x M θ p R z ω = massTest N T q x M θ p R z' ω' := by
    unfold massTest
    exact congrArg (p * ·) (sum_congr rfl fun i hi => by rw [first i hi,test i hi])
  have fee : entropyTest N T q x M K θ p R z ω = entropyTest N T q x M K θ p R z' ω' := by
    unfold entropyTest N
    refine congrArg (p * ·) (sum_congr rfl fun i hi => ?_)
    rw [first i hi,h.conflict (near i hi),h.same_board (near i hi) (home i hi)]
  have pair : pairTest G D T q x M θ p R z ω = pairTest G D T q x M θ p R z' ω' := by
    unfold pairTest
    refine congrArg (p * ·) (sum_congr rfl fun i hi => congrArg (x i * ·)
      (sum_congr rfl fun j hj => ?_))
    have hj' := (board_neighbor_iff.mp hj).1
    rw [(supported_iff.mp (sub hi)).1] at hj'
    have hr := h.same_board hj' (S:=rowSet D j) (fun _ e => (resource_iff.mp e).1)
    have hc := h.same_board hj' (S:=colSet D j) (fun _ e => (resource_iff.mp e).1)
    dsimp only [coupled]
    rw [first i hi,hm j (neighbor_mem hj) hj',test i hi]
    unfold cellTest clear
    rw [hr,hc,h.conflict hj']
  have score : scoreTest G D T q x M K θ p Λ R z ω =
      scoreTest G D T q x M K θ p Λ R z' ω' := by
    dsimp only [scoreTest]
    rw [pair,fee,mass]
  have cost := h.cost (x:=x) (p:=p) sub home
  dsimp only [resourceGood,close] at ok ⊢
  rw [mass,score,cost] at ok
  exact ok

variable {d : Adjustment (Cell B k V) A} {J : Cell B k V → Finset A}
    {b : Cell B k V → ℝ} {σ σ' : FlagSample A B k V} {E τ : ℝ}

private theorem box_subset {I J F : Type} {S : Finset I} {X : Finset J} {Y : Finset F}
    {f : I → J} {g : I → F} : box S f g X Y ⊆ S :=
  filter_subset _ _

theorem boardGood.locality (ok : boardGood G D t x q d J b K θ τ p Λ r u E σ)
    (h : NearAgrees G D t (fun i => σ (.inr i)) (fun i => σ' (.inr i)))
    (hm : MultAgree G D t (d.realized J b) (fun a => σ (.inl a)) (fun a => σ' (.inl a))) :
    boardGood G D t x q d J b K θ τ p Λ r u E σ' := by
  obtain ⟨lines,ord,boxes⟩ := ok
  refine ⟨?_,?_,?_⟩
  · intro a ha
    have good := lines a ha
    cases a with
    | inl i =>
      exact h.resource hm (R:=resource (support D t) row i) (T:=colSet D)
        (fun _ hi => (resource_iff.mp hi).1) (fun _ _ _ hj => (resource_iff.mp hj).1) good
    | inr i =>
      exact h.resource hm (R:=resource (support D t) col i) (T:=rowSet D)
        (fun _ hi => (resource_iff.mp hi).1) (fun _ _ _ hj => (resource_iff.mp hj).1) good
  · unfold orderGood at ord ⊢
    rw [← h.remaining]
    exact ord
  intro X hx Y hy e
  refine le_trans (le_of_eq ?_) (boxes X hx Y hy e)
  unfold together updateSum
  refine sum_congr rfl fun i hi => ?_
  have hs : i ∈ support D t := box_subset hi
  have he := (supported_iff.mp hs).1
  have active : i ∈ support D i.1 := by rw [he]; exact hs
  have near : i.1 ∈ closed G D t := by rw [he]; exact closed_self _ _ _
  unfold updateTerm conflictFactor clear
  rw [hm i active near,h.conflict near]

end
end CliqueFreePacking.Drift
