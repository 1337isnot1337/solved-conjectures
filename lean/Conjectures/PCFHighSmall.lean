import Conjectures.PCFHighFresh
import Conjectures.PCFCompleteTests

/-! Simultaneous greedy completion of all small sets under the degree budget. -/

namespace PCF

open Finset

theorem union_bound {I D : Type} [DecidableEq D] {a : ℕ}
    (S : Finset I) (F : I → Finset D) (h : ∀ i ∈ S, (F i).card ≤ a) :
    (S.biUnion F).card ≤ a * S.card := by
  calc
    _ ≤ ∑ i ∈ S, (F i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, a := sum_le_sum h
    _ = a * S.card := by simp [Nat.mul_comm]

variable {V C : Type} [DecidableEq V] [DecidableEq C] {B T : Finset (Finset V)}
  {N : V → Finset V} {A : V → Finset C} {h : ℕ}

theorem small_step (budget : ∀ x, (N x).card + h*(incidence B x).card < (A x).card) :
    CanFill N A (fun f => ∀ S ∈ B, Adequate h S f) := by
  intro f ok x hole
  have ex := fun S hs => (ok S hs).protect
  unfold Protects at ex
  choose! D cap step using ex
  refine ⟨(incidence B x).biUnion D, ?_, ?_⟩
  · have le := union_bound (a := h) (incidence B x) D (fun S hs => cap S (mem_filter.mp hs).1)
    exact lt_of_le_of_lt (Nat.add_le_add_left le _) (budget x)
  · intro c hc S hs
    exact step S hs x c hole (fun hx hD => hc
      (mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hs,hx⟩,hD⟩))

variable [Fintype V] [Fintype C] {Q L M Q₀ : ℕ} {K γ ξ : ℝ}

theorem Partial.complete (p : Partial γ ξ K Q₀) (sn : Simple N)
    (budget : ∀ x, (N x).card + h*(incidence B x).card ≤ Q)
    (lists : ∀ x, Q < (A x).card) (large : Q₀ ≤ Q)
    (tests : ∀ S ∈ T, K*Real.log Q ≤ S.card ∧ S.card ≤ Q)
    (cnt : ∀ x, (incidence T x).card ≤ Q)
    (small : ∀ S ∈ B, h+2 ≤ S.card ∧ S.card ≤ L)
    (inc : ∀ x, (incidence B x).card ≤ M)
    (size : L ≤ Q) (count : M ≤ Q) (cost : (M:ℝ)*L^3 ≤ ξ*Q^2) :
    ∃ c : V → C, Coloring N A c ∧
      (∀ S ∈ B, h ≤ (witnesses c S).card) ∧
      ∀ S ∈ T, γ*S.card ≤ ((witnesses c S).card:ℝ) := by
  obtain ⟨A',sub,card⟩ := reduce_lists Q (fun x => (lists x).le)
  obtain ⟨f,hf⟩ := p N A' T B Q L M large
    ⟨sn,fun x => (Nat.le_add_right _ _).trans (budget x),card,tests,cnt,
      fun S hs => (small S hs).2,inc,size,count,cost⟩
  obtain ⟨g,pg,ok,keep,full⟩ := fill sn
    (small_step (fun x => (budget x).trans_lt (lists x))) univ
    (hf.proper.enlarge sub) (fun S hs => Or.inr (hf.small S hs))
  obtain ⟨c,hc,rfl⟩ := pg.total (fun x => full x (mem_univ _))
  exact ⟨c,hc,fun S hs => (ok S hs).finish (small S hs).1 (fun x => full x (mem_univ _)),
    fun S hs => keep.test (hf.tests S hs)⟩

end PCF
