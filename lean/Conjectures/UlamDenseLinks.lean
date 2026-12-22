import Conjectures.UlamLinkPiece
import Conjectures.UlamOverlap

/-! Averaging two links over permutations of the whole vertex set. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {V : Type} {A B F G : System V} {x y : V}
  {p q : Equiv.Perm V} {T U : Finset V} {w z : ℝ} {n m s h j : ℕ}

open Sharing
variable [Fintype V] {e : Finset V} {R S : System V}

private theorem hit_count (he : e.card = 2) {S : System V} (good : Pairs S) :
    (hits e S).card = S.card * (fiber e e).card := by
  have eq (f : Finset V) (hf : f ∈ S) :
      ((hits e S).filter fun p => imageAt e p = f).card = (fiber e e).card := by
    refine Eq.trans ?_ (equal_count e ((good f hf).trans he.symm))
    congr 1
    ext p
    simp [hits]
    exact fun hp => hp.symm ▸ hf
  rw [card_eq_sum_card_fiberwise (s:=hits e S) (f:=imageAt e) (t:=S) (fun _ hp => (mem_filter.mp hp).2)]
  exact (sum_congr rfl eq).trans (by simp)

theorem pair_density (he : e.card = 2) {S : System V} (good : Pairs S) :
    (hits e S).card * (Fintype.card V).choose 2 = S.card * Fintype.card (Equiv.Perm V) := by
  let T := powersetCard 2 (univ : Finset V)
  have all : hits e T = univ := by
    ext p
    simp [hits,imageAt,T,he]
  have uniform : Pairs T := fun _ h => (mem_powersetCard.mp h).2
  have total := hit_count he uniform
  rw [all,card_univ,show T.card = (Fintype.card V).choose 2 by simp [T,card_powersetCard]]
    at total
  rw [hit_count he good,total]
  ac_rfl

theorem pair_overlap (hR : Pairs R) (hS : Pairs S) :
    ∃ p : Equiv.Perm V, ∃ G ⊆ R, (∀ e ∈ G, e.map p.toEmbedding ∈ S) ∧
      R.card * S.card ≤ G.card * (Fintype.card V).choose 2 := by
  let cut := fun p => R.filter fun e => imageAt e p ∈ S
  have eq : (∑ p, (cut p).card) = ∑ e ∈ R, (hits e S).card := by
    have count {A : Type} (s : Finset A) : s.card = ∑ _ ∈ s, (1:ℕ) := by simp
    simp only [cut,hits,count,sum_filter]
    rw [sum_comm]
  let C := (Fintype.card V).choose 2
  have avg : ∑ p, (cut p).card * C = ∑ _ : Equiv.Perm V, R.card * S.card := by
    rw [← sum_mul,eq,sum_mul]
    exact (sum_congr rfl (fun e he => pair_density (hR e he) hS)).trans
      (by simp only [sum_const,card_univ,smul_eq_mul]; ring)
  have obtain_one : ∃ p, R.card*S.card ≤ (cut p).card*C := by
    by_contra! miss
    exact avg.not_lt (sum_lt_sum_of_nonempty univ_nonempty (fun p _ => miss p))
  obtain ⟨p,hp⟩ := obtain_one
  exact ⟨p,cut p,filter_subset _ _,fun _ e => (mem_filter.mp e).2,hp⟩

end
end Ulam.Duo
