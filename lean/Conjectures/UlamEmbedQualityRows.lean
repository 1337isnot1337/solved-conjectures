import Conjectures.UlamEmbedRows

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Embed
variable [Fintype V] [DecidableEq V] {Q : System V} {N t L z W b a A : ℝ}

omit [Fintype V] in
theorem Q_cover (q : Pairs Q) (H : Finset V) :
    Q.card ≤ H.card^2 + ∑ x ∈ Q.biUnion id \ H, degree Q x := by
  let T := Q.biUnion id
  let L (x : V) := Q.filter fun e => x ∈ e
  have sub : Q ⊆ powersetCard 2 H ∪ (T \ H).biUnion L := by
    intro e he
    by_cases h : e ⊆ H
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨h,q e he⟩)
    obtain ⟨x,hx,h⟩ := not_subset.mp h
    have a : x ∈ T := mem_biUnion.mpr ⟨e,he,hx⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨a,h⟩,mem_filter.mpr ⟨he,hx⟩⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ?_ card_biUnion_le))
  rw [card_powersetCard]
  exact Nat.choose_le_pow _ _

theorem Q_trim (q : Pairs Q) (t : ℝ) :
    ∃ B : V → Finset V, ∀ x, B x ⊆ nbr Q x ∧ (B x).card = min (degree Q x) ⌊t⌋₊ := by
  have get (x : V) : min (degree Q x) ⌊t⌋₊ ≤ (nbr Q x).card :=
    (min_le_left _ _).trans_eq (q.nbr_card x).symm
  exact Classical.skolem.mp (fun x => exists_subset_card_eq (get x))

theorem Q_sup (s : Scale V N t L z W b)
    (supp : ((Q.biUnion id).card:ℝ) ≤ A*t*L) (hA : 0 < A) (ba : b ≤ 1/(100*A)) :
    ((Q.biUnion id).card:ℝ) ≤ N^336 := by
  have ha : A ≤ N := by
    have h := (div_le_div_iff₀ s.pos (by positivity)).mp (s.blo.trans ba)
    linarith
  have p := s.pos
  refine supp.trans ((mul_le_mul (mul_le_mul ha s.high s.tpos.le p.le)
    s.logcap s.lpos.le (by positivity)).trans_eq ?_)
  ring

end Embed

end
end Ulam
