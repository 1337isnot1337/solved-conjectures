import Conjectures.UlamEmbedMultiplicity
import Conjectures.UlamEmbedHits

namespace Ulam.Embed
open Finset Function Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {Q R : System V} {l : Finset V → Finset V}
    {N t L z W b : ℝ} {T Y U : Finset V} {B : V → Finset V} {f : V → V}

omit [DecidableEq V] in
theorem quota_sum (s : Scale V N t L z W b)
    (small : (T.card:ℝ) ≤ N^336) (sub : Y ⊆ T)
    (high : ∀ y ∈ Y, ((B y).card:ℝ) ≤ t) :
    (↑(∑ y ∈ Y, quota t L W b (B y).card):ℝ) ≤ N^338 := by
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun y hy => s.quota_cap (high y hy))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hn : (Y.card:ℝ) ≤ N^336 := (Nat.cast_le.mpr (card_le_card sub)).trans small
  exact (mul_le_mul_of_nonneg_right hn (sq_nonneg N)).trans_eq (by ring)

theorem assign (s : Scale V N t L z W b) (r : Pairs R) (lab : Labels R l N)
    (small : (T.card:ℝ) ≤ N^336) (sub : Y ⊆ T)
    (rows : ∀ y ∈ Y, B y ⊆ T ∧ ((B y).card:ℝ) ≤ t ∧ ∀ x ∈ B y, ({y,x} : Finset V) ∈ Q)
    (ready : ∀ y ∈ Y, Ready R l U T (B y) N (quota t L W b (B y).card) f) :
    ∃ (P : Finset (V × V)) (g : V → V), Drawn Q R l T Y P g f ∧
      P.card = ∑ y ∈ Y, quota t L W b (B y).card := by
  induction Y using Finset.induction_on with
  | empty =>
    refine ⟨∅,id,?_,by simp⟩
    exact ⟨⟨by simp,by simp,by simp,by simp,by simp,by simp⟩,by simp,by simp⟩
  | @insert y Y hy ih =>
    have old : Y ⊆ insert y Y := subset_insert _ _
    have st := old.trans sub
    obtain ⟨P,g,h,eq⟩ := ih st (fun i hi => rows i (old hi)) (fun i hi => ready i (old hi))
    have bound : (P.card:ℝ) ≤ N^338 := by
      rw [eq]
      exact quota_sum (B:=B) s small st (fun i hi => (rows i (old hi)).2.1)
    obtain ⟨inj,many⟩ := ready y (mem_insert_self _ _)
    obtain ⟨dom,_,src⟩ := rows y (mem_insert_self _ _)
    obtain ⟨v,free,J,sel,c,hit,clean⟩ :=
      place_one many (h.cost r lab s.big small bound)
    obtain ⟨fresh,avoid,clear⟩ := unused free
    refine ⟨_,_,h.append hy inj (sel.trans dom) (fun x hx => src x (sel hx))
      hit fresh avoid clean (fun p hp x hx => clear p hp x (dom (sel hx)) (hit x hx)),?_⟩
    rw [h.card_add hy,eq,c,sum_insert hy,add_comm]

end
end Ulam.Embed
