import Conjectures.EightCyclePruning

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}

variable [DecidableEq I] [Fintype I] [Fintype F] [Zero F] {i : I} {x y : I → F} {A P : Finset (I → F)}


def line (P : Finset (I → F)) (x : I → F) (i : I) :=
  P.filter fun y => eraseAt i y = eraseAt i x

theorem line_moves (P : Finset (I → F)) (x : I → F) (i : I) :
    (moves P x i).card ≤ (line P x i).card := by
  refine card_le_card_of_injOn (fun a => update x i a) ?_ ?_
  · exact fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).2,erase_update _ _ _⟩
  · intro a _ b _ he
    simpa only [update_self] using congrFun (show update x i a = update x i b from he) i

omit [Fintype F] in
theorem line_inj {z : I → F} (ha : z ∈ line P x i) (hb : z ∈ line P y i)
    (he : x i = y i) : x = y := by
  have h := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
  rw [← restore x i,← restore y i,h,he]

theorem expand {g : (I → F) → V} (hg : ∀ x ∈ P, ∀ y ∈ P, ∀ i, eraseAt i x = eraseAt i y →
      g x = g y) (hl : ∀ x ∈ P, ∀ i, Fintype.card F ≤ B * (moves P x i).card)
    (hx : x ∈ P) (T : Finset I) :
    ∃ X ⊆ P, (∀ y ∈ X, g y = g x ∧ ∀ i ∉ T, y i = x i) ∧
      Fintype.card F ^ T.card ≤ B ^ T.card * X.card := by
  induction T using Finset.induction_on with
  | empty => exact ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨X,hX,he,hn⟩ := ih
    let f (y : I → F) := line P y i
    have hd : (X : Set (I → F)).PairwiseDisjoint f := by
      intro y hy z hz hne
      exact disjoint_left.mpr fun _ hy' hz' =>
        hne (line_inj hy' hz' (((he _ hy).2 i hi).trans ((he _ hz).2 i hi).symm))
    refine ⟨X.biUnion f,?_,?_,?_⟩
    · intro z hz
      obtain ⟨y,_,hy⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp hy).1
    · intro z hz
      obtain ⟨y,hy,h⟩ := mem_biUnion.mp hz
      obtain ⟨hz,hzy⟩ := mem_filter.mp h
      refine ⟨(hg z hz y (hX hy) i hzy).trans (he y hy).1,?_⟩
      intro j hj
      have hji : j ≠ i := fun h => hj (mem_insert.mpr (Or.inl h))
      have hh := congrFun hzy j
      simp only [eraseAt,update_of_ne hji] at hh
      exact hh.trans ((he _ hy).2 j (fun h => hj (mem_insert_of_mem h)))
    · have hm : X.card * Fintype.card F ≤ B * (X.biUnion f).card := by
        rw [card_biUnion hd,mul_sum]
        simpa only [sum_const,smul_eq_mul] using (sum_le_sum (s:=X)
          fun y hy => (hl y (hX hy) i).trans (Nat.mul_le_mul_left B (line_moves P y i)))
      rw [card_insert_of_notMem hi,pow_succ,pow_succ,mul_assoc]
      calc
        _ ≤ B^T.card * X.card * Fintype.card F := Nat.mul_le_mul_right _ hn
        _ ≤ _ := by rw [mul_assoc];exact Nat.mul_le_mul_left _ hm

/-- A partial function respecting all coordinate lines agrees with a
constant on more than a hyperplane's worth of points. -/
theorem large_color {g : (I → F) → V} (hb : 0 < B) (hi : 0 < Fintype.card I)
    (hq : factor I B ^ Fintype.card I < Fintype.card F)
    (hs : Fintype.card (I → F) ≤ B * A.card)
    (hg : ∀ x ∈ A, ∀ y ∈ A, ∀ i, eraseAt i x = eraseAt i y → g x = g y) :
    ∃ X ⊆ A, (∀ x ∈ X, ∀ y ∈ X, g x = g y) ∧
      Fintype.card (I → F) < Fintype.card F * X.card := by
  obtain ⟨P,hp,hh,hm⟩ := prune hb hi hs
  have h0 : 0 < Fintype.card (I → F) := Fintype.card_pos
  have ha : 0 < A.card := Nat.pos_of_mul_pos_left (h0.trans_le hs)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨X,hX,he,hn⟩ := expand (g:=g)
    (fun a h b h' => hg a (hp h) b (hp h')) hm hx univ
  refine ⟨X,hX.trans hp,fun _ h _ h' => (he _ h).1.trans (he _ h').1.symm,?_⟩
  rw [card_univ,← Fintype.card_fun] at hn
  exact hn.trans_lt (Nat.mul_lt_mul_of_pos_right hq (Nat.pos_of_mul_pos_left (h0.trans_le hn)))

end
end EightCycle.Copies
