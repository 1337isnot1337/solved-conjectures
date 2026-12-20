import Conjectures.UlamEmbedImage

namespace Ulam.Embed
open Finset Function Real
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {Q R : System V} {l : Finset V → Finset V}
    {P : Finset (V × V)} {g f : V → V} {Y T : Finset V} {N : ℝ}

def used (R : System V) (l : Finset V → Finset V) (T : Finset V)
    (P : Finset (V × V)) (g f : V → V) :=
  T.image f ∪ (P.image (fun p => g p.1) ∪
    P.biUnion (fun p => T.biUnion fun x => blocked R l {g p.1,f p.2} (f x)))

theorem bi_size {I : Type} (S : Finset I) (B : I → Finset V) {u : ℝ}
    (h : ∀ i ∈ S, ((B i).card:ℝ) ≤ u) :
    ((S.biUnion B).card:ℝ) ≤ S.card*u := by
  refine le_trans (Nat.cast_le.mpr (card_biUnion_le (s:=S) (t:=B))) ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem Drawn.cost (h : Drawn Q R l T Y P g f) (r : Pairs R) (lab : Labels R l N)
    (hn : 100 ≤ N) (st : (T.card:ℝ) ≤ N^336) (sp : (P.card:ℝ) ≤ N^338) :
    ((used R l T P g f).card:ℝ) < N^940 := by
  have n : 1 ≤ N := by linarith only [hn]
  have pn : 0 < N := by linarith only [hn]
  let B (p : V × V) (x : V) := blocked R l {g p.1,f p.2} (f x)
  have a (p) (hp : p ∈ P) :
      ((T.biUnion (B p)).card:ℝ) ≤ N^336*(3*N^2) :=
    (bi_size T (B p) (fun x _ => blocked_size r lab (h.hit _ hp) n (f x))).trans
      (mul_le_mul_of_nonneg_right st (by positivity))
  have b : ((P.biUnion fun p => T.biUnion (B p)).card:ℝ) ≤ N^338*(N^336*(3*N^2)) :=
    (bi_size P (fun p => T.biUnion (B p)) a).trans (mul_le_mul_of_nonneg_right sp (by positivity))
  have bound : (used R l T P g f).card ≤
      T.card + (P.card + (P.biUnion fun p => T.biUnion (B p)).card) :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)))
  have le : N^336 ≤ N^676 := pow_le_pow_right₀ n (by decide)
  have le' : N^338 ≤ N^676 := pow_le_pow_right₀ n (by decide)
  have high : 100*N^676 ≤ N^940 := calc
    _ ≤ N*N^676 := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = N^677 := by ring
    _ ≤ _ := pow_le_pow_right₀ n (by decide)
  refine lt_of_le_of_lt (Nat.cast_le.mpr bound) ?_
  push_cast
  linarith only [st,sp,b,le,le',high,pow_pos pn 676]

theorem unused {v : V} (fresh : v ∉ used R l T P g f) :
    (∀ p ∈ P, g p.1 ≠ v) ∧ (∀ x ∈ T, v ≠ f x) ∧
    ∀ p ∈ P, ∀ x ∈ T, ({v,f x} : Finset V) ∈ R →
      Disjoint (l {g p.1,f p.2}) (l {v,f x}) := by
  refine ⟨?_,?_,?_⟩
  · exact fun p m e => fresh (mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨p,m,e⟩)))
  · exact fun x m e => fresh (mem_union_left _ (mem_image.mpr ⟨x,m,e.symm⟩))
  intro p m x w e
  refine disjoint_left.mpr fun a ha hb => fresh ?_
  exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨p,m,mem_biUnion.mpr
    ⟨x,w,blocked_label e (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) ha hb⟩⟩))

end
end Ulam.Embed
