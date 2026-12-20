import Conjectures.ErdosFaudreeOrdmanRealisation
import Conjectures.ErdosFaudreeOrdmanCompact
import Conjectures.ErdosFaudreeOrdmanFrequency
import Conjectures.ErdosFaudreeOrdmanReserve
import Conjectures.ErdosFaudreeOrdmanRound

/-! Transfer a single finite real profile plan to all graphs with
nearby frequencies. The scale is chosen before the prime, so that
both the capacity loss and the integer rounding cost fit the gap. -/

namespace ErdosFaudreeOrdmanRectangle.Profiles
open Finset Lift
open scoped Classical
noncomputable section

variable {I C A : Type} [Fintype I] [Fintype A] {S : C → Finset I}
  {p : A → Profile S} {b : A → ℝ} {x : I → ℝ}

theorem template (hx : ∀ i, 0 ≤ x i) (sum : ∑ i, x i = 1)
    (hb : ∀ a, 0 ≤ b a)
    (he : ∀ i j, (∑ a, b a * ((p a).pairs i j).card) = if meet S i j then x i*x j else 0)
    {z : ℝ} (small : ∑ a, b a < z) : Template (meet S) z x := by
  let bound := univ.sup fun a => Fintype.card (p a).V
  obtain ⟨d,m,hd,two,big,space,gap⟩ := reserve hx sum bound (sub_pos.mpr small)
  let V := Σ i, Fin (m i)
  let g (u : V) := u.1
  have ord : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have pos (i : I) : 0 < m i := lt_of_lt_of_le (by decide) (two i)
  have ne : Nontrivial V := by
    have hi : Nonempty I := by
      by_contra! h
      simp at sum
    obtain ⟨i⟩ := hi
    have l : 1 < m i := two i
    refine ⟨⟨⟨i,⟨0,pos i⟩⟩,⟨i,⟨1,l⟩⟩,?_⟩⟩
    intro eq
    exact Nat.zero_ne_one (congrArg (fun v : V => v.2.val) eq)
  have large (a : A) (i : I) : Fintype.card (p a).V ≤ m i :=
    (show Fintype.card (p a).V ≤ bound from le_sup (f := fun j => Fintype.card (p j).V)
      (mem_univ a)).trans (big i)
  obtain ⟨B,fb,K,w,hw,valid,total,eq⟩ := realise hb he m large d
  have sym (i j : I) : meet S i j → meet S j i := by
    rintro ⟨c,u,v⟩
    exact ⟨c,v,u⟩
  have loss : (∑ a, w a) + ((Fintype.card V:ℝ)^2 - (∑ i, fraction x d m i)^2) < z*d^2 := by
    rw [total,fraction_total pos sum]
    unfold V
    linarith
  have load (u v : V) (diff : u ≠ v) (r : meet S (g u) (g v)) :
      (∑ t ∈ fibre K u v, w t) ∈ Set.Icc (fraction x d m u * fraction x d m v) 1 :=
    load_box hx two space u v (sum_nonneg fun t _ => hw t) (eq u v diff r)
  refine ⟨d,m,fun i => by linarith [space i],?_⟩
  have size (i : I) : (bucket g i).card = m i := bucket_size m i
  simpa only [size] using weighted_transfer (meet S) sym g K valid w hw
    (fraction x d m) (fraction_box hx space) load hd loss

end
end ErdosFaudreeOrdmanRectangle.Profiles
