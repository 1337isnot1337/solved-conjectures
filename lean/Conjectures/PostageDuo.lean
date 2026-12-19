import Conjectures.PostageFlip
import Conjectures.PostageAmplify
import Conjectures.PostageSpecial

namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

open Signed

variable {l r : Place s} {C : Code h T (Digit T n)}

theorem score_change {x y : Words s (Digit T n)} (C : Code h T (Digit T n))
    (hv : l.val ∈ a) (he : ∀ z : Place s, z.val ∈ a → z ≠ l → x z = y z) :
    score C x a - score C y a = C.mark l.val (x l) - C.mark l.val (y l) := by
  unfold score
  rw [← sum_sub_distrib,sum_eq_single_of_mem l.val hv]
  · simp [term,l.property]
  intro v ha hne
  by_cases h : v ∈ pool s
  · have ht := he ⟨v,h⟩ ha (fun hh => hne (congrArg Subtype.val hh))
    simp [term,h,ht]
  simp [term,h]

theorem flip_equal (hl : l.val ∈ a) (hr : r.val ∈ b)
    (hu : l.val ∉ b) (hv : r.val ∉ a)
    (hs : ∀ (x y : Fin n) (u v : Tail T n),
      C.mark l.val (Signed.attach x u) - C.mark r.val (Signed.attach y v) =
      C.mark l.val (Signed.attach y u) - C.mark r.val (Signed.attach x v))
    (x : Words s (Digit T n)) :
    score C x a - score C (flip l r x) a = score C x b - score C (flip l r x) b := by
  rw [score_change C hl (fun z hz he =>
    (flip_same (l:=l) (r:=r) x he (fun h => hv (h ▸ hz))).symm)]
  rw [score_change C hr (fun z hz he =>
    (flip_same (l:=l) (r:=r) x (fun h => hu (h ▸ hz)) he).symm)]
  have ha : x l = Signed.attach (head x l) (fun t => x l (some t)) := by
    funext t
    cases t <;> rfl
  have hb : x r = Signed.attach (head x r) (fun t => x r (some t)) := by
    funext t
    cases t <;> rfl
  simp only [flip,Equiv.swap_apply_left,Equiv.swap_apply_right]
  have hh := hs (head x l) (head x r) (fun t => x l (some t)) (fun t => x r (some t))
  rw [← ha,← hb] at hh
  omega

theorem two (hd : Dirichlet) (hh : 0 < h) (hp : Pattern h s) (hc : s.card = 2) :
    Possible h s := by
  obtain ⟨a,b,hab,hs⟩ := card_eq_two.mp hc
  have ha : a ∈ s := by simp [hs]
  have hb : b ∈ s := by simp [hs]
  obtain ⟨u,hu⟩ := hp.present _ ha
  obtain ⟨v,hv⟩ := hp.present _ hb
  have hu' : u ∉ b := fun h => hab (hp.unique ha hb hu h)
  have hv' : v ∉ a := fun h => hab (hp.unique ha hb h hv)
  have hne : u ≠ v := fun h => hv' (h ▸ hu)
  let l : Place s := ⟨u,member ha hu⟩
  let r : Place s := ⟨v,member hb hv⟩
  intro Q
  obtain ⟨n,C,hn,hC,he⟩ := Signed.special (T:=T) ⟨u,v,hne⟩ hh hd Q
  have hrl : r ≠ l := fun h => hne (congrArg Subtype.val h.symm)
  refine ⟨_,_,C,hC,sorted l r n,?_,sorted_bound hn hrl⟩
  intro x
  rcases le_total (head x l) (head x r) with h|h
  · exact ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,0,fun _ _ => sub_self _⟩
  refine ⟨flip l r x,mem_filter.mpr ⟨mem_univ _,by rwa [flip_left,flip_right]⟩,
    score C x b - score C (flip l r x) b,?_⟩
  intro t ht
  rw [hs,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact flip_equal (l:=l) (r:=r) hu hv hu' hv' he x
  rfl

end
end Postage.Joint
