import Conjectures.Asides.Xkcd2529Records

/-! # Counting edits that introduce a previously missing pattern -/

namespace MarbleWalk.Patterns
open Finset Slots
open scoped Classical
noncomputable section

def upto (n : ℕ) := (range (n+1)).biUnion space

theorem mem_upto {w : Path} {n : ℕ} :
    w ∈ upto n ↔ ∃ i ≤ n, SAW i w := by
  simp only [upto,mem_biUnion,mem_range,Nat.lt_succ_iff,mem_space]

def stage (f : Bool) (L A n j : ℕ) :=
  (upto (n+L*j)).filter fun w =>
    A ≤ (room f L w).card + cost L*j ∧ (spots f w).card ≤ cost L*j

private theorem edit {f : Bool} {L A n j : ℕ} {w : Path} {p : Point}
    (hw : w ∈ stage f L A n j) (hp : p ∈ room f L w) :
    ∃ z ∈ stage f L A n (j+1), ∃ q ∈ spots f z, ∃ r ∈ tags L, Records w p z q r := by
  obtain ⟨hw,hr,hs⟩ := mem_filter.mp hw
  obtain ⟨m,hm,h⟩ := mem_upto.mp hw
  obtain ⟨u,v,hp⟩ := (mem_filter.mp hp).2
  obtain ⟨a,b,ew⟩ := hp.old
  subst w
  obtain ⟨m',hm',h'⟩ := hp.safe h
  have hb : a ++ v ++ b ∈ stage f L A n (j+1) := by
    have h₁ := hp.rooms h
    have h₂ := hp.spots h'
    refine mem_filter.mpr ⟨mem_upto.mpr ⟨m',?_,h'⟩,?_,?_⟩ <;> rw [Nat.mul_succ] <;> omega
  obtain ⟨q,hq⟩ := Has.nonempty hp.pat
  obtain ⟨hmem,x,hx,hhead⟩ := mem_filter.mp hq
  have hv : v <:+: a ++ v ++ b := List.infix_append _ _ _
  exact ⟨_,hb,q,Spot.mem ⟨x,hx.trans hv,hhead⟩,_,hp.record h.chain
    (List.mem_toFinset.mp hmem),a,u,v,b,rfl,rfl,hp.vfirst,rfl⟩

private theorem step (f : Bool) (L A n j : ℕ) :
    (stage f L A n j).card * (A - cost L*j) ≤
      (stage f L A n (j+1)).card * (cost L*(j+1)*(tags L).card) := by
  let X := stage f L A n j
  let Y := stage f L A n (j+1)
  let S : Finset (Σ _ : Path, Point) := X.sigma (room f L)
  let T : Finset (Σ _ : Path, Point × Tag) := Y.sigma fun z => spots f z ×ˢ tags L
  let R (p : ↥S) (q : ↥T) := Records p.val.1 p.val.2 q.val.1 q.val.2.1 q.val.2.2
  have exist (p : ↥S) : ∃ q : ↥T, R p q := by
    obtain ⟨hw,hp⟩ := mem_sigma.mp p.property
    obtain ⟨z,hz,q,hq,r,hr,hrec⟩ := edit hw hp
    exact ⟨⟨⟨z,q,r⟩,mem_sigma.mpr ⟨hz,mem_product.mpr ⟨hq,hr⟩⟩⟩,hrec⟩
  choose F hF using exist
  have hinj : Function.Injective F := by
    intro p p' e
    obtain ⟨_,_,h⟩ := mem_upto.mp (mem_filter.mp (mem_sigma.mp (F p).property).1).1
    obtain ⟨ew,ep⟩ := Records.unique (hF p) (show R p' (F p) from e.symm ▸ hF p') h.2.2
    exact Subtype.ext (Sigma.ext ew (heq_of_eq ep))
  have lo : X.card * (A - cost L*j) ≤ S.card := by
    rw [show S.card = ∑ w ∈ X, (room f L w).card from card_sigma _ _]
    calc
      _ = ∑ _ ∈ X, (A - cost L*j) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ _ := sum_le_sum fun _ h => Nat.sub_le_iff_le_add.mpr (mem_filter.mp h).2.1
  have hi : T.card ≤ Y.card * (cost L*(j+1)*(tags L).card) := by
    rw [show T.card = ∑ z ∈ Y, (spots f z ×ˢ tags L).card from card_sigma _ _]
    apply le_trans _ (sum_const_nat (s := Y) (m := cost L*(j+1)*(tags L).card)
      (f := fun _ => cost L*(j+1)*(tags L).card) (fun _ _ => rfl)).le
    refine sum_le_sum fun z hz => ?_
    rw [card_product]
    exact Nat.mul_le_mul_right _ (mem_filter.mp hz).2.2
  exact lo.trans ((card_le_card_of_injective hinj).trans hi)

def budget (L B : ℕ) := cost L + B * cost L * (tags L).card + 1

theorem iterate {f : Bool} {L A n t B : ℕ} (ht : budget L B * t ≤ A) :
    (stage f L A n 0).card * B^t ≤ (upto (n+L*t)).card := by
  suffices (stage f L A n 0).card * B^t ≤ (stage f L A n t).card from
    this.trans (card_filter_le _ _)
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,← Nat.mul_assoc]
    refine (Nat.mul_le_mul_right B (ih ((Nat.mul_le_mul_left _ (Nat.le_succ t)).trans ht))).trans ?_
    let D := cost L*(t+1)*(tags L).card
    have pos : 0 < A - cost L*t := by
      unfold budget at ht
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_succ (cost L)] at ht
      omega
    have h : B*D ≤ A - cost L*t := by
      apply Nat.le_sub_of_add_le
      refine le_trans ?_ ht
      unfold D budget
      rw [Nat.add_mul,Nat.add_mul,show B*(cost L*(t+1)*(tags L).card) =
        B * cost L * (tags L).card * (t+1) by ring,Nat.mul_succ (cost L)]
      omega
    by_cases hd : D = 0
    · have e : (stage f L A n t).card * (A-cost L*t) ≤ (stage f L A n (t+1)).card * D :=
        step f L A n t
      rw [hd,Nat.mul_zero] at e
      have he := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero e)).resolve_right pos.ne'
      simp [he]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hd)
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans (step f L A n t)

end
end MarbleWalk.Patterns
