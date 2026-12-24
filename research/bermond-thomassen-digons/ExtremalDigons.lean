import DegreeOrder

namespace BermondThomassenDigons
open Finset

/-- Ordered forbidden pairs when only a clique may carry digons.
Here a and b count selected vertices inside and outside the clique.
If b exceeds the omission budget, enlarging either part can only
increase the excess of the demand over the budget. -/
theorem clique_load {a b p r L : ℕ} (ha : a ≤ p) (hb : b ≤ r)
    (total : r*r + 2*p*r ≤ r + 2*((p+r)*L)) :
    b*b + 2*a*b ≤ b + 2*((a+b)*L) := by
  by_cases low : b ≤ L
  · nlinarith only [Nat.mul_le_mul_left a low,Nat.mul_le_mul_left b low,
      Nat.zero_le b,Nat.zero_le (b*L)]
  have l : 2*L + 1 ≤ r + b + 2*p := by omega
  have v : p*L + a*b ≤ p*b + a*L := by
    have t := Nat.mul_le_mul_left (p-a) (show L ≤ b by omega)
    conv => rhs; lhs; lhs; rw [show p = p-a+a by omega]
    conv => lhs; lhs; lhs; rw [show p = p-a+a by omega]
    nlinarith only [t]
  have e : b*b + 2*p*b ≤ b + 2*((p+b)*L) := by
    have z : r = r-b+b := by omega
    rw [z] at total l
    have u' := Nat.mul_le_mul_left (r-b) l
    nlinarith only [u',total]
  nlinarith only [e,v]

/-- Universal guarantee on the labelled n-vertex set. -/
def Forces (n d k : ℕ) : Prop :=
  ∀ (adj : Fin n → Fin n → Prop) [DecidableRel adj],
    (∀ x, ¬ adj x x) → (∀ x, d ≤ outDeg adj x) → HasDisjointDigons adj k

/-- All digons can be confined to a set of size 2k-1. -/
theorem clique_obstruction {n d k p : ℕ} (hp : p+1 = 2*k) (hn : 2*k ≤ n)
    (hd : d < n) (left : 2*n*d + n + p ≤ n*n + p*p) :
    ¬ Forces n d k := by
  classical
  obtain ⟨A,_,ca⟩ := exists_subset_card_eq
    (show p ≤ (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin]; omega)
  let L := n - 1 - d
  let r := n - p
  have eq : p + r = n := by dsimp [r]; omega
  have sum : r*r + 2*p*r ≤ r + 2*((p+r)*L) := by
    have e : L + d + 1 = n := by dsimp [L]; omega
    rw [← eq] at left e
    nlinarith only [left,congrArg (fun x => (p+r)*x) e]
  let P (x y : Fin n) := ¬(x ∈ A ∧ y ∈ A)
  have test (X : Finset (Fin n)) :
      (X.offDiag.filter fun e => P e.1 e.2).card ≤ 2 * (X.card * L) := by
    have e : X.offDiag.filter (fun z => P z.1 z.2) = X.offDiag \ (X ∩ A).offDiag := by
      ext z
      simp only [P,mem_filter,mem_sdiff,mem_offDiag,mem_inter]
      tauto
    have f := card_sdiff_add_card_inter X A
    have ra : (X \ A).card ≤ r := by
      have h := card_le_card (show X \ A ⊆ Aᶜ from fun _ hz => mem_compl.mpr (mem_sdiff.mp hz).2)
      rw [card_compl,Fintype.card_fin,ca] at h
      exact h
    have pa : (X ∩ A).card ≤ p := (card_le_card inter_subset_right).trans_eq ca
    have t := clique_load pa ra sum
    rw [e,card_sdiff_of_subset (offDiag_mono (show X ∩ A ⊆ X from inter_subset_left)),offDiag_card,offDiag_card]
    have ma := Nat.le_mul_self (X ∩ A).card
    rw [Nat.sub_le_iff_le_add]
    rw [← f,Nat.sub_le_iff_le_add]
    have v := Nat.sub_add_cancel ma
    nlinarith only [v,t]
  obtain ⟨adj,dec,irr,deg,ban⟩ := avoid_pairs P (fun _ _ h t => h t.symm) L test
  intro force
  obtain ⟨a,b,inj,dis⟩ := force adj irr (fun v => by
    have := deg v
    rw [Fintype.card_fin] at this
    dsimp [L] at this
    omega)
  have dom (i : Fin k) : a i ∈ A ∧ b i ∈ A :=
    not_not.mp (ban _ _ (dis i).1 (dis i).2)
  have sub : univ.image (Sum.elim a b) ⊆ A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    cases i with
    | inl j => exact (dom j).1
    | inr j => exact (dom j).2
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_sum,Fintype.card_fin,ca] at le
  omega

/-- Every digon can be required to meet a set of size k-1. -/
theorem star_obstruction {n d k : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (hd : d < n) (right : 2*d + 2 ≤ n+k) : ¬ Forces n d k := by
  classical
  obtain ⟨A,_,ca⟩ := exists_subset_card_eq
    (show k-1 ≤ (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin]; omega)
  let L := n - 1 - d
  let P (x y : Fin n) := x ∉ A ∧ y ∉ A
  have test (X : Finset (Fin n)) :
      (X.offDiag.filter fun e => P e.1 e.2).card ≤ 2 * (X.card * L) := by
    have e : X.offDiag.filter (fun z => P z.1 z.2) = (X \ A).offDiag := by
      ext z
      simp only [P,mem_filter,mem_sdiff,mem_offDiag]
      tauto
    have h := card_le_card (show X \ A ⊆ Aᶜ from fun _ hz => mem_compl.mpr (mem_sdiff.mp hz).2)
    rw [card_compl,Fintype.card_fin,ca] at h
    have b : (X \ A).card ≤ 2*L+1 := by dsimp [L]; omega
    have t := Nat.mul_le_mul_left (X \ A).card b
    have u := Nat.mul_le_mul_right L (card_le_card (sdiff_subset (s := X) (t := A)))
    rw [e,offDiag_card,Nat.sub_le_iff_le_add]
    nlinarith only [t,u]
  obtain ⟨adj,dec,irr,deg,ban⟩ := avoid_pairs P (fun _ _ h => h.symm) L test
  intro force
  obtain ⟨a,b,inj,dis⟩ := force adj irr (fun v => by
    have := deg v
    rw [Fintype.card_fin] at this
    dsimp [L] at this
    omega)
  let pick (i : Fin k) : Fin k ⊕ Fin k := if a i ∈ A then .inl i else .inr i
  have pinj : Function.Injective pick := by
    intro i j e
    have f (t : Fin k) : Sum.elim id id (pick t) = t := by unfold pick; split <;> rfl
    rw [← f i,← f j,e]
  have sub : univ.image (Sum.elim a b ∘ pick) ⊆ A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    by_cases h : a i ∈ A
    · simp [pick,h]
    have u : b i ∈ A := by
      by_contra y
      exact ban _ _ (dis i).1 (dis i).2 ⟨h,y⟩
    simpa [pick,h] using u
  have le := card_le_card sub
  rw [card_image_of_injective _ (inj.comp pinj),card_univ,Fintype.card_fin,ca] at le
  omega

theorem endpoint_iff {n d k p : ℕ} (hp : p + 1 = 2*k) (hn : 2*k ≤ n) (hd : d < n) :
    Forces n d k ↔ n*n + p*p < 2*n*d + n + p ∧ n + k < 2*d + 2 := by
  constructor
  · intro force
    exact ⟨lt_of_not_ge (fun l => clique_obstruction hp hn hd l force),
      lt_of_not_ge (fun r => star_obstruction (by omega) hn hd r force)⟩
  rintro ⟨l,r⟩ adj _ irr deg
  exact degree_order_packing adj irr hp hn hd (Fintype.card_fin _) deg l r

/-- The exact formulation in the degree-order note, with p = 2k-1 and r = n-p. -/
theorem degree_order_iff {n d k p r : ℕ} (hp : p + 1 = 2*k) (hn : 2*k ≤ n)
    (hr : n = p + r) (hd : d < n) :
    Forces n d k ↔ p ≤ d ∧ n + k - 2 < 2*d ∧ r.choose 2 < p + n*(d-p) := by
  rw [endpoint_iff hp hn hd,Nat.choose_two_right,Nat.div_lt_iff_lt_mul (by decide : 0 < 2),
    Nat.mul_sub_one]
  have rr := Nat.le_mul_self r
  constructor
  · rintro ⟨l,t⟩
    have pd : p ≤ d := by
      by_contra h
      have ne := Nat.mul_le_mul_left n (show d+1 ≤ p by omega)
      rw [hr] at ne l
      nlinarith only [ne,l,Nat.zero_le (r*r),Nat.zero_le r]
    refine ⟨pd,by omega,?_⟩
    rw [hr] at l ⊢
    have e := congrArg (fun u => (p+r)*u) (Nat.sub_add_cancel pd)
    rw [Nat.sub_lt_iff_lt_add rr]
    nlinarith only [l,e]
  · rintro ⟨pd,t,l⟩
    refine ⟨?_,by omega⟩
    rw [hr] at l ⊢
    have e := congrArg (fun u => (p+r)*u) (Nat.sub_add_cancel pd)
    rw [Nat.sub_lt_iff_lt_add rr] at l
    nlinarith only [l,e]

end BermondThomassenDigons
