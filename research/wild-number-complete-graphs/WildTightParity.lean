import WildTightPartition

/-! # A parity obstruction from the fourth matching -/

namespace WildFour.Factorization.Rooted.Design.Tight
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V} {Q : Finset V}

private theorem enlarge (q : Q ∈ pieces F {a,b})
    (h : ∀ x ∈ Q, F.mate c x ∈ Q) : Q ∈ pieces F {a,c} := by
  obtain ⟨sz,st⟩ := piece_iff.mp q
  refine piece_iff.mpr ⟨sz,?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact st _ (by simp)
  · exact h

theorem fixed_regular (q : Q ∈ pieces F {a,b}) (h : ∀ x ∈ Q, F.mate c x ∈ Q) :
    Q ∈ regular F a b c := by
  have r : Q ∈ pieces F {b,a} := by rw [pair_comm]; exact q
  exact mem_filter.mpr ⟨q,fun _ hx => ⟨piece_out (enlarge q h) hx,
    piece_out (enlarge r h) hx⟩⟩

omit [Fintype V] [Fintype C] [DecidableEq C] in
private theorem invariant (fix : Q.image (F.mate c) = Q) :
    ∀ x ∈ Q, F.mate c x ∈ Q := by
  intro x hx
  have h := mem_image_of_mem (F.mate c) hx
  rwa [fix] at h

theorem send_fixed (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (ad : Good F a d) (bd : Good F b d) (cd : Good F c d)
    (q : Q ∈ regular F a b c) (fix : Q.image (F.mate c) = Q)
    (no : ∀ z ∈ Q, F.mate d z ∉ hole F a b ∩ hole F a c ∩ hole F b c) :
    Q.image (F.mate d) ∈ regular F a b c ∧
    (Q.image (F.mate d)).image (F.mate c) = Q.image (F.mate d) ∧
    Q.image (F.mate d) ≠ Q := by
  have p := (mem_filter.mp q).1
  have h := invariant fix
  have r : Q ∈ pieces F {b,a} := by rw [pair_comm]; exact p
  have u : Q ∈ pieces F {c,a} := by rw [pair_comm]; exact enlarge p h
  have k := (piece_iff.mp p).2 b (by simp)
  have ha := fun (x : V) (hx : x ∈ Q) => image_commute nv ab ac bc ad bd cd p h no hx
  have hb (x) (hx : x ∈ Q) := image_commute nv ab.flip bc ac bd ad cd r h
    (by rw [reverse_hole F b a,inter_assoc,inter_comm (hole F b c),← inter_assoc]; exact no) hx
  have hc (x) (hx : x ∈ Q) := image_commute nv ac.flip bc.flip ab cd ad bd u k
    (by rw [reverse_hole F c a,reverse_hole F c b,inter_comm,← inter_assoc]; exact no) hx
  have eq : (Q.image (F.mate d)).image (F.mate c) = Q.image (F.mate d) := by
    calc
      _ = (Q.image (F.mate c)).image (F.mate d) := by
        rw [image_image,image_image]
        exact image_congr fun x hx => hc x hx
      _ = _ := by rw [fix]
  refine ⟨fixed_regular (send_piece p ha hb) (invariant eq),eq,fun same => ?_⟩
  have size := (piece_iff.mp p).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by omega)
  have diag := piece_diag ab ac bc p h hx
  have diag' := piece_diag ab ad bd p (invariant same) hx
  exact cd.ne (F.colour_mate_inj x (diag.trans diag'.symm))

private theorem parity {A : Type*} [DecidableEq A] (f : A → A) (s : Finset A)
    (h : ∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x) : s.card % 2 = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases p : 0 < s.card
    · obtain ⟨x,hx⟩ := card_pos.mp p
      obtain ⟨y,eq,ne⟩ := h x hx
      let t := (s.erase x).erase (f x)
      have sub : t ⊆ s := (erase_subset ..).trans (erase_subset ..)
      have ny : f x ∈ s.erase x := mem_erase.mpr ⟨ne,y⟩
      have size : t.card + 2 = s.card := by
        unfold t
        rw [card_erase_of_mem ny,card_erase_of_mem hx]
        have pos := card_pos.mpr ⟨_,ny⟩
        rw [card_erase_of_mem hx] at pos
        omega
      have small : t ⊂ s := ⟨sub,fun k => by have := card_le_card k; omega⟩
      have hold (z) (hz : z ∈ t) : f z ∈ t ∧ f (f z) = z ∧ f z ≠ z := by
        obtain ⟨mem,inv,diff⟩ := h z (sub hz)
        refine ⟨?_,inv,diff⟩
        simp only [t,mem_erase] at hz ⊢
        grind
      have := ih _ small hold
      omega
    · omega

theorem regular_even (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (ad : Good F a d) (bd : Good F b d) (cd : Good F c d)
    (no : ∀ Q ∈ regular F a b c, ∀ z ∈ Q,
        F.mate d z ∉ hole F a b ∩ hole F a c ∩ hole F b c) :
    (regular F a b c).card % 2 = 0 := by
  let f (Q : Finset V) :=
    if Q.image (F.mate c) = Q then Q.image (F.mate d) else Q.image (F.mate c)
  refine parity f _ (fun Q q => ?_)
  by_cases eq : Q.image (F.mate c) = Q
  · obtain ⟨r,s,t⟩ := send_fixed nv ab ac bc ad bd cd q eq (no Q q)
    simp only [f,ite_eq_left eq,ite_eq_left s,twice_image]
    exact ⟨r,True.intro,t⟩
  · have ne : (Q.image (F.mate c)).image (F.mate c) ≠ Q.image (F.mate c) := by
      rw [twice_image]
      exact Ne.symm eq
    change f Q ∈ _ ∧ f (f Q) = _ ∧ _
    rw [show f Q = Q.image (F.mate c) by simp [f,eq]]
    exact ⟨send_regular ac bc q,(ite_eq_right ne).trans (twice_image ..),eq⟩

end WildFour.Factorization.Rooted.Design.Tight
