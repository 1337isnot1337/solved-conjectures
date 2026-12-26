import WildFourDefs

/-!
# Four-vertex links in an edge-coloured complete graph

For a fixed triple, each of the three edges determines a unique mate of
the opposite vertex in its colour. The three mates can coincide and are
counted with multiplicity. A five-set is rainbow if all its four-element
faces have zero link.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C] (F : Factorization V C)

/-- The number of ways to pair four distinct vertices in a single colour. -/
def link (z a b c : V) : ℕ :=
  if z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then
    (if F.colour b c = F.colour z a then 1 else 0) +
    (if F.colour a c = F.colour z b then 1 else 0) +
    (if F.colour z c = F.colour a b then 1 else 0)
  else 0

theorem link_swap (z a b c : V) : F.link z a b c = F.link z b a c := by
  simp only [link, F.symm b a, ne_comm, and_comm, and_left_comm,
    add_comm, eq_comm]

theorem link_flip (z a b c : V) : F.link z a b c = F.link z a c b := by
  simp only [link, F.symm c b, ne_comm, and_left_comm,
    add_comm, add_left_comm, eq_comm]

theorem link_root (z a b c : V) : F.link z a b c = F.link a z b c := by
  simp only [link, F.symm a z, ne_comm, and_left_comm,
    add_comm, add_left_comm, eq_comm]

omit [DecidableEq C] in
private theorem mate_out {z a b : V} (za : z ≠ a) (zb : z ≠ b) (ab : a ≠ b) :
    F.mate (F.colour z a) b ∉ ({z,a,b} : Finset V) := by
  have h : F.mate (F.colour z a) z = a := (F.edge _ z a za).mp rfl
  have h' : F.mate (F.colour z a) a = z := (F.edge _ a z za.symm).mp (F.symm a z)
  simp only [mem_insert, mem_singleton]
  rintro (e | e | e)
  · exact ab (F.mate_inj _ (h'.trans e.symm))
  · exact zb (F.mate_inj _ (h.trans e.symm))
  · exact F.ne _ _ e

private theorem link_eval {z a b : V} (za : z ≠ a) (zb : z ≠ b) (ab : a ≠ b) (x : V) :
    F.link z a b x =
      (if F.mate (F.colour z a) b = x then 1 else 0) +
      (if F.mate (F.colour z b) a = x then 1 else 0) +
      (if F.mate (F.colour a b) z = x then 1 else 0) := by
  by_cases hx : x ∈ ({z,a,b} : Finset V)
  · have h₁ := F.mate_out za zb ab
    have h₂ := F.mate_out zb za ab.symm
    have h₃ := F.mate_out ab za.symm zb.symm
    simp only [mem_insert, mem_singleton, not_or] at hx h₁ h₂ h₃
    rcases hx with rfl | rfl | rfl <;> simp [link, h₁, h₂, h₃]
  simp only [mem_insert, mem_singleton, not_or] at hx
  have ⟨zx, ax, bx⟩ := And.intro (Ne.symm hx.1) (And.intro (Ne.symm hx.2.1) (Ne.symm hx.2.2))
  rw [link, ite_eq_left ⟨za,zb,zx,ab,ax,bx⟩]
  simp only [F.edge _ _ _ bx, F.edge _ _ _ ax, F.edge _ _ _ zx]

variable [Fintype V]

theorem link_sum {z a b : V} (za : z ≠ a) (zb : z ≠ b) (ab : a ≠ b) :
    ∑ x, F.link z a b x = 3 := by
  simp_rw [F.link_eval za zb ab]
  rw [sum_add_distrib, sum_add_distrib]
  simp

section Rainbow

omit [Fintype V]

/-- A four-set with zero link cannot be covered by a single matching. -/
private theorem free_four {z a b c : V} (h : F.link z a b c = 0)
    (hs : ({z,a,b,c} : Finset V).card = 4) (d : C) :
    ¬∀ x ∈ ({z,a,b,c} : Finset V), F.mate d x ∈ ({z,a,b,c} : Finset V) := by
  have sep : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    simp only [card_insert_eq_ite, card_singleton, mem_insert, mem_singleton] at hs
    split_ifs at hs <;> first | contradiction | tauto
  intro all
  have hz := all z (by simp)
  have ha := all a (by simp)
  have hb := all b (by simp)
  simp only [mem_insert, mem_singleton] at hz ha hb
  have hz' := F.ne d z
  have ha' := F.ne d a
  have hb' := F.ne d b
  have hi := F.invol d z
  have inj (x y : V) (e : F.mate d x = F.mate d y) : x = y := F.mate_inj d e
  have pairs : (F.mate d z = a ∧ F.mate d b = c) ∨
      (F.mate d z = b ∧ F.mate d a = c) ∨
      (F.mate d z = c ∧ F.mate d a = b) := by
    grind
  have paint {x y : V} (e : F.mate d x = y) : F.colour x y = d := by
    rw [← e, F.mate_colour]
  rw [link, ite_eq_left sep] at h
  rcases pairs with ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f⟩ <;> simp [paint e, paint f] at h

omit [DecidableEq C] in
private theorem matched_end {S : Finset V} {d : C} {a : V} (ha : a ∈ F.ends S d) :
    F.mate d a ∈ F.ends S d :=
  mem_filter.mpr ⟨(mem_filter.mp ha).2, by rw [F.invol]; exact (mem_filter.mp ha).1⟩

/-- Two matching edges would cover a four-set obtained by deleting a vertex. -/
theorem rainbow_of_faces {S : Finset V} (h5 : S.card = 5)
    (faces : ∀ x ∈ S, ∃ z a b c, S.erase x = {z,a,b,c} ∧ F.link z a b c = 0) (d : C) :
    (F.ends S d).card = 0 ∨ (F.ends S d).card = 2 := by
  by_cases h : (F.ends S d).card = 0
  · exact .inl h
  right
  obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  have hm := F.matched_end ha
  by_cases sub : F.ends S d ⊆ {a, F.mate d a}
  · have eq : F.ends S d = {a, F.mate d a} :=
      Subset.antisymm sub (by simp [Finset.insert_subset_iff, ha, hm])
    rw [eq, card_pair (F.ne d a).symm]
  obtain ⟨b, hb, out⟩ := not_subset.mp sub
  simp only [mem_insert, mem_singleton, not_or] at out
  let A : Finset V := {a,F.mate d a,b,F.mate d b}
  have bm : F.mate d b ≠ a := fun e => out.2 ((F.invol d b).symm.trans (congrArg (F.mate d) e))
  have h4 : A.card = 4 := by
    unfold A
    rw [card_insert_of_notMem (by simp [(F.ne d a).symm, Ne.symm out.1, bm.symm]),
        card_insert_of_notMem (by simp [Ne.symm out.2, (F.mate_inj d).ne (Ne.symm out.1)]),
        card_pair (F.ne d b).symm]
  have subA : A ⊆ S := by
    simp [A, Finset.insert_subset_iff, (mem_filter.mp ha).1, (mem_filter.mp ha).2,
      (mem_filter.mp hb).1, (mem_filter.mp hb).2]
  obtain ⟨x, hx, omitx⟩ := exists_mem_notMem_of_card_lt_card (show A.card < S.card by omega)
  have eq : A = S.erase x := by
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_erase.mpr ⟨fun e => omitx (e ▸ hy), subA hy⟩
    · rw [card_erase_of_mem hx, h5, h4]
  obtain ⟨z, u, v, w, face, clear⟩ := faces x hx
  rw [face] at eq
  rw [eq] at h4
  exfalso
  apply F.free_four clear h4 d
  rw [← eq]
  simp [A, F.invol]

/-- A concrete five-vertex version, with the zero-link tests in lexicographic order. -/
theorem rainbow_five {a b c d x : V} (h5 : ({a,b,c,d,x} : Finset V).card = 5)
    (abcd : F.link a b c d = 0) (abcx : F.link a b c x = 0)
    (abdx : F.link a b d x = 0) (acdx : F.link a c d x = 0)
    (bcdx : F.link b c d x = 0) :
    ∀ e, (F.ends {a,b,c,d,x} e).card = 0 ∨ (F.ends {a,b,c,d,x} e).card = 2 := by
  apply F.rainbow_of_faces h5
  have sep : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ x ∧ b ≠ c ∧ b ≠ d ∧ b ≠ x ∧
      c ≠ d ∧ c ≠ x ∧ d ≠ x := by
    simp only [card_insert_eq_ite, card_singleton, mem_insert, mem_singleton] at h5
    split_ifs at h5 <;> first | contradiction | tauto
  intro y hy
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · refine ⟨b,c,d,x,?_,bcdx⟩
    ext; simp only [mem_erase, mem_insert, mem_singleton]; grind
  · refine ⟨a,c,d,x,?_,acdx⟩
    ext; simp only [mem_erase, mem_insert, mem_singleton]; grind
  · refine ⟨a,b,d,x,?_,abdx⟩
    ext; simp only [mem_erase, mem_insert, mem_singleton]; grind
  · refine ⟨a,b,c,x,?_,abcx⟩
    ext; simp only [mem_erase, mem_insert, mem_singleton]; grind
  · refine ⟨a,b,c,d,?_,abcd⟩
    ext; simp only [mem_erase, mem_insert, mem_singleton]; grind

end Rainbow

end WildFour.Factorization
