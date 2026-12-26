import WildRegularDefs

/-!
# An independent triple through a prescribed vertex

Join each vertex to its permutation image and its matching partner.
If no independent triple contains a, the non-neighbours of a other
than a form a clique. The degree bound forces a four-vertex component.
On both this component and the remaining four vertices the permutation
forms a four-cycle, with opposite points paired by the matching.
-/

namespace WildFour.Factorization
open Finset

variable {X : Type*} [DecidableEq X] {P : Equiv.Perm X} {M : X → X}

private def around (P : Equiv.Perm X) (M : X → X) (a : X) :=
  ({a, P a, P.symm a, M a} : Finset X)

private theorem separated (inv : Function.Involutive M) {a b : X} (h : b ∉ around P M a) :
    a ≠ b ∧ P a ≠ b ∧ P b ≠ a ∧ M a ≠ b ∧ M b ≠ a := by
  simp only [around, mem_insert, mem_singleton, not_or] at h
  exact ⟨Ne.symm h.1, Ne.symm h.2.1, mt P.eq_symm_apply.mpr h.2.2.1,
    Ne.symm h.2.2.2, mt inv.eq_iff.mp h.2.2.2⟩

private theorem avoid_three (der : ∀ x, P x ≠ x) (inv : Function.Involutive M)
    (free : ∀ x, M x ≠ x) {a b c : X} (ab : b ∉ around P M a) (ac : c ∉ around P M a)
    (bc : c ∉ around P M b) :
    ∃ I : Finset X, I.card = 3 ∧ a ∈ I ∧ Avoids P M I := by
  obtain ⟨ab', pab, pba, mab, mba⟩ := separated inv ab
  obtain ⟨ac', pac, pca, mac, mca⟩ := separated inv ac
  obtain ⟨bc', pbc, pcb, mbc, mcb⟩ := separated inv bc
  refine ⟨{a,b,c}, by simp [ab', ac', bc'], by simp, ?_⟩
  simp [Avoids, der, free, pab, pba, mab, mba, pac, pca, mac, mca, pbc, pcb, mbc, mcb]

private theorem distinct_tail {a b c d : X} (size : ({a,b,c,d} : Finset X).card = 4) :
    b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h := card_insert_le a ({b,c,d} : Finset X)
  rw [size] at h
  have out : b ∉ ({c,d} : Finset X) := by
    intro inside
    rw [card_insert_of_mem inside] at h
    have : ({c,d} : Finset X).card ≤ 2 := card_le_two
    omega
  simp only [mem_insert, mem_singleton, not_or] at out
  refine ⟨out.1, out.2, ?_⟩
  rintro rfl
  have : ({b,c} : Finset X).card ≤ 2 := card_le_two
  simp only [insert_eq_of_mem (mem_singleton_self c)] at h
  omega

/-- A closed four-set with a vertex of degree three. Write b and c
for the successor and predecessor of a, and d for its partner.
The only possible cycle is a,b,d,c. -/
private theorem square_on (der : ∀ x, P x ≠ x) (inv : Function.Involutive M)
    (free : ∀ x, M x ≠ x) {a : X} (size : (around P M a).card = 4)
    (closed : ∀ x ∈ around P M a, P x ∈ around P M a ∧ M x ∈ around P M a) :
    ∀ x ∈ around P M a, P (P x) = M x := by
  let b := P a
  let c := P.symm a
  let d := M a
  have pa : P a = b := rfl
  have pc : P c = a := P.apply_symm_apply _
  have ma : M a = d := rfl
  have md : M d = a := inv _
  have ba : b ≠ a := der _
  have da : d ≠ a := free _
  obtain ⟨bc, bd, cd⟩ : b ≠ c ∧ b ≠ d ∧ c ≠ d := distinct_tail size
  have mem (x : X) : x ∈ around P M a ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
    simp only [around, mem_insert, mem_singleton, b, c, d]
  obtain ⟨hb, mb'⟩ := closed b ((mem b).mpr (.inr (.inl rfl)))
  have hd := (closed d ((mem d).mpr (.inr (.inr (.inr rfl))))).1
  have pd : P d = c := by
    rcases (mem _).mp hd with h | h | h | h
    · exact (cd.symm (P.injective (h.trans pc.symm))).elim
    · exact (da (P.injective (h.trans pa.symm))).elim
    · exact h
    exact (der d h).elim
  have pb : P b = d := by
    rcases (mem _).mp hb with h | h | h | h
    · exact (bc (P.injective (h.trans pc.symm))).elim
    · exact (der b h).elim
    · exact (bd (P.injective (h.trans pd.symm))).elim
    exact h
  have mb : M b = c := by
    rcases (mem _).mp mb' with h | h | h | h
    · exact (bd (inv.injective (h.trans md.symm))).elim
    · exact (free b h).elim
    · exact h
    exact (ba (inv.injective (h.trans ma.symm))).elim
  have mc : M c = b := inv.eq_iff.mpr mb.symm
  intro x hx
  rcases (mem x).mp hx with rfl | rfl | rfl | rfl
  · rw [pa, pb, ma]
  · rw [pb, pd, mb]
  · rw [pc, pa, mc]
  rw [pd, pc, md]

/-- On eight points, a prescribed vertex belongs to an independent
triple unless the square of the derangement equals the matching. -/
theorem regular_graph {X : Type*} [Fintype X] [DecidableEq X] (size : Fintype.card X = 8)
    (P : Equiv.Perm X) (M : X → X) (der : ∀ x, P x ≠ x) (inv : Function.Involutive M)
    (free : ∀ x, M x ≠ x) (a : X) :
    (∃ I : Finset X, I.card = 3 ∧ a ∈ I ∧ Avoids P M I) ∨ (∀ x, P (P x) = M x) := by
  apply or_iff_not_imp_left.mpr
  intro none
  let S := (around P M a)ᶜ
  have low : 4 ≤ S.card := by
    have : (around P M a).card ≤ 4 := card_le_four
    unfold S
    rw [card_compl, size]
    omega
  have full (b : X) (hb : b ∈ S) : S = around P M b := by
    refine eq_of_subset_of_card_le ?_ (le_trans card_le_four low)
    intro c hc
    by_contra bc
    exact none (avoid_three der inv free (mem_compl.mp hb) (mem_compl.mp hc) bc)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < S.card by omega)
  have four : S.card = 4 := le_antisymm (by rw [full b hb]; exact card_le_four) low
  have other : (around P M a).card = 4 := by
    have h := four
    unfold S at h
    rw [card_compl, size] at h
    omega
  have closed (x : X) (hx : x ∈ S) : P x ∈ S ∧ M x ∈ S := by
    rw [full x hx]
    simp [around]
  have outside (x : X) (hx : x ∈ around P M a) :
      P x ∈ around P M a ∧ M x ∈ around P M a := by
    constructor
    · by_contra miss
      have h := full (P x) (mem_compl.mpr miss)
      have xs : x ∈ S := by rw [h]; simp [around]
      exact mem_compl.mp xs hx
    by_contra miss
    have h := full (M x) (mem_compl.mpr miss)
    have xs : x ∈ S := by rw [h]; simp [around, inv x]
    exact mem_compl.mp xs hx
  intro x
  by_cases hx : x ∈ around P M a
  · exact square_on der inv free other outside x hx
  have xs : x ∈ S := mem_compl.mpr hx
  rw [full b hb] at four closed xs
  exact square_on der inv free four closed x xs

end WildFour.Factorization
