import SuffixEntropy

/-!
# Equality one step past the ordinary selection threshold

On h+c−1 points with h+2 ≤ c, suppose that every (h+1)-set
contains a nonempty member of a union-closed family, but no c-set
belongs to it. Then c−1 distinct singletons belong to the family.
Contract a smallest nonempty member in any (h+1)-set and apply
the Frankl–Katona selection lemma from SuffixEntropy.
-/

namespace Stars

open Finset

variable {V : Type*} [DecidableEq V]

theorem select_singletons (W : Finset V) (h c : ℕ) (size : W.card + 1 = h + c)
    (gap : h + 2 ≤ c) (Good : Finset V → Prop)
    (join : ∀ {S T}, Good S → Good T → Good (S ∪ T))
    (pieces : ∀ P ⊆ W, P.card = h + 1 → ∃ T ⊆ P, T.Nonempty ∧ Good T)
    (miss : ∀ S ⊆ W, S.card = c → ¬ Good S) :
    ∃ Z ⊆ W, Z.card = c - 1 ∧ ∀ z ∈ Z, Good {z} := by
  classical
  have small (P : Finset V) (sub : P ⊆ W) (card : P.card = h + 1) :
      ∃ x ∈ P, Good {x} := by
    let Q := P.powerset.filter (fun T => T.Nonempty ∧ Good T)
    obtain ⟨R, rp, nr, gr⟩ := pieces P sub card
    have qne : Q.Nonempty := ⟨R, mem_filter.mpr ⟨mem_powerset.mpr rp, nr, gr⟩⟩
    obtain ⟨T, tq, least⟩ := exists_min_image Q Finset.card qne
    obtain ⟨tp, nt, gt⟩ := mem_filter.mp tq
    have tp' := mem_powerset.mp tp
    have tw := tp'.trans sub
    obtain ⟨x, hx⟩ := nt
    by_cases one : T.card = 1
    · have eq : {x} = T := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by simp [one])
      exact ⟨x, tp' hx, eq.symm ▸ gt⟩
    have low := card_pos.mpr (show T.Nonempty from ⟨x, hx⟩)
    have upper := card_le_card tp'
    have rem := card_sdiff_of_subset tw
    let G (S : Finset V) := Good (T ∪ S)
    have ge : G ∅ := by simpa [G] using gt
    have gu {S U : Finset V} (hs : G S) (hu : G U) : G (S ∪ U) := by
      change Good (T ∪ (S ∪ U))
      rw [← union_self T, union_union_union_comm]
      exact join hs hu
    have more (S : Finset V) (sw : S ⊆ W \ T)
        (cs : S.card = min ((W \ T).card - (c - T.card) + 1) (c - T.card)) :
        ∃ U ⊆ S, U.Nonempty ∧ G U := by
      have sep : Disjoint S T := disjoint_left.mpr fun _ hs => (mem_sdiff.mp (sw hs)).2
      have room : h + 1 ≤ (S ∪ T.erase x).card := by
        rw [card_union_of_disjoint (disjoint_of_subset_right (erase_subset _ _) sep),
          card_erase_of_mem hx]
        omega
      obtain ⟨P', sub', count⟩ := exists_subset_card_eq room
      have inside : P' ⊆ W := sub'.trans
        (union_subset (sw.trans sdiff_subset) ((erase_subset _ _).trans tw))
      obtain ⟨U, up, ne, good⟩ := pieces P' inside count
      have cover := up.trans sub'
      have us : U \ T ⊆ S := by
        intro y hy
        obtain ⟨yu, yt⟩ := mem_sdiff.mp hy
        exact (mem_union.mp (cover yu)).resolve_right fun yx => yt (mem_of_mem_erase yx)
      have nonempty : (U \ T).Nonempty := by
        apply sdiff_nonempty.mpr
        intro ut
        have uq : U ∈ Q := mem_filter.mpr ⟨mem_powerset.mpr (ut.trans tp'), ne, good⟩
        have ue : U ⊆ T.erase x := by
          intro y hy
          exact (mem_union.mp (cover hy)).resolve_left fun ys => disjoint_left.mp sep ys (ut hy)
        have e := card_le_card ue
        rw [card_erase_of_mem hx] at e
        have l := least U uq
        omega
      refine ⟨U \ T, us, nonempty, ?_⟩
      change Good (T ∪ (U \ T))
      rw [union_sdiff_self_eq_union]
      exact join gt good
    obtain ⟨S, sw, count, hit⟩ :=
      select_exact (W \ T) (c - T.card) (by omega) G ge gu more
    have sep : Disjoint T S := disjoint_left.mpr fun _ ht hs => (mem_sdiff.mp (sw hs)).2 ht
    exact (miss (T ∪ S) (union_subset tw (sw.trans sdiff_subset))
      (by rw [card_union_of_disjoint sep]; omega) hit).elim
  have few : (W.filter (fun z => ¬ Good {z})).card ≤ h := by
    by_contra! fail
    obtain ⟨P, sub, card⟩ := exists_subset_card_eq fail
    obtain ⟨x, hx, gx⟩ := small P (sub.trans (filter_subset _ _)) card
    exact (mem_filter.mp (sub hx)).2 gx
  have many := card_filter_add_card_filter_not (s := W) (fun z => Good {z})
  obtain ⟨Z, sub, card⟩ :=
    exists_subset_card_eq (show c - 1 ≤ (W.filter (fun z => Good {z})).card by omega)
  exact ⟨Z, sub.trans (filter_subset _ _), card, fun z hz => (mem_filter.mp (sub hz)).2⟩

end Stars
