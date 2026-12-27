import GPDegreeProfile

/-!
# Following an exterior path up to the target capacity

Leave y in the terminal set. The first prefix contains just p and the
last allowed prefix omits q. At either end the comparison involves only
the exterior set W and these distinguished vertices.
-/

namespace GPInterval.Rank.Pair.Gap
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {W P : Finset V} {y p q v : V} {t k : ℕ} {s : V → ℕ}

omit [Fintype V] in
theorem advance (ord : PathOrder U P s) (hv : v ∈ P) (vk : s v = k) :
    insert v (before P s k) = before P s (k + 1) := by
  ext u
  simp only [mem_insert, before, mem_filter]
  constructor
  · rintro (rfl | ⟨hu, h⟩)
    · exact ⟨hv, by omega⟩
    · exact ⟨hu, by omega⟩
  rintro ⟨hu, h⟩
  by_cases small : s u < k
  · exact .inr ⟨hu, small⟩
  exact .inl (ord.inj _ hu _ hv (by omega))

/-- The final allowed prefix leaves at most two extra vertices, y and q.
Intermediate capacities drop by at most one per step. -/
theorem middle_prefix_cap (m : MissingDegree U t) (ord : PathOrder U P s)
    (hp : p ∈ P) (first : s p = 0) (last : q ∈ P → s q + 1 = P.card)
    (pq : p ≠ q) (yp : y ∉ P) (start : t ≤ cap U (insert y (W.erase p)))
    (finish : cap U (W \ P) + 2 ≤ t) :
    ∃ k, 0 < k ∧ k ≤ P.card ∧ q ∉ before P s k ∧
      cap U (insert y (W \ before P s k)) = t := by
  classical
  obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
  let H := fun k => insert y (W \ before P s k)
  let n := if q ∈ P then s q else P.card
  have pn : 0 < n := by
    unfold n
    split
    · next hq => exact Nat.pos_of_ne_zero fun e => pq (ord.inj _ hp _ hq (first.trans e.symm))
    exact card_pos.mpr ⟨p,hp⟩
  have nle : n ≤ P.card := by unfold n; split <;> [exact (ord.lt _ ‹q ∈ P›).le; exact le_rfl]
  have endcap : cap U (H n) ≤ t := by
    have sub : W \ P ⊆ H n :=
      fun _ h => mem_insert_of_mem (sdiff_subset_sdiff (Subset.refl W) (filter_subset _ _) h)
    have dif : H n \ (W \ P) ⊆ {y,q} := by
      intro z hz
      obtain ⟨ins, out⟩ := mem_sdiff.mp hz
      simp only [H, mem_insert, mem_singleton, mem_sdiff] at ins out ⊢
      rcases ins with e | ⟨inW, late⟩
      · exact .inl e
      have hz : z ∈ P := by_contra fun h => out ⟨inW,h⟩
      have lo : n ≤ s z := le_of_not_gt fun h => late (mem_filter.mpr ⟨hz,h⟩)
      have hi := ord.lt _ hz
      by_cases hq : q ∈ P
      · simp only [n, ite_eq_left hq] at lo
        exact .inr (ord.inj _ hz _ hq (by have := last hq; omega))
      simp only [n, ite_eq_right hq] at lo
      exact (hi.not_ge lo).elim
    exact (cap_growth U D o _ _ sub).trans
      ((Nat.add_le_add_left ((card_le_card dif).trans card_le_two) _).trans finish)
  have ex : ∃ j, 0 < j ∧ cap U (H j) ≤ t := ⟨n,pn,endcap⟩
  obtain ⟨pos, low⟩ := Nat.find_spec ex
  have kn : Nat.find ex ≤ n := Nat.find_min' ex ⟨pn,endcap⟩
  have le := kn.trans nle
  refine ⟨Nat.find ex, pos, le, ?_, le_antisymm low ?_⟩
  · intro e
    obtain ⟨hq, lt⟩ := mem_filter.mp e
    simp only [n, ite_eq_left hq] at kn
    exact lt.not_ge kn
  obtain ⟨j, eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change t ≤ cap U (H (Nat.find ex))
  rw [eq, Nat.succ_eq_add_one] at le ⊢
  by_cases zero : j = 0
  · have one : before P s 1 = {p} := by
      ext v
      simp only [before, mem_filter, mem_singleton]
      exact ⟨fun h => ord.inj v h.1 p hp (by have := h.2; omega),
        fun e => by subst v; exact ⟨hp, first.trans_lt Nat.one_pos⟩⟩
    simpa only [H, zero, Nat.zero_add, one, sdiff_singleton_eq_erase] using start
  have prev : t < cap U (H j) :=
    lt_of_not_ge fun h => Nat.find_min ex (show j < Nat.find ex by omega)
      ⟨Nat.pos_of_ne_zero zero, h⟩
  obtain ⟨v, hv, sv⟩ := ord.onto j le
  have yv : y ≠ v := fun e => yp (e.symm ▸ hv)
  have step : H (j+1) = (H j).erase v := by
    unfold H
    rw [← advance ord hv sv, sdiff_insert, erase_insert_of_ne yv]
  have dif : H j \ (H j).erase v ⊆ {v} := by
    intro z hz
    obtain ⟨ins,out⟩ := mem_sdiff.mp hz
    exact mem_singleton.mpr (by_contra fun h => out (mem_erase.mpr ⟨h,ins⟩))
  rw [step]
  have := cap_growth U D o ((H j).erase v) (H j) (erase_subset _ _)
  have := (card_le_card dif).trans_eq (card_singleton _)
  omega

end GPInterval.Rank.Pair.Gap
