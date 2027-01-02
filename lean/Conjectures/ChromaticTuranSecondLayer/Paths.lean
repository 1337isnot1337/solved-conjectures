import Conjectures.ChromaticTuranSecondLayer.Rigid

/-!
# Equality forces short paths with fixed witnesses

A component with at most three edges and all degrees at most two is a path. In the equality case
each middle root of the path has exactly one charged vertex. For three edges a recoloring shows
that the two charged vertices sit at the two ends.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {P R : Type*} [Fintype P] [Fintype R] {T : SimpleGraph P} {root : R → P}
  {S : R → Finset (Sym2 P)}

/-- The roots `v 0, ..., v c` are a path of `T` that fills the component `C`. -/
structure PathOn (T : SimpleGraph P) (C : Finset P) (c : ℕ) (v : ℕ → P) : Prop where
  inj : ∀ a ≤ c, ∀ b ≤ c, v a = v b → a = b
  mem : ∀ j, j ∈ C ↔ ∃ a ≤ c, v a = j
  adj : ∀ a ≤ c, ∀ b ≤ c, T.Adj (v a) (v b) ↔ a + 1 = b ∨ b + 1 = a

/-- The edges of a path of roots. -/
def edgeAt (v : ℕ → P) (e : ℕ) : Sym2 P := s(v e, v (e + 1))

namespace PathOn

variable {C : Finset P} {c : ℕ} {v : ℕ → P}

lemma reverse (h : PathOn T C c v) : PathOn T C c fun a => v (c - a) where
  inj a ha b hb hab := by have := h.inj _ (Nat.sub_le c a) _ (Nat.sub_le c b) hab; omega
  mem j := by
    rw [h.mem]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨c - a, Nat.sub_le _ _, by rw [Nat.sub_sub_self ha]⟩
    · rintro ⟨a, -, rfl⟩; exact ⟨c - a, Nat.sub_le _ _, rfl⟩
  adj a ha b hb := by rw [h.adj _ (Nat.sub_le _ _) _ (Nat.sub_le _ _)]; omega

lemma edge_mem (h : PathOn T C c v) {e : ℕ} (he : e < c) : edgeAt v e ∈ T.edgeSet :=
  (h.adj e he.le (e + 1) he).2 (Or.inl rfl)

lemma mem_edgeAt (h : PathOn T C c v) {e a : ℕ} (he : e < c) (ha : a ≤ c) :
    v a ∈ edgeAt v e ↔ a = e ∨ a = e + 1 := by
  rw [edgeAt, Sym2.mem_iff]
  exact ⟨fun h1 => h1.imp (h.inj a ha e he.le) (h.inj a ha (e + 1) he),
    fun h1 => h1.imp (fun h => congrArg v h) fun h => congrArg v h⟩

lemma edgeAt_inj (h : PathOn T C c v) {e e' : ℕ} (he : e < c) (he' : e' < c)
    (heq : edgeAt v e = edgeAt v e') : e = e' := by
  have h1 := (h.mem_edgeAt he' he.le).1 (heq ▸ (h.mem_edgeAt he he.le).2 (Or.inl rfl))
  have h2 := (h.mem_edgeAt he' he).1 (heq ▸ (h.mem_edgeAt he he).2 (Or.inr rfl))
  omega

lemma eq_edgeAt (h : PathOn T C c v) {e : Sym2 P} (he : e ∈ T.edgeSet) {j : P} (hj : j ∈ C)
    (hC : ∀ i ∈ C, ∀ l, T.Adj i l → l ∈ C) (hje : j ∈ e) : ∃ a < c, e = edgeAt v a := by
  obtain ⟨l, rfl⟩ := Sym2.mem_iff_exists.1 hje
  have hl := hC j hj l he
  obtain ⟨a, ha, rfl⟩ := (h.mem j).1 hj
  obtain ⟨b, hb, rfl⟩ := (h.mem l).1 hl
  rcases (h.adj a ha b hb).1 he with h1 | h1
  · subst h1; exact ⟨a, hb, rfl⟩
  · subst h1; exact ⟨b, ha, Sym2.eq_swap⟩

lemma avoid_forward (h : PathOn T C c v) {E : Finset (Sym2 P)} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ c)
    (hE : ∀ e, a ≤ e → e < b → edgeAt v e ∉ E) : Avoid T E (v a) (v b) := by
  induction b, hab using Nat.le_induction with
  | base => exact Avoid.refl _
  | succ b hab ih =>
    exact (ih (by omega) fun e h1 h2 => hE e h1 (by omega)).trans
      (Avoid.of_adj (h.edge_mem hb) (hE b hab (by omega)))

lemma avoid_iff (h : PathOn T C c v) (hT : T.IsAcyclic) {E : Finset (Sym2 P)} {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ c) :
    Avoid T E (v a) (v b) ↔ ∀ e, a ≤ e → e < b → edgeAt v e ∉ E := by
  refine ⟨fun h1 e h2 h3 h4 => ?_, h.avoid_forward hab hb⟩
  have h5 : Avoid T {edgeAt v e} (v a) (v b) := h1.mono (singleton_subset_iff.2 h4)
  have h6 : Avoid T {edgeAt v e} (v a) (v e) := h.avoid_forward h2 (by omega) fun i h7 h8 h9 => by
    have := h.edgeAt_inj (by omega) (by omega) (mem_singleton.1 h9); omega
  have h7 : Avoid T {edgeAt v e} (v (e + 1)) (v b) := h.avoid_forward h3 hb fun i h7 h8 h9 => by
    have := h.edgeAt_inj (by omega) (by omega) (mem_singleton.1 h9); omega
  exact (avoid_adj_iff hT (h.edge_mem (by omega))).1 (h6.symm.trans (h5.trans h7.symm))
    (mem_singleton_self _)

end PathOn

lemma comps_closed {C : Finset P} (hC : C ∈ comps T) {i l : P} (hi : i ∈ C) (h : T.Adj i l) :
    l ∈ C := by
  obtain ⟨j, -, rfl⟩ := mem_image.1 hC
  exact mem_comp.2 ((mem_comp.1 hi).trans h.reachable)

lemma exists_nbr {C : Finset P} (hC : C ∈ comps T) (h2 : 2 ≤ #C) {i : P} (hi : i ∈ C) :
    ∃ j ∈ C, T.Adj i j := by
  have h1 : comp T i = C := by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hC
    exact (comp_eq (mem_comp.1 hi)).symm
  obtain ⟨e, he⟩ := card_pos.1 ((inc_pos_iff (T := T) i).2 (by rw [h1]; omega))
  obtain ⟨h3, h4⟩ := mem_inc.1 he
  obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.1 h4
  exact ⟨j, comps_closed hC hi h3, h3⟩

lemma nbr_of_two {i a b : P} (h2 : #(inc T i) ≤ 2) (ha : T.Adj i a) (hb : T.Adj i b) (hab : a ≠ b)
    {l : P} (hl : T.Adj i l) : l = a ∨ l = b := by
  by_contra hcon
  push Not at hcon
  rw [card_inc, ← SimpleGraph.card_neighborFinset_eq_degree] at h2
  have h3 : ({a, b, l} : Finset P) ⊆ T.neighborFinset i := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hl
  have h4 := card_le_card h3
  rw [card_insert_of_notMem (by simp [hab, hcon.1.symm]), card_pair hcon.2.symm] at h4
  omega

lemma no_triangle (hT : T.IsAcyclic) {i a b : P} (ha : T.Adj i a) (hb : T.Adj i b) :
    ¬ T.Adj a b := by
  intro hab
  exact (avoid_adj_iff (S := {s(a, b)}) hT hab).1
    ((Avoid.of_adj ha.symm (by simp [hb.ne, ha.ne])).trans
      (Avoid.of_adj hb (by simp [ha.ne, hb.ne]))) (mem_singleton_self _)

/-- A component with at most three edges and degrees at most two is a path. -/
theorem exists_pathOn (hT : T.IsAcyclic) {C : Finset P} (hC : C ∈ comps T) {c : ℕ}
    (hc : #C = c + 1) (hc3 : c ≤ 3) (hdeg : ∀ i ∈ C, #(inc T i) ≤ 2) : ∃ v, PathOn T C c v := by
  have hsum := sum_inc_comps hT hC
  have hpos : ∀ i ∈ C, 2 ≤ #C → 1 ≤ #(inc T i) := fun i hi h2 => by
    obtain ⟨j, -, hj⟩ := exists_nbr hC h2 hi
    exact card_pos.2 ⟨s(i, j), mem_inc.2 ⟨hj, Sym2.mem_mk_left _ _⟩⟩
  have hmid : 2 ≤ c → ∃ j ∈ C, ∃ i l, i ≠ l ∧ T.Adj j i ∧ T.Adj j l := by
    intro h2
    have h3 : ∃ j ∈ C, 1 < #(inc T j) := by
      by_contra hcon
      push Not at hcon
      have := sum_le_card_nsmul C (fun j => #(inc T j)) 1 hcon
      rw [hsum, hc] at this
      simp at this
      omega
    obtain ⟨j, hj, h4⟩ := h3
    obtain ⟨e, he, e', he', hne⟩ := one_lt_card.1 h4
    obtain ⟨he1, he2⟩ := mem_inc.1 he
    obtain ⟨he3, he4⟩ := mem_inc.1 he'
    obtain ⟨i, rfl⟩ := Sym2.mem_iff_exists.1 he2
    obtain ⟨l, rfl⟩ := Sym2.mem_iff_exists.1 he4
    exact ⟨j, hj, i, l, fun h => hne (by rw [h]), he1, he3⟩
  have hirr : ∀ a, ¬ T.Adj a a := fun a => T.irrefl
  interval_cases c
  · obtain ⟨i, hi⟩ := card_eq_one.1 hc
    refine ⟨fun _ => i, ⟨fun a ha b hb _ => by omega, fun j => ?_, fun a ha b hb => ?_⟩⟩
    · rw [hi, mem_singleton]; exact ⟨fun h => ⟨0, le_rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
    · simp; omega
  · obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #C)
    obtain ⟨j, hj, hij⟩ := exists_nbr hC (by omega) hi
    have hCe : {i, j} = C := eq_of_subset_of_card_le (by simp [insert_subset_iff, hi, hj])
      (by rw [hc, card_pair hij.ne])
    refine ⟨fun a => if a = 0 then i else j, ⟨?_, fun l => ?_, ?_⟩⟩
    · intro a ha b hb hab
      interval_cases a <;> interval_cases b <;> simp_all [hij.ne, hij.ne.symm]
    · rw [← hCe, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
      · rintro ⟨a, ha, rfl⟩; interval_cases a <;> simp
    · intro a ha b hb
      interval_cases a <;> interval_cases b <;> simp [hij, hij.symm]
  · obtain ⟨j, hj, i, l, hil, hji, hjl⟩ := hmid le_rfl
    have hi := comps_closed hC hj hji
    have hl := comps_closed hC hj hjl
    have hnil := no_triangle hT hji hjl
    have hCe : {i, j, l} = C := eq_of_subset_of_card_le (by simp [insert_subset_iff, hi, hj, hl])
      (by rw [hc, card_insert_of_notMem (by simp [hil, hji.ne.symm]), card_pair hjl.ne])
    refine ⟨fun a => if a = 0 then i else if a = 1 then j else l, ⟨?_, fun m => ?_, ?_⟩⟩
    · intro a ha b hb hab
      interval_cases a <;> interval_cases b <;>
        simp_all [hji.ne, hji.ne.symm, hjl.ne, hjl.ne.symm, hil.symm]
    · rw [← hCe, mem_insert, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
      · rintro ⟨a, ha, rfl⟩; interval_cases a <;> simp
    · intro a ha b hb
      interval_cases a <;> interval_cases b <;>
        simp [hji, hji.symm, hjl, hjl.symm, hnil, mt T.adj_symm hnil]
  · obtain ⟨j, hj, i, l, hil, hji, hjl⟩ := hmid (by omega)
    have hi := comps_closed hC hj hji
    have hl := comps_closed hC hj hjl
    have hnil := no_triangle hT hji hjl
    have hcard : #({i, j, l} : Finset P) = 3 := by
      rw [card_insert_of_notMem (by simp [hil, hji.ne.symm]), card_pair hjl.ne]
    obtain ⟨m, hm, hm'⟩ := exists_mem_notMem_of_card_lt_card (s := {i, j, l}) (t := C) (by omega)
    simp only [mem_insert, mem_singleton, not_or] at hm'
    obtain ⟨m1, m2, m3⟩ := hm'
    have hCe : ∀ x, x ∈ C ↔ x = i ∨ x = j ∨ x = l ∨ x = m := by
      have : insert m {i, j, l} = C := eq_of_subset_of_card_le
        (by simp [insert_subset_iff, hi, hj, hl, hm])
        (by rw [hc, card_insert_of_notMem (by simp [m1, m2, m3]), hcard])
      intro x; rw [← this]; simp only [mem_insert, mem_singleton]; tauto
    have hjm : ¬ T.Adj j m := fun h => by
      rcases nbr_of_two (hdeg j hj) hji hjl hil h with h1 | h1
      · exact m1 h1
      · exact m3 h1
    have main : ∀ i l, i ≠ l → T.Adj j i → T.Adj j l → ¬ T.Adj i l → m ≠ i → m ≠ l → T.Adj l m →
        (∀ x, x ∈ C ↔ x = i ∨ x = j ∨ x = l ∨ x = m) → ∃ v, PathOn T C 3 v := by
      intro i l hil hji hjl hnil m1 m3 hlm hCe
      have him : ¬ T.Adj i m := by
        intro him
        have h1 := Avoid.of_adj (S := {s(l, m)}) hjl.symm
          (by simp only [mem_singleton, Sym2.congr_right]; exact fun h => m2 h.symm)
        have h2 := Avoid.of_adj (S := {s(l, m)}) hji
          (by rw [mem_singleton]; intro h
              rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
              · exact hjl.ne h3
              · exact m2 h3.symm)
        have h3 := Avoid.of_adj (S := {s(l, m)}) him
          (by rw [mem_singleton]; intro h
              rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
              · exact hil h3
              · exact m1 h3.symm)
        exact (avoid_adj_iff hT hlm).1 (h1.trans (h2.trans h3)) (mem_singleton_self _)
      refine ⟨fun a => if a = 0 then i else if a = 1 then j else if a = 2 then l else m,
        ⟨?_, fun x => ?_, ?_⟩⟩
      · intro a ha b hb hab
        interval_cases a <;> interval_cases b <;>
          simp_all [hji.ne, hji.ne.symm, hjl.ne, hjl.ne.symm, hil.symm, m1.symm, m3.symm,
            Ne.symm m2]
      · rw [hCe]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
        · rintro ⟨a, ha, rfl⟩; interval_cases a <;> simp
      · intro a ha b hb
        interval_cases a <;> interval_cases b <;>
          simp [hji, hji.symm, hjl, hjl.symm, hnil, mt T.adj_symm hnil, hlm, hlm.symm, him,
            mt T.adj_symm him, hjm, mt T.adj_symm hjm]
    obtain ⟨x, hx, hmx⟩ := exists_nbr hC (by omega) hm
    rcases (hCe x).1 hx with rfl | rfl | rfl | rfl
    · refine main l x hil.symm hjl hji (mt T.adj_symm hnil) m3 m1 hmx.symm fun y => ?_
      rw [hCe]; tauto
    · exact absurd hmx.symm hjm
    · exact main i x hil hji hjl hnil m1 m3 hmx.symm hCe
    · exact absurd hmx T.irrefl

lemma PathOn.card_inc {C : Finset P} (hC : C ∈ comps T) {c : ℕ} {v : ℕ → P} (hv : PathOn T C c v)
    {a : ℕ} (ha : a ≤ c) :
    #(inc T (v a)) = (if a < c then 1 else 0) + if 0 < a then 1 else 0 := by
  have h1 : inc T (v a) = (if a < c then {edgeAt v a} else ∅)
      ∪ if 0 < a then {edgeAt v (a - 1)} else ∅ := by
    ext e
    rw [mem_inc, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨b, hb, rfl⟩ := hv.eq_edgeAt h1 ((hv.mem _).2 ⟨a, ha, rfl⟩)
        (fun i hi l h => comps_closed hC hi h) h2
      rcases (hv.mem_edgeAt hb ha).1 h2 with rfl | rfl
      · left; simp [hb]
      · right; simp
    · rintro (h1 | h1) <;> split_ifs at h1 with h2
      · rw [mem_singleton] at h1; subst h1
        exact ⟨hv.edge_mem h2, (hv.mem_edgeAt h2 ha).2 (Or.inl rfl)⟩
      · simp at h1
      · rw [mem_singleton] at h1; subst h1
        exact ⟨hv.edge_mem (by omega), (hv.mem_edgeAt (by omega) ha).2 (Or.inr (by omega))⟩
      · simp at h1
  rw [h1, card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs with h2 h3 <;> simp
    intro h4
    have := hv.edgeAt_inj (by omega) h2 h4.symm
    omega

namespace Tightened

variable {p : Picks T root S} (ht : Tightened p) (h : RuleSys T root S) {C : Finset P}
  (hC : C ∈ comps T) {c : ℕ} {v : ℕ → P} (hv : PathOn T C c v)

include ht hC hv

lemma not_charged_end {a : ℕ} (ha : a = 0 ∨ a = c) (x : R) : v a ∉ charged T root S x := by
  intro hx
  have h1 := ht.charges_eq (v a)
  rw [hv.card_inc hC (by omega)] at h1
  have h2 : 0 < charges T root S (v a) := card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  rcases ha with rfl | rfl <;> split_ifs at h1 <;> omega

lemma exists_charged {a : ℕ} (h0 : 0 < a) (ha : a < c) :
    ∃ x, v a ∈ charged T root S x ∧ ∀ y, v a ∈ charged T root S y → y = x := by
  have h1 := ht.charges_eq (v a)
  rw [hv.card_inc hC ha.le, ite_eq_left ha, ite_eq_left h0] at h1
  obtain ⟨x, hx⟩ := card_eq_one.1 h1
  have h2 : ∀ y, v a ∈ charged T root S y ↔ y = x := fun y => by
    rw [← mem_singleton, ← hx]; simp
  exact ⟨x, (h2 x).2 rfl, fun y => (h2 y).1⟩

omit ht in
lemma root_charged {a : ℕ} (ha : a ≤ c) {x : R} (hx : v a ∈ charged T root S x) :
    ∃ b ≤ c, root x = v b ∧ (b + 1 = a ∨ a + 1 = b) := by
  have h1 := (mem_filter.1 hx).2.1
  obtain ⟨b, hb, h2⟩ := (hv.mem _).1 (comps_closed hC ((hv.mem _).2 ⟨a, ha, rfl⟩) h1)
  refine ⟨b, hb, h2.symm, ?_⟩
  rw [← h2, hv.adj a ha b hb] at h1
  omega

/-- A vertex with no charged neighbor misses its whole root or is selected. -/
lemma seen_cases {a : ℕ} (ha : a ≤ c) {x : R} (hx : root x = v a) :
    S x = ∅ ∨ (∃ e < c, (e = a ∨ e + 1 = a) ∧ S x = {edgeAt v e}) ∨
      ∀ b ≤ c, (a + 1 = b ∨ b + 1 = a) → s(v a, v b) ∉ S x → v b ∈ charged T root S x := by
  by_cases hr : x ∈ p.rest
  · right; right
    intro b hb hab hs
    exact ht.mem_charged hr (by rw [hx]; exact (hv.adj a ha b hb).2 (by omega)) (by rwa [hx])
  · have h1 : x ∈ p.sel (root x) := by
      by_contra h2; exact hr (mem_filter.2 ⟨mem_univ _, h2⟩)
    rcases mem_insert.1 h1 with h2 | h2
    · left; rw [h2]; exact p.miss_f _
    · right; left
      obtain ⟨e, he, h3⟩ := mem_image.1 h2
      have h4 := p.miss_g _ e he
      rw [h3] at h4
      obtain ⟨h5, h6⟩ := mem_inc.1 he
      obtain ⟨b, hb, rfl⟩ := hv.eq_edgeAt h5 ((hv.mem _).2 ⟨a, ha, hx.symm⟩)
        (fun i hi l h => comps_closed hC hi h) h6
      rw [hx, hv.mem_edgeAt hb ha] at h6
      exact ⟨b, hb, by omega, h4⟩

end Tightened

/-- **Recoloring excludes an interior witness.** On a path of three edges the vertex charged at the
second root is rooted at the first. -/
theorem Tightened.middle_end {p : Picks T root S} (ht : Tightened p) (h : RuleSys T root S)
    {C : Finset P} (hC : C ∈ comps T) {v : ℕ → P} (hv : PathOn T C 3 v) {x : R}
    (hx : v 1 ∈ charged T root S x) : root x = v 0 := by
  obtain ⟨b, hb, hxb, hb1⟩ := root_charged hC hv (by omega) hx
  have hb02 : b = 0 ∨ b = 2 := by omega
  rcases hb02 with rfl | rfl
  · exact hxb
  exfalso
  obtain ⟨x', hx', hux⟩ := ht.exists_charged hC hv (a := 1) (by omega) (by omega)
  have hx1 : ∀ y, v 1 ∈ charged T root S y → root y = v 2 := fun y hy => by
    rw [hux y hy, ← hux x hx]; exact hxb
  clear hx' hux
  obtain ⟨y, hy, huy⟩ := ht.exists_charged hC hv (a := 2) (by omega) (by omega)
  obtain ⟨d, hd, hyd, hd1⟩ := root_charged hC hv (by omega) hy
  have e0 : s(v 0, v 1) = edgeAt v 0 := rfl
  have e1 : s(v 1, v 2) = edgeAt v 1 := rfl
  have e2 : s(v 2, v 3) = edgeAt v 2 := rfl
  have hd13 : d = 1 ∨ d = 3 := by omega
  rcases hd13 with rfl | rfl
  · -- two witnesses facing each other would give a further missing pair
    have o1 : 0 < p.over (v 2) (v 1) := card_pos.2 ⟨x, mem_filter.2 ⟨p.charged_rest hx, hxb, by
      obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hx
      rw [adj_sub_iff h.acyclic h1.symm, Sym2.eq_swap]; exact h2⟩⟩
    have o2 : 0 < p.over (v 1) (v 2) := card_pos.2 ⟨y, mem_filter.2 ⟨p.charged_rest hy, hyd, by
      obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hy
      rw [adj_sub_iff h.acyclic h1.symm, Sym2.eq_swap]; exact h2⟩⟩
    have := ht.cross (v 1) (v 2) fun h1 => by have := hv.inj 1 (by omega) 2 (by omega) h1; omega
    omega
  have hy1 : ∀ z, v 2 ∈ charged T root S z → root z = v 3 := fun z hz => by rw [huy z hz, hyd]
  have hne : ∀ a ≤ 3, ∀ b ≤ 3, a ≠ b → v a ≠ v b := fun a ha b hb hab h => hab (hv.inj a ha b hb h)
  have hv3 : ∀ z, v 3 ∉ charged T root S z := ht.not_charged_end hC hv (Or.inr rfl)
  have r0 : ∀ z, root z = v 0 → S z = ∅ ∨ edgeAt v 0 ∈ S z := by
    intro z hz
    rcases ht.seen_cases hC hv (by omega) hz with h1 | ⟨e, he, h1, h2⟩ | h1
    · exact Or.inl h1
    · right; rw [h2, mem_singleton]; congr 1; omega
    · right; by_contra h2
      have := hx1 z (h1 1 (by omega) (by omega) h2)
      exact hne 0 (by omega) 2 (by omega) (by omega) (hz.symm.trans this)
  have r2 : ∀ z, root z = v 2 → S z = ∅ ∨ edgeAt v 2 ∈ S z ∨ edgeAt v 1 ∈ S z := by
    intro z hz
    rcases ht.seen_cases hC hv (by omega) hz with h1 | ⟨e, he, h1, h2⟩ | h1
    · exact Or.inl h1
    · right; rw [h2, mem_singleton, mem_singleton]
      rcases h1 with rfl | h1
      · exact Or.inl rfl
      · right; congr 1; omega
    · right; left; by_contra h2
      exact hv3 z (h1 3 (by omega) (by omega) h2)
  have r3 : ∀ z, root z = v 3 → edgeAt v 1 ∈ S z → edgeAt v 2 ∉ S z := by
    intro z hz h1
    by_cases hr : z ∈ p.rest
    · have h2 : root z ∉ edgeAt v 1 := by
        rw [hz, hv.mem_edgeAt (by omega) (by omega)]; omega
      obtain ⟨m, hm, h3, h4⟩ := (ht.mem_far h hr (hv.edge_mem (by omega)) h2).1 h1
      rw [hz] at h3 h4
      rcases Sym2.mem_iff.1 hm with rfl | rfl
      · rw [hv.adj 3 (by omega) 1 (by omega)] at h3; omega
      · rw [Sym2.eq_swap] at h4; exact h4
    · have h1' : z ∈ p.sel (root z) := by
        by_contra h2; exact hr (mem_filter.2 ⟨mem_univ _, h2⟩)
      rcases mem_insert.1 h1' with h2 | h2
      · rw [h2, p.miss_f] at h1; simp at h1
      · obtain ⟨e, he, h3⟩ := mem_image.1 h2
        have h4 := p.miss_g _ e he
        rw [h3] at h4
        rw [h4, mem_singleton] at h1
        have h5 := (mem_inc.1 he).2
        rw [← h1, hz, hv.mem_edgeAt (by omega) (by omega)] at h5
        omega
  have hcl : ∀ i ∈ C, ∀ l, T.Adj i l → l ∈ C := fun i hi l h => comps_closed hC hi h
  have hpos : ∀ z, root z ∈ C → root z = v 0 ∨ root z = v 1 ∨ root z = v 2 ∨ root z = v 3 := by
    intro z hz
    obtain ⟨a, ha, h1⟩ := (hv.mem _).1 hz
    interval_cases a <;> simp [← h1]
  have hmem : ∀ a ≤ 3, v a ∈ C := fun a ha => (hv.mem _).2 ⟨a, ha, rfl⟩
  have hreach : ∀ i ∈ C, ∀ j ∈ C, T.Reachable i j := by
    obtain ⟨i₀, -, rfl⟩ := mem_image.1 hC
    exact fun i hi j hj => (mem_comp.1 hi).symm.trans (mem_comp.1 hj)
  let E : ℕ → T.edgeSet := fun e =>
    if he : e < 3 then ⟨edgeAt v e, hv.edge_mem he⟩ else ⟨edgeAt v 0, hv.edge_mem (by omega)⟩
  have hE : ∀ e < 3, (E e).1 = edgeAt v e := fun e he => by simp [E, he]
  let f : R → P ⊕ T.edgeSet := fun z =>
    if root z ∈ C then
    if S z = ∅ then Sum.inl (v 0) else
    if root z = v 0 then Sum.inr (E 0) else
    if root z = v 1 then Sum.inl (v 1) else
    if root z = v 2 then (if edgeAt v 2 ∈ S z then Sum.inr (E 2) else Sum.inr (E 1)) else
    if edgeAt v 1 ∈ S z then Sum.inr (E 1) else Sum.inl (v 3) else Sum.inl (root z)
  have hEinj : ∀ a < 3, ∀ b < 3, E a = E b → a = b := fun a ha b hb hab =>
    hv.edgeAt_inj ha hb (by rw [← hE a ha, ← hE b hb, hab])
  have hE01 : E 0 ≠ E 1 := fun h => by have := hEinj 0 (by omega) 1 (by omega) h; omega
  have hE02 : E 0 ≠ E 2 := fun h => by have := hEinj 0 (by omega) 2 (by omega) h; omega
  have hE12 : E 1 ≠ E 2 := fun h => by have := hEinj 1 (by omega) 2 (by omega) h; omega
  -- the color of a vertex determines its situation
  have out : ∀ z i, f z = Sum.inl i → (root z ∉ C ∧ i = root z) ∨
      (root z ∈ C ∧ S z = ∅ ∧ i = v 0) ∨ (root z = v 1 ∧ i = v 1) ∨ (root z = v 3 ∧ i = v 3) := by
    intro z i hz
    simp only [f] at hz
    split_ifs at hz with c1 c2 c3 c4 c5 c6 c7
    · exact Or.inr (Or.inl ⟨c1, c2, (Sum.inl_injective hz).symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c4, (Sum.inl_injective hz).symm⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨?_, (Sum.inl_injective hz).symm⟩))
      rcases hpos z c1 with h1 | h1 | h1 | h1
      · exact absurd h1 c3
      · exact absurd h1 c4
      · exact absurd h1 c5
      · exact h1
    · exact Or.inl ⟨c1, (Sum.inl_injective hz).symm⟩
  have outr : ∀ z e, f z = Sum.inr e → e.1 ∈ S z ∧ ((e = E 0 ∧ root z = v 0) ∨
      (e = E 2 ∧ root z = v 2) ∨
      (e = E 1 ∧ ((root z = v 2 ∧ edgeAt v 2 ∉ S z) ∨ (root z = v 3 ∧ edgeAt v 2 ∉ S z)))) := by
    intro z e hz
    simp only [f] at hz
    split_ifs at hz with c1 c2 c3 c4 c5 c6 c7
    · rw [← Sum.inr_injective hz]
      refine ⟨?_, Or.inl ⟨rfl, c3⟩⟩
      rw [hE 0 (by omega)]
      exact (r0 z c3).resolve_left c2
    · rw [← Sum.inr_injective hz]
      exact ⟨by rw [hE 2 (by omega)]; exact c6, Or.inr (Or.inl ⟨rfl, c5⟩)⟩
    · rw [← Sum.inr_injective hz]
      refine ⟨?_, Or.inr (Or.inr ⟨rfl, Or.inl ⟨c5, c6⟩⟩)⟩
      rw [hE 1 (by omega)]
      exact ((r2 z c5).resolve_left c2).resolve_left c6
    · rw [← Sum.inr_injective hz]
      have h1 : root z = v 3 := by
        rcases hpos z c1 with h1 | h1 | h1 | h1
        · exact absurd h1 c3
        · exact absurd h1 c4
        · exact absurd h1 c5
        · exact h1
      exact ⟨by rw [hE 1 (by omega)]; exact c7, Or.inr (Or.inr ⟨rfl, Or.inr ⟨h1, r3 z h1 c7⟩⟩)⟩
  refine rule_no_short h.chrom (Sum.elim f Sum.inr)
    (rule_proper f Sum.inr ?_ ?_ Sum.inr_injective h.acyclic) (Sum.inl (v 2)) ?_
  · intro z w hzw
    by_cases h1 : root z = root w
    · rw [h1]; exact ⟨Avoid.refl _, Avoid.refl _⟩
    cases hz : f z with
    | inl i =>
      rw [hz] at hzw
      have hzi := out z i hz
      have hwi := out w i hzw.symm
      have n01 := hne 0 (by omega) 1 (by omega) (by omega)
      have n03 := hne 0 (by omega) 3 (by omega) (by omega)
      have n13 := hne 1 (by omega) 3 (by omega) (by omega)
      rcases hzi with ⟨k1, k2⟩ | ⟨k1, k3, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
        rcases hwi with ⟨l1, l2⟩ | ⟨l1, l3, l2⟩ | ⟨l1, l2⟩ | ⟨l1, l2⟩
      · exact absurd (k2.symm.trans l2) h1
      · exact absurd (by rw [← k2, l2]; exact hmem 0 (by omega)) k1
      · exact absurd (by rw [← k2, l2]; exact hmem 1 (by omega)) k1
      · exact absurd (by rw [← k2, l2]; exact hmem 3 (by omega)) k1
      · exact absurd (by rw [← l2, k2]; exact hmem 0 (by omega)) l1
      · rw [k3, l3, avoid_empty]
        exact ⟨hreach _ k1 _ l1, hreach _ k1 _ l1⟩
      · exact absurd (k2.symm.trans l2) n01
      · exact absurd (k2.symm.trans l2) n03
      · exact absurd (by rw [← l2, k2]; exact hmem 1 (by omega)) l1
      · exact absurd (l2.symm.trans k2) n01
      · exact absurd (k1.trans l1.symm) h1
      · exact absurd (k2.symm.trans l2) n13
      · exact absurd (by rw [← l2, k2]; exact hmem 3 (by omega)) l1
      · exact absurd (l2.symm.trans k2) n03
      · exact absurd (l2.symm.trans k2) n13
      · exact absurd (k1.trans l1.symm) h1
    | inr e =>
      rw [hz] at hzw
      obtain ⟨-, hzi⟩ := outr z e hz
      obtain ⟨-, hwi⟩ := outr w e hzw.symm
      have key : ∀ a b : R, root a = v 2 → root b = v 3 → edgeAt v 2 ∉ S a → edgeAt v 2 ∉ S b →
          Avoid T (S a) (root a) (root b) ∧ Avoid T (S b) (root a) (root b) := by
        intro a b h2 h3 h4 h5
        rw [h2, h3]
        exact ⟨Avoid.of_adj (hv.edge_mem (e := 2) (by omega)) h4,
          Avoid.of_adj (hv.edge_mem (e := 2) (by omega)) h5⟩
      rcases hzi with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
        rcases hwi with ⟨l1, l2⟩ | ⟨l1, l2⟩ | ⟨l1, l2⟩
      · exact absurd (k2.trans l2.symm) h1
      · exact absurd (k1.symm.trans l1) hE02
      · exact absurd (k1.symm.trans l1) hE01
      · exact absurd (l1.symm.trans k1) hE02
      · exact absurd (k2.trans l2.symm) h1
      · exact absurd (l1.symm.trans k1) hE12
      · exact absurd (l1.symm.trans k1) hE01
      · exact absurd (k1.symm.trans l1) hE12
      · rcases k2 with ⟨k2, k3⟩ | ⟨k2, k3⟩ <;> rcases l2 with ⟨l2, l3⟩ | ⟨l2, l3⟩
        · exact absurd (k2.trans l2.symm) h1
        · exact key z w k2 l2 k3 l3
        · obtain ⟨m1, m2⟩ := key w z l2 k2 l3 k3
          exact ⟨m2.symm, m1.symm⟩
        · exact absurd (k2.trans l2.symm) h1
  · exact fun z e hze => (outr z e hze).1
  · rintro (z | e) hz
    · rcases out z _ hz with ⟨k1, k2⟩ | ⟨-, -, k2⟩ | ⟨-, k2⟩ | ⟨-, k2⟩
      · exact k1 (k2 ▸ hmem 2 (by omega))
      · exact hne 2 (by omega) 0 (by omega) (by omega) k2
      · exact hne 2 (by omega) 1 (by omega) (by omega) k2
      · exact hne 2 (by omega) 3 (by omega) (by omega) k2
    · simp at hz


end ChromaticTuranSecondLayer
