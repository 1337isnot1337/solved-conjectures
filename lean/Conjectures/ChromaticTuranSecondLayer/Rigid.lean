import Conjectures.ChromaticTuranSecondLayer.Cost

/-!
# Closed form of the cost bound and its equality case

The bound is rewritten as a sum over the components of the forest. When all slack vanishes, the
missed set of every vertex is determined by the edges it sees at its root, and each of those is
charged to exactly one vertex.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {P R : Type*} [Fintype P] [Fintype R] {T : SimpleGraph P} {root : R → P}
  {S : R → Finset (Sym2 P)}

/-- The cost of a component with `c` edges. -/
noncomputable def treeCost (t : ℝ) (c : ℕ) : ℝ := 2 * (c : ℝ) ^ 2 + if c = 0 then 0 else 2 * t

lemma inc_pos_iff (i : P) : 0 < #(inc T i) ↔ 1 < #(comp T i) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := card_pos.1 h
    obtain ⟨h1, h2⟩ := mem_inc.1 he
    obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.1 h2
    have hj : T.Adj i j := h1
    exact one_lt_card.2 ⟨i, comp_self i, j, mem_comp.2 hj.reachable, hj.ne⟩
  · intro h
    obtain ⟨j, hj, hne⟩ := exists_mem_ne h i
    obtain ⟨w⟩ := mem_comp.1 hj
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ v _ h1 _ =>
      exact card_pos.2 ⟨s(i, v), mem_inc.2 ⟨h1, Sym2.mem_mk_left _ _⟩⟩

lemma sum_inc_comps (hT : T.IsAcyclic) {C : Finset P} (hC : C ∈ comps T) :
    ∑ j ∈ C, #(inc T j) = 2 * (#C - 1) := by
  rw [← sum_degree_comps hT hC]; exact sum_congr rfl fun j _ => card_inc j

lemma sum_size_comps (hT : T.IsAcyclic) : ∑ C ∈ comps T, (#C - 1) = #T.edgeFinset := by
  have h1 : ∑ C ∈ comps T, 2 * (#C - 1) = 2 * #T.edgeFinset := by
    rw [← T.sum_degrees_eq_twice_card_edges, ← sum_comps (T := T)]
    exact sum_congr rfl fun C hC => (sum_degree_comps hT hC).symm
  rw [← mul_sum] at h1
  omega

/-- The selected part of the cost bound as a sum over components. -/
theorem base_cost (hT : T.IsAcyclic) (t : ℝ) :
    (∑ i, ∑ j ∈ (comp T i).erase i, (#(inc T i) : ℝ) * #(inc T j)) / 2
      - t * ∑ i, (#(inc T i) : ℝ) ^ 2 + (1 - t) * ∑ j, ((#(inc T j) - 1 : ℕ) : ℝ)
      + (1 + t) * ∑ j, ((#(inc T j) - 1 : ℕ) : ℝ) ^ 2
    = ∑ C ∈ comps T, treeCost t (#C - 1) + (∑ i, (#(inc T i) : ℝ) ^ 2) / 2
      - (2 + 4 * t) * #T.edgeFinset := by
  have hdeg : ∀ C ∈ comps T, ∑ j ∈ C, (#(inc T j) : ℝ) = 2 * ((#C - 1 : ℕ) : ℝ) := fun C hC => by
    exact_mod_cast sum_inc_comps hT hC
  have hmem : ∀ C ∈ comps T, ∀ i ∈ C, comp T i = C := fun C hC i hi => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hC
    exact (comp_eq (mem_comp.1 hi)).symm
  have h1 : ∑ i, ∑ j ∈ (comp T i).erase i, (#(inc T i) : ℝ) * #(inc T j)
      = ∑ C ∈ comps T, 4 * ((#C - 1 : ℕ) : ℝ) ^ 2 - ∑ i, (#(inc T i) : ℝ) ^ 2 := by
    rw [← sum_comps (T := T) fun i => (#(inc T i) : ℝ) ^ 2, ← sum_sub_distrib, ← sum_comps (T := T)]
    refine sum_congr rfl fun C hC => ?_
    have h2 : ∀ i ∈ C, ∑ j ∈ (comp T i).erase i, (#(inc T i) : ℝ) * #(inc T j)
        = #(inc T i) * (2 * ((#C - 1 : ℕ) : ℝ)) - (#(inc T i) : ℝ) ^ 2 := fun i hi => by
      rw [hmem C hC i hi, ← mul_sum, ← hdeg C hC, ← add_sum_erase _ _ hi]; ring
    rw [sum_congr rfl h2, sum_sub_distrib, ← sum_mul, hdeg C hC]; ring
  have hpos : ∀ C ∈ comps T, ∀ i ∈ C, 0 < #(inc T i) ↔ #C - 1 ≠ 0 := fun C hC i hi => by
    rw [inc_pos_iff, hmem C hC i hi]; omega
  have hsz : ∀ C ∈ comps T, (#C : ℝ) = ((#C - 1 : ℕ) : ℝ) + 1 := fun C hC => by
    have := comps_pos hC
    exact_mod_cast (show #C = #C - 1 + 1 by omega)
  have h3 : ∑ j, ((#(inc T j) - 1 : ℕ) : ℝ)
      = ∑ C ∈ comps T, (((#C - 1 : ℕ) : ℝ) - if #C - 1 = 0 then 0 else 1) := by
    rw [← sum_comps (T := T)]
    refine sum_congr rfl fun C hC => ?_
    by_cases h4 : #C - 1 = 0
    · rw [sum_eq_zero fun j hj => by
        have := (hpos C hC j hj).not.2 (not_not.2 h4)
        rw [show #(inc T j) - 1 = 0 by omega]; simp]
      simp [h4]
    · have h5 : ∀ j ∈ C, ((#(inc T j) - 1 : ℕ) : ℝ) = #(inc T j) - 1 := fun j hj => by
        rw [Nat.cast_sub ((hpos C hC j hj).2 h4)]; simp
      rw [sum_congr rfl h5, sum_sub_distrib, hdeg C hC, sum_const, nsmul_eq_mul, mul_one,
        hsz C hC, ite_eq_right h4]; ring
  have h6 : ∑ j, ((#(inc T j) - 1 : ℕ) : ℝ) ^ 2 = ∑ i, (#(inc T i) : ℝ) ^ 2
      - ∑ C ∈ comps T, (3 * ((#C - 1 : ℕ) : ℝ) - if #C - 1 = 0 then 0 else 1) := by
    rw [← sum_comps (T := T) fun i => (#(inc T i) : ℝ) ^ 2, ← sum_sub_distrib, ← sum_comps (T := T)]
    refine sum_congr rfl fun C hC => ?_
    by_cases h4 : #C - 1 = 0
    · have h7 : ∀ j ∈ C, #(inc T j) = 0 := fun j hj => by
        have := (hpos C hC j hj).not.2 (not_not.2 h4)
        omega
      rw [sum_eq_zero fun j hj => by rw [h7 j hj]; simp,
        sum_eq_zero fun j hj => by rw [h7 j hj]; simp]
      simp [h4]
    · have h5 : ∀ j ∈ C, ((#(inc T j) - 1 : ℕ) : ℝ) ^ 2
          = (#(inc T j) : ℝ) ^ 2 - 2 * #(inc T j) + 1 := fun j hj => by
        rw [Nat.cast_sub ((hpos C hC j hj).2 h4)]; push_cast; ring
      rw [sum_congr rfl h5, sum_add_distrib, sum_sub_distrib, ← mul_sum, hdeg C hC, sum_const,
        nsmul_eq_mul, mul_one, hsz C hC, ite_eq_right h4]; ring
  have hk : (#T.edgeFinset : ℝ) = ∑ C ∈ comps T, ((#C - 1 : ℕ) : ℝ) := by
    exact_mod_cast (sum_size_comps hT).symm
  have h8 : ∑ C ∈ comps T, treeCost t (#C - 1) = 2 * ∑ C ∈ comps T, ((#C - 1 : ℕ) : ℝ) ^ 2
      + 2 * t * ∑ C ∈ comps T, if #C - 1 = 0 then (0 : ℝ) else 1 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun C _ => ?_
    unfold treeCost; split_ifs <;> simp
  rw [h1, h3, h6, h8, hk]
  simp only [sum_sub_distrib, ← mul_sum]
  ring

/-- The equality case of the cost bound. -/
structure Tightened (p : Picks T root S) : Prop where
  cross : ∀ i j, i ≠ j → p.over i j = 0 ∨ p.over j i = 0
  inner_zero : ∀ x ∈ p.rest, inner T root S x = 0
  far_eq : ∀ x ∈ p.rest, far root S x = touch T root S x
  seen_eq : ∀ x ∈ p.rest, seen T root S x = #(charged T root S x)
  charges_eq : ∀ j, charges T root S j = #(inc T j) - 1

theorem tightened (h : RuleSys T root S) (p : Picks T root S) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hs : p.slack t ≤ 0) : Tightened p := by
  have n1 : 0 ≤ ∑ i, ∑ j ∈ univ.erase i, (p.over i j : ℝ) * p.over j i := by positivity
  have n2 : (∑ j, ((#(inc T j) - 1 : ℕ) : ℝ)) ≤ ∑ x ∈ p.rest, (seen T root S x : ℝ) := by
    exact_mod_cast p.sum_seen_ge h
  have n3 : (∑ j, ((#(inc T j) - 1 : ℕ) : ℝ) ^ 2) ≤ ∑ x ∈ p.rest, (touch T root S x : ℝ) := by
    exact_mod_cast p.sum_touch_ge h
  have n4 : 0 ≤ ∑ x ∈ p.rest, (inner T root S x : ℝ) := by positivity
  have n5 : ∀ x ∈ p.rest, 0 ≤ (inner T root S x : ℝ) + far root S x - touch T root S x :=
    fun x _ => by
      have : (touch T root S x : ℝ) ≤ inner T root S x + far root S x := by
        exact_mod_cast touch_le x
      linarith
  have n6 := sum_nonneg n5
  have m2 := mul_nonneg (show 0 ≤ 1 - t by linarith) (sub_nonneg.2 n2)
  have m3 := mul_nonneg (show 0 ≤ 1 + t by linarith) (sub_nonneg.2 n3)
  have m4 := mul_nonneg (show 0 ≤ 1 - t by linarith) n4
  have m6 := mul_nonneg h0.le n6
  unfold Picks.slack at hs
  have z1 : ∑ i, ∑ j ∈ univ.erase i, (p.over i j : ℝ) * p.over j i = 0 := by linarith
  have z2 : (∑ x ∈ p.rest, (seen T root S x : ℝ)) - ∑ j, ((#(inc T j) - 1 : ℕ) : ℝ) = 0 := by
    have : (1 - t) * ((∑ x ∈ p.rest, (seen T root S x : ℝ)) - ∑ j, ((#(inc T j) - 1 : ℕ) : ℝ)) = 0 :=
      by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · exact h3
  have z4 : ∑ x ∈ p.rest, (inner T root S x : ℝ) = 0 := by
    have : (1 - t) * ∑ x ∈ p.rest, (inner T root S x : ℝ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · exact h3
  have z6 : ∑ x ∈ p.rest, ((inner T root S x : ℝ) + far root S x - touch T root S x) = 0 := by
    have : t * ∑ x ∈ p.rest, ((inner T root S x : ℝ) + far root S x - touch T root S x) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · exact h3
  have hin : ∀ x ∈ p.rest, inner T root S x = 0 := by
    have : ∑ x ∈ p.rest, inner T root S x = 0 := by exact_mod_cast z4
    exact sum_eq_zero_iff.1 this
  have hz2 : ∑ x ∈ p.rest, seen T root S x = ∑ j, (#(inc T j) - 1) := by
    have : (∑ x ∈ p.rest, (seen T root S x : ℝ)) = ∑ j, ((#(inc T j) - 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hc := p.sum_charges fun _ => 1
  simp only [sum_const, smul_eq_mul, mul_one] at hc
  have hc1 : ∑ j, (#(inc T j) - 1) ≤ ∑ j, charges T root S j :=
    sum_le_sum fun j _ => charges_ge h j
  have hc2 : ∑ x ∈ p.rest, #(charged T root S x) ≤ ∑ x ∈ p.rest, seen T root S x :=
    sum_le_sum fun x _ => card_charged_le x
  refine ⟨fun i j hij => ?_, hin, fun x hx => ?_, fun x hx => ?_, fun j => ?_⟩
  · have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => by positivity).1 z1 i
      (mem_univ i)
    have h3 := (sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 h2 j
      (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Or.inl (by exact_mod_cast h4)
    · exact Or.inr (by exact_mod_cast h4)
  · have h2 := (sum_eq_zero_iff_of_nonneg n5).1 z6 x hx
    rw [hin x hx] at h2
    have h3 : (far root S x : ℝ) = touch T root S x := by push_cast at h2; linarith
    exact_mod_cast h3
  · exact ((sum_eq_sum_iff_of_le fun x _ => card_charged_le x).1 (by omega) x hx).symm
  · exact ((sum_eq_sum_iff_of_le fun j _ => charges_ge h j).1 (by omega) j (mem_univ j)).symm

namespace Tightened

variable {p : Picks T root S} (ht : Tightened p) (h : RuleSys T root S)

include ht

/-- Every edge seen at the root by an unselected vertex is charged. -/
lemma mem_charged {x : R} (hx : x ∈ p.rest) {m : P} (hm : T.Adj (root x) m)
    (hs : s(root x, m) ∉ S x) : m ∈ charged T root S x := by
  have h1 : (charged T root S x).image (fun j => s(j, root x))
      = (inc T (root x)).filter fun e => e ∉ S x := by
    refine eq_of_subset_of_card_le (fun e he => ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 he
      obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hj
      exact mem_filter.2 ⟨mem_inc.2 ⟨h1, Sym2.mem_mk_right _ _⟩, h2⟩
    · rw [card_image_of_injective _ fun a b h => Sym2.congr_left.1 h]
      exact (ht.seen_eq x hx).le
  have h2 : s(m, root x) ∈ (charged T root S x).image fun j => s(j, root x) := by
    rw [h1]
    refine mem_filter.2 ⟨mem_inc.2 ⟨hm.symm, Sym2.mem_mk_right _ _⟩, ?_⟩
    rw [Sym2.eq_swap]; exact hs
  obtain ⟨j, hj, h3⟩ := mem_image.1 h2
  rwa [Sym2.congr_left.1 h3] at hj

include h

/-- Away from its root an unselected vertex misses exactly the edges touching the neighbors of the
root that it reaches directly. -/
lemma mem_far {x : R} (hx : x ∈ p.rest) {e : Sym2 P} (he : e ∈ T.edgeSet) (hr : root x ∉ e) :
    e ∈ S x ↔ ∃ m ∈ e, T.Adj (root x) m ∧ s(root x, m) ∉ S x := by
  have hin := ht.inner_zero x hx
  rw [inner, card_eq_zero, filter_eq_empty_iff] at hin
  have hsub : ∀ m, m ∈ sub T root S x → m ≠ root x → T.Adj (root x) m := by
    intro m hm hne
    obtain ⟨w⟩ := (mem_sub.1 hm).symm
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ v _ h1 w =>
      have h2 : T.Adj m v := SimpleGraph.deleteEdges_le _ h1
      have hv : v ∈ sub T root S x := mem_sub.2 (SimpleGraph.Reachable.symm ⟨w⟩)
      have h3 := hin (x := s(m, v)) (by simpa using h2)
      simp only [Sym2.mem_iff, not_and, not_forall] at h3
      by_cases h4 : root x = v
      · rw [h4]; exact h2.symm
      · obtain ⟨a, ha, hb⟩ := h3 (by push Not; exact ⟨hne.symm, h4⟩)
        rcases ha with rfl | rfl
        · exact absurd hm hb
        · exact absurd hv hb
  constructor
  · intro hS
    obtain ⟨a, ha, h1⟩ := sat_missed h.acyclic h.sat h.sub hS
    have h2 : a ≠ root x := fun h => hr (h ▸ ha)
    have h3 := hsub a h1 h2
    exact ⟨a, ha, h3, (adj_sub_iff h.acyclic h3).1 h1⟩
  · rintro ⟨m, hm, h1, h2⟩
    by_contra hS
    have h3 := (adj_sub_iff h.acyclic h1).2 h2
    have h4 := hin (x := e) (by simpa using he)
    push Not at h4
    obtain ⟨b, hb, h5⟩ := h4 hr
    have hne : m ≠ b := fun h => h5 (h ▸ h3)
    have h6 : e = s(m, b) := (Sym2.mem_and_mem_iff hne).1 ⟨hm, hb⟩
    subst h6
    exact h5 (mem_sub.2 ((mem_sub.1 h3).trans (Avoid.of_adj he hS)))

lemma eq_f {x : R} (hne : 0 < #(inc T (root x))) (hS : S x = ∅) : x = p.f (root x) := by
  by_contra hx
  have hrest : x ∈ p.rest := by
    refine mem_filter.2 ⟨mem_univ _, fun h1 => ?_⟩
    rcases mem_insert.1 h1 with h2 | h2
    · exact hx h2
    · obtain ⟨e, he, h3⟩ := mem_image.1 h2
      have := p.miss_g _ e he
      rw [h3, hS] at this
      exact singleton_ne_empty e this.symm
  obtain ⟨e, he⟩ := card_pos.1 hne
  obtain ⟨h1, h2⟩ := mem_inc.1 he
  obtain ⟨m, rfl⟩ := Sym2.mem_iff_exists.1 h2
  have h3 := ht.mem_charged hrest (m := m) h1 (by simp [hS])
  obtain ⟨-, -, -, e, he, -⟩ := mem_filter.1 h3
  simp [hS] at he

lemma eq_g {x : R} {a b : P} (hb : T.Adj (root x) b) (hab : a ≠ b)
    (hS : S x = {s(root x, a)}) : x = p.g (root x) s(root x, a) := by
  by_contra hx
  have hrest : x ∈ p.rest := by
    refine mem_filter.2 ⟨mem_univ _, fun h1 => ?_⟩
    rcases mem_insert.1 h1 with h2 | h2
    · rw [h2, p.miss_f] at hS; exact singleton_ne_empty _ hS.symm
    · obtain ⟨e, he, h3⟩ := mem_image.1 h2
      have := p.miss_g _ e he
      rw [h3, hS] at this
      exact hx (by rw [singleton_injective this, h3])
  have h3 := ht.mem_charged hrest hb (by
    rw [hS, mem_singleton, Sym2.congr_right]; exact hab.symm)
  obtain ⟨-, -, -, e, he, h4⟩ := mem_filter.1 h3
  rw [hS, mem_singleton] at he
  subst he
  rcases Sym2.mem_iff.1 h4 with h5 | h5
  · exact hb.ne h5.symm
  · exact hab h5.symm

end Tightened

end ChromaticTuranSecondLayer
