import Conjectures.PsEarPurity.SphereEars
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# At most two variables

If the complex has at most two more vertices than its facets, every ear decomposition with any
number of balls has a pure h-vector. With two boundary blocks in each piece the complements of the
facets are the edges of a complete multipartite graph, and a new ball splits one of its parts in
two.
-/

namespace PsEarPurity

open Finset Polynomial

variable {V : Type*} [DecidableEq V]

/-- The total size of a list of blocks. -/
def size (l : List (Finset V)) : ℕ := (l.map fun B => #B).sum

omit [DecidableEq V] in
@[simp] theorem size_nil : size ([] : List (Finset V)) = 0 := rfl
omit [DecidableEq V] in
@[simp] theorem size_cons (B : Finset V) (l : List (Finset V)) : size (B :: l) = #B + size l := by
  simp [size]
omit [DecidableEq V] in
@[simp] theorem size_append (l m : List (Finset V)) : size (l ++ m) = size l + size m := by
  simp [size]

omit [DecidableEq V] in
theorem size_pos {l : List (Finset V)} (h : ∀ B ∈ l, B.Nonempty) (hl : l ≠ []) : 0 < size l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons B l =>
    have := (h B List.mem_cons_self).card_pos
    rw [size_cons]
    omega

/-- The parts `l` describe the complex `Δ`: its faces are the subsets of `W` whose complement lies
in no part. -/
structure Multipartite (W : Finset V) (Δ : Finset (Finset V)) (l : List (Finset V)) : Prop where
  blocks : Blocks l
  verts_eq : verts l = W
  two_le : 2 ≤ l.length
  mem_iff : ∀ s, s ∈ Δ ↔ s ⊆ W ∧ ∀ B ∈ l, ¬ W \ s ⊆ B

/-- `v` lies below one of the monomials that correspond to the cuts of the list of parts. -/
def UnderCut (l : List (Finset V)) (v : Fin 2 → ℕ) : Prop :=
  ∃ l1 l2, l = l1 ++ l2 ∧ l1 ≠ [] ∧ l2 ≠ [] ∧ v 0 < size l1 ∧ v 1 < size l2

omit [DecidableEq V] in
theorem underCut_split {l1 l2 : List (Finset V)} {C D Q : Finset V} (hQ : #Q = #C + #D)
    (v : Fin 2 → ℕ) : UnderCut (l1 ++ C :: D :: l2) v ↔
      UnderCut (l1 ++ Q :: l2) v ∨ (v 0 < size l1 + #C ∧ v 1 < #D + size l2) := by
  constructor
  · rintro ⟨m1, m2, h1, h2, h3, h4, h5⟩
    rcases List.append_eq_append_iff.1 h1 with ⟨a, rfl, h6⟩ | ⟨a, rfl, rfl⟩
    · rcases a with _ | ⟨x, a⟩
      · refine Or.inl ⟨l1, Q :: l2, rfl, by simpa using h2, by simp, by simpa using h4, ?_⟩
        simp only [List.nil_append] at h6
        subst h6
        simp only [size_cons] at h5 ⊢
        omega
      · rcases a with _ | ⟨y, a⟩
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h6
          obtain ⟨rfl, rfl⟩ := h6
          exact Or.inr ⟨by simpa using h4, by simpa using h5⟩
        · simp only [List.cons_append, List.cons.injEq] at h6
          obtain ⟨rfl, rfl, rfl⟩ := h6
          refine Or.inl ⟨l1 ++ Q :: a, m2, by simp, by simp, h3, ?_, h5⟩
          simp only [size_append, size_cons] at h4 ⊢
          omega
    · refine Or.inl ⟨m1, a ++ Q :: l2, by simp, h2, by simp, h4, ?_⟩
      simp only [size_append, size_cons] at h5 ⊢
      omega
  · rintro (⟨m1, m2, h1, h2, h3, h4, h5⟩ | ⟨h4, h5⟩)
    · rcases List.append_eq_append_iff.1 h1 with ⟨a, rfl, h6⟩ | ⟨a, rfl, rfl⟩
      · rcases a with _ | ⟨x, a⟩
        · refine ⟨l1, C :: D :: l2, rfl, by simpa using h2, by simp, by simpa using h4, ?_⟩
          simp only [List.nil_append] at h6
          subst h6
          simp only [size_cons] at h5 ⊢
          omega
        · simp only [List.cons_append, List.cons.injEq] at h6
          obtain ⟨rfl, rfl⟩ := h6
          refine ⟨l1 ++ C :: D :: a, m2, by simp, by simp, h3, ?_, h5⟩
          simp only [size_append, size_cons] at h4 ⊢
          omega
      · refine ⟨m1, a ++ C :: D :: l2, by simp, h2, by simp, h4, ?_⟩
        simp only [size_append, size_cons] at h5 ⊢
        omega
    · exact ⟨l1 ++ [C], D :: l2, by simp, by simp, by simp, by simpa using h4, by simpa using h5⟩

section Step

variable {W : Finset V} {Δ : Finset (Finset V)} {l : List (Finset V)} {U C D : Finset V}

/-- The core of a new ball is the complement of a part, and its boundary blocks split this part. -/
theorem Multipartite.exists_part (h : Multipartite W Δ l) (hB : Blocks [U, C, D])
    (hW : verts [U, C, D] = W) (hbd : ∀ s ∈ ball U [C, D], s ∈ Δ ↔ ¬ U ⊆ s) :
    C ∪ D ∈ l ∧ U = W \ (C ∪ D) := by
  have hUW : U ⊆ W := hW ▸ subset_union_left
  have h1 := core_notMem hB hbd
  rw [h.mem_iff] at h1
  push Not at h1
  obtain ⟨Q, hQ, hUQ⟩ := h1 hUW
  have hQW : Q ⊆ W := h.verts_eq ▸ subset_verts hQ
  have h2 : W \ Q = U := by
    refine core_eq hB hbd (fun x hx => ?_) fun h3 => ?_
    · by_contra hxU
      exact (mem_sdiff.1 hx).2 (hUQ (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, hxU⟩))
    refine ((h.mem_iff _).1 h3).2 Q hQ ?_
    rw [Finset.sdiff_sdiff_eq_self hQW]
  have h3 : C ∪ D = Q := by
    have h4 : W \ U = C ∪ D := by
      rw [← hW, verts_cons, union_sdiff_cancel_left hB.disj_verts]
      simp
    rw [← h4, ← h2, Finset.sdiff_sdiff_eq_self hQW]
  rw [h3]
  exact ⟨hQ, h2.symm⟩

theorem Multipartite.step {l1 l2 : List (Finset V)} (h : Multipartite W Δ (l1 ++ (C ∪ D) :: l2))
    (hB : Blocks [U, C, D]) (hW : verts [U, C, D] = W) :
    Multipartite W (Δ ∪ ball U [C, D]) (l1 ++ C :: D :: l2) := by
  have hCD : Disjoint C D := hB.tail.disj (by simp)
  have hC : C.Nonempty := hB.1 C (by simp)
  have hD : D.Nonempty := hB.1 D (by simp)
  have hbl : Blocks (l1 ++ C :: D :: l2) := by
    obtain ⟨h1, h2⟩ := h.blocks
    constructor
    · intro B hB'
      simp only [List.mem_append, List.mem_cons] at hB' h1
      rcases hB' with h3 | rfl | rfl | h3
      · exact h1 B (Or.inl h3)
      · exact hC
      · exact hD
      · exact h1 B (Or.inr (Or.inr h3))
    · simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
        disjoint_union_left, disjoint_union_right] at h2 ⊢
      obtain ⟨a1, ⟨a2, a3⟩, a4⟩ := h2
      exact ⟨a1, ⟨⟨hCD, fun b hb => (a2 b hb).1⟩, fun b hb => (a2 b hb).2, a3⟩,
        fun a ha => ⟨(a4 a ha).1.1, (a4 a ha).1.2, (a4 a ha).2⟩⟩
  refine ⟨hbl, ?_, by simp only [List.length_append, List.length_cons]; omega, fun s => ?_⟩
  · rw [← h.verts_eq]
    ext x
    simp only [mem_verts, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨B, h3 | rfl | rfl | h3, hx⟩
      · exact ⟨B, Or.inl h3, hx⟩
      · exact ⟨_, Or.inr (Or.inl rfl), mem_union_left _ hx⟩
      · exact ⟨_, Or.inr (Or.inl rfl), mem_union_right _ hx⟩
      · exact ⟨B, Or.inr (Or.inr h3), hx⟩
    · rintro ⟨B, h3 | rfl | h3, hx⟩
      · exact ⟨B, Or.inl h3, hx⟩
      · rcases mem_union.1 hx with hx | hx
        · exact ⟨_, Or.inr (Or.inl rfl), hx⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hx⟩
      · exact ⟨B, Or.inr (Or.inr (Or.inr h3)), hx⟩
  · have hCW : C ∪ D ⊆ W := by
      rw [← h.verts_eq]
      exact subset_verts (by simp)
    rw [mem_union, h.mem_iff, mem_ball hB, hW]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · refine ⟨h1, fun B hB' hs => ?_⟩
        simp only [List.mem_append, List.mem_cons] at hB' h2
        rcases hB' with h3 | rfl | rfl | h3
        · exact h2 B (Or.inl h3) hs
        · exact h2 _ (Or.inr (Or.inl rfl)) (hs.trans subset_union_left)
        · exact h2 _ (Or.inr (Or.inl rfl)) (hs.trans subset_union_right)
        · exact h2 B (Or.inr (Or.inr h3)) hs
      · refine ⟨h1, fun B hB' hs => ?_⟩
        obtain ⟨x, hx, hxs⟩ := not_subset.1 h2
        obtain ⟨y, hy, hys⟩ := not_subset.1 h3
        have e1 : B = C := hbl.eq_of_mem hB' (by simp)
          (hs (mem_sdiff.2 ⟨hCW (mem_union_left _ hx), hxs⟩)) hx
        have e2 : B = D := hbl.eq_of_mem hB' (by simp)
          (hs (mem_sdiff.2 ⟨hCW (mem_union_right _ hy), hys⟩)) hy
        exact Finset.disjoint_left.1 hCD (e1 ▸ e2 ▸ hy) hy
    · rintro ⟨h1, h2⟩
      by_contra hcon
      rw [not_or] at hcon
      have h3 := hcon.1
      push Not at h3
      obtain ⟨B, hB', hs⟩ := h3 h1
      have e : B = C ∪ D := by
        by_contra hne
        refine h2 B ?_ hs
        simp only [List.mem_append, List.mem_cons] at hB' ⊢
        tauto
      subst e
      refine hcon.2 ⟨h1, fun h4 => h2 D (by simp) fun x hx => ?_,
        fun h4 => h2 C (by simp) fun x hx => ?_⟩
      · exact (mem_union.1 (hs hx)).resolve_left fun h5 => (mem_sdiff.1 hx).2 (h4 h5)
      · exact (mem_union.1 (hs hx)).resolve_right fun h5 => (mem_sdiff.1 hx).2 (h4 h5)

end Step

/-- The h-polynomial of a complex described by the parts `l`, multiplied by `(1 - t)^2`. -/
noncomputable def multipartitePoly (n : ℕ) (l : List (Finset V)) : ℤ[X] :=
  1 - (l.map fun B => X ^ (n - #B)).sum + ((l.length : ℤ[X]) - 1) * X ^ n

section Main

variable {W : Finset V} {L0 : List (Finset V)} {Q : Finset (Finset V) → Prop} {t d : ℕ}
  {Δ : Finset (Finset V)}

/-- The two-block case: the parts of the complete multipartite graph, the multicomplex generated by
the cuts, and the formula for the h-polynomial. -/
theorem Ears.exists_parts (h : Ears W L0 Q t Δ) (h0 : Blocks L0) (hW0 : verts L0 = W)
    (hd : #W = d + L0.length) (h2 : L0.length = 2) :
    ∃ l, Multipartite W Δ l ∧ (1 - X) ^ 2 * hPoly d Δ = multipartitePoly #W l ∧
      ∃ M : Finset (Fin 2 → ℕ), (∀ v, v ∈ M ↔ UnderCut l v) ∧ gf M = hPoly d Δ := by
  induction h with
  | base =>
    obtain ⟨B, C, rfl⟩ := List.length_eq_two.1 h2
    have hBC : Disjoint B C := h0.disj (by simp)
    have hWe : W = B ∪ C := by rw [← hW0]; simp
    have hc : #W = #B + #C := by rw [hWe, card_union_of_disjoint hBC]
    have hp := hPoly_sphere h0 hW0 hd
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
    refine ⟨[B, C], ⟨h0, hW0, by simp, fun s => ?_⟩, ?_, box ![#B, #C], fun v => ?_, ?_⟩
    · rw [mem_joinBoundaries h0, hW0]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      have k1 : W \ s ⊆ B ↔ C ⊆ s := by
        rw [hWe]
        constructor
        · intro h x hx
          by_contra hxs
          exact Finset.disjoint_left.1 hBC (h (by simp [hx, hxs])) hx
        · intro h x hx
          simp only [mem_sdiff, mem_union] at hx
          exact hx.1.resolve_right fun h' => hx.2 (h h')
      have k2 : W \ s ⊆ C ↔ B ⊆ s := by
        rw [hWe]
        constructor
        · intro h x hx
          by_contra hxs
          exact Finset.disjoint_left.1 hBC hx (h (by simp [hx, hxs]))
        · intro h x hx
          simp only [mem_sdiff, mem_union] at hx
          exact hx.1.resolve_left fun h' => hx.2 (h h')
      rw [k1, k2]
      tauto
    · rw [hp, multipartitePoly]
      have e1 : #W - #B = #C := by omega
      have e2 : #W - #C = #B := by omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil, e1, e2]
      push_cast
      have e3 : (X : ℤ[X]) ^ #W = X ^ #B * X ^ #C := by rw [hc, pow_add]
      rw [e3]
      linear_combination (1 - X) * br #C * one_sub_mul_br #B + (1 - X ^ #B) * one_sub_mul_br #C
    · rw [mem_box, Fin.forall_fin_two]
      constructor
      · intro h
        exact ⟨[B], [C], rfl, by simp, by simp, by simpa using h.1, by simpa using h.2⟩
      · rintro ⟨l1, l2, h1, h2, h3, h4, h5⟩
        rcases l1 with _ | ⟨x, _ | ⟨y, l1⟩⟩
        · exact absurd rfl h2
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact ⟨by simpa using h4, by simpa using h5⟩
        · simp only [List.cons_append, List.cons.injEq] at h1
          exact absurd (List.append_eq_nil_iff.1 h1.2.2.symm).2 h3
    · rw [gf_box, hp]
      simp [Fin.prod_univ_two]
  | @step t Δ U L h hB hW hl hbd hQ ih =>
    obtain ⟨l, h3, h4, M, h5, h6⟩ := ih
    obtain ⟨C, D, rfl⟩ := List.length_eq_two.1 (hl.trans h2)
    obtain ⟨h7, h8⟩ := h3.exists_part hB hW hbd
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem h7
    have hCD : Disjoint C D := hB.tail.disj (by simp)
    have hc := card_union_of_disjoint hCD
    have hs : #W = size (l1 ++ (C ∪ D) :: l2) := by
      rw [← h3.verts_eq, card_verts_sum h3.blocks, size]
    simp only [size_append, size_cons] at hs
    have hCW : C ∪ D ⊆ W := by
      rw [← h3.verts_eq]
      exact subset_verts (by simp)
    have hU : #U = size l1 + size l2 := by
      rw [h8, card_sdiff_of_subset hCW]
      omega
    have hp := hPoly_step hB hW hl hd hbd
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
    refine ⟨l1 ++ C :: D :: l2, h3.step hB hW, ?_,
      M ∪ box ![size l1 + #C, #D + size l2], fun v => ?_, ?_⟩
    · have e1 : #W - #C = #U + #D := by omega
      have e2 : #W - #D = #U + #C := by omega
      have e3 : #W - #(C ∪ D) = #U := by omega
      have e4 : #W = #U + #C + #D := by omega
      rw [hp, mul_add, h4, multipartitePoly, multipartitePoly]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        List.length_append, List.length_cons, e1, e2, e3]
      push_cast
      have e5 : (X : ℤ[X]) ^ #W = X ^ #U * X ^ #C * X ^ #D := by rw [e4, pow_add, pow_add]
      rw [e5, pow_add, pow_add]
      linear_combination X ^ #U * (1 - X) * br #D * one_sub_mul_br #C +
        X ^ #U * (1 - X ^ #C) * one_sub_mul_br #D
    · rw [mem_union, h5, underCut_split hc, mem_box, Fin.forall_fin_two]
      rfl
    · have h9 : M ∪ box ![size l1 + #C, #D + size l2] = M ∪ Fintype.piFinset
          ![Ico (size l1) (size l1 + #C), Ico (size l2) (size l2 + #D)] := by
        ext v
        simp only [mem_union, h5, mem_box, Fintype.mem_piFinset, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ico]
        constructor
        · rintro (hv | ⟨hv1, hv2⟩)
          · exact Or.inl hv
          · by_cases h10 : v 0 < size l1
            · refine Or.inl ⟨l1, (C ∪ D) :: l2, rfl, ?_, by simp, h10, ?_⟩
              · rintro rfl
                simp at h10
              · rw [size_cons]
                omega
            · by_cases h11 : v 1 < size l2
              · refine Or.inl ⟨l1 ++ [C ∪ D], l2, by simp, by simp, ?_, ?_, h11⟩
                · rintro rfl
                  simp at h11
                · rw [size_append, size_cons, size_nil]
                  omega
              · exact Or.inr ⟨⟨by omega, hv1⟩, by omega, by omega⟩
        · rintro (hv | ⟨⟨_, hv1⟩, _, hv2⟩)
          · exact Or.inl hv
          · exact Or.inr ⟨hv1, by omega⟩
      rw [h9, gf_union, h6, hp, gf_piFinset, Fin.prod_univ_two]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sum_Ico_pow]
        rw [hU, pow_add]
        ring
      · rw [Finset.disjoint_left]
        intro v hv hv'
        simp only [Fintype.mem_piFinset, Fin.forall_fin_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, mem_Ico] at hv'
        obtain ⟨m1, m2, h10, h11, h12, h13, h14⟩ := (h5 v).1 hv
        rcases List.append_eq_append_iff.1 h10 with ⟨a, rfl, h15⟩ | ⟨a, rfl, rfl⟩
        · rcases a with _ | ⟨x, a⟩
          · rw [List.append_nil] at h13
            omega
          · simp only [List.cons_append, List.cons.injEq] at h15
            obtain ⟨-, rfl⟩ := h15
            rw [size_append] at hv'
            omega
        · rw [size_append] at hv'
          omega

theorem Ears.isPureOSequence_of_le_two (h : Ears W L0 Q t Δ) (h0 : Blocks L0)
    (hW0 : verts L0 = W) (hd : #W = d + L0.length) (h2 : L0.length ≤ 2) :
    IsPureOSequence d (hVector d Δ) := by
  have hcard := h.card_le h0 hW0 hd
  rcases (by omega : L0.length = 2 ∨ L0.length < 2) with h2 | h2
  · obtain ⟨l, h3, -, M, h4, h5⟩ := h.exists_parts h0 hW0 hd h2
    refine (isPure_of_boxes (M := M) {b | ∃ l1 l2, l = l1 ++ l2 ∧ l1 ≠ [] ∧ l2 ≠ [] ∧
      b = ![size l1, size l2]} ?_ (fun v => ?_) ?_).isPureOSequence fun j hj => ?_
    · have h6 := h3.two_le
      rcases l with _ | ⟨B, _ | ⟨C, l⟩⟩
      · simp at h6
      · simp at h6
      · exact ⟨_, [B], C :: l, rfl, by simp, by simp, rfl⟩
    · rw [h4]
      constructor
      · rintro ⟨l1, l2, a1, a2, a3, a4, a5⟩
        exact ⟨_, ⟨l1, l2, a1, a2, a3, rfl⟩, mem_box.2 (Fin.forall_fin_two.2 ⟨a4, a5⟩)⟩
      · rintro ⟨_, ⟨l1, l2, a1, a2, a3, rfl⟩, hv⟩
        rw [mem_box, Fin.forall_fin_two] at hv
        exact ⟨l1, l2, a1, a2, a3, hv⟩
    · rintro _ ⟨l1, l2, rfl, a2, a3, rfl⟩
      constructor
      · rw [Fin.forall_fin_two]
        exact ⟨size_pos (fun B hB => h3.blocks.1 B (by simp [hB])) a2,
          size_pos (fun B hB => h3.blocks.1 B (by simp [hB])) a3⟩
      · have h6 := card_verts_sum h3.blocks
        rw [h3.verts_eq, hd, h2, ← size, size_append] at h6
        simp [Fin.sum_univ_two, h6]
    · rw [h5, coeff_hPoly (fun s hs => (hcard s hs).2) hj]
  · cases h with
    | base => exact (Ears.base (Q := (· ⊆ joinBoundaries L0))).isPureOSequence h0 hW0 hd
    | @step t Δ U L h hB hW hl hbd hQ =>
      exfalso
      have h3 := core_notMem hB hbd
      have h4 : U ∉ joinBoundaries L0 := fun h' => h3 (h.sphere_subset h')
      rw [mem_joinBoundaries h0] at h4
      push Not at h4
      obtain ⟨B, hBL, hBU⟩ := h4 (by rw [hW0, ← hW]; exact subset_union_left)
      obtain ⟨C, rfl⟩ : ∃ C, L0 = [C] := by
        rcases L0 with _ | ⟨C, _ | ⟨D, L0⟩⟩
        · simp at hBL
        · exact ⟨C, rfl⟩
        · simp at h2
      obtain ⟨D, rfl⟩ := List.length_eq_one_iff.1 hl
      obtain rfl := List.mem_singleton.1 hBL
      obtain ⟨x, hx⟩ := hB.1 D (by simp)
      have h5 : x ∈ B := by
        have : x ∈ verts [U, D] := by simp [hx]
        rw [hW, ← hW0] at this
        simpa using this
      exact Finset.disjoint_left.1 (hB.disj (by simp : D ∈ [D])) (hBU h5) hx

end Main

/-- **At most two variables.** If a PS ear-decomposable complex of dimension `d - 1` has at most
`d + 2` vertices, its h-vector is a pure O-sequence. The number of balls is arbitrary. -/
theorem isPureOSequence_of_card_vertices_le {d : ℕ} {Δ : Finset (Finset V)}
    (h : IsPSEarDecomposable d Δ) (hn : #(vertices Δ) ≤ d + 2) :
    IsPureOSequence d (hVector d Δ) := by
  obtain ⟨t, P, h⟩ := h
  obtain ⟨L0, h1, h2, h3, -, h5⟩ := h.ears (fun _ => True) fun _ _ _ => trivial
  exact h5.isPureOSequence_of_le_two h1 h2 h3 (by omega)

/-- **The formula in the two-variable case.** If a PS ear-decomposable complex of dimension `d - 1`
has `n = d + 2` vertices, its vertex set is partitioned into parts `l` such that the faces are the
sets of vertices whose complement lies in no part, and
`(1 - t)^2 ∑ h_j t^j = 1 - ∑ t^(n - |B|) + (r - 1) t^n`, where `B` runs over the `r` parts. -/
theorem exists_multipartite_of_card_vertices_eq {d : ℕ} {Δ : Finset (Finset V)}
    (h : IsPSEarDecomposable d Δ) (hn : #(vertices Δ) = d + 2) :
    ∃ l, Multipartite (vertices Δ) Δ l ∧
      (1 - X) ^ 2 * ∑ j ∈ range (d + 1), C (hVector d Δ j) * X ^ j =
        1 - (l.map fun B => X ^ (d + 2 - #B)).sum + ((l.length : ℤ[X]) - 1) * X ^ (d + 2) := by
  obtain ⟨t, P, h⟩ := h
  obtain ⟨L0, h1, h2, h3, -, h5⟩ := h.ears (fun _ => True) fun _ _ _ => trivial
  obtain ⟨l, h6, h7, -⟩ := h5.exists_parts h1 h2 h3 (by omega)
  have hcard := h5.card_le h1 h2 h3
  refine ⟨l, h6, ?_⟩
  rw [multipartitePoly, hn] at h7
  rw [← h7]
  congr 1
  have h8 : (hPoly d Δ).natDegree < d + 1 := by
    refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun s hs => ?_)
    have h9 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
      simpa using natDegree_sub_le (1 : ℤ[X]) X
    refine natDegree_mul_le.trans ?_
    have h10 := (natDegree_pow_le (p := (1 - X : ℤ[X])) (n := d - #s)).trans
      (Nat.mul_le_mul_left _ h9)
    have h11 := (hcard s hs).2
    rw [natDegree_X_pow]
    omega
  rw [(hPoly d Δ).as_sum_range' _ h8]
  refine sum_congr rfl fun j hj => ?_
  rw [← C_mul_X_pow_eq_monomial, coeff_hPoly (fun s hs => (hcard s hs).2)
    (Nat.lt_succ_iff.1 (mem_range.1 hj))]

end PsEarPurity
