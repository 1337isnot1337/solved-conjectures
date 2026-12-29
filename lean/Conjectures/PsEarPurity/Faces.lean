import Conjectures.PsEarPurity.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Joins of simplex boundaries and their h-polynomials
-/

namespace PsEarPurity

open Finset Polynomial

variable {V : Type*} [DecidableEq V]

/-- The union of the blocks of a list. -/
def verts (L : List (Finset V)) : Finset V := L.foldr (· ∪ ·) ∅

/-- The number `∑ (|B| - 1)` of vertices in each facet of the join of the boundaries. -/
def rank (L : List (Finset V)) : ℕ := (L.map fun B => #B - 1).sum

@[simp] theorem verts_nil : verts ([] : List (Finset V)) = ∅ := rfl
@[simp] theorem verts_cons (B : Finset V) (L : List (Finset V)) :
    verts (B :: L) = B ∪ verts L := rfl

theorem mem_verts {L : List (Finset V)} {x : V} : x ∈ verts L ↔ ∃ B ∈ L, x ∈ B := by
  induction L with
  | nil => simp
  | cons B L ih => simp [ih]

theorem subset_verts {L : List (Finset V)} {B : Finset V} (h : B ∈ L) : B ⊆ verts L :=
  fun _ hx => mem_verts.2 ⟨B, h, hx⟩

omit [DecidableEq V] in
theorem Blocks.tail {B : Finset V} {L : List (Finset V)} (h : Blocks (B :: L)) : Blocks L :=
  ⟨fun C hC => h.1 C (List.mem_cons_of_mem _ hC), (List.pairwise_cons.1 h.2).2⟩

omit [DecidableEq V] in
theorem Blocks.head {B : Finset V} {L : List (Finset V)} (h : Blocks (B :: L)) : B.Nonempty :=
  h.1 B List.mem_cons_self

omit [DecidableEq V] in
theorem Blocks.disj {B C : Finset V} {L : List (Finset V)} (h : Blocks (B :: L)) (hC : C ∈ L) :
    Disjoint B C := (List.pairwise_cons.1 h.2).1 C hC

theorem Blocks.disj_verts {B : Finset V} {L : List (Finset V)} (h : Blocks (B :: L)) :
    Disjoint B (verts L) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨C, hC, hxC⟩ := mem_verts.1 hx'
  exact Finset.disjoint_left.1 (h.disj hC) hx hxC

omit [DecidableEq V] in
theorem Blocks.nodup {L : List (Finset V)} (h : Blocks L) : L.Nodup := by
  refine h.2.imp_of_mem ?_
  intro a b ha _ hab e
  subst e
  exact (h.1 a ha).ne_empty (disjoint_self.1 hab)

omit [DecidableEq V] in
/-- Different blocks are disjoint. -/
theorem Blocks.eq_or_disj {L : List (Finset V)} (h : Blocks L) {B C : Finset V} (hB : B ∈ L)
    (hC : C ∈ L) (hne : B ≠ C) : Disjoint B C :=
  h.2.forall hB hC hne

omit [DecidableEq V] in
theorem Blocks.eq_of_mem {L : List (Finset V)} (h : Blocks L) {B C : Finset V} (hB : B ∈ L)
    (hC : C ∈ L) {x : V} (h1 : x ∈ B) (h2 : x ∈ C) : B = C := by
  by_contra hne
  exact Finset.disjoint_left.1 (h.eq_or_disj hB hC hne) h1 h2

theorem mem_join {A B : Finset (Finset V)} {s : Finset V} :
    s ∈ join A B ↔ ∃ a ∈ A, ∃ b ∈ B, a ∪ b = s := by simp [join, mem_image₂]

/-- A set of vertices is a face of the join of the boundaries exactly when it contains none of the
blocks. -/
theorem mem_joinBoundaries {L : List (Finset V)} (h : Blocks L) {s : Finset V} :
    s ∈ joinBoundaries L ↔ s ⊆ verts L ∧ ∀ B ∈ L, ¬ B ⊆ s := by
  induction L generalizing s with
  | nil => simp [joinBoundaries]
  | cons B L ih =>
    simp only [joinBoundaries, mem_join, simplexBoundary, mem_ssubsets, verts_cons,
      List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [ih h.tail] at hb
      refine ⟨union_subset_union ha.1 hb.1, fun hB => ha.2 fun x hx => ?_, fun C hC hCs => ?_⟩
      · rcases mem_union.1 (hB hx) with h1 | h1
        · exact h1
        · exact absurd (hb.1 h1) (Finset.disjoint_left.1 h.disj_verts hx)
      · refine hb.2 C hC fun x hx => ?_
        rcases mem_union.1 (hCs hx) with h1 | h1
        · exact absurd hx (Finset.disjoint_left.1 (h.disj hC) (ha.1 h1))
        · exact h1
    · rintro ⟨h1, h2, h3⟩
      refine ⟨s ∩ B, ⟨inter_subset_right, fun hB => h2 (hB.trans inter_subset_left)⟩, s ∩ verts L,
        (ih h.tail).2 ⟨inter_subset_right, fun C hC hCs => h3 C hC (hCs.trans inter_subset_left)⟩,
        ?_⟩
      rw [← inter_union_distrib_left, inter_eq_left.2 h1]

/-- The faces of a ball. -/
theorem mem_ball {U : Finset V} {L : List (Finset V)} (h : Blocks (U :: L)) {s : Finset V} :
    s ∈ join (simplex U) (joinBoundaries L) ↔ s ⊆ verts (U :: L) ∧ ∀ B ∈ L, ¬ B ⊆ s := by
  simp only [mem_join, simplex, mem_powerset, verts_cons]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [mem_joinBoundaries h.tail] at hb
    refine ⟨union_subset_union ha hb.1, fun C hC hCs => hb.2 C hC fun x hx => ?_⟩
    rcases mem_union.1 (hCs hx) with h1 | h1
    · exact absurd hx (Finset.disjoint_left.1 (h.disj hC) (ha h1))
    · exact h1
  · rintro ⟨h1, h3⟩
    refine ⟨s ∩ U, inter_subset_right, s ∩ verts L, (mem_joinBoundaries h.tail).2
      ⟨inter_subset_right, fun C hC hCs => h3 C hC (hCs.trans inter_subset_left)⟩, ?_⟩
    rw [← inter_union_distrib_left, inter_eq_left.2 h1]

/-- The faces of the boundary of a ball. -/
theorem mem_ballBoundary {U : Finset V} {L : List (Finset V)} (h : Blocks (U :: L))
    {s : Finset V} : s ∈ join (simplexBoundary U) (joinBoundaries L) ↔
      s ∈ join (simplex U) (joinBoundaries L) ∧ ¬ U ⊆ s := by
  change s ∈ joinBoundaries (U :: L) ↔ _
  rw [mem_joinBoundaries h, mem_ball h]
  simp only [List.mem_cons, forall_eq_or_imp]
  tauto

/-- The simplex factor of a ball consists of the vertices that can be added to every face. -/
theorem mem_core_iff {U : Finset V} {L : List (Finset V)} (h : Blocks (U :: L)) {x : V} :
    x ∈ U ↔ {x} ∈ join (simplex U) (joinBoundaries L) ∧
      ∀ s ∈ join (simplex U) (joinBoundaries L),
        insert x s ∈ join (simplex U) (joinBoundaries L) := by
  constructor
  · intro hx
    have key : ∀ s ∈ join (simplex U) (joinBoundaries L),
        insert x s ∈ join (simplex U) (joinBoundaries L) := by
      intro s hs
      rw [mem_ball h] at hs ⊢
      refine ⟨insert_subset (by simp [hx]) hs.1, fun C hC hCs => hs.2 C hC fun y hy => ?_⟩
      rcases mem_insert.1 (hCs hy) with rfl | h1
      · exact absurd hy (Finset.disjoint_left.1 (h.disj hC) hx)
      · exact h1
    refine ⟨?_, key⟩
    have := key ∅ ((mem_ball h).2 ⟨empty_subset _, fun C hC hCs =>
      (h.1 C (List.mem_cons_of_mem _ hC)).ne_empty (subset_empty.1 hCs)⟩)
    simpa using this
  · rintro ⟨h1, h2⟩
    by_contra hx
    have h3 := ((mem_ball h).1 h1).1 (mem_singleton_self x)
    rw [verts_cons, mem_union] at h3
    obtain ⟨C, hC, hxC⟩ := mem_verts.1 (h3.resolve_left hx)
    have h4 : C.erase x ∈ join (simplex U) (joinBoundaries L) := by
      refine (mem_ball h).2 ⟨((erase_subset _ _).trans (subset_verts hC)).trans (by simp),
        fun D hD hDs => ?_⟩
      obtain ⟨y, hy⟩ := h.tail.1 D hD
      have : D = C := h.tail.eq_of_mem hD hC hy (mem_of_mem_erase (hDs hy))
      subst this
      exact notMem_erase x D (hDs hxC)
    have h5 := ((mem_ball h).1 (h2 _ h4)).2 C hC
    rw [insert_erase hxC] at h5
    exact h5 Subset.rfl

/-- The boundary of a PS ball does not depend on the way it is written as a join. -/
theorem IsPSBall.boundary_unique {d d' : ℕ} {E b b' : Finset (Finset V)} (h : IsPSBall d E b)
    (h' : IsPSBall d' E b') : b = b' := by
  obtain ⟨U, L, h1, rfl, rfl, -⟩ := h
  obtain ⟨U', L', h1', h2', rfl, -⟩ := h'
  have hU : U = U' := by
    ext x
    rw [mem_core_iff h1, mem_core_iff h1', h2']
  subst hU
  ext s
  rw [mem_ballBoundary h1, mem_ballBoundary h1', h2']

/-! ### Sizes of the facets -/

theorem card_verts {L : List (Finset V)} (h : Blocks L) : #(verts L) = rank L + L.length := by
  induction L with
  | nil => simp [rank]
  | cons B L ih =>
    have h1 := h.head.card_pos
    have h2 := ih h.tail
    rw [verts_cons, card_union_of_disjoint h.disj_verts, h2]
    simp only [rank, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem card_verts_sum {L : List (Finset V)} (h : Blocks L) :
    #(verts L) = (L.map fun B => #B).sum := by
  induction L with
  | nil => simp
  | cons B L ih => simp [card_union_of_disjoint h.disj_verts, ih h.tail]

theorem exists_facet {L : List (Finset V)} (h : Blocks L) :
    ∀ s ∈ joinBoundaries L, ∃ t ∈ joinBoundaries L, s ⊆ t ∧ #t = rank L := by
  induction L with
  | nil => simp [joinBoundaries, rank]
  | cons B L ih =>
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_join.1 hs
    obtain ⟨t, ht, hbt, hct⟩ := ih h.tail b hb
    rw [simplexBoundary, mem_ssubsets] at ha
    obtain ⟨x, hx, hxa⟩ := Finset.exists_of_ssubset ha
    refine ⟨B.erase x ∪ t, mem_join.2 ⟨_, mem_ssubsets.2 (erase_ssubset hx), _, ht, rfl⟩,
      union_subset_union (fun y hy => mem_erase.2 ⟨fun e => hxa (e ▸ hy), ha.1 hy⟩) hbt, ?_⟩
    have h1 := (mem_joinBoundaries h.tail).1 ht
    rw [card_union_of_disjoint ((h.disj_verts.mono_right h1.1).mono_left (erase_subset _ _)), hct,
      card_erase_of_mem hx]
    simp [rank]

theorem card_le_rank {L : List (Finset V)} (h : Blocks L) {s : Finset V}
    (hs : s ∈ joinBoundaries L) : #s ≤ rank L := by
  obtain ⟨t, -, h1, h2⟩ := exists_facet h s hs
  exact h2 ▸ card_le_card h1

theorem empty_mem_joinBoundaries {L : List (Finset V)} (h : Blocks L) : ∅ ∈ joinBoundaries L :=
  (mem_joinBoundaries h).2 ⟨empty_subset _, fun B hB hs =>
    (h.1 B hB).ne_empty (subset_empty.1 hs)⟩

omit [DecidableEq V] in
theorem isPureComplex_iff {Δ : Finset (Finset V)} {d r : ℕ} (hne : Δ.Nonempty)
    (h : ∀ s ∈ Δ, ∃ t ∈ Δ, s ⊆ t ∧ #t = r) : IsPureComplex d Δ ↔ r = d := by
  constructor
  · intro hd
    obtain ⟨s, hs⟩ := hne
    obtain ⟨t, ht, -, hr⟩ := h s hs
    rw [← hr]
    refine hd t ⟨ht, fun u hu htu => ?_⟩
    obtain ⟨w, -, h1, h2⟩ := h u hu
    have : t = w := eq_of_subset_of_card_le (htu.trans h1) (by omega)
    exact this ▸ h1
  · rintro rfl s hs
    obtain ⟨t, ht, h1, h2⟩ := h s hs.prop
    rw [← h2, Subset.antisymm h1 (hs.le_of_ge ht h1)]

theorem isPureComplex_joinBoundaries {L : List (Finset V)} (h : Blocks L) {d : ℕ} :
    IsPureComplex d (joinBoundaries L) ↔ rank L = d :=
  isPureComplex_iff ⟨_, empty_mem_joinBoundaries h⟩ (exists_facet h)

theorem isPureComplex_ball {U : Finset V} {L : List (Finset V)} (h : Blocks (U :: L)) {d : ℕ} :
    IsPureComplex d (join (simplex U) (joinBoundaries L)) ↔ #U + rank L = d := by
  refine isPureComplex_iff ⟨∅ ∪ ∅, mem_join.2 ⟨∅, by simp [simplex], ∅,
    empty_mem_joinBoundaries h.tail, rfl⟩⟩ fun s hs => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_join.1 hs
  obtain ⟨t, ht, hbt, hct⟩ := exists_facet h.tail b hb
  refine ⟨U ∪ t, mem_join.2 ⟨U, by simp [simplex], t, ht, rfl⟩,
    union_subset_union (mem_powerset.1 ha) hbt, ?_⟩
  rw [card_union_of_disjoint (h.disj_verts.mono_right ((mem_joinBoundaries h.tail).1 ht).1), hct]

/-! ### The h-polynomial -/

/-- The polynomial `[b] = 1 + t + ⋯ + t^(b-1)`. -/
noncomputable def br (b : ℕ) : ℤ[X] := ∑ i ∈ range b, X ^ i

theorem one_sub_mul_br (b : ℕ) : (1 - X) * br b = 1 - X ^ b := mul_neg_geom_sum X b

/-- The contribution `∑ t^|s| (1-t)^(r-|s|)` of a family of faces to the h-polynomial. -/
noncomputable def hPoly (r : ℕ) (Δ : Finset (Finset V)) : ℤ[X] :=
  ∑ s ∈ Δ, X ^ #s * (1 - X) ^ (r - #s)

omit [DecidableEq V] in
theorem coeff_hPoly {d : ℕ} {Δ : Finset (Finset V)} (h : ∀ s ∈ Δ, #s ≤ d) {j : ℕ} (hj : j ≤ d) :
    (hPoly d Δ).coeff j = hVector d Δ j := by
  have h1 : ∀ s ∈ Δ, (X ^ #s * (1 - X) ^ (d - #s) : ℤ[X]).coeff j =
      ∑ i ∈ range (j + 1), if #s = i then
        (-1) ^ (j - i) * ((d - i).choose (d - j) : ℤ) else 0 := by
    intro s hs
    rw [sum_ite_eq, coeff_X_pow_mul']
    simp only [mem_range, Nat.lt_succ_iff]
    split_ifs with h2
    · have h3 : (1 - X : ℤ[X]) = 1 + (C (-1)) * X := by simp [sub_eq_add_neg]
      rw [h3, add_comm, add_pow, finsetSum_coeff, sum_eq_single (j - #s)]
      · rw [one_pow, mul_one, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, ← C_eq_natCast,
          coeff_mul_C, coeff_X_pow_self, one_mul]
        congr 2
        have := h s hs
        rw [← Nat.choose_symm (by omega : d - j ≤ d - #s)]
        congr 1
        omega
      · intro b _ hb
        rw [one_pow, mul_one, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, ← C_eq_natCast,
          coeff_mul_C, coeff_X_pow, ite_eq_right (Ne.symm hb)]
        simp
      · intro hb
        exact absurd (mem_range.2 (by omega)) hb
    · rfl
  rw [hPoly, finsetSum_coeff, sum_congr rfl h1, sum_comm, hVector]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, faceCount, nsmul_eq_mul, mul_comm]

/-- The h-polynomial of a join on disjoint vertex sets is the product. -/
theorem hPoly_join {A B : Finset (Finset V)} {S T : Finset V} (hST : Disjoint S T) {p q : ℕ}
    (hA : ∀ s ∈ A, s ⊆ S ∧ #s ≤ p) (hB : ∀ s ∈ B, s ⊆ T ∧ #s ≤ q) :
    hPoly (p + q) (join A B) = hPoly p A * hPoly q B := by
  have hinj : Set.InjOn (Function.uncurry fun x y : Finset V => x ∪ y) (A ×ˢ B : Finset _) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' e
    simp only [coe_product, Set.mem_prod, mem_coe] at hab hab'
    have key : ∀ a b, a ⊆ S → b ⊆ T → (a ∪ b) ∩ S = a ∧ (a ∪ b) ∩ T = b := by
      intro a b ha hb
      rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.2 ha,
        inter_eq_left.2 hb, disjoint_iff_inter_eq_empty.1 (hST.symm.mono_left hb),
        disjoint_iff_inter_eq_empty.1 (hST.mono_left ha)]
      simp
    have h1 := key a b (hA a hab.1).1 (hB b hab.2).1
    have h2 := key a' b' (hA a' hab'.1).1 (hB b' hab'.2).1
    simp only [Function.uncurry] at e
    rw [e] at h1
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  rw [hPoly, join, image₂, sum_image hinj, sum_product, hPoly, hPoly, sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have h1 := hA a ha
  have h2 := hB b hb
  simp only [Function.uncurry]
  rw [card_union_of_disjoint ((hST.mono_left h1.1).mono_right h2.1),
    show p + q - (#a + #b) = (p - #a) + (q - #b) by omega, pow_add, pow_add]
  ring

theorem hPoly_simplexBoundary {B : Finset V} (h : B.Nonempty) :
    hPoly (#B - 1) (simplexBoundary B) = br #B := by
  have h0 : (1 - X : ℤ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp at this
  apply mul_left_cancel₀ h0
  have hc := h.card_pos
  rw [one_sub_mul_br, hPoly, mul_sum]
  have h1 : ∀ s ∈ simplexBoundary B, (1 - X : ℤ[X]) * (X ^ #s * (1 - X) ^ (#B - 1 - #s)) =
      X ^ #s * (1 - X) ^ (#B - #s) := by
    intro s hs
    have := card_lt_card (mem_ssubsets.1 hs)
    rw [show #B - #s = (#B - 1 - #s) + 1 by omega, pow_succ]
    ring
  rw [sum_congr rfl h1]
  have h2 := Finset.sum_pow_mul_eq_add_pow (X : ℤ[X]) (1 - X) B
  rw [add_sub_cancel, one_pow, ← insert_erase (mem_powerset_self B), sum_insert (by simp)] at h2
  simp only [tsub_self, pow_zero, mul_one] at h2
  rw [simplexBoundary, ssubsets]
  linear_combination h2

theorem hPoly_joinBoundaries {L : List (Finset V)} (h : Blocks L) :
    hPoly (rank L) (joinBoundaries L) = (L.map fun B => br #B).prod := by
  induction L with
  | nil => simp [joinBoundaries, rank, hPoly]
  | cons B L ih =>
    simp only [joinBoundaries, List.map_cons, List.prod_cons, rank, List.sum_cons]
    rw [hPoly_join h.disj_verts (p := #B - 1) (q := (L.map fun B => #B - 1).sum), ← ih h.tail,
      hPoly_simplexBoundary h.head]
    · rfl
    · intro s hs
      have := card_lt_card (mem_ssubsets.1 hs)
      exact ⟨(mem_ssubsets.1 hs).1, by omega⟩
    · intro s hs
      exact ⟨((mem_joinBoundaries h.tail).1 hs).1, card_le_rank h.tail hs⟩

/-- The contribution of the faces of a ball outside its boundary. -/
theorem hPoly_interior {U : Finset V} {L : List (Finset V)} (h : Blocks (U :: L)) :
    hPoly (#U + rank L) {s ∈ join (simplex U) (joinBoundaries L) | U ⊆ s} =
      X ^ #U * (L.map fun B => br #B).prod := by
  have h1 : {s ∈ join (simplex U) (joinBoundaries L) | U ⊆ s} = join {U} (joinBoundaries L) := by
    ext s
    simp only [mem_filter, mem_join, mem_singleton, simplex, mem_powerset]
    constructor
    · rintro ⟨⟨a, ha, b, hb, rfl⟩, h2⟩
      refine ⟨U, rfl, b, hb, Subset.antisymm (union_subset h2 subset_union_right)
        (union_subset_union_left ha)⟩
    · rintro ⟨_, rfl, b, hb, rfl⟩
      exact ⟨⟨_, Subset.rfl, b, hb, rfl⟩, subset_union_left⟩
  rw [h1, hPoly_join h.disj_verts (by simp)
    (fun s hs => ⟨((mem_joinBoundaries h.tail).1 hs).1, card_le_rank h.tail hs⟩),
    hPoly_joinBoundaries h.tail]
  simp [hPoly]

end PsEarPurity
