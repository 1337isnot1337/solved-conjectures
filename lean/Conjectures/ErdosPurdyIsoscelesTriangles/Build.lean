import Conjectures.ErdosPurdyIsoscelesTriangles.LocalLine
import Conjectures.ErdosPurdyIsoscelesTriangles.Arith

/-!
# Extremal sets and exact losses on the supports
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ}

lemma arr_even (hp : 0 < p) (hE : Module.finrank ℝ E = 2 * p) {P : Fin p → Submodule ℝ E}
    (hP : IsFrame P) {ρ : Fin p → ℝ} (hρ : ∀ l, 0 < ρ l)
    (hr : ∀ l m k, l ≠ m → l ≠ k → m ≠ k → ρ l = ρ m ∨ ρ l = ρ k ∨ ρ m = ρ k) : Arr P ⊥ ρ where
  frame := hP
  fin := by simp
  perp := fun _ => Submodule.isOrtho_bot_right
  span := fun U hU => (hP.eq_bot_of_ortho hp (D := ⊤) (fun _ => le_top)
    (by rw [finrank_top]; exact hE.le) le_top hU).le
  pos := hρ
  radii := hr
  line := Or.inl rfl

lemma arr_odd (hE : Module.finrank ℝ E = 2 * p + 1) {P : Fin p → Submodule ℝ E}
    (hP : IsFrame P) {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 1) (hPW : ∀ l, P l ⟂ W)
    {ρ : ℝ} (hρ : 0 < ρ) : Arr P W fun _ => ρ where
  frame := hP
  fin := hW.le
  perp := hPW
  span := fun _ hU => hP.le_line hE hW hPW hU
  pos := fun _ => hρ
  radii := fun _ _ _ _ _ _ => Or.inl rfl
  line := Or.inr fun _ _ => rfl

/-- Planes spanned by disjoint pairs of members of an orthonormal family. -/
lemma frame_of_orthonormal {N : ℕ} {v : Fin N → E} (hv : Orthonormal ℝ v) (hN : 2 * p ≤ N) :
    IsFrame fun l : Fin p => Submodule.span ℝ (Set.range fun j : Fin 2 =>
      v ⟨2 * l + j, by omega⟩) where
  two := fun l => by
    have h : LinearIndependent ℝ fun j : Fin 2 => v ⟨2 * l + j, by omega⟩ :=
      (hv.comp (fun j : Fin 2 => (⟨2 * l + j, by omega⟩ : Fin N)) fun a b hab => by
        have := congrArg Fin.val hab; ext; simp only at this; omega).linearIndependent
    rw [finrank_span_eq_card h, Fintype.card_fin]
  ortho := fun l m hlm => by
    rw [Submodule.isOrtho_span]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine hv.2 fun h => hlm ?_
    have := congrArg Fin.val h; ext; simp only at this; omega

lemma exists_frame_even (hE : Module.finrank ℝ E = 2 * p) :
    ∃ P : Fin p → Submodule ℝ E, IsFrame P :=
  ⟨_, frame_of_orthonormal (stdOrthonormalBasis ℝ E).orthonormal hE.ge⟩

lemma exists_frame_odd (hE : Module.finrank ℝ E = 2 * p + 1) :
    ∃ (P : Fin p → Submodule ℝ E) (W : Submodule ℝ E), IsFrame P ∧ Module.finrank ℝ W = 1 ∧
      ∀ l, P l ⟂ W := by
  have hv := (stdOrthonormalBasis ℝ E).orthonormal
  refine ⟨_, ℝ ∙ (stdOrthonormalBasis ℝ E ⟨2 * p, by omega⟩),
    frame_of_orthonormal hv (by omega), ?_, fun l => ?_⟩
  · exact finrank_span_singleton (hv.ne_zero _)
  · rw [Submodule.isOrtho_span]
    rintro _ ⟨i, rfl⟩ _ rfl
    refine hv.2 fun h => ?_
    have := congrArg Fin.val h; simp only at this; omega

lemma circles_disjoint {P : Fin p → Submodule ℝ E} {W : Submodule ℝ E} {ρ : Fin p → ℝ}
    (h : Arr P W ρ) {o : E} {C : Fin p → Finset E} (hC : ∀ l, ∀ x ∈ C l, OnCirc o (P l) (ρ l) x) :
    (Set.univ : Set (Fin p)).PairwiseDisjoint C := by
  intro l _ m _ hlm
  change Disjoint (C l) (C m)
  rw [disjoint_left]
  intro x hx hx'
  exact (hC l x hx).ne_center (h.pos l) (sub_eq_zero.1 (inner_self_eq_zero.1
    (inner_zero (h.frame.ortho l m hlm) (hC l x hx).1 (hC m x hx').1)))

lemma card_circles {C : Fin p → Finset E} (hd : (Set.univ : Set (Fin p)).PairwiseDisjoint C) :
    #(univ.biUnion C) = ∑ l, #(C l) :=
  card_biUnion fun l _ m _ hlm => hd (Set.mem_univ l) (Set.mem_univ m) hlm

lemma circles_line_disjoint {P : Fin p → Submodule ℝ E} {W : Submodule ℝ E} {ρ : Fin p → ℝ}
    (h : Arr P W ρ) {o : E} {C : Fin p → Finset E} (hC : ∀ l, ∀ x ∈ C l, OnCirc o (P l) (ρ l) x)
    {L : Finset E} (hL : ∀ x ∈ L, x - o ∈ W) : Disjoint (univ.biUnion C) L := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨l, _, hx⟩ := mem_biUnion.1 hx
  exact (hC l x hx).ne_center (h.pos l) (sub_eq_zero.1 (inner_self_eq_zero.1
    (inner_zero (h.perp l) (hC l x hx).1 (hL x hx'))))

/-- Extremal sets in odd dimension. -/
theorem odd_build (hE : Module.finrank ℝ E = 2 * p + 1) (c : Fin p → ℕ) {m : ℕ}
    (hm : 4 ≤ m) : ∃ S : Finset E, #S = ∑ i, c i + m ∧
      (∀ b : Prop, (nc b S S S : ℤ) ≤ 6 * oddLoss c m) ∧
      (6 ≤ m → (nc True S S S : ℤ) < 6 * oddLoss c m) := by
  obtain ⟨P, W, hP, hW, hPW⟩ := exists_frame_odd hE
  have hA := arr_odd hE hP hW hPW one_pos
  -- the circular sets do not depend on the convention
  choose C hC1 hC2 hC3 _ using fun l => exists_circle_set (hP.two l) False (0 : E) one_pos (c l)
  have hd := circles_disjoint hA hC2
  have hCb : ∀ b : Prop, ∀ l, (nc b (C l) (C l) (C l) : ℤ) ≤ 6 * B (c l) := by
    intro b l
    refine le_trans ?_ (hC3 l)
    unfold nc
    refine Nat.cast_le.2 (sum_le_sum fun x hx => sum_le_sum fun y hy => sum_le_sum fun z hz => ?_)
    by_cases h : Nt b x y z
    · rw [ite_eq_left h, ite_eq_left]
      exact ⟨h.1, h.2.1, h.2.2.1, fun ht => h.2.2.2 ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
        Or.inr (onCirc_not_collinear (hC2 l x hx) (hC2 l y hy) (hC2 l z hz) h.1 h.2.1 h.2.2.1)⟩⟩
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have key : ∀ L : Finset E, #L = m → (∀ x ∈ L, x - 0 ∈ W) → (0 : E) ∉ L →
      (∀ (b : Prop) (C : Finset E), (∀ x ∈ C, ∃ P, P ⟂ W ∧ OnCirc 0 P 1 x) →
        (nc b C L L : ℤ) = #C * (m * (m - 1) - 2 * J m)) →
      #(univ.biUnion C ∪ L) = ∑ i, c i + m ∧ ∀ b : Prop,
        (nc b (univ.biUnion C ∪ L) (univ.biUnion C ∪ L) (univ.biUnion C ∪ L) : ℤ) ≤
          6 * oddLoss c m - 6 * (m.choose 3 : ℤ) + nc b L L L := by
    intro L hL1 hL2 hL3 hL4
    have hdL := circles_line_disjoint hA hC2 hL2
    have hcard : #(univ.biUnion C) = ∑ i, c i := by
      rw [card_circles hd]; exact sum_congr rfl fun l _ => hC1 l
    refine ⟨by rw [card_union_of_disjoint hdL, hcard, hL1], fun b => ?_⟩
    rw [nc_union_self b hdL, hA.nc_circles b hC2 hd, hA.nc_line_circles b hC2 hL2 hL3]
    push_cast
    rw [hL4 b _ fun x hx => by
      obtain ⟨l, _, hx⟩ := mem_biUnion.1 hx
      exact ⟨P l, hPW l, hC2 l x hx⟩, hcard]
    have h1 : ∑ l, (nc b (C l) (C l) (C l) : ℤ) ≤ 6 * ∑ l, B (c l) := by
      rw [mul_sum]; exact sum_le_sum fun l _ => hCb b l
    have h2 := two_choose m
    unfold oddLoss
    push_cast
    have h3 : 3 * ((∑ i, (c i : ℤ)) * (m * (m - 1) - 2 * J m)) =
        6 * ((∑ i, (c i : ℤ)) * ((m.choose 2 : ℤ) - J m)) := by rw [← h2]; ring
    linarith
  by_cases h6 : 6 ≤ m
  · obtain ⟨L, hL1, hL2, hL3, hL5, hL4⟩ := exists_line_set_mid hW (0 : E) one_pos h6
    obtain ⟨h1, h2⟩ := key L hL1 hL2 hL3 hL4
    refine ⟨_, h1, fun b => ?_, fun _ => ?_⟩
    · have h3 := nc_le_choose b L
      rw [hL1] at h3
      linarith [h2 b]
    · linarith [h2 True]
  · obtain ⟨L, hL1, hL2, hL3, hL4⟩ := exists_line_set hW (0 : E) one_pos hm
    obtain ⟨h1, h2⟩ := key L hL1 hL2 hL3 hL4
    refine ⟨_, h1, fun b => ?_, fun h => absurd h h6⟩
    have h3 := nc_le_choose b L
    rw [hL1] at h3
    linarith [h2 b]

lemma nc_single (b : Prop) (X : Finset E) (o : E) : nc b X {o} {o} = 0 :=
  nc_zero fun _ _ _ hy _ hz _ _ h => absurd ((mem_singleton.1 hy).trans (mem_singleton.1 hz).symm) h

/-- Extremal sets in even dimension. -/
theorem even_build (hp : 0 < p) (hE : Module.finrank ℝ E = 2 * p) (b : Prop) (c : Fin p → ℕ) :
    ∃ S : Finset E, #S = ∑ i, c i + 1 ∧ (nc b S S S : ℤ) ≤ 6 * ∑ i, BB b (c i) := by
  obtain ⟨P, hP⟩ := exists_frame_even hE
  have hA := arr_even hp hE hP (ρ := fun _ => 1) (fun _ => one_pos) fun _ _ _ _ _ _ => Or.inl rfl
  choose C hC1 hC2 _ hC4 using fun l => exists_circle_set (hP.two l) b (0 : E) one_pos (c l)
  have hd := circles_disjoint hA hC2
  have hdL := circles_line_disjoint (L := {0}) hA hC2 (by simp)
  refine ⟨univ.biUnion C ∪ {0}, ?_, ?_⟩
  · rw [card_union_of_disjoint hdL, card_circles hd, card_singleton]
    simp only [hC1]
  · rw [nc_union_self b hdL, hA.nc_circles b hC2 hd, hA.nc_center_eq (fun _ _ => rfl) b hC2 hd,
      nc_single, nc_single]
    push_cast
    rw [mul_sum, mul_sum, add_zero, add_zero, ← sum_add_distrib]
    exact sum_le_sum fun l _ => hC4 l

/-! ### Lower bounds for the loss on a given support -/

lemma support_eq {S : Finset E} {o : E} {P : Fin p → Submodule ℝ E} {W : Submodule ℝ E}
    {ρ : Fin p → ℝ} (hS : ∀ z ∈ S, (∃ l, OnCirc o (P l) (ρ l) z) ∨ z - o ∈ W) :
    S = univ.biUnion (fun l => circ S o (P l) (ρ l)) ∪ lin S o W := by
  ext z
  rw [mem_union, mem_biUnion]
  constructor
  · intro hz
    rcases hS z hz with ⟨l, hl⟩ | h
    · exact Or.inl ⟨l, mem_univ _, mem_filter.2 ⟨hz, hl⟩⟩
    · exact Or.inr (mem_filter.2 ⟨hz, h⟩)
  · rintro (⟨l, _, h⟩ | h)
    · exact (mem_filter.1 h).1
    · exact (mem_filter.1 h).1

lemma circ_on {S : Finset E} {o : E} {P : Fin p → Submodule ℝ E} {ρ : Fin p → ℝ} :
    ∀ l, ∀ x ∈ circ S o (P l) (ρ l), OnCirc o (P l) (ρ l) x := fun _ _ hx => (mem_filter.1 hx).2

lemma lin_on {S : Finset E} {o : E} {W : Submodule ℝ E} : ∀ x ∈ lin S o W, x - o ∈ W :=
  fun _ hx => (mem_filter.1 hx).2

/-- The core and the exceptional points partition the set. -/
lemma card_split {P : Fin p → Submodule ℝ E} {W : Submodule ℝ E} {ρ : Fin p → ℝ}
    (h : Arr P W ρ) (S : Finset E) (o : E) :
    #S = ∑ l, #(circ S o (P l) (ρ l)) + #(lin S o W) + #(junk S o P W ρ) := by
  have h1 := card_filter_add_card_filter_not (s := S)
    (fun x => (∃ l, OnCirc o (P l) (ρ l) x) ∨ x - o ∈ W)
  have h2 : {x ∈ S | (∃ l, OnCirc o (P l) (ρ l) x) ∨ x - o ∈ W} =
      univ.biUnion (fun l => circ S o (P l) (ρ l)) ∪ lin S o W := by
    ext z
    rw [mem_union, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨hz, ⟨l, hl⟩ | h⟩
      · exact Or.inl ⟨l, mem_univ _, mem_filter.2 ⟨hz, hl⟩⟩
      · exact Or.inr (mem_filter.2 ⟨hz, h⟩)
    · rintro (⟨l, _, h⟩ | h)
      · exact ⟨(mem_filter.1 h).1, Or.inl ⟨l, (mem_filter.1 h).2⟩⟩
      · exact ⟨(mem_filter.1 h).1, Or.inr (mem_filter.1 h).2⟩
  rw [h2, card_union_of_disjoint (circles_line_disjoint h circ_on lin_on),
    card_circles (circles_disjoint h circ_on)] at h1
  rw [← h1]; rfl

/-- The loss in odd dimension. -/
theorem odd_loss_ge (hE : Module.finrank ℝ E = 2 * p + 1) {P : Fin p → Submodule ℝ E}
    (hP : IsFrame P) {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 1) (hPW : ∀ l, P l ⟂ W)
    {ρ : ℝ} (hρ : 0 < ρ) (b : Prop) {S : Finset E} {o : E}
    (hS : ∀ z ∈ S, (∃ l, OnCirc o (P l) ρ z) ∨ z - o ∈ W) :
    6 * oddLoss (fun l => #(circ S o (P l) ρ)) #(lin S o W) -
        6 * ((#(lin S o W)).choose 3 : ℤ) + nc b (lin S o W) (lin S o W) (lin S o W) +
        (if o ∈ S then 6 * ∑ l, (#(circ S o (P l) ρ) : ℤ) else 0) ≤ nc b S S S := by
  have hA := arr_odd hE hP hW hPW hρ
  set C := fun l => circ S o (P l) ρ with hCdef
  set L := lin S o W with hLdef
  have hC : ∀ l, ∀ x ∈ C l, OnCirc o (P l) ρ x := fun _ _ hx => (mem_filter.1 hx).2
  have hL : ∀ x ∈ L, x - o ∈ W := lin_on
  have hd := circles_disjoint hA hC
  have hdL := circles_line_disjoint hA hC hL
  have hSeq : S = univ.biUnion C ∪ L := support_eq hS
  have hoL : o ∈ L ↔ o ∈ S := by
    rw [hLdef, lin, mem_filter, sub_self]; exact ⟨fun h => h.1, fun h => ⟨h, W.zero_mem⟩⟩
  have hcard : (#(univ.biUnion C) : ℤ) = ∑ l, (#(C l) : ℤ) := by
    rw [card_circles hd]; push_cast; rfl
  have h1 : (nc b S S S : ℤ) = ∑ l, (nc b (C l) (C l) (C l) : ℤ) +
      3 * nc b L (univ.biUnion C) (univ.biUnion C) + 3 * nc b (univ.biUnion C) L L +
      nc b L L L := by
    have h2 := nc_union_self b hdL
    rw [← hSeq, hA.nc_circles b hC hd] at h2
    exact_mod_cast h2
  have h2 := line_loss hW hρ b (C := univ.biUnion C) (fun x hx => by
    obtain ⟨l, _, hx⟩ := mem_biUnion.1 hx
    exact ⟨P l, hPW l, hC l x hx⟩) hL
  rw [hcard] at h2
  have h3 : 6 * ∑ l, B #(C l) ≤ ∑ l, (nc b (C l) (C l) (C l) : ℤ) := by
    rw [mul_sum]
    exact sum_le_sum fun l _ => (circle_loss (hP.two l) b hρ (hC l)).1
  have h4 : (0 : ℤ) ≤ nc b L (univ.biUnion C) (univ.biUnion C) := Nat.cast_nonneg _
  have h5 := two_choose #L
  have h6 : 3 * ((∑ l, (#(C l) : ℤ)) * (#L * (#L - 1) - 2 * J #L)) =
      6 * ((∑ l, (#(C l) : ℤ)) * (((#L).choose 2 : ℤ) - J #L)) := by rw [← h5]; ring
  rw [h1]
  unfold oddLoss
  by_cases ho : o ∈ S
  · rw [ite_eq_left ho]
    rw [ite_eq_left (hoL.2 ho), mul_add] at h2
    linarith
  · rw [ite_eq_right ho]
    rw [ite_eq_right (mt hoL.1 ho), add_zero] at h2
    linarith

/-- The loss in even dimension with the center present. -/
theorem even_loss_ge (hp : 0 < p) (hE : Module.finrank ℝ E = 2 * p) {P : Fin p → Submodule ℝ E}
    (hP : IsFrame P) {ρ : Fin p → ℝ} (hρ : ∀ l, 0 < ρ l)
    (hr : ∀ l m k, l ≠ m → l ≠ k → m ≠ k → ρ l = ρ m ∨ ρ l = ρ k ∨ ρ m = ρ k)
    (b : Prop) {S : Finset E} {o : E}
    (hS : ∀ z ∈ S, (∃ l, OnCirc o (P l) (ρ l) z) ∨ z - o ∈ (⊥ : Submodule ℝ E))
    (h8 : ∀ l, 8 ≤ #(circ S o (P l) (ρ l))) :
    (o ∈ S → #S = ∑ l, #(circ S o (P l) (ρ l)) + 1 ∧
      6 * ∑ l, BB b #(circ S o (P l) (ρ l)) ≤ nc b S S S ∧
      ((∃ l m, ρ l ≠ ρ m) → 6 * ∑ l, BB b #(circ S o (P l) (ρ l)) < nc b S S S)) ∧
    (o ∉ S → #S = ∑ l, #(circ S o (P l) (ρ l)) ∧
      6 * ∑ l, B #(circ S o (P l) (ρ l)) ≤ nc b S S S) := by
  have hA := arr_even hp hE hP hρ hr
  set C := fun l => circ S o (P l) (ρ l) with hCdef
  have hC : ∀ l, ∀ x ∈ C l, OnCirc o (P l) (ρ l) x := fun _ _ hx => (mem_filter.1 hx).2
  have hd := circles_disjoint hA hC
  have hdL := circles_line_disjoint hA hC (L := lin S o ⊥) lin_on
  have hSeq : S = univ.biUnion C ∪ lin S o ⊥ := support_eq hS
  constructor
  · intro ho
    have hLo : lin S o ⊥ = {o} := by
      ext x
      rw [mem_singleton, lin, mem_filter, Submodule.mem_bot, sub_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ ho, h⟩⟩
    rw [hLo] at hSeq hdL
    have h1 : (nc b S S S : ℤ) = ∑ l, (nc b (C l) (C l) (C l) : ℤ) +
        3 * nc b {o} (univ.biUnion C) (univ.biUnion C) := by
      have h2 := nc_union_self b hdL
      rw [← hSeq, hA.nc_circles b hC hd, nc_single, nc_single] at h2
      rw [h2]; push_cast; ring
    have h2 : 6 * ∑ l, BB b #(C l) ≤ ∑ l, (nc b (C l) (C l) (C l) : ℤ) +
        3 * ((∑ l, nc b {o} (C l) (C l) : ℕ) : ℤ) := by
      push_cast
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun l _ => (circle_loss (hP.two l) b (hρ l) (hC l)).2 (h8 l)
    refine ⟨?_, ?_, ?_⟩
    · nth_rewrite 1 [hSeq]
      rw [card_union_of_disjoint hdL, card_circles hd, card_singleton]
    · have h3 : ((∑ l, nc b {o} (C l) (C l) : ℕ) : ℤ) ≤ _ := Nat.cast_le.2 (nc_center_ge b hd)
      linarith
    · rintro ⟨l, m, hlm⟩
      have h4 := hA.nc_center_gt b hC hd hlm (card_pos.1 (lt_of_lt_of_le (by norm_num) (h8 l)))
        (card_pos.1 (lt_of_lt_of_le (by norm_num) (h8 m)))
      have h3 : ((∑ l, nc b {o} (C l) (C l) : ℕ) : ℤ) < _ := Nat.cast_lt.2 h4
      linarith
  · intro ho
    have hLo : lin S o ⊥ = ∅ := by
      rw [lin, filter_eq_empty_iff]
      intro x hx h
      rw [Submodule.mem_bot, sub_eq_zero] at h
      exact ho (h ▸ hx)
    rw [hLo, union_empty] at hSeq
    refine ⟨?_, ?_⟩
    · nth_rewrite 1 [hSeq]; rw [card_circles hd]
    · have h1 := hA.nc_circles b hC hd
      rw [← hSeq] at h1
      rw [h1]; push_cast; rw [mul_sum]
      exact sum_le_sum fun l _ => (circle_loss (hP.two l) b (hρ l) (hC l)).1

end ErdosPurdyIsoscelesTriangles
