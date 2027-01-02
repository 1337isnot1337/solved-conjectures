import Conjectures.ChromaticTuranSecondLayer.Shape
import Conjectures.ChromaticTuranSecondLayer.Reduce

/-!
# The cell description of a saturated graph with a sharp frame

The cells are the exceptional vertices, the regular vertices without a twin in the frame, and the
members of the frame, each of which stands for its twins.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {r k : ℕ} {G : SimpleGraph V}

namespace Frame

variable (F : Frame r G)

/-- The chosen representatives of the cells. -/
noncomputable def cellSet : Finset V := F.exc ∪ F.sing ∪ univ.image F.c

/-- The cells. -/
abbrev CellV := {v // v ∈ F.cellSet}

/-- The graph on the cells. -/
def cellBase : SimpleGraph F.CellV := G.comap Subtype.val

lemma c_cell (i : Fin r) : F.c i ∈ F.cellSet :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

/-- The cell of the clique member `i`. -/
noncomputable def cellOrd (i : Fin r) : F.CellV := ⟨F.c i, F.c_cell i⟩

/-- The cell of a vertex. -/
noncomputable def toCell (v : V) : F.CellV :=
  if h : v ∈ F.exc ∪ F.sing then ⟨v, mem_union_left _ h⟩ else F.cellOrd (F.root v)

lemma toCell_of_mem {v : V} (h : v ∈ F.exc ∪ F.sing) : (F.toCell v).1 = v := by simp [toCell, h]

lemma toCell_of_notMem {v : V} (h : v ∉ F.exc ∪ F.sing) : F.toCell v = F.cellOrd (F.root v) := by
  simp [toCell, h]

lemma twin_toCell (v : V) : Twin G v (F.toCell v).1 := by
  by_cases h : v ∈ F.exc ∪ F.sing
  · rw [F.toCell_of_mem h]; exact Twin.refl G v
  · rw [F.toCell_of_notMem h]
    rw [mem_union, not_or, F.mem_sing] at h
    by_contra h1; exact h.2 ⟨h.1, h1⟩

lemma adj_toCell (u v : V) : G.Adj u v ↔ F.cellBase.Adj (F.toCell u) (F.toCell v) := by
  change G.Adj u v ↔ G.Adj (F.toCell u).1 (F.toCell v).1
  rw [F.twin_toCell u v, G.adj_comm, F.twin_toCell v _, G.adj_comm]

lemma c_notMem_sing (i : Fin r) : F.c i ∉ F.sing := by
  rw [F.mem_sing, F.root_c]; exact fun h => h.2 (Twin.refl G _)

lemma toCell_self (a : F.CellV) : F.toCell a.1 = a := by
  by_cases h : a.1 ∈ F.exc ∪ F.sing
  · exact Subtype.ext (F.toCell_of_mem h)
  · rw [F.toCell_of_notMem h]
    rcases mem_union.1 a.2 with h1 | h1
    · exact absurd h1 h
    · obtain ⟨i, -, h2⟩ := mem_image.1 h1
      refine Subtype.ext ?_
      change F.c (F.root a.1) = a.1
      rw [← h2, F.root_c]

lemma toCell_exc (v : V) : (F.toCell v).1 ∈ F.exc ↔ v ∈ F.exc := by
  by_cases h : v ∈ F.exc ∪ F.sing
  · rw [F.toCell_of_mem h]
  · rw [F.toCell_of_notMem h]
    exact iff_of_false (F.c_notMem _) fun h1 => h (mem_union_left _ h1)

/-- The multiplicity of a cell. -/
noncomputable def cellMult (a : F.CellV) : ℕ := #(univ.filter fun v => F.toCell v = a)

lemma cellMult_pos (a : F.CellV) : 0 < F.cellMult a :=
  card_pos.2 ⟨a.1, mem_filter.2 ⟨mem_univ _, F.toCell_self a⟩⟩

lemma sum_cell (f : F.CellV → ℝ) : ∑ v, f (F.toCell v) = ∑ a, F.cellMult a * f a := by
  rw [← sum_fiberwise (s := univ) (g := F.toCell)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul, cellMult]

theorem nonempty_iso_cells : Nonempty (G ≃g blow F.cellBase F.cellMult) :=
  nonempty_iso_blow G F.toCell F.adj_toCell fun _ => by unfold cellMult; congr!

lemma nonadj_cells (f : F.CellV → ℝ) :
    nonadj F.cellBase (fun a => F.cellMult a * f a) = nonadj G fun v => f (F.toCell v) := by
  rw [nonadj, nonadj]
  have h1 : ∀ u, (∑ v, if G.Adj u v then (0 : ℝ) else f (F.toCell u) * f (F.toCell v))
      = f (F.toCell u) * ∑ b, F.cellMult b * (nb F.cellBase (F.toCell u) b * f b) := by
    intro u
    rw [← F.sum_cell fun b => nb F.cellBase (F.toCell u) b * f b, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    unfold nb
    by_cases h : G.Adj u v
    · rw [ite_eq_left h, ite_eq_left ((F.adj_toCell u v).1 h)]; ring
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((F.adj_toCell u v).2 h')]; ring
  rw [sum_congr rfl fun u _ => h1 u,
    F.sum_cell fun a => f a * ∑ b, F.cellMult b * (nb F.cellBase a b * f b)]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold nb; split_ifs <;> ring

/-- The size of a part. -/
noncomputable abbrev psize (i : Fin r) : ℕ := size (fun x : F.Reg => F.root x) i

lemma psize_eq (i : Fin r) : F.psize i = #(F.part i) := by
  unfold psize size
  refine card_bij (fun x _ => x.1) (fun x hx => F.mem_part.2 ⟨x.2, by simpa using hx⟩)
    (fun _ _ _ _ h => Subtype.ext h) fun v hv => ?_
  obtain ⟨h1, h2⟩ := F.mem_part.1 hv
  exact ⟨⟨v, h1⟩, by simpa using h2, rfl⟩

lemma card_cellV : Fintype.card F.CellV ≤ #F.exc + #F.sing + r := by
  rw [Fintype.card_coe]
  refine (card_union_le _ _).trans (add_le_add (card_union_le _ _) (card_image_le.trans ?_))
  simp

/-- The corrected multiplicities are bounded. -/
lemma corr_cell (p : ℕ) {K : ℝ} (hK : ∀ i, |(#(F.part i) : ℝ) - p| ≤ K) (hr : 0 < r) (a : F.CellV) :
    |corr F.cellOrd F.cellMult p a| ≤ K + #F.sing + 1 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ⟨0, hr⟩)
  have hinj : ∀ i j, F.cellOrd i = F.cellOrd j → i = j := fun i j h =>
    F.frame.injective (congrArg Subtype.val h)
  by_cases h : a.1 ∈ F.exc ∪ F.sing
  · have h1 : F.cellMult a = 1 := by
      refine card_eq_one.2 ⟨a.1, ?_⟩
      ext v
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, rfl⟩
        by_cases h2 : v ∈ F.exc ∪ F.sing
        · rw [F.toCell_of_mem h2]
        · rw [F.toCell_of_notMem h2] at h
          rcases mem_union.1 h with h3 | h3
          · exact absurd h3 (F.c_notMem _)
          · exact absurd h3 (F.c_notMem_sing _)
      · rintro rfl; exact ⟨mem_univ _, F.toCell_self a⟩
    have h2 : ∀ i, F.cellOrd i ≠ a := by
      rintro i rfl
      rcases mem_union.1 h with h3 | h3
      · exact absurd h3 (F.c_notMem _)
      · exact absurd h3 (F.c_notMem_sing _)
    have h3 : (0 : ℝ) ≤ #F.sing := Nat.cast_nonneg _
    simp only [corr, h1, h2, ite_false, sum_const_zero, mul_zero, sub_zero]
    rw [Nat.cast_one, abs_one]; linarith
  · obtain ⟨i, hi⟩ : ∃ i, F.cellOrd i = a := ⟨F.root a.1, by rw [← F.toCell_of_notMem h, F.toCell_self]⟩
    subst hi
    have h1 : corr F.cellOrd F.cellMult p (F.cellOrd i) = F.cellMult (F.cellOrd i) - p := by
      have h2 : ∀ j, F.cellOrd j = F.cellOrd i ↔ j = i := fun j => ⟨hinj _ _, fun h => h ▸ rfl⟩
      simp [corr, h2]
    have h2 : univ.filter (fun v => F.toCell v = F.cellOrd i) = F.part i \ F.sing := by
      ext v
      rw [mem_filter, mem_sdiff, F.mem_part]
      constructor
      · rintro ⟨-, hv⟩
        by_cases h2 : v ∈ F.exc ∪ F.sing
        · have h3 := congrArg Subtype.val hv
          rw [F.toCell_of_mem h2] at h3
          change v = F.c i at h3
          subst h3
          rcases mem_union.1 h2 with h3 | h3
          · exact absurd h3 (F.c_notMem _)
          · exact absurd h3 (F.c_notMem_sing _)
        · rw [F.toCell_of_notMem h2] at hv
          rw [mem_union, not_or] at h2
          exact ⟨⟨h2.1, hinj _ _ hv⟩, h2.2⟩
      · rintro ⟨⟨h3, rfl⟩, h4⟩
        exact ⟨mem_univ _, F.toCell_of_notMem (by rw [mem_union, not_or]; exact ⟨h3, h4⟩)⟩
    have h3 : #(F.part i) ≤ F.cellMult (F.cellOrd i) + #F.sing := by
      rw [cellMult, h2]
      have := le_card_sdiff F.sing (F.part i)
      omega
    have h4 : F.cellMult (F.cellOrd i) ≤ #(F.part i) := by
      rw [cellMult, h2]; exact card_le_card sdiff_subset
    have h5 : (#(F.part i) : ℝ) ≤ F.cellMult (F.cellOrd i) + #F.sing := by exact_mod_cast h3
    have h6 : (F.cellMult (F.cellOrd i) : ℝ) ≤ #(F.part i) := by exact_mod_cast h4
    have h7 := abs_le.1 (hK i)
    rw [h1, abs_le]
    constructor <;> linarith

variable {F}

/-- **The cell description of a saturated sharp graph.** -/
theorem cell_shape (hF : F.Sharp k) (hc : G.CliqueFree (r + 1))
    (hχ : ((r + k : ℕ) : ℕ∞) ≤ G.chromaticNumber) (hs : Saturated r G) :
    ∃ J : ℤ, (J : ℝ) = gain F.pairs (fun x : F.Reg => F.root x) (fun x => F.missed x) ∧
      Shape F.cellBase F.cellOrd F.cellMult (univ.filter fun a => a.1 ∈ F.exc) k F.psize
        (fun i => #(inc F.pairs i))
        (miss2 F.pairs (fun x : F.Reg => F.root x) fun x => F.missed x) J := by
  have hval : ∀ (b β : ℝ) (v : V), val (univ.filter fun a : F.CellV => a.1 ∈ F.exc) b β (F.toCell v)
      = if v ∈ F.exc then β else b := fun b β v => by
    simp only [val, mem_filter, mem_univ, true_and, F.toCell_exc]
  have hpart : ∀ i, (∑ v, if G.Adj (F.c i) v then (0 : ℝ) else if v ∈ F.exc then 0 else 1) = F.psize i := by
    intro i
    rw [F.psize_eq, Frame.part, ← sum_boole]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ F.exc
    · simp [hv]
    · have h1 := F.adj_c hv i
      rw [G.adj_comm] at h1
      by_cases h2 : F.root v = i
      · simp [hv, h1, h2]
      · simp [hv, h1, h2, Ne.symm h2]
  have hdeg : ∀ i, (∑ v, if G.Adj (F.c i) v then (0 : ℝ) else if v ∈ F.exc then 1 else 0)
      = #(inc F.pairs i) := by
    intro i
    have h1 : ∀ v, (if G.Adj (F.c i) v then (0 : ℝ) else if v ∈ F.exc then 1 else 0)
        = if v ∈ F.exc ∧ i ∈ F.pr v then 1 else 0 := by
      intro v
      by_cases hv : v ∈ F.exc
      · have h2 := adj_rep hF hv i
        rw [G.adj_comm] at h2
        by_cases h3 : i ∈ F.pr v <;> simp [hv, h2, h3]
      · simp [hv]
    rw [sum_congr rfl fun v _ => h1 v, sum_boole]
    congr 1
    refine card_bij (fun v _ => F.pr v) (fun v hv => ?_) (fun u hu v hv h => ?_) fun e he => ?_
    · obtain ⟨h2, h3⟩ := (mem_filter.1 hv).2
      exact mem_inc.2 ⟨(mem_edgeSet hF _).2 ⟨v, h2, rfl⟩, h3⟩
    · exact pr_injOn hF hc hχ (mem_filter.1 hu).2.1 (mem_filter.1 hv).2.1 h
    · obtain ⟨h2, h3⟩ := mem_inc.1 he
      obtain ⟨v, hv, rfl⟩ := (mem_edgeSet hF _).1 h2
      exact ⟨v, mem_filter.2 ⟨mem_univ _, hv, h3⟩, rfl⟩
  refine ⟨∑ x : F.Reg, ((#(inc F.pairs (F.root x)) : ℤ) - #(F.missed x)), ?_,
    fun a => ?_, fun i j => ?_, fun b β => ?_, fun i b β => ?_, fun b β => ?_⟩
  · rw [gain]; push_cast; rfl
  · have h1 : ∀ i, nb F.cellBase a (F.cellOrd i) = if G.Adj a.1 (F.c i) then 0 else 1 := fun _ => rfl
    simp only [h1, mem_filter, mem_univ, true_and]
    by_cases ha : a.1 ∈ F.exc
    · rw [ite_eq_left ha]
      have h2 := hF.two _ ha
      have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
        fun i => G.Adj a.1 (F.c i)
      rw [card_univ, Fintype.card_fin] at h3
      unfold kdeg at h2
      have h4 : #(univ.filter fun i => ¬ G.Adj a.1 (F.c i)) = 2 := by omega
      have h5 : (∑ i, if G.Adj a.1 (F.c i) then (0 : ℝ) else 1)
          = #(univ.filter fun i => ¬ G.Adj a.1 (F.c i)) := by
        rw [← sum_boole]; exact sum_congr rfl fun i _ => by split_ifs <;> simp_all
      rw [h5, h4]; norm_num
    · rw [ite_eq_right ha]
      simp only [F.adj_c ha]
      simp
  · have h1 : nb F.cellBase (F.cellOrd i) (F.cellOrd j) = if G.Adj (F.c i) (F.c j) then 0 else 1 := rfl
    rw [h1, F.adj_c (F.c_notMem i), F.root_c]
    by_cases h : i = j <;> simp [h, eq_comm]
  · rw [F.nonadj_cells]
    simp only [hval]
    obtain ⟨φ, hφ⟩ := exists_iso hF hc hχ hs
    have h1 := nonadj_rule (root := fun x : F.Reg => F.root x) (S := fun x => F.missed x)
      (pairs_acyclic hF hc hχ) (fun x => missed_sub hF hc hχ x) b β
    have h2 := nonadj_iso φ (Sum.elim (fun _ => b) fun _ => β)
    have h3 : (fun v => (Sum.elim (fun _ => b) fun _ => β : F.Reg ⊕ F.pairs.edgeSet → ℝ) (φ v))
        = fun v => if v ∈ F.exc then β else b := by
      funext v
      rw [hφ]
      by_cases hv : v ∈ F.exc
      · rw [toRule_exc hF hv]; simp [hv]
      · rw [toRule_reg hF hv]; simp [hv]
    rw [h3] at h2
    rw [h2, h1, card_pairs hF hc hχ, gain]
    push_cast; ring
  · have h1 : ∀ v, nb F.cellBase (F.cellOrd i) (F.toCell v) = if G.Adj (F.c i) v then 0 else 1 := by
      intro v
      have h2 := F.adj_toCell (F.c i) v
      have h3 : F.toCell (F.c i) = F.cellOrd i := F.toCell_self (F.cellOrd i)
      rw [h3] at h2
      simp only [nb, h2]
    rw [sum_congr rfl fun a _ => show nb F.cellBase (F.cellOrd i) a * (F.cellMult a * val _ b β a)
      = F.cellMult a * (nb F.cellBase (F.cellOrd i) a * val _ b β a) by ring,
      ← F.sum_cell fun a => nb F.cellBase (F.cellOrd i) a * val _ b β a]
    simp only [h1, hval]
    rw [← hpart, ← hdeg, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp
  · rw [← F.sum_cell]
    simp only [hval]
    have h1 : ∑ i, (F.psize i : ℝ) = #(univ.filter fun v => v ∉ F.exc) := by
      rw [← Nat.cast_sum]
      have h2 : ∑ i, F.psize i = Fintype.card F.Reg := sum_size _
      rw [h2, Fintype.card_subtype]
    have h2 : (k : ℝ) = #(univ.filter fun v => v ∈ F.exc) := by
      rw [← hF.card_exc]; simp
    rw [h1, h2, ← sum_boole, ← sum_boole, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp_all

end Frame

end ChromaticTuranSecondLayer
