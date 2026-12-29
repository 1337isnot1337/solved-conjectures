import Conjectures.FoxWigdersonRemovalThresholds.Doubling
import Conjectures.FoxWigdersonRemovalThresholds.HajnalGraph
import Conjectures.FoxWigdersonRemovalThresholds.FiveCycle

/-!
# The second base graph

Lemma 6 of the text: a graph with polynomial removal threshold `1/5`, chromatic threshold `1/3` and
linear removal threshold `1/2`. It consists of two disjoint copies of a graph `pathStars`: a path
with thirty vertices, and two new vertices for every triple of path vertices whose residues modulo
five are the two neighbours of one residue.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

/-- The entries of `A` have residues `c + 1` or `c - 1` modulo five. -/
def IsTriple (c : Fin 5) (A : Fin 3 → Fin 30) : Prop :=
  ∀ k, (A k).1 % 5 = (c.1 + 1) % 5 ∨ (A k).1 % 5 = (c.1 + 4) % 5

/-- The adjacency of `pathStars`. -/
def pathStarsAdj : Fin 30 ⊕ Fin 5 × (Fin 3 → Fin 30) × Bool →
    Fin 30 ⊕ Fin 5 × (Fin 3 → Fin 30) × Bool → Prop
  | .inl i, .inl j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .inl i, .inr s => IsTriple s.1 s.2.1 ∧ ∃ k, s.2.1 k = i
  | .inr s, .inl i => IsTriple s.1 s.2.1 ∧ ∃ k, s.2.1 k = i
  | .inr _, .inr _ => False

/-- The graph `H_0`: a path with thirty vertices, and for each residue `c` and each ordered
triple, with repetitions allowed, in the classes of `c - 1` and `c + 1` two new vertices adjacent to exactly the vertices of this triple. The
indices that are not such triples are isolated vertices. -/
def pathStars : SimpleGraph (Fin 30 ⊕ Fin 5 × (Fin 3 → Fin 30) × Bool) where
  Adj := pathStarsAdj
  symm := ⟨by
    rintro (i | s) (j | s') h
    · exact Or.symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (i | s) h
    · simp only [pathStarsAdj] at h
      omega
    · exact h⟩

theorem pathStars_hom_five : Nonempty (pathStars →g cycleGraph 5) := by
  refine ⟨⟨Sum.elim (fun i => ⟨i.1 % 5, by omega⟩) fun s => s.1, fun {u v} h => ?_⟩⟩
  rw [cycleGraph_adj]
  rcases u with i | ⟨c, A, b⟩ <;> rcases v with j | ⟨c', A', b'⟩
  · simp only [pathStars, pathStarsAdj] at h
    simp only [Sum.elim_inl, Fin.ext_iff, Fin.sub_def, Fin.val_one]
    omega
  · obtain ⟨h, k, rfl⟩ := h
    have := h k
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.sub_def, Fin.val_one]
    dsimp only at this
    omega
  · obtain ⟨h, k, rfl⟩ := h
    have := h k
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.sub_def, Fin.val_one]
    dsimp only at this
    omega
  · exact h.elim

/-- The new vertex adjacent to `v_0` and `v_3`. -/
def fiveApex : Fin 5 × (Fin 3 → Fin 30) × Bool := (4, ![0, 3, 3], false)

theorem isTriple_fiveApex : IsTriple fiveApex.1 fiveApex.2.1 := by
  intro k
  fin_cases k <;> simp [fiveApex]

theorem five_hom_pathStars : Nonempty (cycleGraph 5 →g pathStars) := by
  refine ⟨⟨![.inl 0, .inl 1, .inl 2, .inl 3, .inr fiveApex], fun {u v} h => ?_⟩⟩
  have h0 : pathStars.Adj (.inl 0) (.inr fiveApex) := ⟨isTriple_fiveApex, 0, rfl⟩
  have h3 : pathStars.Adj (.inl 3) (.inr fiveApex) := ⟨isTriple_fiveApex, 1, rfl⟩
  have e1 : pathStars.Adj (.inl 0) (.inl 1) := Or.inl rfl
  have e2 : pathStars.Adj (.inl 1) (.inl 2) := Or.inl rfl
  have e3 : pathStars.Adj (.inl 2) (.inl 3) := Or.inl rfl
  rw [cycleGraph_adj] at h
  fin_cases u <;> fin_cases v <;>
    first
      | exact absurd h (by decide)
      | exact h0
      | exact h3
      | exact e1
      | exact e2
      | exact e3
      | exact e1.symm
      | exact e2.symm
      | exact e3.symm

/-- The colouring of the path by parity, with a third colour for the new vertices. -/
def pathStarsColoring : pathStars.Coloring (Fin 3) :=
  Coloring.mk (Sum.elim (fun i => if i.1 % 2 = 0 then 0 else 1) fun _ => 2) fun {u v} h => by
    rcases u with i | s <;> rcases v with j | s'
    · simp only [pathStars, pathStarsAdj] at h
      simp only [Sum.elim_inl]
      split_ifs <;> omega
    · simp only [Sum.elim_inl, Sum.elim_inr]
      split_ifs <;> decide
    · simp only [Sum.elim_inl, Sum.elim_inr]
      split_ifs <;> decide
    · exact h.elim

theorem chromaticNumber_of_five_hom {W : Type*} {H : SimpleGraph W}
    (h : Nonempty (cycleGraph 5 →g H)) (hc : H.Colorable 3) : H.chromaticNumber = 3 := by
  refine le_antisymm hc.chromaticNumber_le (le_chromaticNumber_iff_colorable.2 fun n hn => ?_)
  by_contra! hlt
  have h2 : (cycleGraph 5).Colorable 2 := (hn.mono (by omega)).of_hom h.some
  have := h2.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd 5 (by norm_num) (by decide)] at this
  exact absurd this (by norm_num)

theorem chromaticNumber_pathStars : pathStars.chromaticNumber = 3 :=
  chromaticNumber_of_five_hom five_hom_pathStars pathStarsColoring.colorable

theorem pathStars_hasForest : DecompositionHasForest 3 pathStars := by
  refine ⟨pathStarsColoring, 0, 1, by decide, ?_⟩
  have hl : ∀ v : {v | pathStarsColoring v = 0 ∨ pathStarsColoring v = 1}, ∃ i, v.1 = .inl i := by
    rintro ⟨v, hv⟩
    rcases v with i | s
    · exact ⟨i, rfl⟩
    · exact absurd hv (by change ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1); decide)
  choose f hf using hl
  refine (isAcyclic_pathGraph 30).comap ⟨f, fun {u v} h => ?_⟩ fun u v h => ?_
  · have h : pathStars.Adj u.1 v.1 := h
    rw [hf, hf] at h
    rwa [pathGraph_adj]
  · exact Subtype.ext (by rw [hf, hf, show f u = f v from h])

/-- Steps (ii)-(iv) of the text: if two members of the classes of `c - 1` and `c + 1` are equal as
soon as some member of these classes fails `P`, and `P` holds for one end of every edge of the path,
then `P` holds everywhere. -/
theorem forall_of_classes (P : Fin 30 → Prop)
    (key : ∀ c : Fin 5, ∀ z a b : Fin 30, (z.1 % 5 = (c.1 + 1) % 5 ∨ z.1 % 5 = (c.1 + 4) % 5) →
      (a.1 % 5 = (c.1 + 1) % 5 ∨ a.1 % 5 = (c.1 + 4) % 5) →
      (b.1 % 5 = (c.1 + 1) % 5 ∨ b.1 % 5 = (c.1 + 4) % 5) → ¬ P z → P a → P b → a = b)
    (hedge : ∀ i : ℕ, ∀ hi : i + 1 < 30, ¬ P ⟨i, by omega⟩ → P ⟨i + 1, hi⟩) : ∀ z, P z := by
  by_contra! hz
  obtain ⟨z, hz⟩ := hz
  have step : ∀ d : ℕ, (∃ z : Fin 30, z.1 % 5 = d % 5 ∧ ¬ P z) →
      ∃ z : Fin 30, z.1 % 5 = (d + 2) % 5 ∧ ¬ P z := by
    rintro d ⟨z, h1, h2⟩
    by_contra! h
    have := key ⟨(d + 1) % 5, by omega⟩ z ⟨(d + 2) % 5, by omega⟩ ⟨(d + 2) % 5 + 5, by omega⟩
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) h2
      (h _ (by dsimp only; omega)) (h _ (by dsimp only; omega))
    simp at this
  have hbad : ∀ k : ℕ, ∃ y : Fin 30, y.1 % 5 = (z.1 + 2 * k) % 5 ∧ ¬ P y := by
    intro k
    induction k with
    | zero => exact ⟨z, rfl, hz⟩
    | succ k ih =>
      obtain ⟨y, h1, h2⟩ := step _ ih
      exact ⟨y, by rw [h1]; congr 1, h2⟩
  have hone : ∀ d : ℕ, ∀ a b : Fin 30, a.1 % 5 = d % 5 → b.1 % 5 = d % 5 → P a →
      P b → a = b := by
    intro d a b h1 h2 h3 h4
    obtain ⟨y, h5, h6⟩ := hbad (3 * (d + 4 * z.1))
    exact key ⟨(d + 1) % 5, by omega⟩ y a b (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) h6 h3 h4
  have a := hone 0
  have b := hone 1
  have e0 : ¬ P 0 → P 1 := hedge 0 (by norm_num)
  have e1 : ¬ P 5 → P 6 := hedge 5 (by norm_num)
  have e2 : ¬ P 10 → P 11 := hedge 10 (by norm_num)
  by_cases p0 : P 0
  · by_cases p5 : P 5
    · exact absurd (a 0 5 rfl rfl p0 p5) (by decide)
    · by_cases p10 : P 10
      · exact absurd (a 0 10 rfl rfl p0 p10) (by decide)
      · exact absurd (b 6 11 rfl rfl (e1 p5) (e2 p10)) (by decide)
  · by_cases p5 : P 5
    · by_cases p10 : P 10
      · exact absurd (a 5 10 rfl rfl p5 p10) (by decide)
      · exact absurd (b 1 11 rfl rfl (e0 p0) (e2 p10)) (by decide)
    · exact absurd (b 1 6 rfl rfl (e0 p0) (e1 p5)) (by decide)

/-- The combinatorial steps (i)-(v) of the text. -/
theorem pathStars_not_split : ¬ HasSparseSplit pathStars 3 := by
  rintro ⟨F, hI, hC4, hodd⟩
  have key : ∀ c : Fin 5, ∀ z a b : Fin 30, IsTriple c ![a, b, z] → .inl z ∉ F → .inl a ∈ F →
      .inl b ∈ F → a = b := by
    intro c z a b hT hz ha hb
    by_contra hne
    have hs : ∀ d, .inr (c, ![a, b, z], d) ∈ F := fun d => by
      by_contra hd
      have h : pathStars.Adj (.inl z) (.inr (c, ![a, b, z], d)) := ⟨hT, 2, rfl⟩
      exact hI hz hd h.ne h
    have := hC4 (.inl a) ha (.inl b) hb _ (hs true) _ (hs false) (by simpa using hne)
      ⟨hT, 0, rfl⟩ ⟨hT, 1, rfl⟩ ⟨hT, 0, rfl⟩ ⟨hT, 1, rfl⟩
    simp at this
  have key' : ∀ c : Fin 5, ∀ z a b : Fin 30, (z.1 % 5 = (c.1 + 1) % 5 ∨ z.1 % 5 = (c.1 + 4) % 5) →
      (a.1 % 5 = (c.1 + 1) % 5 ∨ a.1 % 5 = (c.1 + 4) % 5) →
      (b.1 % 5 = (c.1 + 1) % 5 ∨ b.1 % 5 = (c.1 + 4) % 5) → .inl z ∉ F → .inl a ∈ F →
      .inl b ∈ F → a = b := fun c z a b h1 h2 h3 => key c z a b (by
    intro k
    fin_cases k
    exacts [h2, h3, h1])
  have hall : ∀ z : Fin 30, .inl z ∈ F := by
    refine forall_of_classes (fun z => .inl z ∈ F) key' fun i hi h1 => ?_
    by_contra h2
    have h : pathStars.Adj (.inl ⟨i, by omega⟩) (.inl ⟨i + 1, hi⟩) := Or.inl rfl
    exact hI h1 h2 h.ne h
  have h0 : pathStars.Adj (.inr fiveApex) (.inl 0) := ⟨isTriple_fiveApex, 0, rfl⟩
  have h3 : pathStars.Adj (.inr fiveApex) (.inl 3) := ⟨isTriple_fiveApex, 1, rfl⟩
  have e1 : pathStars.Adj (.inl 0) (.inl 1) := Or.inl rfl
  have e2 : pathStars.Adj (.inl 1) (.inl 2) := Or.inl rfl
  have e3 : pathStars.Adj (.inl 2) (.inl 3) := Or.inl rfl
  have := hodd _ _ _ (.cons e1 (.cons e2 (.cons e3 .nil))) h0 h3 (by
    intro z hz
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact hall _) ⟨1, rfl⟩
  exact lt_irrefl 3 this

/-- **Lemma 6.** The graph consisting of two disjoint copies of `pathStars` has chromatic number
three, polynomial removal threshold `1/5`, chromatic threshold `1/3` and linear removal threshold
`1/2`. -/
theorem lemma_6 : (pathStars ⊕g pathStars).chromaticNumber = 3 ∧
    PolynomialRemovalThresholdsDense.polyRemovalThreshold (pathStars ⊕g pathStars) = 1 / 5 ∧
      chromaticThreshold (pathStars ⊕g pathStars) = 1 / 3 ∧
        linRemovalThreshold (pathStars ⊕g pathStars) = 1 / 2 := by
  refine ⟨chromaticNumber_double chromaticNumber_pathStars, polyRemovalThreshold_eq_fifth ?_ ?_, ?_,
    linRemovalThreshold_double chromaticNumber_pathStars⟩
  · exact five_hom_pathStars.map fun f => Embedding.sumInl.toHom.comp f
  · obtain ⟨g⟩ := pathStars_hom_five
    refine ⟨⟨Sum.elim g g, fun {u v} h => ?_⟩⟩
    rcases u with u | u <;> rcases v with v | v <;> simp only [sum_adj] at h
    · exact g.map_adj h
    · exact g.map_adj h
  · rw [chromaticThreshold_double]
    refine le_antisymm ?_ (third_le_chromaticThreshold pathStars_not_split)
    refine (chromaticThreshold_le_of_hasForest 0 pathStars_hasForest).trans (by norm_num)

end FoxWigdersonRemovalThresholds
