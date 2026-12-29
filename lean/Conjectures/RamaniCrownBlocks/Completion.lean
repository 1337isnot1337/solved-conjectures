import Conjectures.RamaniCrownBlocks.Basic
import Mathlib.Combinatorics.Configuration

/-!
# Restoring missing lines, and projective planes from complete blocks

If a block has the parameters of a plane of order `q` and `x` has degree `q`, then `x` together
with the points that share no edge with `x` forms a new line `lineAt G x`. A block in which every
point is full is the family of lines of a projective plane.
-/

open Finset

namespace RamaniCrownBlocks

variable {V : Type*} [DecidableEq V] {G : Finset (Finset V)} {q : ℕ}

/-- The point `x` together with all points of `G` that share no edge with it. -/
def lineAt (G : Finset (Finset V)) (x : V) : Finset V :=
  {z ∈ points G | z = x ∨ codeg G x z = 0}

lemma mem_lineAt {x z : V} : z ∈ lineAt G x ↔ z ∈ points G ∧ (z = x ∨ codeg G x z = 0) := by
  simp [lineAt]

lemma self_mem_lineAt {x : V} (hx : x ∈ points G) : x ∈ lineAt G x := mem_lineAt.2 ⟨hx, .inl rfl⟩

/-- Members of a set `S` missing `x` that share no edge with `x`. -/
lemma IsBlock.card_unjoined {r : ℕ} (hG : IsBlock r G) {x : V} {S : Finset V} (hx : x ∉ S) :
    #{z ∈ S | codeg G x z = 0} + ∑ z ∈ S, codeg G x z = #S := by
  rw [card_filter, ← sum_add_distrib, card_eq_sum_ones]
  refine sum_congr rfl fun z hz => ?_
  have := hG.codeg_le_one (x := x) (z := z) (by rintro rfl; exact hx hz)
  split_ifs <;> omega

lemma IsBlock.card_lineAt (hG : IsBlock (q + 1) G) (hN : #(points G) = q ^ 2 + q + 1) {x : V}
    (hx : x ∈ points G) (hd : deg G x = q) : #(lineAt G x) = q + 1 := by
  have h1 := hG.card_unjoined (notMem_erase x (points G))
  have h2 : ∑ z ∈ points G, codeg G x z = q * (q + 1) := by
    rw [sum_codeg, ← hd, ← smul_eq_mul, deg, ← sum_const]
    exact sum_congr rfl fun F hF => by
      rw [inter_eq_left.2 (subset_points (mem_filter.1 hF).1), hG.card_edge F (mem_filter.1 hF).1,
        ← hd, deg]
  rw [← add_sum_erase _ _ hx, codeg_self, hd] at h2
  rw [card_erase_of_mem hx, hN] at h1
  have h3 : lineAt G x = insert x {z ∈ (points G).erase x | codeg G x z = 0} := by
    ext z
    simp only [mem_lineAt, mem_insert, mem_filter, mem_erase]
    by_cases hz : z = x
    · simp [hz, hx]
    · simp [hz]
  rw [h3, card_insert_of_notMem (by simp)]
  have h4 : q * (q + 1) = q ^ 2 + q := by ring
  omega

/-- Every edge meets the restored line exactly once. -/
lemma IsBlock.inter_lineAt (hG : IsBlock (q + 1) G) {x : V} (hd : deg G x = q) {F : Finset V}
    (hF : F ∈ G) : #(F ∩ lineAt G x) = 1 := by
  by_cases hx : x ∈ F
  · rw [card_eq_one]
    refine ⟨x, ?_⟩
    ext z
    simp only [mem_inter, mem_lineAt, mem_singleton]
    constructor
    · rintro ⟨hz, -, h | h⟩
      · exact h
      · exact absurd h (codeg_pos.2 ⟨F, hF, hx, hz⟩).ne'
    · rintro rfl
      exact ⟨hx, subset_points hF hx, .inl rfl⟩
  · have h1 := hG.card_unjoined hx
    rw [hG.sum_codeg_edge hF hx, hd, hG.card_edge F hF] at h1
    have h3 : F ∩ lineAt G x = {z ∈ F | codeg G x z = 0} := by
      ext z
      simp only [mem_inter, mem_lineAt, mem_filter]
      exact ⟨fun ⟨hz, _, h⟩ => ⟨hz, h.resolve_left (by rintro rfl; exact hx hz)⟩,
        fun ⟨hz, h⟩ => ⟨hz, subset_points hF hz, .inr h⟩⟩
    rw [h3]; omega

/-- Adding a set that meets every edge once keeps a block a block. -/
lemma IsBlock.insert {r : ℕ} (hG : IsBlock r G) {L : Finset V} (hL : #L = r)
    (hi : ∀ F ∈ G, #(F ∩ L) = 1) : IsBlock r (insert L G) := by
  refine ⟨insert_nonempty _ _, fun F hF => ?_, fun E hE F hF hne => ?_⟩
  · rcases mem_insert.1 hF with rfl | hF
    exacts [hL, hG.card_edge F hF]
  · rcases mem_insert.1 hE with rfl | hE <;> rcases mem_insert.1 hF with rfl | hF
    · exact absurd rfl hne
    · rw [inter_comm]; exact hi F ‹_›
    · exact hi E ‹_›
    · exact hG.card_inter E ‹_› F ‹_› hne

/-- A block of `q² + q + 1` edges that is not a star has only full points. -/
lemma IsBlock.full_of_card (hG : IsBlock (q + 1) G) (hs : ∀ x, ∃ F ∈ G, x ∉ F)
    (hm : #G = q ^ 2 + q + 1) : ∀ x ∈ points G, deg G x = q + 1 := by
  intro x hx
  obtain ⟨F, hF, hxF⟩ := mem_points.1 hx
  have h1 := hG.sum_deg_edge hF
  have h2 : ∀ z ∈ F, deg G z ≤ q + 1 := fun z _ => by
    obtain ⟨E, hE, hz⟩ := hs z
    exact hG.deg_le hE hz
  have h3 : ∑ z ∈ F, deg G z = ∑ _z ∈ F, (q + 1) := by
    rw [sum_const, hG.card_edge F hF, smul_eq_mul]
    have : (q + 1) * (q + 1) = q ^ 2 + q + 1 + q := by ring
    omega
  exact (sum_eq_sum_iff_of_le h2).1 h3 x hxF

/-! ### The projective plane of a complete block -/

/-- The points of a family, as a type. -/
def Pt (G : Finset (Finset V)) : Type _ := {x // x ∈ points G}

/-- The edges of a family, as a type. -/
def Ln (G : Finset (Finset V)) : Type _ := {F // F ∈ G}

instance : Fintype (Pt G) := inferInstanceAs (Fintype {x // x ∈ points G})
instance : Fintype (Ln G) := inferInstanceAs (Fintype {F // F ∈ G})
instance : Membership (Pt G) (Ln G) := ⟨fun l p => p.1 ∈ l.1⟩

lemma mem_ln {p : Pt G} {l : Ln G} : p ∈ l ↔ p.1 ∈ l.1 := Iff.rfl

/-- Three lines and three points in the general position that Mathlib's axiom asks for. -/
lemma IsBlock.exists_config (hG : IsBlock (q + 1) G) (h2 : 2 ≤ q) (hne : (points G).Nonempty)
    (hf : ∀ x ∈ points G, deg G x = q + 1) :
    ∃ (p₁ p₂ p₃ : Pt G) (l₁ l₂ l₃ : Ln G),
      p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃ := by
  obtain ⟨b, hb⟩ := hne
  have hN : #(points G) = q ^ 2 + q + 1 := by
    have := hG.card_points hb (hf b hb)
    nlinarith
  obtain ⟨E, F, hE, hF, hEF⟩ : ∃ E F, E ∈ {F ∈ G | b ∈ F} ∧ F ∈ {F ∈ G | b ∈ F} ∧ E ≠ F := by
    have h1 : 1 < #{F ∈ G | b ∈ F} := by
      have := hf b hb
      rw [deg] at this
      omega
    obtain ⟨E, hE, F, hF, h⟩ := one_lt_card.1 h1
    exact ⟨E, F, hE, hF, h⟩
  rw [mem_filter] at hE hF
  obtain ⟨c, hcE, hcb⟩ : ∃ c ∈ E, c ≠ b :=
    exists_mem_ne (by rw [hG.card_edge E hE.1]; omega) b
  have hcF : c ∉ F := fun h => hEF (hG.eq_of_mem hE.1 hF.1 hcb hcE hE.2 h hF.2)
  obtain ⟨a, ha, haEF⟩ : ∃ a ∈ points G, a ∉ E ∪ F := by
    by_contra! hc
    have h1 := card_le_card (show points G ⊆ E ∪ F from hc)
    have h3 := card_union_add_card_inter E F
    rw [hG.card_inter E hE.1 F hF.1 hEF, hG.card_edge E hE.1, hG.card_edge F hF.1] at h3
    nlinarith
  rw [mem_union, not_or] at haEF
  have hac : a ≠ c := by rintro rfl; exact haEF.1 hcE
  have hbc := hG.codeg_eq_one (hf b hb) (subset_points hE.1 hcE) hcb.symm
  -- a line through `a` that avoids `b` and `c`
  obtain ⟨L, hL, hbL, hcL⟩ : ∃ L ∈ G, b ∉ L ∧ c ∉ L := by
    have hab : a ≠ b := by rintro rfl; exact haEF.1 hE.2
    have h1 := hG.codeg_eq_one (hf a ha) hb hab
    have h3 := hG.codeg_eq_one (hf a ha) (subset_points hE.1 hcE) hac
    by_contra! hc
    have h4 : {F ∈ G | a ∈ F} ⊆ {F ∈ G | a ∈ F ∧ b ∈ F} ∪ {F ∈ G | a ∈ F ∧ c ∈ F} := by
      intro L hL
      rw [mem_filter] at hL
      rw [mem_union, mem_filter, mem_filter]
      by_cases hbL : b ∈ L
      · exact .inl ⟨hL.1, hL.2, hbL⟩
      · exact .inr ⟨hL.1, hL.2, hc L hL.1 hbL⟩
    have h5 := (card_le_card h4).trans (card_union_le _ _)
    have h6 := hf a ha
    rw [codeg] at h1 h3
    rw [deg] at h6
    omega
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, subset_points hE.1 hcE⟩, ⟨L, hL⟩, ⟨E, hE.1⟩, ⟨F, hF.1⟩,
    haEF.1, haEF.2, hbL, hE.2, hF.2, hcL, hcE, hcF⟩

/-- The projective plane whose lines are the edges of a block with only full points. -/
@[instance_reducible]
noncomputable def IsBlock.plane (hG : IsBlock (q + 1) G) (h2 : 2 ≤ q) (hne : (points G).Nonempty)
    (hf : ∀ x ∈ points G, deg G x = q + 1) : Configuration.ProjectivePlane (Pt G) (Ln G) where
  exists_point l := by
    by_contra! hc
    obtain ⟨p, -, -, -, l₂, -, h, -⟩ := hG.exists_config h2 hne hf
    have h1 : points G ⊆ l.1 := fun x hx => hc ⟨x, hx⟩
    have h3 : l₂.1 = l.1 := eq_of_subset_of_card_le ((subset_points l₂.2).trans h1)
      (by rw [hG.card_edge _ l.2, hG.card_edge _ l₂.2])
    exact h (by rw [mem_ln, h3]; exact h1 p.2)
  exists_line p := by
    obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, -, -, -, h22, h23, -, h32, h33⟩ := hG.exists_config h2 hne hf
    by_contra! hc
    have h1 : p₃.1 ≠ p₂.1 := fun h => h33 (by rw [mem_ln, h]; exact h23)
    have h3 : p.1 = p₂.1 := by
      by_contra h
      exact h33 (by
        rw [mem_ln, ← hG.eq_of_mem l₂.2 l₃.2 h (hc l₂) h22 (hc l₃) h23]; exact h32)
    -- another line through `p₃` avoids `p₂`
    have h4 := hG.codeg_eq_one (hf _ p₃.2) p₂.2 h1
    have h5 := hf _ p₃.2
    have h6 : {F ∈ G | p₃.1 ∈ F} ⊆ {F ∈ G | p₃.1 ∈ F ∧ p₂.1 ∈ F} := fun F hF => by
      rw [mem_filter] at hF ⊢
      exact ⟨hF.1, hF.2, by rw [← h3]; exact hc ⟨F, hF.1⟩⟩
    have h7 := card_le_card h6
    rw [codeg] at h4
    rw [deg] at h5
    omega
  eq_or_eq {p₁ p₂ l₁ l₂} h11 h21 h12 h22 := by
    by_cases h : p₁.1 = p₂.1
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext (hG.eq_of_mem l₁.2 l₂.2 h h11 h21 h12 h22))
  mkPoint {l₁ l₂} h :=
    have h1 : ∃ x, x ∈ l₁.1 ∩ l₂.1 := card_pos.1
      (by rw [hG.card_inter _ l₁.2 _ l₂.2 fun e => h (Subtype.ext e)]; exact one_pos)
    ⟨h1.choose, subset_points l₁.2 (mem_inter.1 h1.choose_spec).1⟩
  mkPoint_ax {l₁ l₂} h :=
    have h1 : ∃ x, x ∈ l₁.1 ∩ l₂.1 := card_pos.1
      (by rw [hG.card_inter _ l₁.2 _ l₂.2 fun e => h (Subtype.ext e)]; exact one_pos)
    mem_inter.1 h1.choose_spec
  mkLine {p₁ p₂} h :=
    have h1 : ∃ F ∈ G, p₁.1 ∈ F ∧ p₂.1 ∈ F := codeg_pos.1
      (by rw [hG.codeg_eq_one (hf _ p₁.2) p₂.2 fun e => h (Subtype.ext e)]; exact one_pos)
    ⟨h1.choose, h1.choose_spec.1⟩
  mkLine_ax {p₁ p₂} h :=
    have h1 : ∃ F ∈ G, p₁.1 ∈ F ∧ p₂.1 ∈ F := codeg_pos.1
      (by rw [hG.codeg_eq_one (hf _ p₁.2) p₂.2 fun e => h (Subtype.ext e)]; exact one_pos)
    h1.choose_spec.2
  exists_config := hG.exists_config h2 hne hf

/-- The plane of a complete `(q + 1)`-uniform block has order `q`. -/
lemma IsBlock.plane_order (hG : IsBlock (q + 1) G) (h2 : 2 ≤ q) (hne : (points G).Nonempty)
    (hf : ∀ x ∈ points G, deg G x = q + 1) :
    let _ := hG.plane h2 hne hf
    Configuration.ProjectivePlane.order (Pt G) (Ln G) = q := by
  let _ := hG.plane h2 hne hf
  obtain ⟨l⟩ : Nonempty (Ln G) := hG.nonempty.elim fun l hl => ⟨⟨l, hl⟩⟩
  have h1 := Configuration.ProjectivePlane.pointCount_eq (P := Pt G) (L := Ln G) l
  have h3 : Configuration.pointCount (Pt G) l = #l.1 := by
    rw [Configuration.pointCount, ← Nat.card_eq_finsetCard l.1]
    exact Nat.card_congr ⟨fun p => ⟨p.1.1, p.2⟩, fun x => ⟨⟨x.1, subset_points l.2 x.2⟩, x.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [h3, hG.card_edge l.1 l.2] at h1
  omega

end RamaniCrownBlocks
