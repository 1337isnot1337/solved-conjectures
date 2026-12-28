import Conjectures.EulerianLatticeUpperBound.AddTop
import Conjectures.EulerianLatticeUpperBound.Complex
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Merging facets (Lemma 4)

An element of `k` disjoint copies of a complex `M` with merged facets is a function
`g : Fin k → M`: the value `g a` is its part in the copy `a`.
-/

namespace EulerianLatticeUpperBound

open Finset

/-- The choices in the proof of Lemma 4: the edges `e = (i, j)`, `i < j`, of the graph `G`, and
for `i ≠ j` a facet `φ i j` of the copy `i`, reserved for the edge between `i` and `j`. -/
structure MergeData (M : EulerianComplex 4) (k : ℕ) where
  /-- the edges -/
  E : Finset (Fin k × Fin k)
  lt : ∀ e ∈ E, e.1 < e.2
  /-- the reserved facets -/
  φ : Fin k → Fin k → M.carrier
  rank_φ : ∀ i j, M.rank (φ i j) = 5
  inj : ∀ i j j', j ≠ i → j' ≠ i → φ i j = φ i j' → j = j'

namespace MergeData

variable {M : EulerianComplex 4} {k : ℕ} (A : MergeData M k)

/-- Adjacency in `G`. -/
def Adj (i j : Fin k) : Prop := (i, j) ∈ A.E ∨ (j, i) ∈ A.E

variable {A} in
lemma Adj.ne {i j : Fin k} (h : A.Adj i j) : j ≠ i := by
  rcases h with h | h
  · exact (A.lt _ h).ne'
  · exact (A.lt _ h).ne

variable {A} in
lemma Adj.symm {i j : Fin k} (h : A.Adj i j) : A.Adj j i := Or.symm h

/-- A facet of copy `a` that is merged with another one. -/
def Chosen (a : Fin k) (x : M.carrier) : Prop := ∃ j, A.Adj a j ∧ x = A.φ a j

/-- A cell of the copy `a`. -/
def single (a : Fin k) (x : M.carrier) : Fin k → M.carrier := fun l => if l = a then x else ⊥

/-- The merged facet of the edge between `a` and `b`. -/
def mrg (a b : Fin k) : Fin k → M.carrier :=
  fun l => if l = a then A.φ a b else if l = b then A.φ b a else ⊥

/-- The elements of the lattice except the top. -/
def Fam (g : Fin k → M.carrier) : Prop :=
  g = ⊥ ∨ (∃ a x, x ≠ ⊥ ∧ ¬A.Chosen a x ∧ g = single a x) ∨ ∃ e ∈ A.E, g = A.mrg e.1 e.2

lemma φ_ne (i j : Fin k) : A.φ i j ≠ ⊥ := fun h => by
  have := A.rank_φ i j
  rw [h, M.rank_bot] at this; omega

lemma mrg_comm {a b : Fin k} (h : b ≠ a) : A.mrg a b = A.mrg b a := by
  funext l
  unfold mrg
  by_cases h1 : l = a
  · subst h1; simp [h.symm]
  · by_cases h2 : l = b <;> simp [h1, h2]
    intro h3; exact absurd h3 h

lemma fam_mrg {a b : Fin k} (h : A.Adj a b) : A.Fam (A.mrg a b) := by
  refine Or.inr (Or.inr ?_)
  rcases h with h | h
  · exact ⟨_, h, rfl⟩
  · exact ⟨_, h, A.mrg_comm (A.lt _ h).ne⟩

lemma not_chosen {a : Fin k} {x : M.carrier} (h : M.rank x < 5) : ¬A.Chosen a x := by
  rintro ⟨j, -, rfl⟩
  exact absurd (A.rank_φ a j) h.ne

lemma fam_single {a : Fin k} {x : M.carrier} (h : ¬A.Chosen a x) : A.Fam (single a x) := by
  by_cases hx : x = ⊥
  · left; funext l; simp [single, hx]
  · exact Or.inr (Or.inl ⟨a, x, hx, h, rfl⟩)

/-- What a member looks like when its part in the copy `a` is not empty. -/
lemma fam_at {g : Fin k → M.carrier} (hg : A.Fam g) {a : Fin k} (ha : g a ≠ ⊥) :
    (¬A.Chosen a (g a) ∧ g = single a (g a)) ∨ ∃ j, A.Adj a j ∧ g a = A.φ a j ∧ g = A.mrg a j := by
  rcases hg with rfl | ⟨b, x, hx, hc, rfl⟩ | ⟨e, he, rfl⟩
  · exact absurd rfl ha
  · by_cases h : a = b
    · subst h; left; simp [single, hc]
    · exact absurd (by simp [single, h]) ha
  · right
    by_cases h : a = e.1
    · subst h
      exact ⟨e.2, Or.inl he, by simp [mrg], rfl⟩
    · by_cases h' : a = e.2
      · subst h'
        exact ⟨e.1, Or.inr he, by simp [mrg, h], A.mrg_comm (A.lt _ he).ne'⟩
      · exact absurd (by simp [mrg, h, h']) ha

/-- A member is determined by any of its nonempty parts. -/
lemma fam_ext {g h : Fin k → M.carrier} (hg : A.Fam g) (hh : A.Fam h) {a : Fin k}
    (ha : g a ≠ ⊥) (e : g a = h a) : g = h := by
  rcases A.fam_at hg ha with ⟨c1, e1⟩ | ⟨j, c1, d1, e1⟩ <;>
    rcases A.fam_at hh (e ▸ ha) with ⟨c2, e2⟩ | ⟨j', c2, d2, e2⟩
  · rw [e1, e2, e]
  · exact absurd ⟨j', c2, e.trans d2⟩ c1
  · exact absurd ⟨j, c1, e.symm.trans d1⟩ c2
  · have := A.inj a j j' c1.ne c2.ne (by rw [← d1, ← d2, e])
    rw [e1, e2, this]

lemma exists_fam (a : Fin k) (x : M.carrier) : ∃ g, A.Fam g ∧ g a = x := by
  by_cases h : A.Chosen a x
  · obtain ⟨j, h, rfl⟩ := h
    exact ⟨A.mrg a j, A.fam_mrg h, by simp [mrg]⟩
  · exact ⟨single a x, A.fam_single h, by simp [single]⟩

/-- The order on members is seen in any copy where the smaller one is not empty. -/
lemma fam_le_iff {g h : Fin k → M.carrier} (hg : A.Fam g) (hh : A.Fam h) {a : Fin k}
    (ha : g a ≠ ⊥) : g ≤ h ↔ g a ≤ h a := by
  refine ⟨fun h1 => h1 a, fun h1 => ?_⟩
  rcases A.fam_at hg ha with ⟨c1, e1⟩ | ⟨j, c1, d1, e1⟩
  · rw [e1]; intro l
    unfold single
    split_ifs with h2
    · rw [h2]; exact h1
    · exact bot_le
  · refine (A.fam_ext hg hh ha (M.eq_of_le_of_rank h1 ?_)).le
    rw [d1, A.rank_φ]; exact M.rank_le _

lemma fam_inf {g h : Fin k → M.carrier} (hg : A.Fam g) (hh : A.Fam h) : A.Fam (g ⊓ h) := by
  by_cases h0 : g ⊓ h = ⊥
  · exact Or.inl h0
  by_cases hgh : g = h
  · rw [← hgh, inf_idem]; exact hg
  obtain ⟨a, ha⟩ : ∃ a, (g ⊓ h) a ≠ ⊥ := by
    by_contra hc; push Not at hc; exact h0 (funext hc)
  have ha' : g a ⊓ h a ≠ ⊥ := ha
  have h1 : g a ≠ ⊥ := fun h => ha' (by rw [h, bot_inf_eq])
  have h2 : h a ≠ ⊥ := fun h => ha' (by rw [h, inf_bot_eq])
  have hne : g a ≠ h a := fun h => hgh (A.fam_ext hg hh h1 h)
  have hr : M.rank (g a ⊓ h a) < 5 := by
    by_contra hc
    refine hne ((M.eq_of_le_of_rank (inf_le_left : g a ⊓ h a ≤ g a) ?_).symm.trans
      (M.eq_of_le_of_rank (inf_le_right : g a ⊓ h a ≤ h a) ?_))
    · have := M.rank_le (g a); omega
    · have := M.rank_le (h a); omega
  have e : g ⊓ h = single a (g a ⊓ h a) := by
    funext l
    by_cases hl : l = a
    · subst hl; simp [single]
    · simp only [single, hl, ite_false, Pi.inf_apply]
      rcases A.fam_at hg h1 with ⟨-, e1⟩ | ⟨j, c1, d1, e1⟩
      · rw [e1]; simp [single, hl]
      · rcases A.fam_at hh h2 with ⟨-, e2⟩ | ⟨j', c2, d2, e2⟩
        · rw [e2]; simp [single, hl]
        · have hj : j ≠ j' := by rintro rfl; exact hgh (e1.trans e2.symm)
          rw [e1, e2]
          by_cases h3 : l = j
          · subst h3; simp [mrg, hl, hj]
          · simp [mrg, hl, h3]
  rw [e]
  exact A.fam_single (A.not_chosen hr)

/-- The members of the family. -/
abbrev Mem : Type := {g : Fin k → M.carrier // A.Fam g}

instance : SemilatticeInf A.Mem := Subtype.semilatticeInf fun _ _ h1 h2 => A.fam_inf h1 h2
instance : OrderBot A.Mem where
  bot := ⟨⊥, Or.inl rfl⟩
  bot_le := fun x => (bot_le : ⊥ ≤ x.1)
noncomputable instance : Fintype A.Mem := by classical exact Fintype.ofFinite _
noncomputable instance : DecidableLE A.Mem := Classical.decRel _
noncomputable instance : DecidableEq A.Mem := Classical.decEq _

/-- The rank of a member. -/
def rk (z : A.Mem) : ℕ := univ.sup fun a => M.rank (z.1 a)

variable {A}

lemma rk_eq (z : A.Mem) {a : Fin k} (ha : z.1 a ≠ ⊥) : A.rk z = M.rank (z.1 a) := by
  refine le_antisymm (Finset.sup_le fun l _ => ?_)
    (Finset.le_sup (f := fun a => M.rank (z.1 a)) (mem_univ a))
  rcases A.fam_at z.2 ha with ⟨-, e1⟩ | ⟨j, c1, d1, -⟩
  · rw [e1]
    by_cases h : l = a <;> simp [single, h, M.rank_bot]
  · rw [d1, A.rank_φ]; exact M.rank_le _

lemma rk_bot : A.rk ⊥ = 0 := by
  have : ∀ a, (⊥ : A.Mem).1 a = ⊥ := fun a => rfl
  simp [rk, this, M.rank_bot]

lemma exists_ne {z : A.Mem} (h : z ≠ ⊥) : ∃ a, z.1 a ≠ ⊥ := by
  by_contra hc; push Not at hc; exact h (Subtype.ext (funext hc))

lemma ne_bot_of {z : A.Mem} {a : Fin k} (h : z.1 a ≠ ⊥) : z ≠ ⊥ := by
  rintro rfl; exact h rfl

lemma lt_at {g h : A.Mem} (hgh : g < h) {a : Fin k} (ha : g.1 a ≠ ⊥) : g.1 a < h.1 a :=
  lt_of_le_of_ne (hgh.le a) fun e => hgh.ne (Subtype.ext (A.fam_ext g.2 h.2 ha e))

lemma le_iff {g h : A.Mem} {a : Fin k} (ha : g.1 a ≠ ⊥) : g ≤ h ↔ g.1 a ≤ h.1 a :=
  A.fam_le_iff g.2 h.2 ha

lemma rk_strictMono : StrictMono A.rk := by
  intro g h hgh
  by_cases h0 : g = ⊥
  · subst h0
    obtain ⟨a, ha⟩ := exists_ne hgh.ne'
    rw [rk_bot, rk_eq h ha]; exact M.rank_pos ha
  · obtain ⟨a, ha⟩ := exists_ne h0
    have := lt_at hgh ha
    rw [rk_eq g ha, rk_eq h (bot_le.trans_lt this).ne']
    exact M.rank_strictMono this

lemma rk_lt (g : A.Mem) : A.rk g < 6 := by
  rw [rk, Finset.sup_lt_iff (by simp)]
  intro a _; have := M.rank_le (g.1 a); omega

lemma rk_gap (g h : A.Mem) (hgh : g < h) (hr : A.rk g + 1 < A.rk h) : ∃ z, g < z ∧ z < h := by
  obtain ⟨a, ha, hg⟩ : ∃ a, h.1 a ≠ ⊥ ∧ (g ≠ ⊥ → g.1 a ≠ ⊥) := by
    by_cases h0 : g = ⊥
    · obtain ⟨a, ha⟩ := exists_ne (h0 ▸ hgh : ⊥ < h).ne'
      exact ⟨a, ha, fun h => absurd h0 h⟩
    · obtain ⟨a, ha⟩ := exists_ne h0
      exact ⟨a, (bot_le.trans_lt (lt_at hgh ha)).ne', fun _ => ha⟩
  have h1 : M.rank (g.1 a) = A.rk g := by
    by_cases h0 : g = ⊥
    · rw [h0, rk_bot]; exact M.rank_bot
    · exact (rk_eq g (hg h0)).symm
  have h2 : g.1 a < h.1 a := by
    refine lt_of_le_of_ne (hgh.le a) fun e => ?_
    rw [← h1, rk_eq h ha, e] at hr; omega
  obtain ⟨x, x1, x2⟩ := M.gap _ _ h2 (by rw [h1, ← rk_eq h ha]; exact hr)
  obtain ⟨z, hz, rfl⟩ := A.exists_fam a x
  refine ⟨⟨z, hz⟩, lt_of_le_of_ne ?_ ?_, lt_of_le_of_ne ?_ ?_⟩
  · by_cases h0 : g = ⊥
    · rw [h0]; exact bot_le
    · exact (le_iff (hg h0)).2 x1.le
  · rintro rfl; exact lt_irrefl _ x1
  · exact (le_iff (g := ⟨z, hz⟩) (bot_le.trans_lt x1).ne').2 x2.le
  · rintro rfl; exact lt_irrefl _ x2

lemma rk_top (hk : 0 < k) (g : A.Mem) (hr : A.rk g + 1 < 6) : ∃ z, g < z := by
  obtain ⟨a, hg⟩ : ∃ a, g ≠ ⊥ → g.1 a ≠ ⊥ := by
    by_cases h0 : g = ⊥
    · exact ⟨⟨0, hk⟩, fun h => absurd h0 h⟩
    · obtain ⟨a, ha⟩ := exists_ne h0
      exact ⟨a, fun _ => ha⟩
  have h1 : M.rank (g.1 a) = A.rk g := by
    by_cases h0 : g = ⊥
    · rw [h0, rk_bot]; exact M.rank_bot
    · exact (rk_eq g (hg h0)).symm
  obtain ⟨y, y1, y2⟩ := M.pure (g.1 a)
  obtain ⟨z, hz, rfl⟩ := A.exists_fam a y
  refine ⟨⟨z, hz⟩, lt_of_le_of_ne ?_ ?_⟩
  · by_cases h0 : g = ⊥
    · rw [h0]; exact bot_le
    · exact (le_iff (hg h0)).2 y1
  · rintro rfl; simp only at h1; omega

/-- Members with a nonempty part in the copy `a` correspond to the nonempty cells of `M`. -/
lemma sum_at (w : ℕ → ℤ) (a : Fin k) (q : A.Mem → Prop) (p : M.carrier → Prop)
    [DecidablePred q] [DecidablePred p] (h : ∀ z : A.Mem, z.1 a ≠ ⊥ → (q z ↔ p (z.1 a))) :
    ∑ z with z.1 a ≠ ⊥ ∧ q z, w (A.rk z) = ∑ x with x ≠ ⊥ ∧ p x, w (M.rank x) := by
  refine sum_bij (fun z _ => z.1 a) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨hz.1, (h z hz.1).1 hz.2⟩
  · intro z hz z' _ e
    exact Subtype.ext (A.fam_ext z.2 z'.2 (mem_filter.1 hz).2.1 e)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨z, hz, rfl⟩ := A.exists_fam a x
    exact ⟨⟨z, hz⟩, by simp [hx.1, (h ⟨z, hz⟩ hx.1).2 hx.2], rfl⟩
  · intro z hz
    rw [rk_eq z (mem_filter.1 hz).2.1]

lemma sum_ge {g : A.Mem} (hg : g ≠ ⊥) : ∑ z with g ≤ z, sg (A.rk z) = -sg 6 := by
  obtain ⟨a, ha⟩ := exists_ne hg
  have h1 := sum_at sg a (fun z : A.Mem => g ≤ z) (fun x => g.1 a ≤ x) fun z _ => le_iff ha
  have e1 : (univ.filter fun z : A.Mem => g ≤ z) =
      univ.filter fun z => z.1 a ≠ ⊥ ∧ g ≤ z := by
    ext z; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨fun h' => ha (le_bot_iff.1 ((h a).trans h'.le)), h⟩, fun h => h.2⟩
  have e2 : (univ.filter fun x => x ≠ ⊥ ∧ g.1 a ≤ x) = univ.filter fun x => g.1 a ≤ x := by
    ext z; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun h' => ha (le_bot_iff.1 (h.trans h'.le)), h⟩⟩
  rw [e1, h1, e2, M.upper _ ha]; simp [sg]

lemma sum_mid {g h : A.Mem} (hgh : g < h) : ∑ z with g ≤ z ∧ z ≤ h, sg (A.rk z) = 0 := by
  by_cases hg : g = ⊥
  · subst hg
    have e0 : (univ.filter fun z : A.Mem => ⊥ ≤ z ∧ z ≤ h) =
        insert ⊥ (univ.filter fun z => z ≠ ⊥ ∧ z ≤ h) := by
      ext z
      by_cases hz : z = ⊥ <;> simp [hz]
    have key : ∀ a, h.1 a ≠ ⊥ → ∑ z : A.Mem with z.1 a ≠ ⊥ ∧ z ≤ h, sg (A.rk z) = -1 := by
      intro a ha
      rw [sum_at sg a (fun z : A.Mem => z ≤ h) (fun x => x ≤ h.1 a) fun z hz => le_iff hz]
      exact M.sum_below ha
    suffices hs : ∑ z : A.Mem with z ≠ ⊥ ∧ z ≤ h, sg (A.rk z) = -1 by
      rw [e0, sum_insert (by simp), hs, rk_bot]; simp [sg]
    obtain ⟨a, ha⟩ := exists_ne hgh.ne'
    rcases A.fam_at h.2 ha with ⟨-, e1⟩ | ⟨j, c1, d1, e1⟩
    · rw [← key a ha]
      refine sum_congr ?_ fun _ _ => rfl
      ext z; simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun hz => ⟨?_, hz.2⟩, fun hz => ⟨ne_bot_of hz.1, hz.2⟩⟩
      obtain ⟨b, hb⟩ := exists_ne hz.1
      have h1 : z.1 b ≤ h.1 b := hz.2 b
      rw [e1] at h1
      by_cases hba : b = a
      · exact hba ▸ hb
      · simp only [single, hba, ite_false] at h1
        exact absurd (le_bot_iff.1 h1) hb
    · have hj : h.1 j ≠ ⊥ := by
        rw [e1]; simp [mrg, c1.ne, A.φ_ne]
      have h2 := sum_union_inter (s₁ := univ.filter fun z : A.Mem => z.1 a ≠ ⊥ ∧ z ≤ h)
        (s₂ := univ.filter fun z : A.Mem => z.1 j ≠ ⊥ ∧ z ≤ h) (f := fun z => sg (A.rk z))
      rw [key a ha, key j hj] at h2
      have e2 : (univ.filter fun z : A.Mem => z.1 a ≠ ⊥ ∧ z ≤ h) ∩
          (univ.filter fun z : A.Mem => z.1 j ≠ ⊥ ∧ z ≤ h) = {h} := by
        ext z
        simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun hz => ?_, ?_⟩
        · rcases A.fam_at z.2 hz.1.1 with ⟨-, e3⟩ | ⟨j', -, d3, -⟩
          · exact absurd (by rw [e3]; simp [single, c1.ne]) hz.2.1
          · refine Subtype.ext (A.fam_ext z.2 h.2 hz.1.1 (M.eq_of_le_of_rank (hz.1.2 a) ?_))
            rw [d3, d1, A.rank_φ, A.rank_φ]
        · rintro rfl; exact ⟨⟨ha, le_rfl⟩, hj, le_rfl⟩
      have e3 : (univ.filter fun z : A.Mem => z.1 a ≠ ⊥ ∧ z ≤ h) ∪
          (univ.filter fun z : A.Mem => z.1 j ≠ ⊥ ∧ z ≤ h) =
          univ.filter fun z : A.Mem => z ≠ ⊥ ∧ z ≤ h := by
        ext z
        simp only [mem_union, mem_filter, mem_univ, true_and]
        refine ⟨?_, fun hz => ?_⟩
        · rintro (hz | hz) <;> exact ⟨ne_bot_of hz.1, hz.2⟩
        · obtain ⟨b, hb⟩ := exists_ne hz.1
          have h1 : z.1 b ≤ h.1 b := hz.2 b
          rw [e1] at h1
          by_cases hba : b = a
          · exact Or.inl ⟨hba ▸ hb, hz.2⟩
          · by_cases hbj : b = j
            · exact Or.inr ⟨hbj ▸ hb, hz.2⟩
            · simp only [mrg, hba, hbj, ite_false] at h1
              exact absurd (le_bot_iff.1 h1) hb
      rw [e2, e3, sum_singleton, rk_eq h ha, d1, A.rank_φ] at h2
      have h5 : sg 5 = -1 := by simp [sg]
      linarith
  · obtain ⟨a, ha⟩ := exists_ne hg
    have hlt := lt_at hgh ha
    have hz0 : ∀ z : A.Mem, g ≤ z → z.1 a ≠ ⊥ := fun z h h' =>
      ha (le_bot_iff.1 ((h a).trans h'.le))
    rw [← M.lower _ _ hlt]
    have h1 := sum_at sg a (fun z : A.Mem => g ≤ z ∧ z ≤ h) (fun x => g.1 a ≤ x ∧ x ≤ h.1 a)
      fun z hz => and_congr (le_iff ha) (le_iff hz)
    have e1 : (univ.filter fun z : A.Mem => g ≤ z ∧ z ≤ h) =
        univ.filter fun z => z.1 a ≠ ⊥ ∧ g ≤ z ∧ z ≤ h := by
      ext z; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨hz0 z h.1, h⟩, fun h => h.2⟩
    have e2 : (univ.filter fun x => x ≠ ⊥ ∧ g.1 a ≤ x ∧ x ≤ h.1 a) =
        univ.filter fun x => g.1 a ≤ x ∧ x ≤ h.1 a := by
      ext z; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun h' => ha (le_bot_iff.1 (h.1.trans h'.le)), h⟩⟩
    rw [e1, h1, e2]

lemma mrg_inj {e e' : Fin k × Fin k} (he : e ∈ A.E) (he' : e' ∈ A.E)
    (h : A.mrg e.1 e.2 = A.mrg e'.1 e'.2) : e = e' := by
  have l1 := A.lt _ he
  have l2 := A.lt _ he'
  have key : ∀ l, (l = e.1 ∨ l = e.2) ↔ (l = e'.1 ∨ l = e'.2) := by
    have aux : ∀ (x : Fin k × Fin k) l, (l = x.1 ∨ l = x.2) ↔ A.mrg x.1 x.2 l ≠ ⊥ := by
      intro x l
      unfold mrg
      by_cases h1 : l = x.1
      · simp [h1, A.φ_ne]
      · by_cases h2 : l = x.2
        · have h3 : x.2 ≠ x.1 := fun h => h1 (h2.trans h)
          simp [h2, h3, A.φ_ne]
        · simp [h1, h2]
    intro l; rw [aux, aux, h]
  have k1 := (key e.1).1 (Or.inl rfl)
  have k2 := (key e.2).1 (Or.inr rfl)
  refine Prod.ext ?_ ?_ <;> omega

lemma card_merged :
    #{z : A.Mem | ∃ e ∈ A.E, z.1 = A.mrg e.1 e.2} = #A.E := by
  classical
  symm
  refine card_bij (fun e he => ⟨A.mrg e.1 e.2, Or.inr (Or.inr ⟨e, he, rfl⟩)⟩) ?_ ?_ ?_
  · intro e he; simpa using ⟨e.1, e.2, he, rfl⟩
  · intro e he e' he' h
    exact mrg_inj he he' (congrArg Subtype.val h)
  · intro z hz
    obtain ⟨e, he, h⟩ := (mem_filter.1 hz).2
    exact ⟨e, he, Subtype.ext h.symm⟩

/-- Every weighted count over the nonempty members, in terms of `M`. -/
lemma sum_all (w : ℕ → ℤ) :
    ∑ z : A.Mem with z ≠ ⊥, w (A.rk z) =
      k * (∑ x with x ≠ ⊥, w (M.rank x)) - #A.E * w 5 := by
  classical
  have h1 : ∀ a : Fin k, ∑ z : A.Mem, (if z.1 a ≠ ⊥ then w (A.rk z) else 0) =
      ∑ x with x ≠ ⊥, w (M.rank x) := by
    intro a
    have := sum_at w a (fun _ : A.Mem => True) (fun _ => True) fun _ _ => Iff.rfl
    simp only [and_true] at this
    rw [← this, sum_filter]
  have h2 : ∑ a : Fin k, ∑ z : A.Mem, (if z.1 a ≠ ⊥ then w (A.rk z) else 0) =
      k * ∑ x with x ≠ ⊥, w (M.rank x) := by
    rw [sum_congr rfl fun a _ => h1 a]; simp
  rw [sum_comm] at h2
  have h3 : ∀ z : A.Mem, ∑ a : Fin k, (if z.1 a ≠ ⊥ then w (A.rk z) else 0) =
      (if z ≠ ⊥ then w (A.rk z) else 0) +
        (if ∃ e ∈ A.E, z.1 = A.mrg e.1 e.2 then w 5 else 0) := by
    intro z
    by_cases hz : z = ⊥
    · subst hz
      have : ¬∃ e ∈ A.E, (⊥ : A.Mem).1 = A.mrg e.1 e.2 := by
        rintro ⟨e, -, h⟩
        have := congrFun h e.1
        simp only [mrg, ite_true] at this
        exact A.φ_ne _ _ this.symm
      have h4 : ∀ a, (⊥ : A.Mem).1 a = ⊥ := fun a => rfl
      rw [ite_eq_right this]
      simp [h4]
    · rw [ite_eq_left hz]
      obtain ⟨a, ha⟩ := exists_ne hz
      rcases A.fam_at z.2 ha with ⟨c1, e1⟩ | ⟨j, c1, d1, e1⟩
      · have : ¬∃ e ∈ A.E, z.1 = A.mrg e.1 e.2 := by
          rintro ⟨e, he, h⟩
          have h5 : z.1 e.1 ≠ ⊥ := by rw [h]; simp [mrg, A.φ_ne]
          have h6 : z.1 e.2 ≠ ⊥ := by rw [h]; simp [mrg, (A.lt _ he).ne', A.φ_ne]
          rw [e1] at h5 h6
          have h7 : e.1 = a := by by_contra h8; exact h5 (by simp [single, h8])
          have h8 : e.2 = a := by by_contra h8; exact h6 (by simp [single, h8])
          exact (A.lt _ he).ne (h7.trans h8.symm)
        rw [ite_eq_right this, add_zero, sum_eq_single a]
        · rw [ite_eq_left ha]
        · intro b _ hb
          rw [ite_eq_right]
          rw [e1]; simp [single, hb]
        · simp
      · have : ∃ e ∈ A.E, z.1 = A.mrg e.1 e.2 := by
          rcases c1 with c | c
          · exact ⟨_, c, e1⟩
          · exact ⟨_, c, e1.trans (A.mrg_comm (A.lt _ c).ne)⟩
        have hj : z.1 j ≠ ⊥ := by
          rw [e1]; simp [mrg, c1.ne, A.φ_ne]
        rw [ite_eq_left this, sum_eq_add a j c1.ne.symm]
        · rw [ite_eq_left ha, ite_eq_left hj, rk_eq z ha, d1, A.rank_φ]
        · intro b _ hb
          rw [ite_eq_right]
          rw [e1]; simp [mrg, hb.1, hb.2]
        · simp
        · simp
  rw [sum_congr rfl fun z _ => h3 z, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const,
    nsmul_eq_mul, card_merged] at h2
  linarith

/-- The lattice of Lemma 4. -/
noncomputable def lattice (hk : 0 < k) (hE : (#A.E : ℤ) = k * M.chi - 2) : EulerianLattice.{0} :=
  EulerianLattice.ofProper A.Mem A.rk 6 rk_bot rk_strictMono rk_lt rk_gap (rk_top hk)
    (fun _ _ => sum_mid) (by
      intro g
      by_cases hg : g = ⊥
      · subst hg
        have e0 : (univ.filter fun z : A.Mem => ⊥ ≤ z) =
            insert ⊥ (univ.filter fun z => z ≠ ⊥) := by
          ext z
          by_cases hz : z = ⊥ <;> simp [hz]
        rw [e0, sum_insert (by simp), sum_all, M.sum_nonbot, hE, rk_bot]
        simp only [sg]; ring
      · exact sum_ge hg)

lemma lattice_f (hk : 0 < k) (hE : (#A.E : ℤ) = k * M.chi - 2) (i : ℕ) (hi : i ≤ 4) :
    ((lattice hk hE).f i : ℤ) = k * M.f i - if i = 4 then (#A.E : ℤ) else 0 := by
  classical
  have h1 := sum_all (A := A) (fun n => if n = i + 1 then 1 else 0)
  have h2 : ∀ {α : Type} [Fintype α] [DecidableEq α] [Bot α] (r : α → ℕ) (_ : r ⊥ = 0),
      ∑ z with z ≠ ⊥, (if r z = i + 1 then (1 : ℤ) else 0) = #{z | r z = i + 1} := by
    intro α _ _ _ r h
    rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext z; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h' => ⟨fun h3 => by rw [h3, h] at h'; omega, h'⟩⟩
  rw [h2 _ rk_bot, h2 _ M.rank_bot] at h1
  rw [lattice, EulerianLattice.ofProper_f _ _ _ _ _ _ _ _ _ _ _ (by omega), h1, EulerianComplex.f]
  congr 1
  by_cases h : i = 4
  · simp [h]
  · have : ¬(5 = i + 1) := by omega
    simp [h, this]

end MergeData

lemma card_lt_pairs (k : ℕ) : 2 * #{e : Fin k × Fin k | e.1 < e.2} + k = k * k := by
  have h1 : #{e : Fin k × Fin k | e.1 < e.2} = #{e : Fin k × Fin k | e.2 < e.1} :=
    card_bij' (fun e _ => e.swap) (fun e _ => e.swap) (by simp) (by simp) (by simp) (by simp)
  have h2 : #{e : Fin k × Fin k | e.1 = e.2} = k := by
    have : (univ.filter fun e : Fin k × Fin k => e.1 = e.2) =
        univ.image fun i : Fin k => (i, i) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [this, card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1]; simp
  have h3 : #(univ : Finset (Fin k × Fin k)) = k * k := by simp
  have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k × Fin k)))
    (fun e => e.1 < e.2)
  have h5 := card_filter_add_card_filter_not
    (s := (univ.filter fun e : Fin k × Fin k => ¬e.1 < e.2)) (fun e => e.1 = e.2)
  rw [filter_filter, filter_filter] at h5
  have e1 : (univ.filter fun e : Fin k × Fin k => ¬e.1 < e.2 ∧ e.1 = e.2) =
      univ.filter fun e => e.1 = e.2 := by
    ext e; simp only [mem_filter, mem_univ, true_and]; omega
  have e2 : (univ.filter fun e : Fin k × Fin k => ¬e.1 < e.2 ∧ ¬e.1 = e.2) =
      univ.filter fun e => e.2 < e.1 := by
    ext e; simp only [mem_filter, mem_univ, true_and]; omega
  rw [e1, e2] at h5
  omega

/-- **Lemma 4** for abstract closed Eulerian 4-complexes: if `χ ≥ 2` and `f₄(M) ≥ 2χ`, then with
`k = 2χ + 1` there is an Eulerian lattice of rank 6 with `f_i = k f_i(M)` for `i ≤ 3` and
`f₄ = k (f₄(M) - χ) + 2`. -/
theorem lemma_4 (M : EulerianComplex 4) (h2 : 2 ≤ M.chi) (h4 : 2 * M.chi ≤ M.f 4) :
    ∃ L : EulerianLattice.{0}, L.topRank = 6 ∧
      (∀ i ≤ 3, (L.f i : ℤ) = (2 * M.chi + 1) * M.f i) ∧
      (L.f 4 : ℤ) = (2 * M.chi + 1) * (M.f 4 - M.chi) + 2 := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℕ, M.chi = c := ⟨M.chi.toNat, by omega⟩
  rw [hc] at h2 h4
  set k := 2 * c + 1 with hk
  have hp := card_lt_pairs k
  have hp' : #{e : Fin k × Fin k | e.1 < e.2} = c * k := by
    have : 2 * (c * k) + k = k * k := by rw [hk]; ring
    omega
  have hck : 2 ≤ c * k := by
    have h2' : 2 ≤ c := by omega
    have : 1 ≤ k := by omega
    exact le_trans h2' (Nat.le_mul_of_pos_right c this)
  obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq
    (show c * k - 2 ≤ #{e : Fin k × Fin k | e.1 < e.2} by omega)
  -- reserve facets
  have hφ : ∀ i : Fin k, ∃ φ : Fin k → M.carrier, (∀ j, M.rank (φ j) = 5) ∧
      ∀ j j', j ≠ i → j' ≠ i → φ j = φ j' → j = j' := by
    intro i
    have hcard : #((univ : Finset (Fin k)).erase i) ≤ #{x : M.carrier | M.rank x = 5} := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      have : M.f 4 = #{x : M.carrier | M.rank x = 5} := rfl
      omega
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hcard
    have e := Finset.equivOfCardEq hTc.symm
    obtain ⟨y, -, hy⟩ := M.pure ⊥
    refine ⟨fun j => if h : j ≠ i then (e ⟨j, by simp [h]⟩).1 else y, fun j => ?_, ?_⟩
    · by_cases h : j = i
      · simp [h, hy]
      · have := hT (e ⟨j, by simp [h]⟩).2
        simp only [mem_filter, mem_univ, true_and] at this
        simp [h, this]
    · intro j j' h h' he
      simp only [dite_eq_left h, dite_eq_left h'] at he
      have := e.injective (Subtype.ext he)
      exact congrArg Subtype.val this
  choose φ h5 hinj using hφ
  let A : MergeData M k := ⟨E, fun e he => (mem_filter.1 (hE he)).2, φ, h5, hinj⟩
  have hAE : (#A.E : ℤ) = k * M.chi - 2 := by
    change (#E : ℤ) = _
    rw [hEc, hc, Nat.cast_sub hck]; push_cast; ring
  have hkc : (k : ℤ) = 2 * M.chi + 1 := by rw [hc, hk]; push_cast; ring
  refine ⟨MergeData.lattice (A := A) (by omega) hAE, rfl, fun i hi => ?_, ?_⟩
  · rw [MergeData.lattice_f _ _ i (by omega), ite_eq_right (by omega), hkc]; ring
  · rw [MergeData.lattice_f _ _ 4 le_rfl, ite_eq_left rfl, hAE, hkc]; ring

end EulerianLatticeUpperBound
