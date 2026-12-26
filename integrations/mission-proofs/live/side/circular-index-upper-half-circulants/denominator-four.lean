import Mathlib
import Definitions.Def_Prove2MeCircularUpperHalfCirculants

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b, the
modules in the import closure of lean/Conjectures/CircularIndexTheorems.lean (CircularIndex*
files), curated by OpenAI Codex and Cinna Davis (issue #152). The repository asks that @aadrianvv
be credited for the construction. The question is from J. Mazak and F. Zrubak, "Circular chromatic
index of small graphs", arXiv:2603.08822, Section 8. Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: imports removed and each module wrapped in a `section`. Backports for
Mathlib 0df444a, written for this port and placed before the first module: the lemmas
`Sym2.mk_fst_out_snd_out` and `SimpleGraph.ncard_neighborSet` of newer Mathlib, with short proofs.
No other change to the source. The namespace `CirculantBridge` and the final theorem `solution`
are new: they identify the platform's `Cayley 25 S` with `graph25`, `circleIndex` with
`circularChromaticIndex`, and `Regular` with `IsRegularOfDegree`, then apply `theorem_two`.
-/

-- ===== backports for Mathlib 0df444a (written for this port) =====
section
theorem Sym2.mk_fst_out_snd_out {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

theorem SimpleGraph.ncard_neighborSet {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : (G.neighborSet v).ncard = G.degree v := by
  rw [Set.ncard_eq_toFinset_card']
  rfl
end

-- ===== from lean/Conjectures/CircularIndexConnectivity.lean =====
section
/-!
# Vertex boundaries and minimum fragments

These lemmas prove the finite-graph atom argument used in the connectivity
part of the circulant construction.  Boundaries are the actual external
vertex neighborhoods of a `SimpleGraph`.
-/

namespace CircularIndex.Connectivity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def boundary (G : SimpleGraph V) (A : Finset V) : Finset V := by
  classical
  exact univ.filter fun v => v ∉ A ∧ ∃ a ∈ A, G.Adj a v

noncomputable def exterior (G : SimpleGraph V) (A : Finset V) : Finset V := by
  classical
  exact (A ∪ boundary G A)ᶜ

@[simp] theorem mem_boundary {G : SimpleGraph V} {A : Finset V} {v : V} :
    v ∈ boundary G A ↔ v ∉ A ∧ ∃ a ∈ A, G.Adj a v := by
  classical
  simp [boundary]

@[simp] theorem mem_exterior {G : SimpleGraph V} {A : Finset V} {v : V} :
    v ∈ exterior G A ↔ v ∉ A ∧ ∀ a ∈ A, ¬ G.Adj a v := by
  classical
  simp only [exterior, mem_compl, mem_union, mem_boundary]
  constructor
  · intro h
    have hv : v ∉ A := fun ha => h (Or.inl ha)
    exact ⟨hv, fun a ha hav => h (Or.inr ⟨hv, a, ha, hav⟩)⟩
  · rintro ⟨hv, hn⟩ (ha | ⟨_, a, ha, hav⟩)
    · exact hv ha
    · exact hn a ha hav

theorem disjoint_boundary (G : SimpleGraph V) (A : Finset V) :
    Disjoint A (boundary G A) := by
  classical
  simp only [Finset.disjoint_left, mem_boundary]
  tauto

theorem disjoint_exterior (G : SimpleGraph V) (A : Finset V) :
    Disjoint A (exterior G A) := by
  classical
  simp only [Finset.disjoint_left, mem_exterior]
  tauto

theorem boundary_disjoint_exterior (G : SimpleGraph V) (A : Finset V) :
    Disjoint (boundary G A) (exterior G A) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv he
  obtain ⟨_, a, ha, hav⟩ := mem_boundary.mp hv
  exact (mem_exterior.mp he).2 a ha hav

theorem exterior_antitone (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) :
    exterior G B ⊆ exterior G A := by
  classical
  intro v hv
  obtain ⟨hv, hadj⟩ := mem_exterior.mp hv
  exact mem_exterior.mpr ⟨fun ha => hv (h ha), fun a ha => hadj a (h ha)⟩

theorem subset_exterior_exterior (G : SimpleGraph V) (A : Finset V) :
    A ⊆ exterior G (exterior G A) := by
  classical
  intro a ha
  apply mem_exterior.mpr
  refine ⟨fun he => (mem_exterior.mp he).1 ha, ?_⟩
  intro b hb hba
  exact (mem_exterior.mp hb).2 a ha hba.symm

theorem boundary_exterior_subset (G : SimpleGraph V) (A : Finset V) :
    boundary G (exterior G A) ⊆ boundary G A := by
  classical
  intro v hv
  obtain ⟨hv, a, ha, hav⟩ := mem_boundary.mp hv
  have hn : v ∉ A := fun hva => (mem_exterior.mp ha).2 v hva hav.symm
  have : v ∈ A ∪ boundary G A := by simpa only [exterior, mem_compl, not_not] using hv
  exact (mem_union.mp this).resolve_left hn

theorem card_partition (G : SimpleGraph V) (A S : Finset V) :
    (S ∩ A).card + (S ∩ boundary G A).card + (S ∩ exterior G A).card = S.card := by
  classical
  have h₁ : Disjoint (S ∩ A) (S ∩ boundary G A) :=
    (disjoint_boundary G A).mono inter_subset_right inter_subset_right
  have h₂ : Disjoint ((S ∩ A) ∪ (S ∩ boundary G A)) (S ∩ exterior G A) := by
    apply Finset.disjoint_union_left.mpr
    exact ⟨(disjoint_exterior G A).mono inter_subset_right inter_subset_right,
      (boundary_disjoint_exterior G A).mono inter_subset_right inter_subset_right⟩
  have hu : ((S ∩ A) ∪ (S ∩ boundary G A)) ∪ (S ∩ exterior G A) = S := by
    ext v
    simp only [exterior, mem_union, mem_inter, mem_compl]
    tauto
  rw [← card_union_of_disjoint h₁, ← card_union_of_disjoint h₂, hu]

theorem boundary_inter_subset (G : SimpleGraph V) (A B : Finset V) :
    boundary G (A ∩ B) ⊆
      (A ∩ boundary G B) ∪ (boundary G A ∩ B) ∪ (boundary G A ∩ boundary G B) := by
  classical
  intro v hv
  obtain ⟨hv, a, ha, hav⟩ := mem_boundary.mp hv
  obtain ⟨ha, hb⟩ := mem_inter.mp ha
  by_cases hA : v ∈ A
  · have hB : v ∉ B := fun hB => hv (mem_inter.mpr ⟨hA, hB⟩)
    exact mem_union_left _ (mem_union_left _
      (mem_inter.mpr ⟨hA, mem_boundary.mpr ⟨hB, a, hb, hav⟩⟩))
  · have hNA : v ∈ boundary G A := mem_boundary.mpr ⟨hA, a, ha, hav⟩
    by_cases hB : v ∈ B
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hNA, hB⟩))
    · exact mem_union_right _ (mem_inter.mpr
        ⟨hNA, mem_boundary.mpr ⟨hB, a, hb, hav⟩⟩)

theorem card_boundary_inter_le (G : SimpleGraph V) (A B : Finset V) :
    (boundary G (A ∩ B)).card ≤
      (A ∩ boundary G B).card + (boundary G A ∩ B).card +
        (boundary G A ∩ boundary G B).card := by
  classical
  exact (card_le_card (boundary_inter_subset G A B)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

def IsFragment (G : SimpleGraph V) (k : ℕ) (A : Finset V) : Prop :=
  A.Nonempty ∧ (exterior G A).Nonempty ∧ (boundary G A).card = k

def IsAtom (G : SimpleGraph V) (k : ℕ) (A : Finset V) : Prop :=
  IsFragment G k A ∧ ∀ B, IsFragment G k B → A.card ≤ B.card

def BoundaryLowerBound (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ A : Finset V, A.Nonempty → (exterior G A).Nonempty → k ≤ (boundary G A).card

theorem fragment_of_boundary_le {G : SimpleGraph V} {k : ℕ}
    (hlow : BoundaryLowerBound G k) {A : Finset V}
    (hA : A.Nonempty) (hE : (exterior G A).Nonempty)
    (hcard : (boundary G A).card ≤ k) : IsFragment G k A :=
  ⟨hA, hE, Nat.le_antisymm hcard (hlow A hA hE)⟩

theorem fragment_exterior {G : SimpleGraph V} {k : ℕ}
    (hlow : BoundaryLowerBound G k) {A : Finset V} (hA : IsFragment G k A) :
    IsFragment G k (exterior G A) := by
  apply fragment_of_boundary_le hlow hA.2.1
  · exact hA.1.mono (subset_exterior_exterior G A)
  · exact (card_le_card (boundary_exterior_subset G A)).trans hA.2.2.le

theorem fragment_boundary_exterior {G : SimpleGraph V} {k : ℕ}
    (hlow : BoundaryLowerBound G k) {A : Finset V} (hA : IsFragment G k A) :
    boundary G (exterior G A) = boundary G A := by
  apply eq_of_subset_of_card_le (boundary_exterior_subset G A)
  rw [hA.2.2, (fragment_exterior hlow hA).2.2]

theorem atom_card_le_exterior {G : SimpleGraph V} {k : ℕ}
    (hlow : BoundaryLowerBound G k) {A : Finset V} (hA : IsAtom G k A) :
    A.card ≤ (exterior G A).card :=
  hA.2 _ (fragment_exterior hlow hA.1)

theorem atoms_eq_of_inter_nonempty {G : SimpleGraph V} {k : ℕ}
    (hlow : BoundaryLowerBound G k) {A B : Finset V}
    (hA : IsAtom G k A) (hB : IsAtom G k B) (hAB : (A ∩ B).Nonempty) :
    A = B := by
  classical
  have hI := card_boundary_inter_le G A B
  have hIE : (exterior G (A ∩ B)).Nonempty :=
    hA.1.2.1.mono (exterior_antitone G inter_subset_left)
  by_cases hs : (A ∩ boundary G B).card + (boundary G A ∩ B).card +
      (boundary G A ∩ boundary G B).card ≤ k
  · have hF := fragment_of_boundary_le hlow hAB hIE (hI.trans hs)
    have hIA : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (hA.2 _ hF)
    have hIB : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (hB.2 _ hF)
    exact hIA.symm.trans hIB
  · have hNA := fragment_boundary_exterior hlow hA.1
    have hNB := fragment_boundary_exterior hlow hB.1
    have hcentA := card_partition G B (boundary G A)
    have hcentB := card_partition G A (boundary G B)
    rw [hA.1.2.2] at hcentA
    rw [hB.1.2.2, inter_comm (boundary G B) A,
      inter_comm (boundary G B) (boundary G A),
      inter_comm (boundary G B) (exterior G A)] at hcentB
    have h33 : (exterior G A ∩ exterior G B).card = 0 := by
      by_contra hn
      have hC : (exterior G A ∩ exterior G B).Nonempty :=
        card_pos.mp (Nat.pos_of_ne_zero hn)
      have hCE : (exterior G (exterior G A ∩ exterior G B)).Nonempty :=
        hA.1.1.mono ((subset_exterior_exterior G A).trans
          (exterior_antitone G inter_subset_left))
      have hlo := hlow _ hC hCE
      have hup := card_boundary_inter_le G (exterior G A) (exterior G B)
      rw [hNA, hNB] at hup
      omega
    have hApart := card_partition G B A
    have hBpart := card_partition G A B
    rw [inter_comm B A, inter_comm B (boundary G A),
      inter_comm B (exterior G A)] at hBpart
    have hEApart := card_partition G B (exterior G A)
    have hEBpart := card_partition G A (exterior G B)
    rw [inter_comm (exterior G B) A, inter_comm (exterior G B) (boundary G A),
      inter_comm (exterior G B) (exterior G A)] at hEBpart
    have hEA := atom_card_le_exterior hlow hA
    have hEB := atom_card_le_exterior hlow hB
    have hsize₁ := hA.2 B hB.1
    have hsize₂ := hB.2 A hA.1
    have h11 := card_pos.mpr hAB
    have h13 : (A ∩ exterior G B).Nonempty := card_pos.mp (by omega)
    have h31 : (exterior G A ∩ B).Nonempty := card_pos.mp (by omega)
    have h13E : (exterior G (A ∩ exterior G B)).Nonempty :=
      hB.1.1.mono ((subset_exterior_exterior G B).trans
        (exterior_antitone G inter_subset_right))
    have h31E : (exterior G (exterior G A ∩ B)).Nonempty :=
      hA.1.1.mono ((subset_exterior_exterior G A).trans
        (exterior_antitone G inter_subset_left))
    have hlo13 := hlow _ h13 h13E
    have hlo31 := hlow _ h31 h31E
    have hup13 := card_boundary_inter_le G A (exterior G B)
    have hup31 := card_boundary_inter_le G (exterior G A) B
    rw [hNB] at hup13
    rw [hNA] at hup31
    have hsmall : (boundary G (A ∩ exterior G B)).card ≤ k := by omega
    have hF := fragment_of_boundary_le hlow h13 h13E hsmall
    have hmin := hA.2 _ hF
    omega

theorem atoms_disjoint_or_eq {G : SimpleGraph V} {k : ℕ}
    (hlow : BoundaryLowerBound G k) {A B : Finset V}
    (hA : IsAtom G k A) (hB : IsAtom G k B) : Disjoint A B ∨ A = B := by
  classical
  rcases disjoint_or_nonempty_inter A B with h | h
  · exact Or.inl h
  · exact Or.inr (atoms_eq_of_inter_nonempty hlow hA hB h)

end CircularIndex.Connectivity
end

-- ===== from lean/Conjectures/CircularIndexAtoms.lean =====
section
/-!
# Atoms of finite translation-invariant graphs

The atom at zero is a subgroup.  If every nontrivial subgroup dominates the
graph, all nontrivial vertex boundaries have at least the degree of zero.
-/

namespace CircularIndex.Connectivity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_atom_of_fragment {G : SimpleGraph V} {k : ℕ}
    (h : ∃ A, IsFragment G k A) : ∃ A, IsAtom G k A := by
  classical
  have hn : ∃ n : ℕ, ∃ A, IsFragment G k A ∧ A.card = n := by
    obtain ⟨A, hA⟩ := h
    exact ⟨A.card, A, hA, rfl⟩
  obtain ⟨A, hA, hcard⟩ := Nat.find_spec hn
  refine ⟨A, hA, ?_⟩
  intro B hB
  rw [hcard]
  exact Nat.find_min' hn ⟨B, hB, rfl⟩

theorem exists_minimal_fragment (G : SimpleGraph V)
    (h : ∃ A : Finset V, A.Nonempty ∧ (exterior G A).Nonempty) :
    ∃ k, BoundaryLowerBound G k ∧ ∃ A, IsAtom G k A := by
  classical
  have hn : ∃ n : ℕ, ∃ A : Finset V,
      A.Nonempty ∧ (exterior G A).Nonempty ∧ (boundary G A).card = n := by
    obtain ⟨A, hA, hE⟩ := h
    exact ⟨_, A, hA, hE, rfl⟩
  refine ⟨Nat.find hn, ?_, exists_atom_of_fragment (Nat.find_spec hn)⟩
  intro A hA hE
  exact Nat.find_min' hn ⟨A, hA, hE, rfl⟩

section Translation

variable [AddGroup V]

def translate (h : V) (A : Finset V) : Finset V := A.image (h + ·)

omit [Fintype V] in
@[simp] theorem mem_translate {h v : V} {A : Finset V} :
    v ∈ translate h A ↔ -h + v ∈ A := by
  simp only [translate, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hv
    exact ⟨-h + v, hv, by simp⟩

omit [Fintype V] in
@[simp] theorem card_translate (h : V) (A : Finset V) :
    (translate h A).card = A.card := card_image_of_injective A (add_right_injective h)

omit [Fintype V] in
theorem translate_nonempty (h : V) {A : Finset V} (hA : A.Nonempty) :
    (translate h A).Nonempty := hA.image _

def TranslationInvariant (G : SimpleGraph V) : Prop :=
  ∀ h x y : V, G.Adj (h + x) (h + y) ↔ G.Adj x y

theorem boundary_translate {G : SimpleGraph V} (hG : TranslationInvariant G)
    (h : V) (A : Finset V) : boundary G (translate h A) = translate h (boundary G A) := by
  ext v
  rw [mem_boundary, mem_translate (A := boundary G A), mem_boundary]
  constructor
  · rintro ⟨hv, a, ha, hav⟩
    refine ⟨fun hvA => hv (mem_translate.mpr hvA), -h + a, mem_translate.mp ha, ?_⟩
    exact (hG (-h) a v).mpr hav
  · rintro ⟨hv, a, ha, hav⟩
    refine ⟨fun hvA => hv (mem_translate.mp hvA), h + a, ?_, ?_⟩
    · simpa using ha
    · simpa using (hG h a (-h + v)).mpr hav

theorem exterior_translate {G : SimpleGraph V} (hG : TranslationInvariant G)
    (h : V) (A : Finset V) : exterior G (translate h A) = translate h (exterior G A) := by
  ext v
  simp only [exterior, mem_compl, mem_union, boundary_translate hG, mem_translate]

theorem fragment_translate {G : SimpleGraph V} (hG : TranslationInvariant G)
    {k : ℕ} {A : Finset V} (hA : IsFragment G k A) (h : V) :
    IsFragment G k (translate h A) := by
  refine ⟨translate_nonempty h hA.1, ?_, ?_⟩
  · rw [exterior_translate hG]
    exact translate_nonempty h hA.2.1
  · rw [boundary_translate hG, card_translate]
    exact hA.2.2

theorem atom_translate {G : SimpleGraph V} (hG : TranslationInvariant G)
    {k : ℕ} {A : Finset V} (hA : IsAtom G k A) (h : V) :
    IsAtom G k (translate h A) := by
  refine ⟨fragment_translate hG hA.1 h, ?_⟩
  intro B hB
  rw [card_translate]
  exact hA.2 B hB

theorem atom_translate_eq {G : SimpleGraph V} (hG : TranslationInvariant G)
    {k : ℕ} (hlow : BoundaryLowerBound G k) {A : Finset V}
    (hA : IsAtom G k A) (hzero : 0 ∈ A) {h : V} (hh : h ∈ A) :
    translate h A = A := by
  apply atoms_eq_of_inter_nonempty hlow (atom_translate hG hA h) hA
  exact ⟨h, mem_inter.mpr ⟨by simpa using hzero, hh⟩⟩

def subgroupOfAtom {G : SimpleGraph V} (hG : TranslationInvariant G)
    {k : ℕ} (hlow : BoundaryLowerBound G k) {A : Finset V}
    (hA : IsAtom G k A) (hzero : 0 ∈ A) : AddSubgroup V where
  carrier := A
  zero_mem' := hzero
  add_mem' {a b} ha hb := by
    change a + b ∈ A
    rw [← atom_translate_eq hG hlow hA hzero ha]
    simpa using hb
  neg_mem' {a} ha := by
    have hmem : 0 ∈ translate a A := by rw [atom_translate_eq hG hlow hA hzero ha]; exact hzero
    simpa using mem_translate.mp hmem

noncomputable def subgroupVertices (H : AddSubgroup V) : Finset V := by
  classical
  exact univ.filter fun v => v ∈ H

omit [DecidableEq V] in
@[simp] theorem mem_subgroupVertices (H : AddSubgroup V) (v : V) :
    v ∈ subgroupVertices H ↔ v ∈ H := by
  classical
  simp [subgroupVertices]

theorem exists_subgroup_atom {G : SimpleGraph V} (hG : TranslationInvariant G)
    {k : ℕ} (hlow : BoundaryLowerBound G k) (h : ∃ A, IsAtom G k A) :
    ∃ H : AddSubgroup V, IsAtom G k (subgroupVertices H) := by
  classical
  obtain ⟨A, hA⟩ := h
  obtain ⟨a, ha⟩ := hA.1.1
  have hT := atom_translate hG hA (-a)
  have hz : 0 ∈ translate (-a) A := by simpa using ha
  let H := subgroupOfAtom hG hlow hT hz
  refine ⟨H, ?_⟩
  have hverts : subgroupVertices H = translate (-a) A := by
    ext v
    rw [mem_subgroupVertices]
    rfl
  rw [hverts]
  exact hT

theorem boundary_lower_of_subgroup_dominates {G : SimpleGraph V}
    (hG : TranslationInvariant G) {d : ℕ} (hdegree : (boundary G {0}).card = d)
    (hdom : ∀ H : AddSubgroup V, H ≠ ⊥ → exterior G (subgroupVertices H) = ∅) :
    BoundaryLowerBound G d := by
  classical
  intro A hA hE
  obtain ⟨k, hlow, hatom⟩ := exists_minimal_fragment G ⟨A, hA, hE⟩
  obtain ⟨H, hH⟩ := exists_subgroup_atom hG hlow hatom
  have hbot : H = ⊥ := by
    by_contra hn
    have hne := hH.1.2.1
    rw [hdom H hn] at hne
    exact not_nonempty_empty hne
  have hsingleton : subgroupVertices H = {0} := by
    ext v
    simp [hbot]
  have hkd : d = k := by
    have hc := hH.1.2.2
    rwa [hsingleton, hdegree] at hc
  rw [hkd]
  exact hlow A hA hE

end Translation

theorem induced_preconnected_of_boundary_lower {G : SimpleGraph V} {k : ℕ}
    (hlow : BoundaryLowerBound G k) (T : Finset V) (hT : T.card < k) :
    (G.induce (↑T : Set V)ᶜ).Preconnected := by
  classical
  let H := G.induce (↑T : Set V)ᶜ
  intro u v
  by_contra huv
  let A : Finset V := univ.filter fun a => ∃ ha : a ∉ T, H.Reachable u ⟨a, ha⟩
  have memA (a : V) : a ∈ A ↔ ∃ ha : a ∉ T, H.Reachable u ⟨a, ha⟩ := by
    simp [A]
  have hA : A.Nonempty := ⟨u.val, (memA _).mpr ⟨u.prop, SimpleGraph.Reachable.refl _⟩⟩
  have hE : (exterior G A).Nonempty := by
    refine ⟨v.val, mem_exterior.mpr ⟨?_, ?_⟩⟩
    · intro hvA
      obtain ⟨_, hreach⟩ := (memA _).mp hvA
      exact huv hreach
    · intro a ha hav
      obtain ⟨haT, hreach⟩ := (memA _).mp ha
      have hadj : H.Adj ⟨a, haT⟩ v := hav
      exact huv (hreach.trans hadj.reachable)
  have hsub : boundary G A ⊆ T := by
    intro b hb
    by_contra hbT
    obtain ⟨hbA, a, ha, hab⟩ := mem_boundary.mp hb
    obtain ⟨haT, hreach⟩ := (memA _).mp ha
    have hadj : H.Adj ⟨a, haT⟩ ⟨b, hbT⟩ := hab
    exact hbA ((memA _).mpr ⟨hbT, hreach.trans hadj.reachable⟩)
  exact (hlow A hA hE).not_gt ((card_le_card hsub).trans_lt hT)

theorem induced_connected_of_boundary_lower {G : SimpleGraph V} {k : ℕ}
    (hlow : BoundaryLowerBound G k) (hcard : k < Fintype.card V)
    (T : Finset V) (hT : T.card < k) : (G.induce (↑T : Set V)ᶜ).Connected := by
  classical
  have hproper : T ≠ univ := by intro h; rw [h, card_univ] at hT; omega
  have hex : ∃ v : V, v ∉ T := by
    by_contra hn
    apply hproper
    ext v
    simp only [mem_univ, iff_true]
    by_contra hv
    exact hn ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hex
  have : Nonempty ↥((↑T : Set V)ᶜ) := ⟨⟨v, by simpa using hv⟩⟩
  exact ⟨induced_preconnected_of_boundary_lower hlow T hT⟩

end CircularIndex.Connectivity
end

-- ===== from lean/Conjectures/CircularIndexSubgroups.lean =====
section
/-!
# Coset representatives for the connectivity proof

Lagrange's theorem puts `index(H) • 1` in every additive subgroup of a
finite cyclic group.  The remainder of a vertex modulo this index therefore
labels its coset.  Small generator representatives make the subgroup dominate
the graph.
-/

namespace CircularIndex.Connectivity

open Finset

variable {n : ℕ} [NeZero n]

theorem cyclic_subgroup_card_product (H : AddSubgroup (ZMod n)) :
    H.index * Nat.card H = n := by
  have hn : Nat.card (ZMod n) = n := by rw [Nat.card_eq_fintype_card, ZMod.card]
  simpa only [hn] using H.index_mul_card

theorem cyclic_subgroup_index_pos (H : AddSubgroup (ZMod n)) : 0 < H.index := by
  have h := cyclic_subgroup_card_product H
  have hn := NeZero.pos n
  by_contra hnot
  have hz : H.index = 0 := by omega
  rw [hz, zero_mul] at h
  omega

theorem cyclic_subgroup_card_ge_five (H : AddSubgroup (ZMod n)) (hH : H ≠ ⊥)
    (hodd : n % 2 = 1) (hthree : n % 3 ≠ 0) : 5 ≤ Nat.card H := by
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hone : Nat.card H ≠ 1 := fun h => hH (AddSubgroup.card_eq_one.mp h)
  have hprod := cyclic_subgroup_card_product H
  by_contra hsmall
  have hcases : Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 := by omega
  rcases hcases with hc | hc | hc <;> rw [hc] at hprod <;> omega

omit [NeZero n] in
theorem cyclic_subgroup_index_cast_mem (H : AddSubgroup (ZMod n)) :
    (H.index : ZMod n) ∈ H := by
  simpa using H.nsmul_index_mem (1 : ZMod n)

theorem cyclic_subgroup_remainder_mem (H : AddSubgroup (ZMod n)) (x : ZMod n) :
    x - ((x.val % H.index : ℕ) : ZMod n) ∈ H := by
  have hm := H.nsmul_mem (cyclic_subgroup_index_cast_mem H) (x.val / H.index)
  have hm' : (((x.val / H.index) * H.index : ℕ) : ZMod n) ∈ H := by
    simpa only [nsmul_eq_mul, Nat.cast_mul] using hm
  have hnat : x.val % H.index + (x.val / H.index) * H.index = x.val := by
    simpa only [Nat.mul_comm H.index] using Nat.mod_add_div x.val H.index
  have heq : ((x.val % H.index : ℕ) : ZMod n) +
      (((x.val / H.index) * H.index : ℕ) : ZMod n) = x := by
    rw [← Nat.cast_add, hnat, ZMod.natCast_zmod_val]
  have hsub : x - ((x.val % H.index : ℕ) : ZMod n) =
      (((x.val / H.index) * H.index : ℕ) : ZMod n) :=
    sub_eq_iff_eq_add.mpr (heq.symm.trans (add_comm _ _))
  rw [hsub]
  exact hm'

theorem subgroup_dominates_of_coset_steps {G : SimpleGraph (ZMod n)}
    (hG : TranslationInvariant G) (H : AddSubgroup (ZMod n))
    (hsteps : ∀ r : ℕ, 0 < r → r < H.index →
      ∃ s : ZMod n, s - (r : ZMod n) ∈ H ∧ G.Adj 0 s) :
    exterior G (subgroupVertices H) = ∅ := by
  classical
  suffices h : ∀ x, x ∉ exterior G (subgroupVertices H) by
    ext x
    simp [h x]
  intro x hx
  obtain ⟨hx, hno⟩ := mem_exterior.mp hx
  have hxH : x ∉ H := by simpa using hx
  let r := x.val % H.index
  have hrlt : r < H.index := Nat.mod_lt _ (cyclic_subgroup_index_pos H)
  have hrem : x - (r : ZMod n) ∈ H := cyclic_subgroup_remainder_mem H x
  have hrpos : 0 < r := by
    by_contra hn
    have hz : r = 0 := by omega
    apply hxH
    simpa only [hz, Nat.cast_zero, sub_zero] using hrem
  obtain ⟨s, hs, hadj⟩ := hsteps r hrpos hrlt
  have hy : x - s ∈ H := by
    have h := H.sub_mem hrem hs
    convert h using 1; abel
  have hadj' : G.Adj (x - s) x := by
    simpa only [add_zero, sub_add_cancel] using (hG (x - s) 0 s).mpr hadj
  exact hno (x - s) (by simpa using hy) hadj'

end CircularIndex.Connectivity
end

-- ===== from lean/Conjectures/CircularIndexBase.lean =====
section
/-!
# The base matchings for the upper-half circulant family

These definitions are the two base edge classes in Section 2.3 of
`results/circular-index-upper-half-circulants/PROOF.md`.  All bounds below
hold for every `g ≥ 2`; there is no finite parameter cutoff.

This module proves the arithmetic properties of the base classes.  Circular
edge coloring, its optimality, and vertex connectivity are separate obligations.
-/

namespace CircularIndex

def order (g : Nat) : Nat := 6 * g + 1

def BaseVertex (g ε x : Nat) : Prop :=
  x = ε ∨ (2 * g + 2 ≤ x ∧ x ≤ 4 * g)

def baseLeft (g ε j : Nat) : Nat :=
  if j = 0 then ε else 2 * g + 1 + j

def baseRight (g ε j : Nat) : Nat :=
  if j = 0 then (if ε = 0 then 4 * g else 3 * g + 1)
  else 4 * g + ε - j

def baseLength (g ε j : Nat) : Nat :=
  if j = 0 then (if ε = 0 then 2 * g + 1 else 3 * g)
  else 2 * g + ε - 1 - 2 * j

def AllowedLength (g s : Nat) : Prop :=
  (1 ≤ s ∧ s ≤ 2 * g - 2) ∨ s = 2 * g + 1 ∨ s = 3 * g

theorem baseLeft_mem (g ε j : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1) (hj : j < g) :
    BaseVertex g ε (baseLeft g ε j) := by
  simp only [BaseVertex, baseLeft]
  repeat' split <;> omega

theorem baseRight_mem (g ε j : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1) (hj : j < g) :
    BaseVertex g ε (baseRight g ε j) := by
  by_cases hj0 : j = 0 <;> by_cases he : ε = 0 <;>
    simp_all [BaseVertex, baseRight] <;> omega

theorem baseVertex_lt_order (g ε x : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hx : BaseVertex g ε x) : x < order g := by
  simp only [BaseVertex, order] at *
  omega

theorem baseLeft_injective (g ε j k : Nat) (_hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) (hk : k < g) (h : baseLeft g ε j = baseLeft g ε k) : j = k := by
  by_cases hj0 : j = 0 <;> by_cases hk0 : k = 0 <;>
    simp_all [baseLeft] <;> omega

theorem baseRight_injective (g ε j k : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) (hk : k < g) (h : baseRight g ε j = baseRight g ε k) : j = k := by
  by_cases hj0 : j = 0 <;> by_cases hk0 : k = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseRight] <;> omega

theorem baseLeft_ne_baseRight (g ε j k : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) (hk : k < g) : baseLeft g ε j ≠ baseRight g ε k := by
  by_cases hj0 : j = 0 <;> by_cases hk0 : k = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseLeft, baseRight] <;> omega

theorem base_endpoints_distinct (g ε j : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) : baseLeft g ε j ≠ baseRight g ε j :=
  baseLeft_ne_baseRight g ε j j hg hε hj hj

def baseEndpoint (g ε j : Nat) (side : Bool) : Nat :=
  if side then baseRight g ε j else baseLeft g ε j

theorem baseEndpoint_injective (g ε : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1) :
    Function.Injective (fun a : Fin g × Bool => baseEndpoint g ε a.1 a.2) := by
  rintro ⟨⟨j, hj⟩, side⟩ ⟨⟨k, hk⟩, side'⟩ h
  cases side <;> cases side' <;> simp only [baseEndpoint, Bool.false_eq_true,
    ↓reduceIte] at h
  · have he := baseLeft_injective g ε j k hg hε hj hk h
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true]
    exact he
  · exact False.elim (baseLeft_ne_baseRight g ε j k hg hε hj hk h)
  · exact False.elim (baseLeft_ne_baseRight g ε k j hg hε hk hj h.symm)
  · have he := baseRight_injective g ε j k hg hε hj hk h
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true]
    exact he

theorem baseLength_bounds (g ε j : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) : 1 ≤ baseLength g ε j ∧ baseLength g ε j ≤ 3 * g := by
  by_cases hj0 : j = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseLength] <;> omega

theorem baseLength_allowed (g ε j : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) : AllowedLength g (baseLength g ε j) := by
  by_cases hj0 : j = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseLength, AllowedLength] <;> omega

theorem baseLength_injective (g ε η j k : Nat) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hj : j < g) (hk : k < g)
    (h : baseLength g ε j = baseLength g η k) : ε = η ∧ j = k := by
  by_cases hj0 : j = 0 <;> by_cases hk0 : k = 0 <;>
    by_cases he : ε = 0 <;> by_cases ht : η = 0 <;>
    simp_all [baseLength] <;> omega

theorem baseLength_surjective (g s : Nat) (hg : 2 ≤ g) (hs : AllowedLength g s) :
    ∃ ε ≤ 1, ∃ j < g, baseLength g ε j = s := by
  rcases hs with hs | hs | hs
  · by_cases h : s % 2 = 0
    · refine ⟨1, by omega, g - s / 2, by omega, ?_⟩
      have hj : g - s / 2 ≠ 0 := by omega
      simp only [baseLength, hj, ↓reduceIte]
      omega
    · refine ⟨0, by omega, g - (s + 1) / 2, by omega, ?_⟩
      have hj : g - (s + 1) / 2 ≠ 0 := by omega
      simp only [baseLength, hj, ↓reduceIte]
      omega
  · refine ⟨0, by omega, 0, by omega, ?_⟩
    simp [baseLength, hs]
  · refine ⟨1, by omega, 0, by omega, ?_⟩
    simp [baseLength, hs]

theorem base_oriented_difference (g ε j : Nat) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hj : j < g) :
    baseLeft g ε j + baseLength g ε j = baseRight g ε j ∨
      baseRight g ε j + baseLength g ε j = baseLeft g ε j + order g := by
  by_cases hj0 : j = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseLeft, baseRight, baseLength, order] <;> omega

/-! The four disjointness checks C1--C4 of the written proof. -/

theorem baseVertex_shift_two_g (g ε η x y : Nat) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hx : BaseVertex g ε x) (hy : BaseVertex g η y) :
    x ≠ (y + 2 * g) % order g := by
  have hylt : y + 2 * g < order g := by
    simp only [BaseVertex, order] at *
    omega
  rw [Nat.mod_eq_of_lt hylt]
  simp only [BaseVertex] at *
  omega

theorem baseVertex_shift_two_g_succ (g x y : Nat) (hg : 2 ≤ g)
    (hx : BaseVertex g 1 x) (hy : BaseVertex g 0 y) :
    x ≠ (y + (2 * g + 1)) % order g := by
  have hyle : y + (2 * g + 1) ≤ order g := by
    simp only [BaseVertex, order] at *
    omega
  rcases Nat.lt_or_eq_of_le hyle with hylt | hyeq
  · rw [Nat.mod_eq_of_lt hylt]
    simp only [BaseVertex] at *
    omega
  · rw [hyeq, Nat.mod_self]
    simp only [BaseVertex] at hx
    omega

theorem inverse_three_identity (g : Nat) : 3 * (4 * g + 1) = 2 * order g + 1 := by
  simp only [order]
  omega

theorem inverse_three (g : Nat) (hg : 2 ≤ g) :
    (3 * (4 * g + 1)) % (2 * order g) = 1 := by
  rw [inverse_three_identity]
  have h : 1 < 2 * order g := by simp only [order]; omega
  simp only [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt h]

theorem order_odd (g : Nat) : order g % 2 = 1 := by
  simp only [order]
  omega

theorem order_not_dvd_three (g : Nat) : order g % 3 = 1 := by
  simp only [order]
  omega

end CircularIndex
end

-- ===== from lean/Conjectures/CircularIndexCirculant.lean =====
section
/-!
# Literal circulants and their edge parameterization

The graph in this file has vertices `ZMod (6*g+1)` and exactly the connection
lengths `1,...,2*g-2,2*g+1,3*g`.  The arithmetic base-class model is linked to
these actual undirected edges, rather than used as a substitute for the graph.
-/

namespace CircularIndex

instance order_neZero (g : ℕ) : NeZero (order g) := ⟨by simp [order]⟩

def graph (g : ℕ) : SimpleGraph (ZMod (order g)) where
  Adj x y := x ≠ y ∧ ∃ s : ℕ, AllowedLength g s ∧
    (y = x + (s : ZMod (order g)) ∨ x = y + (s : ZMod (order g)))
  symm := ⟨by
    rintro x y ⟨hne, s, hs, hxy | hyx⟩
    · exact ⟨hne.symm, s, hs, Or.inr hxy⟩
    · exact ⟨hne.symm, s, hs, Or.inl hyx⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

theorem allowedLength_bounds (g s : ℕ) (hg : 2 ≤ g) (hs : AllowedLength g s) :
    1 ≤ s ∧ s ≤ 3 * g := by
  simp only [AllowedLength] at hs
  omega

theorem natCast_injective_below (n a b : ℕ) (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using hv

theorem length_cast_ne_zero (g s : ℕ) (hg : 2 ≤ g) (hs : AllowedLength g s) :
    (s : ZMod (order g)) ≠ 0 := by
  obtain ⟨hspos, hsle⟩ := allowedLength_bounds g s hg hs
  have hslt : s < order g := by simp only [order]; omega
  have hzero : 0 < order g := by simp only [order]; omega
  intro h
  have he := natCast_injective_below (order g) s 0 hslt hzero h
  omega

def lengthEdge (g s : ℕ) (x : ZMod (order g)) : Sym2 (ZMod (order g)) :=
  s(x, x + (s : ZMod (order g)))

theorem lengthEdge_mem (g s : ℕ) (hg : 2 ≤ g) (hs : AllowedLength g s)
    (x : ZMod (order g)) : lengthEdge g s x ∈ (graph g).edgeSet := by
  change (graph g).Adj x (x + (s : ZMod (order g)))
  refine ⟨?_, s, hs, Or.inl rfl⟩
  intro h
  apply length_cast_ne_zero g s hg hs
  exact add_left_cancel (show x + (s : ZMod (order g)) = x + 0 by simpa using h.symm)

theorem lengthEdge_injective (g s t : ℕ) (hg : 2 ≤ g)
    (hs : AllowedLength g s) (ht : AllowedLength g t)
    (x y : ZMod (order g)) (h : lengthEdge g s x = lengthEdge g t y) :
    s = t ∧ x = y := by
  obtain ⟨hspos, hsle⟩ := allowedLength_bounds g s hg hs
  obtain ⟨htpos, htle⟩ := allowedLength_bounds g t hg ht
  have hslt : s < order g := by simp only [order]; omega
  have htlt : t < order g := by simp only [order]; omega
  rcases Sym2.eq_iff.mp h with ⟨hxy, hst⟩ | ⟨hxt, hys⟩
  · refine ⟨?_, hxy⟩
    rw [hxy] at hst
    exact natCast_injective_below (order g) s t hslt htlt (add_left_cancel hst)
  · have hsum : ((s + t : ℕ) : ZMod (order g)) = 0 := by
      have : x + ((s : ZMod (order g)) + (t : ZMod (order g))) = x := by
        calc
          x + ((s : ZMod (order g)) + (t : ZMod (order g))) =
              (x + (s : ZMod (order g))) + (t : ZMod (order g)) := by ac_rfl
          _ = y + (t : ZMod (order g)) := by rw [hys]
          _ = x := hxt.symm
      simpa only [Nat.cast_add] using
        (add_left_cancel (show x + ((s : ZMod (order g)) + (t : ZMod (order g))) = x + 0 by
          simpa using this))
    have hstlt : s + t < order g := by simp only [order]; omega
    have hzero : 0 < order g := by simp only [order]; omega
    have he := natCast_injective_below (order g) (s + t) 0 hstlt hzero hsum
    omega

theorem edge_exists_length (g : ℕ) (_hg : 2 ≤ g) (e : (graph g).edgeSet) :
    ∃ s : ℕ, AllowedLength g s ∧ ∃ x : ZMod (order g), lengthEdge g s x = e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    rcases he with ⟨_, s, hs, hxy | hyx⟩
    · exact ⟨s, hs, x, Sym2.eq_iff.mpr (Or.inl ⟨rfl, hxy.symm⟩)⟩
    · exact ⟨s, hs, y, Sym2.eq_iff.mpr (Or.inr ⟨rfl, hyx.symm⟩)⟩

def baseStart (g ε j : ℕ) : ℕ :=
  if j = 0 ∧ ε = 0 then baseRight g ε j else baseLeft g ε j

theorem baseStart_length_pair (g ε j : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hj : j < g) :
    s((baseStart g ε j : ZMod (order g)),
        (baseStart g ε j : ZMod (order g)) + (baseLength g ε j : ZMod (order g))) =
      s((baseLeft g ε j : ZMod (order g)), (baseRight g ε j : ZMod (order g))) := by
  by_cases h : j = 0 ∧ ε = 0
  · rcases h with ⟨rfl, rfl⟩
    have he : (4 * g : ℕ) + (2 * g + 1) = order g := by simp [order]; omega
    have hz : ((4 * g : ℕ) : ZMod (order g)) + ((2 * g + 1 : ℕ) : ZMod (order g)) = 0 := by
      rw [← Nat.cast_add, he]
      exact ZMod.natCast_self _
    simp only [baseStart, baseLeft, baseRight, baseLength, ↓reduceIte, and_self, Nat.cast_zero]
    rw [hz]
    exact Sym2.eq_swap
  · have he : baseLeft g ε j + baseLength g ε j = baseRight g ε j := by
      simp only [baseLeft, baseLength, baseRight]
      split_ifs <;> omega
    simp only [baseStart, h, ↓reduceIte]
    rw [← Nat.cast_add, he]

def translatedBaseEdge (g ε j : ℕ) (i : ZMod (order g)) : Sym2 (ZMod (order g)) :=
  s(i + (baseLeft g ε j : ZMod (order g)), i + (baseRight g ε j : ZMod (order g)))

theorem translatedBaseEdge_eq_lengthEdge (g ε j : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hj : j < g) (i : ZMod (order g)) :
    translatedBaseEdge g ε j i = lengthEdge g (baseLength g ε j)
      (i + (baseStart g ε j : ZMod (order g))) := by
  have hp := congrArg (Sym2.map (fun x : ZMod (order g) => i + x))
    (baseStart_length_pair g ε j hg hε hj)
  simpa only [Sym2.map_mk, translatedBaseEdge, lengthEdge, add_assoc] using hp.symm

theorem translatedBaseEdge_mem (g ε j : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hj : j < g) (i : ZMod (order g)) :
    translatedBaseEdge g ε j i ∈ (graph g).edgeSet := by
  rw [translatedBaseEdge_eq_lengthEdge g ε j hg hε hj]
  exact lengthEdge_mem g (baseLength g ε j) hg (baseLength_allowed g ε j hg hε hj) _

theorem translatedBaseEdge_injective (g ε η j k : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hj : j < g) (hk : k < g)
    (x y : ZMod (order g))
    (h : translatedBaseEdge g ε j x = translatedBaseEdge g η k y) :
    ε = η ∧ j = k ∧ x = y := by
  rw [translatedBaseEdge_eq_lengthEdge g ε j hg hε hj,
    translatedBaseEdge_eq_lengthEdge g η k hg hη hk] at h
  obtain ⟨hl, hx⟩ := lengthEdge_injective g (baseLength g ε j) (baseLength g η k) hg
    (baseLength_allowed g ε j hg hε hj) (baseLength_allowed g η k hg hη hk) _ _ h
  obtain ⟨he, hjk⟩ := baseLength_injective g ε η j k hg hε hη hj hk hl
  subst η
  subst k
  exact ⟨rfl, rfl, add_right_cancel hx⟩

theorem translatedBaseEdge_surjective (g : ℕ) (hg : 2 ≤ g) (e : (graph g).edgeSet) :
    ∃ ε ≤ 1, ∃ j < g, ∃ x : ZMod (order g), translatedBaseEdge g ε j x = e.val := by
  obtain ⟨s, hs, y, hy⟩ := edge_exists_length g hg e
  obtain ⟨ε, hε, j, hj, hlen⟩ := baseLength_surjective g s hg hs
  refine ⟨ε, hε, j, hj, y - (baseStart g ε j : ZMod (order g)), ?_⟩
  rw [translatedBaseEdge_eq_lengthEdge g ε j hg hε hj, sub_add_cancel, hlen]
  exact hy

abbrev EdgeParam (g : ℕ) := Fin 2 × Fin g × ZMod (order g)

def edgeParamMap (g : ℕ) (hg : 2 ≤ g) (a : EdgeParam g) : (graph g).edgeSet :=
  ⟨translatedBaseEdge g a.1 a.2.1 a.2.2,
    translatedBaseEdge_mem g a.1 a.2.1 hg (by omega) a.2.1.isLt a.2.2⟩

theorem edgeParamMap_bijective (g : ℕ) (hg : 2 ≤ g) :
    Function.Bijective (edgeParamMap g hg) := by
  constructor
  · rintro ⟨ε, j, x⟩ ⟨η, k, y⟩ h
    have hh := congrArg Subtype.val h
    obtain ⟨he, hj, hx⟩ := translatedBaseEdge_injective g ε η j k hg
      (by omega) (by omega) j.isLt k.isLt x y hh
    have he' : ε = η := Fin.ext he
    have hj' : j = k := Fin.ext hj
    subst η
    subst k
    subst y
    rfl
  · intro e
    obtain ⟨ε, hε, j, hj, x, hx⟩ := translatedBaseEdge_surjective g hg e
    refine ⟨⟨⟨ε, by omega⟩, ⟨j, hj⟩, x⟩, ?_⟩
    exact Subtype.ext hx

noncomputable def edgeEquiv (g : ℕ) (hg : 2 ≤ g) : EdgeParam g ≃ (graph g).edgeSet :=
  Equiv.ofBijective (edgeParamMap g hg) (edgeParamMap_bijective g hg)

theorem card_edges (g : ℕ) (hg : 2 ≤ g) :
    Nat.card (graph g).edgeSet = 2 * g * order g := by
  rw [← Nat.card_congr (edgeEquiv g hg)]
  simp [EdgeParam, Nat.card_eq_fintype_card, ZMod.card, Nat.mul_assoc]

end CircularIndex
end

-- ===== from lean/Conjectures/CircularIndexDegree.lean =====
section
/-!
# Regularity of the circulant family

Translations are literal graph automorphisms.  Their degrees are equal;
the edge-set equivalence and the handshaking identity determine the degree.
-/

namespace CircularIndex

noncomputable instance graphDecidableAdj (g : ℕ) : DecidableRel (graph g).Adj :=
  fun _ _ => Classical.propDecidable _

theorem translate_adj_iff (g : ℕ) (x y t : ZMod (order g)) :
    (graph g).Adj (x + t) (y + t) ↔ (graph g).Adj x y := by
  constructor
  · rintro ⟨hne, s, hs, h | h⟩
    · refine ⟨fun hxy => hne (congrArg (fun z => z + t) hxy), s, hs, Or.inl ?_⟩
      apply add_right_cancel (b := t)
      calc
        y + t = (x + t) + (s : ZMod (order g)) := h
        _ = (x + (s : ZMod (order g))) + t := by abel
    · refine ⟨fun hxy => hne (congrArg (fun z => z + t) hxy), s, hs, Or.inr ?_⟩
      apply add_right_cancel (b := t)
      calc
        x + t = (y + t) + (s : ZMod (order g)) := h
        _ = (y + (s : ZMod (order g))) + t := by abel
  · rintro ⟨hne, s, hs, h | h⟩
    · refine ⟨fun hxy => hne (add_right_cancel hxy), s, hs, Or.inl ?_⟩
      rw [h]
      abel
    · refine ⟨fun hxy => hne (add_right_cancel hxy), s, hs, Or.inr ?_⟩
      rw [h]
      abel

def translationIso (g : ℕ) (t : ZMod (order g)) : graph g ≃g graph g where
  toFun x := x + t
  invFun x := x - t
  left_inv x := by change x + t - t = x; exact add_sub_cancel_right x t
  right_inv x := by change x - t + t = x; exact sub_add_cancel x t
  map_rel_iff' := by intro x y; exact translate_adj_iff g x y t

theorem degree_eq_degree_zero (g : ℕ) (x : ZMod (order g)) :
    (graph g).degree x = (graph g).degree 0 := by
  have h := Nat.card_congr ((translationIso g x).mapNeighborSet (0 : ZMod (order g)))
  change Nat.card ((graph g).neighborSet 0) = Nat.card ((graph g).neighborSet (0 + x)) at h
  simp only [zero_add] at h
  simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] using h.symm

theorem circulant_regular (g : ℕ) (hg : 2 ≤ g) : (graph g).IsRegularOfDegree (4 * g) := by
  classical
  have he : (graph g).edgeFinset.card = 2 * g * order g := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
    exact card_edges g hg
  have hsum := (graph g).sum_degrees_eq_twice_card_edges
  have hc : ∑ x : ZMod (order g), (graph g).degree x = order g * (graph g).degree 0 := by
    simp_rw [degree_eq_degree_zero g]
    simp [ZMod.card]
  rw [hc, he] at hsum
  have heq : order g * (graph g).degree 0 = order g * (4 * g) := by
    rw [hsum]
    ring
  have hd : (graph g).degree 0 = 4 * g :=
    Nat.eq_of_mul_eq_mul_left (by simp [order] : 0 < order g) heq
  intro x
  rw [degree_eq_degree_zero g x, hd]

theorem circulant_degree (g : ℕ) (hg : 2 ≤ g) (x : ZMod (order g)) :
    (graph g).degree x = 4 * g := circulant_regular g hg x

end CircularIndex
end

-- ===== from lean/Conjectures/CircularIndexClassArithmetic.lean =====
section
/-!
# Translation arithmetic for the circulant color classes

Classes are indexed by `2*i + ε`.  The inverse of multiplication by three
on their cyclic index set gives the two shifts tested in this module.
-/

namespace CircularIndex

theorem mod_eq_alternatives (n a b : Nat) (_hn : 0 < n) (ha : a < 2 * n)
    (hb : b < n) (h : a % n = b) : a = b ∨ a = b + n := by
  by_cases hal : a < n
  · rw [Nat.mod_eq_of_lt hal] at h
    exact Or.inl h
  · have han : n ≤ a := by omega
    have has : a - n < n := by omega
    rw [Nat.mod_eq_sub_mod han, Nat.mod_eq_of_lt has] at h
    omega

theorem mod_eq_of_alternatives (n a b : Nat) (hb : b < n)
    (h : a = b ∨ a = b + n) : a % n = b := by
  rcases h with h | h
  · rw [h, Nat.mod_eq_of_lt hb]
  · rw [h, Nat.add_mod, Nat.mod_self, Nat.add_zero,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb]

def classIndex (ε i : Nat) : Nat := 2 * i + ε

theorem classIndex_lt (g ε i : Nat) (hε : ε ≤ 1) (hi : i < order g) :
    classIndex ε i < 2 * order g := by
  simp only [classIndex]
  omega

theorem classIndex_injective (ε η i k : Nat) (hε : ε ≤ 1) (hη : η ≤ 1)
    (h : classIndex ε i = classIndex η k) : ε = η ∧ i = k := by
  simp only [classIndex] at h
  omega

theorem class_shift_one (g ε η i k : Nat) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hi : i < order g) (hk : k < order g)
    (h : classIndex η k = (classIndex ε i + (4 * g + 1)) % (2 * order g)) :
    ε + η = 1 ∧ k = (i + 2 * g + ε) % order g := by
  have hn : 0 < 2 * order g := by simp only [order]; omega
  have ha : classIndex ε i + (4 * g + 1) < 2 * (2 * order g) := by
    simp only [classIndex, order] at *
    omega
  have hb := classIndex_lt g η k hη hk
  have hc := mod_eq_alternatives (2 * order g)
    (classIndex ε i + (4 * g + 1)) (classIndex η k) hn ha hb h.symm
  have hpar : ε + η = 1 := by
    simp only [classIndex, order] at hc hi hk
    omega
  refine ⟨hpar, ?_⟩
  apply Eq.symm
  apply mod_eq_of_alternatives (order g) (i + 2 * g + ε) k hk
  simp only [classIndex] at hc
  omega

theorem class_shift_two (g ε η i k : Nat) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hi : i < order g) (hk : k < order g)
    (h : classIndex η k = (classIndex ε i + (8 * g + 2)) % (2 * order g)) :
    ε = η ∧ k = (i + (4 * g + 1)) % order g := by
  have hn : 0 < 2 * order g := by simp only [order]; omega
  have ha : classIndex ε i + (8 * g + 2) < 2 * (2 * order g) := by
    simp only [classIndex, order] at *
    omega
  have hb := classIndex_lt g η k hη hk
  have hc := mod_eq_alternatives (2 * order g)
    (classIndex ε i + (8 * g + 2)) (classIndex η k) hn ha hb h.symm
  have hpar : ε = η := by
    simp only [classIndex] at hc
    omega
  refine ⟨hpar, ?_⟩
  apply Eq.symm
  apply mod_eq_of_alternatives (order g) (i + (4 * g + 1)) k hk
  simp only [classIndex] at hc
  omega

end CircularIndex
end

-- ===== from lean/Conjectures/CircularIndexColoring.lean =====
section
/-!
# The circular coloring of the literal circulant

The color of translated base class `(ε,i)` is `3*(2*i+ε)` modulo twice
the number of vertices.  The shift lemmas link consecutive colors to the
four disjointness checks of the written proof.
-/

namespace CircularIndex

instance colorOrder_neZero (g : ℕ) : NeZero (2 * order g) := ⟨by simp [order]⟩

def classColor (g ε : ℕ) (i : ZMod (order g)) : ZMod (2 * order g) :=
  3 * (classIndex ε i.val : ZMod (2 * order g))

theorem inverse_three_zmod (g : ℕ) :
    (4 * g + 1 : ℕ) * (3 : ZMod (2 * order g)) = 1 := by
  calc
    (4 * g + 1 : ℕ) * (3 : ZMod (2 * order g)) =
        ((3 * (4 * g + 1) : ℕ) : ZMod (2 * order g)) := by push_cast; ring
    _ = ((2 * order g + 1 : ℕ) : ZMod (2 * order g)) :=
      congrArg (fun k : ℕ => (k : ZMod (2 * order g))) (inverse_three_identity g)
    _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]

theorem classColor_injective (g ε η : ℕ) (hε : ε ≤ 1) (hη : η ≤ 1)
    (i k : ZMod (order g)) (h : classColor g ε i = classColor g η k) :
    ε = η ∧ i = k := by
  have hh := congrArg (fun z : ZMod (2 * order g) => (4 * g + 1 : ℕ) * z) h
  simp only [classColor, ← mul_assoc, inverse_three_zmod, one_mul] at hh
  have hv := natCast_injective_below (2 * order g) (classIndex ε i.val)
    (classIndex η k.val) (classIndex_lt g ε i.val hε (ZMod.val_lt i))
    (classIndex_lt g η k.val hη (ZMod.val_lt k)) hh
  obtain ⟨he, hi⟩ := classIndex_injective ε η i.val k.val hε hη hv
  exact ⟨he, ZMod.val_injective (order g) hi⟩

theorem classColor_add_one_shift (g ε η : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (i k : ZMod (order g))
    (h : classColor g η k = classColor g ε i + 1) :
    ε + η = 1 ∧ k = i + ((2 * g + ε : ℕ) : ZMod (order g)) := by
  have hh := congrArg (fun z : ZMod (2 * order g) => (4 * g + 1 : ℕ) * z) h
  simp only [classColor, mul_add, ← mul_assoc, inverse_three_zmod, one_mul, mul_one] at hh
  have hv := congrArg ZMod.val hh
  rw [← Nat.cast_add] at hv
  rw [ZMod.val_natCast_of_lt (classIndex_lt g η k.val hη (ZMod.val_lt k)),
    ZMod.val_natCast] at hv
  obtain ⟨hp, hk⟩ := class_shift_one g ε η i.val k.val hg hε hη
    (ZMod.val_lt i) (ZMod.val_lt k) hv
  refine ⟨hp, ?_⟩
  have hc := congrArg (fun a : ℕ => (a : ZMod (order g))) hk
  simpa only [ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add, add_assoc] using hc

theorem classColor_add_two_shift (g ε η : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (i k : ZMod (order g))
    (h : classColor g η k = classColor g ε i + 2) :
    ε = η ∧ k = i + ((4 * g + 1 : ℕ) : ZMod (order g)) := by
  have hh := congrArg (fun z : ZMod (2 * order g) => (4 * g + 1 : ℕ) * z) h
  simp only [classColor, mul_add, ← mul_assoc, inverse_three_zmod, one_mul] at hh
  have he : ((4 * g + 1 : ℕ) : ZMod (2 * order g)) * 2 =
      ((8 * g + 2 : ℕ) : ZMod (2 * order g)) := by push_cast; ring
  rw [he, ← Nat.cast_add] at hh
  have hv := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (classIndex_lt g η k.val hη (ZMod.val_lt k)),
    ZMod.val_natCast] at hv
  obtain ⟨hp, hk⟩ := class_shift_two g ε η i.val k.val hg hε hη
    (ZMod.val_lt i) (ZMod.val_lt k) hv
  refine ⟨hp, ?_⟩
  have hc := congrArg (fun a : ℕ => (a : ZMod (order g))) hk
  simpa only [ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add] using hc

theorem baseVertex_cast_shift_two_g (g ε η x y : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hx : BaseVertex g ε x) (hy : BaseVertex g η y) :
    (x : ZMod (order g)) ≠ (y : ZMod (order g)) + ((2 * g : ℕ) : ZMod (order g)) := by
  intro h
  rw [← Nat.cast_add] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (baseVertex_lt_order g ε x hg hε hx),
    ZMod.val_natCast] at hv
  exact baseVertex_shift_two_g g ε η x y hg hε hη hx hy hv

theorem baseVertex_cast_shift_two_g_succ (g x y : ℕ) (hg : 2 ≤ g)
    (hx : BaseVertex g 1 x) (hy : BaseVertex g 0 y) :
    (x : ZMod (order g)) ≠ (y : ZMod (order g)) + ((2 * g + 1 : ℕ) : ZMod (order g)) := by
  intro h
  rw [← Nat.cast_add] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (baseVertex_lt_order g 1 x hg (by omega) hx),
    ZMod.val_natCast] at hv
  exact baseVertex_shift_two_g_succ g x y hg hx hy hv

theorem common_vertex_not_next_color (g ε η x y : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hx : BaseVertex g ε x) (hy : BaseVertex g η y)
    (i k : ZMod (order g)) (hv : i + (x : ZMod (order g)) = k + (y : ZMod (order g))) :
    classColor g η k ≠ classColor g ε i + 1 := by
  intro h
  obtain ⟨hp, hk⟩ := classColor_add_one_shift g ε η hg hε hη i k h
  rw [hk, add_assoc] at hv
  have hv' := add_left_cancel hv
  by_cases he : ε = 0
  · have hη' : η = 1 := by omega
    subst ε
    subst η
    exact baseVertex_cast_shift_two_g g 0 1 x y hg (by omega) (by omega) hx hy
      (by simpa [add_comm] using hv')
  · have he' : ε = 1 := by omega
    have hη' : η = 0 := by omega
    subst ε
    subst η
    exact baseVertex_cast_shift_two_g_succ g x y hg hx hy (by simpa only [add_comm] using hv')

theorem common_vertex_not_second_color (g ε η x y : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hx : BaseVertex g ε x) (hy : BaseVertex g η y)
    (i k : ZMod (order g)) (hv : i + (x : ZMod (order g)) = k + (y : ZMod (order g))) :
    classColor g η k ≠ classColor g ε i + 2 := by
  intro h
  obtain ⟨_, hk⟩ := classColor_add_two_shift g ε η hg hε hη i k h
  rw [hk, add_assoc] at hv
  have hv' := add_left_cancel hv
  have hs : ((4 * g + 1 : ℕ) : ZMod (order g)) + ((2 * g : ℕ) : ZMod (order g)) = 0 := by
    rw [← Nat.cast_add]
    have he : (4 * g + 1) + 2 * g = order g := by simp [order]; omega
    rw [he]
    exact ZMod.natCast_self _
  apply baseVertex_cast_shift_two_g g η ε y x hg hη hε hy hx
  rw [hv']
  linear_combination -hs

theorem baseEndpoint_mem (g ε j : ℕ) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) (side : Bool) : BaseVertex g ε (baseEndpoint g ε j side) := by
  cases side
  · exact baseLeft_mem g ε j hg hε hj
  · exact baseRight_mem g ε j hg hε hj

theorem mem_translatedBaseEdge_iff (g ε j : ℕ) (i v : ZMod (order g)) :
    v ∈ translatedBaseEdge g ε j i ↔
      ∃ side : Bool, v = i + (baseEndpoint g ε j side : ZMod (order g)) := by
  constructor
  · intro h
    rcases Sym2.mem_iff.mp h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨side, h⟩
    cases side
    · exact Sym2.mem_iff.mpr (Or.inl h)
    · exact Sym2.mem_iff.mpr (Or.inr h)

theorem common_vertex_same_color_params (g : ℕ) (hg : 2 ≤ g)
    (a b : EdgeParam g) (v : ZMod (order g))
    (ha : v ∈ translatedBaseEdge g a.1 a.2.1 a.2.2)
    (hb : v ∈ translatedBaseEdge g b.1 b.2.1 b.2.2)
    (hc : classColor g a.1 a.2.2 = classColor g b.1 b.2.2) : a = b := by
  rcases a with ⟨ε, j, i⟩
  rcases b with ⟨η, k, t⟩
  obtain ⟨he, hi⟩ := classColor_injective g ε η (by omega) (by omega) i t hc
  have hef : ε = η := Fin.ext he
  subst η
  subst t
  obtain ⟨side, hs⟩ := (mem_translatedBaseEdge_iff g ε j i v).mp ha
  obtain ⟨side', hs'⟩ := (mem_translatedBaseEdge_iff g ε k i v).mp hb
  have hcast := add_left_cancel (hs.symm.trans hs')
  have heq := natCast_injective_below (order g)
    (baseEndpoint g ε j side) (baseEndpoint g ε k side')
    (baseVertex_lt_order g ε _ hg (by omega) (baseEndpoint_mem g ε j hg (by omega) j.isLt side))
    (baseVertex_lt_order g ε _ hg (by omega) (baseEndpoint_mem g ε k hg (by omega) k.isLt side')) hcast
  have heqp := baseEndpoint_injective g ε hg (by omega) (a₁ := (j, side))
    (a₂ := (k, side')) heq
  have hj : j = k := congrArg Prod.fst heqp
  subst k
  rfl

theorem paramColor_separated (g : ℕ) (hg : 2 ≤ g) (a b : EdgeParam g)
    (hab : a ≠ b) (v : ZMod (order g))
    (ha : v ∈ translatedBaseEdge g a.1 a.2.1 a.2.2)
    (hb : v ∈ translatedBaseEdge g b.1 b.2.1 b.2.2) :
    3 ≤ (classColor g b.1 b.2.2 - classColor g a.1 a.2.2).val := by
  obtain ⟨side, hs⟩ := (mem_translatedBaseEdge_iff g a.1 a.2.1 a.2.2 v).mp ha
  obtain ⟨side', hs'⟩ := (mem_translatedBaseEdge_iff g b.1 b.2.1 b.2.2 v).mp hb
  have hv := hs.symm.trans hs'
  have hma := baseEndpoint_mem g a.1 a.2.1 hg (by omega) a.2.1.isLt side
  have hmb := baseEndpoint_mem g b.1 b.2.1 hg (by omega) b.2.1.isLt side'
  let d := classColor g b.1 b.2.2 - classColor g a.1 a.2.2
  have hc : classColor g b.1 b.2.2 = classColor g a.1 a.2.2 + (d.val : ZMod (2 * order g)) := by
    rw [ZMod.natCast_zmod_val]
    dsimp [d]
    abel
  by_contra hn
  have hd : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 := by dsimp [d]; omega
  rcases hd with hd | hd | hd
  · rw [hd, Nat.cast_zero, add_zero] at hc
    exact hab (common_vertex_same_color_params g hg a b v ha hb hc.symm)
  · rw [hd, Nat.cast_one] at hc
    exact common_vertex_not_next_color g a.1 b.1 _ _ hg (by omega) (by omega)
      hma hmb a.2.2 b.2.2 hv hc
  · rw [hd, Nat.cast_ofNat] at hc
    exact common_vertex_not_second_color g a.1 b.1 _ _ hg (by omega) (by omega)
      hma hmb a.2.2 b.2.2 hv hc

/-- Directed modular separation.  Applying `separated` in both orders gives
the usual circular distance bound. -/
structure IntegerCircularEdgeColoring {V : Type*} (G : SimpleGraph V) (p q : ℕ) where
  colors : G.edgeSet → ZMod p
  separated : ∀ (e f : G.edgeSet), e ≠ f →
    (∃ v : V, v ∈ e.val ∧ v ∈ f.val) → q ≤ (colors f - colors e).val

noncomputable def circulantColoring (g : ℕ) (hg : 2 ≤ g) :
    IntegerCircularEdgeColoring (graph g) (2 * order g) 3 where
  colors e := let a := (edgeEquiv g hg).symm e; classColor g a.1 a.2.2
  separated e f hef hv := by
    obtain ⟨v, he, hf⟩ := hv
    let a := (edgeEquiv g hg).symm e
    let b := (edgeEquiv g hg).symm f
    have hae : edgeParamMap g hg a = e := (edgeEquiv g hg).apply_symm_apply e
    have hbf : edgeParamMap g hg b = f := (edgeEquiv g hg).apply_symm_apply f
    apply paramColor_separated g hg a b (fun h => hef (by rw [← hae, ← hbf, h])) v
    · change v ∈ (edgeParamMap g hg a).val
      rw [hae]
      exact he
    · change v ∈ (edgeParamMap g hg b).val
      rw [hbf]
      exact hf

theorem circulant_has_integerCircularEdgeColoring (g : ℕ) (hg : 2 ≤ g) :
    Nonempty (IntegerCircularEdgeColoring (graph g) (2 * order g) 3) :=
  ⟨circulantColoring g hg⟩

end CircularIndex
end

-- ===== from lean/Conjectures/CircularIndexCounting.lean =====
section
/-!
# Counting windows in a circular edge coloring

The lower bound is proved by counting all pairs consisting of an edge and
a length-`q` color window containing its color.  Each window is a matching,
so at most half the vertices can support its edges.
-/

namespace CircularIndex

noncomputable def edgeEndpoint {V : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) (side : Bool) : V :=
  if side then e.val.out.2 else e.val.out.1

theorem edgeEndpoint_mem {V : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) (side : Bool) : edgeEndpoint e side ∈ e.val := by
  cases side
  · exact Sym2.out_fst_mem e.val
  · exact Sym2.out_snd_mem e.val

theorem edgeEndpoint_injective {V : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) : Function.Injective (edgeEndpoint e) := by
  have hne : e.val.out.1 ≠ e.val.out.2 := by
    intro h
    apply G.not_isDiag_of_mem_edgeSet e.property
    rw [← Sym2.mk_fst_out_snd_out e.val, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  intro a b h
  cases a <;> cases b
  · rfl
  · exact False.elim (hne h)
  · exact False.elim (hne h.symm)
  · rfl

theorem matching_card_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : Finset G.edgeSet)
    (hM : ∀ e ∈ M, ∀ f ∈ M, (∃ v : V, v ∈ e.val ∧ v ∈ f.val) → e = f) :
    2 * M.card ≤ Fintype.card V := by
  classical
  let endpoint : {e // e ∈ M} × Bool → V := fun a => edgeEndpoint a.1.val a.2
  have hinj : Function.Injective endpoint := by
    rintro ⟨⟨e, he⟩, a⟩ ⟨⟨f, hf⟩, b⟩ h
    have hfm : edgeEndpoint e a ∈ f.val := by
      rw [show edgeEndpoint e a = edgeEndpoint f b from h]
      exact edgeEndpoint_mem f b
    have hef : e = f := hM e he f hf ⟨edgeEndpoint e a,
      edgeEndpoint_mem e a, hfm⟩
    subst f
    have hab : a = b := edgeEndpoint_injective e h
    subst b
    rfl
  have hc := Fintype.card_le_of_injective endpoint hinj
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.mul_comm] using hc

theorem same_window_close (p q : ℕ) [NeZero p] (x y c : ZMod p)
    (hx : (x - c).val < q) (hy : (y - c).val < q) :
    (x - y).val < q ∨ (y - x).val < q := by
  by_cases h : (x - c).val ≤ (y - c).val
  · right
    have he : y - x = (y - c) - (x - c) := by abel
    rw [he, ZMod.val_sub h]
    omega
  · left
    have he : x - y = (x - c) - (y - c) := by abel
    rw [he, ZMod.val_sub (by omega)]
    omega

theorem IntegerCircularEdgeColoring.window_matching {V : Type*} {G : SimpleGraph V}
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q)
    (c : ZMod p) (e f : G.edgeSet)
    (he : (C.colors e - c).val < q) (hf : (C.colors f - c).val < q)
    (hv : ∃ v : V, v ∈ e.val ∧ v ∈ f.val) : e = f := by
  by_contra h
  obtain hl | hr := same_window_close p q (C.colors e) (C.colors f) c he hf
  · have hsep := C.separated f e (Ne.symm h) (by rcases hv with ⟨v, he, hf⟩; exact ⟨v, hf, he⟩)
    omega
  · have hsep := C.separated e f h hv
    omega

theorem IntegerCircularEdgeColoring.window_card_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q) (c : ZMod p) :
    Fintype.card {e : G.edgeSet // (C.colors e - c).val < q} ≤ Fintype.card V / 2 := by
  classical
  let M := Finset.univ.filter (fun e : G.edgeSet => (C.colors e - c).val < q)
  have hm : ∀ e ∈ M, ∀ f ∈ M, (∃ v : V, v ∈ e.val ∧ v ∈ f.val) → e = f := by
    intro e he f hf hv
    exact C.window_matching c e f (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2 hv
  have hcard := matching_card_bound M hm
  have heq : Fintype.card {e : G.edgeSet // (C.colors e - c).val < q} = M.card := by
    exact Fintype.card_subtype _
  rw [heq]
  omega

noncomputable def windowEquiv {V : Type*} {G : SimpleGraph V}
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q) (hqp : q ≤ p) :
    (Σ c : ZMod p, {e : G.edgeSet // (C.colors e - c).val < q}) ≃
      (G.edgeSet × Fin q) where
  toFun a := (a.2.val, ⟨(C.colors a.2.val - a.1).val, a.2.property⟩)
  invFun a := ⟨C.colors a.1 - (a.2.val : ZMod p), a.1, by
    have he : C.colors a.1 - (C.colors a.1 - (a.2.val : ZMod p)) = (a.2.val : ZMod p) := by abel
    rw [he, ZMod.val_natCast_of_lt (lt_of_lt_of_le a.2.isLt hqp)]
    exact a.2.isLt⟩
  left_inv a := by
    rcases a with ⟨c, e, he⟩
    dsimp only
    have hc : C.colors e - ((C.colors e - c).val : ZMod p) = c := by
      rw [ZMod.natCast_zmod_val, sub_sub_cancel]
    apply Sigma.ext hc
    exact (Subtype.heq_iff_coe_eq (by
      intro x
      change (C.colors x - (C.colors e - ((C.colors e - c).val : ZMod p))).val < q ↔
        (C.colors x - c).val < q
      rw [hc])).mpr rfl
  right_inv a := by
    rcases a with ⟨e, i⟩
    dsimp only
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp only
      rw [sub_sub_cancel, ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hqp)]

theorem IntegerCircularEdgeColoring.counting_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q) (hqp : q ≤ p) :
    q * Fintype.card G.edgeSet ≤ p * (Fintype.card V / 2) := by
  classical
  calc
    q * Fintype.card G.edgeSet =
        Fintype.card (Σ c : ZMod p, {e : G.edgeSet // (C.colors e - c).val < q}) := by
      rw [Fintype.card_congr (windowEquiv C hqp), Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_comm _ _
    _ = ∑ c : ZMod p, Fintype.card {e : G.edgeSet // (C.colors e - c).val < q} :=
      Fintype.card_sigma
    _ ≤ ∑ _c : ZMod p, Fintype.card V / 2 :=
      Finset.sum_le_sum (fun c _ => C.window_card_bound c)
    _ = p * (Fintype.card V / 2) := by simp [ZMod.card]

theorem circulant_integerColoring_lower_bound (g : ℕ) (hg : 2 ≤ g)
    {p q : ℕ} [NeZero p] (hqp : q ≤ p)
    (C : IntegerCircularEdgeColoring (graph g) p q) :
    q * (2 * g * order g) ≤ p * (3 * g) := by
  classical
  let _ := Fintype.ofFinite (graph g).edgeSet
  have h := C.counting_bound hqp
  have he : Fintype.card (graph g).edgeSet = 2 * g * order g := by
    rw [← Nat.card_eq_fintype_card]
    exact card_edges g hg
  have hv : Fintype.card (ZMod (order g)) / 2 = 3 * g := by
    rw [ZMod.card]
    simp only [order]
    omega
  rwa [he, hv] at h

end CircularIndex
end

-- ===== from lean/Conjectures/CircularIndexReal.lean =====
section
/-!
# The real-circle definition and the integer-to-real bridge

Colors are real numbers in `[0,r)`.  For incident distinct edges both
`1 ≤ |x-y|` and `|x-y| ≤ r-1` hold, exactly the circular-distance condition.
-/

namespace CircularIndex

structure RealCircularEdgeColoring {V : Type*} (G : SimpleGraph V) (r : ℝ) where
  one_le : 1 ≤ r
  colors : G.edgeSet → ℝ
  nonneg : ∀ e, 0 ≤ colors e
  lt_radius : ∀ e, colors e < r
  separated : ∀ e f : G.edgeSet, e ≠ f →
    (∃ v : V, v ∈ e.val ∧ v ∈ f.val) →
      1 ≤ |colors f - colors e| ∧ |colors f - colors e| ≤ r - 1

noncomputable def circularChromaticIndex {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | Nonempty (RealCircularEdgeColoring G r)}

theorem zmod_val_sub_wrap {p : ℕ} [NeZero p] (x y : ZMod p)
    (hle : x.val ≤ y.val) (hne : y ≠ x) :
    (x - y).val = p - (y.val - x.val) := by
  have hne' : y - x ≠ 0 := sub_ne_zero.mpr hne
  rw [show x - y = -(y - x) by abel, ZMod.neg_val, if_neg hne', ZMod.val_sub hle]

theorem integer_gap_bounds {p q : ℕ} [NeZero p] (hq : 0 < q) (x y : ZMod p)
    (hxy : q ≤ (y - x).val) (hyx : q ≤ (x - y).val) (hle : x.val ≤ y.val) :
    q ≤ y.val - x.val ∧ q ≤ p - (y.val - x.val) := by
  have hne : y ≠ x := by intro h; simp [h] at hxy; omega
  rw [ZMod.val_sub hle] at hxy
  rw [zmod_val_sub_wrap x y hle hne] at hyx
  exact ⟨hxy, hyx⟩

theorem real_gap_bounds (p q a b : ℕ) (hq : 0 < q) (hab : a ≤ b) (_hb : b < p)
    (hl : q ≤ b - a) (hu : q ≤ p - (b - a)) :
    1 ≤ |(b : ℝ) / q - (a : ℝ) / q| ∧
      |(b : ℝ) / q - (a : ℝ) / q| ≤ (p : ℝ) / q - 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hl' : (q : ℝ) ≤ (b : ℝ) - a := by
    have h := (show (q : ℝ) ≤ ((b - a : ℕ) : ℝ) by exact_mod_cast hl)
    rwa [Nat.cast_sub hab] at h
  have hu' : (q : ℝ) ≤ (p : ℝ) - ((b : ℝ) - a) := by
    have h := (show (q : ℝ) ≤ ((p - (b - a) : ℕ) : ℝ) by exact_mod_cast hu)
    rwa [Nat.cast_sub (show b - a ≤ p by omega), Nat.cast_sub hab] at h
  rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab') hq'.le)]
  constructor
  · exact (le_div_iff₀ hq').mpr (by simpa using hl')
  · apply (div_le_iff₀ hq').mpr
    rw [sub_mul, div_mul_cancel₀ _ hq'.ne', one_mul]
    linarith

theorem zmod_real_gap_bounds {p q : ℕ} [NeZero p] (hq : 0 < q) (x y : ZMod p)
    (hxy : q ≤ (y - x).val) (hyx : q ≤ (x - y).val) :
    1 ≤ |(y.val : ℝ) / q - (x.val : ℝ) / q| ∧
      |(y.val : ℝ) / q - (x.val : ℝ) / q| ≤ (p : ℝ) / q - 1 := by
  rcases le_total x.val y.val with hle | hle
  · obtain ⟨hl, hu⟩ := integer_gap_bounds hq x y hxy hyx hle
    exact real_gap_bounds p q x.val y.val hq hle (ZMod.val_lt y) hl hu
  · obtain ⟨hl, hu⟩ := integer_gap_bounds hq y x hyx hxy hle
    simpa only [abs_sub_comm] using
      (real_gap_bounds p q y.val x.val hq hle (ZMod.val_lt x) hl hu)

noncomputable def IntegerCircularEdgeColoring.toReal {V : Type*} {G : SimpleGraph V}
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q) (hq : 0 < q)
    (hqp : q ≤ p) : RealCircularEdgeColoring G ((p : ℝ) / q) where
  one_le := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    apply (le_div_iff₀ hq').mpr
    simpa using (show (q : ℝ) ≤ p by exact_mod_cast hqp)
  colors e := (C.colors e).val / (q : ℝ)
  nonneg e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  lt_radius e := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    exact (div_lt_div_iff_of_pos_right hq').mpr (by exact_mod_cast ZMod.val_lt (C.colors e))
  separated e f hef hv := by
    exact zmod_real_gap_bounds hq (C.colors e) (C.colors f) (C.separated e f hef hv)
      (C.separated f e (Ne.symm hef) (by rcases hv with ⟨v, he, hf⟩; exact ⟨v, hf, he⟩))

theorem circularChromaticIndex_le_of_coloring {V : Type*} {G : SimpleGraph V}
    {r : ℝ} (C : RealCircularEdgeColoring G r) : circularChromaticIndex G ≤ r := by
  apply csInf_le
  · exact ⟨1, fun s hs => hs.some.one_le⟩
  · exact ⟨C⟩

theorem circulant_circularChromaticIndex_upper_bound (g : ℕ) (hg : 2 ≤ g) :
    circularChromaticIndex (graph g) ≤ (2 * order g : ℝ) / 3 := by
  have hpq : 3 ≤ 2 * order g := by simp only [order]; omega
  have C := (circulantColoring g hg).toReal (by omega : 0 < 3) hpq
  have h := circularChromaticIndex_le_of_coloring C
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

end CircularIndex
end

-- ===== from lean/Conjectures/CircularIndexOptimality.lean =====
section
/-!
# Optimality for real circular edge colorings

Rounding the colors of a real `r`-coloring after multiplication by `k`
produces a `(ceil(k*r), k-1)`-coloring.  The finite window count applied
for arbitrarily large `k` gives the real lower bound without assuming
that the original colors or radius are rational.
-/

namespace CircularIndex

theorem floor_gap_bounds (k p : ℕ) (r a b : ℝ) (hk : 2 ≤ k)
    (ha : 0 ≤ a) (hb : b < r) (hab : a ≤ b)
    (hl : 1 ≤ b - a) (hu : b - a ≤ r - 1) (hp : (k : ℝ) * r ≤ p) :
    k - 1 ≤ ⌊(k : ℝ) * b⌋₊ - ⌊(k : ℝ) * a⌋₊ ∧
      k - 1 ≤ p - (⌊(k : ℝ) * b⌋₊ - ⌊(k : ℝ) * a⌋₊) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hka : 0 ≤ (k : ℝ) * a := mul_nonneg hk0.le ha
  have hkb : 0 ≤ (k : ℝ) * b := mul_nonneg hk0.le (ha.trans hab)
  have hAB : ⌊(k : ℝ) * a⌋₊ ≤ ⌊(k : ℝ) * b⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hab hk0.le)
  have hBp : ⌊(k : ℝ) * b⌋₊ < p :=
    (Nat.floor_lt hkb).mpr ((mul_lt_mul_of_pos_left hb hk0).trans_le hp)
  have hAl := Nat.floor_le hka
  have hAu := Nat.lt_floor_add_one ((k : ℝ) * a)
  have hBl := Nat.floor_le hkb
  have hBu := Nat.lt_floor_add_one ((k : ℝ) * b)
  have hmulL := mul_le_mul_of_nonneg_left hl hk0.le
  have hmulU := mul_le_mul_of_nonneg_left hu hk0.le
  have hk1 : 1 ≤ k := by omega
  constructor
  · have h : ((k - 1 : ℕ) : ℝ) ≤
        ((⌊(k : ℝ) * b⌋₊ - ⌊(k : ℝ) * a⌋₊ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_one, Nat.cast_sub hAB]
      nlinarith
    exact_mod_cast h
  · have h : ((k - 1 : ℕ) : ℝ) ≤
        ((p - (⌊(k : ℝ) * b⌋₊ - ⌊(k : ℝ) * a⌋₊) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_one,
        Nat.cast_sub (show ⌊(k : ℝ) * b⌋₊ - ⌊(k : ℝ) * a⌋₊ ≤ p by omega), Nat.cast_sub hAB]
      nlinarith
    exact_mod_cast h

theorem quantized_ordered_separation (k p : ℕ) [NeZero p] (r a b : ℝ)
    (hk : 2 ≤ k) (ha : 0 ≤ a) (hb : b < r) (hab : a ≤ b)
    (hl : 1 ≤ b - a) (hu : b - a ≤ r - 1) (hp : (k : ℝ) * r ≤ p) :
    k - 1 ≤ ((⌊(k : ℝ) * b⌋₊ : ZMod p) - (⌊(k : ℝ) * a⌋₊ : ZMod p)).val ∧
      k - 1 ≤ ((⌊(k : ℝ) * a⌋₊ : ZMod p) - (⌊(k : ℝ) * b⌋₊ : ZMod p)).val := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hb0 : 0 ≤ b := ha.trans hab
  have hap : ⌊(k : ℝ) * a⌋₊ < p := (Nat.floor_lt (mul_nonneg hk0.le ha)).mpr
    ((mul_lt_mul_of_pos_left (hab.trans_lt hb) hk0).trans_le hp)
  have hbp : ⌊(k : ℝ) * b⌋₊ < p := (Nat.floor_lt (mul_nonneg hk0.le hb0)).mpr
    ((mul_lt_mul_of_pos_left hb hk0).trans_le hp)
  have hAB : ⌊(k : ℝ) * a⌋₊ ≤ ⌊(k : ℝ) * b⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hab hk0.le)
  obtain ⟨hl', hu'⟩ := floor_gap_bounds k p r a b hk ha hb hab hl hu hp
  have hval : (⌊(k : ℝ) * a⌋₊ : ZMod p).val ≤ (⌊(k : ℝ) * b⌋₊ : ZMod p).val := by
    rwa [ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp]
  have hne : (⌊(k : ℝ) * b⌋₊ : ZMod p) ≠ (⌊(k : ℝ) * a⌋₊ : ZMod p) := by
    intro h
    have hh := natCast_injective_below p _ _ hbp hap h
    omega
  constructor
  · rwa [ZMod.val_sub hval, ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp]
  · rwa [zmod_val_sub_wrap _ _ hval hne, ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp]

theorem ceil_scaled_radius_ge (k : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    k ≤ ⌈(k : ℝ) * r⌉₊ := by
  have h : (k : ℝ) ≤ (⌈(k : ℝ) * r⌉₊ : ℕ) := by
    calc
      (k : ℝ) = (k : ℝ) * 1 := by simp
      _ ≤ (k : ℝ) * r := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
      _ ≤ ⌈(k : ℝ) * r⌉₊ := Nat.le_ceil _
  exact_mod_cast h

noncomputable def RealCircularEdgeColoring.quantize {V : Type*} {G : SimpleGraph V}
    {r : ℝ} (C : RealCircularEdgeColoring G r) (k : ℕ) (hk : 2 ≤ k) :
    IntegerCircularEdgeColoring G ⌈(k : ℝ) * r⌉₊ (k - 1) where
  colors e := (⌊(k : ℝ) * C.colors e⌋₊ : ZMod ⌈(k : ℝ) * r⌉₊)
  separated e f hef hv := by
    have hkceil := ceil_scaled_radius_ge k r C.one_le
    have hp : NeZero ⌈(k : ℝ) * r⌉₊ := ⟨by omega⟩
    let _ := hp
    have hpr : (k : ℝ) * r ≤ ⌈(k : ℝ) * r⌉₊ := Nat.le_ceil _
    obtain ⟨hl, hu⟩ := C.separated e f hef hv
    rcases le_total (C.colors e) (C.colors f) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hl hu
      exact (quantized_ordered_separation k _ r (C.colors e) (C.colors f) hk
        (C.nonneg e) (C.lt_radius f) h hl hu hpr).1
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hl hu
      exact (quantized_ordered_separation k _ r (C.colors f) (C.colors e) hk
        (C.nonneg f) (C.lt_radius e) h hl hu hpr).2

theorem RealCircularEdgeColoring.counting_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {r : ℝ} (C : RealCircularEdgeColoring G r) :
    (Fintype.card G.edgeSet : ℝ) ≤ r * ((Fintype.card V / 2 : ℕ) : ℝ) := by
  by_contra hn
  let E : ℝ := Fintype.card G.edgeSet
  let M : ℝ := (Fintype.card V / 2 : ℕ)
  have hgap : 0 < E - r * M := by dsimp [E, M]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 ((E + M) / (E - r * M)))
  have hk2real : (2 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk2 : 2 ≤ k := by exact_mod_cast hk2real.le
  have hkbig : (E + M) / (E - r * M) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hbig : E + M < (k : ℝ) * (E - r * M) := (div_lt_iff₀ hgap).mp hkbig
  have hkceil := ceil_scaled_radius_ge k r C.one_le
  have hp : NeZero ⌈(k : ℝ) * r⌉₊ := ⟨by omega⟩
  let _ := hp
  have hcount := (C.quantize k hk2).counting_bound (show k - 1 ≤ ⌈(k : ℝ) * r⌉₊ by omega)
  have hcount' : (((k - 1) * Fintype.card G.edgeSet : ℕ) : ℝ) ≤
      ((⌈(k : ℝ) * r⌉₊ * (Fintype.card V / 2) : ℕ) : ℝ) := by exact_mod_cast hcount
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hcount'
  have hceil : (⌈(k : ℝ) * r⌉₊ : ℝ) ≤ (k : ℝ) * r + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (by linarith [C.one_le]))).le
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hceilM := mul_le_mul_of_nonneg_right hceil hM
  change ((k : ℝ) - 1) * E ≤ (⌈(k : ℝ) * r⌉₊ : ℝ) * M at hcount'
  nlinarith

theorem circulant_realColoring_lower_bound (g : ℕ) (hg : 2 ≤ g) {r : ℝ}
    (C : RealCircularEdgeColoring (graph g) r) : (2 * order g : ℝ) / 3 ≤ r := by
  classical
  let _ := Fintype.ofFinite (graph g).edgeSet
  have h := C.counting_bound
  have he : Fintype.card (graph g).edgeSet = 2 * g * order g := by
    rw [← Nat.card_eq_fintype_card]
    exact card_edges g hg
  have hv : Fintype.card (ZMod (order g)) / 2 = 3 * g := by
    rw [ZMod.card]
    simp only [order]
    omega
  rw [he, hv] at h
  push_cast at h
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
  nlinarith

theorem circulant_circularChromaticIndex (g : ℕ) (hg : 2 ≤ g) :
    circularChromaticIndex (graph g) = (2 * order g : ℝ) / 3 := by
  apply le_antisymm (circulant_circularChromaticIndex_upper_bound g hg)
  apply le_csInf
  · exact ⟨_, ⟨(circulantColoring g hg).toReal (by omega : 0 < 3)
      (by simp only [order]; omega)⟩⟩
  · intro r hr
    exact circulant_realColoring_lower_bound g hg hr.some

theorem circulant_circularChromaticIndex_closed_form (g : ℕ) (hg : 2 ≤ g) :
    circularChromaticIndex (graph g) = 4 * (g : ℝ) + 2 / 3 := by
  rw [circulant_circularChromaticIndex g hg]
  simp only [order, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring

end CircularIndex
end

-- ===== from lean/Conjectures/CircularIndexFinite25.lean =====
section
/-!
# The 25-vertex, degree-18 example

This is the literal graph `C_25(1,2,3,7,8,9,10,11,12)`.  The finite
checks below concern its nine base edges and their 25 relative shifts;
all checks use kernel-reduced `decide`, never native evaluation axioms.
-/

namespace CircularIndex

def Allowed25 (s : ℕ) : Prop :=
  s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12

instance allowed25_decidable (s : ℕ) : Decidable (Allowed25 s) := by
  unfold Allowed25
  infer_instance

def graph25 : SimpleGraph (ZMod 25) :=
  SimpleGraph.fromRel (fun x y => Allowed25 (y - x).val)

instance graph25_decidableAdj : DecidableRel graph25.Adj := by
  unfold graph25
  infer_instance

def left25 (r j : Fin 3) : ZMod 25 :=
  match r.val, j.val with
  | 0, 0 => 0 | 0, 1 => 2 | 0, _ => 10
  | 1, 0 => 0 | 1, 1 => 1 | 1, _ => 11
  | _, 0 => 0 | _, 1 => 1 | _, _ => 2

def right25 (r j : Fin 3) : ZMod 25 :=
  match r.val, j.val with
  | 0, 0 => 1 | 0, 1 => 9 | 0, _ => 24
  | 1, 0 => 2 | 1, 1 => 10 | 1, _ => 24
  | _, 0 => 3 | _, 1 => 11 | _, _ => 10

def translatedEdge25 (r j : Fin 3) (i : ZMod 25) : Sym2 (ZMod 25) :=
  s(i + left25 r j, i + right25 r j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem translatedEdge25_mem : ∀ (r j : Fin 3) (i : ZMod 25),
    translatedEdge25 r j i ∈ graph25.edgeSet := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem base25_shift_injective : ∀ (r j t k : Fin 3) (d : ZMod 25),
    s(left25 r j, right25 r j) = s(d + left25 t k, d + right25 t k) →
      r = t ∧ j = k ∧ d = 0 := by decide

theorem translatedEdge25_injective (r j t k : Fin 3) (i z : ZMod 25)
    (h : translatedEdge25 r j i = translatedEdge25 t k z) :
    r = t ∧ j = k ∧ i = z := by
  have hm := congrArg (Sym2.map (fun v : ZMod 25 => v - i)) h
  simp only [translatedEdge25, Sym2.map_mk] at hm
  have h1 : i + left25 r j - i = left25 r j := by abel
  have h2 : i + right25 r j - i = right25 r j := by abel
  have h3 : z + left25 t k - i = (z - i) + left25 t k := by abel
  have h4 : z + right25 t k - i = (z - i) + right25 t k := by abel
  rw [h1, h2, h3, h4] at hm
  obtain ⟨hr, hj, hd⟩ := base25_shift_injective r j t k (z - i) hm
  exact ⟨hr, hj, (sub_eq_zero.mp hd).symm⟩

abbrev EdgeParam25 := Fin 3 × Fin 3 × ZMod 25

def edgeParamMap25 (a : EdgeParam25) : graph25.edgeSet :=
  ⟨translatedEdge25 a.1 a.2.1 a.2.2, translatedEdge25_mem a.1 a.2.1 a.2.2⟩

theorem edgeParamMap25_injective : Function.Injective edgeParamMap25 := by
  rintro ⟨r, j, i⟩ ⟨t, k, z⟩ h
  obtain ⟨hr, hj, hi⟩ := translatedEdge25_injective r j t k i z (congrArg Subtype.val h)
  subst t
  subst k
  subst z
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem card_edges25 : Fintype.card graph25.edgeSet = 225 := by decide

noncomputable def edgeEquiv25 : EdgeParam25 ≃ graph25.edgeSet :=
  Equiv.ofBijective edgeParamMap25 (edgeParamMap25_injective.bijective_of_nat_card_le (by
    have he : Nat.card graph25.edgeSet = 225 := by
      rw [Nat.card_eq_fintype_card]
      exact card_edges25
    rw [he]
    norm_num [EdgeParam25, Nat.card_eq_fintype_card, ZMod.card]))

def classColor25 (r : Fin 3) (i : ZMod 25) : ZMod 75 :=
  4 * (3 * (i.val : ZMod 75) + (r.val : ZMod 75))

def colorGap25 (r t : Fin 3) (d : ZMod 25) : ZMod 75 :=
  4 * (3 * (d.val : ZMod 75) + (t.val : ZMod 75)) - 4 * (r.val : ZMod 75)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem base25_shift_color_separation : ∀ (r j t k : Fin 3) (d : ZMod 25),
    (left25 r j = d + left25 t k ∨ left25 r j = d + right25 t k ∨
      right25 r j = d + left25 t k ∨ right25 r j = d + right25 t k) →
      (r = t ∧ j = k ∧ d = 0) ∨ 4 ≤ (colorGap25 r t d).val := by decide

theorem tripleVal25_add (i d : ZMod 25) :
    (3 : ZMod 75) * ((i + d).val : ZMod 75) =
      3 * (i.val : ZMod 75) + 3 * (d.val : ZMod 75) := by
  have hi := ZMod.val_lt i
  have hd := ZMod.val_lt d
  have hs := ZMod.val_lt (i + d)
  have hm : (i.val + d.val) % 25 = (i + d).val := (ZMod.val_add i d).symm
  obtain h | h := mod_eq_alternatives 25 (i.val + d.val) (i + d).val (by omega)
    (by omega) hs hm
  · have hc := congrArg (fun n : ℕ => (n : ZMod 75)) h
    push_cast at hc
    linear_combination -3 * hc
  · have hc := congrArg (fun n : ℕ => (n : ZMod 75)) h
    push_cast at hc
    have hz : (75 : ZMod 75) = 0 := by decide
    linear_combination -3 * hc - hz

theorem classColor25_difference (r t : Fin 3) (i z : ZMod 25) :
    classColor25 t z - classColor25 r i = colorGap25 r t (z - i) := by
  have h := tripleVal25_add i (z - i)
  rw [show i + (z - i) = z by abel] at h
  unfold classColor25 colorGap25
  rw [h]
  ring

theorem translated_common_vertex25 (i z a b c d : ZMod 25)
    (hv : ∃ v : ZMod 25, v ∈ s(i + a, i + b) ∧ v ∈ s(z + c, z + d)) :
    a = (z - i) + c ∨ a = (z - i) + d ∨
      b = (z - i) + c ∨ b = (z - i) + d := by
  have cancel {u w : ZMod 25} (h : i + u = z + w) : u = (z - i) + w := by
    calc
      u = i + u - i := by abel
      _ = z + w - i := congrArg (fun v : ZMod 25 => v - i) h
      _ = (z - i) + w := by abel
  obtain ⟨v, hv1, hv2⟩ := hv
  rcases Sym2.mem_iff.mp hv1 with h1 | h1 <;>
    rcases Sym2.mem_iff.mp hv2 with h2 | h2
  · exact Or.inl (cancel (h1.symm.trans h2))
  · exact Or.inr (Or.inl (cancel (h1.symm.trans h2)))
  · exact Or.inr (Or.inr (Or.inl (cancel (h1.symm.trans h2))))
  · exact Or.inr (Or.inr (Or.inr (cancel (h1.symm.trans h2))))

theorem paramColor25_separated (a b : EdgeParam25) (hab : a ≠ b)
    (hv : ∃ v : ZMod 25, v ∈ translatedEdge25 a.1 a.2.1 a.2.2 ∧
      v ∈ translatedEdge25 b.1 b.2.1 b.2.2) :
    4 ≤ (classColor25 b.1 b.2.2 - classColor25 a.1 a.2.2).val := by
  have hv' := translated_common_vertex25 a.2.2 b.2.2
    (left25 a.1 a.2.1) (right25 a.1 a.2.1) (left25 b.1 b.2.1) (right25 b.1 b.2.1) hv
  obtain h | h := base25_shift_color_separation a.1 a.2.1 b.1 b.2.1 (b.2.2 - a.2.2) hv'
  · obtain ⟨hr, hj, hd⟩ := h
    have hi : a.2.2 = b.2.2 := (sub_eq_zero.mp hd).symm
    exact False.elim (hab (Prod.ext hr (Prod.ext hj hi)))
  · rwa [classColor25_difference]

noncomputable def coloring25 : IntegerCircularEdgeColoring graph25 75 4 where
  colors e := let a := edgeEquiv25.symm e; classColor25 a.1 a.2.2
  separated e f hef hv := by
    let a := edgeEquiv25.symm e
    let b := edgeEquiv25.symm f
    have hae : edgeParamMap25 a = e := edgeEquiv25.apply_symm_apply e
    have hbf : edgeParamMap25 b = f := edgeEquiv25.apply_symm_apply f
    apply paramColor25_separated a b (fun h => hef (by rw [← hae, ← hbf, h]))
    change ∃ v : ZMod 25, v ∈ (edgeParamMap25 a).val ∧ v ∈ (edgeParamMap25 b).val
    rwa [hae, hbf]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem graph25_regular : graph25.IsRegularOfDegree 18 := by
  change ∀ x : ZMod 25, graph25.degree x = 18
  decide

theorem graph25_circularChromaticIndex : circularChromaticIndex graph25 = 75 / 4 := by
  apply le_antisymm
  · exact circularChromaticIndex_le_of_coloring (coloring25.toReal (by norm_num) (by norm_num))
  · apply le_csInf
    · exact ⟨_, ⟨coloring25.toReal (by norm_num) (by norm_num)⟩⟩
    · intro r hr
      have h := hr.some.counting_bound
      rw [card_edges25, ZMod.card] at h
      norm_num at h
      linarith

end CircularIndex
end

-- ===== from lean/Conjectures/CircularIndexConnected.lean =====
section
/-!
# Connectivity of the actual circulants

Deleting fewer than `4*g` vertices from the infinite-family graph leaves a
connected induced graph.  Deleting fewer than eighteen vertices from the
25-vertex construction has the same property.  The proof includes the atom
and subgroup arguments; no connectivity theorem is assumed as a hypothesis.
-/

namespace CircularIndex

open Finset Connectivity

theorem graph_translationInvariant (g : ℕ) : TranslationInvariant (graph g) := by
  intro t x y
  simpa only [add_comm t x, add_comm t y] using translate_adj_iff g x y t

theorem circulant_subgroup_dominates (g : ℕ) (hg : 2 ≤ g)
    (H : AddSubgroup (ZMod (order g))) (hH : H ≠ ⊥) :
    exterior (graph g) (subgroupVertices H) = ∅ := by
  have hcard : 5 ≤ Nat.card H := cyclic_subgroup_card_ge_five H hH
    (by simp only [order]; omega) (by simp only [order]; omega)
  have hsize := Nat.mul_le_mul_left H.index hcard
  rw [cyclic_subgroup_card_product H] at hsize
  have hsize' : H.index * 5 ≤ 6 * g + 1 := hsize
  have hindex : H.index ≤ 2 * g - 1 := by omega
  apply subgroup_dominates_of_coset_steps (graph_translationInvariant g) H
  intro r hr hri
  have hs : AllowedLength g r := by simp only [AllowedLength]; omega
  refine ⟨(r : ZMod (order g)), by simp, ?_⟩
  exact ⟨(length_cast_ne_zero g r hg hs).symm, r, hs, Or.inl (by simp)⟩

theorem boundary_singleton_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    (boundary G {x}).card = (G.neighborSet x).ncard := by
  classical
  have heq : (↑(boundary G {x}) : Set V) = G.neighborSet x := by
    ext v
    change v ∈ boundary G {x} ↔ G.Adj x v
    rw [mem_boundary]
    constructor
    · rintro ⟨_, a, ha, hav⟩
      simpa only [mem_singleton.mp ha] using hav
    · intro hxv
      exact ⟨by simpa only [mem_singleton] using hxv.ne.symm, x, by simp, hxv⟩
  rw [← heq]
  simp

theorem circulant_boundary_lower (g : ℕ) (hg : 2 ≤ g) :
    BoundaryLowerBound (graph g) (4 * g) := by
  apply boundary_lower_of_subgroup_dominates (graph_translationInvariant g)
  · rw [boundary_singleton_card, SimpleGraph.ncard_neighborSet]
    exact circulant_degree g hg 0
  · exact circulant_subgroup_dominates g hg

theorem circulant_vertex_connected (g : ℕ) (hg : 2 ≤ g)
    (T : Finset (ZMod (order g))) (hT : T.card < 4 * g) :
    ((graph g).induce (↑T : Set (ZMod (order g)))ᶜ).Connected := by
  apply induced_connected_of_boundary_lower (circulant_boundary_lower g hg) ?_ T hT
  rw [← Nat.card_eq_fintype_card]
  have hc : Nat.card (ZMod (order g)) = order g := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hc]
  change 4 * g < 6 * g + 1
  omega

theorem graph25_translationInvariant : TranslationInvariant graph25 := by
  intro t x y
  simp only [graph25, SimpleGraph.fromRel_adj, ne_eq, add_left_cancel_iff,
    add_sub_add_left_eq_sub]

theorem graph25_subgroup_dominates (H : AddSubgroup (ZMod 25)) (hH : H ≠ ⊥) :
    exterior graph25 (subgroupVertices H) = ∅ := by
  have hcard : 5 ≤ Nat.card H := cyclic_subgroup_card_ge_five H hH (by decide) (by decide)
  have hprod := cyclic_subgroup_card_product H
  have hsize := Nat.mul_le_mul_left H.index hcard
  rw [hprod] at hsize
  have hpos := cyclic_subgroup_index_pos H
  have hcases : H.index = 1 ∨ H.index = 2 ∨ H.index = 3 ∨ H.index = 4 ∨ H.index = 5 := by
    omega
  have hindex : H.index = 1 ∨ H.index = 5 := by
    rcases hcases with h | h | h | h | h
    · exact Or.inl h
    · rw [h] at hprod; omega
    · rw [h] at hprod; omega
    · rw [h] at hprod; omega
    · exact Or.inr h
  apply subgroup_dominates_of_coset_steps graph25_translationInvariant H
  intro r hr hri
  rcases hindex with hi | hi
  · omega
  · have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp, by decide⟩
    · exact ⟨2, by simp, by decide⟩
    · exact ⟨3, by simp, by decide⟩
    · refine ⟨9, ?_, by decide⟩
      have hm := cyclic_subgroup_index_cast_mem H
      rw [hi] at hm
      convert hm using 1; norm_num

theorem graph25_boundary_lower : BoundaryLowerBound graph25 18 := by
  apply boundary_lower_of_subgroup_dominates graph25_translationInvariant
  · rw [boundary_singleton_card, SimpleGraph.ncard_neighborSet]
    exact graph25_regular 0
  · exact graph25_subgroup_dominates

theorem graph25_vertex_connected (T : Finset (ZMod 25)) (hT : T.card < 18) :
    (graph25.induce (↑T : Set (ZMod 25))ᶜ).Connected := by
  apply induced_connected_of_boundary_lower graph25_boundary_lower (by simp [ZMod.card]) T hT

end CircularIndex
end

-- ===== from lean/Conjectures/CircularIndexTheorems.lean =====
section
/-!
# Complete main circulant construction theorems

These endpoints combine the degree, vertex connectivity, and real circular
chromatic index assertions of Theorems 1 and 2 in the written proof at
`results/circular-index-upper-half-circulants/PROOF.md`.
-/

namespace CircularIndex

theorem theorem_one (g : ℕ) (hg : 2 ≤ g) :
    (graph g).IsRegularOfDegree (4 * g) ∧
    (∀ T : Finset (ZMod (order g)), T.card < 4 * g →
      ((graph g).induce (↑T : Set (ZMod (order g)))ᶜ).Connected) ∧
    circularChromaticIndex (graph g) = 4 * (g : ℝ) + 2 / 3 :=
  ⟨circulant_regular g hg, circulant_vertex_connected g hg,
    circulant_circularChromaticIndex_closed_form g hg⟩

theorem theorem_two :
    graph25.IsRegularOfDegree 18 ∧
    (∀ T : Finset (ZMod 25), T.card < 18 →
      (graph25.induce (↑T : Set (ZMod 25))ᶜ).Connected) ∧
    circularChromaticIndex graph25 = 75 / 4 :=
  ⟨graph25_regular, graph25_vertex_connected, graph25_circularChromaticIndex⟩

end CircularIndex
end

open Prove2MeCircularUpperHalfCirculants

open scoped BigOperators

/-! Bridge (new for this port): the platform's `Cayley 25 S` is the repository's `graph25`, and
`Regular`, `Resilient` and `circleIndex` are the repository's regularity, vertex-connectivity and
`circularChromaticIndex`. -/
namespace CirculantBridge

theorem cayley_eq :
    Cayley 25 (fun s => (1 ≤ s ∧ s ≤ 3) ∨ (7 ≤ s ∧ s ≤ 12)) = CircularIndex.graph25 := by
  ext x y
  simp only [Cayley, CircularIndex.graph25, SimpleGraph.fromRel_adj, CircularIndex.Allowed25]
  have key : ∀ z : ZMod 25, (∃ s : ℕ, ((1 ≤ s ∧ s ≤ 3) ∨ (7 ≤ s ∧ s ≤ 12)) ∧ (s : ZMod 25) = z) ↔
      (z.val = 1 ∨ z.val = 2 ∨ z.val = 3 ∨ z.val = 7 ∨ z.val = 8 ∨ z.val = 9 ∨ z.val = 10 ∨
        z.val = 11 ∨ z.val = 12) := by
    intro z
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega
    · intro h
      exact ⟨z.val, by omega, ZMod.natCast_zmod_val z⟩
  constructor
  · rintro ⟨hne, s, hs, h | h⟩
    · exact ⟨hne, Or.inr ((key (x - y)).mp ⟨s, hs, h⟩)⟩
    · exact ⟨hne, Or.inl ((key (y - x)).mp ⟨s, hs, h⟩)⟩
  · rintro ⟨hne, h | h⟩
    · obtain ⟨s, hs, h'⟩ := (key (y - x)).mpr h
      exact ⟨hne, s, hs, Or.inr h'⟩
    · obtain ⟨s, hs, h'⟩ := (key (x - y)).mpr h
      exact ⟨hne, s, hs, Or.inl h'⟩

theorem circleIndex_eq {V : Type*} (G : SimpleGraph V) :
    circleIndex G = CircularIndex.circularChromaticIndex G := by
  unfold circleIndex CircularIndex.circularChromaticIndex
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, c, hc, hsep⟩
    exact ⟨⟨h1, c, fun e => (hc e).1, fun e => (hc e).2, fun e f hef hv => by
      rw [abs_sub_comm]; exact hsep e f hef hv⟩⟩
  · rintro ⟨C⟩
    exact ⟨C.one_le, C.colors, fun e => ⟨C.nonneg e, C.lt_radius e⟩, fun e f hef hv => by
      rw [abs_sub_comm]; exact C.separated e f hef hv⟩

end CirculantBridge

theorem solution :
    let G := Cayley 25 (fun s => (1 ≤ s ∧ s ≤ 3) ∨ (7 ≤ s ∧ s ≤ 12))
    Regular G 18 ∧ Resilient G 18 ∧ circleIndex G = (75 : ℝ)/4 := by
  intro G
  have hG : G = CircularIndex.graph25 := CirculantBridge.cayley_eq
  obtain ⟨hreg, hconn, hidx⟩ := CircularIndex.theorem_two
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [hG, SimpleGraph.ncard_neighborSet]
    exact hreg v
  · intro T hT
    rw [hG]
    exact hconn T hT
  · rw [CirculantBridge.circleIndex_eq, hG, hidx]
