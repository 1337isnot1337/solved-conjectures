module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraWordMarked.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraWordLevels

/-!
Section 4.2. The first differing row of two words with equal labels has
a repeated local code. A label at depth i depends only on the first i+1 rows.
-/

@[expose] public section

namespace Erdos66.Plane.WordTree

open Finset Remote

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] {x y : ChartWord m F}

theorem first_difference {f : Shifts F} (hf : PrefixShift f) (t : ℕ) (hne : y ≠ x) :
    ∃ i : Fin 16, Same i.val y x ∧ entry f t y i ≠ entry f t x i := by
  by_contra h
  push Not at h
  have hh (n : ℕ) : Same n y x := by
    induction n with
    | zero => exact fun _ hn ↦ (Nat.not_lt_zero _ hn).elim
    | succ n ih =>
      intro i hi
      have hs := ih.mono (show i.val ≤ n by omega)
      exact (hs.extend hf (h i hs)) i (Nat.lt_succ_self _)
  exact hne (hh 16).ext

namespace Process

variable [DecidableEq F] [Fintype F] (P : Process m F) (A : Atlas m F)

theorem marked_node
    (hx : pair P.t P.N x ∈ wordPairs A P.f P.t P.N)
    (hy : pair P.t P.N y ∈ wordPairs A P.f P.t P.N) (hne : y ≠ x)
    (he : codes A P.f (pair P.t P.N y) = codes A P.f (pair P.t P.N x)) :
    ∃ i, x ∈ P.nodes (markedRows A i) 16 := by
  obtain ⟨i, h, hd⟩ := first_difference P.hf P.t hne
  have hr := (pair_mem P.ht).mp hy i
  rw [h.residue_eq P.ht, h.target_eq P.ht P.hf] at hr
  refine ⟨i, (P.mem_nodes _).mpr ⟨clip_full _ _, ?_⟩⟩
  intro j _
  rw [allowed, markedRows]
  split
  · rename_i hj
    subst j
    refine Chart.mem_repeated.mpr
      ⟨(pair_mem P.ht).mp hx i, entry P.f P.t y i, hr, hd, ?_⟩
    rw [entry_code, ← h.target_eq P.ht P.hf, entry_code, pairLetters, pairLetters, he]
  · exact (pair_mem P.ht).mp hx j

theorem cover_repeated :
    repeatedPairs A P.f P.t P.N ⊆
      univ.biUnion (fun i ↦ (P.nodes (markedRows A i) 16).image (pair P.t P.N)) := by
  intro w hw
  obtain ⟨hx, v, hy, hn, he⟩ := mem_repeatedPairs.mp hw
  have h1 := eq_pair P.ht hx
  have h2 := eq_pair P.ht hy
  have hne : v.1 ≠ w.1 := fun e ↦ hn (h2.trans ((congrArg (pair P.t P.N) e).trans h1.symm))
  have hxx : pair P.t P.N w.1 ∈ wordPairs A P.f P.t P.N := h1 ▸ hx
  have hyy : pair P.t P.N v.1 ∈ wordPairs A P.f P.t P.N := h2 ▸ hy
  have hcode : codes A P.f (pair P.t P.N v.1) = codes A P.f (pair P.t P.N w.1) := by
    rw [← h2, ← h1, he]
  obtain ⟨i, hi⟩ := P.marked_node A hxx hyy hne hcode
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨w.1, hi, h1.symm⟩⟩

theorem letters_same {i : Fin 16} (hs : Same (i.val + 1) y x) :
    pairLetters A P.f (pair P.t P.N y) i = pairLetters A P.f (pair P.t P.N x) i := by
  rw [← entry_code, ← entry_code, (hs.mono (Nat.le_succ i.val)).target_eq P.ht P.hf,
    hs.entry_eq P.ht P.hf (Nat.lt_succ_self i.val)]

theorem letters_card (i : Fin 16) :
    ((wordPairs A P.f P.t P.N).image (fun w ↦ pairLetters A P.f w i)).card ≤
      (P.nodes (allRows A) (i.val + 1)).card := by
  let g := fun x : ChartWord m F ↦ pairLetters A P.f (pair P.t P.N x) i
  refine le_trans (card_le_card ?_) (card_image_le (f := g))
  intro b hb
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
  have he := eq_pair P.ht hw
  have hx := (P.mem_all A).mpr (show pair P.t P.N w.1 ∈ wordPairs A P.f P.t P.N by
    rwa [← he])
  refine mem_image.mpr ⟨_, P.lower_node _ i.isLt hx, ?_⟩
  exact (P.letters_same A (i := i) (clip_same _ _ _)).trans
    (congrArg (fun v ↦ pairLetters A P.f v i) he.symm)

end Process

end Erdos66.Plane.WordTree
