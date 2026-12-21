module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraWordPrefix.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraIndexCarry
public import Conjectures.Erdos66AlgebraWordCount

/-!
Section 4.2. A word pair over a fixed target is parametrized by its first
word. The other word and every local sum target respect prefixes.
-/

@[expose] public section

namespace Erdos66.Plane.WordTree

open Remote Finset

variable {m : Fin 16 → ℕ} {F : Type*} {f : Shifts F} {n t : ℕ}
    {N : Planes F} {x y : ChartWord m F} {i : Fin 16}

def Same (n : ℕ) (x y : ChartWord m F) : Prop :=
  ∀ j : Fin 16, j.val < n → x.1 j = y.1 j ∧ x.2 j = y.2 j

theorem Same.mono {a : ℕ} (h : Same n x y) (ha : a ≤ n) : Same a x y :=
  fun j hj ↦ h j (hj.trans_le ha)

theorem Same.symm (h : Same n x y) : Same n y x :=
  fun j hj ↦ ⟨(h j hj).1.symm, (h j hj).2.symm⟩

theorem Same.trans {z : ChartWord m F} (h : Same n x y) (g : Same n y z) : Same n x z :=
  fun j hj ↦ ⟨(h j hj).1.trans (g j hj).1, (h j hj).2.trans (g j hj).2⟩

theorem Same.ext (h : Same 16 x y) : x = y :=
  Prod.ext (funext fun j ↦ (h j j.isLt).1) (funext fun j ↦ (h j j.isLt).2)

theorem Same.shift (hf : PrefixShift f) (h : Same i.val x y) : f i x.2 = f i y.2 :=
  hf i _ _ (fun j hj ↦ (h j hj).2)

variable [Field F]

def mate (t : ℕ) (N : Planes F) (x : ChartWord m F) : ChartWord m F :=
  (complement t x.1, N - x.2)

def pair (t : ℕ) (N : Planes F) (x : ChartWord m F) : WordPair m F := (x, mate t N x)

theorem pair_inj (m : Fin 16 → ℕ) (t : ℕ) (N : Planes F) :
    Function.Injective (pair (m := m) t N) := fun _ _ h ↦ congrArg Prod.fst h

theorem Same.mate_eq (ht : t < ∏ j, m j) (h : Same n x y) (N : Planes F) :
    Same n (mate t N x) (mate t N y) := by
  intro j hj
  refine ⟨complement_prefix ht (x := x.1) (y := y.1) (fun k hk ↦ (h k hk).1) j hj, ?_⟩
  simp only [mate, Pi.sub_apply, (h j hj).2]

def residue (t : ℕ) (x : ChartWord m F) (i : Fin 16) : ℕ :=
  ((x.1 i).val + (complement t x.1 i).val) % m i

omit [Field F] in
theorem residue_lt (t : ℕ) (x : ChartWord m F) (i : Fin 16) : residue t x i < m i :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt (x.1 i).isLt)

omit [Field F] in
theorem Same.residue_eq (ht : t < ∏ j, m j) (h : Same i.val x y) :
    residue t x i = residue t y i :=
  next_residue ht (fun j hj ↦ (h j hj).1)

def target (f : Shifts F) (t : ℕ) (N : Planes F) (x : ChartWord m F) (i : Fin 16) : F × F :=
  N i - f i x.2 - f i (mate t N x).2

theorem Same.target_eq (ht : t < ∏ j, m j) (hf : PrefixShift f) (h : Same i.val x y)
    (N : Planes F) : target f t N x i = target f t N y i := by
  rw [target, target, h.shift hf, (h.mate_eq ht N).shift hf]

def entry (f : Shifts F) (t : ℕ) (x : ChartWord m F) (i : Fin 16) : Row (m i) F :=
  ((x.1 i, complement t x.1 i), x.2 i - f i x.2)

theorem entry_right (f : Shifts F) (t : ℕ) (N : Planes F) (x : ChartWord m F) (i : Fin 16) :
    target f t N x i - (entry f t x i).2 = (mate t N x).2 i - f i (mate t N x).2 := by
  simp only [entry, target, mate, Pi.sub_apply]
  abel

theorem Same.entry_eq (ht : t < ∏ j, m j) (hf : PrefixShift f) (h : Same n x y)
    (hi : i.val < n) : entry f t x i = entry f t y i := by
  have hy := (h i hi).1
  have hb := complement_prefix ht (x := x.1) (y := y.1) (fun j hj ↦ (h j hj).1) i hi
  simp only [entry, hy, hb, (h i hi).2, (h.mono hi.le).shift hf]

theorem Same.extend (hf : PrefixShift f) (h : Same i.val x y)
    (he : entry f t x i = entry f t y i) : Same (i.val + 1) x y := by
  intro j hj
  by_cases hji : j = i
  · subst j
    have hh := congrArg Prod.snd he
    simp only [entry, h.shift hf, sub_left_inj] at hh
    exact ⟨congrArg (fun w ↦ w.1.1) he, hh⟩
  · exact h j (by omega)

variable [DecidableEq F] [Fintype F] {A : Atlas m F}

theorem entry_mem (A : Atlas m F) (f : Shifts F) (t : ℕ) (N : Planes F)
    (x : ChartWord m F) (i : Fin 16) :
    entry f t x i ∈ (A i).rows (residue t x i) (target f t N x i) ↔
      x.2 i - f i x.2 ∈ (A i).E (x.1 i) ∧
        (mate t N x).2 i - f i (mate t N x).2 ∈ (A i).E ((mate t N x).1 i) := by
  rw [Chart.mem_rows, residues_mod (residue_lt _ _ _), entry_right]
  exact and_iff_right rfl

theorem entry_code (A : Atlas m F) (f : Shifts F) (t : ℕ) (N : Planes F)
    (x : ChartWord m F) (i : Fin 16) :
    (A i).code (target f t N x i) (entry f t x i) = pairLetters A f (pair t N x) i := by
  rw [Chart.code, entry_right]
  rfl

theorem pair_mem (ht : t < ∏ j, m j) :
    pair t N x ∈ wordPairs A f t N ↔
      ∀ i, entry f t x i ∈ (A i).rows (residue t x i) (target f t N x i) := by
  rw [mem_wordPairs]
  simp only [entry_mem, pair, mate, add_sub_cancel, complement_sum ht, and_true, word,
    forall_and]

theorem eq_pair (ht : t < ∏ j, m j) {w : WordPair m F} (hw : w ∈ wordPairs A f t N) :
    w = pair t N w.1 := by
  obtain ⟨_, _, hs, hi⟩ := mem_wordPairs.mp hw
  exact Prod.ext rfl (Prod.ext (complement_unique ht hi) (by
    change w.2.2 = N - w.1.2
    rw [← hs, add_sub_cancel_left]))

end Erdos66.Plane.WordTree
