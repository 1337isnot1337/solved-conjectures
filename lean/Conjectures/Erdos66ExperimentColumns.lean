module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/ExperimentColumns.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66ExperimentWord

/-! Identification of the column tests with the original ordered sums. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66.Experiment
open Grid Digit

variable {B : ℕ → ℕ} {A : Library} {c : ℝ} {q i j k N : ℕ} {F G : Tile q}

def key (i a : ℕ) (u : Fin q) : V := (i,u.val+q*a)

theorem key_inj (i a : ℕ) : Function.Injective (key (q := q) i a) := by
  intro u v h
  exact Fin.ext (Nat.add_right_cancel (congrArg Prod.snd h))

theorem key_col (i a : ℕ) (u : Fin q) : (key i a u).2 / q = a := by
  rw [key]
  dsimp only
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt u.isLt),Nat.div_eq_of_lt u.isLt,zero_add]

def maps (q i j : ℕ) : ColumnMaps (Fin q) (Fin q) V where
  left := key i
  right := key j
  col := fun v ↦ v.2/q
  left_inj := key_inj _
  right_inj := key_inj _
  left_col := key_col _
  right_col := key_col _

def pair (B : ℕ → ℕ) (A : Library) (i j : ℕ) (F G : Tile q) : NearData V q where
  A := F
  B := G
  map := maps q i j
  d := (word B A i).q
  e := (word B A j).q
  a := X B i/q
  b := X B (i+1)/q
  i := X B j/q
  j := X B (j+1)/q

def Fits (U : Word) (F : Tile q) : Prop := ∃ h : F.Periodic, U.Represents ⟨q,F,h⟩

theorem mem_column (hk : k < N+2) (hx : q ∣ X B k) (hy : q ∣ X B (k+1))
    (a : ℕ) (ha : a ∈ Ico (X B k/q) (X B (k+1)/q)) (u : Fin q) :
    key k a u ∈ S B N := by
  obtain ⟨ha,ha'⟩ := mem_Ico.mp ha
  have hl := Nat.mul_le_mul_left q ha
  have hr := Nat.mul_le_mul_left q ha'
  rw [Nat.mul_div_cancel' hx] at hl
  rw [Nat.mul_div_cancel' hy] at hr
  exact (mem_S B).mpr ⟨hk,hl.trans (in_column u.isLt _).1,(in_column u.isLt _).2.trans_le hr⟩

theorem Fits.encode (h : Fits (word B A i) F) (c : ℝ) (a x : ℕ) (hx : x ∈ F.D) :
    p c B A (key i a (F.τ x)) = sample c (word B A i).q F.density (x+q*a) := by
  obtain ⟨hf,h⟩ := h
  exact h.sampling c a x (F.lt x hx)

theorem Fits.upper (h : Fits (word B A i) F) (c : ℝ) (a : ℕ) (u : Fin q) :
    ∃ x < q, p c B A (key i a u) ≤ sample c (word B A i).q F.density (x+q*a) := by
  obtain ⟨hf,h⟩ := h
  refine ⟨u.val,u.isLt,?_⟩
  change sample _ _ _ _ ≤ sample _ _ (Word.mk q F hf).tile.density _
  rw [h.density]
  exact le_rfl

theorem sampling (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (hn : j < N) (h : Neighbors i j)
    {F G : Tile (Q B j)} (hf : Fits (word B A i) F) (hg : Fits (word B A j) G) :
    (pair B A i j F G).Sampling c (S B N) (p c B A) := by
  have hi : i < N+2 := by have := h.1; omega
  exact ⟨prob hc ht hA N,hf.choose_spec.dvd,hg.choose_spec.dvd,
    mem_column hi (h.dvd B le_rfl) (h.dvd B (show i ≤ i+1 by omega)),
    mem_column (by omega : j < N+2) (h.dvd B h.1) (h.dvd B (h.1.trans (show j ≤ j+1 by omega))),
    ⟨fun a _ ↦ hf.encode c a,fun a _ ↦ hg.encode c a⟩,
    fun a _ ↦ hf.upper c a,fun a _ ↦ hg.upper c a⟩

theorem Fits.cut_eq (h : Fits (word B A k) F) (C : Finset V) :
    cut (fun x ↦ if x%q ∈ F.D then ColumnMaps.selected C (key k (x/q) (F.τ (x%q))) else 0)
      (X B k) (X B (k+1)) = cut (memWeight (selected B A C)) (X B k) (X B (k+1)) := by
  obtain ⟨hf,h⟩ := h
  funext x
  unfold cut
  split <;> rename_i hx
  · rw [memWeight, selected_iff B A hx.1 hx.2]
    have hd : x%q ∈ F.D ↔ x % (word B A k).q ∈ (word B A k).D := h.support x
    have he : key k (x/q) (F.τ (x%q)) = (k,(word B A k).encode x) := by
      rw [hf,← h.label]
      rfl
    simp only [he,hd,ColumnMaps.selected]
    split_ifs <;> tauto
  · rfl

def discrepancy (c : ℝ) (B : ℕ → ℕ) (A : Library) (i j : ℕ) (C : Finset V) (n : ℕ) :=
  let f := memWeight (selected B A C)
  let g := weight c
  |conv (cut f (X B i) (X B (i+1))) (cut f (X B j) (X B (j+1))) n -
   conv (cut g (X B i) (X B (i+1))) (cut g (X B j) (X B (j+1))) n|

theorem error_eq (c : ℝ) (h : Neighbors i j)
    {F G : Tile (Q B j)} (hf : Fits (word B A i) F) (hg : Fits (word B A j) G) :
    (pair B A i j F G).error c = discrepancy c B A i j := by
  funext C n
  simp only [NearData.error,NearData.left,NearData.right,pair,maps,
    Nat.mul_div_cancel' (h.dvd B le_rfl), Nat.mul_div_cancel' (h.dvd B (show i ≤ i+1 by omega)),
    Nat.mul_div_cancel' (h.dvd B h.1), Nat.mul_div_cancel' (h.dvd B (h.1.trans (show j ≤ j+1 by omega))),
    discrepancy]
  exact congrArg₂ (fun u v ↦ |conv u v n -
    conv (cut (weight c) (X B i) (X B (i+1))) (cut (weight c) (X B j) (X B (j+1))) n|)
    (hf.cut_eq C) (hg.cut_eq C)

end Erdos66.Experiment
