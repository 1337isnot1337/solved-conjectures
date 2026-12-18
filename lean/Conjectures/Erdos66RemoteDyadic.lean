module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteDyadic.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteGridTop
public import Conjectures.Erdos66ExperimentProb

/-! The dyadic band has upper endpoint 2^y. Encoding changes only
the lower digits. Consequently the variable and every point in its
fiber belong to one band, even at the first column. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

def dyad (y : ℕ) : Finset ℕ := Ico (2^(y-1)) (2^y)

def Spans (B : ℕ → ℕ) (i y : ℕ) : Prop := bits B i < y ∧ y ≤ bits B (i+1)

def labels (B : ℕ → ℕ) (A : Library) (d : ℕ × ℕ) : Finset V :=
  let W := word B A d.1
  ((dyad d.2).filter fun x ↦ x % W.q ∈ W.D).image fun x ↦ (d.1,W.encode x)

def classSet (B : ℕ → ℕ) (A : Library) (v : V) : Finset ℕ :=
  let W := word B A v.1
  (Ico (X B v.1) (X B (v.1+1))).filter fun x ↦ x % W.q ∈ W.D ∧ W.encode x = v.2

variable {B : ℕ → ℕ} {A : Library} {i j y z n : ℕ} {v : V}

theorem dyad_unique (hy : n ∈ dyad y) (hz : n ∈ dyad z) : y = z := by
  obtain ⟨hy1,hy2⟩ := mem_Ico.mp hy
  obtain ⟨hz1,hz2⟩ := mem_Ico.mp hz
  have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hy1.trans_lt hz2)
  have h2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hz1.trans_lt hy2)
  omega

theorem power_div {W : Word} {m : ℕ} (hq : W.q = 2^m) (hm : m ≤ y) (n : ℕ) :
    n / W.q < 2^(y-m) ↔ n < 2^y := by
  rw [Nat.div_lt_iff_lt_mul W.pos,hq,← pow_add,Nat.sub_add_cancel hm]

theorem encode_lt {W : Word} {m : ℕ} (hq : W.q = 2^m) (hm : m ≤ y) (n : ℕ) :
    W.encode n < 2^y ↔ n < 2^y := by
  rw [← power_div hq hm,Word.encode_div,power_div hq hm]

theorem encode_dyad {W : Word} {m : ℕ} (hq : W.q = 2^m) (hm : m < y) (n : ℕ) :
    W.encode n ∈ dyad y ↔ n ∈ dyad y := by
  have hl := not_congr (encode_lt hq (show m ≤ y-1 by omega) n)
  rw [not_lt,not_lt] at hl
  rw [dyad,mem_Ico,mem_Ico,hl,encode_lt hq hm.le]

theorem Spans.lower (h : Spans B i y) : (schedule B i).m < y :=
  lt_of_le_of_lt ((Nat.le_add_right _ _).trans (m_bounds B i).1) h.1

theorem Spans.stage (h : Spans B i y) (hn : n ∈ dyad y) :
    X B i ≤ n ∧ n < X B (i+1) := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
  exact ⟨(Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt h.1)).trans h₁,
    h₂.trans_le (Nat.pow_le_pow_right (by decide) h.2)⟩

theorem mem_labels :
    v ∈ labels B A (i,y) ↔ v.1 = i ∧
      ∃ n ∈ dyad y, n % (word B A i).q ∈ (word B A i).D ∧ (word B A i).encode n = v.2 := by
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨rfl,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,rfl⟩
  · rintro ⟨he,x,hx,hm,hc⟩
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hm⟩,Prod.ext he.symm hc⟩

theorem mem_class :
    n ∈ classSet B A v ↔ (X B v.1 ≤ n ∧ n < X B (v.1+1)) ∧
      n % (word B A v.1).q ∈ (word B A v.1).D ∧ (word B A v.1).encode n = v.2 := by
  simp only [classSet,mem_filter,mem_Ico]

theorem class_disjoint (B : ℕ → ℕ) (A : Library) (T : Finset V) :
    Set.PairwiseDisjoint (T : Set V) (classSet B A) := by
  intro v _ u _ hne
  refine disjoint_left.mpr fun n hv hu ↦ hne ?_
  obtain ⟨⟨hv,hv'⟩,_,hc⟩ := mem_class.mp hv
  obtain ⟨⟨hu,hu'⟩,_,hc'⟩ := mem_class.mp hu
  have h₁ := (strict_X B).lt_iff_lt.mp (hv.trans_lt hu')
  have h₂ := (strict_X B).lt_iff_lt.mp (hu.trans_lt hv')
  have he : v.1 = u.1 := by omega
  rw [he] at hc
  exact Prod.ext he (hc.symm.trans hc')

theorem label_dyad (hA : Prepared B A) (hs : Spans B i y) (hv : v ∈ labels B A (i,y)) :
    v.1 = i ∧ v.2 ∈ dyad y := by
  obtain ⟨he,n,hn,_,hc⟩ := mem_labels.mp hv
  exact ⟨he,hc ▸ (encode_dyad (radix hA i) hs.lower n).mpr hn⟩

theorem class_in_dyad (hA : Prepared B A) (hs : Spans B i y) (hv : v ∈ labels B A (i,y))
    (hn : n ∈ classSet B A v) : n ∈ dyad y := by
  obtain ⟨he,hd⟩ := label_dyad hA hs hv
  have hc := (mem_class.mp hn).2.2
  rw [he] at hc
  exact (encode_dyad (radix hA i) hs.lower n).mp (hc.symm ▸ hd)

theorem labels_bands (hA : Prepared B A) {T : Finset (ℕ × ℕ)}
    (hs : ∀ d ∈ T, Spans B d.1 d.2) : Bands (T.biUnion (labels B A)) T (labels B A) := by
  refine ⟨?_,?_⟩
  · ext v
    simp only [mem_biUnion]
  intro d hd e he hne
  refine disjoint_left.mpr fun v hv hv' ↦ hne ?_
  obtain ⟨h₁,h₂⟩ := label_dyad hA (hs d hd) hv
  obtain ⟨h₃,h₄⟩ := label_dyad hA (hs e he) hv'
  exact Prod.ext (h₁.symm.trans h₃) (dyad_unique h₂ h₄)

theorem band_member (hs : Spans B i y) (hn : n ∈ dyad y)
    (hm : n % (word B A i).q ∈ (word B A i).D) :
    (i,(word B A i).encode n) ∈ labels B A (i,y) ∧
    n ∈ classSet B A (i,(word B A i).encode n) :=
  ⟨mem_labels.mpr ⟨rfl,n,hn,hm,rfl⟩,mem_class.mpr ⟨hs.stage hn,hm,rfl⟩⟩

end Erdos66.Remote
