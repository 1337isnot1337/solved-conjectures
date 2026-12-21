module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteEnlarge.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteDyadic

/-! Enlarge each actual dyadic band to a whole word, padding the old
top with zero bits. Its encoded fiber is preserved by this operation. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

variable {B : ℕ → ℕ} {A : Library} {i j y z n : ℕ} {g : Grid} {b p T l : ℝ}

theorem slice_formula (A : Library) (h : g.Valid) (hy : g.m ≤ y) (hz : y ≤ z) :
    g.slice A y 0 z =
      (g.lower A).join ((Word.free (y-g.m)).join (Word.frozen (z-y))) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (hy.trans hz)
  have hr : g.Released g.m t := Or.inl le_rfl
  have he : g.slice A y 0 g.m = g.lower A := (full_eq g A (by omega)).symm
  rw [slice_add,zero_add,he,hr.clip A h y,min_eq_right (by omega),
    show t-(y-g.m)=g.m+t-y by omega]

theorem slice_reads (h : g.Valid) (ha : Radices A) (hy : g.m ≤ y) (hz : y ≤ z)
    (hn : n < 2^y) (hm : n % (g.lower A).q ∈ (g.lower A).D) :
    n ∈ (g.slice A y 0 z).D ∧ (g.slice A y 0 z).code n = (g.lower A).encode n := by
  have hq := lower_radix h ha
  have hd := (power_div hq hy n).mpr hn
  have hz' : n / (g.lower A).q < 2^(y-g.m+(z-y)) := hd.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  rw [slice_formula A h hy hz, Word.join_mem,Word.free_frozen_D,mem_range, Word.join_code,
    Word.free_frozen_code,Nat.mod_eq_of_lt hz']
  exact ⟨⟨hm,hd⟩,rfl⟩

structure Enclosed (B : ℕ → ℕ) (A : Library) (i y : ℕ) (D : Word) : Prop where
  all : (labels B A (i,y)).biUnion (classSet B A) ⊆ D.D
  point : ∀ v ∈ labels B A (i,y), ∃ a ∈ D.D, classSet B A v ⊆ D.fiber a

theorem enclosed (hA : Prepared B A) (hs : Spans B i y) (hz : y ≤ z) :
    Enclosed B A i y ((schedule B i).slice A y 0 z) := by
  let D := (schedule B i).slice A y 0 z
  have hread (v : V) (hv : v ∈ labels B A (i,y)) (x : ℕ) (hx : x ∈ classSet B A v) :
      x ∈ D.D ∧ D.code x = v.2 := by
    have hdy := class_in_dyad hA hs hv hx
    obtain ⟨_,hm,hc⟩ := mem_class.mp hx
    rw [(mem_labels.mp hv).1] at hm hc
    obtain ⟨h1,h2⟩ := slice_reads (valid B i) hA.radix hs.lower.le hz (mem_Ico.mp hdy).2 hm
    exact ⟨h1,h2.trans hc⟩
  constructor
  · intro x hx
    obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hx
    exact (hread v hv x hx).1
  · intro v hv
    obtain ⟨he,x,hx,hm,hc⟩ := mem_labels.mp hv
    have hmem : x ∈ classSet B A v := by
      rw [mem_class,he]
      exact ⟨hs.stage hx,hm,hc⟩
    obtain ⟨h1,h2⟩ := hread v hv x hmem
    refine ⟨x,h1,?_⟩
    intro n hn
    obtain ⟨h3,h4⟩ := hread v hv n hn
    exact (D.mem_fiber x n).mpr ⟨h3,h4.trans h2.symm⟩

theorem Frame.positioned (H : Frame B A i j y (√(log l)) b p T)
    (hl : 1 ≤ log l) (h₁ : Spans B i y) (h₂ : Spans B j z) (hy : y ≤ z) :
    Positioned (labels B A (i,y)) (labels B A (j,z)) (classSet B A) (classSet B A)
      (freeStrings (schedule B i) y) (freeStrings (schedule B j) z)
      (topRatio (schedule B j) y z) T b p ((log l)^(2*(schedule B j).d)) (schedule B j).d := by
  have hx := enclosed H.prepared h₁ hy
  have hz : Enclosed B A j z ((schedule B j).full A 0 z) := by
    rw [full,zero_add]
    exact enclosed H.prepared h₂ le_rfl
  intro a ha u hu
  obtain ⟨m,hm,hm'⟩ := hx.point a ha
  obtain ⟨n,hn,hn'⟩ := hz.point u hu
  obtain ⟨E,hnE,hk,ht,hf⟩ := H.complete hl hy h₂.lower.le m hm n hn
  exact ⟨E.align hx.all hz.all hm' hn' hnE hk ht hf⟩

end Erdos66.Remote
