module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteNetwork.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteDyadic

/-! Splitting the actual finite experiment into a bipartite graph.
The left side contains every earlier stage before the omitted neighbor.
Only the segment below the prescribed binary cutoff is handled separately. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

def oldBands (B : ℕ → ℕ) (j k : ℕ) : Finset (ℕ × ℕ) :=
  ((range j) ×ˢ (range (bits B j + 1))).filter
    fun d ↦ d.1 + 2 ≤ j ∧ Spans B d.1 d.2 ∧ k < d.2

def newBands (B : ℕ → ℕ) (j : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc (bits B j) (bits B (j+1))).image fun z ↦ (j,z)

variable {B : ℕ → ℕ} {A : Library} {i j k y n N : ℕ} {v : V}

theorem mem_old :
    (i,y) ∈ oldBands B j k ↔ i + 2 ≤ j ∧ Spans B i y ∧ k < y := by
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨?_,h⟩⟩
  have hi := h.1
  exact mk_mem_product (mem_range.mpr (by omega)) (mem_range.mpr (Nat.lt_succ_of_le
    (h.2.1.2.trans ((strict_bits B).monotone (by omega)))))

theorem mem_new :
    (i,y) ∈ newBands B j ↔ i = j ∧ Spans B i y := by
  constructor
  · intro h
    obtain ⟨z,hz,hz'⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz'
    exact ⟨rfl,mem_Ioc.mp hz⟩
  · rintro ⟨rfl,h⟩
    exact mem_image.mpr ⟨y,mem_Ioc.mpr h,rfl⟩

def network (B : ℕ → ℕ) (A : Library) (j k : ℕ) : BipartiteLabels V V V where
  left := (oldBands B j k).biUnion (labels B A)
  right := (newBands B j).biUnion (labels B A)
  l := id
  r := id
  l_inj := Set.injOn_id _
  r_inj := Set.injOn_id _
  sep := by
    intro v hv u hu he
    change v = u at he
    subst u
    obtain ⟨⟨i,y⟩,hd,hv⟩ := mem_biUnion.mp hv
    obtain ⟨⟨i',y'⟩,hd',hu⟩ := mem_biUnion.mp hu
    have h₁ := (mem_old.mp hd).1
    have h₂ := (mem_new.mp hd').1
    have h₃ := (mem_labels.mp hv).1.symm.trans (mem_labels.mp hu).1
    omega

theorem vertices_subset {α β γ : Type*} (D : BipartiteLabels α β γ) {S : Finset γ}
    (hl : ∀ x ∈ D.left, D.l x ∈ S) (hr : ∀ y ∈ D.right, D.r y ∈ S) : D.vertices ⊆ S := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact hl u hu
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact hr u hu

theorem network_vertices (hA : Prepared B A) (hj : j < N+2) (k : ℕ) :
    (network B A j k).vertices ⊆ S B N := by
  have hh : ∀ i y, i ≤ j → Spans B i y → ∀ v ∈ labels B A (i,y), v ∈ S B N := by
    intro i y hi hs v hv
    obtain ⟨he,hd⟩ := label_dyad hA hs hv
    change (v.1,v.2) ∈ S B N
    rw [he]
    exact (mem_S B).mpr ⟨hi.trans_lt hj,hs.stage hd⟩
  apply vertices_subset
  · intro u hu
    obtain ⟨⟨i,y⟩,hd,hu⟩ := mem_biUnion.mp hu
    obtain ⟨hi,hs,_⟩ := mem_old.mp hd
    exact hh i y (by omega) hs u hu
  · intro u hu
    obtain ⟨⟨i,y⟩,hd,hu'⟩ := mem_biUnion.mp hu
    obtain ⟨he,hs⟩ := mem_new.mp hd
    exact hh i y he.le hs u hu'

theorem find_band (hl : X B i ≤ n) (hu : n < X B (i+1)) :
    ∃ y, Spans B i y ∧ n ∈ dyad y := by
  have hh : ∃ y : ℕ, n < 2^y := ⟨n,Nat.lt_two_pow_self⟩
  let y := Nat.find hh
  have hy : n < 2^y := Nat.find_spec hh
  have hx := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^(bits B i) < 2^y from hl.trans_lt hy)
  refine ⟨y,⟨hx,Nat.find_min' hh hu⟩,mem_Ico.mpr ⟨?_,hy⟩⟩
  exact le_of_not_gt (Nat.find_min hh (show y-1 < y by omega))

theorem network_left (B : ℕ → ℕ) (A : Library) (j k : ℕ) (C : Finset V) :
    ReadLeft (network B A (j+1) k) (classSet B A) C (selected B A C) (2^k) (X B j) := by
  rintro n ⟨i,hl,hu,hm,hc⟩ hn hn'
  obtain ⟨y,hs,hd⟩ := find_band hl hu
  have hi := (strict_X B).lt_iff_lt.mp (hl.trans_lt hn')
  have hk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hn.trans_lt (mem_Ico.mp hd).2)
  obtain ⟨hv,hx⟩ := band_member hs hd hm
  exact ⟨_,mem_biUnion.mpr ⟨(i,y),mem_old.mpr ⟨by omega,hs,hk⟩,hv⟩,hx,hc⟩

theorem network_right (B : ℕ → ℕ) (A : Library) (j k : ℕ) (C : Finset V) :
    ReadRight (network B A j k) (classSet B A) C (selected B A C) (X B j) (X B (j+1)) := by
  intro n hn hl hu
  obtain ⟨hm,hc⟩ := (selected_iff B A hl hu).mp hn
  obtain ⟨y,hs,hd⟩ := find_band hl hu
  obtain ⟨hv,hx⟩ := band_member hs hd hm
  exact ⟨_,mem_biUnion.mpr ⟨(j,y),mem_new.mpr ⟨rfl,hs⟩,hv⟩,hx,hc⟩

end Erdos66.Remote
