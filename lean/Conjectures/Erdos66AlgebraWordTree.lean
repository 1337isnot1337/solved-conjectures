module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraWordTree.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraWordPrefix

/-!
Section 4.2. Prefixes are stored as words whose unused suffix is fixed.
At the next position every allowed planar row has exactly one extension.
Restrictions on the available rows can depend on the plane and its local target.
-/

@[expose] public section

namespace Erdos66.Plane.WordTree

open Finset Remote
open scoped Classical

variable {m : Fin 16 → ℕ} {F : Type*} {n t : ℕ} {x y : ChartWord m F} {i : Fin 16}

def clip (base : ChartWord m F) (n : ℕ) (x : ChartWord m F) : ChartWord m F :=
  (fun j ↦ if j.val < n then x.1 j else base.1 j,
    fun j ↦ if j.val < n then x.2 j else base.2 j)

theorem clip_same (base : ChartWord m F) (n : ℕ) (x : ChartWord m F) :
    Same n (clip base n x) x := by
  intro j hj
  simp [clip, hj]

theorem Same.clip_eq (h : Same n x y) (base : ChartWord m F) :
    clip base n x = clip base n y := by
  apply Prod.ext
  · funext j
    by_cases hj : j.val < n
    · simp [clip, hj, (h j hj).1]
    · simp [clip, hj]
  · funext j
    by_cases hj : j.val < n
    · simp [clip, hj, (h j hj).2]
    · simp [clip, hj]

theorem clip_fix (base : ChartWord m F) (n : ℕ) (x : ChartWord m F) :
    clip base n (clip base n x) = clip base n x := (clip_same base n x).clip_eq base

theorem clip_zero (base x : ChartWord m F) : clip base 0 x = base := by
  simp [clip]

theorem clip_full (base x : ChartWord m F) : clip base 16 x = x :=
  (clip_same base 16 x).ext

variable [Field F] {f : Shifts F}

theorem extend_row (ht : t < ∏ j, m j) (hf : PrefixShift f) (base : ChartWord m F)
    {r : Row (m i) F} (hr : r.1 ∈ residues (m i) (residue t x i)) :
    ∃ y : ChartWord m F, Same i.val y x ∧ clip base (i.val + 1) y = y ∧
      entry f t y i = r := by
  let z : ChartWord m F :=
    (Function.update x.1 i r.1.1, Function.update x.2 i (r.2 + f i x.2))
  have hz : Same i.val z x := by
    intro j hj
    have hne : j ≠ i := by omega
    exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩
  have hl : z.1 i = r.1.1 := Function.update_self _ _ _
  have hv : z.2 i = r.2 + f i x.2 := Function.update_self _ _ _
  have hu := (residues_mod (residue_lt t x i) r.1).mp hr
  have hg := (hz.residue_eq ht).trans hu.symm
  unfold residue at hg
  rw [hl] at hg
  have hj : complement t z.1 i = r.1.2 := fin_eq (Nat.ModEq.add_left_cancel' _ hg)
  have he : entry f t z i = r := by
    rw [entry, hl, hj, hz.shift hf, hv, add_sub_cancel_right]
  let y := clip base (i.val + 1) z
  have hy : Same (i.val + 1) y z := clip_same _ _ _
  exact ⟨y, (hy.mono (Nat.le_succ _)).trans hz, clip_fix _ _ _,
    (hy.entry_eq ht hf (Nat.lt_succ_self i.val)).trans he⟩

structure Process (m : Fin 16 → ℕ) (F : Type*) [Field F] where
  f : Shifts F
  t : ℕ
  N : Planes F
  ht : t < ∏ j, m j
  hf : PrefixShift f
  base : ChartWord m F

abbrev Selection (m : Fin 16 → ℕ) (F : Type*) :=
  (i : Fin 16) → ℕ → F × F → Finset (Row (m i) F)

def Valid (Q : Selection m F) : Prop :=
  ∀ i h s, ∀ r ∈ Q i h s, r.1 ∈ residues (m i) h

namespace Process

variable (P : Process m F) (Q : Selection m F)

def allowed (x : ChartWord m F) (i : Fin 16) : Finset (Row (m i) F) :=
  Q i (residue P.t x i) (target P.f P.t P.N x i)

theorem allowed_eq (h : Same i.val x y) : P.allowed Q x i = P.allowed Q y i := by
  rw [allowed, allowed, h.residue_eq P.ht, h.target_eq P.ht P.hf]

variable [DecidableEq F] [Fintype F]

noncomputable def nodes (n : ℕ) : Finset (ChartWord m F) :=
  univ.filter fun x ↦ clip P.base n x = x ∧
    ∀ i : Fin 16, i.val < n → entry P.f P.t x i ∈ P.allowed Q x i

noncomputable def children (i : Fin 16) (x : ChartWord m F) : Finset (ChartWord m F) :=
  (P.nodes Q (i.val + 1)).filter fun y ↦ clip P.base i.val y = x

theorem mem_nodes : x ∈ P.nodes Q n ↔ clip P.base n x = x ∧
    ∀ i : Fin 16, i.val < n → entry P.f P.t x i ∈ P.allowed Q x i := by
  simp only [nodes, mem_filter, mem_univ, true_and]

theorem zero_nodes : P.nodes Q 0 = {P.base} := by
  ext x
  simp only [mem_nodes, clip_zero, Nat.not_lt_zero, false_implies, implies_true,
    and_true, mem_singleton, eq_comm]

theorem lower_node {a : ℕ} (ha : a ≤ n) (hx : x ∈ P.nodes Q n) :
    clip P.base a x ∈ P.nodes Q a := by
  refine (P.mem_nodes Q).mpr ⟨clip_fix _ _ _, ?_⟩
  intro j hj
  have h := clip_same P.base a x
  rw [h.entry_eq P.ht P.hf hj, P.allowed_eq Q (h.mono hj.le)]
  exact ((P.mem_nodes Q).mp hx).2 j (hj.trans_le ha)

theorem mem_children (hx : x ∈ P.nodes Q i.val) :
    y ∈ P.children Q i x ↔
      Same i.val y x ∧ clip P.base (i.val + 1) y = y ∧
        entry P.f P.t y i ∈ P.allowed Q x i := by
  rw [children, mem_filter, mem_nodes]
  constructor
  · rintro ⟨⟨hy, hv⟩, he⟩
    have h : Same i.val y x := by rw [← he]; exact (clip_same _ _ _).symm
    rw [← P.allowed_eq Q h]
    exact ⟨h, hy, hv _ (Nat.lt_succ_self _)⟩
  · rintro ⟨h, hy, hv⟩
    obtain ⟨hfix, hall⟩ := (P.mem_nodes Q).mp hx
    refine ⟨⟨hy, ?_⟩, (h.clip_eq _).trans hfix⟩
    intro j hj
    by_cases he : j = i
    · subst j
      rw [P.allowed_eq Q h]
      exact hv
    · have hj' : j.val < i.val := by omega
      rw [h.entry_eq P.ht P.hf hj', P.allowed_eq Q (h.mono hj'.le)]
      exact hall j hj'

theorem children_card (hq : Valid Q) (hx : x ∈ P.nodes Q i.val) :
    (P.children Q i x).card = (P.allowed Q x i).card := by
  apply card_bij (fun y _ ↦ entry P.f P.t y i)
  · intro y hy
    exact ((P.mem_children Q hx).mp hy).2.2
  · intro y hy z hz he
    obtain ⟨hyx, hcy, _⟩ := (P.mem_children Q hx).mp hy
    obtain ⟨hzx, hcz, _⟩ := (P.mem_children Q hx).mp hz
    have hh := (hyx.trans hzx.symm).extend P.hf he
    exact hcy.symm.trans ((hh.clip_eq _).trans hcz)
  · intro r hr
    obtain ⟨y, hy, hc, he⟩ := extend_row P.ht P.hf P.base
      (x := x) (i := i) (r := r) (hq i _ _ r hr)
    exact ⟨y, (P.mem_children Q hx).mpr ⟨hy, hc, he ▸ hr⟩, he⟩

theorem next_card (hq : Valid Q) (i : Fin 16) :
    (P.nodes Q (i.val + 1)).card = ∑ x ∈ P.nodes Q i.val, (P.allowed Q x i).card := by
  have h : Set.MapsTo (clip P.base i.val) (P.nodes Q (i.val + 1)) (P.nodes Q i.val) :=
    fun _ hx ↦ P.lower_node Q (Nat.le_succ _) hx
  rw [card_eq_sum_card_fiberwise h]
  exact sum_congr rfl (fun _ hx ↦ P.children_card Q hq hx)

end Process

end Erdos66.Plane.WordTree
