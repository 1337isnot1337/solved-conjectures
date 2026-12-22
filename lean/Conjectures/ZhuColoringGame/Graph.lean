import Conjectures.ZhuColoringGame.Game
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.GetD

/-!
# The construction of `reversal.md`

Parameters: `k` (target chromatic number) and `h` (tree height; `h = L - 4`).
`m = k - 3`.

* `z` : the hub vertex of Section 5;
* `cl i j` : the two cliques of order `k - 1` joined to `z`;
* in each of the three copies `c : Fin 3` of the board `F`:
  `u c i` (the set `U`, 3 vertices), `a c i` (`A`, `m` vertices), `bb c i` (`B`, `m` vertices),
  `b c` (the vertex `b`), and `2k` complete binary trees `t` of height `h`, whose internal
  vertices are `node c t π` (`π` a word of length `< h`) and whose leaves are replaced by the
  fourteen-vertex gadget `lf c t w q` (`w` a word of length `h`, `q : LPos`).

Inside a leaf: core parts `X = {x 0, x 1, x 2}` and `Y = {y 0, …, y 6}`, complete bipartite;
satellite `sx` sees all of `X`; satellite `sp j` sees the pair `y (2j), y (2j+1)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace ZhuColoringGame

/-- Positions inside a leaf gadget. -/
inductive LPos
  | x (i : Fin 3)
  | y (i : Fin 7)
  | sx
  | sp (j : Fin 3)
  deriving DecidableEq, Fintype

namespace LPos

/-- Core vertices. -/
def IsCore : LPos → Prop
  | x _ => True
  | y _ => True
  | _ => False

/-- Satellites. -/
def IsSat : LPos → Prop
  | sx => True
  | sp _ => True
  | _ => False

/-- Directed adjacency inside a leaf. -/
def Adj0 : LPos → LPos → Prop
  | x _, y _ => True
  | sx, x _ => True
  | sp j, y i => i.val = 2 * j.val ∨ i.val = 2 * j.val + 1
  | _, _ => False

/-- Symmetric adjacency inside a leaf. -/
def LAdj (q q' : LPos) : Prop := Adj0 q q' ∨ Adj0 q' q

end LPos

/-- The vertex type. -/
inductive Vx (k h : ℕ)
  | z
  | cl (i : Fin 2) (j : Fin (k - 1))
  | u (c : Fin 3) (i : Fin 3)
  | a (c : Fin 3) (i : Fin (k - 3))
  | bb (c : Fin 3) (i : Fin (k - 3))
  | b (c : Fin 3)
  | node (c : Fin 3) (t : Fin (2 * k)) (π : List Bool) (hπ : π.length < h)
  | lf (c : Fin 3) (t : Fin (2 * k)) (w : List Bool) (hw : w.length = h) (q : LPos)
  deriving DecidableEq

namespace Vx

variable {k h : ℕ}

/-- The set `W` of copy `c` (satellites, internal vertices, `B` and `b`). -/
def IsW (c : Fin 3) : Vx k h → Prop
  | bb c' _ => c' = c
  | b c' => c' = c
  | node c' _ _ _ => c' = c
  | lf c' _ _ _ q => c' = c ∧ q.IsSat
  | _ => False

/-- Neighbours of the hub. -/
def ZNbr : Vx k h → Prop
  | cl _ _ => True
  | bb _ _ => True
  | b _ => True
  | node _ _ _ _ => True
  | lf _ _ _ _ q => q.IsSat
  | _ => False

/-- Directed edge relation, symmetrised by `SimpleGraph.fromRel`. -/
def E0 : Vx k h → Vx k h → Prop
  | z, w => ZNbr w
  | cl i j, cl i' j' => i = i' ∧ j ≠ j'
  | u c _, w => IsW c w
  | a c _, lf c' _ _ _ q => c = c' ∧ q.IsSat
  | a c _, b c' => c = c'
  | bb c _, lf c' _ _ _ q => c = c' ∧ q.IsCore
  | b c, lf c' _ _ _ q => c = c' ∧ q.IsCore
  | node c t π _, lf c' t' w _ q => c = c' ∧ t = t' ∧ π <+: w ∧ q.IsCore
  | lf c t w _ q, lf c' t' w' _ q' => c = c' ∧ t = t' ∧ w = w' ∧ LPos.Adj0 q q'
  | _, _ => False

end Vx

open Vx

/-- The graph `G` of Section 5 (for parameters `k`, `h = L - 4`). -/
def Gr (k h : ℕ) : SimpleGraph (Vx k h) := SimpleGraph.fromRel Vx.E0

variable {k h : ℕ}

lemma gr_adj {x y : Vx k h} : (Gr k h).Adj x y ↔ x ≠ y ∧ (E0 x y ∨ E0 y x) := by
  simp [Gr, SimpleGraph.fromRel_adj]

namespace LPos

lemma ladj_symm {q q' : LPos} : LAdj q q' ↔ LAdj q' q := by unfold LAdj; tauto

@[simp] lemma ladj_x_y (i : Fin 3) (j : Fin 7) : LAdj (x i) (y j) := Or.inl trivial
@[simp] lemma ladj_y_x (i : Fin 3) (j : Fin 7) : LAdj (y j) (x i) := Or.inr trivial
@[simp] lemma ladj_sx_x (i : Fin 3) : LAdj sx (x i) := Or.inl trivial
@[simp] lemma ladj_x_sx (i : Fin 3) : LAdj (x i) sx := Or.inr trivial

lemma ladj_x {i : Fin 3} {q : LPos} : LAdj (x i) q ↔ (∃ j, q = y j) ∨ q = sx := by
  cases q <;> simp [LAdj, Adj0]

lemma ladj_y {j : Fin 7} {q : LPos} :
    LAdj (y j) q ↔ (∃ i, q = x i) ∨ ∃ s : Fin 3, q = sp s ∧ (j.val = 2 * s.val ∨ j.val = 2 * s.val + 1) := by
  cases q <;> simp [LAdj, Adj0]

lemma ladj_sx {q : LPos} : LAdj sx q ↔ ∃ i, q = x i := by
  cases q <;> simp [LAdj, Adj0]

lemma ladj_sp {s : Fin 3} {q : LPos} :
    LAdj (sp s) q ↔ ∃ j : Fin 7, q = y j ∧ (j.val = 2 * s.val ∨ j.val = 2 * s.val + 1) := by
  cases q <;> simp [LAdj, Adj0]

lemma ladj_irrefl (q : LPos) : ¬ LAdj q q := by cases q <;> simp [LAdj, Adj0]

@[simp] lemma adj0_irrefl (q : LPos) : ¬ Adj0 q q := by cases q <;> simp [Adj0]

end LPos

open LPos

@[simp] lemma isCore_x (i : Fin 3) : (LPos.x i).IsCore := trivial
@[simp] lemma isCore_y (i : Fin 7) : (LPos.y i).IsCore := trivial
@[simp] lemma isSat_sx : LPos.sx.IsSat := trivial
@[simp] lemma isSat_sp (j : Fin 3) : (LPos.sp j).IsSat := trivial
@[simp] lemma not_isCore_sx : ¬ LPos.sx.IsCore := id
@[simp] lemma not_isCore_sp (j : Fin 3) : ¬ (LPos.sp j).IsCore := id
@[simp] lemma not_isSat_x (i : Fin 3) : ¬ (LPos.x i).IsSat := id
@[simp] lemma not_isSat_y (i : Fin 7) : ¬ (LPos.y i).IsSat := id

instance : DecidablePred LPos.IsCore := fun q => by cases q <;> simp [LPos.IsCore] <;> infer_instance
instance : DecidablePred LPos.IsSat := fun q => by cases q <;> simp [LPos.IsSat] <;> infer_instance
instance (q q' : LPos) : Decidable (LPos.Adj0 q q') := by
  cases q <;> cases q' <;> simp [LPos.Adj0] <;> infer_instance
instance (q q' : LPos) : Decidable (LPos.LAdj q q') := by unfold LPos.LAdj; infer_instance

/-- Core vertices in the same part: an opposite vertex of one is opposite to the other. -/
lemma ladj_same_part : ∀ q q' r : LPos, q.IsCore → q'.IsCore → r.IsCore → ¬ LPos.LAdj q q' →
    LPos.LAdj q r → LPos.LAdj q' r := by decide

lemma core_or_sat (q : LPos) : q.IsCore ∨ q.IsSat := by cases q <;> simp
lemma not_sat_of_core {q : LPos} (h : q.IsCore) : ¬ q.IsSat := by cases q <;> simp_all
lemma not_core_of_sat {q : LPos} (h : q.IsSat) : ¬ q.IsCore := by cases q <;> simp_all


lemma adj_z {x : Vx k h} : (Gr k h).Adj z x ↔ ZNbr x := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW]

lemma adj_cl {i : Fin 2} {j : Fin (k - 1)} {x : Vx k h} :
    (Gr k h).Adj (cl i j) x ↔ x = z ∨ ∃ j', j' ≠ j ∧ x = cl i j' := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW] <;> aesop

lemma adj_u {c i : Fin 3} {x : Vx k h} : (Gr k h).Adj (u c i) x ↔ IsW c x := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW] <;> aesop

lemma adj_a {c : Fin 3} {i : Fin (k - 3)} {x : Vx k h} :
    (Gr k h).Adj (a c i) x ↔ x = b c ∨ ∃ t w hw q, LPos.IsSat q ∧ x = lf c t w hw q := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW] <;> aesop

lemma adj_bb {c : Fin 3} {i : Fin (k - 3)} {x : Vx k h} :
    (Gr k h).Adj (bb c i) x ↔ x = z ∨ (∃ j, x = u c j) ∨
      ∃ t w hw q, LPos.IsCore q ∧ x = lf c t w hw q := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW] <;> aesop

lemma adj_b {c : Fin 3} {x : Vx k h} :
    (Gr k h).Adj (b c) x ↔ x = z ∨ (∃ j, x = u c j) ∨ (∃ j, x = a c j) ∨
      ∃ t w hw q, LPos.IsCore q ∧ x = lf c t w hw q := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW] <;> aesop

lemma adj_node {c : Fin 3} {t : Fin (2 * k)} {π : List Bool} {hπ : π.length < h} {x : Vx k h} :
    (Gr k h).Adj (node c t π hπ) x ↔ x = z ∨ (∃ j, x = u c j) ∨
      ∃ w hw q, LPos.IsCore q ∧ π <+: w ∧ x = lf c t w hw q := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW] <;> aesop

lemma adj_core {c : Fin 3} {t : Fin (2 * k)} {w : List Bool} {hw : w.length = h} {q : LPos}
    (hq : q.IsCore) {x : Vx k h} :
    (Gr k h).Adj (lf c t w hw q) x ↔ (∃ q', LAdj q q' ∧ x = lf c t w hw q') ∨
      (∃ j, x = bb c j) ∨ x = b c ∨ ∃ π hπ, π <+: w ∧ x = node c t π hπ := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW, LAdj, not_sat_of_core hq] <;> aesop

lemma adj_sat {c : Fin 3} {t : Fin (2 * k)} {w : List Bool} {hw : w.length = h} {q : LPos}
    (hq : q.IsSat) {x : Vx k h} :
    (Gr k h).Adj (lf c t w hw q) x ↔ (∃ q', LAdj q q' ∧ x = lf c t w hw q') ∨
      x = z ∨ (∃ j, x = u c j) ∨ (∃ j, x = a c j) := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW, LAdj, not_core_of_sat hq] <;> aesop

/-! ### Finiteness -/

/-- Encoding of a word of bounded length. -/
def encW (h : ℕ) (π : List Bool) : Fin h → Bool := fun i => π.getD i false

lemma encW_inj {π π' : List Bool} (hl : π.length = π'.length) (he : encW h π = encW h π')
    (hh : π.length ≤ h) : π = π' := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := congrFun he ⟨i, by omega⟩
  simp only [encW] at this
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- An injective code into a finite type. -/
def Vx.code : Vx k h → Unit ⊕ (Fin 2 × Fin (k - 1)) ⊕ (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin (k - 3)) ⊕
    (Fin 3 × Fin (k - 3)) ⊕ Fin 3 ⊕ (Fin 3 × Fin (2 * k) × Fin h × (Fin h → Bool)) ⊕
    (Fin 3 × Fin (2 * k) × (Fin h → Bool) × LPos)
  | z => Sum.inl ()
  | cl i j => Sum.inr (Sum.inl (i, j))
  | u c i => Sum.inr (Sum.inr (Sum.inl (c, i)))
  | a c i => Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, i))))
  | bb c i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, i)))))
  | b c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))
  | node c t π hπ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (c, t, ⟨π.length, hπ⟩, encW h π)))))))
  | lf c t w _ q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (c, t, encW h w, q)))))))

lemma Vx.code_injective : Function.Injective (Vx.code (k := k) (h := h)) := by
  intro x y hxy
  cases x <;> cases y <;> simp [Vx.code] at hxy ⊢ <;> try tauto
  · obtain ⟨rfl, rfl, h1, h2⟩ := hxy
    exact ⟨rfl, rfl, encW_inj h1 h2 (by omega)⟩
  · obtain ⟨rfl, rfl, h1, rfl⟩ := hxy
    rename_i hw1 _ _ hw2
    exact ⟨rfl, rfl, encW_inj (by omega) h1 (by omega), rfl⟩

instance : Finite (Vx k h) := Finite.of_injective _ Vx.code_injective

noncomputable instance : Fintype (Vx k h) := Fintype.ofFinite _

/-! ### Regions -/

/-- Membership in copy `c` of the board `F`. -/
def Vx.InF (c : Fin 3) : Vx k h → Prop
  | u c' _ => c' = c
  | a c' _ => c' = c
  | bb c' _ => c' = c
  | b c' => c' = c
  | node c' _ _ _ => c' = c
  | lf c' _ _ _ _ => c' = c
  | _ => False

/-- Copy `c` of the board `F`. -/
def Fset (k h : ℕ) (c : Fin 3) : Set (Vx k h) := {v | v.InF c}

/-- The two added cliques. -/
def Cliq (k h : ℕ) : Set (Vx k h) := {v | ∃ i j, v = cl i j}

/-- The fourteen vertices of one leaf gadget. -/
def leafSet (c : Fin 3) (t : Fin (2 * k)) (w : List Bool) (hw : w.length = h) : Set (Vx k h) :=
  {v | ∃ q, v = lf c t w hw q}

@[simp] lemma mem_Fset_u {c c' : Fin 3} {i : Fin 3} : (u c' i : Vx k h) ∈ Fset k h c ↔ c' = c := Iff.rfl
@[simp] lemma mem_Fset_a {c c' : Fin 3} {i} : (a c' i : Vx k h) ∈ Fset k h c ↔ c' = c := Iff.rfl
@[simp] lemma mem_Fset_bb {c c' : Fin 3} {i} : (bb c' i : Vx k h) ∈ Fset k h c ↔ c' = c := Iff.rfl
@[simp] lemma mem_Fset_b {c c' : Fin 3} : (b c' : Vx k h) ∈ Fset k h c ↔ c' = c := Iff.rfl
@[simp] lemma mem_Fset_node {c c' : Fin 3} {t π hπ} :
    (node c' t π hπ : Vx k h) ∈ Fset k h c ↔ c' = c := Iff.rfl
@[simp] lemma mem_Fset_lf {c c' : Fin 3} {t w hw q} :
    (lf c' t w hw q : Vx k h) ∈ Fset k h c ↔ c' = c := Iff.rfl
@[simp] lemma not_mem_Fset_z {c : Fin 3} : (z : Vx k h) ∉ Fset k h c := id
@[simp] lemma not_mem_Fset_cl {c : Fin 3} {i j} : (cl i j : Vx k h) ∉ Fset k h c := id

/-! ### A fixed-point-free involution, for parity -/

/-- Pairing of the fourteen leaf positions. -/
def LPos.swap : LPos → LPos
  | .x i => if i = 0 then .x 1 else if i = 1 then .x 0 else .y 6
  | .y j => if j = 6 then .x 2 else if j.val % 2 = 0 then .y (j + 1) else .y (j - 1)
  | .sx => .sp 0
  | .sp j => if j = 0 then .sx else if j = 1 then .sp 2 else .sp 1

lemma LPos.swap_swap : ∀ q : LPos, q.swap.swap = q := by decide
lemma LPos.swap_ne : ∀ q : LPos, q.swap ≠ q := by decide
lemma LPos.swap_core : ∀ q : LPos, q.IsCore → q.swap.IsCore := by decide

/-- Pairing of trees `t ↔ t + k`. -/
def tsw (t : Fin (2 * k)) : Fin (2 * k) :=
  ⟨(t.val + k) % (2 * k), Nat.mod_lt _ (by have := t.isLt; omega)⟩

lemma tsw_tsw (t : Fin (2 * k)) : tsw (tsw t) = t := by
  have := t.isLt
  ext; simp only [tsw]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [show t.val + k + k = t.val + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this]

lemma tsw_ne (t : Fin (2 * k)) : tsw t ≠ t := by
  have := t.isLt
  intro he
  have he' := congrArg Fin.val he
  simp only [tsw] at he'
  by_cases ht : t.val < k
  · rw [Nat.mod_eq_of_lt (show t.val + k < 2 * k by omega)] at he'; omega
  · rw [show t.val + k = (t.val - k) + 2 * k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show t.val - k < 2 * k by omega)] at he'; omega

/-- The involution. -/
def Vx.sw : Vx k h → Vx k h
  | z => z
  | cl i j => cl i.rev j
  | u c i => if i = 0 then u c 1 else if i = 1 then u c 0 else b c
  | b c => u c 2
  | a c i => bb c i
  | bb c i => a c i
  | node c t π hπ => node c (tsw t) π hπ
  | lf c t w hw q => lf c t w hw q.swap

lemma Vx.sw_sw (x : Vx k h) : x.sw.sw = x := by
  cases x with
  | z => rfl
  | cl i j => simp [sw]
  | u c i =>
    fin_cases i <;> simp [sw]
  | b c => simp [sw]
  | a c i => simp [sw]
  | bb c i => simp [sw]
  | node c t π hπ => simp [sw, tsw_tsw]
  | lf c t w hw q => simp [sw, LPos.swap_swap]

lemma Vx.sw_ne {x : Vx k h} (hx : x ≠ z) : x.sw ≠ x := by
  cases x with
  | z => exact absurd rfl hx
  | cl i j => simp only [sw, ne_eq, cl.injEq, and_true]; fin_cases i <;> decide
  | u c i => fin_cases i <;> simp [sw]
  | b c => simp [sw]
  | a c i => simp [sw]
  | bb c i => simp [sw]
  | node c t π hπ => simp [sw, tsw_ne]
  | lf c t w hw q => simp [sw, LPos.swap_ne]

lemma Vx.inF_sw {c : Fin 3} {x : Vx k h} : x.sw.InF c ↔ x.InF c := by
  cases x with
  | u c' i => fin_cases i <;> simp [sw, InF]
  | _ => simp [sw, InF]

lemma even_ncard_of_sw {S : Set (Vx k h)} (hS : ∀ x ∈ S, x.sw ∈ S) (hz : z ∉ S) :
    Even S.ncard :=
  even_ncard_of_invol Vx.sw Vx.sw_sw S (Set.toFinite _)
    (fun x hx => ⟨hS x hx, Vx.sw_ne (fun h => hz (h ▸ hx))⟩)

lemma even_Fset (c : Fin 3) : Even (Fset k h c).ncard :=
  even_ncard_of_sw (fun _ hx => Vx.inF_sw.mpr hx) not_mem_Fset_z

lemma even_Cliq : Even (Cliq k h).ncard :=
  even_ncard_of_sw (by rintro _ ⟨i, j, rfl⟩; exact ⟨i.rev, j, rfl⟩) (by rintro ⟨i, j, h⟩; cases h)

lemma even_leafSet (c : Fin 3) (t : Fin (2 * k)) (w : List Bool) (hw : w.length = h) :
    Even (leafSet c t w hw).ncard :=
  even_ncard_of_sw (by rintro _ ⟨q, rfl⟩; exact ⟨q.swap, rfl⟩) (by rintro ⟨q, h⟩; cases h)

lemma even_compl_Fset (c : Fin 3) : Even ((Set.univ \ Fset k h c) \ {z}).ncard :=
  even_ncard_of_sw (by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff] at hx ⊢
    refine ⟨fun h' => hx.1 (Vx.inF_sw.mp h'), fun h' => hx.2 ?_⟩
    rw [← Vx.sw_sw x, h']; rfl) (by simp)

/-! ### Connectivity and the clique -/

lemma gr_connected [NeZero k] : (Gr k h).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨z, fun x => ?_⟩
  have hz : ∀ y : Vx k h, ZNbr y → (Gr k h).Reachable z y := fun y hy => (adj_z.mpr hy).reachable
  have hb : ∀ c : Fin 3, (Gr k h).Reachable z (b c) := fun c => hz _ trivial
  cases x with
  | z => rfl
  | cl i j => exact hz _ trivial
  | u c i => exact (hb c).trans (adj_b.mpr (Or.inr (Or.inl ⟨i, rfl⟩))).reachable
  | a c i => exact (hb c).trans (adj_b.mpr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))).reachable
  | bb c i => exact hz _ trivial
  | b c => exact hb c
  | node c t π hπ => exact hz _ trivial
  | lf c t w hw q =>
    rcases core_or_sat q with hq | hq
    · exact (hb c).trans (adj_b.mpr (Or.inr (Or.inr (Or.inr ⟨t, w, hw, q, hq, rfl⟩)))).reachable
    · exact hz _ hq

/-- The clique `{z} ∪ (first added clique)`. -/
def bigClique (k h : ℕ) : Finset (Vx k h) :=
  insert z (Finset.univ.image (fun j : Fin (k - 1) => (cl 0 j : Vx k h)))

lemma bigClique_card (hk : 1 ≤ k) : (bigClique k h).card = k := by
  unfold bigClique
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (by
    intro j j' hj; simpa using hj), Finset.card_univ, Fintype.card_fin]
  omega

lemma bigClique_isClique : (Gr k h).IsClique (bigClique k h : Set (Vx k h)) := by
  intro x hx y hy hxy
  simp only [bigClique, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.mem_insert_iff, Set.mem_range] at hx hy
  rcases hx with rfl | ⟨j, rfl⟩ <;> rcases hy with rfl | ⟨j', rfl⟩
  · exact absurd rfl hxy
  · exact adj_z.mpr trivial
  · exact adj_cl.mpr (Or.inl rfl)
  · exact adj_cl.mpr (Or.inr ⟨j', fun h => hxy (h ▸ rfl), rfl⟩)

end ZhuColoringGame
