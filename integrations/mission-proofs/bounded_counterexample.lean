-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeJandhyalaFanGain.Proof_bounded_counterexample.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeJandhyalaFanGain

open Prove2MeJandhyalaFanGain

namespace Prove2MeJandhyalaFanGain.Proof_bounded_counterexample

inductive FGV (n : ℕ) where
  | ctr (s : Bool) (i : Fin 5) (v : Fin n) : FGV n
  | leaf (s : Bool) (i : Fin 5) (v : Fin n) (m : Fin 16) : FGV n
  deriving DecidableEq, Fintype

inductive FGC (n g : ℕ) where
  | conn (v : Fin n) (a b : Fin 5) (t : Bool) : FGC n g
  | priv (s : Bool) (i : Fin 5) (e : Sym2 (Fin n)) : FGC n g
  | grp (s : Bool) (i : Fin 5) (z : Fin g) : FGC n g
  deriving DecidableEq, Fintype

open scoped Classical in
/-- grouping data on a base graph -/
structure FGData (n g : ℕ) where
  F : SimpleGraph (Fin n)
  tri : ∀ x y z, F.Adj x y → F.Adj y z → ¬ F.Adj z x
  r : Fin n → ℕ
  r_pos : ∀ v, 1 ≤ r v
  r_le : ∀ v, r v ≤ 17
  Q : Fin n → ℕ → Fin g
  Q_inj : ∀ v a b, a < r v → b < r v → Q v a = Q v b → a = b
  col : Fin n → Fin n → Fin g
  col_symm : ∀ x y, col x y = col y x
  col_mem : ∀ x y, F.Adj x y → ∃ m, m < r x ∧ Q x m = col x y
  col_uniq : ∀ x y a b, F.Adj x y → a < r x → b < r y → Q x a = Q y b → Q x a = col x y
  deg_le : ∀ x, (Finset.univ.filter fun y => F.Adj x y).card ≤ 19
  mult : ∀ x m, m < r x →
    (Finset.univ.filter fun y => F.Adj x y ∧ col x y = Q x m).card
      + (if 0 < m then 1 else 0) + (if m + 1 < r x then 1 else 0) ≤ 3

def FGData.adj {n g : ℕ} (D : FGData n g) : FGV n → FGV n → Prop
  | .ctr s i v, .ctr s' i' v' => (s = s' ∧ i = i' ∧ D.F.Adj v v') ∨ (s ≠ s' ∧ v = v')
  | .ctr s i v, .leaf s' i' v' m => s = s' ∧ i = i' ∧ v = v' ∧ m.val + 1 < D.r v
  | .leaf s' i' v' m, .ctr s i v => s = s' ∧ i = i' ∧ v = v' ∧ m.val + 1 < D.r v
  | .leaf _ _ _ _, .leaf _ _ _ _ => False

def FGData.ls {n g : ℕ} (D : FGData n g) : FGV n → FGC n g → Prop
  | .ctr s i v, .conn w a b _ => w = v ∧ (if s then b = i else a = i)
  | .ctr s i v, .priv s' i' e => s' = s ∧ i' = i ∧ ∃ w, D.F.Adj v w ∧ e = s(v, w)
  | .ctr s i v, .grp s' i' z => s' = s ∧ i' = i ∧ ∃ m, m < D.r v ∧ D.Q v m = z
  | .leaf s i v m, .grp s' i' z => s' = s ∧ i' = i ∧ m.val + 1 < D.r v ∧
      (z = D.Q v m.val ∨ z = D.Q v (m.val + 1))
  | .leaf _ _ _ _, _ => False

/-- a full proper colouring from the lists -/
structure FGFull {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g)) : Prop where
  symm : ∀ x y, J x y = J y x
  mem : ∀ x y c, J x y = some c → D.adj x y ∧ D.ls x c ∧ D.ls y c
  proper : ∀ x y z c, J x y = some c → J x z = some c → y = z
  full : ∀ x y, D.adj x y → ∃ c, J x y = some c

def FGmiss {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (x : FGV n) (c : FGC n g) : Prop := D.ls x c ∧ ∀ y, J x y ≠ some c

def FGfan {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (x : FGV n) (c : FGC n g) : Prop :=
  ∃ a, FGmiss D J x a ∧ Relation.ReflTransGen (fun b d => ∃ y, FGmiss D J y b ∧ J x y = some d) a c

def FGsh {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (x y : FGV n) : Prop := D.adj x y ∧ ∃ c, FGmiss D J x c ∧ FGmiss D J y c

def FGconf {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (x y : FGV n) : Prop :=
  D.adj x y ∧ (∃ z, FGsh D J x z) ∧ (∃ z, FGsh D J y z) ∧ (∃ c, FGfan D J x c ∧ FGfan D J y c) ∧
    ∃ i, J x y = some i ∧ ¬ FGfan D J x i ∧ ¬ FGfan D J y i

theorem FG_adj_symm {n g : ℕ} (D : FGData n g) (x y : FGV n) (h : D.adj x y) : D.adj y x := by
  cases x <;> cases y <;> simp only [FGData.adj] at h ⊢
  · rcases h with ⟨a, b, c⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.symm, b.symm, c.symm⟩
    · exact Or.inr ⟨Ne.symm a, b.symm⟩
  · exact h
  · exact h

theorem FG_tri {n g : ℕ} (D : FGData n g) (x y z : FGV n) (h1 : D.adj x y) (h2 : D.adj y z) :
    ¬ D.adj z x := by
  intro h3
  cases x <;> cases y <;> cases z <;> simp only [FGData.adj] at h1 h2 h3
  · rename_i s i v s' i' v' s'' i'' v''
    rcases h1 with ⟨a, b, c⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨a', b', c'⟩ | ⟨a', b'⟩ <;>
      rcases h3 with ⟨a'', b'', c''⟩ | ⟨a'', b''⟩
    · exact D.tri _ _ _ c c' c''
    · exact a'' (by rw [a, a'])
    · exact a' (by rw [← a, a''])
    · subst b' b''; exact c.ne rfl
    · exact a (by rw [← a'', a'])
    · subst b b''; exact c'.ne rfl
    · subst b b'; exact c''.ne rfl
    · cases s <;> cases s' <;> cases s'' <;> simp_all
  · obtain ⟨rfl, rfl, rfl, _⟩ := h2
    obtain ⟨rfl, rfl, rfl, _⟩ := h3
    rcases h1 with ⟨_, _, c⟩ | ⟨a, _⟩
    · exact c.ne rfl
    · exact a rfl
  · obtain ⟨rfl, rfl, rfl, _⟩ := h1
    obtain ⟨rfl, rfl, rfl, _⟩ := h2
    rcases h3 with ⟨_, _, c⟩ | ⟨a, _⟩
    · exact c.ne rfl
    · exact a rfl
  · obtain ⟨rfl, rfl, rfl, _⟩ := h1
    obtain ⟨rfl, rfl, rfl, _⟩ := h3
    rcases h2 with ⟨_, _, c⟩ | ⟨a, _⟩
    · exact c.ne rfl
    · exact a rfl

/-- colours common to the two ends of a base edge -/
theorem FG_common_base {n g : ℕ} (D : FGData n g) (s : Bool) (i : Fin 5) (v w : Fin n)
    (h : D.F.Adj v w) (c : FGC n g) (h1 : D.ls (.ctr s i v) c) (h2 : D.ls (.ctr s i w) c) :
    c = .priv s i s(v, w) ∨ c = .grp s i (D.col v w) := by
  cases c with
  | conn a b c t =>
    simp only [FGData.ls] at h1 h2
    exact absurd (h1.1.symm.trans h2.1) h.ne
  | priv s' i' e =>
    simp only [FGData.ls] at h1 h2
    obtain ⟨rfl, rfl, a, ha, rfl⟩ := h1
    obtain ⟨_, _, b, hb, he⟩ := h2
    left
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h3, _⟩ | ⟨_, h4⟩
    · exact absurd h3 h.ne
    · rw [h4]
  | grp s' i' z =>
    simp only [FGData.ls] at h1 h2
    obtain ⟨rfl, rfl, a, ha, rfl⟩ := h1
    obtain ⟨_, _, b, hb, he⟩ := h2
    right
    rw [D.col_uniq v w a b h ha hb he.symm]

/-- colours common to the two ends of a connecting edge -/
theorem FG_common_conn {n g : ℕ} (D : FGData n g) (i i' : Fin 5) (v : Fin n)
    (c : FGC n g) (h1 : D.ls (.ctr false i v) c) (h2 : D.ls (.ctr true i' v) c) :
    ∃ t, c = .conn v i i' t := by
  cases c with
  | conn a b c t =>
    simp [FGData.ls] at h1 h2
    exact ⟨t, by rw [h1.1, h1.2, h2.2]⟩
  | priv s' i' e =>
    simp only [FGData.ls] at h1 h2
    exact absurd (h1.1.symm.trans h2.1) (by simp)
  | grp s' i' z =>
    simp only [FGData.ls] at h1 h2
    exact absurd (h1.1.symm.trans h2.1) (by simp)

theorem FG_conn_only {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (i i' : Fin 5) (v : Fin n) (t : Bool) (x : FGV n)
    (h : J (.ctr false i v) x = some (.conn v i i' t) ) : x = .ctr true i' v := by
  obtain ⟨h1, _, h3⟩ := hJ.mem _ _ _ h
  cases x with
  | ctr s a w =>
    cases s
    · simp only [FGData.ls, FGData.adj] at h1 h3
      rcases h1 with ⟨_, _, h⟩ | ⟨h, _⟩
      · exact absurd h3.1 h.ne
      · exact absurd rfl h
    · simp [FGData.ls] at h3
      rw [h3.1, h3.2]
  | leaf s a w m => simp [FGData.ls] at h3

theorem FG_conn_only' {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (i i' : Fin 5) (v : Fin n) (t : Bool) (x : FGV n)
    (h : J (.ctr true i' v) x = some (.conn v i i' t) ) : x = .ctr false i v := by
  obtain ⟨h1, _, h3⟩ := hJ.mem _ _ _ h
  cases x with
  | ctr s a w =>
    cases s
    · simp [FGData.ls] at h3
      rw [h3.1, h3.2]
    · simp only [FGData.ls, FGData.adj] at h1 h3
      rcases h1 with ⟨_, _, h⟩ | ⟨h, _⟩
      · exact absurd h3.1 h.ne
      · exact absurd rfl h
  | leaf s a w m => simp [FGData.ls] at h3

theorem FG_conn_sh {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (i i' : Fin 5) (v : Fin n) :
    FGsh D J (.ctr false i v) (.ctr true i' v) := by
  have ha : D.adj (.ctr false i v) (.ctr true i' v) := by simp [FGData.adj]
  refine ⟨ha, ?_⟩
  obtain ⟨c, hc⟩ := hJ.full _ _ ha
  obtain ⟨_, h1, h2⟩ := hJ.mem _ _ _ hc
  obtain ⟨t, rfl⟩ := FG_common_conn D i i' v c h1 h2
  refine ⟨.conn v i i' (!t), ⟨by simp [FGData.ls], ?_⟩, ⟨by simp [FGData.ls], ?_⟩⟩
  · intro y hy
    have := FG_conn_only D J hJ _ _ _ _ _ hy
    subst this
    rw [hc] at hy
    simp at hy
  · intro y hy
    have := FG_conn_only' D J hJ _ _ _ _ _ hy
    subst this
    rw [hJ.symm, hc] at hy
    simp at hy

theorem FG_leaf_col {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (s : Bool) (i : Fin 5) (v : Fin n) (m : Fin 16) (hm : m.val + 1 < D.r v) :
    J (.ctr s i v) (.leaf s i v m) = some (.grp s i (D.Q v m.val)) ∨
    J (.ctr s i v) (.leaf s i v m) = some (.grp s i (D.Q v (m.val + 1))) := by
  have ha : D.adj (.ctr s i v) (.leaf s i v m) := by simp [FGData.adj, hm]
  obtain ⟨c, hc⟩ := hJ.full _ _ ha
  obtain ⟨_, _, h2⟩ := hJ.mem _ _ _ hc
  cases c with
  | conn a b c t => simp [FGData.ls] at h2
  | priv s' i' e => simp [FGData.ls] at h2
  | grp s' i' z =>
    simp only [FGData.ls] at h2
    obtain ⟨rfl, rfl, _, rfl | rfl⟩ := h2
    · exact Or.inl hc
    · exact Or.inr hc

theorem FG_root {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (s : Bool) (i : Fin 5) (v : Fin n) :
    ∃ t, t < D.r v ∧
      (∀ m : Fin 16, m.val + 1 < D.r v → m.val < t →
        J (.ctr s i v) (.leaf s i v m) = some (.grp s i (D.Q v m.val))) ∧
      (∀ m : Fin 16, m.val + 1 < D.r v → t ≤ m.val →
        J (.ctr s i v) (.leaf s i v m) = some (.grp s i (D.Q v (m.val + 1)))) := by
  classical
  let P : ℕ → Prop := fun m => ∃ h : m < 16, m + 1 < D.r v ∧
    J (.ctr s i v) (.leaf s i v ⟨m, h⟩) = some (.grp s i (D.Q v (m + 1)))
  have hr := D.r_le v
  have hp := D.r_pos v
  by_cases hP : ∃ m, P m
  · refine ⟨Nat.find hP, ?_, ?_, ?_⟩
    · obtain ⟨_, h, _⟩ := Nat.find_spec hP
      omega
    · intro m hm hlt
      rcases FG_leaf_col D J hJ s i v m hm with h | h
      · exact h
      · exact absurd ⟨m.isLt, hm, h⟩ (Nat.find_min hP hlt)
    · intro m hm hle
      have key : ∀ k, Nat.find hP ≤ k → k + 1 < D.r v → P k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => intro _; exact Nat.find_spec hP
        | succ k hk ih =>
          intro hk2
          obtain ⟨h1, h2, h3⟩ := ih (by omega)
          have h4 : k + 1 < 16 := by omega
          rcases FG_leaf_col D J hJ s i v ⟨k + 1, h4⟩ hk2 with h | h
          · have := hJ.proper _ _ _ _ h3 h
            simp at this
          · exact ⟨h4, hk2, h⟩
      obtain ⟨_, _, h⟩ := key m.val hle hm
      exact h
  · refine ⟨D.r v - 1, by omega, ?_, ?_⟩
    · intro m hm _
      rcases FG_leaf_col D J hJ s i v m hm with h | h
      · exact h
      · exact absurd ⟨m.val, m.isLt, hm, h⟩ hP
    · intro m hm h
      omega

/-- the root index property -/
def FGRoot {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (s : Bool) (i : Fin 5) (v : Fin n) (t : ℕ) : Prop := t < D.r v ∧
      (∀ m : Fin 16, m.val + 1 < D.r v → m.val < t →
        J (.ctr s i v) (.leaf s i v m) = some (.grp s i (D.Q v m.val))) ∧
      (∀ m : Fin 16, m.val + 1 < D.r v → t ≤ m.val →
        J (.ctr s i v) (.leaf s i v m) = some (.grp s i (D.Q v (m.val + 1))))

/-- a group colour other than the root one is used on a leaf edge -/
theorem FG_used {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (s : Bool) (i : Fin 5) (v : Fin n) (t : ℕ) (ht : FGRoot D J s i v t)
    (a : ℕ) (ha : a < D.r v) (hat : a ≠ t) :
    ∃ m : Fin 16, J (.ctr s i v) (.leaf s i v m) = some (.grp s i (D.Q v a)) := by
  have hr := D.r_le v
  obtain ⟨h0, h1, h2⟩ := ht
  rcases Nat.lt_or_gt_of_ne hat with h | h
  · exact ⟨⟨a, by omega⟩, h1 ⟨a, by omega⟩ (by simp; omega) h⟩
  · refine ⟨⟨a - 1, by omega⟩, ?_⟩
    have := h2 ⟨a - 1, by omega⟩ (by simp; omega) (by simp; omega)
    have e : a - 1 + 1 = a := by omega
    simpa [e] using this

theorem FG_miss_root {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (s : Bool) (i : Fin 5) (v : Fin n) (t : ℕ) (ht : FGRoot D J s i v t)
    (z : Fin g) (h : FGmiss D J (.ctr s i v) (.grp s i z)) : z = D.Q v t := by
  obtain ⟨h1, h2⟩ := h
  simp only [FGData.ls] at h1
  obtain ⟨_, _, m, hm, rfl⟩ := h1
  by_contra hne
  obtain ⟨y, hy⟩ := FG_used D J s i v t ht m hm (fun h => hne (by rw [h]))
  exact h2 _ hy

/-- a group colour on a base edge is the root colour -/
theorem FG_base_root {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (s : Bool) (i : Fin 5) (v w : Fin n) (t : ℕ) (ht : FGRoot D J s i v t)
    (z : Fin g) (h : J (.ctr s i v) (.ctr s i w) = some (.grp s i z)) : z = D.Q v t := by
  obtain ⟨_, h1, _⟩ := hJ.mem _ _ _ h
  simp only [FGData.ls] at h1
  obtain ⟨_, _, m, hm, rfl⟩ := h1
  by_contra hne
  obtain ⟨y, hy⟩ := FG_used D J s i v t ht m hm (fun h => hne (by rw [h]))
  have := hJ.proper _ _ _ _ hy h
  simp at this

theorem FG_priv_only {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (s : Bool) (i : Fin 5) (v w : Fin n) (hvw : D.F.Adj v w) (y : FGV n)
    (h : J (.ctr s i v) y = some (.priv s i s(v, w))) : y = .ctr s i w := by
  obtain ⟨h1, _, h3⟩ := hJ.mem _ _ _ h
  cases y with
  | leaf s' i' v' m => simp [FGData.ls] at h3
  | ctr s' i' v' =>
    simp only [FGData.ls, FGData.adj] at h1 h3
    obtain ⟨rfl, rfl, u, hu, he⟩ := h3
    rcases h1 with ⟨_, _, h1⟩ | ⟨h1, _⟩
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h h1.ne
      · rw [h]
    · exact absurd rfl h1

/-- if a base edge uses its group colour then the private one is missing at the end -/
theorem FG_priv_miss {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (s : Bool) (i : Fin 5) (v w : Fin n) (hvw : D.F.Adj v w) (z : Fin g)
    (h : J (.ctr s i v) (.ctr s i w) = some (.grp s i z)) :
    FGmiss D J (.ctr s i v) (.priv s i s(v, w)) := by
  refine ⟨by simp only [FGData.ls]; exact ⟨trivial, trivial, w, hvw, rfl⟩, ?_⟩
  intro y hy
  have := FG_priv_only D J hJ s i v w hvw y hy
  subst this
  rw [h] at hy
  simp at hy

theorem FG_leaf_miss {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (s : Bool) (i : Fin 5) (v : Fin n) (m : Fin 16) (z : Fin g) (c : FGC n g)
    (h : J (.ctr s i v) (.leaf s i v m) = some c) (hc : c ≠ .grp s i z)
    (hz : D.ls (.leaf s i v m) (.grp s i z)) :
    FGmiss D J (.leaf s i v m) (.grp s i z) := by
  refine ⟨hz, ?_⟩
  intro y hy
  obtain ⟨h1, _, _⟩ := hJ.mem _ _ _ hy
  cases y with
  | leaf s' i' v' m => simp [FGData.adj] at h1
  | ctr s' i' v' =>
    simp only [FGData.adj] at h1
    obtain ⟨rfl, rfl, rfl, _⟩ := h1
    rw [hJ.symm, h] at hy
    exact hc (Option.some.inj hy)

/-- every group colour is in the fan -/
theorem FG_fan_all {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (s : Bool) (i : Fin 5) (v : Fin n)
    (a : ℕ) (ha : a < D.r v) : FGfan D J (.ctr s i v) (.grp s i (D.Q v a)) := by
  obtain ⟨t, ht⟩ := FG_root D J hJ s i v
  have hr := D.r_le v
  have step : ∀ x b c, FGfan D J x b → (∃ y, FGmiss D J y b ∧ J x y = some c) → FGfan D J x c := by
    rintro x b c ⟨a, h1, h2⟩ h3
    exact ⟨a, h1, h2.tail h3⟩
  have h0 : FGfan D J (.ctr s i v) (.grp s i (D.Q v t)) := by
    by_cases hm : FGmiss D J (.ctr s i v) (.grp s i (D.Q v t))
    · exact ⟨_, hm, Relation.ReflTransGen.refl⟩
    · have hls : D.ls (.ctr s i v) (.grp s i (D.Q v t)) := by
        simp only [FGData.ls]; exact ⟨trivial, trivial, t, ht.1, rfl⟩
      have : ∃ y, J (.ctr s i v) y = some (.grp s i (D.Q v t)) := by
        by_contra hne
        push Not at hne
        exact hm ⟨hls, hne⟩
      obtain ⟨y, hy⟩ := this
      obtain ⟨h1, _, h3⟩ := hJ.mem _ _ _ hy
      cases y with
      | leaf s' i' v' m =>
        exfalso
        simp only [FGData.adj] at h1
        obtain ⟨rfl, rfl, rfl, hm⟩ := h1
        rcases Nat.lt_or_ge m.val t with h | h
        · have h4 := ht.2.1 m hm h
          rw [hy] at h4
          simp only [Option.some.injEq, FGC.grp.injEq, true_and] at h4
          have := D.Q_inj v _ _ ht.1 (by omega) h4
          omega
        · have h4 := ht.2.2 m hm h
          rw [hy] at h4
          simp only [Option.some.injEq, FGC.grp.injEq, true_and] at h4
          have := D.Q_inj v _ _ ht.1 (by omega) h4
          omega
      | ctr s' i' v' =>
        simp only [FGData.ls, FGData.adj] at h1 h3
        obtain ⟨rfl, rfl, _⟩ := h3
        rcases h1 with ⟨_, _, h1⟩ | ⟨h1, _⟩
        · have m1 := FG_priv_miss D J hJ _ _ v v' h1 _ hy
          have m2 := FG_priv_miss D J hJ _ _ v' v h1.symm _ (by rw [hJ.symm]; exact hy)
          rw [Sym2.eq_swap] at m2
          exact step _ _ _ ⟨_, m1, Relation.ReflTransGen.refl⟩ ⟨_, m2, hy⟩
        · exact absurd rfl h1
  have down : ∀ k, k ≤ t → FGfan D J (.ctr s i v) (.grp s i (D.Q v (t - k))) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have h16 : t - (k + 1) < 16 := by have := ht.1; omega
      have hlt : t - (k + 1) + 1 < D.r v := by have := ht.1; omega
      have e : t - (k + 1) + 1 = t - k := by omega
      have hc := ht.2.1 ⟨t - (k + 1), h16⟩ hlt (by simp; omega)
      refine step _ _ _ (ih (by omega)) ⟨_, ?_, hc⟩
      refine FG_leaf_miss D J hJ s i v _ _ _ hc ?_ ?_
      · intro h
        simp only [FGC.grp.injEq, true_and] at h
        have := D.Q_inj v _ _ (by omega) (by omega) h
        omega
      · simp only [FGData.ls]
        exact ⟨trivial, trivial, hlt, Or.inr (by rw [e])⟩
  have up : ∀ k, t + k < D.r v → FGfan D J (.ctr s i v) (.grp s i (D.Q v (t + k))) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have h16 : t + k < 16 := by omega
      have hlt : t + k + 1 < D.r v := by omega
      have hc := ht.2.2 ⟨t + k, h16⟩ hlt (by simp)
      refine step _ _ _ (ih (by omega)) ⟨_, ?_, hc⟩
      refine FG_leaf_miss D J hJ s i v _ _ _ hc ?_ ?_
      · intro h
        simp only [FGC.grp.injEq, true_and] at h
        have := D.Q_inj v _ _ (by omega) (by omega) h
        omega
      · simp only [FGData.ls]
        exact ⟨trivial, trivial, hlt, Or.inl trivial⟩
  rcases Nat.le_total a t with h | h
  · have := down (t - a) (by omega)
    rwa [show t - (t - a) = a by omega] at this
  · have := up (a - t) (by omega)
    rwa [show t + (a - t) = a by omega] at this

theorem FG_fan_ls {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (x : FGV n) (c : FGC n g) (h : FGfan D J x c) : D.ls x c := by
  obtain ⟨a, h1, h2⟩ := h
  cases h2 with
  | refl => exact h1.1
  | tail _ h3 =>
    obtain ⟨y, _, h4⟩ := h3
    exact (hJ.mem _ _ _ h4).2.1

/-- a private colour in the fan forces the partner to miss the group colour -/
theorem FG_fan_priv {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (s : Bool) (i : Fin 5) (v w : Fin n) (hvw : D.F.Adj v w)
    (h : J (.ctr s i v) (.ctr s i w) = some (.priv s i s(v, w)))
    (hf : FGfan D J (.ctr s i v) (.priv s i s(v, w))) :
    FGmiss D J (.ctr s i w) (.grp s i (D.col v w)) := by
  obtain ⟨a, h1, h2⟩ := hf
  rcases Relation.ReflTransGen.cases_tail h2 with h3 | ⟨b, h3, y, h4, h5⟩
  · subst h3
    exact absurd h (h1.2 _)
  · have hb : D.ls (.ctr s i v) b := FG_fan_ls D J hJ _ _ ⟨a, h1, h3⟩
    have := hJ.proper _ _ _ _ h5 h
    subst this
    rcases FG_common_base D s i v w hvw b hb h4.1 with rfl | rfl
    · exact absurd (by rw [hJ.symm]; exact h) (h4.2 (.ctr s i v))
    · exact h4

/-- the local charge of a base edge -/
theorem FG_base_edge {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (s : Bool) (i : Fin 5) (v w : Fin n) (hvw : D.F.Adj v w)
    (t t' : ℕ) (ht : FGRoot D J s i v t) (ht' : FGRoot D J s i w t') :
    (FGsh D J (.ctr s i v) (.ctr s i w) → D.col v w = D.Q v t ∧ D.col v w = D.Q w t') ∧
    (¬ FGsh D J (.ctr s i v) (.ctr s i w) → ¬ FGconf D J (.ctr s i v) (.ctr s i w) →
      D.col v w = D.Q v t ∨ D.col v w = D.Q w t') := by
  have ha : D.adj (.ctr s i v) (.ctr s i w) := by simp [FGData.adj, hvw]
  have hs : ∀ (s : Bool) (i : Fin 5) (v : Fin n), ∃ z, FGsh D J (.ctr s i v) z := by
    intro s i v
    cases s
    · exact ⟨_, FG_conn_sh D J hJ i 0 v⟩
    · obtain ⟨h, c, h1, h2⟩ := FG_conn_sh D J hJ 0 i v
      exact ⟨_, FG_adj_symm D _ _ h, c, h2, h1⟩
  obtain ⟨c, hc⟩ := hJ.full _ _ ha
  obtain ⟨_, c1, c2⟩ := hJ.mem _ _ _ hc
  have hcs := hc
  rw [hJ.symm] at hcs
  rcases FG_common_base D s i v w hvw c c1 c2 with rfl | rfl
  · constructor
    · rintro ⟨_, b, h1, h2⟩
      rcases FG_common_base D s i v w hvw b h1.1 h2.1 with rfl | rfl
      · exact absurd hc (h1.2 _)
      · exact ⟨FG_miss_root D J s i v t ht _ h1, FG_miss_root D J s i w t' ht' _ h2⟩
    · intro _ h2
      by_contra hne
      push Not at hne
      apply h2
      refine ⟨ha, hs _ _ _, hs _ _ _, ⟨.grp s i (D.col v w), ?_, ?_⟩, _, hc, ?_, ?_⟩
      · obtain ⟨m, hm, he⟩ := D.col_mem v w hvw
        rw [← he]; exact FG_fan_all D J hJ s i v m hm
      · obtain ⟨m, hm, he⟩ := D.col_mem w v hvw.symm
        rw [D.col_symm v w, ← he]; exact FG_fan_all D J hJ s i w m hm
      · intro hf
        exact hne.2 (FG_miss_root D J s i w t' ht' _ (FG_fan_priv D J hJ s i v w hvw hc hf))
      · intro hf
        rw [Sym2.eq_swap] at hf hcs
        have := FG_fan_priv D J hJ s i w v hvw.symm hcs hf
        rw [D.col_symm w v] at this
        exact hne.1 (FG_miss_root D J s i v t ht _ this)
  · have e1 := FG_base_root D J hJ s i v w t ht _ hc
    have e2 := FG_base_root D J hJ s i w v t' ht' _ hcs
    exact ⟨fun _ => ⟨e1, e2⟩, fun _ _ => Or.inl e1⟩

/-- active leaves are next to the root -/
theorem FG_leaf_edge {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (s : Bool) (i : Fin 5) (v : Fin n) (m : Fin 16)
    (t : ℕ) (ht : FGRoot D J s i v t)
    (h : FGsh D J (.ctr s i v) (.leaf s i v m)) :
    m.val + 1 < D.r v ∧ (m.val + 1 = t ∨ m.val = t) := by
  obtain ⟨ha, c, h1, h2⟩ := h
  simp only [FGData.adj, true_and] at ha
  refine ⟨ha, ?_⟩
  have hl := h2.1
  cases c with
  | conn a b c t => simp [FGData.ls] at hl
  | priv s' i' e => simp [FGData.ls] at hl
  | grp s' i' z =>
    simp only [FGData.ls] at hl
    obtain ⟨rfl, rfl, _, hz⟩ := hl
    have hr := FG_miss_root D J _ _ v t ht z h1
    rcases hz with h | h
    · right
      exact D.Q_inj v _ _ (by omega) ht.1 (h.symm.trans hr)
    · left
      exact D.Q_inj v _ _ (by omega) ht.1 (h.symm.trans hr)

def FGE (n : ℕ) : ((Bool × Fin 5 × Fin n) ⊕ (Bool × Fin 5 × Fin n × Fin 16)) ≃ FGV n where
  toFun x := match x with
    | .inl (s, i, v) => .ctr s i v
    | .inr (s, i, v, m) => .leaf s i v m
  invFun x := match x with
    | .ctr s i v => .inl (s, i, v)
    | .leaf s i v m => .inr (s, i, v, m)
  left_inv := by rintro (⟨s, i, v⟩ | ⟨s, i, v, m⟩) <;> rfl
  right_inv := by rintro (⟨s, i, v⟩ | ⟨s, i, v, m⟩) <;> rfl

theorem FG_sum {n : ℕ} (f : FGV n → ℤ) :
    ∑ x, f x = (∑ s, ∑ i, ∑ v, f (.ctr s i v)) + ∑ s, ∑ i, ∑ v, ∑ m, f (.leaf s i v m) := by
  rw [← (FGE n).sum_comp f, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  rfl

theorem FG_coll1 {n : ℕ} (s : Bool) (i : Fin 5) (f : Fin n → ℤ) :
    ∑ s' : Bool, ∑ i' : Fin 5, ∑ w, (if s = s' ∧ i = i' then f w else 0) = ∑ w, f w := by
  rw [Finset.sum_eq_single s, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem FG_coll2 {n : ℕ} (s : Bool) (v : Fin n) (f : Bool → Fin 5 → Fin n → ℤ) :
    ∑ s' : Bool, ∑ i' : Fin 5, ∑ w, (if s ≠ s' ∧ v = w then f s' i' w else 0) =
      ∑ i', f (!s) i' v := by
  cases s <;> simp

theorem FG_coll3 {n : ℕ} (s : Bool) (i : Fin 5) (v : Fin n) (f : Fin 16 → ℤ) :
    ∑ s' : Bool, ∑ i' : Fin 5, ∑ w : Fin n, ∑ m, (if s = s' ∧ i = i' ∧ v = w then f m else 0) =
      ∑ m, f m := by
  rw [Finset.sum_eq_single s, Finset.sum_eq_single i, Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

open scoped Classical in
theorem FG_leaf_count (r t : ℕ) :
    ∑ m : Fin 16, (if m.val + 1 < r ∧ (m.val + 1 = t ∨ m.val = t) then (1 : ℤ) else 0) ≤
      (if 0 < t then 1 else 0) + (if t + 1 < r then 1 else 0) := by
  have h1 : ∀ m : Fin 16, (if m.val + 1 < r ∧ (m.val + 1 = t ∨ m.val = t) then (1 : ℤ) else 0) ≤
      (if m.val + 1 = t then 1 else 0) + (if m.val = t then (if t + 1 < r then 1 else 0) else 0) := by
    intro m
    split_ifs <;> first | omega | simp
  refine (Finset.sum_le_sum fun m _ => h1 m).trans ?_
  rw [Finset.sum_add_distrib]
  have h2 : ∀ (a : ℕ) (c : ℤ), 0 ≤ c → ∑ m : Fin 16, (if m.val = a then c else 0) ≤ c := by
    intro a c hc
    by_cases ha : a < 16
    · rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin 16)]
      · simp
      · intro b _ hb
        have : b.val ≠ a := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · exact hc
      · intro b _
        have : b.val ≠ a := by omega
        simp [this]
  refine add_le_add ?_ (h2 t _ (by split_ifs <;> simp))
  by_cases h0 : 0 < t
  · have := h2 (t - 1) 1 (by simp)
    simp only [h0, if_true]
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (m.val + 1 = t) ↔ (m.val = t - 1) := by omega
    simp [this]
  · have : t = 0 := by omega
    subst this
    simp

theorem FG_b3 {n : ℕ} (X u : Bool → Fin 5 → Fin n → ℤ) :
    ∑ s, ∑ i, ∑ v, (X s i v + ∑ i', (u s i v + u (!s) i' v - 1)) =
      (∑ s, ∑ i, ∑ v, X s i v) + 10 * (∑ s, ∑ i, ∑ v, u s i v) - 50 * n := by
  simp only [Fintype.sum_bool, Fin.sum_univ_five, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Bool.not_true, Bool.not_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  simp only [← Finset.mul_sum, Fintype.card_bool]
  push_cast
  ring

theorem FG_arith (p q sh cf A B : Prop) [Decidable p] [Decidable q] [Decidable sh] [Decidable cf]
    [Decidable A] [Decidable B] (h1 : sh → A ∧ B) (h2 : ¬ sh → ¬ cf → A ∨ B) :
    ((if sh then (if p then (1 : ℤ) else 0) + (if q then 1 else 0) - 1 else 0)
      - (if p ∧ q ∧ cf then 1 else 0)) ≤
    - ((if p then (1 : ℤ) else 0) * (if q then 1 else 0)) +
      (if p then (1 : ℤ) else 0) * (if A then 1 else 0) +
      (if q then (1 : ℤ) else 0) * (if B then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hs : sh <;> by_cases hc : cf <;>
    by_cases hA : A <;> by_cases hB : B <;> simp_all

open scoped Classical in
set_option maxHeartbeats 1000000 in
theorem FG_main_sum {n g : ℕ} (D : FGData n g) (J : FGV n → FGV n → Option (FGC n g))
    (hJ : FGFull D J) (T : Finset (FGV n))
    (hF : ∀ W : Finset (Fin n), (16 * W.card : ℤ) < 5 * n +
      ∑ v, ∑ w, (if v ∈ W ∧ w ∈ W ∧ D.F.Adj v w then (1 : ℤ) else 0)) :
    ∑ x, ∑ y, ((if FGsh D J x y then
        (if x ∈ T then (1 : ℤ) else 0) + (if y ∈ T then 1 else 0) - 1 else 0)
      - (if x ∈ T ∧ y ∈ T ∧ FGconf D J x y then 1 else 0)) < 0 := by
  have hroot : ∀ (s : Bool) (i : Fin 5) (v : Fin n), ∃ t, FGRoot D J s i v t :=
    fun s i v => FG_root D J hJ s i v
  choose t ht using hroot
  set φ : FGV n → FGV n → ℤ := fun x y => ((if FGsh D J x y then
        (if x ∈ T then (1 : ℤ) else 0) + (if y ∈ T then 1 else 0) - 1 else 0)
      - (if x ∈ T ∧ y ∈ T ∧ FGconf D J x y then 1 else 0)) with hφ
  set u : Bool → Fin 5 → Fin n → ℤ := fun s i v => if FGV.ctr s i v ∈ T then 1 else 0 with hu
  set a : Bool → Fin 5 → Fin n → Fin n → ℤ := fun s i v w =>
    if D.F.Adj v w ∧ D.col v w = D.Q v (t s i v) then 1 else 0 with ha
  set b : Bool → Fin 5 → Fin n → Fin 16 → ℤ := fun s i v m =>
    if m.val + 1 < D.r v ∧ (m.val + 1 = t s i v ∨ m.val = t s i v) then 1 else 0 with hb
  set e : Bool → Fin 5 → Fin n → Fin n → ℤ := fun s i v w =>
    if D.F.Adj v w then u s i v * u s i w else 0 with he
  have hu01 : ∀ s i v, u s i v = 0 ∨ u s i v = 1 := by
    intro s i v; simp only [hu]; split_ifs <;> simp
  have ha0 : ∀ s i v w, 0 ≤ a s i v w := by
    intro s i v w; simp only [ha]; split_ifs <;> simp
  have hb0 : ∀ s i v w, 0 ≤ b s i v w := by
    intro s i v w; simp only [hb]; split_ifs <;> simp
  -- centre-centre
  have hcc : ∀ s i v s' i' w, φ (.ctr s i v) (.ctr s' i' w) ≤
      (if s = s' ∧ i = i' then (- e s i v w + u s i v * a s i v w + u s i w * a s i w v) else 0) +
      (if s ≠ s' ∧ v = w then (u s i v + u s' i' w - 1) else 0) := by
    intro s i v s' i' w
    by_cases hadj : D.adj (.ctr s i v) (.ctr s' i' w)
    · have hadj' := hadj
      simp only [FGData.adj] at hadj'
      rcases hadj' with ⟨rfl, rfl, hvw⟩ | ⟨hs, rfl⟩
      · obtain ⟨h1, h2⟩ := FG_base_edge D J hJ s i v w hvw _ _ (ht s i v) (ht s i w)
        have hwv := hvw.symm
        have n1 : ¬ (s ≠ s ∧ v = w) := fun h => h.1 rfl
        rw [if_pos ⟨rfl, rfl⟩, if_neg n1, add_zero]
        simp only [he, if_pos hvw]
        exact FG_arith (FGV.ctr s i v ∈ T) (FGV.ctr s i w ∈ T) _ _
          (D.F.Adj v w ∧ D.col v w = D.Q v (t s i v)) (D.F.Adj w v ∧ D.col w v = D.Q w (t s i w)) (fun h => ⟨⟨hvw, (h1 h).1⟩, hwv, by rw [D.col_symm]; exact (h1 h).2⟩)
          (fun h h' => (h2 h h').imp (fun h => ⟨hvw, h⟩) (fun h => ⟨hwv, by rw [D.col_symm]; exact h⟩))
      · have hsh : FGsh D J (.ctr s i v) (.ctr s' i' v) := by
          cases s <;> cases s'
          · exact absurd rfl hs
          · exact FG_conn_sh D J hJ i i' v
          · obtain ⟨h, c, h1, h2⟩ := FG_conn_sh D J hJ i' i v
            exact ⟨hadj, c, h2, h1⟩
          · exact absurd rfl hs
        simp only [hφ, hu, hsh, hs, if_true, false_and, if_false, ne_eq, not_false_eq_true,
          and_self]
        split_ifs <;> simp
    · have h1 : ¬ FGsh D J (.ctr s i v) (.ctr s' i' w) := fun h => hadj h.1
      have h2 : ¬ FGconf D J (.ctr s i v) (.ctr s' i' w) := fun h => hadj h.1
      have h3 : ¬ (s ≠ s' ∧ v = w) := fun h => hadj (Or.inr h)
      simp only [hφ, h1, h2, h3, and_false, if_false]
      by_cases h4 : s = s' ∧ i = i'
      · have h5 : ¬ D.F.Adj v w := fun h => hadj (Or.inl ⟨h4.1, h4.2, h⟩)
        have h6 : ¬ D.F.Adj w v := fun h => h5 h.symm
        simp [h4, he, ha, h5, h6]
      · simp [h4]
  have hcl : ∀ s i v s' i' w m, φ (.ctr s i v) (.leaf s' i' w m) ≤
      (if s = s' ∧ i = i' ∧ v = w then u s i v * b s i v m else 0) := by
    intro s i v s' i' w m
    by_cases h4 : s = s' ∧ i = i' ∧ v = w
    · obtain ⟨rfl, rfl, rfl⟩ := h4
      simp only [and_self, if_true]
      by_cases hsh : FGsh D J (.ctr s i v) (.leaf s i v m)
      · have h5 := FG_leaf_edge D J hJ s i v m _ (ht s i v) hsh
        simp only [hφ, hu, hb, hsh, if_true, if_pos h5]
        split_ifs <;> simp
      · have h6 : 0 ≤ u s i v * b s i v m :=
          mul_nonneg (by rcases hu01 s i v with h | h <;> simp [h]) (hb0 _ _ _ _)
        refine le_trans ?_ h6
        simp only [hφ, hsh, if_false]
        split_ifs <;> simp
    · have hadj : ¬ D.adj (.ctr s i v) (.leaf s' i' w m) := by
        intro h
        simp only [FGData.adj] at h
        exact h4 ⟨h.1, h.2.1, h.2.2.1⟩
      have h1 : ¬ FGsh D J (.ctr s i v) (.leaf s' i' w m) := fun h => hadj h.1
      have h2 : ¬ FGconf D J (.ctr s i v) (.leaf s' i' w m) := fun h => hadj h.1
      simp [hφ, h1, h2, h4]
  have hsymm : ∀ x y, φ x y = φ y x := by
    have s1 : ∀ x y, FGsh D J x y → FGsh D J y x := by
      rintro x y ⟨h, c, h1, h2⟩
      exact ⟨FG_adj_symm D _ _ h, c, h2, h1⟩
    have s2 : ∀ x y, FGconf D J x y → FGconf D J y x := by
      rintro x y ⟨h, h1, h2, ⟨c, h3, h4⟩, i, h5, h6, h7⟩
      exact ⟨FG_adj_symm D _ _ h, h2, h1, ⟨c, h4, h3⟩, i, by rw [hJ.symm]; exact h5, h7, h6⟩
    intro x y
    have e1 : FGsh D J x y ↔ FGsh D J y x := ⟨s1 _ _, s1 _ _⟩
    have e2 : (x ∈ T ∧ y ∈ T ∧ FGconf D J x y) ↔ (y ∈ T ∧ x ∈ T ∧ FGconf D J y x) :=
      ⟨fun h => ⟨h.2.1, h.1, s2 _ _ h.2.2⟩, fun h => ⟨h.2.1, h.1, s2 _ _ h.2.2⟩⟩
    simp only [hφ, e1, e2]
    congr 1
    split_ifs <;> simp
  have hll : ∀ s i v m s' i' w m', φ (.leaf s i v m) (.leaf s' i' w m') = 0 := by
    intro s i v m s' i' w m'
    have h1 : ¬ FGsh D J (.leaf s i v m) (.leaf s' i' w m') := fun h => h.1
    have h2 : ¬ FGconf D J (.leaf s i v m) (.leaf s' i' w m') := fun h => h.1
    simp [hφ, h1, h2]
  -- split
  have hsplit : ∑ x, ∑ y, φ x y =
      (∑ s, ∑ i, ∑ v, ∑ s', ∑ i', ∑ w, φ (.ctr s i v) (.ctr s' i' w)) +
      2 * ∑ s, ∑ i, ∑ v, ∑ s', ∑ i', ∑ w, ∑ m, φ (.ctr s i v) (.leaf s' i' w m) := by
    have h1 : ∑ x, ∑ y, φ x y = ∑ s, ∑ i, ∑ v, ∑ y, φ (.ctr s i v) y +
        ∑ s, ∑ i, ∑ v, ∑ m, ∑ y, φ (.leaf s i v m) y := FG_sum _
    have h2 : ∑ x, ∑ y, φ (x) (y) = ∑ y, ∑ x, φ x y := Finset.sum_comm
    have h3 : ∑ s, ∑ i, ∑ v, ∑ y, φ (.ctr s i v) y =
        (∑ s, ∑ i, ∑ v, ∑ s', ∑ i', ∑ w, φ (.ctr s i v) (.ctr s' i' w)) +
        ∑ s, ∑ i, ∑ v, ∑ s', ∑ i', ∑ w, ∑ m, φ (.ctr s i v) (.leaf s' i' w m) := by
      simp only [FG_sum (fun y => φ (.ctr _ _ _) y), Finset.sum_add_distrib]
    have h4 : ∑ s, ∑ i, ∑ v, ∑ m, ∑ y, φ (.leaf s i v m) y =
        ∑ s, ∑ i, ∑ v, ∑ m, ∑ s', ∑ i', ∑ w, φ (.leaf s i v m) (.ctr s' i' w) := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun m _ => ?_
      rw [FG_sum]
      simp [hll]
    have h5 : ∑ s, ∑ i, ∑ v, ∑ m, ∑ s', ∑ i', ∑ w, φ (.leaf s i v m) (.ctr s' i' w) =
        ∑ s, ∑ i, ∑ v, ∑ s', ∑ i', ∑ w, ∑ m, φ (.ctr s i v) (.leaf s' i' w m) := by
      have key : ∑ p : Bool × Fin 5 × Fin n × Fin 16, ∑ q : Bool × Fin 5 × Fin n,
          φ (.leaf p.1 p.2.1 p.2.2.1 p.2.2.2) (.ctr q.1 q.2.1 q.2.2) =
          ∑ q : Bool × Fin 5 × Fin n, ∑ p : Bool × Fin 5 × Fin n × Fin 16,
          φ (.ctr q.1 q.2.1 q.2.2) (.leaf p.1 p.2.1 p.2.2.1 p.2.2.2) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => hsymm _ _
      simpa only [Fintype.sum_prod_type] using key
    rw [h1, h3, h4, h5]; ring
  -- per copy bound
  have hcopy : ∀ s i, (∑ v, ∑ w, (- e s i v w + u s i v * a s i v w + u s i w * a s i w v)) +
      2 * (∑ v, ∑ m, u s i v * b s i v m) + 10 * ∑ v, u s i v < 5 * (n : ℤ) := by
    intro s i
    have hW := hF (Finset.univ.filter fun v => FGV.ctr s i v ∈ T)
    have c1 : ((Finset.univ.filter fun v => FGV.ctr s i v ∈ T).card : ℤ) = ∑ v, u s i v := by
      simp only [hu]; rw [Finset.card_filter]; push_cast; rfl
    have c2 : ∑ v, ∑ w, (if v ∈ (Finset.univ.filter fun v => FGV.ctr s i v ∈ T) ∧
        w ∈ (Finset.univ.filter fun v => FGV.ctr s i v ∈ T) ∧ D.F.Adj v w then (1 : ℤ) else 0) =
        ∑ v, ∑ w, e s i v w := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      simp only [he, hu, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases k1 : FGV.ctr s i v ∈ T <;> by_cases k2 : FGV.ctr s i w ∈ T <;>
        by_cases k3 : D.F.Adj v w <;> simp only [k1, k2, k3, if_true, if_false, and_true, and_false, true_and, false_and, mul_one, mul_zero, zero_mul]
    rw [c1, c2] at hW
    have c3 : ∑ v, ∑ w, u s i w * a s i w v = ∑ v, ∑ w, u s i v * a s i v w := Finset.sum_comm
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, c3]
    have c4 : (∑ v, ∑ w, u s i v * a s i v w) + (∑ v, ∑ m, u s i v * b s i v m) ≤
        3 * ∑ v, u s i v := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      have m1 := D.mult v (t s i v) (ht s i v).1
      have m2 := FG_leaf_count (D.r v) (t s i v)
      have m3 : ∑ w, a s i v w = ((Finset.univ.filter fun y => D.F.Adj v y ∧
          D.col v y = D.Q v (t s i v)).card : ℤ) := by
        simp only [ha]; rw [Finset.card_filter]; push_cast; rfl
      have m4 : ∑ w, a s i v w + ∑ m, b s i v m ≤ 3 := by
        rw [m3]
        have m5 : (((Finset.univ.filter fun y => D.F.Adj v y ∧
          D.col v y = D.Q v (t s i v)).card : ℤ)) + (if 0 < t s i v then 1 else 0) +
            (if t s i v + 1 < D.r v then 1 else 0) ≤ 3 := by exact_mod_cast m1
        simp only [hb]
        linarith
      rcases hu01 s i v with h | h <;> rw [h] <;> linarith
    linarith
  rw [hsplit]
  have b1 : (∑ s, ∑ i, ∑ v, ∑ s', ∑ i', ∑ w, φ (.ctr s i v) (.ctr s' i' w)) ≤
      ∑ s, ∑ i, ∑ v, ((∑ w, (- e s i v w + u s i v * a s i v w + u s i w * a s i w v)) +
        ∑ i', (u s i v + u (!s) i' v - 1)) := by
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => ?_
    rw [← FG_coll1 s i, ← FG_coll2 s v (fun s' i' w => u s i v + u s' i' w - 1)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s' _ => Finset.sum_le_sum fun i' _ =>
      Finset.sum_le_sum fun w _ => hcc s i v s' i' w
  have b2 : (∑ s, ∑ i, ∑ v, ∑ s', ∑ i', ∑ w, ∑ m, φ (.ctr s i v) (.leaf s' i' w m)) ≤
      ∑ s, ∑ i, ∑ v, ∑ m, u s i v * b s i v m := by
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => ?_
    rw [← FG_coll3 s i v]
    exact Finset.sum_le_sum fun s' _ => Finset.sum_le_sum fun i' _ =>
      Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun m _ => hcl s i v s' i' w m
  have b3 : ∑ s, ∑ i, ∑ v, ((∑ w, (- e s i v w + u s i v * a s i v w + u s i w * a s i w v)) +
        ∑ i', (u s i v + u (!s) i' v - 1)) =
      (∑ s, ∑ i, ∑ v, ∑ w, (- e s i v w + u s i v * a s i v w + u s i w * a s i w v)) +
      10 * (∑ s, ∑ i, ∑ v, u s i v) - 50 * n := FG_b3 _ _
  have b4 : ∑ s : Bool, ∑ i : Fin 5, ((∑ v, ∑ w, (- e s i v w + u s i v * a s i v w + u s i w * a s i w v)) +
      2 * (∑ v, ∑ m, u s i v * b s i v m) + 10 * ∑ v, u s i v) <
      ∑ s : Bool, ∑ i : Fin 5, 5 * (n : ℤ) :=
    Finset.sum_lt_sum_of_nonempty ⟨true, Finset.mem_univ _⟩ fun s _ =>
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun i _ => hcopy s i
  have b5 : ∑ s : Bool, ∑ i : Fin 5, 5 * (n : ℤ) = 50 * n := by simp; ring
  rw [b5] at b4
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at b4 b3
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at b1 b2 ⊢
  linarith

def FGcc {n g : ℕ} (s : Bool) (v : Fin n) (i i' : Fin 5) : FGC n g :=
  if s then .conn v i' i false else .conn v i i' false

theorem FGcc_symm {n g : ℕ} (s s' : Bool) (h : s ≠ s') (v : Fin n) (i i' : Fin 5) :
    (FGcc s v i i' : FGC n g) = FGcc s' v i' i := by
  cases s <;> cases s' <;> simp_all [FGcc]

theorem FGcc_ls {n g : ℕ} (D : FGData n g) (s : Bool) (v : Fin n) (i i' : Fin 5) :
    D.ls (.ctr s i v) (FGcc s v i i') := by
  cases s <;> simp [FGcc, FGData.ls]

theorem FGcc_priv {n g : ℕ} (s : Bool) (v : Fin n) (i i' : Fin 5) (s' a b) :
    (FGcc s v i i' : FGC n g) ≠ .priv s' a b := by
  cases s <;> simp [FGcc]

theorem FGcc_grp {n g : ℕ} (s : Bool) (v : Fin n) (i i' : Fin 5) (s' a b) :
    (FGcc s v i i' : FGC n g) ≠ .grp s' a b := by
  cases s <;> simp [FGcc]

theorem FGcc_inj {n g : ℕ} (s : Bool) (v : Fin n) (i i' i'' : Fin 5)
    (h : (FGcc s v i i' : FGC n g) = FGcc s v i i'') : i' = i'' := by
  cases s <;> simpa [FGcc] using h

def FGData.J0 {n g : ℕ} (D : FGData n g) [DecidableRel D.F.Adj] :
    FGV n → FGV n → Option (FGC n g)
  | .ctr s i v, .ctr s' i' w =>
    if s = s' then (if i = i' ∧ D.F.Adj v w then some (.priv s i s(v, w)) else none)
    else if v = w then some (FGcc s v i i') else none
  | .ctr s i v, .leaf s' i' w m =>
    if s = s' ∧ i = i' ∧ v = w ∧ m.val + 1 < D.r v then some (.grp s i (D.Q v m.val)) else none
  | .leaf s' i' w m, .ctr s i v =>
    if s = s' ∧ i = i' ∧ v = w ∧ m.val + 1 < D.r v then some (.grp s i (D.Q v m.val)) else none
  | .leaf _ _ _ _, .leaf _ _ _ _ => none

theorem FG_J0_full {n g : ℕ} (D : FGData n g) [DecidableRel D.F.Adj] : FGFull D D.J0 := by
  have hsymm : ∀ x y, D.J0 x y = D.J0 y x := by
    intro x y
    cases x <;> cases y <;> simp only [FGData.J0]
    rename_i s i v s' i' w
    by_cases hs : s = s'
    · subst hs
      by_cases h : i = i' ∧ D.F.Adj v w
      · have h' : i' = i ∧ D.F.Adj w v := ⟨h.1.symm, h.2.symm⟩
        simp [h.1, h.2, h'.2, Sym2.eq_swap]
      · have h' : ¬ (i' = i ∧ D.F.Adj w v) := fun h2 => h ⟨h2.1.symm, h2.2.symm⟩
        simp only [if_true, if_neg h, if_neg h']
    · by_cases hv : v = w
      · subst hv
        rw [if_neg hs, if_neg (Ne.symm hs), if_pos rfl, if_pos rfl, FGcc_symm s s' hs]
      · simp [hs, hv, Ne.symm hs, Ne.symm hv]
  have hmem : ∀ x y c, D.J0 x y = some c → D.adj x y ∧ D.ls x c := by
    intro x y c h
    cases x <;> cases y <;> simp only [FGData.J0] at h
    · split_ifs at h with h1 h2 h3
      · obtain rfl := Option.some.inj h
        exact ⟨Or.inl ⟨h1, h2.1, h2.2⟩, rfl, rfl, _, h2.2, rfl⟩
      · obtain rfl := Option.some.inj h
        exact ⟨Or.inr ⟨h1, h3⟩, FGcc_ls D _ _ _ _⟩
    · split_ifs at h with h1
      obtain rfl := Option.some.inj h
      exact ⟨h1, rfl, rfl, _, by omega, rfl⟩
    · split_ifs at h with h1
      obtain rfl := Option.some.inj h
      refine ⟨h1, h1.1.symm ▸ rfl, h1.2.1.symm ▸ rfl, ?_, ?_⟩
      · rw [← h1.2.2.1]; exact h1.2.2.2
      · left; rw [h1.2.2.1]
    · simp at h
  refine ⟨hsymm, ?_, ?_, ?_⟩
  · intro x y c h
    exact ⟨(hmem x y c h).1, (hmem x y c h).2, (hmem y x c (by rw [hsymm]; exact h)).2⟩
  · intro x y z c h1 h2
    cases x <;> cases y <;> cases z <;> simp only [FGData.J0] at h1 h2
    · rename_i s i v s' i' v' s'' i'' v''
      split_ifs at h1 with a1 a2 a3
      · obtain rfl := Option.some.inj h1
        split_ifs at h2 with b1 b2 b3
        · simp only [Option.some.injEq, FGC.priv.injEq, true_and] at h2
          rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
          · rw [← a1, ← b1, ← a2.1, ← b2.1, h]
          · exact absurd h a2.2.ne
        · exact absurd (Option.some.inj h2) (FGcc_priv _ _ _ _ _ _ _)
      · obtain rfl := Option.some.inj h1
        split_ifs at h2 with b1 b2 b3
        · exact absurd (Option.some.inj h2).symm (FGcc_priv _ _ _ _ _ _ _)
        · have h3 := FGcc_inj _ _ _ _ _ (Option.some.inj h2)
          have h4 : s' = s'' := by cases s <;> cases s' <;> cases s'' <;> simp_all
          rw [← a3, ← b3, h3, h4]
    · split_ifs at h1 <;> split_ifs at h2 <;> rw [← h2] at h1
      · simp at h1
      · exact absurd (Option.some.inj h1) (FGcc_grp _ _ _ _ _ _ _)
    · split_ifs at h1 <;> split_ifs at h2 <;> rw [← h2] at h1
      · simp at h1
      · exact absurd (Option.some.inj h1).symm (FGcc_grp _ _ _ _ _ _ _)
    · split_ifs at h1 with a
      split_ifs at h2 with b
      rw [← h2] at h1
      simp only [Option.some.injEq, FGC.grp.injEq, true_and] at h1
      have := D.Q_inj _ _ _ (by omega) (by omega) h1
      obtain ⟨rfl, rfl, rfl, _⟩ := a
      obtain ⟨rfl, rfl, rfl, _⟩ := b
      congr 1
      exact Fin.ext this
    · split_ifs at h1 with a
      split_ifs at h2 with b
      rw [a.1, a.2.1, a.2.2.1, b.1, b.2.1, b.2.2.1]
    · simp at h2
    · simp at h1
    · simp at h1
  · intro x y h
    cases x <;> cases y <;> simp only [FGData.adj] at h
    · rcases h with ⟨rfl, rfl, h⟩ | ⟨h1, rfl⟩
      · exact ⟨_, (if_pos rfl).trans (if_pos ⟨rfl, h⟩)⟩
      · exact ⟨_, (if_neg h1).trans (if_pos rfl)⟩
    · exact ⟨_, if_pos h⟩
    · exact ⟨_, if_pos h⟩

open scoped Classical in
theorem FG_card {n g : ℕ} (D : FGData n g) (x : FGV n) :
    (Finset.univ.filter fun c => D.ls x c).card ≤ 46 := by
  cases x with
  | ctr s i v =>
    have hsub : (Finset.univ.filter fun c => D.ls (.ctr s i v) c) ⊆
        ((Finset.univ : Finset (Fin 5 × Bool)).image fun p =>
          (if s then FGC.conn v p.1 i p.2 else FGC.conn v i p.1 p.2 : FGC n g)) ∪
        ((Finset.univ.filter fun w => D.F.Adj v w).image fun w => FGC.priv s i s(v, w)) ∪
        ((Finset.range (D.r v)).image fun m => FGC.grp s i (D.Q v m)) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter, Finset.mem_range]
      cases c with
      | conn w a b t =>
        left; left
        obtain ⟨rfl, h⟩ := hc
        cases s
        · simp at h; subst h; exact ⟨(b, t), by simp⟩
        · simp at h; subst h; exact ⟨(a, t), by simp⟩
      | priv s' i' e =>
        left; right
        obtain ⟨rfl, rfl, w, h, rfl⟩ := hc
        exact ⟨w, h, rfl⟩
      | grp s' i' z =>
        right
        obtain ⟨rfl, rfl, m, h, rfl⟩ := hc
        exact ⟨m, h, rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_union_le ((Finset.univ : Finset (Fin 5 × Bool)).image fun p =>
          (if s then FGC.conn v p.1 i p.2 else FGC.conn v i p.1 p.2 : FGC n g))
        ((Finset.univ.filter fun w => D.F.Adj v w).image fun w => FGC.priv s i s(v, w))
    have h2 : ((Finset.univ : Finset (Fin 5 × Bool)).image fun p =>
          (if s then FGC.conn v p.1 i p.2 else FGC.conn v i p.1 p.2 : FGC n g)).card ≤ 10 :=
      Finset.card_image_le.trans (by simp)
    have h3 : ((Finset.univ.filter fun w => D.F.Adj v w).image fun w =>
        (FGC.priv s i s(v, w) : FGC n g)).card ≤ 19 := Finset.card_image_le.trans (D.deg_le v)
    have h4 : ((Finset.range (D.r v)).image fun m => (FGC.grp s i (D.Q v m) : FGC n g)).card ≤ 17 :=
      Finset.card_image_le.trans (by simpa using D.r_le v)
    omega
  | leaf s i v m =>
    have hsub : (Finset.univ.filter fun c => D.ls (.leaf s i v m) c) ⊆
        {FGC.grp s i (D.Q v m.val), FGC.grp s i (D.Q v (m.val + 1))} := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      cases c with
      | conn w a b t => exact absurd hc (by simp [FGData.ls])
      | priv s' i' e => exact absurd hc (by simp [FGData.ls])
      | grp s' i' z =>
        obtain ⟨rfl, rfl, _, rfl | rfl⟩ := hc <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by norm_num))

open scoped Classical in
theorem FG_edgeCount {N : ℕ} (P : Fin N → Fin N → Prop) (hs : ∀ x y, P x y → P y x)
    (hi : ∀ x, ¬ P x x) :
    2 * edgeCount P = (Finset.univ.filter fun e : Fin N × Fin N => P e.1 e.2).card := by
  have h1 : (Finset.univ.filter fun e : Fin N × Fin N => P e.1 e.2) =
      (Finset.univ.filter fun e : Fin N × Fin N => e.1 < e.2 ∧ P e.1 e.2) ∪
      (Finset.univ.filter fun e : Fin N × Fin N => e.2 < e.1 ∧ P e.1 e.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      rcases lt_trichotomy x y with h1 | h1 | h1
      · exact Or.inl ⟨h1, h⟩
      · subst h1; exact absurd h (hi x)
      · exact Or.inr ⟨h1, h⟩
    · rintro (h | h) <;> exact h.2
  have h2 : (Finset.univ.filter fun e : Fin N × Fin N => e.2 < e.1 ∧ P e.1 e.2).card =
      (Finset.univ.filter fun e : Fin N × Fin N => e.1 < e.2 ∧ P e.1 e.2).card := by
    refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact ⟨h.1, hs _ _ h.2⟩
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact ⟨(y, x), Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1, hs _ _ h.2⟩, rfl⟩
  rw [h1, Finset.card_union_of_disjoint, h2]
  · have : edgeCount P = (Finset.univ.filter fun e : Fin N × Fin N => e.1 < e.2 ∧ P e.1 e.2).card := by
      unfold edgeCount; congr
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h h'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    exact absurd h.1 (lt_asymm h'.1)

open scoped Classical in
/-- the gadget: grouping data on a base graph with the weight bound gives the theorem -/
theorem FG_transfer {n g : ℕ} (D : FGData n g)
    (hF : ∀ W : Finset (Fin n), (16 * W.card : ℤ) < 5 * n +
      ∑ v, ∑ w, (if v ∈ W ∧ w ∈ W ∧ D.F.Adj v w then (1 : ℤ) else 0)) :
    ∃ (n k : ℕ) (H : SimpleGraph (Fin n)) (L : Fin n → Finset (Fin k)),
      (∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x) ∧
      (∀ x, (L x).card ≤ 46) ∧
      (∃ j : Coloring n k, IsMaximumPacking H L j) ∧
      ∀ j : Coloring n k, IsMaximumPacking H L j →
        ∀ T : Finset (Fin n), (∀ x ∈ T, 0 < d H L j x) →
          (∑ x ∈ T, d H L j x) <
            edgeCount (sharedMissing H L j) +
              edgeCount (fun x y => x ∈ T ∧ y ∈ T ∧ conflict H L j x y) := by
  have hirr : ∀ x, ¬ D.adj x x := fun x h => FG_tri D x x x h h h
  let e : Fin (Fintype.card (FGV n)) ≃ FGV n := (Fintype.equivFin (FGV n)).symm
  let f : Fin (Fintype.card (FGC n g)) ≃ FGC n g := (Fintype.equivFin (FGC n g)).symm
  let H : SimpleGraph (Fin (Fintype.card (FGV n))) :=
    { Adj := fun x y => D.adj (e x) (e y)
      symm := ⟨fun x y h => FG_adj_symm D _ _ h⟩
      loopless := ⟨fun x h => hirr _ h⟩ }
  let L : Fin (Fintype.card (FGV n)) → Finset (Fin (Fintype.card (FGC n g))) :=
    fun x => Finset.univ.filter fun c => D.ls (e x) (f c)
  have hH : ∀ x y, H.Adj x y ↔ D.adj (e x) (e y) := fun x y => Iff.rfl
  have hL : ∀ x c, c ∈ L x ↔ D.ls (e x) (f c) := fun x c => by simp [L]
  clear_value H L
  have hle : ∀ j, IsPacking H L j → packingSize j ≤ edgeCount H.Adj := by
    intro j hj
    unfold packingSize edgeCount
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hp.2
    exact ⟨hp.1, (hj.2.1 _ _ _ hc).1⟩
  -- the full packing
  let j0 : Coloring (Fintype.card (FGV n)) (Fintype.card (FGC n g)) :=
    fun x y => (D.J0 (e x) (e y)).map f.symm
  have hJ0 := FG_J0_full D
  have hj0 : ∀ x y c, j0 x y = some c ↔ D.J0 (e x) (e y) = some (f c) := by
    intro x y c
    simp only [j0, Option.map_eq_some_iff]
    constructor
    · rintro ⟨a, h1, rfl⟩; simpa using h1
    · intro h; exact ⟨_, h, by simp⟩
  have hp0 : IsPacking H L j0 := by
    refine ⟨fun x y => by simp only [j0, hJ0.symm (e x) (e y)], ?_, ?_⟩
    · intro x y c h
      rw [hj0] at h
      rw [hH, hL, hL]
      exact hJ0.mem _ _ _ h
    · intro x y z c h1 h2
      rw [hj0] at h1 h2
      exact e.injective (hJ0.proper _ _ _ _ h1 h2)
  have hs0 : packingSize j0 = edgeCount H.Adj := by
    refine le_antisymm (hle _ hp0) ?_
    unfold packingSize edgeCount
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨c, hc⟩ := hJ0.full _ _ ((hH _ _).1 hp.2)
    refine ⟨hp.1, ?_⟩
    simp [j0, hc]
  refine ⟨_, _, H, L, ?_, ?_, ⟨j0, hp0, fun j' h => by rw [hs0]; exact hle _ h⟩, ?_⟩
  · intro x y z h1 h2 h3
    rw [hH] at h1 h2 h3
    exact FG_tri D _ _ _ h1 h2 h3
  · intro x
    refine le_trans (le_of_eq ?_) (FG_card D (e x))
    refine Finset.card_bij (fun c _ => f c) ?_ ?_ ?_
    · intro c hc; simpa using (hL _ _).1 hc
    · intro a _ b _ h; exact f.injective h
    · intro c hc
      exact ⟨f.symm c, (hL _ _).2 (by simpa using hc), by simp⟩
  · rintro j ⟨hj, hmax⟩ T -
    have hsz : packingSize j = edgeCount H.Adj :=
      le_antisymm (hle _ hj) (by rw [← hs0]; exact hmax _ hp0)
    have hfull : ∀ x y, H.Adj x y → j x y ≠ none := by
      have hsub : (Finset.univ.filter fun p : Fin (Fintype.card (FGV n)) × Fin (Fintype.card (FGV n)) =>
          p.1 < p.2 ∧ j p.1 p.2 ≠ none) = Finset.univ.filter fun p => p.1 < p.2 ∧ H.Adj p.1 p.2 := by
        refine Finset.eq_of_subset_of_card_le (fun p hp => ?_)
          (by unfold packingSize edgeCount at hsz; refine le_of_eq ?_; convert hsz.symm)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hp.2
        exact ⟨hp.1, (hj.2.1 _ _ _ hc).1⟩
      have hlt : ∀ x y, x < y → H.Adj x y → j x y ≠ none := by
        intro x y h1 h2
        have : (x, y) ∈ Finset.univ.filter fun p : Fin (Fintype.card (FGV n)) × Fin (Fintype.card (FGV n)) =>
            p.1 < p.2 ∧ H.Adj p.1 p.2 := by simp [h1, h2]
        rw [← hsub] at this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this.2
      intro x y h
      rcases lt_trichotomy x y with h1 | h1 | h1
      · exact hlt _ _ h1 h
      · subst h1; exact absurd h H.irrefl
      · rw [hj.1]; exact hlt _ _ h1 h.symm
    let J : FGV n → FGV n → Option (FGC n g) := fun x y => (j (e.symm x) (e.symm y)).map f
    have hJj : ∀ x y c, J (e x) (e y) = some (f c) ↔ j x y = some c := by
      intro x y c
      simp only [J, Equiv.symm_apply_apply, Option.map_eq_some_iff]
      constructor
      · rintro ⟨a, h1, h2⟩; rwa [f.injective h2] at h1
      · intro h; exact ⟨_, h, rfl⟩
    have hJ : FGFull D J := by
      refine ⟨fun x y => by simp only [J, hj.1 (e.symm x)], ?_, ?_, ?_⟩
      · intro x y c h
        obtain ⟨x, rfl⟩ := e.surjective x
        obtain ⟨y, rfl⟩ := e.surjective y
        obtain ⟨c, rfl⟩ := f.surjective c
        rw [hJj] at h
        have := hj.2.1 _ _ _ h
        rwa [hH, hL, hL] at this
      · intro x y z c h1 h2
        obtain ⟨x, rfl⟩ := e.surjective x
        obtain ⟨y, rfl⟩ := e.surjective y
        obtain ⟨z, rfl⟩ := e.surjective z
        obtain ⟨c, rfl⟩ := f.surjective c
        rw [hJj] at h1 h2
        rw [hj.2.2 _ _ _ _ h1 h2]
      · intro x y h
        obtain ⟨x, rfl⟩ := e.surjective x
        obtain ⟨y, rfl⟩ := e.surjective y
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hfull x y ((hH _ _).2 h))
        exact ⟨f c, (hJj _ _ _).2 hc⟩
    clear_value J
    have tmiss : ∀ x c, missing L j x c ↔ FGmiss D J (e x) (f c) := by
      intro x c
      unfold missing FGmiss
      rw [hL]
      refine and_congr_right fun _ => ⟨fun h y => ?_, fun h y => ?_⟩
      · obtain ⟨y, rfl⟩ := e.surjective y
        rw [Ne, hJj]; exact h y
      · have := h (e y); rwa [Ne, hJj] at this
    have tfan : ∀ x c, inFan L j x c ↔ FGfan D J (e x) (f c) := by
      intro x c
      unfold inFan FGfan
      constructor
      · rintro ⟨a, h1, h2⟩
        refine ⟨f a, (tmiss _ _).1 h1, Relation.ReflTransGen.lift f ?_ _ _ h2⟩
        rintro b d ⟨y, h3, h4⟩
        exact ⟨e y, (tmiss _ _).1 h3, (hJj _ _ _).2 h4⟩
      · rintro ⟨a, h1, h2⟩
        obtain ⟨a, rfl⟩ := f.surjective a
        refine ⟨a, (tmiss _ _).2 h1, ?_⟩
        have := Relation.ReflTransGen.lift (p := fun b d => ∃ y, missing L j y b ∧ j x y = some d)
          f.symm ?_ _ _ h2
        · have this' : Relation.ReflTransGen (fun b d => ∃ y, missing L j y b ∧ j x y = some d)
              (f.symm (f a)) (f.symm (f c)) := this
          simpa using this'
        · rintro b d ⟨y, h3, h4⟩
          obtain ⟨b, rfl⟩ := f.surjective b
          obtain ⟨d, rfl⟩ := f.surjective d
          obtain ⟨y, rfl⟩ := e.surjective y
          change ∃ y, missing L j y (f.symm (f b)) ∧ j x y = some (f.symm (f d))
          simp only [Equiv.symm_apply_apply]
          exact ⟨y, (tmiss _ _).2 h3, (hJj _ _ _).1 h4⟩
    have tsh : ∀ x y, sharedMissing H L j x y ↔ FGsh D J (e x) (e y) := by
      intro x y
      unfold sharedMissing FGsh
      rw [hH]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨c, h1, h2⟩; exact ⟨f c, (tmiss _ _).1 h1, (tmiss _ _).1 h2⟩
      · rintro ⟨c, h1, h2⟩
        obtain ⟨c, rfl⟩ := f.surjective c
        exact ⟨c, (tmiss _ _).2 h1, (tmiss _ _).2 h2⟩
    have td : ∀ x, 0 < d H L j x ↔ ∃ z, FGsh D J (e x) z := by
      intro x
      unfold d
      rw [Finset.card_pos]
      constructor
      · rintro ⟨y, hy⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨e y, (tsh _ _).1 hy⟩
      · rintro ⟨z, hz⟩
        obtain ⟨z, rfl⟩ := e.surjective z
        exact ⟨z, by simpa using (tsh _ _).2 hz⟩
    have tconf : ∀ x y, conflict H L j x y ↔ FGconf D J (e x) (e y) := by
      intro x y
      unfold conflict FGconf
      rw [hH, td, td]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rintro ⟨c, h1, h2⟩; exact ⟨f c, (tfan _ _).1 h1, (tfan _ _).1 h2⟩
      · rintro ⟨c, h1, h2⟩
        obtain ⟨c, rfl⟩ := f.surjective c
        exact ⟨c, (tfan _ _).2 h1, (tfan _ _).2 h2⟩
      · rintro ⟨c, h1, h2, h3⟩
        exact ⟨f c, (hJj _ _ _).2 h1, fun h => h2 ((tfan _ _).2 h), fun h => h3 ((tfan _ _).2 h)⟩
      · rintro ⟨c, h1, h2, h3⟩
        obtain ⟨c, rfl⟩ := f.surjective c
        exact ⟨c, (hJj _ _ _).1 h1, fun h => h2 ((tfan _ _).1 h), fun h => h3 ((tfan _ _).1 h)⟩
    have hmain := FG_main_sum D J hJ (T.map e.toEmbedding) hF
    have shs : ∀ x y, sharedMissing H L j x y → sharedMissing H L j y x := by
      rintro x y ⟨h, c, h1, h2⟩; exact ⟨h.symm, c, h2, h1⟩
    have cfs : ∀ x y, conflict H L j x y → conflict H L j y x := by
      rintro x y ⟨h, h1, h2, ⟨c, h3, h4⟩, i, h5, h6, h7⟩
      exact ⟨h.symm, h2, h1, ⟨c, h4, h3⟩, i, by rw [hj.1]; exact h5, h7, h6⟩
    have E1 := FG_edgeCount (sharedMissing H L j) shs (fun x h => H.irrefl h.1)
    have E2 := FG_edgeCount (fun x y => x ∈ T ∧ y ∈ T ∧ conflict H L j x y)
      (fun x y h => ⟨h.2.1, h.1, cfs _ _ h.2.2⟩) (fun x h => H.irrefl h.2.2.1)
    have hre : ∑ x, ∑ y, ((if sharedMissing H L j x y then
        (if x ∈ T then (1 : ℤ) else 0) + (if y ∈ T then 1 else 0) - 1 else 0)
      - (if x ∈ T ∧ y ∈ T ∧ conflict H L j x y then 1 else 0)) < 0 := by
      rw [← e.sum_comp] at hmain
      refine lt_of_eq_of_lt (Finset.sum_congr rfl fun x _ => ?_) hmain
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      have m1 : ∀ x, e x ∈ T.map e.toEmbedding ↔ x ∈ T := by intro x; simp
      simp only [m1, tsh, tconf]
    have S1 : ∑ x, ∑ y, (if sharedMissing H L j x y then (1 : ℤ) else 0) =
        2 * edgeCount (sharedMissing H L j) := by
      have : ((2 * edgeCount (sharedMissing H L j) : ℕ) : ℤ) = _ := congrArg Nat.cast E1
      push_cast at this
      rw [this, Finset.card_filter, Fintype.sum_prod_type]
      push_cast; rfl
    have S2 : ∑ x, ∑ y, (if x ∈ T ∧ y ∈ T ∧ conflict H L j x y then (1 : ℤ) else 0) =
        2 * edgeCount (fun x y => x ∈ T ∧ y ∈ T ∧ conflict H L j x y) := by
      have : ((2 * edgeCount (fun x y => x ∈ T ∧ y ∈ T ∧ conflict H L j x y) : ℕ) : ℤ) = _ :=
        congrArg Nat.cast E2
      push_cast at this
      rw [this, Finset.card_filter, Fintype.sum_prod_type]
      push_cast; rfl
    have S3 : ∑ x, ∑ y, (if sharedMissing H L j x y then (if x ∈ T then (1 : ℤ) else 0) else 0) =
        ∑ x ∈ T, (d H L j x : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ T)]
      have z : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ T),
          ∑ y, (if sharedMissing H L j x y then (if x ∈ T then (1 : ℤ) else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx' : x ∉ T := by simpa using hx
        simp [hx']
      rw [z, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun x hx => ?_
      unfold d
      rw [Finset.card_filter]
      push_cast
      simp [hx]
    have S4 : ∑ x, ∑ y, (if sharedMissing H L j x y then (if y ∈ T then (1 : ℤ) else 0) else 0) =
        ∑ x ∈ T, (d H L j x : ℤ) := by
      rw [← S3, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have : sharedMissing H L j y x ↔ sharedMissing H L j x y := ⟨shs _ _, shs _ _⟩
      simp only [this]
    have hexp : ∑ x, ∑ y, ((if sharedMissing H L j x y then
        (if x ∈ T then (1 : ℤ) else 0) + (if y ∈ T then 1 else 0) - 1 else 0)
      - (if x ∈ T ∧ y ∈ T ∧ conflict H L j x y then 1 else 0)) =
      ∑ x, ∑ y, (if sharedMissing H L j x y then (if x ∈ T then (1 : ℤ) else 0) else 0) +
      ∑ x, ∑ y, (if sharedMissing H L j x y then (if y ∈ T then (1 : ℤ) else 0) else 0) -
      ∑ x, ∑ y, (if sharedMissing H L j x y then (1 : ℤ) else 0) -
      ∑ x, ∑ y, (if x ∈ T ∧ y ∈ T ∧ conflict H L j x y then (1 : ℤ) else 0) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : sharedMissing H L j x y <;> simp [h]
    rw [hexp, S1, S2, S3, S4] at hre
    have : ((∑ x ∈ T, d H L j x : ℕ) : ℤ) < (edgeCount (sharedMissing H L j) : ℤ) +
        edgeCount (fun x y => x ∈ T ∧ y ∈ T ∧ conflict H L j x y) := by
      push_cast; linarith
    exact_mod_cast this

open scoped Classical in
theorem FG_hall {n : ℕ} (F : SimpleGraph (Fin n)) :
    ∃ f : ({v : Fin n // 18 ≤ (Finset.univ.filter fun y => F.Adj v y).card} × Fin 2 × Fin 2) →
      Sym2 (Fin n), Function.Injective f ∧ ∀ p, ∃ y, F.Adj p.1.1 y ∧ f p = s(p.1.1, y) := by
  let t : ({v : Fin n // 18 ≤ (Finset.univ.filter fun y => F.Adj v y).card} × Fin 2 × Fin 2) →
      Finset (Sym2 (Fin n)) := fun p =>
    (Finset.univ.filter fun y => F.Adj p.1.1 y).image fun y => s(p.1.1, y)
  have hall : ∀ A : Finset _, A.card ≤ (A.biUnion t).card := by
    intro A
    let S := A.image Prod.fst
    have h1 : A.card ≤ 4 * S.card := by
      have : A ⊆ S ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2)) := by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_univ, and_true]
        exact Finset.mem_image_of_mem _ hp
      have := Finset.card_le_card this
      rw [Finset.card_product] at this
      simp at this
      omega
    have h2 : 18 * S.card ≤ 2 * (A.biUnion t).card := by
      -- count incidences
      let I := S.sigma fun v => (Finset.univ.filter fun y => F.Adj v.1 y)
      have i1 : 18 * S.card ≤ I.card := by
        rw [Finset.card_sigma, mul_comm]
        have := Finset.card_nsmul_le_sum S (fun v => (Finset.univ.filter fun y => F.Adj v.1 y).card) 18 (fun v _ => v.2)
        simpa [smul_eq_mul] using this
      have i2 : I.card ≤ 2 * (A.biUnion t).card := by
        have := Finset.card_le_mul_card_image_of_maps_to (s := I) (t := A.biUnion t)
          (f := fun q => s(q.1.1, q.2)) ?_ 2 ?_
        · exact this
        · rintro ⟨v, y⟩ hq
          simp only [I, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          obtain ⟨p, hp, hpv⟩ := Finset.mem_image.1 hq.1
          refine Finset.mem_biUnion.2 ⟨p, hp, ?_⟩
          simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨y, by rw [hpv]; exact hq.2, by rw [hpv]⟩
        · intro e _
          induction e with
          | _ a b =>
          have : ((I.filter fun q => s(q.1.1, q.2) = s(a, b)).image fun q => (q.1.1, q.2)) ⊆
              {(a, b), (b, a)} := by
            intro r hr
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hr
            have := (Finset.mem_filter.1 hq).2
            rw [Sym2.eq_iff] at this
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            exact this
          have c := (Finset.card_le_card this).trans Finset.card_le_two
          rwa [Finset.card_image_of_injective] at c
          rintro ⟨⟨v, hv⟩, y⟩ ⟨⟨v', hv'⟩, y'⟩ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl
      omega
    omega
  obtain ⟨f, hf, hf2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨f, hf, fun p => ?_⟩
  have := hf2 p
  simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at this
  obtain ⟨y, h1, h2⟩ := this
  exact ⟨y, h1, h2.symm⟩

theorem FG_enum {α : Type*} [DecidableEq α] (C : Finset α) (hC : C.Nonempty) :
    ∃ Q : ℕ → α, (∀ a b, a < C.card → b < C.card → Q a = Q b → a = b) ∧
      (∀ m, m < C.card → Q m ∈ C) ∧ (∀ c ∈ C, ∃ m, m < C.card ∧ Q m = c) := by
  obtain ⟨d, _⟩ := hC
  refine ⟨fun m => if h : m < C.card then (C.equivFin.symm ⟨m, h⟩ : α) else d, ?_, ?_, ?_⟩
  · intro a b ha hb h
    simp only [ha, hb, dif_pos] at h
    have := C.equivFin.symm.injective (Subtype.ext h)
    simpa using this
  · intro m hm
    simp only [hm, dif_pos]
    exact (C.equivFin.symm ⟨m, hm⟩).2
  · intro c hc
    refine ⟨C.equivFin ⟨c, hc⟩, (C.equivFin ⟨c, hc⟩).2, ?_⟩
    simp

theorem FG_enum_ends {α : Type*} [DecidableEq α] (C : Finset α) (c0 c1 : α) (h0 : c0 ∈ C)
    (h1 : c1 ∈ C) (h01 : c0 ≠ c1) :
    ∃ Q : ℕ → α, (∀ a b, a < C.card → b < C.card → Q a = Q b → a = b) ∧
      (∀ m, m < C.card → Q m ∈ C) ∧ (∀ c ∈ C, ∃ m, m < C.card ∧ Q m = c) ∧
      Q 0 = c0 ∧ Q (C.card - 1) = c1 := by
  obtain ⟨Q, q1, q2, q3⟩ := FG_enum C ⟨c0, h0⟩
  obtain ⟨m0, l0, e0⟩ := q3 c0 h0
  obtain ⟨m1, l1, e1⟩ := q3 c1 h1
  have hm : m0 ≠ m1 := fun h => h01 (by rw [← e0, ← e1, h])
  -- first move m0 to 0, then the image of m1 to the last place
  let σ : Equiv.Perm ℕ := (Equiv.swap (C.card - 1) (Equiv.swap 0 m0 m1)).trans (Equiv.swap 0 m0)
  have hcard : 1 < C.card := by omega
  have s1 : ∀ a b m, a < C.card → b < C.card → m < C.card → Equiv.swap a b m < C.card := by
    intro a b m ha hb hm
    rw [Equiv.swap_apply_def]; split_ifs <;> assumption
  have hx : Equiv.swap 0 m0 m1 < C.card := s1 _ _ _ (by omega) l0 l1
  have hx0 : Equiv.swap 0 m0 m1 ≠ 0 := by
    intro h
    have := congrArg (Equiv.swap 0 m0) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    exact hm this.symm
  have hσ : ∀ m, m < C.card → σ m < C.card := by
    intro m hm
    exact s1 _ _ _ (by omega) l0 (s1 _ _ _ (by omega) hx hm)
  have hσ' : ∀ m, m < C.card → σ.symm m < C.card := by
    intro m hm
    simp only [σ, Equiv.symm_trans_apply, Equiv.symm_swap]
    exact s1 _ _ _ (by omega) hx (s1 _ _ _ (by omega) l0 hm)
  refine ⟨fun m => Q (σ m), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb h
    exact σ.injective (q1 _ _ (hσ _ ha) (hσ _ hb) h)
  · intro m hm; exact q2 _ (hσ _ hm)
  · intro c hc
    obtain ⟨m, hm, e⟩ := q3 c hc
    exact ⟨σ.symm m, hσ' _ hm, by simpa using e⟩
  · have : σ 0 = m0 := by
      simp only [σ, Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (Ne.symm hx0), Equiv.swap_apply_left]
    simp only [this, e0]
  · have : σ (C.card - 1) = m1 := by
      simp only [σ, Equiv.trans_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
    simp only [this, e1]

open scoped Classical in
/-- grouping data exist on every triangle-free graph of maximum degree 19 -/
theorem FG_data_exists {n : ℕ} (F : SimpleGraph (Fin n))
    (tri : ∀ x y z, F.Adj x y → F.Adj y z → ¬ F.Adj z x)
    (deg : ∀ x, (Finset.univ.filter fun y => F.Adj x y).card ≤ 19) :
    ∃ (g : ℕ) (D : FGData n g), D.F = F := by
  obtain ⟨f, finj, hf⟩ := FG_hall F
  let c0 : Sym2 (Fin n) → Sym2 (Fin n) ⊕ (Fin n × Fin 2) := fun e =>
    if h : ∃ p, f p = e then Sum.inr (h.choose.1.1, h.choose.2.1) else Sum.inl e
  have c1 : ∀ p, c0 (f p) = Sum.inr (p.1.1, p.2.1) := by
    intro p
    have h : ∃ q, f q = f p := ⟨p, rfl⟩
    simp only [c0, dif_pos h, finj h.choose_spec]
  have c2 : ∀ e e', c0 e = Sum.inl e' → e = e' := by
    intro e e' h
    simp only [c0] at h
    split_ifs at h
    exact Sum.inl.inj h
  have c3 : ∀ e v k, c0 e = Sum.inr (v, k) → ∃ p, f p = e ∧ p.1.1 = v ∧ p.2.1 = k := by
    intro e v k h
    by_cases h' : ∃ p, f p = e
    · obtain ⟨p, rfl⟩ := h'
      rw [c1] at h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact ⟨p, rfl, h⟩
    · simp only [c0, dif_neg h'] at h
      cases h
  clear_value c0
  let φ := Fintype.equivFin (Sym2 (Fin n) ⊕ (Fin n × Fin 2))
  let N : Fin n → Finset (Fin n) := fun x => Finset.univ.filter fun y => F.Adj x y
  have hN : ∀ x y, y ∈ N x ↔ F.Adj x y := fun x y => by simp [N]
  let C0 : Fin n → Finset (Sym2 (Fin n) ⊕ (Fin n × Fin 2)) := fun x =>
    (N x).image fun y => c0 s(x, y)
  let C : Fin n → Finset (Sym2 (Fin n) ⊕ (Fin n × Fin 2)) := fun x =>
    if (C0 x).Nonempty then C0 x else {Sum.inl s(x, x)}
  have hCne : ∀ x, (C x).Nonempty := by
    intro x; simp only [C]; split_ifs with h
    · exact h
    · simp
  have hCadj : ∀ x y, F.Adj x y → C x = C0 x := by
    intro x y h
    have : (C0 x).Nonempty := ⟨_, Finset.mem_image_of_mem _ ((hN x y).2 h)⟩
    simp only [C, if_pos this]
  -- fibres
  have fib_le : ∀ x c, ((N x).filter fun y => c0 s(x, y) = c).card ≤
      (if 18 ≤ (N x).card ∧ (c = Sum.inr (x, 0) ∨ c = Sum.inr (x, 1)) then 2 else 1) := by
    intro x c
    have pinj : ∀ y y' : Fin n, s(x, y) = s(x, y') → y = y' := by
      intro y y' h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · rw [h2, h1]
    rcases c with e | ⟨v, k⟩
    · refine le_trans (Finset.card_le_one.2 ?_) (by split_ifs <;> norm_num)
      intro y hy y' hy'
      have h1 := c2 _ _ (Finset.mem_filter.1 hy).2
      have h2 := c2 _ _ (Finset.mem_filter.1 hy').2
      exact pinj _ _ (h1.trans h2.symm)
    · by_cases hv : v = x
      · subst hv
        by_cases hd : 18 ≤ (N v).card
        · have hk : k = 0 ∨ k = 1 := by omega
          rw [if_pos ⟨hd, by rcases hk with rfl | rfl <;> simp⟩]
          have hsub : ((N v).filter fun y => c0 s(v, y) = Sum.inr (v, k)).image (fun y => s(v, y)) ⊆
              (Finset.univ : Finset (Fin 2)).image fun i => f (⟨v, hd⟩, k, i) := by
            intro e he
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
            obtain ⟨⟨⟨w, hw⟩, k', i⟩, h1, h2, h3⟩ := c3 _ _ _ (Finset.mem_filter.1 hy).2
            simp only at h2 h3
            subst h2 h3
            exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, h1⟩
          have := (Finset.card_le_card hsub).trans Finset.card_image_le
          rwa [Finset.card_image_of_injective _ (fun y y' h => pinj y y' h), Finset.card_univ,
            Fintype.card_fin] at this
        · rw [if_neg (fun h => hd h.1)]
          refine le_of_eq_of_le (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)) (by norm_num)
          intro y _ h
          obtain ⟨⟨⟨w, hw⟩, k', i⟩, h1, h2, h3⟩ := c3 _ _ _ h
          simp only at h2
          subst h2
          exact hd hw
      · refine le_trans (Finset.card_le_one.2 ?_) (by split_ifs <;> norm_num)
        have key : ∀ y, c0 s(x, y) = Sum.inr (v, k) → y = v := by
          intro y h
          obtain ⟨p, h1, h2, h3⟩ := c3 _ _ _ h
          obtain ⟨z, _, h5⟩ := hf p
          rw [h1, h2, Sym2.eq_iff] at h5
          rcases h5 with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h.symm hv
          · exact h
        intro y hy y' hy'
        rw [key _ (Finset.mem_filter.1 hy).2, key _ (Finset.mem_filter.1 hy').2]
  have own : ∀ x (hd : 18 ≤ (N x).card) (k : Fin 2),
      ((N x).filter fun y => c0 s(x, y) = Sum.inr (x, k)).card = 2 := by
    intro x hd k
    refine le_antisymm ((fib_le x _).trans (by split_ifs <;> norm_num)) ?_
    have hsub : (Finset.univ : Finset (Fin 2)).image (fun i => f (⟨x, hd⟩, k, i)) ⊆
        ((N x).filter fun y => c0 s(x, y) = Sum.inr (x, k)).image (fun y => s(x, y)) := by
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨y, h1, h2⟩ := hf (⟨x, hd⟩, k, i)
      refine Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨(hN _ _).2 h1, ?_⟩, h2.symm⟩
      rw [← h2, c1]
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rwa [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin] at this
    intro i i' h
    have := finj h
    simpa using this
  have ownmem : ∀ x (_ : 18 ≤ (N x).card) (k : Fin 2), Sum.inr (x, k) ∈ C0 x := by
    intro x hd k
    have : 0 < ((N x).filter fun y => c0 s(x, y) = Sum.inr (x, k)).card := by rw [own x hd k]; norm_num
    obtain ⟨y, hy⟩ := Finset.card_pos.1 this
    exact Finset.mem_image.2 ⟨y, (Finset.mem_filter.1 hy).1, (Finset.mem_filter.1 hy).2⟩
  have hCcard : ∀ x, (C x).card ≤ 17 := by
    intro x
    by_cases hd : 18 ≤ (N x).card
    · have hC : C x = C0 x := if_pos ⟨_, ownmem x hd 0⟩
      rw [hC]
      have h1 : (N x).card = ∑ c ∈ C0 x, ((N x).filter fun y => c0 s(x, y) = c).card :=
        Finset.card_eq_sum_card_image _ _
      have hs : ({Sum.inr (x, 0), Sum.inr (x, 1)} : Finset (Sym2 (Fin n) ⊕ (Fin n × Fin 2))) ⊆ C0 x := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact ownmem x hd _
      rw [← Finset.sum_sdiff hs, Finset.sum_pair (by simp), own x hd, own x hd] at h1
      have h2 : (C0 x \ {Sum.inr (x, 0), Sum.inr (x, 1)}).card ≤
          ∑ c ∈ C0 x \ {Sum.inr (x, 0), Sum.inr (x, 1)}, ((N x).filter fun y => c0 s(x, y) = c).card := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun c hc => ?_
        obtain ⟨y, hy, e⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hc).1
        exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, e⟩⟩
      rw [Finset.card_sdiff_of_subset hs, Finset.card_pair (by simp)] at h2
      have := deg x
      have h3 : (N x).card ≤ 19 := this
      omega
    · simp only [C]
      split_ifs
      · exact Finset.card_image_le.trans (by omega)
      · simp
  have hQ : ∀ x, ∃ Q : ℕ → Sym2 (Fin n) ⊕ (Fin n × Fin 2),
      (∀ a b, a < (C x).card → b < (C x).card → Q a = Q b → a = b) ∧
      (∀ m, m < (C x).card → Q m ∈ C x) ∧ (∀ c ∈ C x, ∃ m, m < (C x).card ∧ Q m = c) ∧
      (18 ≤ (N x).card → Q 0 = Sum.inr (x, 0) ∧ Q ((C x).card - 1) = Sum.inr (x, 1)) := by
    intro x
    by_cases hd : 18 ≤ (N x).card
    · have hC : C x = C0 x := if_pos ⟨_, ownmem x hd 0⟩
      obtain ⟨Q, a, b, c, d, e⟩ := FG_enum_ends (C x) (Sum.inr (x, 0)) (Sum.inr (x, 1))
        (hC ▸ ownmem x hd 0) (hC ▸ ownmem x hd 1) (by simp)
      exact ⟨Q, a, b, c, fun _ => ⟨d, e⟩⟩
    · obtain ⟨Q, a, b, c⟩ := FG_enum (C x) (hCne x)
      exact ⟨Q, a, b, c, fun h => absurd h hd⟩
  choose Q q1 q2 q3 q4 using hQ
  refine ⟨_, FGData.mk F tri (fun x => (C x).card) (fun x => (hCne x).card_pos) hCcard
    (fun x m => φ (Q x m)) (fun v a b ha hb h => q1 v a b ha hb (φ.injective h))
    (fun x y => φ (c0 s(x, y))) (fun x y => congrArg (fun e => φ (c0 e)) Sym2.eq_swap) ?_ ?_ deg ?_, rfl⟩
  · intro x y h
    have : c0 s(x, y) ∈ C x := by
      rw [hCadj x y h]; exact Finset.mem_image_of_mem _ ((hN x y).2 h)
    obtain ⟨m, hm, e⟩ := q3 x _ this
    exact ⟨m, hm, by simp only [e]⟩
  · intro x y a b h ha hb hab
    have hab := φ.injective hab
    have m1 := q2 x a ha
    have m2 := q2 y b hb
    rw [← hab] at m2
    rw [hCadj x y h] at m1
    rw [hCadj y x h.symm] at m2
    obtain ⟨u, hu, e1⟩ := Finset.mem_image.1 m1
    obtain ⟨w, hw, e2⟩ := Finset.mem_image.1 m2
    rw [hN] at hu hw
    congr 1
    generalize Q x a = c at e1 e2
    rcases c with e | ⟨v, k⟩
    · have h1 := c2 _ _ e1
      have h2 := c2 _ _ e2
      rw [← h2, Sym2.eq_iff] at h1
      rcases h1 with ⟨h1, _⟩ | ⟨_, h1⟩
      · exact absurd h1 h.ne
      · subst h1; exact e1.symm
    · have mem : ∀ x u, c0 s(x, u) = Sum.inr (v, k) → x = v ∨ u = v := by
        intro x u h
        obtain ⟨p, h1, h2, h3⟩ := c3 _ _ _ h
        obtain ⟨z, _, h5⟩ := hf p
        rw [h1, h2, Sym2.eq_iff] at h5
        rcases h5 with ⟨h, _⟩ | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      rcases mem _ _ e1 with rfl | rfl
      · rcases mem _ _ e2 with rfl | rfl
        · exact absurd rfl h.ne
        · rw [Sym2.eq_swap]; exact e2.symm
      · rcases mem _ _ e2 with rfl | rfl
        · exact e1.symm
        · exact absurd h (fun h => tri _ _ _ h hw hu.symm)
  · intro x m hm
    have e : (Finset.univ.filter fun y => F.Adj x y ∧ φ (c0 s(x, y)) = φ (Q x m)) =
        (N x).filter fun y => c0 s(x, y) = Q x m := by
      ext y; simp [N]
    simp only [e]
    have h1 := fib_le x (Q x m)
    by_cases hc : 18 ≤ (N x).card ∧ (Q x m = Sum.inr (x, 0) ∨ Q x m = Sum.inr (x, 1))
    · rw [if_pos hc] at h1
      obtain ⟨z0, z1⟩ := q4 x hc.1
      rcases hc.2 with h | h
      · have := q1 x m 0 hm (by omega) (h.trans z0.symm)
        subst this
        simp only [lt_irrefl, if_false]
        split_ifs <;> omega
      · have := q1 x m _ hm (by omega) (h.trans z1.symm)
        have h3 : ¬ (m + 1 < (C x).card) := by omega
        simp only [h3, if_false]
        split_ifs <;> omega
    · rw [if_neg hc] at h1
      split_ifs <;> omega

theorem FB_replica {ι α : Type} [Fintype ι] (q : ι → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (Y : ι → α → ℝ) (I : Finset α) (p : ℝ) (k : ℕ) :
    0 ≤ (∑ i ∈ I, ∑ j ∈ I, (∑ x, q x * (Y x i * Y x j)) ^ k)
      - 2 * I.card * (∑ i ∈ I, (p * ∑ x, q x * Y x i) ^ k) + (I.card : ℝ) ^ 2 * (p ^ 2) ^ k := by
  have h0 : ∑ ω : Fin k → ι, ∏ l, q (ω l) = 1 := by
    rw [← Fintype.sum_pow, hq1, one_pow]
  have h1 : (∑ i ∈ I, ∑ j ∈ I, (∑ x, q x * (Y x i * Y x j)) ^ k) =
      ∑ ω : Fin k → ι, (∏ l, q (ω l)) * (∑ i ∈ I, ∏ l, Y (ω l) i) ^ 2 := by
    simp only [Fintype.sum_pow, Finset.prod_mul_distrib, sq, Finset.sum_mul_sum, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ i ∈ I, (p * ∑ x, q x * Y x i) ^ k) =
      ∑ ω : Fin k → ι, (∏ l, q (ω l)) * (p ^ k * ∑ i ∈ I, ∏ l, Y (ω l) i) := by
    simp only [mul_pow, Fintype.sum_pow, Finset.prod_mul_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun i _ => by
      rw [show (∏ _x : Fin k, p) = p ^ k by simp]; ring
  have h3 : (I.card : ℝ) ^ 2 * (p ^ 2) ^ k =
      ∑ ω : Fin k → ι, (∏ l, q (ω l)) * ((I.card : ℝ) * p ^ k) ^ 2 := by
    rw [← Finset.sum_mul, h0]; ring
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun ω _ => ?_
  have h4 : 0 ≤ ∏ l, q (ω l) := Finset.prod_nonneg fun l _ => hq _
  have : (∏ l, q (ω l)) * (∑ i ∈ I, ∏ l, Y (ω l) i) ^ 2 -
      2 * I.card * ((∏ l, q (ω l)) * (p ^ k * ∑ i ∈ I, ∏ l, Y (ω l) i)) +
      (∏ l, q (ω l)) * ((I.card : ℝ) * p ^ k) ^ 2 =
      (∏ l, q (ω l)) * ((∑ i ∈ I, ∏ l, Y (ω l) i) - I.card * p ^ k) ^ 2 := by ring
  rw [this]
  exact mul_nonneg h4 (sq_nonneg _)

theorem FB_log {ι α : Type} [Fintype ι] (q : ι → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (Y : ι → α → ℝ) (hY : ∀ x i, 0 ≤ Y x i ∧ Y x i ≤ 1) (I : Finset α) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ i ∈ I, ∑ j ∈ I, Real.log (1 - (∑ x, q x * (Y x i * Y x j)) / 2))
      - 2 * I.card * (∑ i ∈ I, Real.log (1 - (p * ∑ x, q x * Y x i) / 2))
      + (I.card : ℝ) ^ 2 * Real.log (1 - p ^ 2 / 2) ≤ 0 := by
  have b : ∀ f : ι → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → 0 ≤ ∑ x, q x * f x ∧ ∑ x, q x * f x ≤ 1 := by
    intro f hf
    refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (hq x) (hf x).1, ?_⟩
    rw [← hq1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hq x) (hf x).2
  have S : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      HasSum (fun r : ℕ => (z / 2) ^ (r + 1) / ((r : ℝ) + 1)) (-Real.log (1 - z / 2)) := by
    intro z h0 h1
    exact Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg (by linarith)]; linarith)
  have s1 := hasSum_sum (s := I) fun i _ => hasSum_sum (s := I) fun j _ =>
    S (∑ x, q x * (Y x i * Y x j)) (b _ fun x => ⟨mul_nonneg (hY x i).1 (hY x j).1,
      mul_le_one₀ (hY x i).2 (hY x j).1 (hY x j).2⟩).1 (b _ fun x => ⟨mul_nonneg (hY x i).1 (hY x j).1,
      mul_le_one₀ (hY x i).2 (hY x j).1 (hY x j).2⟩).2
  have s2 := (hasSum_sum (s := I) fun i _ => S (p * ∑ x, q x * Y x i)
    (mul_nonneg hp0 (b _ fun x => hY x i).1)
    (mul_le_one₀ hp1 (b _ fun x => hY x i).1 (b _ fun x => hY x i).2)).mul_left (2 * (I.card : ℝ))
  have s3 := (S (p ^ 2) (by positivity) (by nlinarith)).mul_left ((I.card : ℝ) ^ 2)
  have s4 := (s1.sub s2).add s3
  have := s4.nonneg fun r => by
    have h := FB_replica q hq hq1 Y I p (r + 1)
    have e : (∑ i ∈ I, ∑ j ∈ I, ((∑ x, q x * (Y x i * Y x j)) / 2) ^ (r + 1) / ((r : ℝ) + 1))
        - 2 * I.card * (∑ i ∈ I, ((p * ∑ x, q x * Y x i) / 2) ^ (r + 1) / ((r : ℝ) + 1))
        + (I.card : ℝ) ^ 2 * ((p ^ 2 / 2) ^ (r + 1) / ((r : ℝ) + 1)) =
        ((∑ i ∈ I, ∑ j ∈ I, (∑ x, q x * (Y x i * Y x j)) ^ (r + 1))
      - 2 * I.card * (∑ i ∈ I, (p * ∑ x, q x * Y x i) ^ (r + 1)) +
        (I.card : ℝ) ^ 2 * (p ^ 2) ^ (r + 1)) * ((1 / 2) ^ (r + 1) / ((r : ℝ) + 1)) := by
      rw [add_mul, sub_mul, Finset.sum_mul, mul_assoc (2 * (I.card : ℝ)), Finset.sum_mul]
      simp only [Finset.sum_mul]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [div_pow, div_pow, one_pow]; ring
        · congr 1
          exact Finset.sum_congr rfl fun i _ => by rw [div_pow, div_pow, one_pow]; ring
      · rw [div_pow, div_pow, one_pow]; ring
    rw [e]
    exact mul_nonneg h (by positivity)
  simp only [Finset.sum_neg_distrib] at this
  linarith

/-- maximum of a potential -/
noncomputable def FBK {V : Type} [Fintype V] [DecidableEq V] (U : Finset V → ℤ) : ℤ :=
  Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ U

noncomputable def FBp : ℝ := 13 / 25

/-- partition function averaged over the marks -/
noncomputable def FBZ {V : Type} [Fintype V] [DecidableEq V] : (Finset V → ℤ) → List V → ℝ
  | U, [] => (2 : ℝ) ^ (FBK U)
  | U, i :: M => (1 - FBp) * FBZ U M + FBp * FBZ (fun W => U W - if i ∈ W then 1 else 0) M

theorem FBK_le {V : Type} [Fintype V] [DecidableEq V] (U : Finset V → ℤ) (W) : U W ≤ FBK U :=
  Finset.le_sup' U (Finset.mem_univ W)

theorem FBK_ex {V : Type} [Fintype V] [DecidableEq V] (U : Finset V → ℤ) : ∃ W, U W = FBK U := by
  obtain ⟨W, _, h⟩ := Finset.exists_mem_eq_sup' (⟨∅, Finset.mem_univ _⟩ : (Finset.univ : Finset (Finset V)).Nonempty) U
  exact ⟨W, h.symm⟩

theorem FBK_pair {V : Type} [Fintype V] [DecidableEq V] (U : Finset V → ℤ) :
    ∃ X : V → ℝ, (∀ i, X i = 0 ∨ X i = 1) ∧ ∀ i j,
      (2 : ℝ) ^ (FBK fun W => U W - if i ∈ W ∧ j ∈ W then 1 else 0) =
        (2 : ℝ) ^ (FBK U) * (1 - X i * X j / 2) := by
  classical
  refine ⟨fun i => if ∀ W, U W = FBK U → i ∈ W then 1 else 0, fun i => by
    by_cases h : ∀ W, U W = FBK U → i ∈ W
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h), ?_⟩
  intro i j
  by_cases h : (∀ W, U W = FBK U → i ∈ W) ∧ (∀ W, U W = FBK U → j ∈ W)
  · have : (FBK fun W => U W - if i ∈ W ∧ j ∈ W then 1 else 0) = FBK U - 1 := by
      apply le_antisymm
      · obtain ⟨W, hW⟩ := FBK_ex fun W => U W - if i ∈ W ∧ j ∈ W then 1 else 0
        rw [← hW]
        have h1 := FBK_le U W
        by_cases h2 : U W = FBK U
        · simp [h.1 W h2, h.2 W h2, h2]
        · have : U W < FBK U := lt_of_le_of_ne h1 h2
          split_ifs <;> omega
      · obtain ⟨W, hW⟩ := FBK_ex U
        have := FBK_le (fun W => U W - if i ∈ W ∧ j ∈ W then 1 else 0) W
        refine le_trans ?_ this
        split_ifs <;> omega
    rw [this, zpow_sub_one₀ (by norm_num)]
    simp only [if_pos h.1, if_pos h.2]; ring
  · have : (FBK fun W => U W - if i ∈ W ∧ j ∈ W then 1 else 0) = FBK U := by
      apply le_antisymm
      · obtain ⟨W, hW⟩ := FBK_ex fun W => U W - if i ∈ W ∧ j ∈ W then 1 else 0
        rw [← hW]
        have h1 := FBK_le U W
        split_ifs <;> omega
      · have : ∃ W, U W = FBK U ∧ ¬ (i ∈ W ∧ j ∈ W) := by
          by_contra hc
          push Not at hc
          exact h ⟨fun W hW => (hc W hW).1, fun W hW => (hc W hW).2⟩
        obtain ⟨W, h1, h2⟩ := this
        have := FBK_le (fun W => U W - if i ∈ W ∧ j ∈ W then 1 else 0) W
        simp only [if_neg h2, sub_zero, h1] at this
        exact this
    rw [this]
    rw [not_and_or] at h
    rcases h with h | h <;> simp [h]

theorem FBZ_rep {V : Type} [Fintype V] [DecidableEq V] (M : List V) : ∀ (U : Finset V → ℤ),
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (X : ι → V → ℝ), (∀ x, 0 ≤ w x) ∧
      (∀ x i, X x i = 0 ∨ X x i = 1) ∧ 0 < ∑ x, w x ∧ FBZ U M = ∑ x, w x ∧
      ∀ i j, FBZ (fun W => U W - if i ∈ W ∧ j ∈ W then 1 else 0) M =
        ∑ x, w x * (1 - X x i * X x j / 2) := by
  induction M with
  | nil =>
    intro U
    obtain ⟨X, h1, h2⟩ := FBK_pair U
    exact ⟨Unit, inferInstance, fun _ => (2 : ℝ) ^ (FBK U), fun _ => X, fun _ => by positivity,
      fun _ => h1, by simp; positivity, by simp [FBZ], fun i j => by simpa [FBZ] using h2 i j⟩
  | cons l M ih =>
    intro U
    obtain ⟨ι, _, w, X, a1, a2, a3, a4, a5⟩ := ih U
    obtain ⟨κ, _, w', X', b1, b2, b3, b4, b5⟩ := ih (fun W => U W - if l ∈ W then 1 else 0)
    have p1 : (0 : ℝ) < 1 - FBp := by unfold FBp; norm_num
    have p2 : (0 : ℝ) < FBp := by unfold FBp; norm_num
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim (fun x => (1 - FBp) * w x) (fun x => FBp * w' x),
      Sum.elim X X', ?_, ?_, ?_, ?_, ?_⟩
    · rintro (x | x)
      · exact mul_nonneg p1.le (a1 x)
      · exact mul_nonneg p2.le (b1 x)
    · rintro (x | x)
      · exact a2 x
      · exact b2 x
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
      positivity
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, FBZ, a4, b4]
    · intro i j
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, FBZ, mul_assoc,
        ← Finset.mul_sum, ← a5, ← b5]
      congr 3
      funext W; ring

/-- the one-step inequality at a fixed configuration -/
theorem FB_step {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α] (U : Finset V → ℤ) (M : List V)
    (I : Finset α) (v : α → V) :
    (∑ i ∈ I, ∑ j ∈ I.erase i, Real.log (FBZ (fun W => U W - if v i ∈ W ∧ v j ∈ W then 1 else 0) M))
      + I.card * (Real.log (FBZ U M) - Real.log 2) + (I.card : ℝ) ^ 2 * Real.log (FBZ U M)
      - 2 * I.card * ∑ i ∈ I, Real.log (FBZ U (v i :: M)) ≤
      (I.card : ℝ) ^ 2 * (- Real.log (1 - FBp ^ 2 / 2)) := by
  obtain ⟨ι, _, w, X, a1, a2, a3, a4, a5⟩ := FBZ_rep M U
  set Z := FBZ U M with hZ
  have hZ0 : 0 < Z := by rw [a4]; exact a3
  have p1 : (0 : ℝ) ≤ FBp := by unfold FBp; norm_num
  have p2 : FBp ≤ 1 := by unfold FBp; norm_num
  let q : ι → ℝ := fun x => w x / Z
  have hq1 : ∑ x, q x = 1 := by
    simp only [q]; rw [← Finset.sum_div, ← a4]; exact div_self hZ0.ne'
  have hq0 : ∀ x, 0 ≤ q x := fun x => div_nonneg (a1 x) hZ0.le
  have hX : ∀ x i, 0 ≤ X x i ∧ X x i ≤ 1 := by
    intro x i; rcases a2 x i with h | h <;> rw [h] <;> norm_num
  have hwq : ∀ x, w x = Z * q x := fun x => by simp only [q]; field_simp
  have bd : ∀ f : ι → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → 0 ≤ ∑ x, q x * f x ∧ ∑ x, q x * f x ≤ 1 := by
    intro f hf
    refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (hq0 x) (hf x).1, ?_⟩
    rw [← hq1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hq0 x) (hf x).2
  have hXX : ∀ i j x, 0 ≤ X x i * X x j ∧ X x i * X x j ≤ 1 := fun i j x =>
    ⟨mul_nonneg (hX x i).1 (hX x j).1, mul_le_one₀ (hX x i).2 (hX x j).1 (hX x j).2⟩
  have e1 : ∀ i j, FBZ (fun W => U W - if i ∈ W ∧ j ∈ W then 1 else 0) M =
      Z * (1 - (∑ x, q x * (X x i * X x j)) / 2) := by
    intro i j
    have h : ∀ x, w x * (1 - X x i * X x j / 2) = Z * q x - Z * (q x * (X x i * X x j)) / 2 := by
      intro x; rw [hwq]; ring
    rw [a5]
    simp only [h]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq1, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have e2 : ∀ i, FBZ U (i :: M) = Z * (1 - (FBp * ∑ x, q x * X x i) / 2) := by
    intro i
    have : (fun W => U W - if i ∈ W then (1 : ℤ) else 0) = fun W => U W - if i ∈ W ∧ i ∈ W then 1 else 0 := by
      funext W; simp
    have sq : ∀ x, X x i * X x i = X x i := by
      intro x; rcases a2 x i with h | h <;> rw [h] <;> norm_num
    simp only [FBZ]
    rw [this, e1, ← hZ]
    simp only [sq]; ring
  have l1 : ∀ i j, Real.log (FBZ (fun W => U W - if i ∈ W ∧ j ∈ W then 1 else 0) M) =
      Real.log Z + Real.log (1 - (∑ x, q x * (X x i * X x j)) / 2) := by
    intro i j
    have := bd _ (hXX i j)
    rw [e1, Real.log_mul hZ0.ne' (by linarith [this.2])]
  have l2 : ∀ i, Real.log (FBZ U (i :: M)) =
      Real.log Z + Real.log (1 - (FBp * ∑ x, q x * X x i) / 2) := by
    intro i
    have := bd _ (fun x => hX x i)
    have h3 := mul_le_one₀ p2 this.1 this.2
    rw [e2, Real.log_mul hZ0.ne' (by linarith)]
  have main := FB_log q hq0 hq1 (fun x a => X x (v a)) (fun x a => hX x (v a)) I FBp p1 p2
  have diag : ∀ i, - Real.log 2 ≤ Real.log (1 - (∑ x, q x * (X x i * X x i)) / 2) := by
    intro i
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by have := (bd _ (hXX i i)).2; linarith)
  have spl : (∑ i ∈ I, ∑ j ∈ I, Real.log (1 - (∑ x, q x * (X x (v i) * X x (v j))) / 2)) =
      (∑ i ∈ I, ∑ j ∈ I.erase i, Real.log (1 - (∑ x, q x * (X x (v i) * X x (v j))) / 2)) +
      ∑ i ∈ I, Real.log (1 - (∑ x, q x * (X x (v i) * X x (v i))) / 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (Finset.sum_erase_add _ _ hi).symm
  have dg : - (I.card * Real.log 2) ≤ ∑ i ∈ I, Real.log (1 - (∑ x, q x * (X x (v i) * X x (v i))) / 2) := by
    have := Finset.card_nsmul_le_sum I (fun i => Real.log (1 - (∑ x, q x * (X x (v i) * X x (v i))) / 2))
      (- Real.log 2) fun i _ => diag _
    simpa [nsmul_eq_mul] using this
  simp only [l1, l2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have ce : ∑ i ∈ I, ((I.erase i).card : ℝ) * Real.log Z = I.card * ((I.card : ℝ) - 1) * Real.log Z := by
    rw [Finset.sum_congr rfl fun i hi => by rw [Finset.card_erase_of_mem hi,
      Nat.cast_sub (Finset.card_pos.2 ⟨i, hi⟩)]]
    simp; ring
  rw [ce]
  rw [spl] at main
  linarith

def FBv {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) (k : ℕ) : Fin (N + 1) :=
  ⟨(σ ⟨k % (19 * (N + 1)), Nat.mod_lt _ (by omega)⟩).val / 19, by
    have := (σ ⟨k % (19 * (N + 1)), Nat.mod_lt _ (by omega)⟩).isLt
    omega⟩

def FBu {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) : ℕ → Finset (Fin (N + 1)) → ℤ
  | 0 => fun W => 8 * W.card
  | a + 1 => fun W => FBu σ a W - if FBv σ (2 * a) ∈ W ∧ FBv σ (2 * a + 1) ∈ W then 1 else 0

def FBm {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) : ℕ → List (Fin (N + 1))
  | 0 => []
  | b + 1 => FBv σ (19 * (N + 1) - 1 - b) :: FBm σ b

noncomputable def FBA (N a b : ℕ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (19 * (N + 1))), Real.log (FBZ (FBu σ a) (FBm σ b))

theorem FBu_congr {N : ℕ} (σ τ : Equiv.Perm (Fin (19 * (N + 1)))) (a : ℕ)
    (h : ∀ k, k < 2 * a → FBv σ k = FBv τ k) : FBu σ a = FBu τ a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [FBu]
    rw [ih fun k hk => h k (by omega), h (2 * a) (by omega), h (2 * a + 1) (by omega)]

theorem FBm_congr {N : ℕ} (σ τ : Equiv.Perm (Fin (19 * (N + 1)))) (b : ℕ)
    (h : ∀ k, k < b → FBv σ (19 * (N + 1) - 1 - k) = FBv τ (19 * (N + 1) - 1 - k)) :
    FBm σ b = FBm τ b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [FBm]
    rw [ih fun k hk => h k (by omega), h b (by omega)]

def FBpos (N k : ℕ) : Fin (19 * (N + 1)) := ⟨k % (19 * (N + 1)), Nat.mod_lt _ (by omega)⟩

theorem FBpos_inj (N i j : ℕ) (hi : i < 19 * (N + 1)) (hj : j < 19 * (N + 1))
    (h : FBpos N i = FBpos N j) : i = j := by
  simp only [FBpos, Fin.mk.injEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  exact h

theorem FBv_mul {N : ℕ} (σ τ : Equiv.Perm (Fin (19 * (N + 1)))) (k l : ℕ)
    (h : τ (FBpos N k) = FBpos N l) : FBv (σ * τ) k = FBv σ l := by
  unfold FBv
  congr 2
  exact congrArg (fun x => (σ x).val) h

/-- symmetrisation of a pair -/
theorem FB_sym_pair (N a b i j : ℕ) (hij : i ≠ j) (hi : 2 * a ≤ i) (hi' : i + b < 19 * (N + 1))
    (hj : 2 * a ≤ j) (hj' : j + b < 19 * (N + 1)) :
    ∑ σ : Equiv.Perm (Fin (19 * (N + 1))), Real.log (FBZ (fun W => FBu σ a W -
      if FBv σ i ∈ W ∧ FBv σ j ∈ W then 1 else 0) (FBm σ b)) = FBA N (a + 1) b := by
  have hr : 2 * a + 1 + b < 19 * (N + 1) := by omega
  let τ1 := Equiv.swap (FBpos N (2 * a)) (FBpos N i)
  let j' := τ1 (FBpos N j)
  let τ := τ1 * Equiv.swap (FBpos N (2 * a + 1)) j'
  have hne : ∀ k l, k < 19 * (N + 1) → l < 19 * (N + 1) → k ≠ l → FBpos N k ≠ FBpos N l :=
    fun k l h1 h2 h3 h => h3 (FBpos_inj N k l h1 h2 h)
  have t2 : τ (FBpos N (2 * a + 1)) = FBpos N j := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, j', τ1, Equiv.swap_apply_self]
  have hj'a : FBpos N (2 * a) ≠ j' := by
    intro h
    have : τ1 (FBpos N (2 * a)) = FBpos N j := by rw [h]; simp only [j', τ1, Equiv.swap_apply_self]
    simp only [τ1, Equiv.swap_apply_left] at this
    exact hne i j (by omega) (by omega) hij this
  have t1 : τ (FBpos N (2 * a)) = FBpos N i := by
    simp only [τ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hne _ _ (by omega) (by omega) (by omega)) hj'a]
    simp only [τ1, Equiv.swap_apply_left]
  have t3 : ∀ k, k < 19 * (N + 1) → (k < 2 * a ∨ 19 * (N + 1) ≤ k + b) → τ (FBpos N k) = FBpos N k := by
    intro k hk hk2
    have k1 : FBpos N k ≠ FBpos N (2 * a) := hne _ _ hk (by omega) (by omega)
    have k2 : FBpos N k ≠ FBpos N i := hne _ _ hk (by omega) (by omega)
    have k3 : FBpos N k ≠ FBpos N j := hne _ _ hk (by omega) (by omega)
    have k5 : FBpos N k ≠ FBpos N (2 * a + 1) := hne _ _ hk (by omega) (by omega)
    have k6 : τ1 (FBpos N k) = FBpos N k := Equiv.swap_apply_of_ne_of_ne k1 k2
    have k4 : FBpos N k ≠ j' := by
      intro h
      have := congrArg τ1 h
      rw [k6] at this
      simp only [j', τ1, Equiv.swap_apply_self] at this
      exact k3 this
    simp only [τ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne k5 k4, k6]
  unfold FBA
  symm
  rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have u1 : FBu (σ * τ) a = FBu σ a := FBu_congr _ _ _ fun k hk =>
    FBv_mul σ τ k k (t3 k (by omega) (Or.inl hk))
  have u2 : FBm (σ * τ) b = FBm σ b := FBm_congr _ _ _ fun k hk =>
    FBv_mul σ τ _ _ (t3 _ (by omega) (Or.inr (by omega)))
  simp only [Equiv.coe_mulRight, FBu, u1, u2, FBv_mul σ τ _ _ t1, FBv_mul σ τ _ _ t2]

theorem FB_sym_mark (N a b i : ℕ) (hi : 2 * a ≤ i) (hi' : i + b < 19 * (N + 1)) :
    ∑ σ : Equiv.Perm (Fin (19 * (N + 1))), Real.log (FBZ (FBu σ a) (FBv σ i :: FBm σ b)) =
      FBA N a (b + 1) := by
  have hne : ∀ k l, k < 19 * (N + 1) → l < 19 * (N + 1) → k ≠ l → FBpos N k ≠ FBpos N l :=
    fun k l h1 h2 h3 h => h3 (FBpos_inj N k l h1 h2 h)
  let τ := Equiv.swap (FBpos N (19 * (N + 1) - 1 - b)) (FBpos N i)
  have t1 : τ (FBpos N (19 * (N + 1) - 1 - b)) = FBpos N i := Equiv.swap_apply_left _ _
  have t3 : ∀ k, k < 19 * (N + 1) → (k < 2 * a ∨ 19 * (N + 1) ≤ k + b) → τ (FBpos N k) = FBpos N k :=
    fun k hk hk2 => Equiv.swap_apply_of_ne_of_ne (hne _ _ hk (by omega) (by omega))
      (hne _ _ hk (by omega) (by omega))
  unfold FBA
  symm
  rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have u1 : FBu (σ * τ) a = FBu σ a := FBu_congr _ _ _ fun k hk =>
    FBv_mul σ τ k k (t3 k (by omega) (Or.inl hk))
  have u2 : FBm (σ * τ) b = FBm σ b := FBm_congr _ _ _ fun k hk =>
    FBv_mul σ τ _ _ (t3 _ (by omega) (Or.inr (by omega)))
  simp only [Equiv.coe_mulRight, FBm, u1, u2, FBv_mul σ τ _ _ t1]

theorem FBZ_pos {V : Type} [Fintype V] [DecidableEq V] (U : Finset V → ℤ) (M : List V) :
    0 < FBZ U M := by
  obtain ⟨ι, _, w, X, _, _, a3, a4, _⟩ := FBZ_rep M U
  rw [a4]; exact a3

theorem FBZ_pair_le {V : Type} [Fintype V] [DecidableEq V] (U : Finset V → ℤ) (M : List V) (i j : V) :
    FBZ (fun W => U W - if i ∈ W ∧ j ∈ W then 1 else 0) M ≤ FBZ U M := by
  obtain ⟨ι, _, w, X, a1, a2, a3, a4, a5⟩ := FBZ_rep M U
  rw [a4, a5]
  refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (a1 x) ?_
  rcases a2 x i with h | h <;> rcases a2 x j with h' | h' <;> rw [h, h'] <;> norm_num

theorem FBZ_mark_ge {V : Type} [Fintype V] [DecidableEq V] (U : Finset V → ℤ) (M : List V) (i : V) :
    FBZ U M / 2 ≤ FBZ U (i :: M) := by
  have h : FBZ U M / 2 ≤ FBZ (fun W => U W - if i ∈ W then 1 else 0) M := by
    have : (fun W => U W - if i ∈ W then (1 : ℤ) else 0) = fun W => U W - if i ∈ W ∧ i ∈ W then 1 else 0 := by
      funext W; simp
    rw [this]
    obtain ⟨ι, _, w, X, a1, a2, a3, a4, a5⟩ := FBZ_rep M U
    rw [a4, a5, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    have := a1 x
    rcases a2 x i with h | h <;> rw [h] <;> nlinarith
  have h0 := FBZ_pos U M
  simp only [FBZ]
  unfold FBp
  linarith

/-- averaged one-step inequality -/
theorem FB_avg (N a b c : ℕ) (hc : 2 * a + b + c = 19 * (N + 1)) (h2 : 2 ≤ c) :
    FBA N (a + 1) b + FBA N a b - 2 * FBA N a (b + 1) ≤
      (Fintype.card (Equiv.Perm (Fin (19 * (N + 1)))) : ℝ) *
        (- Real.log (1 - FBp ^ 2 / 2) + Real.log 2 / c) := by
  set T : ℝ := (Fintype.card (Equiv.Perm (Fin (19 * (N + 1)))) : ℝ) with hT
  let I := Finset.Ico (2 * a) (2 * a + c)
  have hI : I.card = c := by simp [I]
  have hs := Finset.sum_le_sum fun (σ : Equiv.Perm (Fin (19 * (N + 1)))) (_ : σ ∈ Finset.univ) =>
    FB_step (FBu σ a) (FBm σ b) I (FBv σ)
  rw [hI] at hs
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  have e1 : ∑ σ : Equiv.Perm (Fin (19 * (N + 1))), ∑ i ∈ I, ∑ j ∈ I.erase i,
      Real.log (FBZ (fun W => FBu σ a W - if FBv σ i ∈ W ∧ FBv σ j ∈ W then 1 else 0) (FBm σ b)) =
      c * ((c : ℝ) - 1) * FBA N (a + 1) b := by
    rw [Finset.sum_comm]
    have : ∀ i ∈ I, ∑ σ : Equiv.Perm (Fin (19 * (N + 1))), ∑ j ∈ I.erase i,
      Real.log (FBZ (fun W => FBu σ a W - if FBv σ i ∈ W ∧ FBv σ j ∈ W then 1 else 0) (FBm σ b)) =
      ((c : ℝ) - 1) * FBA N (a + 1) b := by
      intro i hi
      rw [Finset.sum_comm, Finset.sum_congr rfl fun j hj => ?_, Finset.sum_const,
        Finset.card_erase_of_mem hi, hI, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hj1 := Finset.mem_erase.1 hj
      have i1 := Finset.mem_Ico.1 hi
      have j1 := Finset.mem_Ico.1 hj1.2
      exact FB_sym_pair N a b i j (Ne.symm hj1.1) i1.1 (by omega) j1.1 (by omega)
    rw [Finset.sum_congr rfl this, Finset.sum_const, hI, nsmul_eq_mul]; ring
  have e2 : ∑ σ : Equiv.Perm (Fin (19 * (N + 1))), ∑ i ∈ I,
      Real.log (FBZ (FBu σ a) (FBv σ i :: FBm σ b)) = c * FBA N a (b + 1) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, hI, nsmul_eq_mul]
    have i1 := Finset.mem_Ico.1 hi
    exact FB_sym_mark N a b i i1.1 (by omega)
  rw [e1, e2] at hs
  have e3 : ∑ σ : Equiv.Perm (Fin (19 * (N + 1))), Real.log (FBZ (FBu σ a) (FBm σ b)) = FBA N a b := rfl
  rw [e3] at hs
  have mono : FBA N (a + 1) b ≤ FBA N a b :=
    Finset.sum_le_sum fun σ _ => Real.log_le_log (FBZ_pos _ _) (FBZ_pair_le _ _ _ _)
  have hc0 : (0 : ℝ) < c := by have : 0 < c := by omega
                               exact_mod_cast this
  have key : (c : ℝ) ^ 2 * (FBA N (a + 1) b + FBA N a b - 2 * FBA N a (b + 1)) ≤
      (c : ℝ) ^ 2 * (T * (- Real.log (1 - FBp ^ 2 / 2) + Real.log 2 / c)) := by
    have x1 : (c : ℝ) ^ 2 * (T * (- Real.log (1 - FBp ^ 2 / 2) + Real.log 2 / c)) =
      (c : ℝ) ^ 2 * T * (- Real.log (1 - FBp ^ 2 / 2)) + c * T * Real.log 2 := by
      field_simp
    rw [x1]
    have x2 := mul_le_mul_of_nonneg_left mono hc0.le
    rw [← hT] at hs
    nlinarith [hs, x2]
  exact le_of_mul_le_mul_left key (by positivity)

/-- the walk, as a maximum principle -/
theorem FB_walk (N s : ℕ) (hs : 1 ≤ s) (T δ L B : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hLB : L ≤ B) (hB : 0 ≤ B)
    (A : ℕ → ℕ → ℝ) (hA0 : ∀ a b, 0 ≤ A a b) (hAL : ∀ a, 2 * a ≤ 19 * (N + 1) → L ≤ A a 0)
    (hstep : ∀ a b c, 2 * a + b + c = 19 * (N + 1) → 2 ≤ c →
      A (a + 1) b + A a b - 2 * A a (b + 1) ≤ T * (δ + Real.log 2 / c)) :
    ∀ b a c : ℕ, 2 * a + b + c = 19 * (N + 1) →
      L - b / 2 * (T * (δ + Real.log 2 / s)) - B * (((c : ℝ) - 2 * s) ^ 2 + b) / s ^ 2 ≤ A a b := by
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hE : 0 ≤ T * (δ + Real.log 2 / s) := by positivity
  intro b
  induction b with
  | zero =>
    intro a c h
    have h1 := hAL a (by omega)
    have h2 : 0 ≤ B * (((c : ℝ) - 2 * s) ^ 2 + (0 : ℕ)) / s ^ 2 := by push_cast; positivity
    simp only [Nat.cast_zero, zero_div, zero_mul, sub_zero] at h2 ⊢
    linarith
  | succ b ih =>
    intro a c h
    by_cases hcs : c ≤ s
    · refine le_trans ?_ (hA0 a (b + 1))
      have h3 : (s : ℝ) ^ 2 ≤ ((c : ℝ) - 2 * s) ^ 2 := by
        have : (c : ℝ) ≤ s := by exact_mod_cast hcs
        nlinarith
      have h4 : B ≤ B * (((c : ℝ) - 2 * s) ^ 2 + (b + 1 : ℕ)) / s ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ hB
        have : (0 : ℝ) ≤ (b + 1 : ℕ) := by positivity
        linarith
      have h5 : 0 ≤ ((b + 1 : ℕ) : ℝ) / 2 * (T * (δ + Real.log 2 / s)) := by positivity
      linarith
    · have h1 := hstep a b (c + 1) (by omega) (by omega)
      have h2 := ih a (c + 1) (by omega)
      have h3 := ih (a + 1) (c - 1) (by omega)
      have h4 : T * (δ + Real.log 2 / ((c + 1 : ℕ) : ℝ)) ≤ T * (δ + Real.log 2 / s) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hT
        refine div_le_div_of_nonneg_left hl2 hs0 ?_
        exact_mod_cast (by omega : s ≤ c + 1)
      rw [Nat.cast_sub (by omega)] at h3
      push_cast at h2 h3 ⊢
      have h5 : B * (((c : ℝ) + 1 - 2 * s) ^ 2 + b) / s ^ 2 + B * (((c : ℝ) - 1 - 2 * s) ^ 2 + b) / s ^ 2 =
          2 * (B * (((c : ℝ) - 2 * s) ^ 2 + (b + 1)) / s ^ 2) := by ring
      linarith

noncomputable def FBg : ℤ → ℕ → ℝ
  | x, 0 => (2 : ℝ) ^ (max x 0)
  | x, k + 1 => (1 - FBp) * FBg x k + FBp * FBg (x - 1) k

theorem FBK_sum {V : Type} [Fintype V] [DecidableEq V] (f : V → ℤ) :
    FBK (fun W => ∑ v ∈ W, f v) = ∑ v, max (f v) 0 := by
  apply le_antisymm
  · obtain ⟨W, hW⟩ := FBK_ex (fun W => ∑ v ∈ W, f v)
    rw [← hW]
    refine (Finset.sum_le_sum fun v _ => le_max_left (f v) 0).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => le_max_right _ _
  · refine le_trans (le_of_eq ?_) (FBK_le (fun W => ∑ v ∈ W, f v) (Finset.univ.filter fun v => 0 ≤ f v))
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · exact max_eq_left h
    · exact max_eq_right (by omega)

theorem FBZ_prod {V : Type} [Fintype V] [DecidableEq V] (M : List V) : ∀ f : V → ℤ,
    FBZ (fun W => ∑ v ∈ W, f v) M = ∏ v, FBg (f v) (M.count v) := by
  induction M with
  | nil =>
    intro f
    simp only [FBZ, FBK_sum, List.count_nil, FBg]
    induction (Finset.univ : Finset V) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num), ih]
  | cons i M ih =>
    intro f
    have h1 : (fun W : Finset V => (∑ v ∈ W, f v) - if i ∈ W then (1 : ℤ) else 0) =
        fun W => ∑ v ∈ W, (f v - if v = i then 1 else 0) := by
      funext W
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [FBZ]
    rw [h1, ih, ih, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun v => FBg (f v - if v = i then 1 else 0) _) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun v => FBg (f v) (List.count v (i :: M))) (Finset.mem_univ i)]
    have h2 : ∏ v ∈ Finset.univ.erase i, FBg (f v - if v = i then 1 else 0) (List.count v M) =
        ∏ v ∈ Finset.univ.erase i, FBg (f v) (List.count v M) :=
      Finset.prod_congr rfl fun v hv => by simp [Finset.ne_of_mem_erase hv]
    have h3 : ∏ v ∈ Finset.univ.erase i, FBg (f v) (List.count v (i :: M)) =
        ∏ v ∈ Finset.univ.erase i, FBg (f v) (List.count v M) :=
      Finset.prod_congr rfl fun v hv => by
        rw [List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hv))]
    rw [h2, h3, List.count_cons_self]
    simp only [if_true, FBg]
    ring

theorem FBm_eq {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) (b : ℕ) (v : Fin (N + 1)) :
    (FBm σ b).count v = ((Finset.range b).filter fun k => FBv σ (19 * (N + 1) - 1 - k) = v).card := by
  induction b with
  | zero => simp [FBm]
  | succ b ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [FBm]
    by_cases h : FBv σ (19 * (N + 1) - 1 - b) = v
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), h, List.count_cons_self, ih]
    · rw [if_neg h, List.count_cons_of_ne h, ih]

theorem FBm_count {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) (v : Fin (N + 1)) :
    (FBm σ (19 * (N + 1))).count v = 19 := by
  rw [FBm_eq]
  have : (Finset.range 19).card = 19 := by simp
  refine Eq.trans ?_ this
  symm
  refine Finset.card_bij (fun r hr => 19 * (N + 1) - 1 -
    (σ.symm ⟨19 * v.val + r, by have := v.isLt; have := Finset.mem_range.1 hr; omega⟩).val) ?_ ?_ ?_
  · intro r hr
    have hr' := Finset.mem_range.1 hr
    have hv := v.isLt
    set x := σ.symm ⟨19 * v.val + r, by omega⟩ with hx
    have hxl := x.isLt
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    unfold FBv
    have e : (⟨(19 * (N + 1) - 1 - (19 * (N + 1) - 1 - x.val)) % (19 * (N + 1)),
        Nat.mod_lt _ (by omega)⟩ : Fin (19 * (N + 1))) = x := by
      apply Fin.ext
      simp only
      rw [show 19 * (N + 1) - 1 - (19 * (N + 1) - 1 - x.val) = x.val by omega, Nat.mod_eq_of_lt hxl]
    apply Fin.ext
    simp only [e]
    rw [hx, Equiv.apply_symm_apply]
    simp only
    omega
  · intro r hr r' hr' h
    have h1 := (σ.symm ⟨19 * v.val + r, by have := v.isLt; have := Finset.mem_range.1 hr; omega⟩).isLt
    have h2 := (σ.symm ⟨19 * v.val + r', by have := v.isLt; have := Finset.mem_range.1 hr'; omega⟩).isLt
    have h3 := σ.symm.injective (Fin.ext (by omega :
      (σ.symm ⟨19 * v.val + r, by have := v.isLt; have := Finset.mem_range.1 hr; omega⟩).val =
      (σ.symm ⟨19 * v.val + r', by have := v.isLt; have := Finset.mem_range.1 hr'; omega⟩).val))
    simp only [Fin.mk.injEq] at h3
    omega
  · intro k hk
    have hk1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    have hk2 := (Finset.mem_filter.1 hk).2
    have hk3 := congrArg Fin.val hk2
    simp only [FBv] at hk3
    set y := σ ⟨(19 * (N + 1) - 1 - k) % (19 * (N + 1)), Nat.mod_lt _ (by omega)⟩ with hy
    refine ⟨y.val % 19, Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)), ?_⟩
    have e : (⟨19 * v.val + y.val % 19, by have := y.isLt; omega⟩ : Fin (19 * (N + 1))) = y :=
      Fin.ext (by simp only; omega)
    rw [e, hy, Equiv.symm_apply_apply]
    simp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem FBg_val : FBg 8 19 = 515568033167917514884524169 / 25 ^ 19 := by
  have h : ∀ (k : ℕ) (x : ℤ), FBg x k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * FBp ^ j * (1 - FBp) ^ (k - j) * 2 ^ (max (x - j) 0) := by
    intro k
    induction k with
    | zero => intro x; simp [FBg]
    | succ k ih =>
      intro x
      rw [FBg, ih, ih, Finset.sum_range_succ' _ (k + 1), Finset.mul_sum, Finset.mul_sum,
        Finset.sum_range_succ' _ k]
      have e : ∑ j ∈ Finset.range (k + 1), ((k + 1).choose (j + 1) : ℝ) * FBp ^ (j + 1) *
          (1 - FBp) ^ (k + 1 - (j + 1)) * 2 ^ (max (x - ((j + 1 : ℕ) : ℤ)) 0) =
          (∑ j ∈ Finset.range (k + 1), FBp * ((k.choose j : ℝ) * FBp ^ j * (1 - FBp) ^ (k - j) *
            2 ^ (max (x - 1 - (j : ℤ)) 0))) +
          ∑ j ∈ Finset.range k, (1 - FBp) * ((k.choose (j + 1) : ℝ) * FBp ^ (j + 1) *
            (1 - FBp) ^ (k - (j + 1)) * 2 ^ (max (x - ((j + 1 : ℕ) : ℤ)) 0)) := by
        have z : ∑ j ∈ Finset.range k, (1 - FBp) * ((k.choose (j + 1) : ℝ) * FBp ^ (j + 1) *
            (1 - FBp) ^ (k - (j + 1)) * 2 ^ (max (x - ((j + 1 : ℕ) : ℤ)) 0)) =
            ∑ j ∈ Finset.range (k + 1), (k.choose (j + 1) : ℝ) * FBp ^ (j + 1) *
            (1 - FBp) ^ (k - j) * 2 ^ (max (x - ((j + 1 : ℕ) : ℤ)) 0) := by
          rw [Finset.sum_range_succ, Nat.choose_succ_self]
          simp only [Nat.cast_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj := Finset.mem_range.1 hj
          rw [show k - j = k - (j + 1) + 1 by omega]; ring
        rw [z, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, show k + 1 - (j + 1) = k - j by omega,
          show x - 1 - (j : ℤ) = x - ((j + 1 : ℕ) : ℤ) by push_cast; ring]
        push_cast; ring
      rw [e]
      simp
      ring
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, FBp]
  norm_num [Nat.choose]

theorem FBA_full (N : ℕ) : FBA N 0 (19 * (N + 1)) =
    (Fintype.card (Equiv.Perm (Fin (19 * (N + 1)))) : ℝ) * ((N + 1) * Real.log (FBg 8 19)) := by
  unfold FBA
  have : ∀ σ : Equiv.Perm (Fin (19 * (N + 1))), Real.log (FBZ (FBu σ 0) (FBm σ (19 * (N + 1)))) =
      (N + 1) * Real.log (FBg 8 19) := by
    intro σ
    have e : FBu σ 0 = fun W => ∑ v ∈ W, (8 : ℤ) := by funext W; simp [FBu, mul_comm]
    rw [e, FBZ_prod]
    simp only [FBm_count, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.log_pow]
    push_cast; ring
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem FBZ_ge_one {V : Type} [Fintype V] [DecidableEq V] (M : List V) : ∀ (U : Finset V → ℤ),
    0 ≤ U ∅ → 1 ≤ FBZ U M := by
  induction M with
  | nil =>
    intro U h
    exact one_le_zpow₀ (by norm_num) (h.trans (FBK_le U ∅))
  | cons i M ih =>
    intro U h
    have h1 := ih U h
    have h2 := ih (fun W => U W - if i ∈ W then 1 else 0) (by simpa using h)
    simp only [FBZ]
    unfold FBp
    linarith

theorem FBu_empty {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) (a : ℕ) : FBu σ a ∅ = 0 := by
  induction a with
  | zero => simp [FBu]
  | succ a ih => simp [FBu, ih]

theorem FBu_anti {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) (a b : ℕ) (h : a ≤ b) (W) :
    FBu σ b W ≤ FBu σ a W := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => simp only [FBu]; split_ifs <;> omega

theorem FBA_mark (N b : ℕ) : ∀ k, FBA N 0 b ≤ FBA N 0 (b + k) +
    k * ((Fintype.card (Equiv.Perm (Fin (19 * (N + 1)))) : ℝ) * Real.log 2) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have : FBA N 0 (b + k) ≤ FBA N 0 (b + k + 1) +
        (Fintype.card (Equiv.Perm (Fin (19 * (N + 1)))) : ℝ) * Real.log 2 := by
      unfold FBA
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun σ _ => ?_
      have h1 := FBZ_mark_ge (FBu σ 0) (FBm σ (b + k)) (FBv σ (19 * (N + 1) - 1 - (b + k)))
      have h2 := FBZ_pos (FBu σ 0) (FBm σ (b + k))
      have h3 := Real.log_le_log (by positivity) h1
      rw [Real.log_div h2.ne' (by norm_num)] at h3
      simp only [FBm]; linarith
    push_cast
    rw [← add_assoc]
    linarith

/-- expected maximum of the full pairing -/
theorem FB_expect (N s h : ℕ) (hs : 1 ≤ s) (hh : 2 * h = 19 * (N + 1)) (hs2 : 2 * s ≤ 19 * (N + 1)) :
    Real.log 2 * ∑ σ : Equiv.Perm (Fin (19 * (N + 1))), (FBK (FBu σ h) : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin (19 * (N + 1)))) : ℝ) * ((N + 1) * Real.log (FBg 8 19)
        + 2 * s * Real.log 2
        + (19 * (N + 1)) / 2 * (- Real.log (1 - FBp ^ 2 / 2) + Real.log 2 / s)
        + Real.log 2 * (8 * (N + 1)) * (19 * (N + 1)) / s ^ 2) := by
  set T : ℝ := (Fintype.card (Equiv.Perm (Fin (19 * (N + 1)))) : ℝ) with hT
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT0 : 0 ≤ T := by positivity
  have hK : ∀ σ : Equiv.Perm (Fin (19 * (N + 1))), (FBK (FBu σ h) : ℝ) ≤ 8 * (N + 1) := by
    intro σ
    obtain ⟨W, hW⟩ := FBK_ex (FBu σ h)
    have h1 := FBu_anti σ 0 h (by omega) W
    have h2 := Finset.card_le_univ W
    rw [Fintype.card_fin] at h2
    simp only [FBu] at h1
    rw [← hW]
    exact_mod_cast (by omega : FBu σ h W ≤ 8 * ((N : ℤ) + 1))
  have hδ : 0 ≤ - Real.log (1 - FBp ^ 2 / 2) := by
    have := Real.log_nonpos (x := 1 - FBp ^ 2 / 2) (by unfold FBp; norm_num) (by unfold FBp; norm_num)
    linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have w := FB_walk N s hs T (- Real.log (1 - FBp ^ 2 / 2))
    (Real.log 2 * ∑ σ : Equiv.Perm (Fin (19 * (N + 1))), (FBK (FBu σ h) : ℝ))
    (T * (Real.log 2 * (8 * (N + 1)))) hT0 hδ
    (by
      have := Finset.sum_le_sum fun (σ : Equiv.Perm (Fin (19 * (N + 1)))) (_ : σ ∈ Finset.univ) => hK σ
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      have := mul_le_mul_of_nonneg_left this hl2.le
      rw [hT]; linarith)
    (by positivity) (FBA N)
    (fun a b => Finset.sum_nonneg fun σ _ => Real.log_nonneg (FBZ_ge_one _ _ (FBu_empty σ a).ge))
    (by
      intro a ha
      unfold FBA
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      simp only [FBm, FBZ]
      rw [Real.log_zpow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hl2.le
      obtain ⟨W, hW⟩ := FBK_ex (FBu σ h)
      have := (FBu_anti σ a h (by omega) W).trans (FBK_le (FBu σ a) W)
      rw [hW] at this
      exact_mod_cast this)
    (fun a b c h1 h2 => FB_avg N a b c h1 h2)
    (19 * (N + 1) - 2 * s) 0 (2 * s) (by omega)
  have m := FBA_mark N (19 * (N + 1) - 2 * s) (2 * s)
  rw [show 19 * (N + 1) - 2 * s + 2 * s = 19 * (N + 1) by omega, FBA_full, ← hT] at m
  have b1 : ((19 * (N + 1) - 2 * s : ℕ) : ℝ) ≤ 19 * (N + 1) := by
    exact_mod_cast (by omega : 19 * (N + 1) - 2 * s ≤ 19 * (N + 1))
  have b2 : ((19 * (N + 1) - 2 * s : ℕ) : ℝ) / 2 * (T * (- Real.log (1 - FBp ^ 2 / 2) + Real.log 2 / s)) ≤
      (19 * (N + 1)) / 2 * (T * (- Real.log (1 - FBp ^ 2 / 2) + Real.log 2 / s)) := by
    refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b3 : T * (Real.log 2 * (8 * (N + 1))) * ((((2 * s : ℕ) : ℝ) - 2 * s) ^ 2 +
      ((19 * (N + 1) - 2 * s : ℕ) : ℝ)) / s ^ 2 ≤
      T * (Real.log 2 * (8 * (N + 1))) * (19 * (N + 1)) / s ^ 2 := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    push_cast at b1 ⊢
    simpa using b1
  have b4 : T * ((N + 1) * Real.log (FBg 8 19)
        + 2 * s * Real.log 2
        + (19 * (N + 1)) / 2 * (- Real.log (1 - FBp ^ 2 / 2) + Real.log 2 / s)
        + Real.log 2 * (8 * (N + 1)) * (19 * (N + 1)) / s ^ 2) =
      T * ((N + 1) * Real.log (FBg 8 19)) + 2 * s * (T * Real.log 2) +
      (19 * (N + 1)) / 2 * (T * (- Real.log (1 - FBp ^ 2 / 2) + Real.log 2 / s)) +
      T * (Real.log 2 * (8 * (N + 1))) * (19 * (N + 1)) / s ^ 2 := by ring
  rw [b4]
  push_cast at m w b1 b2 b3 ⊢
  linarith

theorem FBv_count {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) (v : Fin (N + 1)) :
    ((Finset.range (19 * (N + 1))).filter fun k => FBv σ k = v).card = 19 := by
  refine Eq.trans ?_ (FBm_count σ v)
  rw [FBm_eq]
  refine Finset.card_bij (fun k _ => 19 * (N + 1) - 1 - k) ?_ ?_ ?_
  · intro k hk
    have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    rw [show 19 * (N + 1) - 1 - (19 * (N + 1) - 1 - k) = k by omega]
    exact (Finset.mem_filter.1 hk).2
  · intro k hk k' hk' h
    have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    have h2 := Finset.mem_range.1 (Finset.mem_filter.1 hk').1
    omega
  · intro k hk
    have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    exact ⟨19 * (N + 1) - 1 - k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
      (Finset.mem_filter.1 hk).2⟩, by omega⟩

open scoped Classical in
noncomputable def FBcnt (N : ℕ) (E : Equiv.Perm (Fin (19 * (N + 1))) → Prop) : ℝ :=
  ((Finset.univ.filter E).card : ℝ)

theorem FBcnt_eq (N : ℕ) (E : Equiv.Perm (Fin (19 * (N + 1))) → Prop) [DecidablePred E] :
    FBcnt N E = ((Finset.univ.filter E).card : ℝ) := by
  unfold FBcnt
  congr

theorem FBcnt_mono (N : ℕ) (E E' : Equiv.Perm (Fin (19 * (N + 1))) → Prop) (h : ∀ σ, E σ → E' σ) :
    FBcnt N E ≤ FBcnt N E' := by
  classical
  unfold FBcnt
  exact_mod_cast Finset.card_le_card fun σ hσ =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h _ (Finset.mem_filter.1 hσ).2⟩

/-- one more coincidence costs a factor 19 / h -/
theorem FB_coin (N h : ℕ) (hh : 2 * h = 19 * (N + 1)) (h5 : 5 ≤ h) (S : Finset ℕ) (hS : S.card ≤ 5)
    (p q : ℕ) (hp : p ∈ S) (hSm : ∀ k ∈ S, k < 19 * (N + 1)) (hq : q ∉ S) (hqm : q < 19 * (N + 1))
    (E : Equiv.Perm (Fin (19 * (N + 1))) → Prop)
    (hE : ∀ σ τ : Equiv.Perm (Fin (19 * (N + 1))), (∀ k ∈ S, FBv σ k = FBv τ k) → E σ → E τ) :
    FBcnt N (fun σ => E σ ∧ FBv σ p = FBv σ q) ≤ 19 / h * FBcnt N E := by
  classical
  have hne : ∀ k l, k < 19 * (N + 1) → l < 19 * (N + 1) → k ≠ l → FBpos N k ≠ FBpos N l :=
    fun k l h1 h2 h3 h => h3 (FBpos_inj N k l h1 h2 h)
  let R := Finset.range (19 * (N + 1)) \ S
  have hR : h ≤ R.card := by
    have := Finset.le_card_sdiff S (Finset.range (19 * (N + 1)))
    rw [Finset.card_range] at this
    simp only [R]; omega
  have hsw : ∀ q' ∈ R, (Finset.univ.filter fun σ : Equiv.Perm (Fin (19 * (N + 1))) =>
      E σ ∧ FBv σ p = FBv σ q).card ≤
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (19 * (N + 1))) => E σ ∧ FBv σ p = FBv σ q').card := by
    intro q' hq'
    have q1 := Finset.mem_range.1 (Finset.mem_sdiff.1 hq').1
    have q2 := (Finset.mem_sdiff.1 hq').2
    let τ := Equiv.swap (FBpos N q') (FBpos N q)
    have t : ∀ σ : Equiv.Perm (Fin (19 * (N + 1))), ∀ k ∈ S, FBv (σ * τ) k = FBv σ k := by
      intro σ k hk
      refine FBv_mul σ τ k k (Equiv.swap_apply_of_ne_of_ne ?_ ?_)
      · exact hne _ _ (hSm k hk) q1 (fun h => q2 (h ▸ hk))
      · exact hne _ _ (hSm k hk) hqm (fun h => hq (h ▸ hk))
    refine Finset.card_le_card_of_injOn (fun σ => σ * τ) ?_ (fun σ _ σ' _ h => mul_right_cancel h)
    intro σ hσ
    have hσ := (Finset.mem_filter.1 hσ).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩)
    · exact hE σ _ (fun k hk => (t σ k hk).symm) hσ.1
    · simp only
      rw [t σ p hp, FBv_mul σ τ q' q (Equiv.swap_apply_left _ _)]
      exact hσ.2
  have key : R.card * (Finset.univ.filter fun σ : Equiv.Perm (Fin (19 * (N + 1))) =>
      E σ ∧ FBv σ p = FBv σ q).card ≤ 19 * (Finset.univ.filter E).card := by
    calc _ ≤ ∑ q' ∈ R, (Finset.univ.filter fun σ : Equiv.Perm (Fin (19 * (N + 1))) =>
          E σ ∧ FBv σ p = FBv σ q').card := by
          rw [← smul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hsw
      _ = ∑ σ ∈ Finset.univ.filter E, (R.filter fun q' => FBv σ p = FBv σ q').card := by
          simp only [Finset.card_filter, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases hs : E σ <;> simp [hs]
      _ ≤ ∑ σ ∈ Finset.univ.filter E, 19 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [← FBv_count σ (FBv σ p)]
          refine Finset.card_le_card fun k hk => ?_
          have := Finset.mem_filter.1 hk
          exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 this.1).1, this.2.symm⟩
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have k2 := (Nat.mul_le_mul_right _ hR).trans key
  have h0 : (0 : ℝ) < h := by have : 0 < h := by omega
                              exact_mod_cast this
  rw [FBcnt_eq, FBcnt_eq, div_mul_eq_mul_div, le_div_iff₀ h0, mul_comm]
  exact_mod_cast k2

def FBloop {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) (k : ℕ) : Prop :=
  FBv σ (2 * k) = FBv σ (2 * k + 1)

def FBdbl {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) (k k' : ℕ) : Prop :=
  k ≠ k' ∧ ∃ e : Fin 2, FBv σ (2 * k) = FBv σ (2 * k' + e.val) ∧
    FBv σ (2 * k + 1) = FBv σ (2 * k' + (1 - e.val))

def FBtri {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) (k1 k2 k3 : ℕ) : Prop :=
  k1 ≠ k2 ∧ k2 ≠ k3 ∧ k1 ≠ k3 ∧ ∃ e1 e2 e3 : Fin 2,
    FBv σ (2 * k1 + (1 - e1.val)) = FBv σ (2 * k2 + e2.val) ∧
    FBv σ (2 * k2 + (1 - e2.val)) = FBv σ (2 * k3 + e3.val) ∧
    FBv σ (2 * k1 + e1.val) = FBv σ (2 * k3 + (1 - e3.val))

theorem FBcnt_ex (N : ℕ) {ι : Type} [Fintype ι] (E : ι → Equiv.Perm (Fin (19 * (N + 1))) → Prop) :
    FBcnt N (fun σ => ∃ i, E i σ) ≤ ∑ i, FBcnt N (E i) := by
  classical
  simp only [FBcnt_eq]
  have : (Finset.univ.filter fun σ => ∃ i, E i σ) ⊆
      (Finset.univ : Finset ι).biUnion fun i => Finset.univ.filter (E i) := by
    intro σ hσ
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hσ).2
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  exact_mod_cast (Finset.card_le_card this).trans Finset.card_biUnion_le

theorem FB_loop_cnt (N h : ℕ) (hh : 2 * h = 19 * (N + 1)) (h5 : 5 ≤ h) (k : ℕ) (hk : k < h) :
    FBcnt N (fun σ => FBloop σ k) ≤ 19 / h * FBcnt N (fun _ => True) := by
  refine (FBcnt_mono N _ _ ?_).trans (FB_coin N h hh h5 {2 * k} (by simp) (2 * k) (2 * k + 1)
    (by simp) (by simp; omega) (by simp) (by omega) (fun _ => True) (fun _ _ _ h => h))
  exact fun σ h => ⟨trivial, h⟩

theorem FB_dbl_cnt (N h : ℕ) (hh : 2 * h = 19 * (N + 1)) (h5 : 5 ≤ h) (k k' : ℕ) (hk : k < h) (hk' : k' < h) :
    FBcnt N (fun σ => FBdbl σ k k') ≤ 2 * ((19 / h) ^ 2 * FBcnt N (fun _ => True)) := by
  have c0 : (0 : ℝ) ≤ 19 / h := by positivity
  by_cases hkk : k = k'
  · have : FBcnt N (fun σ => FBdbl σ k k') = 0 := by simp [FBcnt, FBdbl, hkk]
    rw [this]; unfold FBcnt; positivity
  · refine (FBcnt_mono N _ (fun σ => ∃ e : Fin 2, (True ∧ FBv σ (2 * k) = FBv σ (2 * k' + e.val)) ∧
      FBv σ (2 * k + 1) = FBv σ (2 * k' + (1 - e.val))) (fun σ h => h.2.imp fun e h => ⟨⟨trivial, h.1⟩, h.2⟩)).trans ?_
    refine (FBcnt_ex N _).trans ?_
    have : ∀ e : Fin 2, FBcnt N (fun σ => (True ∧ FBv σ (2 * k) = FBv σ (2 * k' + e.val)) ∧
      FBv σ (2 * k + 1) = FBv σ (2 * k' + (1 - e.val))) ≤ (19 / h) ^ 2 * FBcnt N (fun _ => True) := by
      intro e
      have he := e.isLt
      have a1 := FB_coin N h hh h5 {2 * k} (by simp) (2 * k) (2 * k' + e.val)
        (by simp) (by simp; omega) (by simp; omega) (by omega) (fun _ => True) (fun _ _ _ h => h)
      have a2 := FB_coin N h hh h5 {2 * k, 2 * k' + e.val, 2 * k + 1} (Finset.card_le_three.trans (by norm_num))
        (2 * k + 1) (2 * k' + (1 - e.val)) (by simp) (by simp; omega) (by simp; omega) (by omega)
        (fun σ => True ∧ FBv σ (2 * k) = FBv σ (2 * k' + e.val))
        (fun σ τ h1 h2 => ⟨trivial, by rw [← h1 _ (by simp), ← h1 _ (by simp)]; exact h2.2⟩)
      refine a2.trans ((mul_le_mul_of_nonneg_left a1 c0).trans (le_of_eq (by ring)))
    refine (Finset.sum_le_sum fun e _ => this e).trans (le_of_eq (by simp))

theorem FB_tri_cnt (N h : ℕ) (hh : 2 * h = 19 * (N + 1)) (h5 : 5 ≤ h) (k1 k2 k3 : ℕ)
    (hk1 : k1 < h) (hk2 : k2 < h) (hk3 : k3 < h) :
    FBcnt N (fun σ => FBtri σ k1 k2 k3) ≤ 8 * ((19 / h) ^ 3 * FBcnt N (fun _ => True)) := by
  have c0 : (0 : ℝ) ≤ 19 / h := by positivity
  by_cases hkk : k1 ≠ k2 ∧ k2 ≠ k3 ∧ k1 ≠ k3
  · obtain ⟨n1, n2, n3⟩ := hkk
    refine (FBcnt_mono N _ (fun σ => ∃ e : Fin 2 × Fin 2 × Fin 2,
      ((True ∧ FBv σ (2 * k1 + (1 - e.1.val)) = FBv σ (2 * k2 + e.2.1.val)) ∧
      FBv σ (2 * k2 + (1 - e.2.1.val)) = FBv σ (2 * k3 + e.2.2.val)) ∧
      FBv σ (2 * k1 + e.1.val) = FBv σ (2 * k3 + (1 - e.2.2.val)))
      (fun σ h => by
        obtain ⟨_, _, _, e1, e2, e3, x1, x2, x3⟩ := h
        exact ⟨(e1, e2, e3), ⟨⟨trivial, x1⟩, x2⟩, x3⟩)).trans ?_
    refine (FBcnt_ex N _).trans ?_
    have : ∀ e : Fin 2 × Fin 2 × Fin 2, FBcnt N (fun σ =>
      ((True ∧ FBv σ (2 * k1 + (1 - e.1.val)) = FBv σ (2 * k2 + e.2.1.val)) ∧
      FBv σ (2 * k2 + (1 - e.2.1.val)) = FBv σ (2 * k3 + e.2.2.val)) ∧
      FBv σ (2 * k1 + e.1.val) = FBv σ (2 * k3 + (1 - e.2.2.val))) ≤
        (19 / h) ^ 3 * FBcnt N (fun _ => True) := by
      rintro ⟨e1, e2, e3⟩
      have h1 := e1.isLt
      have h2 := e2.isLt
      have h3 := e3.isLt
      simp only
      have a1 := FB_coin N h hh h5 {2 * k1 + (1 - e1.val)} (by simp) (2 * k1 + (1 - e1.val)) (2 * k2 + e2.val)
        (by simp) (by simp; omega) (by simp; omega) (by omega) (fun _ => True) (fun _ _ _ h => h)
      have a2 := FB_coin N h hh h5 {2 * k1 + (1 - e1.val), 2 * k2 + e2.val, 2 * k2 + (1 - e2.val)}
        (Finset.card_le_three.trans (by norm_num))
        (2 * k2 + (1 - e2.val)) (2 * k3 + e3.val) (by simp) (by simp; omega) (by simp; omega) (by omega)
        (fun σ => True ∧ FBv σ (2 * k1 + (1 - e1.val)) = FBv σ (2 * k2 + e2.val))
        (fun σ τ h1 h2 => ⟨trivial, by rw [← h1 _ (by simp), ← h1 _ (by simp)]; exact h2.2⟩)
      have a3 := FB_coin N h hh h5 {2 * k1 + (1 - e1.val), 2 * k2 + e2.val, 2 * k2 + (1 - e2.val),
          2 * k3 + e3.val, 2 * k1 + e1.val} Finset.card_le_five
        (2 * k1 + e1.val) (2 * k3 + (1 - e3.val)) (by simp) (by simp; omega) (by simp; omega) (by omega)
        (fun σ => (True ∧ FBv σ (2 * k1 + (1 - e1.val)) = FBv σ (2 * k2 + e2.val)) ∧
          FBv σ (2 * k2 + (1 - e2.val)) = FBv σ (2 * k3 + e3.val))
        (fun σ τ h1 h2 => ⟨⟨trivial, by rw [← h1 _ (by simp), ← h1 _ (by simp)]; exact h2.1.2⟩,
          by rw [← h1 _ (by simp), ← h1 _ (by simp)]; exact h2.2⟩)
      refine a3.trans ((mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left a1 c0)) c0).trans
        (le_of_eq (by ring)))
    refine (Finset.sum_le_sum fun e _ => this e).trans (le_of_eq ?_)
    simp
  · have : FBcnt N (fun σ => FBtri σ k1 k2 k3) = 0 := by
      have : ∀ σ : Equiv.Perm (Fin (19 * (N + 1))), ¬ FBtri σ k1 k2 k3 := fun σ h => hkk ⟨h.1, h.2.1, h.2.2.1⟩
      simp [FBcnt, this]
    rw [this]; unfold FBcnt; positivity

def FBbad {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) (h k : ℕ) : Prop :=
  FBloop σ k ∨ (∃ k' : Fin h, FBdbl σ k k') ∨ ∃ q : Fin h × Fin h, FBtri σ k q.1 q.2

open scoped Classical in
theorem FB_bad_sum (N h : ℕ) (hh : 2 * h = 19 * (N + 1)) (h5 : 5 ≤ h) :
    ∑ σ : Equiv.Perm (Fin (19 * (N + 1))), (((Finset.range h).filter fun k => FBbad σ h k).card : ℝ) ≤
      55613 * (Fintype.card (Equiv.Perm (Fin (19 * (N + 1)))) : ℝ) := by
  have h0 : (0 : ℝ) < h := by have : 0 < h := by omega
                              exact_mod_cast this
  have hT : FBcnt N (fun _ => True) = (Fintype.card (Equiv.Perm (Fin (19 * (N + 1)))) : ℝ) := by
    simp [FBcnt]
  have e : ∑ σ : Equiv.Perm (Fin (19 * (N + 1))), (((Finset.range h).filter fun k => FBbad σ h k).card : ℝ) =
      ∑ k ∈ Finset.range h, FBcnt N (fun σ => FBbad σ h k) := by
    simp only [FBcnt, Finset.card_filter]
    push_cast
    rw [Finset.sum_comm]
  have hor : ∀ E E' : Equiv.Perm (Fin (19 * (N + 1))) → Prop,
      FBcnt N (fun σ => E σ ∨ E' σ) ≤ FBcnt N E + FBcnt N E' := by
    intro E E'
    rw [FBcnt_eq, FBcnt_eq, FBcnt_eq, Finset.filter_or]
    exact_mod_cast Finset.card_union_le _ _
  rw [e]
  have : ∀ k ∈ Finset.range h, FBcnt N (fun σ => FBbad σ h k) ≤
      55613 / h * (Fintype.card (Equiv.Perm (Fin (19 * (N + 1)))) : ℝ) := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    have b1 := FB_loop_cnt N h hh h5 k hk
    have b2 : FBcnt N (fun σ => ∃ k' : Fin h, FBdbl σ k k') ≤
        h * (2 * ((19 / h) ^ 2 * FBcnt N (fun _ => True))) := by
      refine (FBcnt_ex N _).trans ((Finset.sum_le_sum fun (k' : Fin h) _ =>
        FB_dbl_cnt N h hh h5 k k' hk k'.isLt).trans (le_of_eq (by simp)))
    have b3 : FBcnt N (fun σ => ∃ q : Fin h × Fin h, FBtri σ k q.1 q.2) ≤
        (h * h) * (8 * ((19 / h) ^ 3 * FBcnt N (fun _ => True))) := by
      refine (FBcnt_ex N _).trans ((Finset.sum_le_sum fun (q : Fin h × Fin h) _ =>
        FB_tri_cnt N h hh h5 k q.1 q.2 hk q.1.isLt q.2.isLt).trans (le_of_eq (by simp)))
    have b4 := (hor (fun σ => FBloop σ k) _).trans (add_le_add b1 ((hor _ _).trans (add_le_add b2 b3)))
    refine b4.trans (le_of_eq ?_)
    rw [hT]; field_simp; ring
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

open scoped Classical in
theorem FBu_eq {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) (h : ℕ) (W : Finset (Fin (N + 1))) :
    FBu σ h W = 8 * W.card -
      (((Finset.range h).filter fun k => FBv σ (2 * k) ∈ W ∧ FBv σ (2 * k + 1) ∈ W).card : ℤ) := by
  induction h with
  | zero => simp [FBu]
  | succ h ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [FBu]
    split_ifs with h1
    · rw [Finset.card_insert_of_notMem (by simp), ih]; push_cast; ring
    · rw [ih]; ring

theorem FB_or {N : ℕ} (σ : Equiv.Perm (Fin (19 * (N + 1)))) (k : ℕ) (x y : Fin (N + 1))
    (h : s(FBv σ (2 * k), FBv σ (2 * k + 1)) = s(x, y)) :
    ∃ e : Fin 2, FBv σ (2 * k + e.val) = x ∧ FBv σ (2 * k + (1 - e.val)) = y := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨0, by simpa using h1, by simpa using h2⟩
  · exact ⟨1, by simpa using h2, by simpa using h1⟩

open scoped Classical in
theorem FB_extract (N h : ℕ) (hh : 2 * h = 19 * (N + 1)) (σ : Equiv.Perm (Fin (19 * (N + 1))))
    (hb : 2 * (FBK (FBu σ h) + (((Finset.range h).filter fun k => FBbad σ h k).card : ℤ)) < 5 * (N + 1)) :
    ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
    (∀ x y z, F.Adj x y → F.Adj y z → ¬ F.Adj z x) ∧
    (∀ x, (Finset.univ.filter fun y => F.Adj x y).card ≤ 19) ∧
    ∀ W : Finset (Fin n), (16 * W.card : ℤ) < 5 * n +
      ∑ v, ∑ w, (if v ∈ W ∧ w ∈ W ∧ F.Adj v w then (1 : ℤ) else 0) := by
  have hdbl : ∀ k k', k' < h → ¬ FBbad σ h k →
      s(FBv σ (2 * k), FBv σ (2 * k + 1)) = s(FBv σ (2 * k'), FBv σ (2 * k' + 1)) → k = k' := by
    intro k k' hk' hg he
    by_contra hne
    obtain ⟨e, h1, h2⟩ := FB_or σ k' _ _ he.symm
    exact hg (Or.inr (Or.inl ⟨⟨k', hk'⟩, hne, e, h1.symm, h2.symm⟩))
  let F : SimpleGraph (Fin (N + 1)) :=
    { Adj := fun v w => ∃ k, k < h ∧ ¬ FBbad σ h k ∧ s(FBv σ (2 * k), FBv σ (2 * k + 1)) = s(v, w)
      symm := ⟨fun v w ⟨k, h1, h2, h3⟩ => ⟨k, h1, h2, by rw [h3, Sym2.eq_swap]⟩⟩
      loopless := ⟨fun v ⟨k, h1, h2, h3⟩ => h2 (Or.inl (by
        rw [Sym2.eq_iff] at h3
        unfold FBloop
        rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]))⟩ }
  have hF : ∀ v w, F.Adj v w ↔ ∃ k, k < h ∧ ¬ FBbad σ h k ∧
    s(FBv σ (2 * k), FBv σ (2 * k + 1)) = s(v, w) := fun v w => Iff.rfl
  clear_value F
  refine ⟨N + 1, F, ?_, ?_, ?_⟩
  · intro x y z a1 a2 a3
    have n1 := a1.ne
    have n2 := a2.ne
    have n3 := a3.ne
    obtain ⟨k1, l1, g1, e1⟩ := (hF _ _).1 a1
    obtain ⟨k2, l2, g2, e2⟩ := (hF _ _).1 a2
    obtain ⟨k3, l3, g3, e3⟩ := (hF _ _).1 a3
    have m12 : k1 ≠ k2 := by
      rintro rfl
      rw [e1, Sym2.eq_iff] at e2
      rcases e2 with ⟨a, b⟩ | ⟨a, b⟩
      · exact n1 a
      · exact n3 a.symm
    have m23 : k2 ≠ k3 := by
      rintro rfl
      rw [e2, Sym2.eq_iff] at e3
      rcases e3 with ⟨a, b⟩ | ⟨a, b⟩
      · exact n2 a
      · exact n1 a.symm
    have m13 : k1 ≠ k3 := by
      rintro rfl
      rw [e1, Sym2.eq_iff] at e3
      rcases e3 with ⟨a, b⟩ | ⟨a, b⟩
      · exact n3 a.symm
      · exact n2 b
    obtain ⟨b1, x1, y1⟩ := FB_or σ k1 _ _ e1
    obtain ⟨b2, y2, z2⟩ := FB_or σ k2 _ _ e2
    obtain ⟨b3, z3, x3⟩ := FB_or σ k3 _ _ e3
    exact g1 (Or.inr (Or.inr ⟨(⟨k2, l2⟩, ⟨k3, l3⟩), m12, m23, m13, b1, b2, b3,
      y1.trans y2.symm, z2.trans z3.symm, x1.trans x3.symm⟩))
  · intro x
    rw [← FBv_count σ x]
    have hsub : (Finset.univ.filter fun y => F.Adj x y) ⊆
        ((Finset.range (19 * (N + 1))).filter fun k => FBv σ k = x).image
          fun q => FBv σ (if q % 2 = 0 then q + 1 else q - 1) := by
      intro y hy
      obtain ⟨k, l, _, e⟩ := (hF _ _).1 (Finset.mem_filter.1 hy).2
      obtain ⟨b, x1, y1⟩ := FB_or σ k _ _ e
      have hb := b.isLt
      refine Finset.mem_image.2 ⟨2 * k + b.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), x1⟩, ?_⟩
      rw [← y1]
      congr 1
      split_ifs <;> omega
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · intro W
    let G := (Finset.range h).filter fun k => ¬ FBbad σ h k ∧ FBv σ (2 * k) ∈ W ∧ FBv σ (2 * k + 1) ∈ W
    have c1 : G.card * 2 ≤ ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
        fun p => p.1 ∈ W ∧ p.2 ∈ W ∧ F.Adj p.1 p.2).card := by
      have : (G ×ˢ (Finset.univ : Finset (Fin 2))).card = G.card * 2 := by
        rw [Finset.card_product]; simp
      rw [← this]
      have hs : ∀ (k : ℕ) (e : Fin 2), s(FBv σ (2 * k + e.val), FBv σ (2 * k + (1 - e.val))) =
          s(FBv σ (2 * k), FBv σ (2 * k + 1)) := by
        intro k e
        fin_cases e
        · simp
        · simp [Sym2.eq_swap]
      refine Finset.card_le_card_of_injOn
        (fun p => (FBv σ (2 * p.1 + p.2.val), FBv σ (2 * p.1 + (1 - p.2.val)))) ?_ ?_
      · rintro ⟨k, e⟩ hp
        have hk := Finset.mem_filter.1 (Finset.mem_product.1 hp).1
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩)
        · fin_cases e
          · simpa using hk.2.2.1
          · simpa using hk.2.2.2
        · fin_cases e
          · simpa using hk.2.2.2
          · simpa using hk.2.2.1
        · exact (hF _ _).2 ⟨k, Finset.mem_range.1 hk.1, hk.2.1, (hs k e).symm⟩
      · rintro ⟨k, e⟩ hp ⟨k', e'⟩ hp' heq
        have hk := Finset.mem_filter.1 (Finset.mem_product.1 hp).1
        have hk' := Finset.mem_filter.1 (Finset.mem_product.1 hp').1
        simp only [Prod.mk.injEq] at heq
        have h1 : k = k' := by
          refine hdbl k k' (Finset.mem_range.1 hk'.1) hk.2.1 ?_
          rw [← hs k e, ← hs k' e', heq.1, heq.2]
        subst h1
        have hl : ¬ FBv σ (2 * k) = FBv σ (2 * k + 1) := fun h => hk.2.1 (Or.inl h)
        have : e = e' := by
          fin_cases e <;> fin_cases e' <;> simp_all
        rw [this]
    have c2 : (∑ v, ∑ w, (if v ∈ W ∧ w ∈ W ∧ F.Adj v w then (1 : ℤ) else 0)) =
        (((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
        fun p => p.1 ∈ W ∧ p.2 ∈ W ∧ F.Adj p.1 p.2).card : ℤ) := by
      rw [Finset.card_filter, Fintype.sum_prod_type]; push_cast; rfl
    have c3 : ((Finset.range h).filter fun k => FBv σ (2 * k) ∈ W ∧ FBv σ (2 * k + 1) ∈ W).card ≤
        G.card + ((Finset.range h).filter fun k => FBbad σ h k).card := by
      refine (Finset.card_le_card fun k hk => ?_).trans (Finset.card_union_le _ _)
      have hk := Finset.mem_filter.1 hk
      by_cases hbk : FBbad σ h k
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk.1, hbk⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk.1, hbk, hk.2⟩)
    have c4 := FBK_le (FBu σ h) W
    rw [FBu_eq] at c4
    rw [c2]
    push_cast
    omega

theorem FB_num : Real.log (FBg 8 19) + 19 / 2 * (- Real.log (1 - FBp ^ 2 / 2)) ≤
    5 / 2 * Real.log 2 - Real.log 2 / 200 := by
  have e : (1 : ℝ) - FBp ^ 2 / 2 = 1081 / 1250 := by unfold FBp; norm_num
  rw [e, FBg_val, ← Real.log_inv]
  have h1 : (((515568033167917514884524169 / 25 ^ 19 : ℝ)) ^ 2 * ((1081 / 1250 : ℝ)⁻¹) ^ 19) ^ 100 ≤
      32 ^ 100 / 2 := by norm_num
  have h2 := Real.log_le_log (by positivity) h1
  have e2 : Real.log ((32 : ℝ) ^ 100 / 2) = 100 * (5 * Real.log 2) - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, show (32 : ℝ) = 2 ^ 5 by norm_num,
      Real.log_pow]
    push_cast; ring
  rw [e2, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith

open scoped Classical in
/-- the base graph -/
theorem FG_base_exists : ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
    (∀ x y z, F.Adj x y → F.Adj y z → ¬ F.Adj z x) ∧
    (∀ x, (Finset.univ.filter fun y => F.Adj x y).card ≤ 19) ∧
    ∀ W : Finset (Fin n), (16 * W.card : ℤ) < 5 * n +
      ∑ v, ∑ w, (if v ∈ W ∧ w ∈ W ∧ F.Adj v w then (1 : ℤ) else 0) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N + 1 = 2 * 10 ^ 15 := ⟨2 * 10 ^ 15 - 1, by norm_num⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ, 2 * h = 19 * (N + 1) := ⟨19 * 10 ^ 15, by rw [hN]; norm_num⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 10 ^ 12 := ⟨_, rfl⟩
  have x1 := FB_expect N s h (by rw [hs]; norm_num) hh (by rw [hs, hN]; norm_num)
  have x2 := FB_bad_sum N h hh (by omega)
  set T : ℝ := (Fintype.card (Equiv.Perm (Fin (19 * (N + 1)))) : ℝ) with hT
  have hT0 : 0 < T := by rw [hT]; exact_mod_cast Fintype.card_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNr : (N : ℝ) + 1 = 2 * 10 ^ 15 := by exact_mod_cast hN
  have hsr : (s : ℝ) = 10 ^ 12 := by rw [hs]; norm_num
  by_contra hcon
  have hall : ∀ σ : Equiv.Perm (Fin (19 * (N + 1))), (5 * 10 ^ 15 : ℝ) ≤
      (FBK (FBu σ h) : ℝ) + (((Finset.range h).filter fun k => FBbad σ h k).card : ℝ) := by
    intro σ
    by_contra hlt
    push Not at hlt
    apply hcon
    refine FB_extract N h hh σ ?_
    have : (2 * ((FBK (FBu σ h) : ℝ) + (((Finset.range h).filter fun k => FBbad σ h k).card : ℝ))) <
        5 * ((N : ℝ) + 1) := by rw [hNr]; linarith
    exact_mod_cast this
  have x3 := Finset.sum_le_sum fun (σ : Equiv.Perm (Fin (19 * (N + 1)))) (_ : σ ∈ Finset.univ) => hall σ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib, ← hT] at x3
  have x4 := mul_le_mul_of_nonneg_left x3 hl2.le
  have x5 := mul_le_mul_of_nonneg_left x2 hl2.le
  rw [mul_add] at x4
  rw [hNr, hsr] at x1
  have num := FB_num
  set g := Real.log (FBg 8 19)
  set δ := - Real.log (1 - FBp ^ 2 / 2)
  have y1 : T * (Real.log 2 * (5 * 10 ^ 15)) ≤ T * ((2 * 10 ^ 15 * g + 2 * 10 ^ 12 * Real.log 2
      + 19 * (2 * 10 ^ 15) / 2 * (δ + Real.log 2 / 10 ^ 12)
      + Real.log 2 * (8 * (2 * 10 ^ 15)) * (19 * (2 * 10 ^ 15)) / (10 ^ 12) ^ 2) + 55613 * Real.log 2) := by
    linarith
  have y2 := le_of_mul_le_mul_left y1 hT0
  have y3 : 19 * (2 * 10 ^ 15) / 2 * (δ + Real.log 2 / 10 ^ 12) = 2 * 10 ^ 15 * (19 / 2 * δ) + 19000 * Real.log 2 := by
    ring
  have y4 : Real.log 2 * (8 * (2 * 10 ^ 15)) * (19 * (2 * 10 ^ 15)) / (10 ^ 12) ^ 2 = 608000000 * Real.log 2 := by
    ring
  rw [y3, y4] at y2
  linarith

end Prove2MeJandhyalaFanGain.Proof_bounded_counterexample

open Prove2MeJandhyalaFanGain.Proof_bounded_counterexample

theorem Prove2MeJandhyalaFanGain.bounded_counterexample :
    ∃ (n k : ℕ) (H : SimpleGraph (Fin n)) (L : Fin n → Finset (Fin k)),
      (∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x) ∧
      (∀ x, (L x).card ≤ 46) ∧
      (∃ j : Coloring n k, IsMaximumPacking H L j) ∧
      ∀ j : Coloring n k, IsMaximumPacking H L j →
        ∀ T : Finset (Fin n), (∀ x ∈ T, 0 < d H L j x) →
          (∑ x ∈ T, d H L j x) <
            edgeCount (sharedMissing H L j) +
              edgeCount (fun x y => x ∈ T ∧ y ∈ T ∧ conflict H L j x y) := by
  obtain ⟨n, F, h1, h2, h3⟩ := FG_base_exists
  obtain ⟨g, D, rfl⟩ := FG_data_exists F h1 h2
  exact FG_transfer D h3
