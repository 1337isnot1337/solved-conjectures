import Conjectures.ZhuColoringGame.Graph

/-!
# Neighbourhood facts used by both strategies
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace ZhuColoringGame

open Vx LPos

variable {k h n : ℕ}

lemma isW_zNbr {c : Fin 3} {x : Vx k h} (hx : IsW c x) : ZNbr x := by
  cases x <;> simp_all [IsW, ZNbr]

lemma isW_adj_z {c : Fin 3} {x : Vx k h} (hx : IsW c x) : (Gr k h).Adj z x :=
  adj_z.mpr (isW_zNbr hx)

lemma isW_inF {c : Fin 3} {x : Vx k h} (hx : IsW c x) : x ∈ Fset k h c := by
  cases x <;> simp_all [IsW, Fset, InF]

@[simp] lemma isW_bb {c c' : Fin 3} {i : Fin (k - 3)} : IsW c (bb c' i : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma isW_b {c c' : Fin 3} : IsW c (b c' : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma isW_node {c c' : Fin 3} {t π hπ} : IsW c (node c' t π hπ : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma isW_lf {c c' : Fin 3} {t w hw q} :
    IsW c (lf c' t w hw q : Vx k h) ↔ c' = c ∧ q.IsSat := Iff.rfl
@[simp] lemma not_isW_u {c c' : Fin 3} {i : Fin 3} : ¬ IsW c (u c' i : Vx k h) := id
@[simp] lemma not_isW_a {c c' : Fin 3} {i : Fin (k - 3)} : ¬ IsW c (a c' i : Vx k h) := id
@[simp] lemma not_isW_z {c : Fin 3} : ¬ IsW c (z : Vx k h) := id
@[simp] lemma not_isW_cl {c : Fin 3} {i j} : ¬ IsW c (cl i j : Vx k h) := id

/-- Every vertex of `W` other than `b` has its neighbourhood inside that of `b`. -/
lemma adj_b_of_isW {c : Fin 3} {x y : Vx k h} (hx : IsW c x) (hxb : x ≠ b c)
    (hxy : (Gr k h).Adj x y) : (Gr k h).Adj (b c) y := by
  cases x with
  | bb c' i =>
    simp only [isW_bb] at hx; subst hx
    rcases adj_bb.mp hxy with h | h | h
    · exact adj_b.mpr (Or.inl h)
    · exact adj_b.mpr (Or.inr (Or.inl h))
    · exact adj_b.mpr (Or.inr (Or.inr (Or.inr h)))
  | b c' => simp only [isW_b] at hx; subst hx; exact absurd rfl hxb
  | node c' t π hπ =>
    simp only [isW_node] at hx; subst hx
    rcases adj_node.mp hxy with h | h | ⟨w, hw, q, hq, -, rfl⟩
    · exact adj_b.mpr (Or.inl h)
    · exact adj_b.mpr (Or.inr (Or.inl h))
    · exact adj_b.mpr (Or.inr (Or.inr (Or.inr ⟨t, w, hw, q, hq, rfl⟩)))
  | lf c' t w hw q =>
    obtain ⟨rfl, hq⟩ := hx
    rcases (adj_sat hq).mp hxy with ⟨q', hq', rfl⟩ | h | h | h
    · have : q'.IsCore := by
        cases q <;> simp_all [ladj_sx, ladj_sp] <;> aesop
      exact adj_b.mpr (Or.inr (Or.inr (Or.inr ⟨t, w, hw, q', this, rfl⟩)))
    · exact adj_b.mpr (Or.inl h)
    · exact adj_b.mpr (Or.inr (Or.inl h))
    · exact adj_b.mpr (Or.inr (Or.inr (Or.inl h)))
  | _ => exact absurd hx id

lemma forb_subset_forb_b {c : Fin 3} {x : Vx k h} (hx : IsW c x) (hxb : x ≠ b c)
    (p : Pos (Vx k h) n) : forb (Gr k h) p x ⊆ forb (Gr k h) p (b c) := by
  intro a ha
  rw [mem_forb] at ha ⊢
  obtain ⟨y, hy, hya⟩ := ha
  exact ⟨y, adj_b_of_isW hx hxb hy, hya⟩

/-- The color of `b` is permanently available on the rest of `W` (fact 3). -/
lemma legal_color_b {c : Fin 3} {x : Vx k h} {p : Pos (Vx k h) n} {f : Fin n}
    (hp : Proper (Gr k h) p) (hb : p (b c) = some f) (hx : IsW c x) (hxb : x ≠ b c)
    (hxn : p x = none) : Legal (Gr k h) p x f :=
  ⟨hxn, fun y hy => hp _ _ _ (adj_b_of_isW hx hxb hy) hb⟩

/-- No vertex of `W` carries the hub color. -/
lemma isW_ne_hub {c : Fin 3} {x : Vx k h} {p : Pos (Vx k h) n} {c0 : Fin n}
    (hp : Proper (Gr k h) p) (hz : p z = some c0) (hx : IsW c x) : p x ≠ some c0 :=
  hp _ _ _ (isW_adj_z hx) hz

/-- No vertex of `W` carries a color used on `U`. -/
lemma isW_ne_U {c : Fin 3} {x : Vx k h} {p : Pos (Vx k h) n} {i : Fin 3} {a : Fin n}
    (hp : Proper (Gr k h) p) (hu : p (u c i) = some a) (hx : IsW c x) : p x ≠ some a :=
  hp _ _ _ (adj_u.mpr hx) hu

/-- Vertices of `X` in a leaf have identical neighbourhoods. -/
lemma adj_x_iff {c : Fin 3} {t : Fin (2 * k)} {w : List Bool} {hw : w.length = h}
    (i i' : Fin 3) {y : Vx k h} :
    (Gr k h).Adj (lf c t w hw (.x i)) y ↔ (Gr k h).Adj (lf c t w hw (.x i')) y := by
  rw [adj_core (isCore_x i), adj_core (isCore_x i')]
  simp only [ladj_x]

/-- Neighbours of a core vertex: the opposite part of its leaf, or vertices of `W`. -/
lemma core_nbr {c : Fin 3} {t : Fin (2 * k)} {w : List Bool} {hw : w.length = h} {q : LPos}
    (hq : q.IsCore) {y : Vx k h} (hy : (Gr k h).Adj (lf c t w hw q) y) :
    (∃ q', q'.IsCore ∧ LAdj q q' ∧ y = lf c t w hw q') ∨ IsW c y := by
  rcases (adj_core hq).mp hy with ⟨q', hq', rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨π, hπ, -, rfl⟩
  · rcases core_or_sat q' with h' | h'
    · exact Or.inl ⟨q', h', hq', rfl⟩
    · exact Or.inr ⟨rfl, h'⟩
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

/-- Two vertices of the same part of a core share all neighbours except satellites. -/
lemma adj_same_part {c : Fin 3} {t : Fin (2 * k)} {w : List Bool} {hw : w.length = h}
    {q q' : LPos} (hq : q.IsCore) (hq' : q'.IsCore) (hpart : ¬ LAdj q q') {y : Vx k h}
    (hy : (Gr k h).Adj (lf c t w hw q) y) (hys : ¬ IsW c y ∨ ∀ s, y ≠ lf c t w hw s ∨ ¬ s.IsSat) :
    (Gr k h).Adj (lf c t w hw q') y := by
  rw [adj_core hq'] 
  rcases (adj_core hq).mp hy with ⟨r, hr, rfl⟩ | h1 | h1 | h1
  · left; refine ⟨r, ?_, rfl⟩
    rcases core_or_sat r with hrc | hrs
    · cases q <;> cases q' <;> cases r <;> simp_all [ladj_x, ladj_y]
    · exfalso
      rcases hys with h2 | h2
      · exact h2 ⟨rfl, hrs⟩
      · rcases h2 r with h3 | h3
        · exact h3 rfl
        · exact h3 hrs
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))

/-- Neighbours of a vertex of `F` lie in `F` or are the hub. -/
lemma nbr_of_inF {c : Fin 3} {x y : Vx k h} (hx : x ∈ Fset k h c) (hy : (Gr k h).Adj x y) :
    y ∈ Fset k h c ∨ y = z := by
  cases x with
  | u c' i =>
    simp only [mem_Fset_u] at hx; subst hx
    exact Or.inl (isW_inF (adj_u.mp hy))
  | a c' i =>
    simp only [mem_Fset_a] at hx; subst hx
    rcases adj_a.mp hy with rfl | ⟨t, w, hw, q, -, rfl⟩ <;> simp
  | bb c' i =>
    simp only [mem_Fset_bb] at hx; subst hx
    rcases adj_bb.mp hy with rfl | ⟨j, rfl⟩ | ⟨t, w, hw, q, -, rfl⟩ <;> simp
  | b c' =>
    simp only [mem_Fset_b] at hx; subst hx
    rcases adj_b.mp hy with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨t, w, hw, q, -, rfl⟩ <;> simp
  | node c' t π hπ =>
    simp only [mem_Fset_node] at hx; subst hx
    rcases adj_node.mp hy with rfl | ⟨j, rfl⟩ | ⟨w, hw, q, -, -, rfl⟩ <;> simp
  | lf c' t w hw q =>
    simp only [mem_Fset_lf] at hx; subst hx
    rcases core_or_sat q with hq | hq
    · rcases (adj_core hq).mp hy with ⟨r, -, rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨π, hπ, -, rfl⟩ <;> simp
    · rcases (adj_sat hq).mp hy with ⟨r, -, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp
  | _ => exact absurd hx id

end ZhuColoringGame
