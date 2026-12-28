import Conjectures.ErdosKleitmanMaximalUnions.Lower

/-!
# Counting maximal unions of intersecting families

Formalization of the written proof in `results/erdos-kleitman-maximal-unions/PROOF.md` (question
(3) of Erdős and Kleitman, 1974). `M k n` counts the inclusion-maximal unions of `k` different
maximal intersecting families on `[n]` and `W n = n.choose (n / 2)`.

* `theorem_one_two`: `log₂ M_2(n) / W_n → 1/2` (Theorem 1(i)).
* `theorem_one_three`, `half_lt_logb_three`: for fixed `k ≥ 3`,
  `liminf log₂ M_k(n) / W_n ≥ (log₂ 3)/3 > 1/2` (Theorem 1(ii)).
* `theorem_six`, `theorem_six_eval`, `theorem_six_minimum`: the finite formula by sizes
  (Theorem 6), with the sweep evaluation of its transforms.
-/

set_option linter.unusedSectionVars false

namespace ErdosKleitmanMaximalUnions

open Finset Filter
open scoped Topology

/-! ## Section 6: three choices for every three positions -/

section Triples

variable {k : ℕ} {μ μ' : Type*} [PartialOrder μ] [PartialOrder μ'] [DecidableEq μ]
  [DecidableEq μ'] {h : Fin k → μ → ℕ}

/-- Two links of distinct colours sharing a centre on side `sc`. -/
def tripleGadget (sc : Bool) (C E1 E2 : μ) (j1 j2 : Fin k) (lvl : ℕ) (hj : j1 ≠ j2)
    (hE : E1 ≠ E2) (hlt : if sc then C < E1 ∧ C < E2 else E1 < C ∧ E2 < C)
    (t1 : h j1 C = h j1 E1) (t2 : h j2 C = h j2 E2)
    (hC : if sc then ∀ j, h j C ≤ lvl else ∀ j, lvl ≤ h j C)
    (hE1 : if (!sc) then ∀ j, h j E1 ≤ lvl else ∀ j, lvl ≤ h j E1)
    (hE2 : if (!sc) then ∀ j, h j E2 ≤ lvl else ∀ j, lvl ≤ h j E2)
    (lC : ∀ j, h j C = lvl ↔ j = j1 ∨ j = j2) (l1 : ∀ j, h j E1 = lvl ↔ j = j1)
    (l2 : ∀ j, h j E2 = lvl ↔ j = j2) : Gadget h where
  opts := 3
  lvl := lvl
  pos := {(sc, C), (!sc, E1), (!sc, E2)}
  sel o := if o = 0 then {((!sc, E1), j1), ((!sc, E2), j2)}
    else if o = 1 then {((sc, C), j2), ((!sc, E1), j1)} else {((sc, C), j1), ((!sc, E2), j2)}
  opts_pos := by norm_num
  level p hp := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hC
    · exact hE1
    · exact hE2
  sel_pos o x hx := by
    split_ifs at hx <;> simp only [mem_insert, mem_singleton] at hx <;>
      rcases hx with rfl | rfl <;> simp
  sel_list o x hx := by
    split_ifs at hx <;> simp only [mem_insert, mem_singleton] at hx <;>
      rcases hx with rfl | rfl
    all_goals first
      | exact (l1 _).2 rfl
      | exact (l2 _).2 rfl
      | exact (lC _).2 (Or.inl rfl)
      | exact (lC _).2 (Or.inr rfl)
  sel_link o x hx := by
    have key : ∀ (j : Fin k) (E : μ), (E = E1 ∨ E = E2) → (if sc then C < E else E < C) →
        h j C = h j E → ∀ y : (Bool × μ) × Fin k, y.2 = j → (y.1 = (sc, C) ∨ y.1 = (!sc, E)) →
        ∃ S T, S < T ∧ h y.2 S = h y.2 T ∧ (true, S) ∈ ({(sc, C), (!sc, E1), (!sc, E2)} :
          Finset (Bool × μ)) ∧ (false, T) ∈ ({(sc, C), (!sc, E1), (!sc, E2)} :
          Finset (Bool × μ)) ∧ (y.1 = (true, S) ∨ y.1 = (false, T)) := by
      intro j E hEE hl ht y hy hy1
      subst hy
      cases sc
      · refine ⟨E, C, hl, ht.symm, ?_, by simp, ?_⟩
        · rcases hEE with rfl | rfl <;> simp
        · simpa [or_comm] using hy1
      · refine ⟨C, E, hl, ht, by simp, ?_, ?_⟩
        · rcases hEE with rfl | rfl <;> simp
        · simpa using hy1
    have lt1 : if sc then C < E1 else E1 < C := by
      cases sc
      · exact hlt.1
      · exact hlt.1
    have lt2 : if sc then C < E2 else E2 < C := by
      cases sc
      · exact hlt.2
      · exact hlt.2
    split_ifs at hx <;> simp only [mem_insert, mem_singleton] at hx <;>
      rcases hx with rfl | rfl
    all_goals first
      | exact key j1 E1 (Or.inl rfl) lt1 t1 _ rfl (Or.inr rfl)
      | exact key j2 E2 (Or.inr rfl) lt2 t2 _ rfl (Or.inr rfl)
      | exact key j1 E1 (Or.inl rfl) lt1 t1 _ rfl (Or.inl rfl)
      | exact key j2 E2 (Or.inr rfl) lt2 t2 _ rfl (Or.inl rfl)
  sel_one o S T j _ _ h1 h2 := by
    have key : ∀ x y : (Bool × μ) × Fin k, x.2 ≠ y.2 → ((true, S), j) ∈ ({x, y} : Finset _) →
        ((false, T), j) ∈ ({x, y} : Finset _) → False := by
      intro x y hne a b
      simp only [mem_insert, mem_singleton] at a b
      rcases a with rfl | rfl <;> rcases b with b | b
      · exact absurd (congrArg (fun z => z.1.1) b) (by simp)
      · exact hne (by rw [← b])
      · exact hne (by rw [← b])
      · exact absurd (congrArg (fun z => z.1.1) b) (by simp)
    split_ifs at h1 h2
    · exact key _ _ hj h1 h2
    · exact key _ _ hj.symm h1 h2
    · exact key _ _ hj h1 h2
  cover o o' ho p hp := by
    have h3 : ∀ o : Fin 3, o = 0 ∨ o = 1 ∨ o = 2 := by decide
    simp only [mem_insert, mem_singleton] at hp
    rcases h3 o with rfl | rfl | rfl <;> rcases h3 o' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl ho
        | (rcases hp with rfl | rfl | rfl <;>
            simp [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
              show (2 : Fin 3) ≠ 1 by decide, exists_or])
  uncolorable col hc hd := by
    have c1 := (l1 _).1 (hc (!sc, E1) (by simp))
    have c2 := (l2 _).1 (hc (!sc, E2) (by simp))
    have c0 := (lC _).1 (hc (sc, C) (by simp))
    cases sc
    · simp only [Bool.not_false] at c1 c2
      have d1 := hd E1 C (by simp) (by simp) hlt.1.le
      have d2 := hd E2 C (by simp) (by simp) hlt.2.le
      rcases c0 with e | e
      · exact d1 (c1.trans e.symm)
      · exact d2 (c2.trans e.symm)
    · simp only [Bool.not_true] at c1 c2
      have d1 := hd C E1 (by simp) (by simp) hlt.1.le
      have d2 := hd C E2 (by simp) (by simp) hlt.2.le
      rcases c0 with e | e
      · exact d1 (e.trans c1.symm)
      · exact d2 (e.trans c2.symm)

/-- Copy a group along an order embedding of markers, shifting all heights. -/
def liftGadget (ι : μ ↪o μ') (h' : Fin k → μ' → ℕ) (off : ℕ)
    (hh : ∀ j x, h' j (ι x) = off + h j x) (g : Gadget h) : Gadget h' where
  opts := g.opts
  lvl := off + g.lvl
  pos := g.pos.image fun p => (p.1, ι p.2)
  sel o := (g.sel o).image fun x => ((x.1.1, ι x.1.2), x.2)
  opts_pos := g.opts_pos
  level p hp := by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    have := g.level q hq
    dsimp only
    split_ifs at this ⊢ <;> intro j <;> rw [hh] <;> have := this j <;> omega
  sel_pos o x hx := by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact mem_image.2 ⟨y.1, g.sel_pos o y hy, rfl⟩
  sel_list o x hx := by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    dsimp only
    rw [hh, g.sel_list o y hy]
  sel_link o x hx := by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨S, T, h1, h2, h3, h4, h5⟩ := g.sel_link o y hy
    refine ⟨ι S, ι T, ι.lt_iff_lt.2 h1, by rw [hh, hh, h2], mem_image.2 ⟨_, h3, rfl⟩,
      mem_image.2 ⟨_, h4, rfl⟩, ?_⟩
    rcases h5 with h5 | h5 <;> simp [h5]
  sel_one o S T j hlt he h1 h2 := by
    obtain ⟨x, hx, ex⟩ := mem_image.1 h1
    obtain ⟨y, hy, ey⟩ := mem_image.1 h2
    obtain ⟨⟨b1, S0⟩, j1⟩ := x
    obtain ⟨⟨b2, T0⟩, j2⟩ := y
    simp only [Prod.mk.injEq] at ex ey
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ex
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ey
    rw [hh, hh] at he
    exact g.sel_one o S0 T0 _ (ι.lt_iff_lt.1 hlt) (by omega) hx hy
  cover o o' ho p hp := by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    obtain ⟨j, hj | hj⟩ := g.cover o o' ho q hq
    · exact ⟨j, Or.inl (mem_image.2 ⟨_, hj, rfl⟩)⟩
    · exact ⟨j, Or.inr (mem_image.2 ⟨_, hj, rfl⟩)⟩
  uncolorable col hc hd := by
    refine g.uncolorable (fun p => col (p.1, ι p.2)) (fun p hp => ?_) fun S T hS hT hST => ?_
    · have := hc (p.1, ι p.2) (mem_image.2 ⟨p, hp, rfl⟩)
      dsimp only at this
      rw [hh] at this
      omega
    · exact hd (ι S) (ι T) (mem_image.2 ⟨_, hS, rfl⟩) (mem_image.2 ⟨_, hT, rfl⟩)
        (ι.le_iff_le.2 hST)

/-- One link with the single colour `j` on the lists at both ends. -/
def linkGadget (S T : μ) (j : Fin k) (lvl : ℕ) (hlt : S < T)
    (hS : ∀ i, h i S ≤ lvl) (hT : ∀ i, lvl ≤ h i T)
    (lS : ∀ i, h i S = lvl ↔ i = j) (lT : ∀ i, h i T = lvl ↔ i = j) : Gadget h where
  opts := 2
  lvl := lvl
  pos := {(true, S), (false, T)}
  sel o := if o = 0 then {((true, S), j)} else {((false, T), j)}
  opts_pos := by norm_num
  level p hp := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hS
    · exact hT
  sel_pos o x hx := by
    split_ifs at hx <;> rw [mem_singleton] at hx <;> subst hx <;> simp
  sel_list o x hx := by
    split_ifs at hx <;> rw [mem_singleton] at hx <;> subst hx
    · exact (lS _).2 rfl
    · exact (lT _).2 rfl
  sel_link o x hx := by
    refine ⟨S, T, hlt, ?_, by simp, by simp, ?_⟩ <;>
      (split_ifs at hx <;> rw [mem_singleton] at hx <;> subst hx)
    · exact ((lS _).2 rfl).trans ((lT _).2 rfl).symm
    · exact ((lS _).2 rfl).trans ((lT _).2 rfl).symm
    · exact Or.inl rfl
    · exact Or.inr rfl
  sel_one o S' T' i _ _ h1 h2 := by
    split_ifs at h1 h2 <;> rw [mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at h1 h2
    · exact Bool.false_ne_true h2.1.1
    · exact Bool.false_ne_true h1.1.1.symm
  cover o o' ho p hp := by
    have h2 : ∀ o : Fin 2, o = 0 ∨ o = 1 := by decide
    simp only [mem_insert, mem_singleton] at hp
    rcases h2 o with rfl | rfl <;> rcases h2 o' with rfl | rfl <;>
      first
        | exact absurd rfl ho
        | (rcases hp with rfl | rfl <;> simp [show (1 : Fin 2) ≠ 0 by decide])
  uncolorable col hc hd := by
    have c1 := (lS _).1 (hc (true, S) (by simp))
    have c2 := (lT _).1 (hc (false, T) (by simp))
    exact hd S T (by simp) (by simp) hlt.le (c1.trans c2.symm)

end Triples

/-- **Lemma 4** as stated with pairs and triples: `P` indexes pairs (built by `linkGadget`) and
`U` indexes triples (built by `tripleGadget`), all on disjoint positions. -/
theorem lemma_four_pairs_triples {k : ℕ} (hk : 0 < k) {μ β : Type*} [PartialOrder μ] [Fintype μ]
    [DecidableEq μ] [Fintype β] [DecidableEq β] (e : μ ≃o Finset β) {h : Fin k → μ → ℕ}
    (hmono : ∀ j, Monotone (h j)) (hmatch : Matching h) {P U : Type*} [Fintype P]
    [DecidableEq P] [Fintype U] [DecidableEq U] (pairs : P → Gadget h) (triples : U → Gadget h)
    (h2 : ∀ a, (pairs a).opts = 2) (h3 : ∀ a, (triples a).opts = 3)
    (hdisj : ∀ a b, a ≠ b → Disjoint (Sum.elim pairs triples a).pos (Sum.elim pairs triples b).pos)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ((Fintype.card P + Fintype.card U * Real.logb 2 3) / 2 ^ (Fintype.card β + 1) - ε) * W n
        ≤ Real.logb 2 (M k n) := by
  have key := lemma_four hk e hmono hmatch (Sum.elim pairs triples) hdisj ε hε
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h2, h3, Nat.cast_ofNat,
    Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num), sum_const, card_univ, nsmul_eq_mul,
    mul_one] using key

/-! ### The recursive heights -/

section Recursion

variable {d : ℕ}

/-- The pairs of marker coordinates, one set of bits for each pair. -/
abbrev Tail (s : ℕ) := Fin s → Finset (Fin 2)

def wt {s : ℕ} (τ : Tail s) : ℕ := ∑ i, (τ i).card

lemma wt_le {s : ℕ} (τ : Tail s) : wt τ ≤ 2 * s := by
  refine (sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans ?_
  · exact (card_le_univ _).trans (by simp)
  · simp [mul_comm]

lemma wt_mono {s : ℕ} : Monotone (wt (s := s)) := fun _ _ h =>
  sum_le_sum fun i _ => card_le_card (h i)

lemma wt_eq {s : ℕ} {σ τ : Tail s} (h : σ ≤ τ) (he : wt σ = wt τ) : σ = τ := by
  funext i
  exact eq_of_subset_of_card_le (h i)
    ((sum_eq_sum_iff_of_le fun j _ => card_le_card (h j)).1 he i (mem_univ _)).ge

/-- The row of the table of (8) for a first pair other than `10`: `00`, `01`, `11`. -/
def rowOf (p : Finset (Fin 2)) : ℕ := if p = ∅ then 0 else if p = univ then 2 else 1

lemma rowOf_mono : ∀ p q : Finset (Fin 2), p ⊆ q → p ≠ {0} → q ≠ {0} →
    rowOf p ≤ rowOf q ∧ (rowOf p = rowOf q → p = q) := by
  unfold rowOf
  decide

lemma eq_univ_of_zero : ∀ q : Finset (Fin 2), {0} ⊆ q → q ≠ {0} → rowOf q = 2 := by
  unfold rowOf
  decide

lemma eq_empty_of_zero : ∀ p : Finset (Fin 2), p ⊆ {0} → p ≠ {0} → rowOf p = 0 := by
  unfold rowOf
  decide

def amax (d : ℕ) : ℕ := (univ : Finset (Finset (Fin d))).sup aa

lemma aa_le_amax (P : Finset (Fin d)) : aa P ≤ amax d := le_sup (mem_univ _)

/-- The table (8), with all entries doubled and the constant `K = amax`. Rows `0, 1, 2` are
`A = 00`, `C = 01`, `B = 11`; `j` is the colour, counted from `0`. -/
noncomputable def alph (r j : ℕ) (P : Finset (Fin d)) : ℕ :=
  if r = 0 then (if j = 2 then 2 * aa P else if j < 2 then 2 * uu j P else aa P + bb P)
  else if r = 1 then
    (if j = 0 then 2 * amax d + 2 * bb P else if j = 2 then 2 * aa P else amax d + aa P + bb P)
  else (if j = 0 then 2 * amax d + 2 * bb P else if j = 1 then 2 * amax d + 2 * uu 0 P
    else if j = 2 then 2 * amax d + 2 * uu 1 P else 2 * amax d + aa P + bb P)

/-- The equalities between distinct comparable entries of the table. -/
def Tie (j : ℕ) (P : Finset (Fin d)) (r : ℕ) (Q : Finset (Fin d)) (r' : ℕ) : Prop :=
  (r = 0 ∧ r' = 0 ∧ j < 2 ∧ P ⊂ Q ∧ uu j P = uu j Q) ∨
  (r = 2 ∧ r' = 2 ∧ (j = 1 ∨ j = 2) ∧ P ⊂ Q ∧ uu (j - 1) P = uu (j - 1) Q) ∨
  (P = Q ∧ ((r = 0 ∧ r' = 1 ∧ j = 2) ∨ (r = 1 ∧ r' = 2 ∧ j = 0)))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
lemma alph_step {j r r' : ℕ} (hr : r ≤ r') (hr' : r' ≤ 2) {P Q : Finset (Fin d)} (h : P ⊆ Q) :
    alph r j P ≤ alph r' j Q ∧
      (alph r j P = alph r' j Q → (r = r' ∧ P = Q) ∨ Tie j P r Q r') := by
  have hcase : P = Q ∨ (P ⊂ Q ∧ aa P < aa Q ∧ bb P < bb Q) := by
    rcases eq_or_ssubset_of_subset h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, aa_strictMono h, bb_strictMono h⟩
  have haP := aa_le_amax P
  have haQ := aa_le_amax Q
  have b1 := bb_lt_aa P
  have b2 := bb_lt_aa Q
  have b3 := bb_pos P
  have u0 := uu_le_aa 0 P
  have u1 := uu_le_aa 1 P
  have l0 := bb_le_uu 0 Q
  have l1 := bb_le_uu 1 Q
  have m0 := uu_mono (d := d) (i := 0) (by norm_num) h
  have m1 := uu_mono (d := d) (i := 1) (by norm_num) h
  have v0 := bb_le_uu 0 P
  have v1 := bb_le_uu 1 P
  have m : j < 2 → uu j P ≤ uu j Q := fun hj => uu_mono hj h
  have g1 := uu_le_aa j P
  have g2 := bb_le_uu j P
  have g3 := uu_le_aa j Q
  have g4 := bb_le_uu j Q
  have : (r = 0 ∨ r = 1 ∨ r = 2) ∧ (r' = 0 ∨ r' = 1 ∨ r' = 2) := by omega
  obtain ⟨h1 | h1 | h1, h2 | h2 | h2⟩ := this <;> subst h1 <;> subst h2 <;>
    (try (exfalso; omega)) <;>
    simp only [alph, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] <;>
    split_ifs <;>
    (try have := m (by omega)) <;>
    refine ⟨by rcases hcase with rfl | ⟨-, ha, hb⟩ <;> omega, fun he => ?_⟩ <;>
    rcases hcase with hPQ | ⟨hs, ha, hb⟩ <;> (try subst hPQ) <;> (try subst j) <;>
    first
      | (exfalso; omega)
      | (refine Or.inl ⟨?_, ?_⟩ <;> first | rfl | assumption)
      | (refine Or.inl ⟨trivial, ?_⟩ <;> first | rfl | assumption)
      | (refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩) <;> first | rfl | assumption | omega)
      | (refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩)) <;>
          first | rfl | assumption | omega | (simp only [Nat.reduceSub]; omega))
      | (refine Or.inr (Or.inr (Or.inr ⟨?_, Or.inl ⟨?_, ?_, ?_⟩⟩)) <;> first | rfl | omega)
      | (refine Or.inr (Or.inr (Or.inr ⟨?_, Or.inr ⟨?_, ?_, ?_⟩⟩)) <;> first | rfl | omega)

set_option linter.unusedTactic false in
lemma tie_matching {j : ℕ} {P Q P' Q' : Finset (Fin d)} {r s r' s' : ℕ} (h : Tie j P r Q s)
    (h' : Tie j P' r' Q' s')
    (hv : (P = P' ∧ r = r') ∨ (P = Q' ∧ r = s') ∨ (Q = P' ∧ s = r') ∨ (Q = Q' ∧ s = s')) :
    (P = P' ∧ r = r') ∧ (Q = Q' ∧ s = s') := by
  rcases h with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a0, ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩⟩ <;>
    rcases h' with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ |
      ⟨b0, ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩⟩ <;>
    subst a1 a2 b1 b2 <;>
    first
      | (exfalso; omega)
      | (have := uu_matching (i := j) (by omega) a4 b4 a5 b5 (by
            rcases hv with h | h | h | h
            · exact Or.inl h.1
            · exact Or.inr (Or.inl h.1)
            · exact Or.inr (Or.inr (Or.inl h.1))
            · exact Or.inr (Or.inr (Or.inr h.1)))
         exact ⟨⟨this.1, rfl⟩, this.2, rfl⟩)
      | (have := uu_matching (i := j - 1) (by omega) a4 b4 a5 b5 (by
            rcases hv with h | h | h | h
            · exact Or.inl h.1
            · exact Or.inr (Or.inl h.1)
            · exact Or.inr (Or.inr (Or.inl h.1))
            · exact Or.inr (Or.inr (Or.inr h.1)))
         exact ⟨⟨this.1, rfl⟩, this.2, rfl⟩)
      | (subst a0 b0
         rcases hv with ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, -⟩ <;>
           first
             | exact ⟨⟨h, rfl⟩, h, rfl⟩)

/-- The markers: a subset of the `d` chain coordinates and `s` pairs. -/
abbrev Mk (d s : ℕ) := Finset (Fin d) × Tail s

/-- The recursive height functions. A first pair `10` carries an affine copy of the previous
construction; the other three first pairs carry the columns of the table (8). -/
noncomputable def Hh (d k : ℕ) : (s : ℕ) → Fin k → Mk d s → ℕ
  | 0, _, x => x.1.card
  | s + 1, j, x =>
    if x.2 0 = {0} then
      (univ.sup (fun y : Fin k × Mk d s => Hh d k s y.1 y.2) + 2 * s + 1) * (2 * amax d)
        + 2 * s + 1 + Hh d k s j (x.1, Fin.tail x.2)
    else
      (univ.sup (fun y : Fin k × Mk d s => Hh d k s y.1 y.2) + 2 * s + 1)
        * alph (rowOf (x.2 0)) j.val x.1 + wt (Fin.tail x.2)

variable {k : ℕ}

noncomputable def lam (d k s : ℕ) : ℕ :=
  univ.sup (fun y : Fin k × Mk d s => Hh d k s y.1 y.2) + 2 * s + 1

noncomputable def off (d k s : ℕ) : ℕ := lam d k s * (2 * amax d) + 2 * s + 1

lemma Hh_copy {s : ℕ} {j : Fin k} {x : Mk d (s + 1)} (h : x.2 0 = {0}) :
    Hh d k (s + 1) j x = off d k s + Hh d k s j (x.1, Fin.tail x.2) := by
  rw [Hh, ite_eq_left h]
  rfl

lemma Hh_outer {s : ℕ} {j : Fin k} {x : Mk d (s + 1)} (h : x.2 0 ≠ {0}) :
    Hh d k (s + 1) j x
      = lam d k s * alph (rowOf (x.2 0)) j.val x.1 + wt (Fin.tail x.2) := by
  rw [Hh, ite_eq_right h]
  rfl

lemma Hh_le_sup {s : ℕ} (j : Fin k) (y : Mk d s) : Hh d k s j y + 2 * s + 1 ≤ lam d k s := by
  have h : Hh d k s j y ≤ univ.sup (fun y : Fin k × Mk d s => Hh d k s y.1 y.2) :=
    le_sup (f := fun y : Fin k × Mk d s => Hh d k s y.1 y.2) (mem_univ (j, y))
  unfold lam
  omega

/-- The three kinds of comparable markers after one step. -/
lemma Hh_step {s : ℕ} (j : Fin k) {x y : Mk d (s + 1)} (hxy : x ≤ y)
    (hmono : Monotone (Hh d k s j)) :
    Hh d k (s + 1) j x ≤ Hh d k (s + 1) j y ∧
      (x < y → Hh d k (s + 1) j x = Hh d k (s + 1) j y →
        (x.2 0 = {0} ∧ y.2 0 = {0} ∧ (x.1, Fin.tail x.2) < (y.1, Fin.tail y.2) ∧
          Hh d k s j (x.1, Fin.tail x.2) = Hh d k s j (y.1, Fin.tail y.2)) ∨
        (x.2 0 ≠ {0} ∧ y.2 0 ≠ {0} ∧ Fin.tail x.2 = Fin.tail y.2 ∧
          Tie j.val x.1 (rowOf (x.2 0)) y.1 (rowOf (y.2 0)))) := by
  have h1 : x.1 ⊆ y.1 := hxy.1
  have h2 : x.2 0 ⊆ y.2 0 := hxy.2 0
  have h3 : Fin.tail x.2 ≤ Fin.tail y.2 := fun i => hxy.2 i.succ
  have hres : (x.1, Fin.tail x.2) ≤ (y.1, Fin.tail y.2) := ⟨h1, h3⟩
  have hw1 := wt_le (Fin.tail x.2)
  have hw2 := wt_le (Fin.tail y.2)
  have hw := wt_mono h3
  have hsup := fun z => Hh_le_sup (d := d) (s := s) j z
  have recon : ∀ z w : Mk d (s + 1), z.1 = w.1 → z.2 0 = w.2 0 → Fin.tail z.2 = Fin.tail w.2 →
      z = w := by
    intro z w a b c
    refine Prod.ext a ?_
    rw [← Fin.cons_self_tail z.2, ← Fin.cons_self_tail w.2, b, c]
  by_cases hx : x.2 0 = {0} <;> by_cases hy : y.2 0 = {0}
  · rw [Hh_copy hx, Hh_copy hy]
    have := hmono hres
    refine ⟨by omega, fun hlt he => Or.inl ⟨hx, hy, lt_of_le_of_ne hres fun h => ?_,
      by omega⟩⟩
    rw [Prod.mk.injEq] at h
    exact hlt.ne (recon _ _ h.1 (hx.trans hy.symm) h.2)
  · have hr := eq_univ_of_zero _ (hx ▸ h2) hy
    have key : Hh d k (s + 1) j x < Hh d k (s + 1) j y := by
      rw [Hh_copy hx, Hh_outer hy, hr]
      have h4 : 2 * amax d + 2 ≤ alph 2 j.val y.1 := by
        have b3 := bb_pos y.1
        have l0 := bb_le_uu 0 y.1
        have l1 := bb_le_uu 1 y.1
        have b4 := bb_lt_aa y.1
        unfold alph
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        split_ifs <;> omega
      have h5 := Nat.mul_le_mul_left (lam d k s) h4
      rw [Nat.mul_add] at h5
      have h6 := hsup (x.1, Fin.tail x.2)
      unfold off
      omega
    exact ⟨key.le, fun _ he => absurd he key.ne⟩
  · have hr := eq_empty_of_zero _ (hy ▸ h2) hx
    have key : Hh d k (s + 1) j x < Hh d k (s + 1) j y := by
      rw [Hh_copy hy, Hh_outer hx, hr]
      have h4 : alph 0 j.val x.1 ≤ 2 * amax d := by
        have a1 := aa_le_amax x.1
        have u := uu_le_aa j.val x.1
        have b4 := bb_lt_aa x.1
        unfold alph
        simp only [↓reduceIte]
        split_ifs <;> omega
      have h5 := Nat.mul_le_mul_left (lam d k s) h4
      unfold off
      omega
    exact ⟨key.le, fun _ he => absurd he key.ne⟩
  · obtain ⟨hr, hinj⟩ := rowOf_mono _ _ h2 hx hy
    have hr2 : rowOf (y.2 0) ≤ 2 := by
      unfold rowOf
      split_ifs <;> omega
    obtain ⟨ha, htie⟩ := alph_step (j := j.val) hr hr2 h1
    rw [Hh_outer hx, Hh_outer hy]
    have hm := Nat.mul_le_mul_left (lam d k s) ha
    refine ⟨by omega, fun hlt he => Or.inr ⟨hx, hy, ?_⟩⟩
    have hl : 0 < lam d k s := by unfold lam; omega
    have e1 : lam d k s * alph (rowOf (x.2 0)) j.val x.1
        = lam d k s * alph (rowOf (y.2 0)) j.val y.1 := by omega
    have htail : Fin.tail x.2 = Fin.tail y.2 := wt_eq h3 (by omega)
    refine ⟨htail, (htie (Nat.eq_of_mul_eq_mul_left hl e1)).resolve_left fun h => ?_⟩
    exact hlt.ne (recon _ _ h.2 (hinj h.1) htail)

lemma Hh_mono (s : ℕ) (j : Fin k) : Monotone (Hh d k s j) := by
  induction s with
  | zero => exact fun x y h => card_le_card h.1
  | succ s ih => exact fun x y h => (Hh_step j h ih).1

lemma Hh_matching (s : ℕ) : Matching (Hh d k s) := by
  induction s with
  | zero =>
    intro j S T S' T' h _ he _ _
    have h1 : S.1 = T.1 := eq_of_subset_of_card_le h.le.1 (le_of_eq he.symm)
    exact absurd h (by
      rw [show S = T from Prod.ext h1 (Subsingleton.elim _ _)]
      exact lt_irrefl _)
  | succ s ih =>
    intro j S T S' T' h h' he he' hv
    have c1 := (Hh_step j h.le (Hh_mono s j)).2 h he
    have c2 := (Hh_step j h'.le (Hh_mono s j)).2 h' he'
    have recon : ∀ z w : Mk d (s + 1), z.1 = w.1 → z.2 0 = w.2 0 → Fin.tail z.2 = Fin.tail w.2 →
        z = w := by
      intro z w a b c
      refine Prod.ext a ?_
      rw [← Fin.cons_self_tail z.2, ← Fin.cons_self_tail w.2, b, c]
    rcases c1 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      rcases c2 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
    · have hres : ∀ z w : Mk d (s + 1), z = w → (z.1, Fin.tail z.2) = (w.1, Fin.tail w.2) :=
        fun z w e => by rw [e]
      obtain ⟨e1, e2⟩ := ih j _ _ _ _ a3 b3 a4 b4 (by
        rcases hv with e | e | e | e
        · exact Or.inl (hres _ _ e)
        · exact Or.inr (Or.inl (hres _ _ e))
        · exact Or.inr (Or.inr (Or.inl (hres _ _ e)))
        · exact Or.inr (Or.inr (Or.inr (hres _ _ e))))
      rw [Prod.mk.injEq] at e1 e2
      exact ⟨recon _ _ e1.1 (a1.trans b1.symm) e1.2, recon _ _ e2.1 (a2.trans b2.symm) e2.2⟩
    · exfalso
      rcases hv with e | e | e | e
      · exact b1 (e ▸ a1)
      · exact b2 (e ▸ a1)
      · exact b1 (e ▸ a2)
      · exact b2 (e ▸ a2)
    · exfalso
      rcases hv with e | e | e | e
      · exact a1 (e.symm ▸ b1)
      · exact a1 (e.symm ▸ b2)
      · exact a2 (e.symm ▸ b1)
      · exact a2 (e.symm ▸ b2)
    · have htail : Fin.tail S.2 = Fin.tail S'.2 ∧ Fin.tail T.2 = Fin.tail T'.2 := by
        rcases hv with e | e | e | e <;>
          have h := congrArg (fun z : Mk d (s + 1) => Fin.tail z.2) e
        · exact ⟨h, a3.symm.trans (h.trans b3)⟩
        · exact ⟨h.trans b3.symm, a3.symm.trans h⟩
        · exact ⟨a3.trans h, h.trans b3⟩
        · exact ⟨a3.trans (h.trans b3.symm), h⟩
      obtain ⟨⟨e1, r1⟩, e2, r2⟩ := tie_matching a4 b4 (by
        rcases hv with e | e | e | e
        · exact Or.inl ⟨congrArg Prod.fst e, by rw [e]⟩
        · exact Or.inr (Or.inl ⟨congrArg Prod.fst e, by rw [e]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨congrArg Prod.fst e, by rw [e]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨congrArg Prod.fst e, by rw [e]⟩)))
      have inj : ∀ p q : Finset (Fin 2), p ≠ {0} → q ≠ {0} → rowOf p = rowOf q → p = q := by
        unfold rowOf
        decide
      exact ⟨recon _ _ e1 (inj _ _ a1 b1 r1) htail.1, recon _ _ e2 (inj _ _ a2 b2 r2) htail.2⟩

/-! ### The groups -/

/-- A marker with first pair `p`. -/
def mk1 {s : ℕ} (τ : Tail s) (P : Finset (Fin d)) (p : Finset (Fin 2)) : Mk d (s + 1) :=
  (P, Fin.cons p τ)

lemma Hh_mk1 {s : ℕ} (j : Fin k) (τ : Tail s) (P : Finset (Fin d)) {p : Finset (Fin 2)}
    (hp : p ≠ {0}) :
    Hh d k (s + 1) j (mk1 τ P p) = lam d k s * alph (rowOf p) j.val P + wt τ := by
  have h : (mk1 τ P p).2 0 ≠ {0} := by simpa [mk1] using hp
  rw [Hh_outer h]
  simp [mk1]

lemma mk1_lt {s : ℕ} (τ : Tail s) {P Q : Finset (Fin d)} {p q : Finset (Fin 2)} (h1 : P ⊆ Q)
    (h2 : p ⊆ q) (h3 : P ≠ Q ∨ p ≠ q) : mk1 τ P p < mk1 τ Q q := by
  refine lt_of_le_of_ne ⟨h1, fun i => ?_⟩ fun h => ?_
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa [mk1] using h2
    · simp [mk1]
  · simp only [mk1, Prod.mk.injEq, Fin.cons_inj] at h
    exact h3.elim (fun h' => h' h.1) fun h' => h' h.2.1

/-- A triple whose heights are read off one column of markers with the same tail. -/
noncomputable def outerTriple {s : ℕ} (τ : Tail s) (sc : Bool) (P0 P1 P2 : Finset (Fin d))
    (p0 p1 p2 : Finset (Fin 2)) (j1 j2 : Fin k) (v : ℕ) (n0 : p0 ≠ {0}) (n1 : p1 ≠ {0})
    (n2 : p2 ≠ {0}) (hj : j1 ≠ j2) (hE : mk1 τ P1 p1 ≠ mk1 τ P2 p2)
    (hlt : if sc then mk1 τ P0 p0 < mk1 τ P1 p1 ∧ mk1 τ P0 p0 < mk1 τ P2 p2
      else mk1 τ P1 p1 < mk1 τ P0 p0 ∧ mk1 τ P2 p2 < mk1 τ P0 p0)
    (t1 : alph (rowOf p0) j1.val P0 = alph (rowOf p1) j1.val P1)
    (t2 : alph (rowOf p0) j2.val P0 = alph (rowOf p2) j2.val P2)
    (hC : if sc then ∀ j : Fin k, alph (rowOf p0) j.val P0 ≤ v
      else ∀ j : Fin k, v ≤ alph (rowOf p0) j.val P0)
    (hE1 : if (!sc) then ∀ j : Fin k, alph (rowOf p1) j.val P1 ≤ v
      else ∀ j : Fin k, v ≤ alph (rowOf p1) j.val P1)
    (hE2 : if (!sc) then ∀ j : Fin k, alph (rowOf p2) j.val P2 ≤ v
      else ∀ j : Fin k, v ≤ alph (rowOf p2) j.val P2)
    (lC : ∀ j : Fin k, alph (rowOf p0) j.val P0 = v ↔ j = j1 ∨ j = j2)
    (l1 : ∀ j : Fin k, alph (rowOf p1) j.val P1 = v ↔ j = j1)
    (l2 : ∀ j : Fin k, alph (rowOf p2) j.val P2 = v ↔ j = j2) : Gadget (Hh d k (s + 1)) :=
  have hl : 0 < lam d k s := by unfold lam; omega
  have eq_iff : ∀ a, lam d k s * a + wt τ = lam d k s * v + wt τ ↔ a = v := fun a =>
    ⟨fun h => Nat.eq_of_mul_eq_mul_left hl (by omega), fun h => by rw [h]⟩
  have le : ∀ a b, a ≤ b → lam d k s * a + wt τ ≤ lam d k s * b + wt τ := fun a b h =>
    Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
  tripleGadget (h := Hh d k (s + 1)) sc (mk1 τ P0 p0) (mk1 τ P1 p1) (mk1 τ P2 p2) j1 j2
    (lam d k s * v + wt τ) hj hE hlt
    (by rw [Hh_mk1 _ _ _ n0, Hh_mk1 _ _ _ n1, t1])
    (by rw [Hh_mk1 _ _ _ n0, Hh_mk1 _ _ _ n2, t2])
    (by
      cases sc
      · exact fun j => by rw [Hh_mk1 _ _ _ n0]; exact le _ _ (hC j)
      · exact fun j => by rw [Hh_mk1 _ _ _ n0]; exact le _ _ (hC j))
    (by
      cases sc
      · exact fun j => by rw [Hh_mk1 _ _ _ n1]; exact le _ _ (hE1 j)
      · exact fun j => by rw [Hh_mk1 _ _ _ n1]; exact le _ _ (hE1 j))
    (by
      cases sc
      · exact fun j => by rw [Hh_mk1 _ _ _ n2]; exact le _ _ (hE2 j)
      · exact fun j => by rw [Hh_mk1 _ _ _ n2]; exact le _ _ (hE2 j))
    (fun j => by rw [Hh_mk1 _ _ _ n0, eq_iff, lC])
    (fun j => by rw [Hh_mk1 _ _ _ n1, eq_iff, l1])
    (fun j => by rw [Hh_mk1 _ _ _ n2, eq_iff, l2])

lemma link_data (Q : links d) :
    pred Q.1 ⊂ Q.1 ∧ col (pred Q.1) < 2 ∧ col Q.1 < 2 ∧ col Q.1 ≠ col (pred Q.1) ∧
      bb Q.1 = aa (pred Q.1) ∧ uu (col (pred Q.1)) (pred Q.1) = uu (col (pred Q.1)) Q.1 := by
  have hQ : 0 < free Q.1 := (mem_filter.1 Q.2).2
  obtain ⟨x, hx, -, he⟩ := pred_spec hQ
  refine ⟨he ▸ erase_ssubset hx, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), ?_,
    by rw [bb, ite_eq_left hQ], uu_pred hQ⟩
  have h1 := free_pred hQ
  have h2 := free_nonneg (pred Q.1)
  unfold col
  omega

/-- The triple with left centre `L(A(P))` and leaves `R(A(Q))`, `R(C(P))`. -/
noncomputable def gadA (hk : 3 ≤ k) {s : ℕ} (τ : Tail s) (Q : links d) :
    Gadget (Hh d k (s + 1)) := by
  obtain ⟨hPQ, hc, hcQ, hne, hbQ, htie⟩ := link_data Q
  set P := pred Q.1 with hP
  have b1 := bb_lt_aa P
  have b2 := bb_lt_aa Q.1
  have b3 := bb_pos P
  have aPQ := aa_strictMono hPQ
  have haP := aa_le_amax P
  have haQ := aa_le_amax Q.1
  have uP : ∀ i, uu i P = if i = col P then aa P else bb P := fun i => rfl
  have uQ : ∀ i, uu i Q.1 = if i = col Q.1 then aa Q.1 else bb Q.1 := fun i => rfl
  have r0 : rowOf ∅ = 0 := rfl
  have r1 : rowOf {1} = 1 := by unfold rowOf; decide
  refine outerTriple τ true P Q.1 P ∅ ∅ {1} ⟨col P, by omega⟩ ⟨2, by omega⟩ (2 * aa P)
    (by decide) (by decide) (by decide) (fun h => by simp at h; omega)
    (fun h => ?_) ⟨mk1_lt τ hPQ.subset (Finset.Subset.refl _) (Or.inl hPQ.ne),
      mk1_lt τ (Finset.Subset.refl _) (empty_subset _) (Or.inr (by decide))⟩ ?_ ?_
    (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · have := congrArg (fun m : Mk d (s + 1) => m.2 0) h
    simp [mk1] at this
  · simp only [r0, alph, ↓reduceIte, show col P ≠ 2 by omega, hc, htie]
  · simp only [r0, r1, alph, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero]
  all_goals
    have hj := j.isLt
    have hu := uu_le_aa j.val P
    have huQ := bb_le_uu j.val Q.1
    have huQ' := uu_le_aa j.val Q.1
    simp only [r0, r1, alph, ↓reduceIte, one_ne_zero, Fin.ext_iff]
  all_goals
    split_ifs
  all_goals
    (try rw [uP]); (try rw [uQ]); (try split_ifs) <;> omega

/-- The triple with right centre `R(B(Q))` and leaves `L(B(P))`, `L(C(Q))`. -/
noncomputable def gadB (hk : 3 ≤ k) {s : ℕ} (τ : Tail s) (Q : links d) :
    Gadget (Hh d k (s + 1)) := by
  obtain ⟨hPQ, hc, hcQ, hne, hbQ, htie⟩ := link_data Q
  set P := pred Q.1 with hP
  have b1 := bb_lt_aa P
  have b2 := bb_lt_aa Q.1
  have b3 := bb_pos P
  have aPQ := aa_strictMono hPQ
  have haP := aa_le_amax P
  have haQ := aa_le_amax Q.1
  have uP : ∀ i, uu i P = if i = col P then aa P else bb P := fun i => rfl
  have uQ : ∀ i, uu i Q.1 = if i = col Q.1 then aa Q.1 else bb Q.1 := fun i => rfl
  have r2 : rowOf univ = 2 := by unfold rowOf; decide
  have r1 : rowOf {1} = 1 := by unfold rowOf; decide
  have t1 : alph 2 (col P + 1) Q.1 = alph 2 (col P + 1) P := by
    have hcp : col P = 0 ∨ col P = 1 := by omega
    rcases hcp with h | h <;> rw [h] at htie ⊢ <;>
      simp only [alph, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, one_ne_zero, zero_add,
        Nat.reduceAdd, htie]
  refine outerTriple τ false Q.1 P Q.1 univ univ {1} ⟨col P + 1, by omega⟩ ⟨0, by omega⟩
    (2 * amax d + 2 * aa P)
    (by decide) (by decide) (by decide) (fun h => by simp at h)
    (fun h => ?_) ⟨mk1_lt τ hPQ.subset (Finset.Subset.refl _) (Or.inl hPQ.ne),
      mk1_lt τ (Finset.Subset.refl _) (subset_univ _) (Or.inr (by decide))⟩ ?_ ?_
    (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · have := congrArg (fun m : Mk d (s + 1) => m.2 0) h
    simp [mk1] at this
    exact absurd this (by decide)
  · simpa only [r2] using t1
  · simp only [r2, r1, alph, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  all_goals
    have hj := j.isLt
    have hu := uu_le_aa 0 P
    have hu' := uu_le_aa 1 P
    have huQ := bb_le_uu 0 Q.1
    have huQ' := bb_le_uu 1 Q.1
    have hcp : col P = 0 ∧ uu 0 P = aa P ∧ uu 1 P = bb P ∧ uu 0 Q.1 = aa P ∧
          uu 1 Q.1 = aa Q.1 ∨
        col P = 1 ∧ uu 0 P = bb P ∧ uu 1 P = aa P ∧ uu 1 Q.1 = aa P ∧ uu 0 Q.1 = aa Q.1 := by
      have h01 : col P = 0 ∨ col P = 1 := by omega
      rcases h01 with h | h
      · have hq : col Q.1 = 1 := by omega
        refine Or.inl ⟨h, by rw [uP, h]; rfl, by rw [uP, h]; rfl, ?_, by rw [uQ, hq]; rfl⟩
        rw [h] at htie
        rw [← htie, uP, h]
        rfl
      · have hq : col Q.1 = 0 := by omega
        refine Or.inr ⟨h, by rw [uP, h]; rfl, by rw [uP, h]; rfl, ?_, by rw [uQ, hq]; rfl⟩
        rw [h] at htie
        rw [← htie, uP, h]
        rfl
    simp only [r2, r1, alph, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Fin.ext_iff]
  all_goals
    split_ifs
  all_goals
    omega

/-- The groups: two triples per link and tail, and the groups of the copy. -/
def Grp (d : ℕ) : ℕ → Type
  | 0 => Empty
  | s + 1 => (Tail s × links d × Bool) ⊕ Grp d s

instance grpFintype (d : ℕ) : ∀ s, Fintype (Grp d s)
  | 0 => inferInstanceAs (Fintype Empty)
  | s + 1 =>
    letI := grpFintype d s
    inferInstanceAs (Fintype ((Tail s × links d × Bool) ⊕ Grp d s))

instance grpDecEq (d : ℕ) : ∀ s, DecidableEq (Grp d s)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | s + 1 =>
    letI := grpDecEq d s
    inferInstanceAs (DecidableEq ((Tail s × links d × Bool) ⊕ Grp d s))

/-- The embedding of the previous markers as first pair `10`. -/
def emb (d s : ℕ) : Mk d s ↪o Mk d (s + 1) :=
  OrderEmbedding.ofMapLEIff (fun x => mk1 x.2 x.1 {0}) fun x y => by
    constructor
    · intro h
      refine ⟨h.1, fun i => ?_⟩
      simpa [mk1] using h.2 i.succ
    · intro h
      refine ⟨h.1, fun i => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [mk1]
      · simpa [mk1] using h.2 i

lemma Hh_emb {s : ℕ} (j : Fin k) (x : Mk d s) :
    Hh d k (s + 1) j (emb d s x) = off d k s + Hh d k s j x := by
  have h : (emb d s x).2 0 = {0} := rfl
  rw [Hh_copy h]
  congr 2

noncomputable def grpGadget (d : ℕ) (hk : 3 ≤ k) : ∀ s, Grp d s → Gadget (Hh d k s)
  | 0, a => Empty.elim a
  | _ + 1, Sum.inl x => if x.2.2 then gadB hk x.1 x.2.1 else gadA hk x.1 x.2.1
  | s + 1, Sum.inr a =>
    liftGadget (emb d s) (Hh d k (s + 1)) (off d k s) Hh_emb (grpGadget d hk s a)

lemma grpGadget_opts (hk : 3 ≤ k) (s : ℕ) (a : Grp d s) : (grpGadget d hk s a).opts = 3 := by
  induction s with
  | zero => exact Empty.elim a
  | succ s ih =>
    rcases a with x | a
    · rw [grpGadget]
      split_ifs <;> rfl
    · exact ih a

lemma gadA_pos (hk : 3 ≤ k) {s : ℕ} (τ : Tail s) (Q : links d) :
    (gadA hk τ Q).pos = {(true, mk1 τ (pred Q.1) ∅), (false, mk1 τ Q.1 ∅),
      (false, mk1 τ (pred Q.1) {1})} := rfl

lemma gadB_pos (hk : 3 ≤ k) {s : ℕ} (τ : Tail s) (Q : links d) :
    (gadB hk τ Q).pos = {(false, mk1 τ Q.1 univ), (true, mk1 τ (pred Q.1) univ),
      (true, mk1 τ Q.1 {1})} := rfl

lemma grp_disjoint (hk : 3 ≤ k) (s : ℕ) (a b : Grp d s) (hab : a ≠ b) :
    Disjoint (grpGadget d hk s a).pos (grpGadget d hk s b).pos := by
  induction s with
  | zero => exact Empty.elim a
  | succ s ih =>
    have pinj : ∀ Q Q' : links d, pred Q.1 = pred Q'.1 → Q = Q' := fun Q Q' h =>
      Subtype.ext (pred_inj (mem_filter.1 Q.2).2 (mem_filter.1 Q'.2).2 h)
    have outer : ∀ (x : Tail s × links d × Bool), ∀ p ∈ (grpGadget d hk (s + 1) (Sum.inl x)).pos,
        p.2.2 0 ≠ {0} := by
      rintro ⟨τ, Q, b⟩ p hp
      rw [grpGadget] at hp
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, gadA_pos, gadB_pos, mem_insert,
        mem_singleton] at hp <;> rcases hp with rfl | rfl | rfl <;>
        simp only [mk1, Fin.cons_zero] <;> decide
    have inner : ∀ (x : Grp d s), ∀ p ∈ (grpGadget d hk (s + 1) (Sum.inr x)).pos,
        p.2.2 0 = {0} := by
      intro x p hp
      obtain ⟨q, _, rfl⟩ := mem_image.1 hp
      rfl
    rcases a with x | a <;> rcases b with y | b
    · obtain ⟨τ, Q, c⟩ := x
      obtain ⟨τ', Q', c'⟩ := y
      refine disjoint_left.2 fun p hp hp' => hab ?_
      have e1 : (∅ : Finset (Fin 2)) ≠ univ := by decide
      have e2 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
      have e3 : ({1} : Finset (Fin 2)) ≠ univ := by decide
      suffices τ = τ' ∧ Q = Q' ∧ c = c' by
        obtain ⟨rfl, rfl, rfl⟩ := this
        rfl
      rw [grpGadget] at hp hp'
      cases c <;> cases c' <;> simp only [Bool.false_eq_true, ↓reduceIte, gadA_pos, gadB_pos,
        mem_insert, mem_singleton] at hp hp' <;> rcases hp with rfl | rfl | rfl <;>
        rcases hp' with h | h | h <;>
        simp only [mk1, Prod.mk.injEq, Fin.cons_inj, Bool.true_eq_false, Bool.false_eq_true,
          false_and, true_and, e1, e1.symm, e2, e2.symm, e3, e3.symm, and_false] at h
      all_goals first
        | exact ⟨h.2, pinj _ _ h.1, rfl⟩
        | exact ⟨h.2, Subtype.ext h.1, rfl⟩
    · refine disjoint_left.2 fun p hp hp' => ?_
      exact outer x p hp (inner b p hp')
    · refine disjoint_left.2 fun p hp hp' => ?_
      exact outer y p hp' (inner a p hp)
    · have h := ih a b fun h => hab (h ▸ rfl)
      refine disjoint_left.2 fun p hp hp' => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      obtain ⟨q', hq', e⟩ := mem_image.1 hp'
      rw [Prod.mk.injEq] at e
      have : q' = q := Prod.ext e.1 ((emb d s).injective e.2)
      exact disjoint_left.1 h hq (this ▸ hq')

lemma card_grp (d s : ℕ) : 3 * Fintype.card (Grp d s) = 2 * (links d).card * (4 ^ s - 1) := by
  induction s with
  | zero =>
    have : IsEmpty (Grp d 0) := inferInstanceAs (IsEmpty Empty)
    simp
  | succ s ih =>
    have h1 : Fintype.card (Grp d (s + 1))
        = 4 ^ s * ((links d).card * 2) + Fintype.card (Grp d s) := by
      have h0 : Fintype.card (Grp d (s + 1))
          = Fintype.card ((Tail s × links d × Bool) ⊕ Grp d s) :=
        Fintype.card_congr (Equiv.refl _)
      rw [h0, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_finset, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
        Fintype.card_bool]
      norm_num
    have h2 : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨t, ht⟩ : ∃ t, 4 ^ s = t + 1 := ⟨4 ^ s - 1, by omega⟩
    have h3 : 4 ^ (s + 1) - 1 = 4 * t + 3 := by rw [pow_succ, ht]; omega
    rw [ht, Nat.add_sub_cancel] at ih
    rw [h1, h3, ht, Nat.mul_add, ih]
    ring

/-- The pairs of coordinates as subsets. -/
def tailIso (s : ℕ) : Tail s ≃o Finset (Fin s × Fin 2) where
  toFun τ := univ.filter fun x => x.2 ∈ τ x.1
  invFun S i := univ.filter fun b => (i, b) ∈ S
  left_inv τ := by funext i; ext b; simp
  right_inv S := by ext ⟨i, b⟩; simp
  map_rel_iff' := by
    intro σ τ
    constructor
    · intro h i b hb
      have := h (show (i, b) ∈ _ by simpa using hb)
      simpa using this
    · intro h x hx
      simp only [Equiv.coe_fn_mk, mem_filter, mem_univ, true_and] at hx ⊢
      exact h x.1 hx

/-- The marker cube on `q = d + 2 s` coordinates. -/
def mkIso (d s : ℕ) : Mk d s ≃o Finset (Fin d ⊕ Fin s × Fin 2) where
  toFun x := Finset.sumEquiv.symm (x.1, tailIso s x.2)
  invFun S := ((Finset.sumEquiv S).1, (tailIso s).symm (Finset.sumEquiv S).2)
  left_inv x := by simp
  right_inv S := by simp [Finset.toLeft_disjSum_toRight]
  map_rel_iff' := by
    intro x y
    change Finset.sumEquiv.symm (x.1, tailIso s x.2) ≤ Finset.sumEquiv.symm (y.1, tailIso s y.2)
      ↔ x ≤ y
    rw [OrderIso.le_iff_le, Prod.mk_le_mk, OrderIso.le_iff_le, Prod.le_def]

end Recursion

/-- The bound obtained from the chains on `d` coordinates and `s` further pairs. -/
theorem lower_three_dim {k : ℕ} (hk : 3 ≤ k) (d s : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (Real.logb 2 3 / 3 * (1 - (1 / 4) ^ s) * (1 - W d / 2 ^ d) - ε) * W n
        ≤ Real.logb 2 (M k n) := by
  have h := lemma_four (k := k) (by omega) (mkIso d s) (h := Hh d k s) (Hh_mono s)
    (Hh_matching s) (grpGadget d hk s) (grp_disjoint hk s) ε hε
  have hsum : (∑ a : Grp d s, Real.logb 2 (grpGadget d hk s a).opts)
        / 2 ^ (Fintype.card (Fin d ⊕ Fin s × Fin 2) + 1)
      = Real.logb 2 3 / 3 * (1 - (1 / 4) ^ s) * (1 - W d / 2 ^ d) := by
    simp only [grpGadget_opts, Nat.cast_ofNat, sum_const, card_univ, nsmul_eq_mul]
    have h1 := card_links_add d
    rw [card_bottoms] at h1
    have h2 := congrArg (Nat.cast : ℕ → ℝ) h1
    push_cast at h2
    have h3 := congrArg (Nat.cast : ℕ → ℝ) (card_grp d s)
    push_cast [Nat.cast_sub (Nat.one_le_pow s 4 (by norm_num))] at h3
    have h4 : (Fintype.card (Grp d s) : ℝ) = 2 * (links d).card * (4 ^ s - 1) / 3 := by
      rw [← h3]; ring
    have h5 : Fintype.card (Fin d ⊕ Fin s × Fin 2) = d + 2 * s := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, mul_comm]
    have h6 : (2 : ℝ) ^ (d + 2 * s + 1) = 2 ^ d * 4 ^ s * 2 := by
      rw [pow_succ, pow_add, pow_mul]; norm_num
    have h7 : ((links d).card : ℝ) = 2 ^ d - W d := by linarith
    rw [h4, h5, h6, h7, div_pow, one_pow]
    field_simp
  rw [hsum] at h
  exact h

/-- **Theorem 1(ii)**, quantitative form. -/
theorem lower_three {k : ℕ} (hk : 3 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Real.logb 2 3 / 3 - ε) * W n ≤ Real.logb 2 (M k n) := by
  set c := Real.logb 2 3 / 3 with hc
  have hc0 : 0 < c := by
    have := Real.logb_pos (b := 2) (x := 3) (by norm_num) (by norm_num)
    positivity
  set δ := ε / (4 * c) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨d, hd⟩ := (W_div_two_pow_tendsto.eventually (eventually_le_nhds hδ0)).exists
  obtain ⟨s, hs⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).eventually (eventually_le_nhds hδ0)).exists
  filter_upwards [lower_three_dim hk d s (ε / 2) (by positivity)] with n hn
  rw [← hc] at hn
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hn
  have h1 : (W d : ℝ) / 2 ^ d ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := Nat.choose_le_two_pow d (d / 2)
    exact_mod_cast this
  have h2 : (1 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : 1 - 2 * δ ≤ (1 - (1 / 4) ^ s) * (1 - W d / 2 ^ d) := by
    have h4 : (0 : ℝ) ≤ (W d : ℝ) / 2 ^ d := by positivity
    have h5 : (0 : ℝ) ≤ (1 / 4) ^ s := by positivity
    have := mul_nonneg h5 h4
    linarith [show (1 - (1 / 4 : ℝ) ^ s) * (1 - W d / 2 ^ d)
      = 1 - (1 / 4) ^ s - W d / 2 ^ d + (1 / 4) ^ s * (W d / 2 ^ d) by ring]
  have h6 := mul_le_mul_of_nonneg_left h3 hc0.le
  have h7 : c * (2 * δ) = ε / 2 := by rw [hδ]; field_simp; ring
  linarith [show c * (1 - 2 * δ) = c - c * (2 * δ) by ring,
    show c * ((1 - (1 / 4) ^ s) * (1 - W d / 2 ^ d))
      = c * (1 - (1 / 4) ^ s) * (1 - W d / 2 ^ d) by ring]

lemma M_le_Dset {k n : ℕ} : M k n ≤ (Dset n).card := by
  classical
  unfold M unionCount
  refine card_le_card fun U hU => mem_Dset.2 ?_
  obtain ⟨S, hS, hm, rfl⟩ := (mem_filter.1 hU).2.1
  intro a b hab ha
  obtain ⟨F, hF, haF⟩ := mem_sup.1 ha
  have : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact (hm F hF).1 a haF a haF (by rw [Subsingleton.elim a ∅]; exact disjoint_empty_left _)
  exact mem_sup.2 ⟨F, hF, ((isMaxInt_iff_isDual F).1 (hm F hF)).1 hab haF⟩

/-- `(log₂ 3)/3 > 1/2`, because `9 > 8`. -/
theorem half_lt_logb_three : (1 / 2 : ℝ) < Real.logb 2 3 / 3 := by
  have h : (3 : ℝ) / 2 < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    have h1 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  linarith

/-- **Theorem 1(ii)**: for each fixed `k ≥ 3`,
`liminf log₂ M_k(n) / W_n ≥ (log₂ 3)/3 > 1/2`. -/
theorem theorem_one_three {k : ℕ} (hk : 3 ≤ k) :
    Real.logb 2 3 / 3 ≤ liminf (fun n : ℕ => Real.logb 2 (M k n) / W n) atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => Real.logb 2 (M k n) / W n) := by
    refine tendsto_logb_Dset.isBoundedUnder_le.mono_le (Eventually.of_forall fun n => ?_)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos (M k n) with h | h
    · rw [h, Nat.cast_zero, Real.logb_zero]
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast card_pos.2 (Dset_nonempty n))
    · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h)
        (by exact_mod_cast M_le_Dset)
  refine le_of_forall_sub_le fun ε hε => le_liminf_of_le hbdd.isCoboundedUnder_ge ?_
  filter_upwards [lower_three hk ε hε] with n hn
  have hW : (0 : ℝ) < W n := by exact_mod_cast W_pos n
  exact (le_div_iff₀ hW).2 hn

/-! ## Section 7: exact counts by size -/

section Exact

open Polynomial

variable {n k : ℕ}

/-- The indicator `s(U)`: exactly one side of each complementary pair belongs to `U`. -/
def sInd (U : Finset (Finset (Fin n))) : ℤ := if ∀ X, Xᶜ ∈ U ↔ X ∉ U then 1 else 0

/-- `(Za)(U) = ∑_{V ⊆ U} a(V)` over increasing families `V`. -/
noncomputable def Zdown (a : Finset (Finset (Fin n)) → ℤ) (U : Finset (Finset (Fin n))) : ℤ :=
  ∑ V ∈ (Dset n).filter (· ⊆ U), a V

/-- `(Z* a)(U) = ∑_{V ⊇ U} a(V)` over increasing families `V`. -/
noncomputable def Zup (a : Finset (Finset (Fin n)) → ℤ) (U : Finset (Finset (Fin n))) : ℤ :=
  ∑ V ∈ (Dset n).filter (U ⊆ ·), a V

/-- `F(U) = binom((Zs)(U), k)`. -/
noncomputable def Farr (k : ℕ) (U : Finset (Finset (Fin n))) : ℤ :=
  ((Zdown sInd U).toNat.choose k : ℕ)

open Classical in
/-- The maximal intersecting families on `[n]`. -/
noncomputable def maxInts (n : ℕ) : Finset (Finset (Finset (Fin n))) := univ.filter IsMaxInt

/-- Selections of `k` different maximal intersecting families. -/
noncomputable def selections (n k : ℕ) : Finset (Finset (Finset (Finset (Fin n)))) :=
  (maxInts n).powersetCard k

/-- The number of selections with union exactly `U`. -/
noncomputable def bcount (k : ℕ) (U : Finset (Finset (Fin n))) : ℤ :=
  (((selections n k).filter fun S => S.sup id = U).card : ℕ)

lemma mem_maxInts {F : Finset (Finset (Fin n))} : F ∈ maxInts n ↔ IsMaxInt F := by
  classical
  simp [maxInts]

lemma mem_selections {S : Finset (Finset (Finset (Fin n)))} :
    S ∈ selections n k ↔ (∀ F ∈ S, IsMaxInt F) ∧ S.card = k := by
  rw [selections, mem_powersetCard]
  exact and_congr_left' ⟨fun h F hF => mem_maxInts.1 (h hF), fun h F hF => mem_maxInts.2 (h F hF)⟩

lemma mem_Dset_of_isMaxInt [NeZero n] {F : Finset (Finset (Fin n))} (h : IsMaxInt F) :
    F ∈ Dset n :=
  mem_Dset.2 ((isMaxInt_iff_isDual F).1 h).1

lemma sup_mem_Dset [NeZero n] {S : Finset (Finset (Finset (Fin n)))} (h : S ∈ selections n k) :
    S.sup id ∈ Dset n := by
  refine mem_Dset.2 fun a b hab ha => ?_
  obtain ⟨F, hF, haF⟩ := mem_sup.1 ha
  exact mem_sup.2 ⟨F, hF, (mem_Dset.1 (mem_Dset_of_isMaxInt ((mem_selections.1 h).1 F hF))) hab haF⟩

/-- `(Zs)(U)` counts the maximal intersecting families contained in `U`. -/
lemma Zdown_sInd [NeZero n] (U : Finset (Finset (Fin n))) :
    Zdown sInd U = (((maxInts n).filter (· ⊆ U)).card : ℕ) := by
  unfold Zdown sInd
  rw [sum_boole, filter_filter]
  congr 2
  ext V
  simp only [mem_filter, mem_maxInts, isMaxInt_iff_isDual, IsDual, mem_Dset]
  tauto

lemma Farr_eq [NeZero n] (U : Finset (Finset (Fin n))) :
    Farr k U = (((selections n k).filter fun S => S.sup id ⊆ U).card : ℕ) := by
  unfold Farr
  rw [Zdown_sInd, Int.toNat_natCast, ← card_powersetCard]
  congr 2
  ext S
  simp only [mem_powersetCard, mem_filter, mem_selections]
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨⟨fun F hF => mem_maxInts.1 (mem_filter.1 (h hF)).1, hc⟩,
      Finset.sup_le fun F hF => (mem_filter.1 (h hF)).2⟩
  · rintro ⟨⟨h, hc⟩, hs⟩
    exact ⟨fun F hF => mem_filter.2 ⟨mem_maxInts.2 (h F hF), (le_sup (f := id) hF).trans hs⟩, hc⟩

lemma sum_bcount [NeZero n] (P : Finset (Finset (Fin n)) → Prop) [DecidablePred P] :
    ∑ V ∈ (Dset n).filter P, bcount k V
      = (((selections n k).filter fun S => P (S.sup id)).card : ℕ) := by
  unfold bcount
  rw [← Nat.cast_sum]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun S => S.sup id) (t := (Dset n).filter P)]
  · refine sum_congr rfl fun V hV => ?_
    rw [filter_filter]
    congr 1
    refine filter_congr fun S _ => ?_
    exact ⟨fun h => ⟨h ▸ (mem_filter.1 hV).2, h⟩, fun h => h.2⟩
  · intro S hS
    obtain ⟨hS, hP⟩ := mem_filter.1 hS
    exact mem_filter.2 ⟨sup_mem_Dset hS, hP⟩

/-- `Zb = F`. -/
theorem Zdown_bcount [NeZero n] (U : Finset (Finset (Fin n))) :
    Zdown (bcount k) U = Farr k U := by
  rw [Farr_eq]
  exact sum_bcount (· ⊆ U)

/-- `c(U) = (Z* b)(U)` counts the selections whose union contains `U`. -/
lemma Zup_bcount [NeZero n] (U : Finset (Finset (Fin n))) :
    Zup (bcount k) U = (((selections n k).filter fun S => U ⊆ S.sup id).card : ℕ) :=
  sum_bcount (U ⊆ ·)

/-- The transform `Z` is triangular with ones on the diagonal, hence injective. -/
lemma Zdown_injective {a b : Finset (Finset (Fin n)) → ℤ}
    (h : ∀ U ∈ Dset n, Zdown a U = Zdown b U) : ∀ U ∈ Dset n, a U = b U := by
  intro U
  induction U using Finset.strongInduction with
  | _ U ih =>
    intro hU
    have hmem : U ∈ (Dset n).filter (· ⊆ U) := mem_filter.2 ⟨hU, subset_rfl⟩
    have key : ∀ f : Finset (Finset (Fin n)) → ℤ,
        Zdown f U = f U + ∑ V ∈ ((Dset n).filter (· ⊆ U)).erase U, f V := fun f =>
      (add_sum_erase _ f hmem).symm
    have h1 := h U hU
    rw [key, key] at h1
    have h2 : ∑ V ∈ ((Dset n).filter (· ⊆ U)).erase U, a V
        = ∑ V ∈ ((Dset n).filter (· ⊆ U)).erase U, b V := by
      refine sum_congr rfl fun V hV => ?_
      obtain ⟨hne, hV⟩ := mem_erase.1 hV
      obtain ⟨hVD, hVU⟩ := mem_filter.1 hV
      exact ih V (hVU.ssubset_of_ne hne) hVD
    omega

lemma isKUnion_iff_bcount (U : Finset (Finset (Fin n))) : IsKUnion k U ↔ 0 < bcount k U := by
  unfold bcount
  rw [Nat.cast_pos, card_pos]
  constructor
  · rintro ⟨S, hS, hm, rfl⟩
    exact ⟨S, mem_filter.2 ⟨mem_selections.2 ⟨hm, hS⟩, rfl⟩⟩
  · rintro ⟨S, hS⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 hS
    obtain ⟨hm, hc⟩ := mem_selections.1 h1
    exact ⟨S, hc, hm, h2.symm⟩

/-- The test `b(U) = c(U) > 0` characterizes the maximal unions. -/
theorem isMaxKUnion_iff_test [NeZero n] {b : Finset (Finset (Fin n)) → ℤ}
    (hb : ∀ U ∈ Dset n, Zdown b U = Farr k U) {U : Finset (Finset (Fin n))} (hU : U ∈ Dset n) :
    IsMaxKUnion k U ↔ b U = Zup b U ∧ 0 < b U := by
  have hbc : ∀ V ∈ Dset n, b V = bcount k V :=
    Zdown_injective fun V hV => by rw [hb V hV, Zdown_bcount]
  have hZ : Zup b U = Zup (bcount k) U :=
    sum_congr rfl fun V hV => hbc V (mem_filter.1 hV).1
  rw [hbc U hU, hZ, Zup_bcount]
  unfold IsMaxKUnion
  rw [isKUnion_iff_bcount, and_comm]
  refine and_congr_left fun hpos => ?_
  have hsub : ((selections n k).filter fun S => S.sup id = U)
      ⊆ (selections n k).filter fun S => U ⊆ S.sup id := by
    intro S hS
    obtain ⟨h1, h2⟩ := mem_filter.1 hS
    exact mem_filter.2 ⟨h1, h2.ge⟩
  unfold bcount
  rw [Nat.cast_inj]
  constructor
  · intro h
    refine congrArg card (Finset.Subset.antisymm hsub fun S hS => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.1 hS
    obtain ⟨hm, hc⟩ := mem_selections.1 h1
    exact mem_filter.2 ⟨h1, h _ ⟨S, hc, hm, rfl⟩ h2⟩
  · rintro h V ⟨S, hc, hm, rfl⟩ hUV
    have heq := eq_of_subset_of_card_le hsub h.symm.le
    have : S ∈ (selections n k).filter fun S => U ⊆ S.sup id :=
      mem_filter.2 ⟨mem_selections.2 ⟨hm, hc⟩, hUV⟩
    rw [← heq] at this
    exact (mem_filter.1 this).2

/-- The polynomial (9), for a solution `b` of `Zb = F`. -/
noncomputable def sizePoly (b : Finset (Finset (Fin n)) → ℤ) : ℕ[X] :=
  ∑ U ∈ (Dset n).filter fun U => b U = Zup b U ∧ 0 < b U, X ^ U.card

open Classical in
/-- The maximal unions. -/
noncomputable def maxUnions (n k : ℕ) : Finset (Finset (Finset (Fin n))) :=
  univ.filter (IsMaxKUnion k)

lemma mem_maxUnions {U : Finset (Finset (Fin n))} : U ∈ maxUnions n k ↔ IsMaxKUnion k U := by
  classical
  simp [maxUnions]

lemma card_maxUnions : (maxUnions n k).card = M k n := by
  unfold maxUnions M unionCount
  congr 1

lemma mem_Dset_of_isKUnion [NeZero n] {U : Finset (Finset (Fin n))} (h : IsKUnion k U) :
    U ∈ Dset n := by
  obtain ⟨S, hS, hm, rfl⟩ := h
  exact sup_mem_Dset (mem_selections.2 ⟨hm, hS⟩)

lemma sizePoly_eq [NeZero n] {b : Finset (Finset (Fin n)) → ℤ}
    (hb : ∀ U ∈ Dset n, Zdown b U = Farr k U) :
    sizePoly b = ∑ U ∈ maxUnions n k, X ^ U.card := by
  unfold sizePoly
  congr 1
  ext U
  rw [mem_filter, mem_maxUnions]
  constructor
  · rintro ⟨hU, h⟩
    exact (isMaxKUnion_iff_test hb hU).2 h
  · intro h
    have hU := mem_Dset_of_isKUnion h.1
    exact ⟨hU, (isMaxKUnion_iff_test hb hU).1 h⟩

/-- **Theorem 6**: the coefficient of `x^r` is the number of maximal unions of size `r`, for
every solution `b` of `Zb = F` (for instance `bcount k`). -/
theorem theorem_six [NeZero n] {b : Finset (Finset (Fin n)) → ℤ}
    (hb : ∀ U ∈ Dset n, Zdown b U = Farr k U) (r : ℕ) :
    (sizePoly b).coeff r = ((maxUnions n k).filter fun U => U.card = r).card := by
  rw [sizePoly_eq hb, finsetSum_coeff, card_filter]
  refine sum_congr rfl fun U _ => ?_
  rw [coeff_X_pow]
  simp [eq_comm]

/-- **Theorem 6**: `M_k(n) = P_{n,k}(1)`. -/
theorem theorem_six_eval [NeZero n] {b : Finset (Finset (Fin n)) → ℤ}
    (hb : ∀ U ∈ Dset n, Zdown b U = Farr k U) : (sizePoly b).eval 1 = M k n := by
  rw [sizePoly_eq hb, eval_finsetSum, ← card_maxUnions]
  simp

/-- **Theorem 6**: the least occurring degree of a nonzero polynomial is the smallest size of a
maximal union, and its coefficient counts the minimizers. -/
theorem theorem_six_minimum [NeZero n] {b : Finset (Finset (Fin n)) → ℤ}
    (hb : ∀ U ∈ Dset n, Zdown b U = Farr k U) (h0 : sizePoly b ≠ 0) :
    IsLeast {r | ∃ U : Finset (Finset (Fin n)), IsMaxKUnion k U ∧ U.card = r}
        (sizePoly b).natTrailingDegree ∧
      (sizePoly b).coeff (sizePoly b).natTrailingDegree
        = ((maxUnions n k).filter fun U => U.card = (sizePoly b).natTrailingDegree).card := by
  refine ⟨⟨?_, ?_⟩, theorem_six hb _⟩
  · have h1 : (sizePoly b).coeff (sizePoly b).natTrailingDegree ≠ 0 :=
      mt trailingCoeff_eq_zero.1 h0
    rw [theorem_six hb, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty] at h1
    obtain ⟨U, hU⟩ := h1
    obtain ⟨h2, h3⟩ := mem_filter.1 hU
    exact ⟨U, mem_maxUnions.1 h2, h3⟩
  · rintro r ⟨U, hU, rfl⟩
    refine natTrailingDegree_le_of_ne_zero ?_
    rw [theorem_six hb, Ne, card_eq_zero]
    exact ne_empty_of_mem (mem_filter.2 ⟨mem_maxUnions.2 hU, rfl⟩)

/-! ### One size accounts for the logarithm -/

lemma empty_not_mem_of_isKUnion {U : Finset (Finset (Fin n))} (h : IsKUnion k U) : ∅ ∉ U := by
  obtain ⟨S, -, hm, rfl⟩ := h
  intro he
  obtain ⟨F, hF, h0⟩ := mem_sup.1 he
  exact (hm F hF).1 ∅ h0 ∅ h0 (disjoint_empty_left _)

lemma card_lt_of_isKUnion {U : Finset (Finset (Fin n))} (h : IsKUnion k U) : U.card < 2 ^ n := by
  have h1 : U ⊆ univ.erase ∅ := fun X hX =>
    mem_erase.2 ⟨fun he => empty_not_mem_of_isKUnion h (he ▸ hX), mem_univ _⟩
  have h2 := card_le_card h1
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin] at h2
  have := Nat.one_le_two_pow (n := n)
  omega

/-- `C_{n,k}`, the largest number of maximal unions of one size. -/
noncomputable def Cmax (n k : ℕ) : ℕ :=
  (range (2 ^ n)).sup fun r => ((maxUnions n k).filter fun U => U.card = r).card

/-- `C_{n,k}` is the largest coefficient of the polynomial (9). -/
lemma coeff_le_Cmax [NeZero n] {b : Finset (Finset (Fin n)) → ℤ}
    (hb : ∀ U ∈ Dset n, Zdown b U = Farr k U) (r : ℕ) : (sizePoly b).coeff r ≤ Cmax n k := by
  rw [theorem_six hb]
  by_cases hr : r < 2 ^ n
  · exact le_sup (f := fun r => ((maxUnions n k).filter fun U => U.card = r).card)
      (mem_range.2 hr)
  · rw [filter_false_of_mem fun U hU (h : U.card = r) =>
      hr (lt_of_eq_of_lt h.symm (card_lt_of_isKUnion (mem_maxUnions.1 hU).1))]
    simp

lemma exists_coeff_eq_Cmax [NeZero n] {b : Finset (Finset (Fin n)) → ℤ}
    (hb : ∀ U ∈ Dset n, Zdown b U = Farr k U) : ∃ r, (sizePoly b).coeff r = Cmax n k := by
  obtain ⟨r, -, h⟩ := exists_mem_eq_sup (range (2 ^ n))
    (nonempty_range_iff.2 (Nat.two_pow_pos n).ne')
    fun r => ((maxUnions n k).filter fun U => U.card = r).card
  exact ⟨r, (theorem_six hb r).trans h.symm⟩

lemma Cmax_le : Cmax n k ≤ M k n :=
  Finset.sup_le fun _ _ => (card_filter_le _ _).trans card_maxUnions.le

lemma M_le_two_pow_mul_Cmax : M k n ≤ 2 ^ n * Cmax n k := by
  rw [← card_maxUnions]
  have h := card_le_mul_card_image_of_maps_to (s := maxUnions n k) (t := range (2 ^ n))
    (f := card) (fun U hU => mem_range.2 (card_lt_of_isKUnion (mem_maxUnions.1 hU).1)) (Cmax n k)
    fun r hr => le_sup (f := fun r => ((maxUnions n k).filter fun U => U.card = r).card) hr
  rwa [card_range, mul_comm] at h

lemma abs_logb_Cmax_sub (h : 0 < M k n) :
    |Real.logb 2 (Cmax n k) - Real.logb 2 (M k n)| ≤ n := by
  have h1 := M_le_two_pow_mul_Cmax (k := k) (n := n)
  have hC : 0 < Cmax n k := by
    by_contra h0
    rw [Nat.le_zero.1 (not_lt.1 h0), mul_zero] at h1
    omega
  have hC' : (0 : ℝ) < Cmax n k := by exact_mod_cast hC
  have hM' : (0 : ℝ) < M k n := by exact_mod_cast h
  have h2 : Real.logb 2 (Cmax n k) ≤ Real.logb 2 (M k n) :=
    Real.logb_le_logb_of_le (by norm_num) hC' (by exact_mod_cast Cmax_le)
  have h3 : Real.logb 2 (M k n) ≤ n + Real.logb 2 (Cmax n k) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hM'
      (show (M k n : ℝ) ≤ 2 ^ n * Cmax n k by exact_mod_cast h1)
    rwa [Real.logb_mul (by positivity) hC'.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at this
  rw [abs_le]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  constructor <;> linarith

lemma natCast_div_W_tendsto : Tendsto (fun n : ℕ => (n : ℝ) / W n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / 2 ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num)
  have h1 := h0.const_mul 2
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hW : (0 : ℝ) < W n := by exact_mod_cast W_pos n
  have h2 := two_pow_le_W hn
  have h3 : √(n : ℝ) ≤ n := by
    have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  rw [← mul_div_assoc, div_le_div_iff₀ hW (by positivity)]
  have h5 : (2 : ℝ) ^ n ≤ 2 * n * W n :=
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) hW.le)
  have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) n)
  linarith [show (n : ℝ) * (2 * n * W n) = 2 * n ^ 2 * W n by ring]

/-- The logarithm of the largest coefficient for two colours. -/
theorem tendsto_logb_Cmax_two :
    Tendsto (fun n : ℕ => Real.logb 2 (Cmax n 2) / W n) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun n : ℕ => Real.logb 2 (Cmax n 2) / W n - Real.logb 2 (M 2 n) / W n)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ natCast_div_W_tendsto
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hW : (0 : ℝ) < W n := by exact_mod_cast W_pos n
    have hM : 0 < M 2 n := unionCount_pos (by norm_num) (by simpa using hn)
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hW]
    exact div_le_div_of_nonneg_right (abs_logb_Cmax_sub hM) hW.le
  have := h.add theorem_one_two
  rw [zero_add] at this
  exact this.congr fun n => by ring

/-! ### Inclusion-exclusion -/

/-- The inclusion-minimal members of `U`. -/
def minimals (U : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  U.filter fun X => ∀ Y ∈ U, Y ⊆ X → Y = X

/-- `b(U) = ∑_{J ⊆ min U} (-1)^|J| F(U ∖ J)`. -/
theorem bcount_eq_sum_minimals [NeZero n] (U : Finset (Finset (Fin n))) :
    bcount k U = ∑ J ∈ (minimals U).powerset, (-1) ^ J.card * Farr k (U \ J) := by
  have key : ∀ S ∈ selections n k,
      ∑ J ∈ (minimals U).powerset, (-1 : ℤ) ^ J.card * (if S.sup id ⊆ U \ J then 1 else 0)
        = if S.sup id = U then 1 else 0 := by
    intro S hS
    by_cases h : S.sup id ⊆ U
    · have e : ∀ J ∈ (minimals U).powerset,
          (-1 : ℤ) ^ J.card * (if S.sup id ⊆ U \ J then 1 else 0)
            = if J ⊆ minimals U \ S.sup id then (-1) ^ J.card else 0 := by
        intro J hJ
        rw [mul_ite, mul_one, mul_zero]
        refine if_congr ?_ rfl rfl
        rw [subset_sdiff, subset_sdiff, and_iff_right h, and_iff_right (mem_powerset.1 hJ),
          disjoint_comm]
      rw [sum_congr rfl e, ← sum_filter,
        show ((minimals U).powerset.filter fun J => J ⊆ minimals U \ S.sup id)
            = (minimals U \ S.sup id).powerset by
          ext J
          rw [mem_filter, mem_powerset, mem_powerset]
          exact ⟨fun h => h.2, fun h => ⟨h.trans sdiff_subset, h⟩⟩,
        sum_powerset_neg_one_pow_card]
      refine if_congr ?_ rfl rfl
      rw [sdiff_eq_empty_iff_subset]
      constructor
      · intro hm
        refine Finset.Subset.antisymm h fun X hX => ?_
        obtain ⟨Y, hYX, hY⟩ := (U.finite_toSet.exists_le_minimal (mem_coe.2 hX))
        have hYm : Y ∈ minimals U := mem_filter.2 ⟨hY.1, fun Z hZ hZY =>
          le_antisymm hZY (hY.2 hZ hZY)⟩
        exact mem_Dset.1 (sup_mem_Dset hS) hYX (hm hYm)
      · rintro e
        rw [e]
        exact filter_subset _ _
    · rw [ite_eq_right (fun e : S.sup id = U => h (e ▸ subset_rfl))]
      refine sum_eq_zero fun J _ => ?_
      rw [ite_eq_right (fun h' : S.sup id ⊆ U \ J => h (h'.trans sdiff_subset)), mul_zero]
  have hF : ∀ V : Finset (Finset (Fin n)),
      Farr k V = ∑ S ∈ selections n k, if S.sup id ⊆ V then (1 : ℤ) else 0 := by
    intro V
    rw [Farr_eq, sum_boole]
  simp only [hF, mul_sum]
  rw [sum_comm, sum_congr rfl key, sum_boole]
  rfl

/-! ### More colours than points -/

lemma sizePoly_eq_zero [NeZero n] {b : Finset (Finset (Fin n)) → ℤ}
    (hb : ∀ U ∈ Dset n, Zdown b U = Farr k U) (h : (Zdown (n := n) sInd univ).toNat < k) :
    sizePoly b = 0 := by
  rw [sizePoly_eq hb]
  refine sum_eq_zero fun U hU => ?_
  obtain ⟨S, hS, hm, -⟩ := (mem_maxUnions.1 hU).1
  rw [Zdown_sInd, Int.toNat_natCast] at h
  have : S ⊆ (maxInts n).filter (· ⊆ univ) := fun F hF =>
    mem_filter.2 ⟨mem_maxInts.2 (hm F hF), subset_univ _⟩
  have := card_le_card this
  omega

/-- For at least as many colours as points, and enough distinct classes, the only maximal union
consists of all nonempty sets. -/
lemma maxUnions_eq_singleton [NeZero n] (hn : n ≤ k)
    (h : k ≤ (Zdown (n := n) sInd univ).toNat) : maxUnions n k = {univ.erase ∅} := by
  rw [Zdown_sInd, Int.toNat_natCast, filter_true_of_mem fun _ _ => subset_univ _] at h
  have hstar : (univ : Finset (Fin n)).image star ⊆ maxInts n := by
    intro F hF
    obtain ⟨i, -, rfl⟩ := mem_image.1 hF
    exact mem_maxInts.2 (star_isMaxInt i)
  have hcard : ((univ : Finset (Fin n)).image star).card = n := by
    rw [card_image_of_injective _ star_injective, card_univ, Fintype.card_fin]
  obtain ⟨S, h1, h2, h3⟩ := exists_subsuperset_card_eq hstar (hcard.le.trans hn) h
  have hm : ∀ F ∈ S, IsMaxInt F := fun F hF => mem_maxInts.1 (h2 hF)
  have hsub : ∀ V : Finset (Finset (Fin n)), IsKUnion k V → V ⊆ univ.erase ∅ := fun V hV X hX =>
    mem_erase.2 ⟨fun he => empty_not_mem_of_isKUnion hV (he ▸ hX), mem_univ _⟩
  have hU : IsKUnion k (univ.erase (∅ : Finset (Fin n))) := by
    refine ⟨S, h3, hm, Finset.Subset.antisymm (fun X hX => ?_) (hsub _ ⟨S, h3, hm, rfl⟩)⟩
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 (mem_erase.1 hX).1
    exact mem_sup.2 ⟨star i, h1 (mem_image_of_mem _ (mem_univ _)), by simp [star, hi]⟩
  ext V
  rw [mem_maxUnions, mem_singleton]
  constructor
  · intro hV
    exact (hV.2 _ hU (hsub V hV.1)).symm
  · rintro rfl
    exact ⟨hU, fun W hW hle => Finset.Subset.antisymm (hsub W hW) hle⟩

/-- For `k ≥ n` within the supply of distinct classes, `P_{n,k}(x) = x^(2^n - 1)`. -/
theorem sizePoly_eq_X_pow [NeZero n] {b : Finset (Finset (Fin n)) → ℤ}
    (hb : ∀ U ∈ Dset n, Zdown b U = Farr k U) (hn : n ≤ k)
    (h : k ≤ (Zdown (n := n) sInd univ).toNat) : sizePoly b = X ^ (2 ^ n - 1) := by
  rw [sizePoly_eq hb, maxUnions_eq_singleton hn h, sum_singleton,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]

/-! ### The ground set with three points -/

lemma maxUnions_eq_filter_image : maxUnions n k
    = ((selections n k).image fun S => S.sup id).filter
      fun U => ∀ V ∈ (selections n k).image (fun S => S.sup id), U ⊆ V → V = U := by
  have h : ∀ U, IsKUnion k U ↔ U ∈ (selections n k).image fun S => S.sup id := by
    intro U
    rw [mem_image]
    constructor
    · rintro ⟨S, hS, hm, rfl⟩
      exact ⟨S, mem_selections.2 ⟨hm, hS⟩, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨S, (mem_selections.1 hS).2, (mem_selections.1 hS).1, rfl⟩
  ext U
  rw [mem_maxUnions, mem_filter]
  unfold IsMaxKUnion
  simp only [h]

/-- The three stars and the family of sets with at least two points. -/
def threeClasses : Finset (Finset (Finset (Fin 3))) :=
  {star 0, star 1, star 2, univ.filter fun X => 2 ≤ X.card}

lemma maxInts_three : maxInts 3 = threeClasses := by
  have h : (univ.filter fun F : Finset (Finset (Fin 3)) =>
      (∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) ∧ ∀ X, Xᶜ ∈ F ↔ X ∉ F) = threeClasses := by
    decide +kernel
  rw [← h]
  ext F
  rw [mem_maxInts, isMaxInt_iff_isDual, mem_filter, and_iff_right (mem_univ _)]
  exact and_congr_left' ⟨fun h A hA B hAB => h hAB hA, fun h A B hAB hA => h A hA B hAB⟩

lemma Zdown_sInd_univ_three : (Zdown (n := 3) sInd univ).toNat = 4 := by
  rw [Zdown_sInd, Int.toNat_natCast, filter_true_of_mem fun _ _ => subset_univ _, maxInts_three]
  decide +kernel

/-- `P_{3,1} = 4 x^4`, `P_{3,2} = 3 x^6`, `P_{3,3} = P_{3,4} = x^7` and `P_{3,k} = 0` for
`k ≥ 5`. -/
theorem sizePoly_three {b : Finset (Finset (Fin 3)) → ℤ}
    (hb : ∀ U ∈ Dset 3, Zdown b U = Farr k U) :
    (k = 1 → sizePoly b = 4 * X ^ 4) ∧ (k = 2 → sizePoly b = 3 * X ^ 6) ∧
      (k = 3 ∨ k = 4 → sizePoly b = X ^ 7) ∧ (5 ≤ k → sizePoly b = 0) := by
  have small : ∀ j r c : ℕ, k = j →
      (∀ U ∈ (((threeClasses.powersetCard j).image fun S => S.sup id).filter fun U =>
        ∀ V ∈ (threeClasses.powersetCard j).image (fun S => S.sup id), U ⊆ V → V = U),
        U.card = r) →
      (((threeClasses.powersetCard j).image fun S => S.sup id).filter fun U =>
        ∀ V ∈ (threeClasses.powersetCard j).image (fun S => S.sup id), U ⊆ V → V = U).card = c →
      sizePoly b = (c : ℕ[X]) * X ^ r := by
    rintro j r c rfl h1 h2
    rw [sizePoly_eq hb, maxUnions_eq_filter_image, selections, maxInts_three,
      sum_congr rfl fun U hU => by rw [h1 U hU], sum_const, h2, nsmul_eq_mul]
  refine ⟨fun h => small 1 4 4 h (by decide +kernel) (by decide +kernel),
    fun h => small 2 6 3 h (by decide +kernel) (by decide +kernel), fun h => ?_, fun h => ?_⟩
  · exact sizePoly_eq_X_pow hb (by omega) (by rw [Zdown_sInd_univ_three]; omega)
  · exact sizePoly_eq_zero hb (by rw [Zdown_sInd_univ_three]; omega)

end Exact

/-! ### Evaluating the transforms by one sweep over the cube -/

section Sweep

variable {n : ℕ}

/-- `X` is a minimal member of `U`. -/
def IsMin (U : Finset (Finset (Fin n))) (X : Finset (Fin n)) : Prop :=
  X ∈ U ∧ ∀ Y ∈ U, Y ⊆ X → Y = X

instance (U : Finset (Finset (Fin n))) (X : Finset (Fin n)) : Decidable (IsMin U X) :=
  inferInstanceAs (Decidable (_ ∧ _))

lemma erase_mem_Dset {U : Finset (Finset (Fin n))} {X : Finset (Fin n)} (hU : U ∈ Dset n)
    (h : IsMin U X) : U.erase X ∈ Dset n := by
  refine mem_Dset.2 fun a b hab ha => ?_
  obtain ⟨hne, haU⟩ := mem_erase.1 (mem_coe.1 ha)
  refine mem_coe.2 (mem_erase.2 ⟨fun e => ?_, mem_Dset.1 hU hab haU⟩)
  subst e
  exact hne (h.2 a haU hab)

/-- One step of the transform `Z`. -/
def step (X : Finset (Fin n)) (a : Finset (Finset (Fin n)) → ℤ) (U : Finset (Finset (Fin n))) :
    ℤ := if IsMin U X then a U + a (U.erase X) else a U

/-- One step of the inverse transform. -/
def unstep (X : Finset (Fin n)) (a : Finset (Finset (Fin n)) → ℤ) (U : Finset (Finset (Fin n))) :
    ℤ := if IsMin U X then a U - a (U.erase X) else a U

/-- One transposed step. -/
noncomputable def tstep (X : Finset (Fin n)) (a : Finset (Finset (Fin n)) → ℤ)
    (U : Finset (Finset (Fin n))) : ℤ := if X ∉ U ∧ insert X U ∈ Dset n ∧ IsMin (insert X U) X then a U + a (insert X U) else a U

/-- The steps for the points of `L`, the head of `L` first. -/
def sweep (L : List (Finset (Fin n))) (a : Finset (Finset (Fin n)) → ℤ) :
    Finset (Finset (Fin n)) → ℤ := L.foldl (fun a X => step X a) a

def unsweep (L : List (Finset (Fin n))) (a : Finset (Finset (Fin n)) → ℤ) :
    Finset (Finset (Fin n)) → ℤ := L.reverse.foldl (fun a X => unstep X a) a

noncomputable def tsweep (L : List (Finset (Fin n))) (a : Finset (Finset (Fin n)) → ℤ) :
    Finset (Finset (Fin n)) → ℤ := L.reverse.foldl (fun a X => tstep X a) a

/-- A list of all cube points with strict supersets first. -/
structure CubeOrder (L : List (Finset (Fin n))) : Prop where
  nodup : L.Nodup
  complete : ∀ X, X ∈ L
  sorted : L.Pairwise fun X Y => ¬ X ⊂ Y

lemma exists_cubeOrder (n : ℕ) : ∃ L : List (Finset (Fin n)), CubeOrder L := by
  classical
  let r : Finset (Fin n) → Finset (Fin n) → Prop := fun X Y => Y.card ≤ X.card
  have : Std.Total r := ⟨fun a b => le_total b.card a.card⟩
  have : IsTrans (Finset (Fin n)) r := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
  refine ⟨(univ : Finset (Finset (Fin n))).toList.insertionSort r,
    ⟨(List.perm_insertionSort r _).nodup_iff.2 (nodup_toList _),
      fun X => (List.perm_insertionSort r _).mem_iff.2 (mem_toList.2 (mem_univ _)), ?_⟩⟩
  exact (List.pairwise_insertionSort r _).imp fun h hs => (card_lt_card hs).not_ge h

/-- The correctness of the sweep: it computes `Z`. -/
theorem sweep_eq_Zdown {L : List (Finset (Fin n))} (hL : CubeOrder L)
    (a : Finset (Finset (Fin n)) → ℤ) {U : Finset (Finset (Fin n))} (hU : U ∈ Dset n) :
    sweep L a U = Zdown a U := by
  have inv : ∀ P : List (Finset (Fin n)), P <+: L → ∀ U ∈ Dset n,
      sweep P a U = ∑ V ∈ (Dset n).filter (fun V => V ⊆ U ∧ ∀ Y ∈ U, Y ∉ V → Y ∈ P), a V := by
    intro P
    induction P using List.reverseRecOn with
    | nil =>
      intro _ U hU
      have : (Dset n).filter (fun V => V ⊆ U ∧ ∀ Y ∈ U, Y ∉ V → Y ∈ ([] : List (Finset (Fin n))))
          = {U} := by
        ext V
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨-, h1, h2⟩
          refine Finset.Subset.antisymm h1 fun Y hY => ?_
          by_contra h
          exact List.not_mem_nil (h2 Y hY h)
        · rintro rfl
          exact ⟨hU, subset_rfl, fun Y hY h => absurd hY h⟩
      rw [this, sum_singleton]
      rfl
    | append_singleton P X ih =>
      intro hpre U hU
      have hP : P <+: L := (List.prefix_append _ _).trans hpre
      have hXP : X ∉ P := fun h => by
        have := hL.nodup.sublist hpre.sublist
        rw [List.nodup_append] at this
        exact this.2.2 X h X (List.mem_singleton_self _) rfl
      have hafter : ∀ Y, Y ⊂ X → Y ∉ P := by
        intro Y hY h
        have := hL.sorted.sublist hpre.sublist
        rw [List.pairwise_append] at this
        exact this.2.2 Y h X (List.mem_singleton_self _) hY
      have e : sweep (P ++ [X]) a U = step X (sweep P a) U := by
        simp [sweep, List.foldl_append]
      rw [e]
      unfold step
      split_ifs with hmin
      · rw [ih hP U hU, ih hP _ (erase_mem_Dset hU hmin),
          ← sum_filter_add_sum_filter_not
            ((Dset n).filter fun V => V ⊆ U ∧ ∀ Y ∈ U, Y ∉ V → Y ∈ P ++ [X]) (fun V => X ∈ V),
          filter_filter, filter_filter]
        congr 1
        · refine sum_congr (filter_congr fun V _ => ?_) fun _ _ => rfl
          constructor
          · rintro ⟨h1, h2⟩
            have hXV : X ∈ V := by
              by_contra h
              exact hXP (h2 X hmin.1 h)
            exact ⟨⟨h1, fun Y hY h => List.mem_append_left _ (h2 Y hY h)⟩, hXV⟩
          · rintro ⟨⟨h1, h2⟩, hXV⟩
            refine ⟨h1, fun Y hY h => ?_⟩
            rcases List.mem_append.1 (h2 Y hY h) with h' | h'
            · exact h'
            · exact absurd (List.mem_singleton.1 h' ▸ hXV) h
        · refine sum_congr (filter_congr fun V _ => ?_) fun _ _ => rfl
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨⟨h1.trans (erase_subset _ _), fun Y hY h => ?_⟩,
              fun h => (mem_erase.1 (h1 h)).1 rfl⟩
            by_cases hYX : Y = X
            · simp [hYX]
            · exact List.mem_append_left _ (h2 Y (mem_erase.2 ⟨hYX, hY⟩) h)
          · rintro ⟨⟨h1, h2⟩, hXV⟩
            refine ⟨fun Y hY => mem_erase.2 ⟨fun e => hXV (e ▸ hY), h1 hY⟩, fun Y hY h => ?_⟩
            obtain ⟨hne, hYU⟩ := mem_erase.1 hY
            rcases List.mem_append.1 (h2 Y hYU h) with h' | h'
            · exact h'
            · exact absurd (List.mem_singleton.1 h') hne
      · rw [ih hP U hU]
        refine sum_congr (filter_congr fun V hV => ?_) fun _ _ => rfl
        refine and_congr_right fun hVU => ⟨fun h Y hY hYV => List.mem_append_left _ (h Y hY hYV),
          fun h Y hY hYV => ?_⟩
        rcases List.mem_append.1 (h Y hY hYV) with h' | h'
        · exact h'
        rw [List.mem_singleton] at h'
        subst h'
        unfold IsMin at hmin
        push Not at hmin
        obtain ⟨Z, hZ, hZY, hne⟩ := hmin hY
        have hZV : Z ∉ V := fun hz => hYV (mem_Dset.1 hV hZY hz)
        rcases List.mem_append.1 (h Z hZ hZV) with h'' | h''
        · exact absurd h'' (hafter Z (hZY.ssubset_of_ne hne))
        · exact absurd (List.mem_singleton.1 h'') hne
  rw [sweep, ← sweep, inv L (List.prefix_refl _) U hU]
  unfold Zdown
  refine sum_congr (filter_congr fun V _ => ?_) fun _ _ => rfl
  exact and_iff_left fun Y _ _ => hL.complete Y

lemma not_isMin_erase (U : Finset (Finset (Fin n))) (X : Finset (Fin n)) :
    ¬ IsMin (U.erase X) X := fun h => (mem_erase.1 h.1).1 rfl

lemma unstep_step (X : Finset (Fin n)) (a : Finset (Finset (Fin n)) → ℤ) :
    unstep X (step X a) = a := by
  funext U
  unfold unstep step
  by_cases h : IsMin U X
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (not_isMin_erase U X), add_sub_cancel_right]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Reversing the steps with subtraction undoes the sweep. -/
theorem unsweep_sweep (L : List (Finset (Fin n))) (a : Finset (Finset (Fin n)) → ℤ) :
    unsweep L (sweep L a) = a := by
  induction L generalizing a with
  | nil => rfl
  | cons X L ih =>
    have e : unsweep (X :: L) (sweep (X :: L) a)
        = unstep X (unsweep L (sweep L (step X a))) := by
      simp [unsweep, sweep, List.foldl_append]
    rw [e, ih, unstep_step]

lemma unsweep_congr (L : List (Finset (Fin n))) {a b : Finset (Finset (Fin n)) → ℤ}
    (h : ∀ U ∈ Dset n, a U = b U) : ∀ U ∈ Dset n, unsweep L a U = unsweep L b U := by
  have key : ∀ (M : List (Finset (Fin n))) (a b : Finset (Finset (Fin n)) → ℤ),
      (∀ U ∈ Dset n, a U = b U) → ∀ U ∈ Dset n,
        M.foldl (fun a X => unstep X a) a U = M.foldl (fun a X => unstep X a) b U := by
    intro M
    induction M with
    | nil => exact fun a b h => h
    | cons X M ih =>
      intro a b h
      refine ih _ _ fun U hU => ?_
      change unstep X a U = unstep X b U
      unfold unstep
      split_ifs with hm
      · rw [h U hU, h _ (erase_mem_Dset hU hm)]
      · exact h U hU
  exact key _ a b h

/-- The inverse sweep applied to `F` computes `b = Z⁻¹F`. -/
theorem unsweep_eq_inverse {L : List (Finset (Fin n))} (hL : CubeOrder L)
    {b F : Finset (Finset (Fin n)) → ℤ} (h : ∀ U ∈ Dset n, Zdown b U = F U) :
    ∀ U ∈ Dset n, unsweep L F U = b U := by
  intro U hU
  rw [← unsweep_congr L (fun V hV => (sweep_eq_Zdown hL b hV).trans (h V hV)) U hU,
    unsweep_sweep]

lemma sum_step (X : Finset (Fin n)) (a g : Finset (Finset (Fin n)) → ℤ) :
    ∑ U ∈ Dset n, step X a U * g U = ∑ U ∈ Dset n, a U * tstep X g U := by
  have l : ∀ U, step X a U * g U = a U * g U + if IsMin U X then a (U.erase X) * g U else 0 := by
    intro U
    unfold step
    split_ifs <;> ring
  have r : ∀ U, a U * tstep X g U = a U * g U +
      if X ∉ U ∧ insert X U ∈ Dset n ∧ IsMin (insert X U) X
        then a U * g (insert X U) else 0 := by
    intro U
    unfold tstep
    split_ifs <;> ring
  simp only [l, r, sum_add_distrib]
  congr 1
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun U _ => U.erase X) (fun U _ => insert X U) (fun U hU => ?_)
    (fun U hU => ?_) (fun U hU => ?_) (fun U hU => ?_) (fun U hU => ?_)
  · obtain ⟨hD, hm⟩ := mem_filter.1 hU
    refine mem_filter.2 ⟨erase_mem_Dset hD hm, fun h => (mem_erase.1 h).1 rfl, ?_⟩
    rw [insert_erase hm.1]
    exact ⟨hD, hm⟩
  · obtain ⟨-, -, h1, h2⟩ := mem_filter.1 hU
    exact mem_filter.2 ⟨h1, h2⟩
  · exact insert_erase (mem_filter.1 hU).2.1
  · exact erase_insert (mem_filter.1 hU).2.1
  · rw [insert_erase (mem_filter.1 hU).2.1]

/-- Reversing the steps and transposing the additions computes `Z*`. -/
theorem tsweep_eq_Zup {L : List (Finset (Fin n))} (hL : CubeOrder L)
    (g : Finset (Finset (Fin n)) → ℤ) {V : Finset (Finset (Fin n))} (hV : V ∈ Dset n) :
    tsweep L g V = Zup g V := by
  have adj : ∀ (L : List (Finset (Fin n))) (a : Finset (Finset (Fin n)) → ℤ),
      ∑ U ∈ Dset n, sweep L a U * g U = ∑ U ∈ Dset n, a U * tsweep L g U := by
    intro L
    induction L with
    | nil => exact fun a => rfl
    | cons X L ih =>
      intro a
      have e : tsweep (X :: L) g = tstep X (tsweep L g) := by
        simp [tsweep, List.foldl_append]
      rw [e, ← sum_step, ← ih]
      rfl
  have h := adj L (fun U => if U = V then 1 else 0)
  have r : ∑ U ∈ Dset n, (if U = V then (1 : ℤ) else 0) * tsweep L g U = tsweep L g V := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq', ite_eq_left hV]
  rw [r] at h
  rw [← h]
  unfold Zup
  rw [sum_filter]
  refine sum_congr rfl fun U hU => ?_
  rw [sweep_eq_Zdown hL _ hU]
  unfold Zdown
  rw [sum_ite_eq']
  simp [hV]

/-- Each step at most doubles the largest absolute value. -/
lemma abs_steps_le {a : Finset (Finset (Fin n)) → ℤ} {B : ℤ} (h : ∀ U, |a U| ≤ B)
    (X : Finset (Fin n)) (U : Finset (Finset (Fin n))) :
    |step X a U| ≤ 2 * B ∧ |unstep X a U| ≤ 2 * B ∧ |tstep X a U| ≤ 2 * B := by
  have h0 : 0 ≤ B := (abs_nonneg _).trans (h U)
  have h1 : |a U| ≤ 2 * B := by linarith [h U]
  refine ⟨?_, ?_, ?_⟩
  · unfold step
    split_ifs
    · exact (abs_add_le _ _).trans (by linarith [h U, h (U.erase X)])
    · exact h1
  · unfold unstep
    split_ifs
    · exact (abs_sub _ _).trans (by linarith [h U, h (U.erase X)])
    · exact h1
  · unfold tstep
    split_ifs
    · exact (abs_add_le _ _).trans (by linarith [h U, h (insert X U)])
    · exact h1

lemma Farr_le {k : ℕ} [NeZero n] (hk : k ≤ n) (U : Finset (Finset (Fin n))) :
    0 ≤ Farr k U ∧ Farr k U ≤ ((Dset n).card : ℤ) ^ n := by
  refine ⟨Int.natCast_nonneg _, ?_⟩
  unfold Farr
  rw [Zdown_sInd, Int.toNat_natCast]
  have h1 : ((maxInts n).filter (· ⊆ U)).card ≤ (Dset n).card :=
    card_le_card fun F hF => mem_Dset_of_isMaxInt (mem_maxInts.1 (mem_filter.1 hF).1)
  have h2 : 1 ≤ (Dset n).card := card_pos.2 (Dset_nonempty n)
  exact_mod_cast (Nat.choose_le_pow _ k).trans
    ((Nat.pow_le_pow_left h1 k).trans (Nat.pow_le_pow_right h2 hk))

end Sweep

/-! # Further statements of the written proof and small values -/

section Further

open Finset Filter
open scoped Topology

/-! ## The lower limits are genuine: the ratios are bounded on both sides -/

lemma isBoundedUnder_le_logb_M (k : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => Real.logb 2 (M k n) / W n) := by
  refine tendsto_logb_Dset.isBoundedUnder_le.mono_le (Eventually.of_forall fun n => ?_)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos (M k n) with h | h
  · rw [h, Nat.cast_zero, Real.logb_zero]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast card_pos.2 (Dset_nonempty n))
  · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h) (by exact_mod_cast M_le_Dset)

lemma isBoundedUnder_ge_logb_M (k : ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => Real.logb 2 (M k n) / W n) := by
  refine isBoundedUnder_of ⟨0, fun n => div_nonneg ?_ (Nat.cast_nonneg _)⟩
  rcases Nat.eq_zero_or_pos (M k n) with h | h
  · rw [h, Nat.cast_zero, Real.logb_zero]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

/-! ## Inequality (3) of Lemma 4 in its `liminf` form -/

theorem lemma_four_liminf {k : ℕ} (hk : 0 < k) {μ β : Type*} [PartialOrder μ] [Fintype μ]
    [DecidableEq μ] [Fintype β] [DecidableEq β] (e : μ ≃o Finset β) {h : Fin k → μ → ℕ}
    (hmono : ∀ j, Monotone (h j)) (hmatch : Matching h) {P U : Type*} [Fintype P]
    [DecidableEq P] [Fintype U] [DecidableEq U] (pairs : P → Gadget h) (triples : U → Gadget h)
    (h2 : ∀ a, (pairs a).opts = 2) (h3 : ∀ a, (triples a).opts = 3)
    (hdisj : ∀ a b, a ≠ b →
      Disjoint (Sum.elim pairs triples a).pos (Sum.elim pairs triples b).pos) :
    (Fintype.card P + Fintype.card U * Real.logb 2 3) / 2 ^ (Fintype.card β + 1)
      ≤ liminf (fun n : ℕ => Real.logb 2 (M k n) / W n) atTop := by
  refine le_of_forall_sub_le fun ε hε =>
    le_liminf_of_le (isBoundedUnder_le_logb_M k).isCoboundedUnder_ge ?_
  filter_upwards [lemma_four_pairs_triples hk e hmono hmatch pairs triples h2 h3 hdisj ε hε]
    with n hn
  exact (le_div_iff₀ (by exact_mod_cast W_pos n)).2 hn

/-! ## Section 7: the largest coefficient also carries the bound of Theorem 1(ii) -/

theorem liminf_logb_Cmax {k : ℕ} (hk : 3 ≤ k) :
    Real.logb 2 3 / 3 ≤ liminf (fun n : ℕ => Real.logb 2 (Cmax n k) / W n) atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => Real.logb 2 (Cmax n k) / W n) := by
    refine (isBoundedUnder_le_logb_M k).mono_le ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hM : 0 < M k n := unionCount_pos (by omega) (by simpa using hn)
    have hC : 0 < Cmax n k := by
      by_contra h0
      have h1 := M_le_two_pow_mul_Cmax (n := n) (k := k)
      rw [Nat.le_zero.1 (not_lt.1 h0), mul_zero] at h1
      omega
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hC) (by exact_mod_cast Cmax_le)
  refine le_of_forall_sub_le fun ε hε => le_liminf_of_le hbdd.isCoboundedUnder_ge ?_
  filter_upwards [lower_three hk (ε / 2) (by positivity), eventually_ge_atTop k,
    natCast_div_W_tendsto.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 2 by positivity))]
    with n h1 hn h2
  have hW : (0 : ℝ) < W n := by exact_mod_cast W_pos n
  have h3 := (abs_le.1 (abs_logb_Cmax_sub (n := n) (k := k)
    (unionCount_pos (by omega) (by simpa using hn)))).1
  rw [div_le_iff₀ hW] at h2
  rw [le_div_iff₀ hW]
  nlinarith

/-! ## Lemma 3 as written, for self-dual functions -/

theorem lemma_three (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∃ C : Finset (Finset (Finset (Fin n))), Real.logb 2 C.card ≤ ε * W n ∧
      ∀ F : Finset (Finset (Fin n)), IsDual F → ∃ O ∈ C,
        (∀ X, Xᶜ ∈ Tset O ↔ X ∈ Tset O) ∧
        (∀ X ∈ Tset O, ∀ Z ∈ Tset O, ∀ Y, X ⊆ Y → Y ⊆ Z → Y ∈ Tset O) ∧
        IsUpperSet (O : Set (Finset (Fin n))) ∧ (∀ X ∉ Tset O, (X ∈ F ↔ X ∈ O)) ∧
        ((Tset O).card : ℝ) ≤ (1 + ε) * W n ∧
        ∀ X ∈ Tset O, (above (Tset O) X).card < Dn n := by
  filter_upwards [dual_codes ε hε] with n ⟨C, hC, hmain⟩
  refine ⟨C, hC, fun F hF => ?_⟩
  obtain ⟨O, hO, hup, hsub, hcard, hdeg⟩ := hmain F hF
  refine ⟨O, hO, fun X => ?_, fun X hX Z hZ Y hXY hYZ => ?_, hup, fun X hX => ?_, hcard, hdeg⟩
  · rw [mem_Tset, mem_Tset, compl_compl, and_comm]
  · rw [mem_Tset] at hX hZ ⊢
    exact ⟨fun h => hZ.1 (hup hYZ h), fun h => hX.2 (hup (compl_le_compl hXY) h)⟩
  · refine ⟨fun h => ?_, fun h => hsub h⟩
    by_contra hXO
    refine hX (mem_Tset.2 ⟨hXO, fun hc => ?_⟩)
    exact (hF.2 X).1 (hsub hc) h

/-! ## The hypothesis of Theorem 6 is satisfiable, and unconditional form -/

theorem exists_Zdown_eq_Farr (n k : ℕ) [NeZero n] :
    ∃ b : Finset (Finset (Fin n)) → ℤ, ∀ U ∈ Dset n, Zdown b U = Farr k U :=
  ⟨bcount k, fun U _ => Zdown_bcount U⟩

theorem theorem_six_bcount (n k r : ℕ) [NeZero n] :
    (sizePoly (bcount (n := n) k)).coeff r
      = ((maxUnions n k).filter fun U => U.card = r).card :=
  theorem_six (fun U _ => Zdown_bcount U) r

lemma card_Dset_le (n : ℕ) : (Dset n).card ≤ 2 ^ 2 ^ n :=
  (card_le_univ _).trans_eq (by rw [Fintype.card_finset, Fintype.card_finset, Fintype.card_fin])

/-! ## Small values of `M` -/

lemma M_eq_of_sizePoly_three (k c r : ℕ)
    (h : ∀ b : Finset (Finset (Fin 3)) → ℤ, (∀ U ∈ Dset 3, Zdown b U = Farr k U) →
      sizePoly b = (c : Polynomial ℕ) * Polynomial.X ^ r) : M k 3 = c := by
  have hb : ∀ U ∈ Dset 3, Zdown (bcount k) U = Farr k U := fun U _ => Zdown_bcount U
  have := theorem_six_eval hb
  rw [h _ hb] at this
  simpa using this.symm

lemma M_one_three : M 1 3 = 4 :=
  M_eq_of_sizePoly_three 1 4 4 fun _ hb => (sizePoly_three hb).1 rfl

lemma M_two_three : M 2 3 = 3 :=
  M_eq_of_sizePoly_three 2 3 6 fun _ hb => (sizePoly_three hb).2.1 rfl

lemma M_three_three : M 3 3 = 1 :=
  M_eq_of_sizePoly_three 3 1 7 fun _ hb => by
    rw [(sizePoly_three hb).2.2.1 (Or.inl rfl), Nat.cast_one, one_mul]

lemma M_five_three : M 5 3 = 0 :=
  M_eq_of_sizePoly_three 5 0 0 fun _ hb => by
    rw [(sizePoly_three hb).2.2.2 le_rfl, Nat.cast_zero, zero_mul]

end Further

end ErdosKleitmanMaximalUnions
