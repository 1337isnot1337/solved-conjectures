import Conjectures.ZhuColoringGame.BobLeaf

/-!
# Section 3.2: reaching a leaf

Bob descends an untouched tree, removing the unwanted colors at the internal vertices, and then
attacks the leaf he reaches, pairing all moves elsewhere in the copy.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZhuColoringGame

open Vx LPos

variable {k h n : ℕ}

/-- The controls `U ∪ A ∪ B ∪ {b}` of copy `c`. -/
def IsCtrl (c : Fin 3) : Vx k h → Prop
  | u c' _ => c' = c
  | a c' _ => c' = c
  | bb c' _ => c' = c
  | b c' => c' = c
  | _ => False

@[simp] lemma isCtrl_u {c c' : Fin 3} {i : Fin 3} : IsCtrl c (u c' i : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma isCtrl_a {c c' : Fin 3} {i} : IsCtrl c (a c' i : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma isCtrl_bb {c c' : Fin 3} {i} : IsCtrl c (bb c' i : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma isCtrl_b {c c' : Fin 3} : IsCtrl c (b c' : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma not_isCtrl_node {c c' : Fin 3} {t π hπ} : ¬ IsCtrl c (node c' t π hπ : Vx k h) := id
@[simp] lemma not_isCtrl_lf {c c' : Fin 3} {t w hw q} : ¬ IsCtrl c (lf c' t w hw q : Vx k h) := id
@[simp] lemma not_isCtrl_z {c : Fin 3} : ¬ IsCtrl c (z : Vx k h) := id

lemma isCtrl_inF {c : Fin 3} {v : Vx k h} (hv : IsCtrl c v) : v ∈ Fset k h c := by
  cases v <;> simp_all [IsCtrl, Fset, InF]

/-- Vertices of the subtree of tree `t` (copy `c`) below the internal vertex `π`. -/
def InSub (c : Fin 3) (t : Fin (2 * k)) (π : List Bool) (v : Vx k h) : Prop :=
  (∃ ρ hρ, π <+: ρ ∧ v = node c t ρ hρ) ∨ (∃ w hw q, π <+: w ∧ v = lf c t w hw q)

lemma InSub.parent {c : Fin 3} {t : Fin (2 * k)} {π : List Bool} {β : Bool} {v : Vx k h}
    (hv : InSub c t (π ++ [β]) v) : InSub c t π v := by
  rcases hv with ⟨ρ, hρ, hp, rfl⟩ | ⟨w, hw, q, hp, rfl⟩
  · exact Or.inl ⟨ρ, hρ, (List.prefix_append _ _).trans hp, rfl⟩
  · exact Or.inr ⟨w, hw, q, (List.prefix_append _ _).trans hp, rfl⟩

lemma prefix_children {π ρ : List Bool} (h1 : π ++ [false] <+: ρ) (h2 : π ++ [true] <+: ρ) :
    False := by
  have := List.prefix_of_prefix_length_le h1 h2 (by simp)
  have := this.eq_of_length (by simp)
  simp at this

lemma InSub.children {c : Fin 3} {t : Fin (2 * k)} {π : List Bool} {v : Vx k h}
    (h1 : InSub c t (π ++ [false]) v) (h2 : InSub c t (π ++ [true]) v) : False := by
  rcases h1 with ⟨ρ, hρ, hp, rfl⟩ | ⟨w, hw, q, hp, rfl⟩
  · rcases h2 with ⟨ρ', hρ', hp', he⟩ | ⟨w', hw', q', hp', he⟩
    · simp only [node.injEq] at he; obtain ⟨-, -, rfl⟩ := he; exact prefix_children hp hp'
    · cases he
  · rcases h2 with ⟨ρ', hρ', hp', he⟩ | ⟨w', hw', q', hp', he⟩
    · cases he
    · simp only [lf.injEq] at he; obtain ⟨-, -, rfl, -⟩ := he; exact prefix_children hp hp'

/-- The value of a colored vertex is unchanged by a legal move. -/
lemma play_eq_of_colored {G : SimpleGraph (Vx k h)} {p : Pos (Vx k h) n} {v w : Vx k h}
    {x : Fin n} (hl : Legal G p w x) (hv : p v ≠ none) : play p w x v = p v :=
  play_ne _ (fun h' => hv (h' ▸ hl.1))

lemma blanks_split {S T : Set (Vx k h)} (hST : S ⊆ T) (p : Pos (Vx k h) n) :
    blanks T p = blanks (T \ S) p + blanks S p := by
  unfold blanks
  rw [← Set.ncard_union_eq (by
      rw [Set.disjoint_left]; rintro v ⟨⟨-, hv⟩, -⟩ ⟨hv', -⟩; exact hv hv')
    (Set.toFinite _) (Set.toFinite _)]
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro ⟨hv, hn⟩; by_cases hs : v ∈ S
    · exact Or.inr ⟨hs, hn⟩
    · exact Or.inl ⟨⟨hv, hs⟩, hn⟩
  · rintro (⟨⟨hv, -⟩, hn⟩ | ⟨hs, hn⟩)
    · exact ⟨hv, hn⟩
    · exact ⟨hST hs, hn⟩

section
variable (c : Fin 3) (t : Fin (2 * k)) (c0 pp vv ff : Fin n) (sched : ℕ → Fin n)
  (π : List Bool) (p : Pos (Vx k h) n)

/-- Bob's position during the descent, before his move at the internal vertex `π`. -/
structure DescInv : Prop where
  proper : Proper (Gr k h) p
  hz : p z = some c0
  par : Even (blanks (Fset k h c) p)
  hlen : π.length ≤ h
  ctrl : ∀ v, IsCtrl c v → p v ≠ none
  hU : ∀ i, p (u c i) = some c0 ∨ p (u c i) = some pp
  hb : p (b c) = some ff
  hvv : ∀ v, IsCtrl c v → p v ≠ some vv
  hBpp : ∀ j, p (bb c j) ≠ some pp
  d0p : c0 ≠ pp
  d0v : c0 ≠ vv
  dpv : pp ≠ vv
  dfv : ff ≠ vv
  dfp : ff ≠ pp
  df0 : ff ≠ c0
  hsched : ∀ i, sched i = ff ∨ (sched i ≠ c0 ∧ sched i ≠ pp ∧ sched i ≠ vv)
  hcover : ∀ x, x ≠ c0 → x ≠ pp → x ≠ vv →
    (∃ j, p (bb c j) = some x) ∨ x = ff ∨ ∃ i < h, sched i = x
  hanc : ∀ ρ hρ, ρ <+: π → ρ.length < π.length → p (node c t ρ hρ) = some (sched ρ.length)
  hsub : ∀ v, InSub c t π v → p v = none

end

variable {c : Fin 3} {t : Fin (2 * k)} {c0 pp vv ff : Fin n} {sched : ℕ → Fin n}
  {π : List Bool} {p : Pos (Vx k h) n}

/-- At depth `h` Bob attacks the leaf and pairs every other move in the copy. -/
theorem DescInv.leaf_entry (D : DescInv c t c0 pp vv ff sched π p) (hl : π.length = h) :
    BobWinsIn (Gr k h) (Fset k h c) false p := by
  set L : Leaf k h := ⟨t, π, hl⟩
  have hLv : ∀ q, L.v c q = lf c t π hl q := fun q => rfl
  have E : LeafEnv c L c0 pp vv ff p := by
    refine ⟨D.d0p, D.d0v, D.dpv, D.dfv, ?_, ?_, ?_⟩
    · intro q hq w hw hwo x hx
      rcases (adj_core hq).mp hw with ⟨q', -, rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨ρ, hρ, hpre, rfl⟩
      · exact absurd rfl (hwo q')
      · refine ⟨fun h' => isW_ne_hub (c := c) D.proper D.hz (by simp) (h' ▸ hx), fun h' => D.hBpp j (h' ▸ hx),
          fun h' => D.hvv _ (by simp) (h' ▸ hx)⟩
      · rw [D.hb] at hx; cases hx
        exact ⟨D.df0, D.dfp, D.dfv⟩
      · have hlt : ρ.length < π.length := by rw [hl]; exact hρ
        rw [D.hanc ρ hρ hpre hlt] at hx; cases hx
        rcases D.hsched ρ.length with h' | h'
        · rw [h']; exact ⟨D.df0, D.dfp, D.dfv⟩
        · exact h'
    · intro q hq x h0 hp hv
      rcases D.hcover x h0 hp hv with ⟨j, hj⟩ | rfl | ⟨i, hi, rfl⟩
      · exact ⟨bb c j, fun q' => by simp, (adj_core hq).mpr (Or.inr (Or.inl ⟨j, rfl⟩)), hj⟩
      · exact ⟨b c, fun q' => by simp, (adj_core hq).mpr (Or.inr (Or.inr (Or.inl rfl))), D.hb⟩
      · have hlen : (π.take i).length = i := by simp; omega
        have hρ : (π.take i).length < h := by rw [hlen]; exact hi
        refine ⟨node c t (π.take i) hρ, fun q' => by simp, (adj_core hq).mpr
          (Or.inr (Or.inr (Or.inr ⟨π.take i, hρ, List.take_prefix _ _, rfl⟩))), ?_⟩
        rw [D.hanc _ hρ (List.take_prefix _ _) (by rw [hlen, hl]; exact hi), hlen]
    · intro s hs w hw hwo
      rcases (adj_sat hs).mp hw with ⟨q', -, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact absurd rfl (hwo q')
      · rw [D.hz]; exact ⟨fun h' => D.d0v (Option.some_inj.mp h'),
          fun h' => D.df0 (Option.some_inj.mp h').symm⟩
      · rcases D.hU j with h' | h' <;> rw [h']
        · exact ⟨fun h2 => D.d0v (Option.some_inj.mp h2),
            fun h2 => D.df0 (Option.some_inj.mp h2).symm⟩
        · exact ⟨fun h2 => D.dpv (Option.some_inj.mp h2),
            fun h2 => D.dfp (Option.some_inj.mp h2).symm⟩
      · exact ⟨D.hvv _ (by simp), fun h' => D.proper _ _ _
          (adj_b.mpr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))) D.hb h'⟩
  have hall : ∀ q, p (L.v c q) = none := fun q =>
    D.hsub _ (Or.inr ⟨π, hl, q, List.prefix_refl _, rfl⟩)
  have hsubF : L.set c ⊆ Fset k h c := by rintro _ ⟨q, rfl⟩; simp [Leaf.v]
  have hNB : NoBlankEdge (Gr k h) (L.set c) (Fset k h c \ L.set c) p := by
    rintro _ ⟨q, rfl⟩ hun w ⟨hwF, hwL⟩ hwn hadj
    have hwo : ∀ q', w ≠ L.v c q' := fun q' h' => hwL ⟨q', h'⟩
    rcases core_or_sat q with hq | hq
    · rcases (adj_core hq).mp hadj with ⟨q', -, rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨ρ, hρ, hpre, rfl⟩
      · exact hwo q' rfl
      · exact D.ctrl _ (by simp) hwn
      · exact D.ctrl _ (by simp) hwn
      · rw [D.hanc ρ hρ hpre (by rw [hl]; exact hρ)] at hwn; cases hwn
    · rcases (adj_sat hq).mp hadj with ⟨q', -, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact hwo q' rfl
      · rw [D.hz] at hwn; cases hwn
      · exact D.ctrl _ (by simp) hwn
      · exact D.ctrl _ (by simp) hwn
  have hev : Even (blanks (Fset k h c \ L.set c) p) := by
    have h1 := blanks_split hsubF p
    have h2 : blanks (L.set c) p = (L.set c).ncard := blanks_of_all_blank (by
      rintro _ ⟨q, rfl⟩; exact hall q)
    have h3 := even_leafSet (k := k) (h := h) c t π hl
    have h4 := D.par
    rw [h1, h2] at h4
    exact (Nat.even_add.mp h4).mpr h3
  exact (bobWinsIn_pair hsubF p hNB).1 (leaf_win E hall) hev


/-- **Section 3.2.** From any descent position Bob wins the game restricted to the copy. -/
theorem desc_win : ∀ d (π : List Bool) (p : Pos (Vx k h) n), h - π.length = d →
    DescInv c t c0 pp vv ff sched π p → BobWinsIn (Gr k h) (Fset k h c) false p := by
  intro d
  induction d with
  | zero =>
    intro π p hd D
    exact D.leaf_entry (le_antisymm D.hlen (by omega))
  | succ d ih =>
    intro π p hd D
    have hlt : π.length < h := by omega
    set nd : Vx k h := node c t π hlt
    set s := sched π.length
    have hnd : p nd = none := D.hsub _ (Or.inl ⟨π, hlt, List.prefix_refl _, rfl⟩)
    have hl1 : Legal (Gr k h) p nd s := by
      rcases D.hsched π.length with hs | ⟨h0, hp, hv⟩
      · rw [show s = ff from hs]
        exact legal_color_b D.proper D.hb rfl (by simp [nd]) hnd
      · refine ⟨hnd, fun w hw hwx => ?_⟩
        rcases adj_node.mp hw with rfl | ⟨j, rfl⟩ | ⟨w', hw', q, hq, hpre, rfl⟩
        · rw [D.hz] at hwx; exact h0 (Option.some_inj.mp hwx).symm
        · rcases D.hU j with h' | h' <;> rw [h'] at hwx
          · exact h0 (Option.some_inj.mp hwx).symm
          · exact hp (Option.some_inj.mp hwx).symm
        · rw [D.hsub _ (Or.inr ⟨w', hw', q, hpre, rfl⟩)] at hwx; cases hwx
    -- a blank vertex remains (a leaf below `π`)
    set wfull := π ++ List.replicate (h - π.length) false
    have hwfull : wfull.length = h := by simp [wfull]; omega
    have hnc : ¬ CompleteIn (Fset k h c) (play p nd s) := by
      intro hc
      refine hc (lf c t wfull hwfull (LPos.x 0)) (by simp) ?_
      rw [play_ne _ (by simp [nd])]
      exact D.hsub _ (Or.inr ⟨wfull, hwfull, _, List.prefix_append _ _, rfl⟩)
    refine BobWinsIn.bob nd s (by simp [nd]) hl1 (BobWinsIn.alice hnc ?_)
    intro w0 hw0 y hly
    obtain ⟨β, hβ⟩ : ∃ β : Bool, ¬ InSub c t (π ++ [β]) w0 := by
      by_cases h' : InSub c t (π ++ [false]) w0
      · exact ⟨true, fun h2 => InSub.children h' h2⟩
      · exact ⟨false, h'⟩
    set p2 := play (play p nd s) w0 y
    have keep : ∀ v, p v ≠ none → p2 v = p v := fun v hv => by
      show play (play p nd s) w0 y v = p v
      rw [play_eq_of_colored hly (play_ne_none hv), play_eq_of_colored hl1 hv]
    have keep' : ∀ v x, p v = some x → p2 v = some x := fun v x hv => by
      rw [keep v (by rw [hv]; simp)]; exact hv
    refine ih (π ++ [β]) p2 (by simp; omega) ⟨(D.proper.play hl1).play hly, keep' _ _ D.hz,
      even2 D.par (by simp [nd]) hnd hw0 hly.1, by simp; omega,
      fun v hv => by rw [keep v (D.ctrl v hv)]; exact D.ctrl v hv,
      fun i => by rcases D.hU i with h' | h'; exacts [Or.inl (keep' _ _ h'), Or.inr (keep' _ _ h')],
      keep' _ _ D.hb, fun v hv => by rw [keep v (D.ctrl v hv)]; exact D.hvv v hv,
      fun j => by rw [keep _ (D.ctrl _ (by simp))]; exact D.hBpp j,
      D.d0p, D.d0v, D.dpv, D.dfv, D.dfp, D.df0, D.hsched, ?_, ?_, ?_⟩
    · intro x h0 hp hv
      rcases D.hcover x h0 hp hv with ⟨j, hj⟩ | h' | h'
      · exact Or.inl ⟨j, keep' _ _ hj⟩
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · intro ρ hρ hpre hlen
      rcases List.prefix_concat_iff.mp hpre with h' | h'
      · subst h'; simp at hlen
      · by_cases hρπ : ρ.length = π.length
        · have := h'.eq_of_length hρπ
          subst this
          exact play_of_some hly (play_self _ _ _)
        · exact keep' _ _ (D.hanc ρ hρ h' (by have := h'.length_le; omega))
    · intro v hv
      have hv1 : InSub c t π v := hv.parent
      have hvnd : v ≠ nd := by
        rintro rfl
        rcases hv with ⟨ρ, hρ, hpre, he⟩ | ⟨w, hw, q, hpre, he⟩
        · simp only [nd, node.injEq] at he; obtain ⟨-, -, rfl⟩ := he
          have := hpre.length_le; simp at this
        · simp [nd] at he
      have hvw0 : v ≠ w0 := by rintro rfl; exact hβ hv
      show play (play p nd s) w0 y v = none
      rw [play_ne _ hvw0, play_ne _ hvnd]; exact D.hsub v hv1

end ZhuColoringGame
