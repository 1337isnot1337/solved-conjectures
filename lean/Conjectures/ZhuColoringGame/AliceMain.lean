import Conjectures.ZhuColoringGame.AliceOpen

/-!
# Section 5, Alice's half: with `k` colors Alice wins on `G`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZhuColoringGame

open Vx LPos

variable {k h n : ℕ}

lemma inF_unique {v : Vx k h} {c c' : Fin 3} (h1 : v ∈ Fset k h c) (h2 : v ∈ Fset k h c') :
    c = c' := by
  cases v <;> simp_all [Fset, InF]

lemma not_cliq_of_inF {v : Vx k h} {c : Fin 3} (h1 : v ∈ Fset k h c) : v ∉ Cliq k h := by
  rintro ⟨i, j, rfl⟩; exact not_mem_Fset_cl h1

lemma z_not_cliq : (z : Vx k h) ∉ Cliq k h := by
  rintro ⟨i, j, h'⟩; cases h'

/-- No edges between two regions gives `NoBlankEdge` at every position. -/
lemma noBlankEdge_of {R₁ R₂ : Set (Vx k h)} (hE : ∀ x ∈ R₁, ∀ y ∈ R₂, ¬ (Gr k h).Adj x y)
    (p : Pos (Vx k h) n) : NoBlankEdge (Gr k h) R₁ R₂ p :=
  fun x hx _ y hy _ => hE x hx y hy

lemma noEdge_F {c : Fin 3} {R : Set (Vx k h)} (hR : ∀ y ∈ R, y ∉ Fset k h c ∧ y ≠ z) :
    ∀ x ∈ Fset k h c, ∀ y ∈ R, ¬ (Gr k h).Adj x y := by
  intro x hx y hy hxy
  rcases nbr_of_inF hx hxy with h' | h'
  · exact (hR y hy).1 h'
  · exact (hR y hy).2 h'

/-- A blank clique vertex sees at most `k - 1` colors. -/
lemma forb_cl_card (p : Pos (Vx k h) n) (i : Fin 2) (j : Fin (k - 1)) :
    (forb (Gr k h) p (cl i j)).card ≤ k - 1 := by
  classical
  set S : Finset (Option (Fin n)) :=
    insert (p z) ((Finset.univ.erase j).image (fun j' => p (cl i j'))) with hS
  have hsub : (forb (Gr k h) p (cl i j)).image some ⊆ S := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨w, hw, hwx⟩ := mem_forb.mp hx
    rcases adj_cl.mp hw with rfl | ⟨j', hj', rfl⟩
    · rw [hS, ← hwx]; exact Finset.mem_insert_self _ _
    · rw [hS, ← hwx]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j', by simp [hj'], rfl⟩)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Option.some_injective _)] at h1
  have h2 : S.card ≤ k - 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := Finset.univ.erase j) (f := fun j' => p (cl i j'))
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    have : 0 < k - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    omega
  exact h1.trans h2

lemma cliq_not_blocked (hn : k ≤ n) (p : Pos (Vx k h) n) : ¬ BlockedIn (Gr k h) (Cliq k h) p := by
  rintro ⟨v, ⟨i, j, rfl⟩, hvn, hall⟩
  obtain ⟨x, hx⟩ := exists_legal_of_forb_card hvn
    (lt_of_le_of_lt (forb_cl_card p i j) (by have := j.isLt; omega))
  obtain ⟨w, hw, hwx⟩ := hall x
  exact hx.2 w hw hwx

/-- Alice pairs moves inside the added cliques. -/
theorem cliq_win (hn : k ≤ n) : ∀ p : Pos (Vx k h) n, Even (blanks (Cliq k h) p) →
    AliceWinsIn (Gr k h) (Cliq k h) false p := by
  refine aliceWinsIn_of_inv _ _ (fun p _ => cliq_not_blocked hn p) ?_
  intro p hev v hv a hl
  have hodd := Even.blanks_play (a := a) hv hl.1 hev
  have hne : blanks (Cliq k h) (play p v a) ≠ 0 := fun h' => hodd (h' ▸ ⟨0, rfl⟩)
  obtain ⟨w, hw, hwn⟩ := exists_blank_of_blanks_ne_zero hne
  obtain ⟨a', hl'⟩ := exists_legal_of_not_blocked (cliq_not_blocked hn _) hw hwn
  exact Or.inr ⟨w, hw, a', hl', Odd.blanks_play hw hwn hodd⟩

lemma ncard_union_even {R₁ R₂ : Set (Vx k h)} (hd : Disjoint R₁ R₂) (h1 : Even R₁.ncard)
    (h2 : Even R₂.ncard) : Even (R₁ ∪ R₂).ncard := by
  rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]; exact h1.add h2

/-- **Alice wins with `k` colors** (Sections 2 and 5). -/
theorem aliceWins_k (hk : 6 ≤ k) : AliceWins (Gr k h) k := by
  set c0 : Fin k := ⟨0, by omega⟩
  set p0 : Pos (Vx k h) k := play (fun _ => none) z c0 with hp0
  have hp0z : ∀ v, v ≠ z → p0 v = none := fun v hv => by rw [hp0, play_ne _ hv]
  have H : ∀ c, Start c c0 p0 := by
    intro c
    refine ⟨?_, play_self _ _ _, fun v hv => hp0z v (by rintro rfl; exact not_mem_Fset_z hv)⟩
    intro v w x hvw hv hw
    have hv' : v = z := by
      by_contra hne; rw [hp0z v hne] at hv; cases hv
    have hw' : w = z := by
      by_contra hne; rw [hp0z w hne] at hw; cases hw
    exact hvw.ne (hv'.trans hw'.symm)
  have hblank : ∀ R : Set (Vx k h), z ∉ R → blanks R p0 = R.ncard := fun R hR =>
    blanks_of_all_blank (fun v hv => hp0z v (by rintro rfl; exact hR hv))
  have hF : ∀ c, z ∉ Fset k h c := fun c => not_mem_Fset_z
  have hdFF : ∀ c c', c ≠ c' → Disjoint (Fset k h c) (Fset k h c') :=
    fun c c' hcc => Set.disjoint_left.mpr (fun v h1 h2 => hcc (inF_unique h1 h2))
  -- the union of the copies
  set R01 := Fset k h 0 ∪ Fset k h 1
  set R012 := R01 ∪ Fset k h 2
  have hd01 : Disjoint (Fset k h 0) (Fset k h 1) := hdFF 0 1 (by decide)
  have hd012 : Disjoint R01 (Fset k h 2) :=
    Set.disjoint_union_left.mpr ⟨hdFF 0 2 (by decide), hdFF 1 2 (by decide)⟩
  have hdC : Disjoint R012 (Cliq k h) := by
    refine Set.disjoint_left.mpr (fun v hv hC => ?_)
    rcases hv with (hv | hv) | hv <;> exact not_cliq_of_inF hv hC
  have hz01 : z ∉ R01 := by rintro (h' | h') <;> exact not_mem_Fset_z h'
  have hz012 : z ∉ R012 := by rintro (h' | h'); exacts [hz01 h', not_mem_Fset_z h']
  have e01 : Even R01.ncard := ncard_union_even hd01 (even_Fset 0) (even_Fset 1)
  have e012 : Even R012.ncard := ncard_union_even hd012 e01 (even_Fset 2)
  have W01 : AliceWinsIn (Gr k h) R01 false p0 := by
    refine aliceWinsIn_union hd01 p0 (noBlankEdge_of (noEdge_F (fun y hy => ⟨fun h' => ?_, ?_⟩)) _)
      ((H 0).win hk le_rfl) ((H 1).win hk le_rfl) ?_ ?_
    · exact absurd (inF_unique h' hy) (by decide)
    · rintro rfl; exact not_mem_Fset_z hy
    · rw [hblank _ (hF 0)]; exact even_Fset 0
    · rw [hblank _ (hF 1)]; exact even_Fset 1
  have W012 : AliceWinsIn (Gr k h) R012 false p0 := by
    refine aliceWinsIn_union hd012 p0 (noBlankEdge_of ?_ _) W01 ((H 2).win hk le_rfl) ?_ ?_
    · rintro x (hx | hx) y hy
      · exact noEdge_F (fun y hy => ⟨fun h' => absurd (inF_unique h' hy) (by decide),
          by rintro rfl; exact not_mem_Fset_z hy⟩) x hx y hy
      · exact noEdge_F (fun y hy => ⟨fun h' => absurd (inF_unique h' hy) (by decide),
          by rintro rfl; exact not_mem_Fset_z hy⟩) x hx y hy
    · rw [hblank _ hz01]; exact e01
    · rw [hblank _ (hF 2)]; exact even_Fset 2
  have Wall : AliceWinsIn (Gr k h) (R012 ∪ Cliq k h) false p0 := by
    refine aliceWinsIn_union hdC p0 (noBlankEdge_of ?_ _) W012 (cliq_win le_rfl p0 ?_) ?_ ?_
    · intro x hx y hy
      have hx' : ∃ c, x ∈ Fset k h c := by
        rcases hx with (hx | hx) | hx; exacts [⟨0, hx⟩, ⟨1, hx⟩, ⟨2, hx⟩]
      obtain ⟨c, hc⟩ := hx'
      exact noEdge_F (fun y hy => ⟨fun h' => not_cliq_of_inF h' hy,
        by rintro rfl; exact z_not_cliq hy⟩) x hc y hy
    · rw [hblank _ z_not_cliq]; exact even_Cliq
    · rw [hblank _ hz012]; exact e012
    · rw [hblank _ z_not_cliq]; exact even_Cliq
  refine AliceWinsIn.alice z c0 ?_ trivial ⟨rfl, fun w _ h' => by cases h'⟩ ?_
  · rintro ⟨v, -, -, hall⟩
    obtain ⟨w, -, hw⟩ := hall c0
    cases hw
  · refine Wall.mono (Set.subset_univ _) (fun v _ hv => ?_)
    have : v = z := by
      by_contra hne
      apply hv
      cases v with
      | z => exact absurd rfl hne
      | cl i j => exact Or.inr ⟨i, j, rfl⟩
      | u c i => exact Or.inl (by fin_cases c <;> simp [R012, R01])
      | a c i => exact Or.inl (by fin_cases c <;> simp [R012, R01])
      | bb c i => exact Or.inl (by fin_cases c <;> simp [R012, R01])
      | b c => exact Or.inl (by fin_cases c <;> simp [R012, R01])
      | node c t π hπ => exact Or.inl (by fin_cases c <;> simp [R012, R01])
      | lf c t w hw q => exact Or.inl (by fin_cases c <;> simp [R012, R01])
    subst this
    rw [hp0, play_self]; simp


lemma proper_empty : Proper (Gr k h) (fun _ => (none : Option (Fin n))) :=
  fun _ _ _ _ h' => by cases h'

theorem colorable_k (hk : 6 ≤ k) : (Gr k h).Colorable k :=
  (aliceWins_k hk).colorable proper_empty

theorem not_colorable_lt (hk : 1 ≤ k) {n : ℕ} (hn : n < k) : ¬ (Gr k h).Colorable n := by
  intro hc
  have := bigClique_isClique.card_le_of_colorable hc
  rw [bigClique_card hk] at this; omega

theorem chromaticNumber_Gr (hk : 6 ≤ k) : (Gr k h).chromaticNumber = k := by
  refine le_antisymm (colorable_k hk).chromaticNumber_le ?_
  have := (bigClique_isClique (k := k) (h := h)).card_le_chromaticNumber
  rwa [bigClique_card (by omega)] at this

theorem gameChromaticNumber_Gr (hk : 6 ≤ k) : gameChromaticNumber (Gr k h) = k := by
  refine le_antisymm (Nat.sInf_le (aliceWins_k hk)) (le_csInf ⟨k, aliceWins_k hk⟩ ?_)
  intro n hn
  by_contra hlt
  exact not_colorable_lt (by omega) (by omega) ((show AliceWins (Gr k h) n from hn).colorable
    proper_empty)

end ZhuColoringGame
