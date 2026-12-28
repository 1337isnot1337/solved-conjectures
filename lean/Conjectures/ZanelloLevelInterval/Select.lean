import Conjectures.ZanelloLevelInterval.Structure
import Conjectures.ZanelloLevelInterval.Types

/-!
# Numerical data from an arbitrary space of cubics

A basis whose members all have maximal rank is ordered so that every member of a minimal part
enlarges the derivatives. The members that enlarge the number of variables by more than the number
of derivatives give the numerical data.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K]

theorem multichoose_succ_two (k : ℕ) :
    Nat.multichoose (k + 1) 2 = Nat.multichoose k 2 + (k + 1) := by
  rw [Nat.multichoose_succ_succ, Nat.multichoose_one_right]

theorem lt_of_multichoose_lt {x y : ℕ} (h : Nat.multichoose x 2 < Nat.multichoose y 2) :
    x < y := by
  by_contra h0
  exact absurd (multichoose_mono (not_lt.1 h0) 2) (not_le.2 h)

/-- Selected steps, as pairs of the increases in variables and derivatives, along a family in which
every member enlarges the derivatives. -/
theorem exists_selection {σ ι : Type*} [Finite σ] [Infinite K] [DecidableEq ι] {F : ι → Fun σ K}
    {W : Submodule K (Fun σ K)} {b : ℕ} (hF : ∀ i, F i ∈ Form σ K 3) (hW : ∀ i, F i ∈ W)
    (hb : ∀ i, finrank K (D1 (F i)) = b) (hmax : ∀ G ∈ W, finrank K (D1 G) ≤ b) {S : Finset ι}
    (hmin : ∀ i ∈ S, ∀ s ⊆ S.erase i, s.Nonempty → ¬ D1 (F i) ≤ dspan F s) (s : Finset ι) :
    s ⊆ S → s.Nonempty → ∃ (L : List (ℕ × ℕ)) (n : ℕ),
      (∀ x ∈ L, x.2 < x.1 ∧ x.1 + x.2 ≤ b ∧ x.1 ≤ Nat.multichoose x.2 2) ∧
      L.length + n + 1 = s.card ∧ b + (L.map Prod.snd).sum + n ≤ finrank K (dspan F s) ∧
      finrank K (Pol σ K 1) ≤ finrank K (rad F s) + finrank K (dspan F s) +
        (L.map fun x => x.1 - x.2).sum := by
  induction s using Finset.induction_on with
  | empty => exact fun _ h => absurd h Finset.not_nonempty_empty
  | insert i s his ih =>
    intro hsS _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨[], 0, by simp, by simp, ?_, ?_⟩
      · rw [insert_empty_eq, dspan_singleton, hb]
        simp
      · rw [insert_empty_eq, dspan_singleton, ← finrank_D1_add_rad F i]
        simp [add_comm]
    · obtain ⟨L, n, h1, h2, h3, h4⟩ := ih ((Finset.subset_insert i s).trans hsS) hs
      have h5 := step_rank hF hW hb hmax i hs
      have h6 := step_monomials hF i s
      have h7 : finrank K (dspan F s) < finrank K (dspan F (insert i s)) := by
        have := finite_of_le_form (dspan_le_form hF (insert i s))
        refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun h => ?_)
        · rw [dspan_insert]; exact le_sup_right
        · refine hmin i (hsS (Finset.mem_insert_self i s)) s (fun j hj => Finset.mem_erase.2
            ⟨fun h => his (h ▸ hj), hsS (Finset.mem_insert_of_mem hj)⟩) hs ?_
          rw [h, dspan_insert]
          exact le_sup_left
      have h8 : finrank K (rad F (insert i s)) ≤ finrank K (rad F s) := by
        have : FiniteDimensional K (rad F s) := Submodule.finiteDimensional_of_le inf_le_left
        rw [rad_insert]
        exact Submodule.finrank_mono inf_le_left
      obtain ⟨α, hα⟩ := Nat.exists_eq_add_of_lt h7
      obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le h8
      have h9 : finrank K (dspan F (insert i s)) - finrank K (dspan F s) = α + 1 := by omega
      rw [h9] at h6
      rw [Finset.card_insert_of_notMem his]
      rcases Nat.lt_or_ge (α + 1) ρ with h10 | h10
      · refine ⟨(ρ, α + 1) :: L, n, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨h10, by change ρ + (α + 1) ≤ b; omega,
              by change ρ ≤ Nat.multichoose (α + 1) 2; omega⟩
          · exact h1 x hx
        · rw [List.length_cons]; omega
        · rw [List.map_cons, List.sum_cons]; omega
        · rw [List.map_cons, List.sum_cons]
          change _ ≤ _ + (ρ - (α + 1) + _)
          omega
      · exact ⟨L, n + 1, h1, by omega, by omega, by omega⟩

/-- Costs for the selected steps. -/
theorem exists_costs {κ p : ℕ} (hp : p ≤ Nat.multichoose (κ + 1) 2) (L : List (ℕ × ℕ)) :
    (∀ x ∈ L, x.2 < x.1 ∧ x.1 ≤ p ∧ x.1 ≤ Nat.multichoose x.2 2) →
    ∃ c : List ℕ, c.length = L.length ∧ (∀ x ∈ c, 2 ≤ x ∧ x ≤ κ + 1) ∧
      c.sum ≤ (L.map Prod.snd).sum ∧ (L.map fun x => x.1 - x.2).sum ≤
        (c.map fun x => min p (Nat.multichoose x 2) - x).sum := by
  induction L with
  | nil => exact fun _ => ⟨[], rfl, by simp, by simp, by simp⟩
  | cons x L ih =>
    intro h
    obtain ⟨c, h1, h2, h3, h4⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨h5, h6, h7⟩ := h x List.mem_cons_self
    obtain ⟨k, u, h8, h9, h10⟩ := exists_index (p := x.1) (by omega)
    have h11 := multichoose_succ_two k
    have h12 : k < x.2 := lt_of_multichoose_lt (by omega)
    have h13 : k < κ + 1 := lt_of_multichoose_lt (by omega)
    have h14 : k ≠ 0 := by
      rintro rfl
      have : Nat.multichoose 0 2 = 0 := by simp
      omega
    refine ⟨(k + 1) :: c, by simp [h1], ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · exact h2 y hy
    · rw [List.map_cons, List.sum_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons]
      omega

variable {r a t : ℕ}

/-- Members of a basis whose derivatives span all derivatives have the same derivatives and
variables as the whole space. -/
theorem full_subfamily {F : Fin t → Fun (Fin r) K} (hli : LinearIndependent K F)
    (h : Full (Submodule.span K (Set.range F)) a t) {S : Finset (Fin t)}
    (hS : dspan F S = Der 1 (Submodule.span K (Set.range F))) :
    ∃ W : Submodule K (Fun (Fin r) K), Full W a S.card := by
  have hle : Submodule.span K (Set.range fun i : S => F i) ≤ Submodule.span K (Set.range F) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  have hder : Der 1 (Submodule.span K (Set.range fun i : S => F i)) =
      Der 1 (Submodule.span K (Set.range F)) := by
    rw [← hS, ← dspan_univ, dspan, dspan]
    apply le_antisymm
    · exact iSup₂_le fun i _ => le_iSup₂_of_le i.1 i.2 le_rfl
    · exact iSup₂_le fun i hi => le_iSup₂_of_le (⟨i, hi⟩ : S) (Finset.mem_univ _) le_rfl
  refine ⟨_, hle.trans h.le_form, ?_, hder ▸ h.der_eq, fun l hl h0 => h.radical l hl
    (radical_of_der_le h.le_form hder.ge hl h0)⟩
  have hli' : LinearIndependent K fun i : S => F i := hli.comp _ Subtype.val_injective
  rw [finrank_span_eq_card hli', Fintype.card_coe]

/-- **Every attained type gives numerical data.** -/
theorem Att.exists_adm [Infinite K] (h : Att K r a t) (har : a < r) :
    ∃ κ u m z j, Adm a (r - a) κ u m z ∧ m + 1 ≤ t ∧ j ≤ m + 1 + z ∧
      ∀ t', j ≤ t' → t' ≤ t → Att K r a t' := by
  classical
  obtain ⟨ht, W, hW⟩ := h
  have hfin := finite_of_le_form hW.le_form
  obtain ⟨b, F, hli, hspan, hFb, hmax⟩ := exists_basis_maximal (Pol (Fin r) K 1) con.flip W
  obtain rfl : finrank K W = t := hW.finrank_eq
  have hFW : ∀ i, F i ∈ W := fun i => by
    have : F i ∈ Submodule.span K (Set.range F) := Submodule.subset_span ⟨i, rfl⟩
    rwa [hspan] at this
  have hF : ∀ i, F i ∈ Form (Fin r) K 3 := fun i => hW.le_form (hFW i)
  have huniv : dspan F Finset.univ = Der 1 W := by rw [dspan_univ, hspan]
  have hle : ∀ s, dspan F s ≤ Der 1 W := fun s => by
    rw [← huniv]
    exact iSup₂_le fun i _ => le_iSup₂_of_le i (Finset.mem_univ i) le_rfl
  have hmono : ∀ s s' : Finset _, s ⊆ s' → dspan F s ≤ dspan F s' := fun s s' hs =>
    iSup₂_le fun i hi => le_iSup₂_of_le i (hs hi) le_rfl
  obtain ⟨S, hS, hSmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun s : Finset (Fin (finrank K W)) => s.Nonempty ∧ dspan F s = Der 1 W)
    Finset.card ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨0, ht⟩, Finset.mem_univ _⟩,
      huniv⟩⟩
  obtain ⟨-, hSne, hSd⟩ := Finset.mem_filter.1 hS
  have hmin : ∀ i ∈ S, ∀ s ⊆ S.erase i, s.Nonempty → ¬ D1 (F i) ≤ dspan F s := by
    intro i hi s hs hsne hle'
    have h1 : dspan F (S.erase i) = Der 1 W := by
      refine le_antisymm (hle _) ?_
      rw [← hSd, ← Finset.insert_erase hi, dspan_insert, Finset.erase_insert_eq_erase,
        Finset.erase_idem]
      exact sup_le (hle'.trans (hmono _ _ hs)) le_rfl
    have h2 := hSmin (S.erase i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsne.mono hs, h1⟩)
    have h3 := Finset.card_erase_lt_of_mem hi
    omega
  obtain ⟨L, n, h1, h2, h3, h4⟩ := exists_selection hF hFW hFb hmax hmin S subset_rfl hSne
  have hrad : finrank K (rad F S) = 0 := by
    have : rad F S = ⊥ := (Submodule.eq_bot_iff _).2 fun l hl => by
      refine hW.radical l (mem_rad.1 hl).1 fun G hG => ?_
      refine eq_zero_of_con_linear (j := 1) (con_mem (hW.le_form hG) (mem_rad.1 hl).1 rfl)
        fun g hg => ?_
      rw [con_comm]
      exact con_dspan hl (hSd ▸ con_mem_der hg hG)
    rw [this, finrank_bot]
  rw [hrad, hSd, hW.der_eq, finrank_pol, Fintype.card_fin, Nat.multichoose_one_right] at h4
  rw [hSd, hW.der_eq] at h3
  have hSt : S.card ≤ finrank K W := (Finset.card_le_univ S).trans (Fintype.card_fin _).le
  have hLne : L ≠ [] := by
    rintro rfl
    simp at h4
    omega
  obtain ⟨x, hx, hxmax⟩ : ∃ x ∈ L, ∀ y ∈ L, y.1 ≤ x.1 := by
    obtain ⟨x, hx, h5⟩ := Finset.exists_max_image L.toFinset Prod.fst
      ⟨L.head hLne, List.mem_toFinset.2 (List.head_mem hLne)⟩
    exact ⟨x, List.mem_toFinset.1 hx, fun y hy => h5 y (List.mem_toFinset.2 hy)⟩
  obtain ⟨h5, h6, h7⟩ := h1 x hx
  obtain ⟨κ, u, h8, h9, h10⟩ := exists_index (p := x.1) (by omega)
  have h11 := multichoose_succ_two κ
  have h12 : κ < x.2 := lt_of_multichoose_lt (by omega)
  have h13 : 3 ≤ x.1 := by
    have h14 := two_mul_multichoose x.2
    by_contra h15
    have h16 : x.2 ≤ 1 := by omega
    interval_cases h17 : x.2 <;> simp at h7 <;> omega
  obtain ⟨c, h14, h15, h16, h17⟩ := exists_costs (κ := κ) (p := x.1) (by omega) L fun y hy =>
    ⟨(h1 y hy).1, hxmax y hy, (h1 y hy).2.2⟩
  have hq : quadrics κ u = x.1 := h10.symm
  refine ⟨κ, u, L.length, a - (x.1 + (κ + 1) + c.sum), S.card, ⟨h8, h9, by omega, c, h14, h15, ?_,
    ?_⟩, by omega, by omega, fun t' ht1 ht2 => ?_⟩
  · rw [hq]; omega
  · rw [hq]; omega
  · obtain ⟨S', hS', -, hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) ht1
      (by rwa [Finset.card_univ, Fintype.card_fin])
    have h18 : dspan F S' = Der 1 W := le_antisymm (hle _) (hSd ▸ hmono _ _ hS')
    refine ⟨by omega, ?_⟩
    rw [← hc]
    exact full_subfamily hli (by rw [hspan]; exact hW) (h18.trans (by rw [hspan]))

end ZanelloLevelInterval
