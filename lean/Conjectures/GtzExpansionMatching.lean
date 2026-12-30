/-
Turán numbers of graph expansions with bounded matching number: the upper bound
`ex_r(n, {G^r, M_{s+1}^r}) ≤ f_{m*(G)}(n, s) + o(n^{r-1})` for `χ(G) > r` and large `s`, which with
the construction gives Theorem 1, and Conjecture 4.4 of Gerbner, Tompkins and Zhou.
The page `results/gtz-expansion-matching/FORMALIZATION.md` lists the statements.
-/
import Conjectures.GtzExpansionMatching.Upper
import Mathlib.Analysis.Asymptotics.Defs

namespace GtzExpansionMatching

open Finset
open Filter (atTop eventually_ge_atTop)
open scoped Asymptotics

/-! ### Lemma 2: the core and the cleaned vertex set -/

section Core

variable {r s n : ℕ}

/-- The link of `a` inside `C`. -/
def linkIn (r : ℕ) (H : Finset (Finset (Fin n))) (C : Finset (Fin n)) (a : Fin n) :
    Finset (Finset (Fin n)) :=
  (C.powersetCard (r - 1)).filter fun e => insert a e ∈ H

/-- `d(e)`, the number of vertices of `A` whose link contains `e`. -/
def degA (H : Finset (Finset (Fin n))) (A e : Finset (Fin n)) : ℕ :=
  (A.filter fun a => insert a e ∈ H).card

/-- Few vertices have degree of order `n^(r-1)`. -/
lemma card_high_le (hr : 3 ≤ r) {H : Finset (Finset (Fin n))} (hH : ∀ e ∈ H, e.card = r)
    (hm : ¬HasMatching H (s + 1)) {ε : ℝ} (hε : ((r + 1) * (s + 1) : ℕ) < ε * n) (hn : 0 < n) :
    (univ.filter fun v => ε * (n : ℝ) ^ (r - 1) ≤ ((H.filter fun e => v ∈ e).card : ℝ)).card
      ≤ s := by
  set Hi := univ.filter fun v => ε * (n : ℝ) ^ (r - 1) ≤ ((H.filter fun e => v ∈ e).card : ℝ)
    with hHi
  by_contra h
  rw [not_le] at h
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (show s + 1 ≤ Hi.card from h)
  have greedy : ∀ T ⊆ S, ∃ h : Fin n → Finset (Fin n),
      (∀ v ∈ T, h v ∈ H ∧ v ∈ h v ∧ ∀ w ∈ S, w ∈ h v → w = v) ∧
      ∀ v ∈ T, ∀ w ∈ T, v ≠ w → Disjoint (h v) (h w) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => ∅, by simp, by simp⟩
    | insert v T hv ih =>
      intro hT
      obtain ⟨h, h1, h2⟩ := ih ((subset_insert _ _).trans hT)
      have hvS : v ∈ S := hT (mem_insert_self _ _)
      set F := S.erase v ∪ T.biUnion h with hF
      have hvF : v ∉ F := by
        rw [hF, mem_union, mem_biUnion, not_or]
        refine ⟨notMem_erase _ _, ?_⟩
        rintro ⟨w, hw, hvw⟩
        have := (h1 w hw).2.2 v hvS hvw
        exact hv (this ▸ hw)
      have hFc : F.card ≤ (r + 1) * (s + 1) := by
        have h3 : (T.biUnion h).card ≤ T.card * r :=
          card_biUnion_le_card_mul _ _ _ fun w hw => (hH _ (h1 w hw).1).le
        have h4 : T.card ≤ s + 1 := hSc ▸ card_le_card ((subset_insert _ _).trans hT)
        have h5 := (card_union_le (S.erase v) (T.biUnion h)).trans
          (Nat.add_le_add ((card_erase_le).trans hSc.le)
            (h3.trans (Nat.mul_le_mul_right r h4)))
        rw [← hF] at h5
        linarith only [h5]
      obtain ⟨e, heH, hve, hed⟩ : ∃ e ∈ H, v ∈ e ∧ Disjoint e F := by
        by_contra hcon
        push Not at hcon
        have h3 : H.filter (fun e => v ∈ e)
            ⊆ F.biUnion fun w => H.filter fun e => ({v, w} : Finset (Fin n)) ⊆ e := by
          intro e he
          obtain ⟨heH, hve⟩ := mem_filter.1 he
          obtain ⟨w, hwe, hwF⟩ := not_disjoint_iff.1 (hcon e heH hve)
          exact mem_biUnion.2 ⟨w, hwF, mem_filter.2 ⟨heH, by simp [insert_subset_iff, hve, hwe]⟩⟩
        have h4 : (H.filter fun e => v ∈ e).card ≤ F.card * n ^ (r - 2) := by
          refine (card_le_card h3).trans (card_biUnion_le_card_mul _ _ _ fun w hw => ?_)
          have := card_superset_le (F := H) (S := univ) (T := {v, w}) (j := r) (n := n)
            (fun f _ => subset_univ f) hH (by simp)
          rwa [card_pair (fun h : v = w => hvF (h ▸ hw))] at this
        have h5 : ε * (n : ℝ) ^ (r - 1) ≤ ((H.filter fun e => v ∈ e).card : ℝ) :=
          (mem_filter.1 (hS hvS)).2
        have h6 := (Nat.cast_le (α := ℝ)).2 (h4.trans (Nat.mul_le_mul_right _ hFc))
        rw [Nat.cast_mul, Nat.cast_pow] at h6
        have h7 := mul_lt_mul_of_pos_right hε
          (show (0 : ℝ) < (n : ℝ) ^ (r - 2) by
            have : (0 : ℝ) < n := by exact_mod_cast hn
            positivity)
        have e : ε * (n : ℝ) * (n : ℝ) ^ (r - 2) = ε * (n : ℝ) ^ (r - 1) := by
          rw [show r - 1 = r - 2 + 1 by omega, pow_succ]; ring
        linarith only [h5, h6, h7, e]
      have hne : ∀ w ∈ T, w ≠ v := fun w hw h => hv (h ▸ hw)
      have heT : ∀ w ∈ T, Disjoint e (h w) := fun w hw =>
        disjoint_of_subset_right ((subset_biUnion_of_mem h hw).trans subset_union_right) hed
      refine ⟨Function.update h v e, fun w hw => ?_, fun a ha b hb hab => ?_⟩
      · rcases mem_insert.1 hw with rfl | hw
        · rw [Function.update_self]
          refine ⟨heH, hve, fun z hz hze => ?_⟩
          by_contra hzw
          exact disjoint_left.1 hed hze (mem_union_left _ (mem_erase.2 ⟨hzw, hz⟩))
        · rw [Function.update_of_ne (hne w hw)]
          exact h1 w hw
      · rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · rw [Function.update_self, Function.update_of_ne (hne b hb')]
          exact heT b hb'
        · rw [Function.update_self, Function.update_of_ne (hne a ha')]
          exact (heT a ha').symm
        · rw [Function.update_of_ne (hne a ha'), Function.update_of_ne (hne b hb')]
          exact h2 a ha' b hb' hab
  obtain ⟨h, h1, h2⟩ := greedy S Subset.rfl
  apply hm
  have hinj : Set.InjOn h S := by
    intro a ha b hb hab
    have h3 := (h1 a ha).2.1
    rw [hab] at h3
    exact (h1 b hb).2.2 a ha h3
  refine ⟨S.image h, fun e he => ?_, by rw [card_image_of_injOn hinj, hSc], ?_⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    exact (h1 v hv).1
  · intro a ha b hb hab
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (mem_coe.1 ha)
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact h2 v hv w hw fun h' => hab (h' ▸ rfl)

/-- **Lemma 2** (core and cleaned vertex set). -/
theorem lemma2 (hr : 3 ≤ r) (hs : 1 ≤ s) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) →
      ¬HasMatching H (s + 1) → (lam + γ) * n.choose (r - 1) ≤ H.card →
      ∃ A C : Finset (Fin n), A.card = s ∧ Disjoint A C ∧
        γ / (4 * s) * (n : ℝ) ^ (r - 1) ≤ (C.card : ℝ) ^ (r - 1) ∧
        (lam + γ / 2) * C.card.choose (r - 1)
          ≤ ∑ e ∈ C.powersetCard (r - 1), (degA H A e : ℝ) ∧
        ∀ v ∈ C, (lam + γ / 2) * (C.card - 1).choose (r - 2)
          < ∑ e ∈ (C.powersetCard (r - 1)).filter (fun e => v ∈ e), (degA H A e : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hfac : (0 : ℝ) < (r - 1).factorial := by exact_mod_cast (r - 1).factorial_pos
  set ε : ℝ := γ / (40 * r * s * (r - 1).factorial) with hε
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hε0 : 0 < ε := by positivity
  have hsub := (Filter.tendsto_sub_atTop_nat s).eventually
    (eventually_le_choose (r - 1) (show (0 : ℝ) < 1 / 24 by norm_num))
  set η' : ℝ := 1 / (24 * r) with hη'
  have hη'0 : 0 < η' := by positivity
  filter_upwards [hsub, eventually_le_choose (r - 1) (show (0 : ℝ) < 1 / 2 by norm_num),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      ((((r + 1) * (s + 1) : ℕ) : ℝ) / ε),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((s : ℝ) / η'),
    eventually_mul_le_pow ((s : ℝ) * s * (20 * (r - 1).factorial) / γ) (r - 2),
    eventually_ge_atTop (s + 1)] with n hn1 hn2 hn3 hn4 hn5 hns
  intro H hH hm hHc
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hCn : (n : ℝ) ^ (r - 1) ≤ 2 * (r - 1).factorial * n.choose (r - 1) := by
    rw [div_le_iff₀ hfac] at hn2
    linarith only [hn2]
  set Cn : ℝ := (n.choose (r - 1) : ℝ) with hCnd
  have hCn0 : 0 ≤ Cn := by positivity
  -- the vertices of large degree
  have hhigh := card_high_le (s := s) hr hH hm (ε := ε) (by
    rw [div_lt_iff₀ hε0] at hn3
    linarith only [hn3]) hn0
  set Hi := univ.filter fun v => ε * (n : ℝ) ^ (r - 1) ≤ ((H.filter fun e => v ∈ e).card : ℝ)
    with hHi
  obtain ⟨A, hHiA, hAc⟩ := exists_superset_card_eq hhigh (by rw [Fintype.card_fin]; omega)
  set C := univ \ A with hC
  have hAC : Disjoint A C := disjoint_sdiff
  have hCc : C.card = n - s := by
    rw [hC, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hAc]
  -- edges inside `C`
  have h1 : ((H.filter fun e => e ⊆ C).card : ℝ) ≤ γ / 10 * Cn := by
    set HC := H.filter fun e => e ⊆ C with hHC
    have hm' : ¬HasMatching HC (s + 1) := fun ⟨M, hM, h⟩ =>
      hm ⟨M, hM.trans (filter_subset _ _), h⟩
    obtain ⟨X, hX, hcov⟩ := exists_cover (F := HC) (j := r) (m := s + 1)
      (fun f hf => (hH f (mem_filter.1 hf).1).le) hm'
    have h2 : HC ⊆ (X ∩ C).biUnion fun v => H.filter fun e => v ∈ e := by
      intro e he
      obtain ⟨heH, heC⟩ := mem_filter.1 he
      have hne : e.Nonempty := by rw [← card_pos, hH e heH]; omega
      obtain ⟨v, hv, hvX⟩ := not_disjoint_iff.1 (hcov e he hne)
      exact mem_biUnion.2 ⟨v, mem_inter.2 ⟨hvX, heC hv⟩, mem_filter.2 ⟨heH, hv⟩⟩
    have h3 := (Nat.cast_le (α := ℝ)).2 ((card_le_card h2).trans card_biUnion_le)
    rw [Nat.cast_sum] at h3
    have h4 : ∀ v ∈ X ∩ C, ((H.filter fun e => v ∈ e).card : ℝ) ≤ ε * (n : ℝ) ^ (r - 1) := by
      intro v hv
      have hvA : v ∉ A := (mem_sdiff.1 (mem_inter.1 hv).2).2
      by_contra h
      exact hvA (hHiA (mem_filter.2 ⟨mem_univ _, (not_le.1 h).le⟩))
    have h5 := h3.trans (sum_le_card_nsmul _ _ _ h4)
    rw [nsmul_eq_mul] at h5
    have h6 : ((X ∩ C).card : ℝ) ≤ 2 * r * s := by
      have : (X ∩ C).card ≤ r * (s + 1) := (card_le_card inter_subset_left).trans hX
      have h7 : r * (s + 1) ≤ 2 * r * s := by
        have := Nat.mul_le_mul_left r (show s + 1 ≤ 2 * s by omega)
        linarith only [this]
      exact_mod_cast this.trans h7
    have h8 := mul_le_mul_of_nonneg_right h6
      (show (0 : ℝ) ≤ ε * (n : ℝ) ^ (r - 1) by positivity)
    have e : 2 * r * s * (ε * (n : ℝ) ^ (r - 1))
        = γ / (20 * (r - 1).factorial) * (n : ℝ) ^ (r - 1) := by
      rw [hε]; field_simp; ring
    have h9 := mul_le_mul_of_nonneg_left hCn
      (show 0 ≤ γ / (20 * (r - 1).factorial) by positivity)
    have e' : γ / (20 * (r - 1).factorial) * (2 * (r - 1).factorial * Cn) = γ / 10 * Cn := by
      field_simp; ring
    linarith only [h5, h8, e, h9, e']
  -- edges meeting `A` twice
  set H2 := H.filter fun e => 2 ≤ (e ∩ A).card with hH2
  have h2 : (H2.card : ℝ) ≤ γ / 10 * Cn := by
    have h3 : H2 ⊆ (A ×ˢ A).biUnion fun p =>
        H.filter fun e => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin n)) ⊆ e := by
      intro e he
      obtain ⟨heH, h⟩ := mem_filter.1 he
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h
      rw [mem_inter] at ha hb
      exact mem_biUnion.2 ⟨(a, b), mem_product.2 ⟨ha.2, hb.2⟩,
        mem_filter.2 ⟨heH, hab, by simp [insert_subset_iff, ha.1, hb.1]⟩⟩
    have h4 : H2.card ≤ s * s * n ^ (r - 2) := by
      refine (card_le_card h3).trans ?_
      have := card_biUnion_le_card_mul (A ×ˢ A) (fun p => H.filter fun e =>
        p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin n)) ⊆ e) (n ^ (r - 2)) fun p _ => by
        by_cases hp : p.1 = p.2
        · simp [hp]
        have := card_superset_le (F := H) (S := univ) (T := {p.1, p.2}) (j := r) (n := n)
          (fun f _ => subset_univ f) hH (by simp)
        rw [card_pair hp] at this
        exact (card_le_card fun e he => by
          rw [mem_filter] at he ⊢
          exact ⟨he.1, he.2.2⟩).trans this
      rwa [card_product, hAc] at this
    have h5 := (Nat.cast_le (α := ℝ)).2 h4
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h5
    rw [show r - 2 + 1 = r - 1 by omega] at hn5
    have h6 := hn5.trans hCn
    have e : (s : ℝ) * s * (20 * (r - 1).factorial) / γ * (n : ℝ) ^ (r - 2)
        = (20 * (r - 1).factorial / γ) * (s * s * (n : ℝ) ^ (r - 2)) := by ring
    have e' : 2 * (r - 1).factorial * Cn = (20 * (r - 1).factorial / γ) * (γ / 10 * Cn) := by
      field_simp; ring
    rw [e, e'] at h6
    exact h5.trans (le_of_mul_le_mul_left h6 (by positivity))
  -- the remaining edges meet `A` once
  have h3 : H.card ≤ (H.filter fun e => e ⊆ C).card + H2.card
      + ∑ a ∈ A, (linkIn r H C a).card := by
    have h4 : H ⊆ (H.filter fun e => e ⊆ C) ∪ H2
        ∪ A.biUnion fun a => (linkIn r H C a).image (insert a) := by
      intro e he
      by_cases hC' : e ⊆ C
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨he, hC'⟩))
      by_cases h2' : 2 ≤ (e ∩ A).card
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨he, h2'⟩))
      refine mem_union_right _ ?_
      obtain ⟨a, hae, haC⟩ := not_subset.1 hC'
      have haA : a ∈ A := by
        by_contra h
        exact haC (mem_sdiff.2 ⟨mem_univ _, h⟩)
      refine mem_biUnion.2 ⟨a, haA, mem_image.2 ⟨e.erase a, ?_, insert_erase hae⟩⟩
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨fun z hz => ?_, ?_⟩, by rwa [insert_erase hae]⟩
      · rw [mem_erase] at hz
        refine mem_sdiff.2 ⟨mem_univ _, fun hzA => h2' ?_⟩
        exact one_lt_card.2 ⟨z, mem_inter.2 ⟨hz.2, hzA⟩, a, mem_inter.2 ⟨hae, haA⟩, hz.1⟩
      · rw [card_erase_of_mem hae, hH e he]
    refine (card_le_card h4).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) ?_))
    exact card_biUnion_le.trans (sum_le_sum fun a _ => card_image_le)
  have hsum : ∀ D : Finset (Fin n), D ⊆ C →
      ∑ e ∈ D.powersetCard (r - 1), degA H A e = ∑ a ∈ A, (linkIn r H D a).card := by
    intro D _
    simp only [degA, linkIn, card_filter]
    exact sum_comm
  have h4 : (lam + 4 * γ / 5) * Cn ≤ ∑ e ∈ C.powersetCard (r - 1), (degA H A e : ℝ) := by
    have h5 := (Nat.cast_le (α := ℝ)).2 h3
    rw [← hsum C Subset.rfl] at h5
    push_cast only [Nat.cast_add, Nat.cast_sum] at h5
    linarith only [h5, h1, h2, hHc]
  -- the excess and its maximisation
  set Φ : Finset (Fin n) → ℝ := fun D =>
    ∑ e ∈ D.powersetCard (r - 1), (degA H A e : ℝ) - (lam + γ / 2) * D.card.choose (r - 1)
    with hΦ
  obtain ⟨D0, hD0, hmax⟩ := exists_max_image C.powerset Φ ⟨C, mem_powerset_self _⟩
  obtain ⟨D, hD, hmin⟩ := exists_min_image (C.powerset.filter fun D => Φ D = Φ D0) card
    ⟨D0, mem_filter.2 ⟨hD0, rfl⟩⟩
  obtain ⟨hDC, hDΦ⟩ := mem_filter.1 hD
  rw [mem_powerset] at hDC
  have hCC : (C.card.choose (r - 1) : ℝ) ≤ Cn := by
    rw [hCnd, hCc]; exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le n s)
  have hΦC : 3 * γ / 10 * C.card.choose (r - 1) ≤ Φ C := by
    have h5 := mul_le_mul_of_nonneg_left hCC (show 0 ≤ lam + 4 * γ / 5 by positivity)
    simp only [hΦ]
    linarith only [h4, h5]
  have hΦD : 3 * γ / 10 * C.card.choose (r - 1) ≤ Φ D := by
    rw [hDΦ]; exact hΦC.trans (hmax C (mem_powerset_self _))
  have hDsum : (lam + γ / 2) * D.card.choose (r - 1) + Φ D
      = ∑ e ∈ D.powersetCard (r - 1), (degA H A e : ℝ) := by simp only [hΦ]; ring
  have hΦ0 : 0 ≤ Φ D := le_trans (by positivity) hΦD
  refine ⟨A, D, hAc, disjoint_of_subset_right hDC hAC, ?_, by linarith only [hDsum, hΦ0],
    fun v hv => ?_⟩
  · -- the size of `D`
    have h5 : Φ D ≤ s * D.card.choose (r - 1) := by
      have h6 : ∑ e ∈ D.powersetCard (r - 1), (degA H A e : ℝ)
          ≤ s * D.card.choose (r - 1) := by
        have := sum_le_card_nsmul (D.powersetCard (r - 1)) (fun e => (degA H A e : ℝ)) s
          fun e _ => by exact_mod_cast (card_filter_le _ _).trans hAc.le
        rwa [card_powersetCard, nsmul_eq_mul, mul_comm] at this
      have h7 : (0 : ℝ) ≤ (lam + γ / 2) * D.card.choose (r - 1) := by positivity
      linarith only [h6, h7, hDsum]
    have h6 : (D.card.choose (r - 1) : ℝ) ≤ (D.card : ℝ) ^ (r - 1) / (r - 1).factorial :=
      Nat.choose_le_pow_div _ _
    have h7 : (1 - 1 / 24) * ((n - s : ℕ) : ℝ) ^ (r - 1) / (r - 1).factorial
        ≤ C.card.choose (r - 1) := by
      rw [hCc]; exact hn1
    have h8 : (1 - 1 / 24) * (n : ℝ) ^ (r - 1) ≤ ((n - s : ℕ) : ℝ) ^ (r - 1) := by
      have h9 : (s : ℝ) ≤ η' * n := by
        rw [div_le_iff₀ hη'0] at hn4; linarith only [hn4]
      have h10 : (1 - η') * n ≤ ((n - s : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; linarith only [h9]
      have hη'1 : η' ≤ 1 := by
        rw [hη', div_le_one (by positivity)]
        have : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
        linarith only [this]
      have h11 : (1 : ℝ) - 1 / 24 ≤ (1 - η') ^ (r - 1) := by
        have h12 := one_add_mul_le_pow (a := -η') (by linarith only [hη'1]) (r - 1)
        rw [← sub_eq_add_neg] at h12
        have h13 : ((r - 1 : ℕ) : ℝ) * η' ≤ 1 / 24 := by
          have h14 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
          refine (mul_le_mul_of_nonneg_right h14 hη'0.le).trans (le_of_eq ?_)
          rw [hη']; field_simp
        linarith only [h12, h13]
      refine (mul_le_mul_of_nonneg_right h11 (by positivity)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith only [hη'1]) hnR.le) h10 _
    have h9 : 3 * γ / 10 * ((1 - 1 / 24) * ((1 - 1 / 24) * (n : ℝ) ^ (r - 1)))
        ≤ s * (D.card : ℝ) ^ (r - 1) := by
      have h10 : 3 * γ / 10 * ((1 - 1 / 24) * ((n - s : ℕ) : ℝ) ^ (r - 1) / (r - 1).factorial)
          ≤ s * ((D.card : ℝ) ^ (r - 1) / (r - 1).factorial) :=
        (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (hΦD.trans (h5.trans
          (mul_le_mul_of_nonneg_left h6 hsR.le)))
      rw [← mul_div_assoc, ← mul_div_assoc,
        div_le_div_iff_of_pos_right hfac] at h10
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h10
      exact mul_le_mul_of_nonneg_left h8 (by norm_num)
    have h11 : γ / (4 * s) * (n : ℝ) ^ (r - 1) * s = γ / 4 * (n : ℝ) ^ (r - 1) := by
      field_simp
    have h12 : (0 : ℝ) ≤ γ * (n : ℝ) ^ (r - 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hsR
    linarith only [h9, h11, h12]
  · -- the minimum weighted degree
    have hDv : (D.erase v) ⊆ C := (erase_subset _ _).trans hDC
    have hlt : Φ (D.erase v) < Φ D := by
      refine lt_of_le_of_ne (hDΦ ▸ hmax _ (mem_powerset.2 hDv)) fun h => ?_
      have := hmin (D.erase v) (mem_filter.2 ⟨mem_powerset.2 hDv, h.trans hDΦ⟩)
      exact absurd this (not_le.2 (card_erase_lt_of_mem hv))
    have hsplit : (D.powersetCard (r - 1)).filter (fun e => v ∉ e)
        = (D.erase v).powersetCard (r - 1) := by
      ext e
      simp only [mem_filter, mem_powersetCard, subset_erase]
      tauto
    have h5 := sum_filter_add_sum_filter_not (D.powersetCard (r - 1)) (fun e => v ∈ e)
      (fun e => (degA H A e : ℝ))
    rw [hsplit] at h5
    have h6 : (D.card.choose (r - 1) : ℝ)
        = (D.card - 1).choose (r - 2) + (D.card - 1).choose (r - 1) := by
      have hDc : 1 ≤ D.card := card_pos.2 ⟨v, hv⟩
      have := Nat.choose_succ_succ' (D.card - 1) (r - 2)
      rw [show D.card - 1 + 1 = D.card by omega, show r - 2 + 1 = r - 1 by omega] at this
      exact_mod_cast this
    simp only [hΦ, card_erase_of_mem hv, h6] at hlt
    linarith only [hlt, h5]

end Core

/-! ### Theorem 1 and Corollary 2 -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {r k : ℕ}

/-- **Upper bound of Theorem 1**: `ex_r(n, {G^r, M_{s+1}^r}) ≤ f_{m*(G)}(n, s) + o(n^{r-1})`. -/
theorem upper_bound (hr : 3 ≤ r) (hk : r < k) (hχ : G.chromaticNumber = k) :
    ∃ s0 : ℕ, ∀ s ≥ s0, ∀ γ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (exNumber G r s n : ℝ) ≤ fval k r (mStar G k) s n + γ * (n : ℝ) ^ (r - 1) := by
  obtain ⟨U, hU, col, hcol, i1, i2, hi, hμ⟩ := mStar_nonempty (G := G) (by omega) hχ
  have hμ1 : 1 ≤ between G U col i1 i2 :=
    hμ ▸ (one_le_mPrime (by omega) hχ).trans (mPrime_le_mStar (by omega) hχ)
  have hUne : U.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have hC : G.Colorable (k - 1) :=
      ⟨SimpleGraph.Coloring.mk col fun {x y} hxy =>
        hcol x y (by simp [h]) (by simp [h]) hxy⟩
    have := hC.chromaticNumber_le
    rw [hχ] at this
    have : k ≤ k - 1 := by exact_mod_cast this
    omega
  obtain ⟨s1, hlink⟩ := link_upper (G := G) hr hk hU hUne col hcol hi hμ1
  rw [hμ] at hlink hμ1
  set μ := mStar G k with hμd
  refine ⟨s1 + μ + 1, fun s hs γ hγ => ?_⟩
  have hβ := bet_pos hr hk
  have hβ1 := bet_le_one hr hk
  set β := bet r k with hβd
  have hs1 : 1 ≤ s := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ1
  have hμs : (μ : ℝ) ≤ s := by exact_mod_cast (show μ ≤ s by omega)
  set lam : ℝ := (μ : ℝ) - 1 + (s - μ + 1) * β with hlam
  have hsμ : (0 : ℝ) ≤ s - μ + 1 := by linarith only [hμs]
  have hlam0 : 0 ≤ lam := by
    have := mul_nonneg hsμ hβ.le
    linarith only [this, hμR, hlam]
  have hlamβ : (s : ℝ) * β ≤ lam := by
    have h1 := mul_nonneg (show 0 ≤ (μ : ℝ) - 1 by linarith only [hμR]) (sub_nonneg.2 hβ1)
    linarith only [h1, hlam]
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hlink s (by omega) (γ / 2) (half_pos hγ))
  filter_upwards [lemma2 (s := s) hr hs1 hlam0 hγ,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((N0 : ℝ) ^ (r - 1) * (4 * s) / γ),
    eventually_ge_atTop 1] with n h2 hbig hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hfm : 0 ≤ lam * n.choose (r - 1) := mul_nonneg hlam0 (Nat.cast_nonneg _)
  -- `λ C(n, r-1) ≤ f_{m*}(n, s)`
  have hle : lam * n.choose (r - 1) ≤ fval k r μ s n := by
    have h1 : β * n.choose (r - 1)
        ≤ (k - 2).choose (r - 1) * ((n : ℝ) / (k - 2 : ℕ)) ^ (r - 1) := by
      have h3 := Nat.choose_le_pow_div (α := ℝ) (r - 1) n
      refine (mul_le_mul_of_nonneg_left h3 hβ.le).trans (le_of_eq ?_)
      have h4 : ((r - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (r - 1).factorial_ne_zero
      rw [hβd, bet, div_pow]
      field_simp
    have h5 := mul_le_mul_of_nonneg_left h1 hsμ
    unfold fval
    linarith only [h5, hlam]
  have key : ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) → ¬HasExpansion G r H →
      ¬HasMatching H (s + 1) → (H.card : ℝ) ≤ fval k r μ s n + γ * (n : ℝ) ^ (r - 1) := by
    intro H hH hfree hm
    by_contra hcon
    rw [not_le] at hcon
    have hHc : (lam + γ) * n.choose (r - 1) ≤ H.card := by
      have h1 : (n.choose (r - 1) : ℝ) ≤ (n : ℝ) ^ (r - 1) := by
        exact_mod_cast Nat.choose_le_pow n (r - 1)
      have h3 := mul_le_mul_of_nonneg_left h1 hγ.le
      linarith only [h3, hle, hcon]
    obtain ⟨A, C, hAc, hAC, hCc, htot, hdeg⟩ := h2 H hH hm hHc
    have hNN0 : N0 ≤ C.card := by
      have h1 : (N0 : ℝ) ^ (r - 1) ≤ (C.card : ℝ) ^ (r - 1) := by
        refine le_trans ?_ hCc
        rw [div_le_iff₀ hγ] at hbig
        have h3 : (n : ℝ) ≤ (n : ℝ) ^ (r - 1) := le_self_pow₀ hnR (by omega)
        have h4 := mul_le_mul_of_nonneg_right h3 hγ.le
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith only [hbig, h4]
      have h5 := (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (show r - 1 ≠ 0 by omega)).1 h1
      exact_mod_cast h5
    -- the link system on `C`
    set ι : ↥C ↪ Fin n := Function.Embedding.subtype _ with hι
    have eA : Fin s ≃ A := (equivFinOfCardEq hAc).symm
    let L : Fin s → Finset (Finset ↥C) := fun a =>
      (univ.powersetCard (r - 1)).filter fun e => insert (eA a : Fin n) (e.map ι) ∈ H
    have hmapC : (univ : Finset ↥C).map ι = C := by
      ext x
      simp [hι]
    have hpow : C.powersetCard (r - 1)
        = ((univ : Finset ↥C).powersetCard (r - 1)).map (mapEmbedding ι).toEmbedding := by
      rw [← powersetCard_map, hmapC]
    have hdg : ∀ e ∈ (univ : Finset ↥C).powersetCard (r - 1), dg L e = degA H A (e.map ι) := by
      intro e he
      unfold dg degA
      refine card_bij (fun a _ => (eA a : Fin n)) (fun a ha => ?_) (fun a _ b _ h => ?_)
        fun b hb => ?_
      · exact mem_filter.2 ⟨(eA a).2, (mem_filter.1 (mem_filter.1 ha).2).2⟩
      · exact eA.injective (Subtype.ext h)
      · obtain ⟨hbA, hbH⟩ := mem_filter.1 hb
        have h1 : (eA (eA.symm ⟨b, hbA⟩) : Fin n) = b := by rw [eA.apply_symm_apply]
        exact ⟨eA.symm ⟨b, hbA⟩, mem_filter.2 ⟨mem_univ _,
          mem_filter.2 ⟨he, by rw [h1]; exact hbH⟩⟩, h1⟩
    have hcard : Fintype.card ↥C = C.card := Fintype.card_coe C
    refine hN0 C.card hNN0 ↥C hcard L (fun a e he => ?_) (fun hexp => ?_) ?_ fun v => ?_
    · exact (mem_powersetCard.1 (mem_filter.1 he).1).2
    · -- an expansion in the link system is one in `H`
      let g : Fin s ⊕ ↥C ↪ Fin n := ⟨Sum.elim (fun a => (eA a : Fin n)) ι, by
        refine Function.Injective.sumElim (fun a b h => eA.injective (Subtype.ext h))
          ι.injective fun a x h => ?_
        have hx : (x : Fin n) ∈ C := x.2
        exact disjoint_left.1 hAC (eA a).2 (h ▸ hx)⟩
      refine hfree (hexp.map G g fun e he => ?_)
      obtain ⟨a, -, ha⟩ := mem_biUnion.1 he
      obtain ⟨f, hf, rfl⟩ := mem_image.1 ha
      have h1 : (insert (Sum.inl a) (f.map Function.Embedding.inr)).map g
          = insert (eA a : Fin n) (f.map ι) := by
        rw [map_insert, map_map]
        rfl
      rw [h1]
      exact (mem_filter.1 hf).2
    · have h1 : ∑ e ∈ (univ : Finset ↥C).powersetCard (r - 1), (dg L e : ℝ)
          = ∑ e ∈ C.powersetCard (r - 1), (degA H A e : ℝ) := by
        rw [hpow, sum_map]
        exact sum_congr rfl fun e he => by rw [hdg e he]; rfl
      rw [h1]
      exact htot
    · have h1 : (wd r L v : ℝ)
          = ∑ e ∈ (C.powersetCard (r - 1)).filter (fun e => (v : Fin n) ∈ e),
              (degA H A e : ℝ) := by
        rw [hpow, filter_map, sum_map, wd, Nat.cast_sum]
        refine sum_congr (filter_congr fun e _ => ?_) fun e he => ?_
        · exact (mem_map' ι).symm
        · rw [hdg e (mem_filter.1 he).1]; rfl
      rw [h1]
      have h3 := hdeg v v.2
      have h4 := mul_le_mul_of_nonneg_right (show (s : ℝ) * β ≤ lam + γ / 2 by
        linarith only [hlamβ, hγ]) (Nat.cast_nonneg ((C.card - 1).choose (r - 2)))
      exact h4.trans h3.le
  -- conclude for the extremal number
  have hB : 0 ≤ fval k r μ s n + γ * (n : ℝ) ^ (r - 1) := by
    have : 0 ≤ γ * (n : ℝ) ^ (r - 1) := by positivity
    linarith only [this, hfm, hle]
  have h1 : exNumber G r s n ≤ ⌊fval k r μ s n + γ * (n : ℝ) ^ (r - 1)⌋₊ := by
    classical
    unfold exNumber
    refine Finset.sup_le fun H hH => Nat.le_floor ?_
    rw [mem_filter, mem_powerset] at hH
    exact key H (fun e he => (mem_powersetCard.1 (hH.1 he)).2) hH.2.1 hH.2.2
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le hB)

/-- **Theorem 1.** For `χ(G) = k > r ≥ 3` there is `s0` such that for every fixed `s ≥ s0`,
`f_{m'(G)}(n,s) - o(n^{r-1}) ≤ ex_r(n, {G^r, M_{s+1}^r}) ≤ f_{m*(G)}(n,s) + o(n^{r-1})`. -/
theorem theorem1 (hr : 3 ≤ r) (hk : r < k) (hχ : G.chromaticNumber = k) :
    ∃ s0 : ℕ, ∀ s ≥ s0, ∀ γ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      fval k r (mPrime G k) s n - γ * (n : ℝ) ^ (r - 1) ≤ exNumber G r s n ∧
      (exNumber G r s n : ℝ) ≤ fval k r (mStar G k) s n + γ * (n : ℝ) ^ (r - 1) := by
  obtain ⟨s1, h⟩ := upper_bound (G := G) hr hk hχ
  refine ⟨s1 + mPrime G k, fun s hs γ hγ => ?_⟩
  exact (lower_bound G hr hk hχ (by omega) hγ).and (h s (by omega) γ hγ)

/-- **Corollary 2** (Gerbner–Tompkins–Zhou, Conjecture 4.4). If some independent `U` has
`χ(G - U) = k - 1` and a proper `(k-1)`-colouring of `G - U` with exactly `m'(G)` edges between two
classes, then `ex_r(n, {G^r, M_{s+1}^r}) = f_{m'(G)}(n,s) + o(n^{r-1})`. -/
theorem conjecture_4_4 (hr : 3 ≤ r) (hk : r < k) (hχ : G.chromaticNumber = k)
    (hyp : ∃ U : Finset V, G.IsIndepSet U ∧ (G.induce (↑U)ᶜ).chromaticNumber = (k - 1 : ℕ) ∧
      ∃ col : V → Fin (k - 1), ProperOff G U col ∧
        ∃ i j, i ≠ j ∧ between G U col i j = mPrime G k) :
    ∃ s0 : ℕ, ∀ s ≥ s0,
      (fun n : ℕ => (exNumber G r s n : ℝ) - fval k r (mPrime G k) s n)
        =o[atTop] fun n : ℕ => (n : ℝ) ^ (r - 1) := by
  have heq : mStar G k = mPrime G k := by
    obtain ⟨U, hU, -, col, hcol, i, j, hij, h⟩ := hyp
    refine le_antisymm ?_ (mPrime_le_mStar (by omega) hχ)
    exact Nat.sInf_le ⟨U, hU, col, hcol, i, j, hij, by convert h⟩
  obtain ⟨s0, h⟩ := theorem1 (G := G) hr hk hχ
  refine ⟨s0, fun s hs => Asymptotics.isLittleO_iff.2 fun γ hγ => ?_⟩
  filter_upwards [h s hs γ hγ] with n hn
  rw [heq] at hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le]
  exact ⟨by linarith only [hn.1], by linarith only [hn.2]⟩

end GtzExpansionMatching
