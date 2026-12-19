import Conjectures.DaviesKangOccupancy.Variance
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Davies–Kang occupancy: correlation on a bipartite graph (`SQUARES.md`, section 1)
-/

open Finset
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace DaviesKangOccupancy

universe u

variable {V : Type u} [Fintype V]

theorem wt_eq_prod_ite (x : V → ℝ) (I : Finset V) :
    wt x I = ∏ v, if v ∈ I then x v else 1 := by
  rw [wt, prod_ite_mem, univ_inter]

theorem wt_tw_mul (x : V → ℝ) (A B : Finset V) :
    wt x (symmDiff A U) * wt x (symmDiff B U) =
      wt x (symmDiff (A ∩ B) U) * wt x (symmDiff (A ∪ B) U) := by
  simp only [wt_eq_prod_ite, ← prod_mul_distrib]
  apply prod_congr rfl; intro v _
  by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> by_cases hV : v ∈ U <;>
    simp [mem_symmDiff, hA, hB, hV]

/-- number of selected vertices in `N`. -/
def cntN (N I : Finset V) : ℝ := ∑ j ∈ N, if j ∈ I then (1 : ℝ) else 0

/-- some vertex of `N` is selected. -/
def hitN (N I : Finset V) : ℝ := if ∃ j ∈ N, j ∈ I then 1 else 0

/-- some vertex of `N` other than `j` is selected. -/
def othN (N : Finset V) (j : V) (I : Finset V) : ℝ := if ∃ k ∈ N, k ≠ j ∧ k ∈ I then 1 else 0

theorem cnt_ge_hit (N I : Finset V) : hitN N I ≤ cntN N I := by
  unfold hitN cntN
  by_cases hQ : ∃ j ∈ N, j ∈ I
  · obtain ⟨k, hkN, hkI⟩ := hQ
    rw [if_pos ⟨k, hkN, hkI⟩]
    have := single_le_sum (f := fun j => if j ∈ I then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) hkN
    simpa [hkI] using this
  · rw [if_neg hQ]; exact sum_nonneg fun j _ => by split_ifs <;> norm_num

theorem count_two (N I : Finset V) :
    ∑ j ∈ N, (if j ∈ I then (1 : ℝ) else 0) * othN N j I ≤ 2 * (cntN N I - hitN N I) := by
  unfold othN cntN hitN
  have hL : ∑ j ∈ N, (if j ∈ I then (1 : ℝ) else 0) = ((N.filter (· ∈ I)).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  by_cases h : ∃ j ∈ N, j ∈ I
  · obtain ⟨j0, hj0N, hj0I⟩ := h
    rw [if_pos ⟨j0, hj0N, hj0I⟩]
    by_cases h2 : ∃ j1 ∈ N, j1 ≠ j0 ∧ j1 ∈ I
    · obtain ⟨j1, hj1N, hj1, hj1I⟩ := h2
      have hle : ∑ j ∈ N, (if j ∈ I then (1 : ℝ) else 0) *
          (if ∃ k ∈ N, k ≠ j ∧ k ∈ I then 1 else 0) ≤ ∑ j ∈ N, (if j ∈ I then (1 : ℝ) else 0) :=
        sum_le_sum fun j _ => by split_ifs <;> norm_num
      have h2le : (2 : ℝ) ≤ ∑ j ∈ N, (if j ∈ I then (1 : ℝ) else 0) := by
        rw [hL]
        have : ({j0, j1} : Finset V) ⊆ N.filter (· ∈ I) := by
          intro v hv
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact mem_filter.2 ⟨hj0N, hj0I⟩
          · exact mem_filter.2 ⟨hj1N, hj1I⟩
        have hc := card_le_card this
        rw [card_pair (Ne.symm hj1)] at hc
        exact_mod_cast hc
      linarith
    · push Not at h2
      have hzero : ∑ j ∈ N, (if j ∈ I then (1 : ℝ) else 0) *
          (if ∃ k ∈ N, k ≠ j ∧ k ∈ I then 1 else 0) = 0 := by
        apply sum_eq_zero; intro j hjN
        by_cases hjI : j ∈ I
        · have : ¬ ∃ k ∈ N, k ≠ j ∧ k ∈ I := by
            rintro ⟨k, hkN, hkj, hkI⟩
            by_cases hj : j = j0
            · subst hj; exact h2 k hkN hkj hkI
            · exact h2 j hjN hj hjI
          rw [if_neg this, mul_zero]
        · rw [if_neg hjI, zero_mul]
      have h1le : (1 : ℝ) ≤ ∑ j ∈ N, (if j ∈ I then (1 : ℝ) else 0) := by
        rw [hL]
        have : 0 < (N.filter (· ∈ I)).card := card_pos.2 ⟨j0, mem_filter.2 ⟨hj0N, hj0I⟩⟩
        exact_mod_cast this
      linarith
  · rw [if_neg h]
    have : ∀ j ∈ N, j ∉ I := fun j hj hjI => h ⟨j, hj, hjI⟩
    rw [sum_eq_zero (fun j hj => by rw [if_neg (this j hj)]; ring),
      sum_eq_zero (fun j hj => by rw [if_neg (this j hj)])]
    norm_num

theorem S_ind_mem (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    S G x (fun _ => True) (fun I => if v ∈ I then 1 else 0) = x v * Zv G x v := by
  rw [← S_mem, S_def, S_def]
  apply sum_congr rfl; intro I _
  by_cases h1 : Indep G I <;> by_cases h2 : v ∈ I <;> simp [h1, h2]

theorem rho_bound {Z Zi Zj xi xj P : ℝ} (hZ : 0 < Z) (hZj : 0 ≤ Zj) (hxj : 0 ≤ xj)
    (hord : Zj / Z < Zi / Z) (hP : 0 ≤ P)
    (h : xj * Zj * ((Z - Zi - xi * Zi) - xj * Zj) ≤ Z * P) :
    xj * (Zj / Z) * max 0 (1 - (1 + xj) * (Zi / Z) - xi * (Zi / Z)) ≤ P / Z := by
  generalize hai : Zi / Z = ai at hord ⊢
  generalize haj : Zj / Z = aj at hord ⊢
  have e1 : Zi = ai * Z := by rw [← hai]; field_simp
  have e2 : Zj = aj * Z := by rw [← haj]; field_simp
  subst e1 e2
  have haj0 : 0 ≤ aj := by
    by_contra hn; push Not at hn; nlinarith
  have hPZ : 0 ≤ P / Z := div_nonneg hP hZ.le
  rcases le_total (1 - (1 + xj) * ai - xi * ai) 0 with hm | hm
  · rw [max_eq_left hm, mul_zero]; exact hPZ
  · rw [max_eq_right hm]
    have h' : xj * aj * ((1 - ai - xi * ai) - xj * aj) ≤ P / Z := by
      rw [le_div_iff₀ hZ]
      have : xj * (aj * Z) * (Z - ai * Z - xi * (ai * Z) - xj * (aj * Z)) =
          Z * (xj * aj * ((1 - ai - xi * ai) - xj * aj) * Z) := by ring
      nlinarith
    have : xj * aj * (xj * aj) ≤ xj * aj * (xj * ai) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hord.le hxj) (mul_nonneg hxj haj0)
    nlinarith

section bip

variable {G : SimpleGraph V} {U : Finset V} (hU : ∀ i j, G.Adj i j → (i ∈ U ↔ j ∉ U))
include hU

theorem indep_tw_iff (J : Finset V) :
    Indep G (symmDiff J U) ↔ ∀ u v, G.Adj u v → u ∈ U → v ∈ J → u ∈ J := by
  constructor
  · intro h u v huv hu hv
    by_contra hJ
    have hvU : v ∉ U := (hU u v huv).1 hu
    exact h u (mem_symmDiff.2 (Or.inr ⟨hu, hJ⟩)) v (mem_symmDiff.2 (Or.inl ⟨hv, hvU⟩)) huv
  · intro h a ha b hb hab
    rw [mem_symmDiff] at ha hb
    by_cases haU : a ∈ U
    · have hbU : b ∉ U := (hU a b hab).1 haU
      have haJ : a ∉ J := by rcases ha with ⟨_, h'⟩ | ⟨_, h'⟩; exact (h' haU).elim; exact h'
      have hbJ : b ∈ J := by rcases hb with ⟨h', _⟩ | ⟨h', _⟩; exact h'; exact (hbU h').elim
      exact haJ (h a b hab haU hbJ)
    · have hbU : b ∈ U := by
        by_contra hbU; exact haU ((hU a b hab).2 hbU)
      have haJ : a ∈ J := by rcases ha with ⟨h', _⟩ | ⟨h', _⟩; exact h'; exact (haU h').elim
      have hbJ : b ∉ J := by rcases hb with ⟨_, h'⟩ | ⟨_, h'⟩; exact (h' hbU).elim; exact h'
      exact hbJ (h b a hab.symm hbU haJ)

/-- **FKG** for the hard-core model on a bipartite graph, in the order that is increasing on the
second part and decreasing on the first. -/
theorem fkg_graph (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (f g : Finset V → ℝ) (hf0 : ∀ I, 0 ≤ f I)
    (hg0 : ∀ I, 0 ≤ g I) (hf : ∀ A B, A ⊆ B → f (symmDiff A U) ≤ f (symmDiff B U))
    (hg : ∀ A B, A ⊆ B → g (symmDiff A U) ≤ g (symmDiff B U)) :
    S G x (fun _ => True) f * S G x (fun _ => True) g ≤
      Z G x * S G x (fun _ => True) (fun I => f I * g I) := by
  set μ : Finset V → ℝ := fun J => if Indep G (symmDiff J U) then wt x (symmDiff J U) else 0
  have hμ0 : 0 ≤ μ := fun J => by
    simp only [μ]; split_ifs
    · exact wt_nonneg hx _
    · exact le_rfl
  have hμ : ∀ A B, μ A * μ B ≤ μ (A ⊓ B) * μ (A ⊔ B) := by
    intro A B
    simp only [μ, inf_eq_inter, sup_eq_union]
    by_cases hA : Indep G (symmDiff A U)
    · by_cases hB : Indep G (symmDiff B U)
      · have hA' := (indep_tw_iff hU A).1 hA
        have hB' := (indep_tw_iff hU B).1 hB
        have h1 : Indep G (symmDiff (A ∩ B) U) := (indep_tw_iff hU _).2 fun u v huv hu hv =>
          mem_inter.2 ⟨hA' u v huv hu (mem_inter.1 hv).1, hB' u v huv hu (mem_inter.1 hv).2⟩
        have h2 : Indep G (symmDiff (A ∪ B) U) := (indep_tw_iff hU _).2 fun u v huv hu hv => by
          rcases mem_union.1 hv with hv | hv
          · exact mem_union.2 (Or.inl (hA' u v huv hu hv))
          · exact mem_union.2 (Or.inr (hB' u v huv hu hv))
        rw [if_pos hA, if_pos hB, if_pos h1, if_pos h2]; exact le_of_eq (wt_tw_mul x A B)
      · rw [if_neg hB, mul_zero]
        exact mul_nonneg (hμ0 (A ∩ B)) (hμ0 (A ∪ B))
    · rw [if_neg hA, zero_mul]
      exact mul_nonneg (hμ0 (A ∩ B)) (hμ0 (A ∪ B))
  have hfm : Monotone (fun J => f (symmDiff J U)) := fun A B h => hf A B h
  have hgm : Monotone (fun J => g (symmDiff J U)) := fun A B h => hg A B h
  have := fkg (fun J => f (symmDiff J U)) (fun J => g (symmDiff J U)) μ hμ0
    (fun J => hf0 _) (fun J => hg0 _) hfm hgm hμ
  -- change of variables `J ↦ J ∆ U`
  let e : Finset V ≃ Finset V :=
    ⟨fun J => symmDiff J U, fun J => symmDiff J U, fun J => symmDiff_symmDiff_cancel_right U J,
      fun J => symmDiff_symmDiff_cancel_right U J⟩
  have hsum : ∀ h : Finset V → ℝ, ∑ J, μ J * h (symmDiff J U) = S G x (fun _ => True) h := by
    intro h
    rw [S_def]
    refine Fintype.sum_equiv e _ _ (fun J => ?_)
    simp only [μ, e, Equiv.coe_fn_mk]
    by_cases hJ : Indep G (symmDiff J U)
    · rw [if_pos hJ, if_pos ⟨hJ, trivial⟩]
    · rw [if_neg hJ, if_neg (fun h => hJ h.1), zero_mul]
  have hZ : ∑ J, μ J = Z G x := by
    have := hsum (fun _ => 1); simp only [mul_one] at this; rw [this]; rfl
  rw [hsum f, hsum g, hZ, hsum (fun I => f I * g I)] at this
  exact this

/-- **Section 1 of the squares lemma**: the identity and the correlation bound (1). -/
theorem sec1 {x : V → ℝ} (hx : ∀ v, 0 < x v)
    (hord : ∀ i j, G.Adj i j → i ∈ U → vac G x j < vac G x i) {i : V} (hi : i ∈ U) :
    ∃ m : ℝ, 0 ≤ m ∧
      ∑ j ∈ univ.filter (G.Adj i), x j * (vac G x i - vac G x j) =
        vac G x i * (1 + sN G x i) - 1 - m ∧
      ∑ j ∈ univ.filter (G.Adj i), (x j * vac G x j) *
        max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i) ≤ 2 * m := by
  set N := univ.filter (G.Adj i) with hN
  have hx0 : ∀ v, 0 ≤ x v := fun v => (hx v).le
  have hZ := Z_pos (G := G) hx0
  have hiN : i ∉ N := by simp [hN]
  have hnb : nb G i = insert i N := by
    ext v; simp [mem_nb, hN, eq_comm]
  have hsN : sN G x i = x i + ∑ j ∈ N, x j := by rw [sN, hnb, sum_insert hiN]
  have hNU : ∀ k ∈ N, k ∉ U := fun k hk => (hU i k (mem_filter.1 hk).2).1 hi
  -- the expectations
  have hSLr : S G x (fun _ => True) (cntN N) = ∑ j ∈ N, x j * Zv G x j := by
    unfold cntN
    rw [S_sum N G x (fun _ => True) (fun j I => if j ∈ I then (1 : ℝ) else 0)]
    exact sum_congr rfl fun j _ => S_ind_mem G x j
  have hSind : S G x (fun _ => True) (hitN N) = Z G x - Zv G x i - x i * Zv G x i := by
    have h1 : Z G x = S G x (fun I => True ∧ ¬ ∃ j ∈ N, j ∈ I) (fun _ => 1) +
        S G x (fun I => True ∧ ∃ j ∈ N, j ∈ I) (fun _ => 1) :=
      S_split G x (fun _ => True) (fun _ => 1) (fun I => ∃ j ∈ N, j ∈ I)
    have h2 := S_split G x (fun I => True ∧ ¬ ∃ j ∈ N, j ∈ I) (fun _ => 1) (fun I => i ∈ I)
    have h3 : S G x (fun I => (True ∧ ¬ ∃ j ∈ N, j ∈ I) ∧ ¬ i ∈ I) (fun _ => 1) = Zv G x i := by
      rw [Zv]
      apply S_congr _ (fun _ _ _ => rfl)
      intro I _
      constructor
      · rintro ⟨⟨_, hQ⟩, hiI⟩
        rw [disjoint_left]
        intro v hvI hvnb
        rw [hnb, mem_insert] at hvnb
        rcases hvnb with rfl | hvN
        · exact hiI hvI
        · exact hQ ⟨v, hvN, hvI⟩
      · intro hd
        refine ⟨⟨trivial, fun ⟨j, hjN, hjI⟩ => ?_⟩, fun hiI => ?_⟩
        · exact disjoint_left.1 hd hjI (by rw [hnb]; exact mem_insert_of_mem hjN)
        · exact disjoint_left.1 hd hiI (self_mem_nb G i)
    have h4 : S G x (fun I => (True ∧ ¬ ∃ j ∈ N, j ∈ I) ∧ i ∈ I) (fun _ => 1) =
        x i * Zv G x i := by
      rw [← S_mem]
      apply S_congr _ (fun _ _ _ => rfl)
      intro I hI
      constructor
      · exact fun h => h.2
      · intro hiI
        refine ⟨⟨trivial, fun ⟨j, hjN, hjI⟩ => ?_⟩, hiI⟩
        exact hI i hiI j hjI (mem_filter.1 hjN).2
    have h5 : S G x (fun _ => True) (hitN N) =
        S G x (fun I => True ∧ ∃ j ∈ N, j ∈ I) (fun _ => 1) := by
      unfold hitN
      rw [S_def, S_def]
      apply sum_congr rfl; intro I _
      by_cases h1 : Indep G I <;> by_cases h2 : ∃ j ∈ N, j ∈ I <;> simp [h1, h2]
    rw [h5]; linarith
  -- correlation for each neighbor
  have hP2 : ∀ j ∈ N, x j * Zv G x j * (S G x (fun _ => True) (hitN N) - x j * Zv G x j) ≤
      Z G x * S G x (fun _ => True) (fun I => (if j ∈ I then (1 : ℝ) else 0) * othN N j I) := by
    intro j hj
    have hjU := hNU j hj
    have hfkg := fkg_graph hU x hx0 (fun I => if j ∈ I then (1 : ℝ) else 0) (othN N j)
      (fun I => by split_ifs <;> norm_num) (fun I => by unfold othN; split_ifs <;> norm_num)
      (fun A B hAB => by
        simp only [mem_symmDiff, hjU, not_false_eq_true, and_true, false_and, or_false]
        split_ifs with h1 h2 <;> first | exact absurd (hAB h1) h2 | norm_num)
      (fun A B hAB => by
        unfold othN
        split_ifs with h1 h2 <;> try norm_num
        obtain ⟨k, hkN, hkj, hk⟩ := h1
        apply h2 ⟨k, hkN, hkj, ?_⟩
        have hkU := hNU k hkN
        rw [mem_symmDiff] at hk ⊢
        rcases hk with ⟨hkA, _⟩ | ⟨hkU', _⟩
        · exact Or.inl ⟨hAB hkA, hkU⟩
        · exact (hkU hkU').elim)
    rw [S_ind_mem] at hfkg
    have hlow : S G x (fun _ => True) (hitN N) - x j * Zv G x j ≤
        S G x (fun _ => True) (othN N j) := by
      rw [← S_ind_mem G x j, ← sub_nonneg, ← S_sub, ← S_sub]
      apply S_nonneg hx0
      intro I _ _
      unfold hitN othN
      by_cases hQ : ∃ j' ∈ N, j' ∈ I
      · obtain ⟨k, hkN, hkI⟩ := hQ
        rw [if_pos (show ∃ j' ∈ N, j' ∈ I from ⟨k, hkN, hkI⟩)]
        by_cases hkj : k = j
        · subst hkj; rw [if_pos hkI]; split_ifs <;> norm_num
        · rw [if_pos (show ∃ k' ∈ N, k' ≠ j ∧ k' ∈ I from ⟨k, hkN, hkj, hkI⟩)]
          split_ifs <;> norm_num
      · rw [if_neg hQ]; split_ifs <;> norm_num
    have h0 : 0 ≤ x j * Zv G x j := mul_nonneg (hx0 j) (le_trans zero_le_one (one_le_Zv hx0 j))
    calc x j * Zv G x j * (S G x (fun _ => True) (hitN N) - x j * Zv G x j)
        ≤ x j * Zv G x j * S G x (fun _ => True) (othN N j) := mul_le_mul_of_nonneg_left hlow h0
      _ ≤ _ := hfkg
  -- summing the correlations
  have hsumP2 : ∑ j ∈ N, S G x (fun _ => True)
      (fun I => (if j ∈ I then (1 : ℝ) else 0) * othN N j I) ≤
      2 * (S G x (fun _ => True) (cntN N) - S G x (fun _ => True) (hitN N)) := by
    rw [← S_sum N G x (fun _ => True) (fun j I => (if j ∈ I then (1 : ℝ) else 0) * othN N j I),
      ← S_sub, ← S_const_mul]
    apply S_mono hx0
    intro I _ _
    exact count_two N I
  have hm0 : 0 ≤ S G x (fun _ => True) (cntN N) - S G x (fun _ => True) (hitN N) := by
    rw [← S_sub]
    apply S_nonneg hx0
    intro I _ _
    linarith [cnt_ge_hit N I]
  refine ⟨(S G x (fun _ => True) (cntN N) - S G x (fun _ => True) (hitN N)) / Z G x,
    div_nonneg hm0 hZ.le, ?_, ?_⟩
  · rw [hSLr, hSind, hsN]
    simp only [vac]
    have e1 : ∑ j ∈ N, x j * (Zv G x i / Z G x - Zv G x j / Z G x) =
        (Zv G x i * ∑ j ∈ N, x j - ∑ j ∈ N, x j * Zv G x j) / Z G x := by
      rw [eq_div_iff hZ.ne', sum_mul, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro j _
      field_simp
    rw [e1]
    field_simp
    ring
  · have hb : ∀ j ∈ N, x j * vac G x j * max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i) ≤
        S G x (fun _ => True) (fun I => (if j ∈ I then (1 : ℝ) else 0) * othN N j I) / Z G x := by
      intro j hj
      have h := hP2 j hj
      rw [hSind] at h
      exact rho_bound hZ (le_trans zero_le_one (one_le_Zv hx0 j)) (hx0 j)
        (hord i j (mem_filter.1 hj).2 hi)
        (S_nonneg hx0 fun I _ _ => by unfold othN; split_ifs <;> norm_num) h
    calc _ ≤ ∑ j ∈ N, S G x (fun _ => True)
          (fun I => (if j ∈ I then (1 : ℝ) else 0) * othN N j I) / Z G x := sum_le_sum hb
      _ = (∑ j ∈ N, S G x (fun _ => True)
          (fun I => (if j ∈ I then (1 : ℝ) else 0) * othN N j I)) / Z G x := by
          rw [div_eq_mul_inv, sum_mul]; rfl
      _ ≤ 2 * (S G x (fun _ => True) (cntN N) - S G x (fun _ => True) (hitN N)) / Z G x :=
          div_le_div_of_nonneg_right hsumP2 hZ.le
      _ = _ := by ring

end bip

end DaviesKangOccupancy
