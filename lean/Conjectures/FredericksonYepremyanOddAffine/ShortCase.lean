import Conjectures.FredericksonYepremyanOddAffine.Kernel
import Mathlib.Algebra.Order.Chebyshev

/-!
# Odd circuits from minimal length two

Section 6 of `results/frederickson-yepremyan-odd-affine/PROOF.md`: Lemma 6.1 (`lemma_6_1`),
Lemma 6.2 (`lemma_6_2`) and Lemma 6.3 (`lemma_6_3`). The alternating path of Lemma 6.2 is built one
or two edges at a time with the exchange step `CircRel.exchange`.
-/

namespace FredericksonYepremyanOddAffine

open Finset
open scoped Classical

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- The neighbourhood `N_G(x)`: the `w ∈ B` with `w ≠ x` and `lam 0 • x + lam 1 • w ∈ R`. -/
noncomputable def nbr (lam : Fin 2 → F) (B R : Finset V) (x : V) : Finset V :=
  B.filter fun w => x ≠ w ∧ lam 0 • x + lam 1 • w ∈ R

/-- **Lemma 6.1 (dependent random choice).** If `R` has weight at least `β |B| ^ 2` and
`|B| ≥ max (2 / β) (4 L ^ 2 / β ^ 2)`, some `X ⊆ B` has at least `β ^ 2 / 8 * |B|` elements, any two
distinct ones having at least `L` common neighbours. -/
theorem lemma_6_1 [Fintype V] {lam : Fin 2 → F} {B R : Finset V} {β : ℝ} (hβ : 0 < β)
    (hw : β * (B.card : ℝ) ^ 2 ≤ weight lam B R) {L : ℕ}
    (hB : max (2 / β) (4 * (L : ℝ) ^ 2 / β ^ 2) ≤ B.card) :
    ∃ X ⊆ B, β ^ 2 / 8 * (B.card : ℝ) ≤ X.card ∧
      ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → L ≤ (nbr lam B R x ∩ nbr lam B R x').card := by
  have hB1 : 2 / β ≤ B.card := (le_max_left _ _).trans hB
  have hB2 : 4 * (L : ℝ) ^ 2 / β ^ 2 ≤ B.card := (le_max_right _ _).trans hB
  have hb : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hB1
  set b : ℝ := (B.card : ℝ) with hbdef
  let N := nbr lam B R
  have hdeg : β / 2 * b ^ 2 ≤ ∑ x ∈ B, ((N x).card : ℝ) := by
    have h1 : weight lam B R ≤ ∑ x ∈ B, ((N x).card + 1) := by
      unfold weight
      rw [card_eq_sum_card_fiberwise (f := fun x => x 0) (t := B)
        fun x hx => (mem_solSet.1 hx).1 0]
      refine sum_le_sum fun a _ => ?_
      refine le_trans ?_ (card_insert_le a (N a))
      refine card_le_card_of_injOn (fun x => x 1) ?_ ?_
      · intro x hx
        obtain ⟨h1, h2⟩ := mem_filter.1 hx
        obtain ⟨h3, h4⟩ := mem_solSet.1 h1
        rw [Fin.sum_univ_two, h2] at h4
        by_cases h : a = x 1
        · exact mem_coe.2 (mem_insert.2 (Or.inl h.symm))
        · exact mem_coe.2 (mem_insert_of_mem (mem_filter.2 ⟨h3 1, h, h4⟩))
      · intro x hx y hy hxy
        funext i
        fin_cases i
        · exact (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
        · exact hxy
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h1
    have h2 : (weight lam B R : ℝ) ≤ ∑ x ∈ B, ((N x).card : ℝ) + b := by
      rw [hbdef]; exact_mod_cast h1
    rw [div_le_iff₀ hβ] at hB1
    nlinarith
  let f := Fintype.equivFin V
  let P := (B ×ˢ B).filter fun p => f p.1 < f p.2 ∧ (N p.1 ∩ N p.2).card < L
  have hP : 2 * (P.card : ℝ) ≤ b ^ 2 := by
    let P' := (B ×ˢ B).filter fun p => f p.2 < f p.1 ∧ (N p.2 ∩ N p.1).card < L
    have h1 : P.card = P'.card := by
      refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P, P', mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
        tauto
      · intro p hp
        simp only [P, P', mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
        tauto
      · intro p _; simp
      · intro p _; simp
    have h2 : Disjoint P P' := by
      rw [disjoint_left]
      intro p hp hp'
      exact lt_asymm (mem_filter.1 hp).2.1 (mem_filter.1 hp').2.1
    have h3 : (P ∪ P').card ≤ (B ×ˢ B).card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint h2, ← h1, card_product] at h3
    have h4 : (P.card : ℝ) + P.card ≤ b * b := by
      rw [hbdef]; exact_mod_cast h3
    linarith
  let X₀ : V × V → Finset V := fun u => B.filter fun x => u.1 ∈ N x ∧ u.2 ∈ N x
  let Bd : V × V → Finset (V × V) := fun u => P.filter fun p => p.1 ∈ X₀ u ∧ p.2 ∈ X₀ u
  have hNB : ∀ x, N x ⊆ B := fun x => filter_subset _ _
  have hE1 : ∑ u ∈ B ×ˢ B, (X₀ u).card = ∑ x ∈ B, (N x).card ^ 2 := by
    simp only [X₀, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter, sq, ← card_product]
    congr 1
    ext u
    simp only [mem_filter, mem_product]
    exact ⟨fun h => h.2, fun h => ⟨⟨hNB x h.1, hNB x h.2⟩, h⟩⟩
  have hE2 : ∑ u ∈ B ×ˢ B, (Bd u).card ≤ P.card * L ^ 2 := by
    simp only [Bd, card_filter]
    rw [sum_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    rw [← card_filter]
    have hlt := (mem_filter.1 hp).2.2.le
    refine le_trans (card_le_card (t := (N p.1 ∩ N p.2) ×ˢ (N p.1 ∩ N p.2)) fun u hu => ?_) ?_
    · simp only [mem_filter, mem_product, X₀, mem_inter] at hu ⊢
      tauto
    · rw [card_product, sq]
      exact Nat.mul_le_mul hlt hlt
  obtain ⟨u, hu⟩ : ∃ u, β ^ 2 / 8 * b ≤ ((X₀ u).card : ℝ) - (Bd u).card := by
    by_contra hcon
    push Not at hcon
    have hBne : B.Nonempty := card_pos.1 (by rw [hbdef] at hb; exact_mod_cast hb)
    have h1 := sum_lt_sum_of_nonempty (hBne.product hBne) fun u (_ : u ∈ B ×ˢ B) => hcon u
    rw [sum_sub_distrib, sum_const, card_product, nsmul_eq_mul] at h1
    have h2 : ∑ u ∈ B ×ˢ B, ((X₀ u).card : ℝ) = ∑ x ∈ B, ((N x).card : ℝ) ^ 2 := by
      exact_mod_cast hE1
    have h3 : ∑ u ∈ B ×ˢ B, ((Bd u).card : ℝ) ≤ P.card * (L : ℝ) ^ 2 := by exact_mod_cast hE2
    have h4 : (∑ x ∈ B, ((N x).card : ℝ)) ^ 2 ≤ b * ∑ x ∈ B, ((N x).card : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h5 : (β / 2 * b ^ 2) ^ 2 ≤ (∑ x ∈ B, ((N x).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdeg 2
    have h6 : β ^ 2 / 4 * b ^ 3 ≤ ∑ x ∈ B, ((N x).card : ℝ) ^ 2 := by
      refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (h5.trans h4)) hb
      ring
    have h7 : (P.card : ℝ) * (L : ℝ) ^ 2 ≤ β ^ 2 / 8 * b ^ 3 := by
      rw [div_le_iff₀ (by positivity)] at hB2
      have h8 : (P.card : ℝ) * (L : ℝ) ^ 2 ≤ b ^ 2 / 2 * (b * β ^ 2 / 4) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      refine h8.trans_eq ?_
      ring
    rw [h2] at h1
    push_cast at h1
    rw [← hbdef] at h1
    have h9 : b * b * (β ^ 2 / 8 * b) = β ^ 2 / 8 * b ^ 3 := by ring
    linarith
  refine ⟨X₀ u \ (Bd u).image Prod.fst, sdiff_subset.trans (filter_subset _ _), ?_, ?_⟩
  · refine hu.trans ?_
    have h1 := le_card_sdiff ((Bd u).image Prod.fst) (X₀ u)
    have h2 : ((Bd u).image Prod.fst).card ≤ (Bd u).card := card_image_le
    have h3 : (X₀ u).card ≤ (X₀ u \ (Bd u).image Prod.fst).card + (Bd u).card := by omega
    have h4 : ((X₀ u).card : ℝ) ≤ (X₀ u \ (Bd u).image Prod.fst).card + (Bd u).card := by
      exact_mod_cast h3
    linarith
  · have key : ∀ x ∈ X₀ u \ (Bd u).image Prod.fst, ∀ x' ∈ X₀ u \ (Bd u).image Prod.fst,
        f x < f x' → L ≤ (N x ∩ N x').card := by
      intro x hx x' hx' hlt
      by_contra h
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      obtain ⟨h1', -⟩ := mem_sdiff.1 hx'
      exact h2 (mem_image.2 ⟨(x, x'), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2
        ⟨(mem_filter.1 h1).1, (mem_filter.1 h1').1⟩, hlt, not_le.1 h⟩, h1, h1'⟩, rfl⟩)
    intro x hx x' hx' hne
    rcases lt_or_gt_of_ne (fun h => hne (f.injective h) : f x ≠ f x') with h | h
    · exact key x hx x' hx' h
    · rw [inter_comm]; exact key x' hx' x hx h

/-! ### The exchange step -/

theorem sum_single [Fintype V] (w : V) (c : F) :
    ∑ v, (Pi.single w c : V → F) v • v = c • w := by
  simp [Pi.single_apply, ite_smul]

/-- Exchange step: let `C` be a circuit with relation `g`, `a ∈ C`, and let `b` lie in `C` or outside
its span. If `y` is a realization of `μa • a + μb • b` which is generic modulo a subspace `W`
containing `C` and `b`, then adding a multiple of the relation of `y` removes `a` and gives a circuit
on `(C \ {a}) ∪ {b, y 0, y 1}`, provided the new coefficient at `b` is not zero. -/
theorem CircRel.exchange [Fintype V] {g : V → F} {C : Finset V} (hC : CircRel g C) {a b : V}
    (ha : a ∈ C) (hab : a ≠ b) (hb : b ∈ C ∨ b ∉ Submodule.span F (C : Set V)) {μa μb : F}
    (hμa : μa ≠ 0) (hgb : g b - g a / μa * μb ≠ 0) {lam : Fin 2 → F}
    (hlam : ∀ i, lam i ≠ 0) {y : Fin 2 → V} (hy : y 0 ≠ y 1) {W : Submodule F V}
    (hCW : ∀ v ∈ C, v ∈ W) (hbW : b ∈ W)
    (hgen : ∀ mu : Fin 2 → F, (¬ ∃ c : F, mu = c • lam) → ∑ i, mu i • y i ∉ W)
    (hsum : ∑ i, lam i • y i = μa • a + μb • b) :
    ∃ g' : V → F, CircRel g' (insert (y 0) (insert (y 1) (insert b (C.erase a)))) ∧
      (insert (y 0) (insert (y 1) (insert b (C.erase a)))).card = (insert b (C.erase a)).card + 2 ∧
      g' b = g b - g a / μa * μb ∧ (∀ v ∈ C, v ≠ a → v ≠ b → g' v = g v) ∧
      ∀ v ∈ W, v ∉ Submodule.span F (insert b (C : Set V)) →
        v ∉ Submodule.span F
          ((insert (y 0) (insert (y 1) (insert b (C.erase a))) : Finset V) : Set V) := by
  have hy0W : y 0 ∉ W := by
    have := hgen (Pi.single 0 1) (not_smul_of_zero (i := 1) (j := 0) hlam (by simp) (by simp))
    simpa using this
  have hy1W : y 1 ∉ W := by
    have := hgen (Pi.single 1 1) (not_smul_of_zero (i := 0) (j := 1) hlam (by simp) (by simp))
    simpa using this
  have haW := hCW a ha
  have hne : ∀ {u v : V}, u ∈ W → v ∉ W → u ≠ v := fun hu hv h => hv (h ▸ hu)
  have h0a := hne haW hy0W
  have h0b := hne hbW hy0W
  have h1a := hne haW hy1W
  have h1b := hne hbW hy1W
  have hg_off : ∀ v, v ∉ C → g v = 0 := fun v hv => by
    by_contra h; exact hv ((hC.supp v).1 h)
  have hy0C : y 0 ∉ C := fun h => hy0W (hCW _ h)
  have hy1C : y 1 ∉ C := fun h => hy1W (hCW _ h)
  set K := insert b (C.erase a) with hK
  have hKW : ∀ v ∈ K, v ∈ W := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact hbW
    · exact hCW v (mem_of_mem_erase hv)
  have hy1K : y 1 ∉ K := fun h => hy1W (hKW _ h)
  have hy0K : y 0 ∉ insert (y 1) K := by
    rw [mem_insert, not_or]
    exact ⟨hy, fun h => hy0W (hKW _ h)⟩
  have haK : a ∉ insert (y 0) (insert (y 1) K) := by
    simp [hK, h0a, h1a, hab]
  let R : V → F := Pi.single (y 0) (lam 0) + Pi.single (y 1) (lam 1) - Pi.single a μa - Pi.single b μb
  have hR0 : R (y 0) = lam 0 := by simp [R, hy, h0a.symm, h0b.symm]
  have hR1 : R (y 1) = lam 1 := by simp [R, hy.symm, h1a.symm, h1b.symm]
  have hRa : R a = - μa := by simp [R, hab, h0a, h1a]
  have hRb : R b = - μb := by simp [R, hab.symm, h0b, h1b]
  have hRo : ∀ v, v ≠ y 0 → v ≠ y 1 → v ≠ a → v ≠ b → R v = 0 := by
    intro v h1 h2 h3 h4
    simp [R, h1, h2, h3, h4]
  have hRsum : ∑ v, R v • v = 0 := by
    simp only [R, Pi.add_apply, Pi.sub_apply, add_smul, sub_smul, sum_add_distrib, sum_sub_distrib,
      sum_single]
    rw [Fin.sum_univ_two] at hsum
    rw [hsum]
    abel
  -- the two new coefficients of any relation are proportional to `lam`
  have hprop : ∀ (h : V → F) (v : V), v ∈ W →
      ∑ u ∈ insert (y 0) (insert (y 1) K), h u • u = v →
      ∃ c : F, h (y 0) = c * lam 0 ∧ h (y 1) = c * lam 1 := by
    intro h v hv hh
    rw [sum_insert hy0K, sum_insert hy1K] at hh
    by_contra hcon
    refine hgen (fun i => h (y i)) ?_ ?_
    · rintro ⟨c, hc⟩
      exact hcon ⟨c, congrFun hc 0, congrFun hc 1⟩
    · rw [Fin.sum_univ_two]
      have : h (y 0) • y 0 + h (y 1) • y 1 = v - ∑ u ∈ K, h u • u := by
        rw [← hh]; abel
      rw [this]
      exact sub_mem hv (sum_mem fun u hu => Submodule.smul_mem _ _ (hKW u hu))
  let t := g a / μa
  have ht : t ≠ 0 := div_ne_zero ((hC.supp a).2 ha) hμa
  have hg'b : (g + t • R) b = g b - g a / μa * μb := by
    simp only [Pi.add_apply, Pi.smul_apply, hRb, smul_eq_mul, t]; ring
  refine ⟨g + t • R, ⟨insert_nonempty _ _, ?_, ?_, ?_⟩, ?_, hg'b, ?_, ?_⟩
  · intro v
    by_cases h0 : v = y 0
    · subst h0
      simp [hg_off _ hy0C, hR0, ht, hlam]
    by_cases h1 : v = y 1
    · subst h1
      simp [hg_off _ hy1C, hR1, ht, hlam]
    by_cases h2 : v = a
    · subst h2
      have : (g + t • R) v = 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, hRa, smul_eq_mul, t]
        field_simp
        ring
      simp only [this, ne_eq, not_true_eq_false, false_iff]
      exact haK
    by_cases h3 : v = b
    · subst h3
      rw [hg'b]
      simp [hK, hgb]
    · have : (g + t • R) v = g v := by simp [hRo v h0 h1 h2 h3]
      rw [this, hC.supp]
      simp [hK, h0, h1, h2, h3]
  · simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc, sum_add_distrib, ← smul_sum,
      hC.sum, hRsum, smul_zero, add_zero]
  · intro h hs hh
    have hh' := hh
    rw [sum_univ_eq_of_supp hs] at hh'
    obtain ⟨c, hc0, hc1⟩ := hprop h 0 (zero_mem _) hh'
    let h₂ := h - c • R
    have h₂sum : ∑ v, h₂ v • v = 0 := by
      simp only [h₂, Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc, sum_sub_distrib, ← smul_sum,
        hh, hRsum, smul_zero, sub_zero]
    have h₂off : ∀ v, v ∉ C → v ≠ b → h₂ v = 0 := by
      intro v hv hvb
      have hva : v ≠ a := fun h => hv (h ▸ ha)
      by_cases h0 : v = y 0
      · simp [h₂, h0, hR0, hc0]
      by_cases h1 : v = y 1
      · simp [h₂, h1, hR1, hc1]
      have : v ∉ insert (y 0) (insert (y 1) K) := by simp [hK, h0, h1, hvb, hv]
      simp [h₂, hs v this, hRo v h0 h1 hva hvb]
    have h₂supp : ∀ v, v ∉ C → h₂ v = 0 := by
      intro v hv
      by_cases hvb : v = b
      · subst hvb
        have hbs := hb.resolve_left hv
        have h3 : ∑ u, h₂ u • u = ∑ u ∈ insert v C, h₂ u • u := sum_univ_eq_of_supp fun u hu => by
          rw [mem_insert, not_or] at hu
          exact h₂off u hu.2 hu.1
        rw [h₂sum, sum_insert hv] at h3
        by_contra h4
        refine hbs ?_
        have h5 : v = -((h₂ v)⁻¹ • ∑ u ∈ C, h₂ u • u) := by
          rw [eq_neg_iff_add_eq_zero, ← smul_right_injective V h4 |>.eq_iff]
          simp only [smul_add, smul_inv_smul₀ h4, smul_zero]
          exact h3.symm
        rw [h5]
        exact neg_mem (Submodule.smul_mem _ _ (sum_mem fun u hu =>
          Submodule.smul_mem _ _ (Submodule.subset_span hu)))
      · exact h₂off v hv hvb
    obtain ⟨d, hd⟩ := hC.uniq h₂ h₂supp h₂sum
    have hda : c * μa = d * g a := by
      have h1 := congrFun hd a
      simp only [h₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hs a haK, hRa] at h1
      linear_combination h1
    have hcd : c = d * t := by
      simp only [t]
      field_simp
      linear_combination hda
    refine ⟨d, ?_⟩
    have : h = d • g + c • R := by rw [← hd]; simp [h₂]
    rw [this, hcd, smul_add, smul_smul]
  · rw [card_insert_of_notMem hy0K, card_insert_of_notMem hy1K]
  · intro v hv hva hvb
    have h0 : v ≠ y 0 := fun h => hy0C (h ▸ hv)
    have h1 : v ≠ y 1 := fun h => hy1C (h ▸ hv)
    simp [hRo v h0 h1 hva hvb]
  · intro v hvW hv hvs
    obtain ⟨h, -, hh⟩ := Submodule.mem_span_finset.1 hvs
    obtain ⟨c, hc0, hc1⟩ := hprop h v hvW hh
    refine hv ?_
    rw [sum_insert hy0K, sum_insert hy1K, ← add_assoc, hc0, hc1, mul_smul, mul_smul, ← smul_add,
      ← Fin.sum_univ_two (fun i => lam i • y i), hsum] at hh
    rw [← hh]
    have hbs : b ∈ Submodule.span F (insert b (C : Set V)) := Submodule.subset_span (Or.inl rfl)
    have hCs : ∀ u ∈ C, u ∈ Submodule.span F (insert b (C : Set V)) := fun u hu =>
      Submodule.subset_span (Or.inr hu)
    refine add_mem (Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (hCs a ha))
      (Submodule.smul_mem _ _ hbs))) (sum_mem fun u hu => Submodule.smul_mem _ _ ?_)
    rcases mem_insert.1 hu with rfl | hu
    · exact hbs
    · exact hCs u (mem_of_mem_erase hu)

/-! ### Moves along robust edges -/

/-- The standing hypotheses of Section 6: `B` lies in the slice `φ = 1`, the coefficients are nonzero
and all vectors of `R` are `(δ, lam)`-robust, where `δ` is small enough for `D = 2 k ^ 2`. -/
structure Setup [Fintype F] (k : ℕ) (φ : Module.Dual F V) (lam : Fin 2 → F) (δ : ℝ)
    (B R : Finset V) : Prop where
  slice : ∀ v ∈ B, φ v = 1
  lam_ne : ∀ i, lam i ≠ 0
  small : δ ≤ ((Fintype.card F : ℝ) ^ (2 + 2 * k ^ 2 + 1))⁻¹
  robust : ∀ z ∈ R, Robust δ lam B z

theorem Setup.move [Fintype F] [Fintype V] {k : ℕ} {φ : Module.Dual F V} {lam : Fin 2 → F} {δ : ℝ}
    {B R : Finset V} (S : Setup k φ lam δ B R) {g : V → F} {C : Finset V} (hC : CircRel g C)
    (hCB : C ⊆ B) {x w : V} (hx : x ∈ B) (hw : w ∈ nbr lam B R x) {a b : V} {μa μb : F}
    (hcase : a = x ∧ b = w ∧ μa = lam 0 ∧ μb = lam 1 ∨ a = w ∧ b = x ∧ μa = lam 1 ∧ μb = lam 0)
    (ha : a ∈ C) (hb : b ∈ C ∨ b ∉ Submodule.span F (C : Set V))
    (hgb : g b - g a / μa * μb ≠ 0) {W : Submodule F V} (hW : Module.finrank F W ≤ 2 * k ^ 2)
    (hCW : ∀ v ∈ C, v ∈ W) (hbW : b ∈ W) :
    ∃ (g' : V → F) (C' : Finset V), CircRel g' C' ∧ C' ⊆ B ∧
      C'.card = (insert b (C.erase a)).card + 2 ∧ b ∈ C' ∧ C.erase a ⊆ C' ∧
      g' b = g b - g a / μa * μb ∧ (∀ v ∈ C, v ≠ a → v ≠ b → g' v = g v) ∧
      ∀ v ∈ W, v ∉ Submodule.span F (insert b (C : Set V)) →
        v ∉ Submodule.span F (C' : Set V) := by
  obtain ⟨hwB, hxw, hzR⟩ := mem_filter.1 hw
  obtain ⟨y, hyB, hys, hyg⟩ := exists_realization (le_refl 2) S.lam_ne S.small
    (S.robust _ hzR) W hW
  have hz0 : lam 0 • x + lam 1 • w ≠ 0 := fun h =>
    S.lam_ne 0 (slice_pair (S.slice x hx) (S.slice w hwB) hxw h).1
  have hy01 : y 0 ≠ y 1 := by
    intro h
    have hc : ∃ c : F, (![1, -1] : Fin 2 → F) = c • lam := by
      by_contra hc
      refine hyg _ hc ?_
      simp [Fin.sum_univ_two, h]
    obtain ⟨c, hc⟩ := hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0 h1
    have hc0 : c ≠ 0 := by rintro rfl; simp at h0
    refine hz0 ?_
    rw [← hys, Fin.sum_univ_two, h, ← add_smul]
    have : lam 0 + lam 1 = 0 := by
      refine (mul_eq_zero.1 (?_ : c * (lam 0 + lam 1) = 0)).resolve_left hc0
      linear_combination -h0 - h1
    rw [this, zero_smul]
  have hz : ∑ i, lam i • y i = μa • a + μb • b := by
    rw [hys]
    rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  have hab : a ≠ b := by
    rcases hcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact hxw
    · exact hxw.symm
  have hμa : μa ≠ 0 := by
    rcases hcase with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> exact S.lam_ne _
  have hbB : b ∈ B := by
    rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> assumption
  obtain ⟨g', h1, h2, h3, h4, h5⟩ := hC.exchange ha hab hb hμa hgb S.lam_ne hy01 hCW hbW hyg hz
  refine ⟨g', _, h1, ?_, h2, by simp, ?_, h3, h4, h5⟩
  · intro v hv
    simp only [mem_insert, mem_erase] at hv
    rcases hv with rfl | rfl | rfl | ⟨-, hv⟩
    · exact hyB 0
    · exact hyB 1
    · exact hbB
    · exact hCB hv
  · intro v hv
    simp only [mem_insert, hv, or_true]

/-- A finite set with more than `q ^ m` elements is not contained in a subspace of dimension at
most `m`. -/
theorem exists_notMem_subspace [Fintype F] [Fintype V] {S : Finset V} {W : Submodule F V} {m : ℕ}
    (hW : Module.finrank F W ≤ m) (hS : Fintype.card F ^ m < S.card) : ∃ v ∈ S, v ∉ W := by
  by_contra h
  push Not at h
  have h1 : S.card ≤ ((univ : Finset V).filter fun y => y ∈ W).card :=
    card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, h v hv⟩
  have h2 : ((univ : Finset V).filter fun y => y ∈ W).card = Nat.card W := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h2, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card] at h1
  have h3 := Nat.pow_le_pow_right (Fintype.card_pos : 0 < Fintype.card F) hW
  omega

theorem finrank_span_le (C : Finset V) {m : ℕ} (h : C.card ≤ m) :
    Module.finrank F (Submodule.span F (C : Set V)) ≤ m :=
  (finrank_span_finset_le_card C).trans h

section path

variable [Fintype F] [Fintype V] {k : ℕ} {φ : Module.Dual F V} {lam : Fin 2 → F} {δ : ℝ}
  {B R X : Finset V}

/-- One edge: a circuit through a vertex of `X` grows by two elements. -/
theorem Setup.step (S : Setup k φ lam δ B R) (hXB : X ⊆ B)
    (hX : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
      Fintype.card F ^ (2 * k) + 1 ≤ (nbr lam B R x ∩ nbr lam B R x').card)
    (hXc : Fintype.card F ^ (2 * k) < X.card) {C : Finset V} (hC : IsCircuit F C) (hCB : C ⊆ B)
    {u₀ : V} (hu₀ : u₀ ∈ C) (hu₀X : u₀ ∈ X) (hc : C.card + 2 ≤ 2 * k + 1) :
    ∃ C' ⊆ B, IsCircuit F C' ∧ C'.card = C.card + 2 := by
  obtain ⟨g, hg⟩ := isCircuit_iff.1 hC
  have hq : 0 < Fintype.card F ^ (2 * k) := Nat.pow_pos Fintype.card_pos
  obtain ⟨u', hu'X, hne⟩ := exists_mem_ne (show 1 < X.card by omega) u₀
  obtain ⟨w, hw, hwC⟩ := exists_notMem_subspace (finrank_span_le (F := F) C
    (show C.card ≤ 2 * k by omega)) (lt_of_lt_of_le (Nat.lt_succ_self _) (hX u₀ hu₀X u' hu'X hne.symm))
  have hwN := (mem_inter.1 hw).1
  have hwC' : w ∉ C := fun h => hwC (Submodule.subset_span h)
  have hgw : g w = 0 := by by_contra h; exact hwC' ((hg.supp w).1 h)
  have hksq : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  obtain ⟨g', C', h1, h2, h3, -⟩ := S.move hg hCB (hXB hu₀X) hwN (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hu₀
    (Or.inr hwC) (by
      rw [hgw, zero_sub, neg_ne_zero]
      exact mul_ne_zero (div_ne_zero ((hg.supp _).2 hu₀) (S.lam_ne 0)) (S.lam_ne 1))
    (W := Submodule.span F ((insert w C : Finset V) : Set V))
    (finrank_span_le _ ((card_insert_le _ _).trans (by omega)))
    (fun v hv => Submodule.subset_span (by simp [hv])) (Submodule.subset_span (by simp))
  refine ⟨C', h2, isCircuit_iff.2 ⟨g', h1⟩, ?_⟩
  rw [h3, card_insert_of_notMem (fun h => hwC' (mem_of_mem_erase h)), card_erase_of_mem hu₀]
  have := card_pos.2 ⟨_, hu₀⟩
  omega

/-- Two edges: a circuit through a vertex of `X` grows by four elements and again meets `X`. -/
theorem Setup.two_steps (S : Setup k φ lam δ B R) (hXB : X ⊆ B)
    (hX : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
      Fintype.card F ^ (2 * k) + 1 ≤ (nbr lam B R x ∩ nbr lam B R x').card)
    (hXc : Fintype.card F ^ (2 * k) < X.card) {C : Finset V} (hC : IsCircuit F C) (hCB : C ⊆ B)
    {u₀ : V} (hu₀ : u₀ ∈ C) (hu₀X : u₀ ∈ X) (hc : C.card + 4 ≤ 2 * k + 1) :
    ∃ C' ⊆ B, IsCircuit F C' ∧ C'.card = C.card + 4 ∧ ∃ u ∈ C', u ∈ X := by
  obtain ⟨g, hg⟩ := isCircuit_iff.1 hC
  have hksq : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have hCpos := card_pos.2 ⟨_, hu₀⟩
  obtain ⟨u₁, hu₁X, hu₁C⟩ := exists_notMem_subspace (finrank_span_le (F := F) C
    (show C.card ≤ 2 * k by omega)) hXc
  have hne : u₀ ≠ u₁ := fun h => hu₁C (h ▸ Submodule.subset_span hu₀)
  obtain ⟨w, hw, hwC₁⟩ := exists_notMem_subspace (finrank_span_le (F := F) (insert u₁ C)
    ((card_insert_le _ _).trans (show C.card + 1 ≤ 2 * k by omega)))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (hX u₀ hu₀X u₁ hu₁X hne))
  obtain ⟨hw0, hw1⟩ := mem_inter.1 hw
  rw [coe_insert] at hwC₁
  have hwC : w ∉ Submodule.span F (C : Set V) := fun h =>
    hwC₁ (Submodule.span_mono (Set.subset_insert _ _) h)
  have hwC' : w ∉ C := fun h => hwC (Submodule.subset_span h)
  have hgw : g w = 0 := by by_contra h; exact hwC' ((hg.supp w).1 h)
  have hu₁w : u₁ ∉ Submodule.span F (insert w (C : Set V)) := fun h =>
    hwC₁ (mem_span_insert_exchange h hu₁C)
  obtain ⟨g₁, C₁, h1, h2, h3, h4, -, -, -, h5⟩ := S.move hg hCB (hXB hu₀X) hw0
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hu₀ (Or.inr hwC) (by
      rw [hgw, zero_sub, neg_ne_zero]
      exact mul_ne_zero (div_ne_zero ((hg.supp _).2 hu₀) (S.lam_ne 0)) (S.lam_ne 1))
    (W := Submodule.span F ((insert u₁ (insert w C) : Finset V) : Set V))
    (finrank_span_le _ ((card_insert_le _ _).trans
      ((Nat.add_le_add_right (card_insert_le _ _) 1).trans (by omega))))
    (fun v hv => Submodule.subset_span (by simp [hv])) (Submodule.subset_span (by simp))
  have hu₁C₁ := h5 u₁ (Submodule.subset_span (by simp)) hu₁w
  have hu₁C₁' : u₁ ∉ C₁ := fun h => hu₁C₁ (Submodule.subset_span h)
  have hgu : g₁ u₁ = 0 := by by_contra h; exact hu₁C₁' ((h1.supp u₁).1 h)
  rw [card_insert_of_notMem (fun h => hwC' (mem_of_mem_erase h)), card_erase_of_mem hu₀] at h3
  obtain ⟨g₂, C₂, k1, k2, k3, k4, -⟩ := S.move h1 h2 (hXB hu₁X) hw1
    (Or.inr ⟨rfl, rfl, rfl, rfl⟩) h4 (Or.inr hu₁C₁) (by
      rw [hgu, zero_sub, neg_ne_zero]
      exact mul_ne_zero (div_ne_zero ((h1.supp _).2 h4) (S.lam_ne 1)) (S.lam_ne 0))
    (W := Submodule.span F ((insert u₁ C₁ : Finset V) : Set V))
    (finrank_span_le _ ((card_insert_le _ _).trans (by omega)))
    (fun v hv => Submodule.subset_span (by simp [hv])) (Submodule.subset_span (by simp))
  refine ⟨C₂, k2, isCircuit_iff.2 ⟨g₂, k1⟩, ?_, u₁, k4, hu₁X⟩
  rw [k3, card_insert_of_notMem (fun h => hu₁C₁' (mem_of_mem_erase h)), card_erase_of_mem h4]
  omega

/-- **Lemma 6.2 (alternating-path extension).** Let `X ⊆ B` have more than `q ^ (2 k)` elements, any two
distinct ones with at least `q ^ (2 k) + 1` common neighbours. If a circuit `C ⊆ B` meets `X` and
`|C| + 2 P = 2 k + 1`, then `B` contains a `(2 k + 1)`-circuit. (The written lemma has `|C| ∈ {3, 7}`.) -/
theorem lemma_6_2 (S : Setup k φ lam δ B R) (hXB : X ⊆ B)
    (hX : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
      Fintype.card F ^ (2 * k) + 1 ≤ (nbr lam B R x ∩ nbr lam B R x').card)
    (hXc : Fintype.card F ^ (2 * k) < X.card) (P : ℕ) :
    ∀ C : Finset V, IsCircuit F C → C ⊆ B → (∃ u ∈ C, u ∈ X) → C.card + 2 * P = 2 * k + 1 →
      HasCircuit F B (2 * k + 1) := by
  induction P using Nat.strong_induction_on with
  | _ P ih =>
    rintro C hC hCB ⟨u₀, hu₀, hu₀X⟩ hc
    rcases P with _ | _ | P
    · exact ⟨C, hCB, by omega, hC⟩
    · obtain ⟨C', h1, h2, h3⟩ := S.step hXB hX hXc hC hCB hu₀ hu₀X (by omega)
      exact ⟨C', h1, by omega, h2⟩
    · obtain ⟨C', h1, h2, h3, h4⟩ := S.two_steps hXB hX hXc hC hCB hu₀ hu₀X (by omega)
      exact ih P (by omega) C' h2 h1 h4 (by omega)

/-- **Lemma 6.3 (from 4-circuits to 7-circuits).** Let `q` be odd and let any two distinct elements of
`X ⊆ B` have at least `q ^ (2 k) + 1` common neighbours. If `X` contains a 4-circuit, then `B`
contains a 7-circuit that meets `X`. -/
theorem lemma_6_3 (hq : (2 : F) ≠ 0) (S : Setup k φ lam δ B R) (hk : 3 ≤ k) (hXB : X ⊆ B)
    (hX : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
      Fintype.card F ^ (2 * k) + 1 ≤ (nbr lam B R x ∩ nbr lam B R x').card)
    (h4 : HasCircuit F X 4) :
    ∃ C ⊆ B, IsCircuit F C ∧ C.card = 7 ∧ ∃ u ∈ C, u ∈ X := by
  obtain ⟨C, hCX, hCc, hC⟩ := h4
  obtain ⟨g, hg⟩ := isCircuit_iff.1 hC
  have hksq : 2 * k ≤ 2 * k ^ 2 := Nat.mul_le_mul_left 2 (Nat.le_self_pow two_ne_zero k)
  -- two elements whose coefficients do not cancel, and a third one
  obtain ⟨x₁, x₂, x₃, h1, h2, h3, h12, h13, h23, hsum⟩ : ∃ x₁ x₂ x₃, x₁ ∈ C ∧ x₂ ∈ C ∧ x₃ ∈ C ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ g x₁ + g x₂ ≠ 0 := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 (show 2 < C.card by omega)
    by_cases e1 : g a + g b = 0
    · by_cases e2 : g a + g c = 0
      · refine ⟨b, c, a, hb, hc, ha, hbc, hab.symm, hac.symm, fun e3 => ?_⟩
        have : 2 * g a = 0 := by linear_combination e1 + e2 - e3
        exact (hg.supp a).2 ha ((mul_eq_zero.1 this).resolve_left hq)
      · exact ⟨a, c, b, ha, hc, hb, hac, hab, hbc.symm, e2⟩
    · exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc, e1⟩
  obtain ⟨w, hw, hwC⟩ := exists_notMem_subspace (finrank_span_le (F := F) C
    (show C.card ≤ 2 * k by omega))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (hX x₁ (hCX h1) x₂ (hCX h2) h12))
  obtain ⟨hw1, hw2⟩ := mem_inter.1 hw
  have hwC' : w ∉ C := fun h => hwC (Submodule.subset_span h)
  have hgw : g w = 0 := by by_contra h; exact hwC' ((hg.supp w).1 h)
  have hw_ne : ∀ {v}, v ∈ C → v ≠ w := fun hv h => hwC' (h ▸ hv)
  have hl0 := S.lam_ne 0
  have hl1 := S.lam_ne 1
  obtain ⟨g₁, C₁, a1, a2, a3, a4, a5, a6, a7, -⟩ := S.move hg (hCX.trans hXB) (hXB (hCX h1)) hw1
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h1 (Or.inr hwC) (by
      rw [hgw, zero_sub, neg_ne_zero]
      exact mul_ne_zero (div_ne_zero ((hg.supp _).2 h1) hl0) hl1)
    (W := Submodule.span F ((insert w C : Finset V) : Set V))
    (finrank_span_le _ ((card_insert_le _ _).trans (by omega)))
    (fun v hv => Submodule.subset_span (by simp [hv])) (Submodule.subset_span (by simp))
  rw [card_insert_of_notMem (fun h => hwC' (mem_of_mem_erase h)), card_erase_of_mem h1] at a3
  have hx₂ : x₂ ∈ C₁ := a5 (mem_erase.2 ⟨h12.symm, h2⟩)
  have hx₃ : x₃ ∈ C₁ := a5 (mem_erase.2 ⟨h13.symm, h3⟩)
  obtain ⟨g₂, C₂, b1, b2, b3, -, b5, -⟩ := S.move a1 a2 (hXB (hCX h2)) hw2
    (Or.inr ⟨rfl, rfl, rfl, rfl⟩) a4 (Or.inl hx₂) (by
      rw [a6, a7 x₂ h2 h12.symm (hw_ne h2), hgw]
      intro h
      have h' : (g x₁ + g x₂) * lam 1 = 0 := by
        field_simp at h
        linear_combination h
      exact hsum ((mul_eq_zero.1 h').resolve_right hl1))
    (W := Submodule.span F (C₁ : Set V)) (finrank_span_le _ (by omega))
    (fun v hv => Submodule.subset_span hv) (Submodule.subset_span hx₂)
  refine ⟨C₂, b2, isCircuit_iff.2 ⟨g₂, b1⟩, ?_, x₃, b5 (mem_erase.2 ⟨hw_ne h3, hx₃⟩), hCX h3⟩
  rw [b3, insert_eq_of_mem (mem_erase.2 ⟨hw_ne h2, hx₂⟩), card_erase_of_mem a4]
  omega

end path

end FredericksonYepremyanOddAffine
