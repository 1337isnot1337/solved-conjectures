import Conjectures.ChaeLeeThreefoldSumsets.Prob

/-!
Counting sets with a prescribed sum and integral linear equations in a finite abelian group.
-/

namespace ChaeLeeThreefoldSumsets

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

lemma sum_cover {β ι : Type*} (Q : Finset β) (I : Finset ι) (P : ι → β → Prop) (f : β → ℝ)
    (hf : ∀ b, 0 ≤ f b) (c : ℝ) (hcov : ∀ b ∈ Q, ∃ i ∈ I, P i b)
    (hI : ∀ i ∈ I, ∀ S ⊆ Q, (∀ b ∈ S, P i b) → ∑ b ∈ S, f b ≤ c) : ∑ b ∈ Q, f b ≤ I.card * c := by
  calc ∑ b ∈ Q, f b ≤ ∑ b ∈ Q, ∑ i ∈ I, if P i b then f b else 0 := by
        refine Finset.sum_le_sum fun b hb => ?_
        obtain ⟨i, hi, hp⟩ := hcov b hb
        calc f b = if P i b then f b else 0 := by simp [hp]
          _ ≤ _ := Finset.single_le_sum (f := fun i => if P i b then f b else 0)
              (fun j _ => by split_ifs <;> simp [hf]) hi
    _ = ∑ i ∈ I, ∑ b ∈ Q.filter (P i), f b := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_filter]
    _ ≤ ∑ _i ∈ I, c := Finset.sum_le_sum fun i hi =>
        hI i hi _ (Finset.filter_subset _ _) fun b hb => (Finset.mem_filter.1 hb).2
    _ = I.card * c := by simp

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The `l`-subsets of `D` with sum `y`. -/
def edges (D : Finset G) (l : ℕ) (y : G) : Finset (Finset G) :=
  (D.powersetCard l).filter fun S => ∑ x ∈ S, x = y

lemma mem_edges {D : Finset G} {l : ℕ} {y : G} {S : Finset G} :
    S ∈ edges D l y ↔ (S ⊆ D ∧ S.card = l) ∧ ∑ x ∈ S, x = y := by
  simp [edges, Finset.mem_powersetCard]

lemma edges_card (D : Finset G) {l : ℕ} (hl : 1 ≤ l) (y : G) :
    (edges D l y).card ≤ D.card ^ (l - 1) := by
  have : edges D l y ⊆ (D.powersetCard (l - 1)).image fun S => insert (y - ∑ x ∈ S, x) S := by
    intro S hS
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_edges.1 hS
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    refine Finset.mem_image.2 ⟨S.erase x, Finset.mem_powersetCard.2
      ⟨(Finset.erase_subset _ _).trans h1, by rw [Finset.card_erase_of_mem hx, h2]⟩, ?_⟩
    have := Finset.add_sum_erase S (fun x => x) hx
    have e : y - ∑ z ∈ S.erase x, z = x := by rw [← h3, ← this]; abel
    rw [e, Finset.insert_erase hx]
  refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_powersetCard]; exact Nat.choose_le_pow _ _

lemma edges_vertex_card (D : Finset G) {r : ℕ} (hr : 2 ≤ r) (y v : G) :
    ((edges D r y).filter fun S => v ∈ S).card ≤ D.card ^ (r - 2) := by
  have : (edges D r y).filter (fun S => v ∈ S) ⊆
      (edges D (r - 1) (y - v)).image fun S => insert v S := by
    intro S hS
    obtain ⟨hS, hv⟩ := Finset.mem_filter.1 hS
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_edges.1 hS
    refine Finset.mem_image.2 ⟨S.erase v, mem_edges.2
      ⟨⟨(Finset.erase_subset _ _).trans h1, by rw [Finset.card_erase_of_mem hv, h2]⟩, ?_⟩,
        Finset.insert_erase hv⟩
    have := Finset.add_sum_erase S (fun x => x) hv
    rw [← h3, ← this]; abel
  refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
  have := edges_card D (l := r - 1) (by omega) (y - v)
  rwa [show r - 1 - 1 = r - 2 by omega] at this

lemma theta_pow_le {b θ X : ℝ} (hb : 0 ≤ b) (h0 : 0 ≤ θ) (hX : b * θ ≤ X) (hX1 : 1 ≤ X)
    {l J : ℕ} (hl : 1 ≤ l) (hJ : l ≤ J) : b ^ (l - 1) * θ ^ l ≤ θ * X ^ (J - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have : b ^ (m + 1 - 1) * θ ^ (m + 1) = θ * (b * θ) ^ m := by
    rw [Nat.add_sub_cancel, mul_pow]; ring
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ h0
  exact (pow_le_pow_left₀ (mul_nonneg hb h0) hX m).trans (pow_le_pow_right₀ hX1 (by omega))

/-- Overlaps between edges of the desired colors. -/
lemma overlap_sum (D Y : Finset G) {r : ℕ} (hr : 2 ≤ r) {θ X : ℝ} (h0 : 0 ≤ θ)
    (hX : D.card * θ ≤ X) (hX1 : 1 ≤ X) (F : Finset (Finset G))
    (hF : ∀ E ∈ F, (E ⊆ D ∧ E.card = r) ∧ ∑ x ∈ E, x ∈ Y) (E : Finset G) (hE : E.card = r) :
    ∑ E' ∈ F.filter (fun E' => E' ≠ E ∧ ¬ Disjoint E' E), θ ^ (E' \ E).card
      ≤ Y.card * (2 ^ r * r) * (θ * X ^ (r - 2)) := by
  have hXn : 0 ≤ θ * X ^ (r - 2) := mul_nonneg h0 (pow_nonneg (by linarith) _)
  refine (sum_cover _ (Y ×ˢ E.powerset ×ˢ Finset.Icc 1 (r - 1))
    (fun i E' => ∑ x ∈ E', x = i.1 ∧ E' ∩ E = i.2.1 ∧ (E' \ E).card = i.2.2)
    _ (fun _ => pow_nonneg h0 _) (θ * X ^ (r - 2)) ?_ ?_).trans ?_
  · intro E' hE'
    obtain ⟨hm, hne, hnd⟩ := Finset.mem_filter.1 hE'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hF E' hm
    refine ⟨(∑ x ∈ E', x, E' ∩ E, (E' \ E).card), ?_, rfl, rfl, rfl⟩
    have hc := Finset.card_sdiff_add_card_inter E' E
    have p1 : 0 < (E' ∩ E).card := by
      rw [Finset.card_pos]; exact Finset.not_disjoint_iff_nonempty_inter.1 hnd
    have p2 : 0 < (E' \ E).card := by
      rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
      intro h
      rw [Finset.sdiff_eq_empty_iff_subset] at h
      exact hne (Finset.eq_of_subset_of_card_le h (by omega))
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_Icc]
    exact ⟨h3, Finset.inter_subset_right, p2, by omega⟩
  · rintro ⟨y, A, l⟩ hi S hSQ hSP
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_Icc] at hi
    obtain ⟨hy, hA, hl1, hl2⟩ := hi
    have h1 : ∑ E' ∈ S, θ ^ (E' \ E).card = S.card * θ ^ l := by
      rw [Finset.sum_congr rfl (g := fun _ => θ ^ l)]
      · simp
      · intro E' h; rw [(hSP E' h).2.2]
    have h2 : S.card ≤ (edges D l (y - ∑ x ∈ A, x)).card := by
      refine Finset.card_le_card_of_injOn (fun E' => E' \ E) ?_ ?_
      · intro E' h
        obtain ⟨hs, hi, hc⟩ := hSP E' h
        have hF' := hF E' (Finset.mem_filter.1 (hSQ h)).1
        refine mem_edges.2 ⟨⟨Finset.sdiff_subset.trans hF'.1.1, hc⟩, ?_⟩
        have := Finset.sum_inter_add_sum_sdiff E' E (fun x => x)
        dsimp only at hs hi
        rw [← hs, ← this, hi]; abel
      · intro E₁ h₁ E₂ h₂ h
        have i1 := (hSP E₁ h₁).2.1
        have i2 := (hSP E₂ h₂).2.1
        dsimp only at h i1 i2
        rw [← Finset.sdiff_union_inter E₁ E, ← Finset.sdiff_union_inter E₂ E, h, i1, i2]
    have h3 : (S.card : ℝ) ≤ (D.card : ℝ) ^ (l - 1) := by
      exact_mod_cast h2.trans (edges_card D hl1 _)
    rw [h1]
    refine (mul_le_mul_of_nonneg_right h3 (pow_nonneg h0 _)).trans ?_
    exact theta_pow_le (Nat.cast_nonneg _) h0 hX hX1 hl1 hl2
  · refine mul_le_mul_of_nonneg_right ?_ hXn
    rw [Finset.card_product, Finset.card_product, Finset.card_powerset, hE, Nat.card_Icc]
    push_cast
    have : ((r - 1 + 1 - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast (by omega : r - 1 + 1 - 1 ≤ r)
    gcongr
    omega

/-- Support of a coefficient function. -/
def supp (m : G → ℕ) : Finset G := univ.filter fun v => m v ≠ 0

lemma mem_supp {m : G → ℕ} {v : G} : v ∈ supp m ↔ m v ≠ 0 := by simp [supp]

/-- The size of the kernel of multiplication by `a`. -/
def ker (G : Type*) [AddCommGroup G] [Fintype G] (a : ℕ) : ℕ :=
  (univ.filter fun x : G => a • x = 0).card

lemma fiber_card (a : ℕ) (c : G) : (univ.filter fun x : G => a • x = c).card ≤ ker G a := by
  by_cases h : ∃ x₀ : G, a • x₀ = c
  · obtain ⟨x₀, h₀⟩ := h
    refine Finset.card_le_card_of_injOn (fun x => x - x₀) ?_ ?_
    · intro x hx; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [smul_sub, hx, h₀, sub_self]
    · intro x _ y _ h; simpa using h
  · push Not at h
    rw [Finset.filter_eq_empty_iff.2 fun x _ => h x]; simp

/-- Coefficient functions bounded by `r` with support of size `j` in `D`. -/
def coefs (D : Finset G) (r j : ℕ) : Finset (G → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (r + 1)).filter fun m => supp m ⊆ D ∧ (supp m).card = j

lemma mem_coefs {D : Finset G} {r j : ℕ} {m : G → ℕ} :
    m ∈ coefs D r j ↔ (∀ v, m v ≤ r) ∧ supp m ⊆ D ∧ (supp m).card = j := by
  simp [coefs, Fintype.mem_piFinset]

lemma supp_update (m : G → ℕ) (v : G) : supp (Function.update m v 0) = (supp m).erase v := by
  ext x; simp only [mem_supp, Finset.mem_erase, Function.update_apply]; split_ifs <;> simp_all

lemma erase_mem_coefs {D : Finset G} {r j : ℕ} {m : G → ℕ} (hm : m ∈ coefs D r (j + 1)) {v : G}
    (hv : v ∈ supp m) : Function.update m v 0 ∈ coefs D r j := by
  obtain ⟨h1, h2, h3⟩ := mem_coefs.1 hm
  refine mem_coefs.2 ⟨fun w => ?_, ?_, ?_⟩
  · rw [Function.update_apply]; split_ifs
    · omega
    · exact h1 w
  · rw [supp_update]; exact (Finset.erase_subset _ _).trans h2
  · rw [supp_update, Finset.card_erase_of_mem hv, h3]; rfl

lemma coefs_card (D : Finset G) (r j : ℕ) : (coefs D r j).card ≤ (D.card * r) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, Finset.card_le_one]
    have : ∀ m ∈ coefs D r 0, m = 0 := by
      intro m hm
      funext v; by_contra hv
      have h := (mem_coefs.1 hm).2.2
      rw [Finset.card_eq_zero] at h
      have := mem_supp.2 hv; rw [h] at this; simp at this
    intro a ha b hb; rw [this a ha, this b hb]
  | succ j ih =>
    have : coefs D r (j + 1) ⊆ (coefs D r j ×ˢ D ×ˢ Finset.Icc 1 r).image
        fun p => Function.update p.1 p.2.1 p.2.2 := by
      intro m hm
      obtain ⟨h1, h2, h3⟩ := mem_coefs.1 hm
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (supp m).card)
      refine Finset.mem_image.2 ⟨(Function.update m v 0, v, m v), ?_, by simp⟩
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨erase_mem_coefs hm hv, h2 hv, Nat.one_le_iff_ne_zero.2 (mem_supp.1 hv), h1 v⟩
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_product, Nat.card_Icc, pow_succ]
    exact Nat.mul_le_mul ih (by simp)

lemma sum_update (m : G → ℕ) (v : G) :
    ∑ x, m x • x = ∑ x, (Function.update m v 0) x • x + m v • v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase (s := univ) (f := fun x => (Function.update m v 0) x • x)
      (h := Finset.mem_univ v)]
  have : ∑ x ∈ univ.erase v, (Function.update m v 0) x • x = ∑ x ∈ univ.erase v, m x • x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; simp [add_comm]

/-- Solutions with a prescribed value, one variable being determined up to `U` choices. -/
lemma coefs_eq_card (D : Finset G) (r U j : ℕ) (w : G) :
    ((coefs D r (j + 1)).filter fun m => (∀ v ∈ supp m, ker G (m v) ≤ U) ∧
      ∑ v, m v • v = w).card ≤ (D.card * r) ^ j * r * U := by
  set I := ((coefs D r j) ×ˢ (Finset.Icc 1 r)).filter fun p => ker G p.2 ≤ U with hI
  have : ((coefs D r (j + 1)).filter fun m => (∀ v ∈ supp m, ker G (m v) ≤ U) ∧
      ∑ v, m v • v = w) ⊆ I.biUnion fun p =>
        (univ.filter fun x : G => p.2 • x = w - ∑ v, p.1 v • v).image
          fun x => Function.update p.1 x p.2 := by
    intro m hm
    obtain ⟨hm, hk, hs⟩ := Finset.mem_filter.1 hm
    obtain ⟨h1, h2, h3⟩ := mem_coefs.1 hm
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (supp m).card)
    refine Finset.mem_biUnion.2 ⟨(Function.update m v 0, m v), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨erase_mem_coefs hm hv,
        Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (mem_supp (G := G) (m := m).1 hv), h1 v⟩⟩, hk v hv⟩
    · refine Finset.mem_image.2 ⟨v, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hs, sum_update m v]; abel
  refine (Finset.card_le_card this).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ U fun p hp => ?_).trans ?_
  · exact Finset.card_image_le.trans ((fiber_card _ _).trans (Finset.mem_filter.1 hp).2)
  · refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
    rw [Finset.card_product, Nat.card_Icc]
    exact Nat.mul_le_mul (coefs_card D r j) (by simp)

end

end ChaeLeeThreefoldSumsets
