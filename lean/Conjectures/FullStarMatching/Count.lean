import Conjectures.FullStarMatching.Tight

/-!
# Counting on lines

Edge counts of the graphs (3) for a system of lines on the centers, the number of noncollinear
triples, and the comparison of the number of short choices with a constant word.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {s q : ℕ}

/-- The number of ordered pairs excluded by the letter at the second center only. -/
noncomputable def oneSided (b : Fin s → Fin s → Fin q) (v : Word s q) : ℕ :=
  (univ.filter fun x : Fin s × Fin s => x.1 ≠ x.2 ∧ v x.1 ≠ b x.1 x.2 ∧ v x.2 = b x.2 x.1).card

/-- Equality form of (12). -/
theorem two_mul_ne_wordGraph (b : Fin s → Fin s → Fin q) (v : Word s q) :
    (2 * ne (wordGraph b v) : ℝ) + ∑ a, (ldeg b a (v a) : ℝ) + oneSided b v = s * (s - 1) := by
  have h1 : (2 * ne (wordGraph b v) : ℝ) = ∑ a, ∑ c, if (wordGraph b v).Adj a c then 1 else 0 := by
    exact_mod_cast two_mul_ne (wordGraph b v)
  have h2 : (oneSided b v : ℝ) =
      ∑ a, ∑ c, if a ≠ c ∧ v a ≠ b a c ∧ v c = b c a then 1 else 0 := by
    rw [oneSided, card_filter, Fintype.sum_prod_type]; push_cast; rfl
  have h3 : ∀ a, (ldeg b a (v a) : ℝ) = ∑ c, if a ≠ c ∧ b a c = v a then 1 else 0 := by
    intro a; rw [ldeg, card_filter]; push_cast; rfl
  rw [h1, h2, sum_congr rfl fun a _ => h3 a, ← sum_add_distrib, ← sum_add_distrib]
  have h4 : ∀ a : Fin s, ∑ c, (if (wordGraph b v).Adj a c then (1 : ℝ) else 0) +
      ∑ c, (if a ≠ c ∧ b a c = v a then (1 : ℝ) else 0) +
      ∑ c, (if a ≠ c ∧ v a ≠ b a c ∧ v c = b c a then (1 : ℝ) else 0) = s - 1 := by
    intro a
    rw [← sum_add_distrib, ← sum_add_distrib]
    have : ∀ c, ((if (wordGraph b v).Adj a c then (1 : ℝ) else 0) +
        (if a ≠ c ∧ b a c = v a then (1 : ℝ) else 0) +
        (if a ≠ c ∧ v a ≠ b a c ∧ v c = b c a then (1 : ℝ) else 0)) =
        1 - if a = c then 1 else 0 := by
      intro c
      have hadj : (wordGraph b v).Adj a c ↔ a ≠ c ∧ v a ≠ b a c ∧ v c ≠ b c a := Iff.rfl
      by_cases k1 : a = c
      · simp [k1]
      · by_cases k2 : v a = b a c
        · simp [hadj, k1, k2]
        · by_cases k3 : v c = b c a <;> simp [hadj, k1, k2, k3, Ne.symm k2]
    rw [sum_congr rfl fun c _ => this c, sum_sub_distrib]; simp
  rw [sum_congr rfl fun a _ => h4 a]; simp; ring

/-- Triples of centers with three different letters, that is, noncollinear triples. -/
noncomputable def noncol (b : Fin s → Fin s → Fin q) : Finset (Finset (Fin s)) :=
  (univ.powersetCard 3).filter fun e =>
    ∀ a ∈ e, ∀ c ∈ e, ∀ d ∈ e, a ≠ c → a ≠ d → c ≠ d → b a c ≠ b a d

theorem noncol_triple (b : Fin s → Fin s → Fin q) : IsTripleSystem (noncol b) := fun _ he =>
  (mem_powersetCard.1 (mem_filter.1 he).1).2

theorem mem_noncol {b : Fin s → Fin s → Fin q} (hb : IsLines b) (a c d : Fin s) :
    ({a, c, d} : Finset (Fin s)) ∈ noncol b ↔ a ≠ c ∧ a ≠ d ∧ b a c ≠ b a d := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := Sys.triple_ne (noncol_triple b) h
    exact ⟨h1, h2, (mem_filter.1 h).2 a (by simp) c (by simp) d (by simp) h1 h2 h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 : c ≠ d := fun h => h3 (by rw [h])
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, card_eq_three.2 ⟨a, c, d, h1, h2, h4, rfl⟩⟩, ?_⟩
    have k1 : b c a ≠ b c d := fun h => h3 (hb c a d h1.symm h4 h2 h)
    have k2 : b d a ≠ b d c := fun h => h3 ((hb d a c h2.symm h4.symm h1 h).symm)
    intro x hx y hy z hz
    simp only [mem_insert, mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> intro e1 e2 e3 <;>
      first
      | exact absurd rfl e1
      | exact absurd rfl e2
      | exact absurd rfl e3
      | exact h3
      | exact h3.symm
      | exact k1
      | exact k1.symm
      | exact k2
      | exact k2.symm

theorem six_mul_noncol {b : Fin s → Fin s → Fin q} (hb : IsLines b) :
    (6 * (noncol b).card : ℝ) = ∑ a, (((s : ℝ) - 1) ^ 2 - ∑ j, (ldeg b a j : ℝ) ^ 2) := by
  have h1 : (6 * (noncol b).card : ℝ) =
      ∑ a, ∑ c, ∑ d, if ({a, c, d} : Finset (Fin s)) ∈ noncol b then 1 else 0 := by
    exact_mod_cast six_mul_card (noncol_triple b)
  rw [h1]
  refine sum_congr rfl fun a _ => ?_
  have h2 : ∑ j, (ldeg b a j : ℝ) ^ 2 =
      ∑ c, ∑ d, if a ≠ c ∧ a ≠ d ∧ b a c = b a d then 1 else 0 := by
    have : ∀ j, (ldeg b a j : ℝ) ^ 2 = ∑ c, ∑ d,
        (if a ≠ c ∧ b a c = j then (1 : ℝ) else 0) * if a ≠ d ∧ b a d = j then 1 else 0 := by
      intro j
      rw [← sum_mul_sum, ldeg, card_filter]; push_cast; ring
    rw [sum_congr rfl fun j _ => this j, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    by_cases k1 : a = c
    · simp [k1]
    · by_cases k2 : a = d
      · simp [k2]
      · rw [sum_eq_single (b a d)]
        · simp [k1, k2]
        · intro j _ hj; simp [Ne.symm hj]
        · simp
  have h3 : ((s : ℝ) - 1) ^ 2 = ∑ c, ∑ d, if a ≠ c ∧ a ≠ d then 1 else 0 := by
    have k1 : ∑ c, (if a ≠ c then (1 : ℝ) else 0) = s - 1 := by
      have : ∀ c, (if a ≠ c then (1 : ℝ) else 0) = 1 - if a = c then 1 else 0 := by
        intro c; by_cases h : a = c <;> simp [h]
      rw [sum_congr rfl fun c _ => this c, sum_sub_distrib]; simp
    rw [pow_two, ← k1, sum_mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    by_cases h : a = c <;> by_cases h' : a = d <;> simp [h, h']
  rw [h2, h3, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [mem_noncol hb]
  by_cases k1 : a = c <;> by_cases k2 : a = d <;> by_cases k3 : b a c = b a d <;>
    simp [k1, k2, k3]

/-! ### Short lines -/

section Short

variable {r : ℕ} {b : Fin s → Fin s → Fin (r + 1)} {σ : Fin s → Fin (r + 1)}

/-- The line of `a` and `c` is short at both or at neither. -/
theorem short_iff (hb : IsLines b) (hd : ∀ a j, ldeg b a j + (if j = σ a then 1 else 0) = r - 1)
    {a c : Fin s} (h : a ≠ c) : b a c = σ a ↔ b c a = σ c := by
  have h1 := hd a (b a c)
  have h2 := hd c (b c a)
  rw [hb.ldeg_eq h] at h1
  by_cases h3 : b a c = σ a <;> by_cases h4 : b c a = σ c <;> simp [h3, h4] at h1 h2 ⊢ <;> omega

/-- The points whose short line misses a given long line. -/
theorem card_parallel_short (hr : 2 ≤ r) (hs : s + 1 = r ^ 2) (hb : IsLines b)
    (hd : ∀ a j, ldeg b a j + (if j = σ a then 1 else 0) = r - 1) {a₀ : Fin s} {j₀ : Fin (r + 1)}
    (h0 : j₀ ≠ σ a₀) :
    (univ.filter fun a => ∀ c ∈ Ln b a₀ j₀, a ∉ Ln b c (σ c)).card = r - 1 := by
  have hc0 : (Ln b a₀ j₀).card = r := by
    have := hd a₀ j₀; rw [card_Ln]; simp [h0] at this; omega
  have hcs : ∀ c, (Ln b c (σ c)).card = r - 1 := by
    intro c; have := hd c (σ c); rw [card_Ln]; simpa using this
  have hsub : ∀ c ∈ Ln b a₀ j₀, ∃ j, Ln b a₀ j₀ = Ln b c j ∧ j ≠ σ c := by
    intro c hc
    rcases mem_Ln.1 hc with rfl | ⟨h1, rfl⟩
    · exact ⟨j₀, rfl, h0⟩
    · exact ⟨_, hb.Ln_eq h1, fun h => h0 ((short_iff hb hd h1).2 h)⟩
  have hdisj : ∀ c ∈ Ln b a₀ j₀, ∀ c' ∈ Ln b a₀ j₀, c ≠ c' →
      Disjoint (Ln b c (σ c)) (Ln b c' (σ c')) := by
    intro c hc c' hc' hne
    rw [disjoint_left]
    intro a ha ha'
    -- the two short lines coincide and contain `c` and `c'`
    have k1 : Ln b c (σ c) = Ln b a (σ a) := by
      rcases mem_Ln.1 ha with rfl | ⟨h1, h2⟩
      · rfl
      · rw [← h2, hb.Ln_eq h1, (short_iff hb hd h1).1 h2]
    have k2 : Ln b c' (σ c') = Ln b a (σ a) := by
      rcases mem_Ln.1 ha' with rfl | ⟨h1, h2⟩
      · rfl
      · rw [← h2, hb.Ln_eq h1, (short_iff hb hd h1).1 h2]
    have k3 : c' ∈ Ln b c (σ c) := by rw [k1, ← k2]; exact mem_Ln.2 (Or.inl rfl)
    obtain ⟨j, hj, hjc⟩ := hsub c hc
    rw [hj] at hc'
    rcases mem_Ln.1 k3 with h | ⟨-, h1⟩
    · exact hne h.symm
    · rcases mem_Ln.1 hc' with h | ⟨-, h2⟩
      · exact hne h.symm
      · exact hjc (h2.symm.trans h1)
  have h1 : (univ.filter fun a => ¬ ∀ c ∈ Ln b a₀ j₀, a ∉ Ln b c (σ c)) =
      (Ln b a₀ j₀).biUnion fun c => Ln b c (σ c) := by
    ext a; simp
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin s)))
    (fun a => ∀ c ∈ Ln b a₀ j₀, a ∉ Ln b c (σ c))
  rw [h1, card_biUnion hdisj, sum_congr rfl fun c _ => hcs c, sum_const, hc0, card_univ,
    Fintype.card_fin, smul_eq_mul] at h2
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2 ⊢
  nlinarith

/-- The two comparisons following (12). -/
theorem short_choices (hr : 2 ≤ r) (hs : s + 1 = r ^ 2) (hb : IsLines b)
    (hd : ∀ a j, ldeg b a j + (if j = σ a then 1 else 0) = r - 1) (v : Word s (r + 1)) :
    |((univ.filter fun a => v a = σ a).card : ℤ) - (r - 1 : ℕ)| ≤ oneSided b v ∨
      |((univ.filter fun a => v a = σ a).card : ℤ) - s| ≤ oneSided b v := by
  have hinj : ∀ (D : Finset (Fin s)), (∀ a ∈ D, ∃ c, a ≠ c ∧ v a = b a c ∧ v c ≠ b c a) →
      D.card ≤ oneSided b v := by
    intro D hD
    choose! f hf using hD
    refine card_le_card_of_injOn (fun a => (f a, a)) (fun a ha => ?_) fun a _ c _ h =>
      (Prod.ext_iff.1 h).2
    obtain ⟨h1, h2, h3⟩ := hf a ha
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1.symm, h3, h2⟩)
  by_cases hA : ∃ a₀, v a₀ ≠ σ a₀ ∧ ∀ c, a₀ ≠ c → v a₀ = b a₀ c → v c = b c a₀
  · left
    obtain ⟨a₀, h0, hv⟩ := hA
    have hX := card_parallel_short hr hs hb hd h0
    set X := univ.filter fun a => ∀ c ∈ Ln b a₀ (v a₀), a ∉ Ln b c (σ c) with hXdef
    set Y := univ.filter fun a => v a = σ a with hY
    have hl : ∀ c ∈ Ln b a₀ (v a₀), Ln b c (v c) = Ln b a₀ (v a₀) ∧ v c ≠ σ c := by
      intro c hc
      rcases mem_Ln.1 hc with rfl | ⟨h1, h2⟩
      · exact ⟨rfl, h0⟩
      · have h3 := hv c h1 h2.symm
        refine ⟨by rw [h3, ← hb.Ln_eq h1, h2], fun h => h0 ?_⟩
        rw [← h2]; exact (short_iff hb hd h1).2 (h3.symm.trans h)
    have hcard0 : (Ln b a₀ (v a₀)).card = r := by
      have := hd a₀ (v a₀); rw [card_Ln]; simp [h0] at this; omega
    -- every disagreement gives a one-sided exclusion
    have key : ∀ a, (a ∈ Y ↔ a ∉ X) → ∃ c, a ≠ c ∧ v a = b a c ∧ v c ≠ b c a := by
      intro a ha
      have hout : a ∉ Ln b a₀ (v a₀) := by
        intro hin
        have h1 : a ∉ Y := fun h => (hl a hin).2 (mem_filter.1 h).2
        have h2 : a ∉ X := fun h => (mem_filter.1 h).2 a hin (mem_Ln.2 (Or.inl rfl))
        exact h1 (ha.2 h2)
      have hne : ∀ c ∈ Ln b a₀ (v a₀), a ≠ c := fun c hc h => hout (h ▸ hc)
      have hvc : ∀ c ∈ Ln b a₀ (v a₀), v c ≠ b c a := by
        intro c hc h
        apply hout
        rw [← (hl c hc).1]; exact mem_Ln.2 (Or.inr ⟨(hne c hc).symm, h.symm⟩)
      suffices h : ∃ c ∈ Ln b a₀ (v a₀), v a = b a c by
        obtain ⟨c, hc, h⟩ := h
        exact ⟨c, hne c hc, h, hvc c hc⟩
      by_cases hYa : a ∈ Y
      · have h1 := ha.1 hYa
        rw [hXdef, mem_filter] at h1
        push Not at h1
        obtain ⟨c, hc, h2⟩ := h1 (mem_univ _)
        rcases mem_Ln.1 h2 with rfl | ⟨h3, h4⟩
        · exact absurd hc hout
        · exact ⟨c, hc, (mem_filter.1 hYa).2.trans ((short_iff hb hd h3).1 h4).symm⟩
      · have hXa : a ∈ X := by by_contra h; exact hYa (ha.2 h)
        have h1 : ∀ c ∈ Ln b a₀ (v a₀), b a c ≠ σ a := by
          intro c hc h
          exact (mem_filter.1 hXa).2 c hc (mem_Ln.2 (Or.inr ⟨(hne c hc).symm,
            (short_iff hb hd (hne c hc)).1 h⟩))
        have h2 : Set.InjOn (b a) (Ln b a₀ (v a₀)) := by
          intro c hc c' hc' h
          by_contra hcc
          have h3 := hb a c c' (hne c hc) (hne c' hc') hcc h
          have h4 : c' ∈ Ln b c (v c) := by rw [(hl c hc).1]; exact hc'
          rcases mem_Ln.1 h4 with h5 | ⟨-, h5⟩
          · exact hcc h5.symm
          · exact hvc c hc (h5.symm.trans h3.symm)
        have h3 : (Ln b a₀ (v a₀)).image (b a) = univ.erase (σ a) := by
          apply eq_of_subset_of_card_le
          · intro j hj
            obtain ⟨c, hc, rfl⟩ := mem_image.1 hj
            exact mem_erase.2 ⟨h1 c hc, mem_univ _⟩
          · rw [card_image_of_injOn h2, hcard0, card_erase_of_mem (mem_univ _), card_univ,
              Fintype.card_fin]; omega
        have h4 : v a ∈ (Ln b a₀ (v a₀)).image (b a) := by
          rw [h3]; exact mem_erase.2 ⟨fun h => hYa (mem_filter.2 ⟨mem_univ _, h⟩), mem_univ _⟩
        obtain ⟨c, hc, h⟩ := mem_image.1 h4
        exact ⟨c, hc, h.symm⟩
    have h1 : (Y \ X).card ≤ oneSided b v := hinj _ fun a ha => key a (by
      have := mem_sdiff.1 ha; tauto)
    have h2 : (X \ Y).card ≤ oneSided b v := hinj _ fun a ha => key a (by
      have := mem_sdiff.1 ha; tauto)
    have h3 := card_sdiff_add_card_inter Y X
    have h4 := card_sdiff_add_card_inter X Y
    rw [inter_comm] at h4
    rw [← hX, abs_le]; omega
  · right
    push Not at hA
    have h1 := hinj (univ.filter fun a => ¬ v a = σ a) fun a ha => hA a (mem_filter.1 ha).2
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin s))) (fun a => v a = σ a)
    rw [card_univ, Fintype.card_fin] at h2
    rw [abs_le]; omega

end Short

end FullStarMatching
