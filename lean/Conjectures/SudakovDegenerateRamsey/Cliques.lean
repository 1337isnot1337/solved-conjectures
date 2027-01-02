import Conjectures.SudakovDegenerateRamsey.Host
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Counting monochromatic cliques

In every two-colouring of a large set one of the colours has many ordered cliques.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- The families of distinct pairwise adjacent vertices of `U`, indexed by `κ`. -/
def clq (K : SimpleGraph V) (U : Finset V) (κ : Type*) [Fintype κ] : Finset (κ → V) :=
  {y | (∀ i, y i ∈ U) ∧ ∀ i j, i ≠ j → K.Adj (y i) (y j)}

lemma mem_clq {K : SimpleGraph V} {U : Finset V} {y : κ → V} :
    y ∈ clq K U κ ↔ (∀ i, y i ∈ U) ∧ ∀ i j, i ≠ j → K.Adj (y i) (y j) := by simp [clq]

lemma card_clq_equiv (K : SimpleGraph V) (U : Finset V) (e : κ ≃ κ') :
    #(clq K U κ) = #(clq K U κ') := by
  refine card_bij' (fun y _ => y ∘ e.symm) (fun y _ => y ∘ e) ?_ ?_ ?_ ?_
  · intro y hy; rw [mem_clq] at hy ⊢
    exact ⟨fun i => hy.1 _, fun i j h => hy.2 _ _ fun h' => h (e.symm.injective h')⟩
  · intro y hy; rw [mem_clq] at hy ⊢
    exact ⟨fun i => hy.1 _, fun i j h => hy.2 _ _ fun h' => h (e.injective h')⟩
  · intro y _; ext i; simp
  · intro y _; ext i; simp

lemma clq_mono (K : SimpleGraph V) {U U' : Finset V} (h : U ⊆ U') : clq K U κ ⊆ clq K U' κ :=
  fun y hy => by rw [mem_clq] at hy ⊢; exact ⟨fun i => h (hy.1 i), hy.2⟩

lemma card_clq_le (K : SimpleGraph V) (U : Finset V) : #(clq K U κ) ≤ #U ^ Fintype.card κ := by
  have : clq K U κ ⊆ Fintype.piFinset fun _ => U := fun y hy => by
    rw [Fintype.mem_piFinset]; exact (mem_clq.mp hy).1
  simpa using card_le_card this

/-- Extending a clique by a first vertex. -/
lemma sum_clq_le (K : SimpleGraph V) (U : Finset V) (a : ℕ) :
    ∑ x ∈ U, #(clq K (nb K x U) (Fin a)) ≤ #(clq K U (Fin (a + 1))) := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p => Fin.cons p.1 p.2) ?_ ?_
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := mem_sigma.mp h
    rw [mem_clq] at hy
    rw [mem_coe, mem_clq]
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hx
      · simpa using (mem_nb.mp (hy.1 i)).1
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; simpa using (mem_nb.mp (hy.1 j)).2
      · intro _; simpa using (mem_nb.mp (hy.1 i)).2.symm
      · intro h; simpa using hy.2 i j fun h' => h (by rw [h'])
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    obtain ⟨rfl, rfl⟩ := Fin.cons_injective2 h
    rfl

/-- **Supersaturation.** -/
lemma exists_many_cliques (G : SimpleGraph V) (M n : ℕ) :
    ∀ (e : Bool → ℕ) (U : Finset V), e true + e false = n → (∀ c, e c ≤ M) → 2 ^ n ≤ #U →
      ∃ c, (#U : ℝ) ^ e c ≤ 4 ^ (M * n) * #(clq (hue G c) U (Fin (e c))) := by
  induction n with
  | zero =>
    intro e U he _ _
    refine ⟨true, ?_⟩
    have h : e true = 0 := by omega
    rw [h]; simp [clq]
  | succ n ih =>
    intro e U he heM hU
    by_cases h0 : ∃ c, e c = 0
    · obtain ⟨c, hc⟩ := h0
      refine ⟨c, ?_⟩
      have h1 : #(clq (hue G c) U (Fin (e c))) = 1 := by rw [hc]; simp [clq]
      rw [h1, hc]; simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
    push Not at h0
    have hU2 : 2 ≤ #U := le_trans (by rw [pow_succ]; have : 0 < 2 ^ n := by positivity
                                      omega) hU
    let X : Bool → Finset V := fun c => {x ∈ U | #U ≤ 2 * #(nb (hue G c) x U) + 1}
    have hcov : U ⊆ X true ∪ X false := by
      intro x hx
      have h1 : U.erase x ⊆ nb (hue G true) x U ∪ nb (hue G false) x U := by
        intro y hy
        obtain ⟨hne, hyU⟩ := mem_erase.mp hy
        rw [mem_union, mem_nb, mem_nb]
        by_cases h : (hue G true).Adj x y
        · exact .inl ⟨hyU, h⟩
        · exact .inr ⟨hyU, hue_cover G true hne.symm h⟩
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      rw [card_erase_of_mem hx] at h2
      simp only [X, mem_union, mem_filter]
      by_cases h3 : #U ≤ 2 * #(nb (hue G true) x U) + 1
      · exact .inl ⟨hx, h3⟩
      · exact .inr ⟨hx, by omega⟩
    have hmaj : ∃ c, #U ≤ 2 * #(X c) := by
      have h1 := (card_le_card hcov).trans (card_union_le _ _)
      by_cases h : #U ≤ 2 * #(X true)
      · exact ⟨true, h⟩
      · exact ⟨false, by omega⟩
    obtain ⟨c, hc⟩ := hmaj
    obtain ⟨a, ha⟩ : ∃ a, e c = a + 1 := ⟨e c - 1, by have := h0 c; omega⟩
    have hsum : (Function.update e c a) true + (Function.update e c a) false = n := by
      cases c <;> simp <;> omega
    have hIH : ∀ x ∈ X c, ∃ c', (#U / 4 : ℝ) ^ (Function.update e c a) c' ≤ 4 ^ (M * n) *
        #(clq (hue G c') (nb (hue G c) x U) (Fin ((Function.update e c a) c'))) := by
      intro x hx
      have h1 := (mem_filter.mp hx).2
      obtain ⟨c', h2⟩ := ih (Function.update e c a) (nb (hue G c) x U) hsum (fun c' => by
        by_cases h : c' = c
        · subst h; rw [Function.update_self]; have := heM c'; omega
        · rw [Function.update_of_ne h]; exact heM c') (by rw [pow_succ] at hU; omega)
      refine ⟨c', le_trans ?_ h2⟩
      gcongr
      rw [div_le_iff₀ (by norm_num)]
      have : #U ≤ #(nb (hue G c) x U) * 4 := by omega
      exact_mod_cast this
    have h4 : (4 : ℝ) ^ (M * (n + 1)) = 4 ^ M * 4 ^ (M * n) := by rw [← pow_add]; ring_nf
    by_cases hoth : ∃ x ∈ X c, ∃ c', c' ≠ c ∧ (#U / 4 : ℝ) ^ (Function.update e c a) c' ≤
        4 ^ (M * n) * #(clq (hue G c') (nb (hue G c) x U) (Fin ((Function.update e c a) c')))
    · obtain ⟨x, -, c', hne, h1⟩ := hoth
      refine ⟨c', ?_⟩
      rw [Function.update_of_ne hne, div_pow, div_le_iff₀ (by positivity)] at h1
      have h2 : (4 : ℝ) ^ e c' ≤ 4 ^ M := pow_le_pow_right₀ (by norm_num) (heM c')
      have h3 : (#(clq (hue G c') (nb (hue G c) x U) (Fin (e c'))) : ℝ) ≤
          #(clq (hue G c') U (Fin (e c'))) := by
        exact_mod_cast card_le_card (clq_mono _ (nb_subset _ _ _))
      calc _ ≤ _ := h1
        _ ≤ 4 ^ (M * n) * #(clq (hue G c') U (Fin (e c'))) * 4 ^ M := by gcongr
        _ = _ := by rw [h4]; ring
    · push Not at hoth
      refine ⟨c, ?_⟩
      have h1 : ∀ x ∈ X c, (#U / 4 : ℝ) ^ a ≤
          4 ^ (M * n) * #(clq (hue G c) (nb (hue G c) x U) (Fin a)) := by
        intro x hx
        obtain ⟨c', h2⟩ := hIH x hx
        by_cases h : c' = c
        · subst h; rwa [Function.update_self] at h2
        · exact absurd h2 (not_le.mpr (hoth x hx c' h))
      have h2 : (#(X c) : ℝ) * (#U / 4) ^ a ≤ 4 ^ (M * n) * #(clq (hue G c) U (Fin (a + 1))) := by
        calc _ = ∑ x ∈ X c, (#U / 4 : ℝ) ^ a := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ X c, 4 ^ (M * n) * (#(clq (hue G c) (nb (hue G c) x U) (Fin a)) : ℝ) :=
            sum_le_sum h1
          _ ≤ 4 ^ (M * n) * ∑ x ∈ U, (#(clq (hue G c) (nb (hue G c) x U) (Fin a)) : ℝ) := by
            rw [← mul_sum]
            gcongr
            exact filter_subset _ _
          _ ≤ _ := by
            gcongr; exact_mod_cast sum_clq_le (hue G c) U a
      have h3 : (#U : ℝ) ≤ 2 * #(X c) := by exact_mod_cast hc
      have h5 : (4 : ℝ) ^ (a + 1) ≤ 4 ^ M := pow_le_pow_right₀ (by norm_num) (ha ▸ heM c)
      rw [ha]
      calc (#U : ℝ) ^ (a + 1) = 4 ^ (a + 1) * (#U / 4 * (#U / 4) ^ a) := by
            rw [← pow_succ', ← mul_pow]; congr 1; ring
        _ ≤ 4 ^ M * (#(X c) * (#U / 4) ^ a) := by gcongr; linarith
        _ ≤ 4 ^ M * (4 ^ (M * n) * #(clq (hue G c) U (Fin (a + 1)))) := by gcongr
        _ = _ := by rw [h4]; ring

/-- Some colour has a block length where the density of cliques does not drop much. -/
lemma exists_block (G : SimpleGraph V) {q b : ℕ} (hq : 1 ≤ q) {U : Finset V}
    (hU : 2 ^ (4 * q * b) ≤ #U) :
    ∃ c, ∃ h, q < h ∧ 0 < #(clq (hue G c) U (Fin (h * b))) ∧ (#(clq (hue G c) U (Fin ((h - 1) * b))) : ℝ) * #U ^ b ≤
      2 ^ (16 * q * b ^ 2) * #(clq (hue G c) U (Fin (h * b))) := by
  obtain ⟨c, hc⟩ := exists_many_cliques G (2 * q * b) (4 * q * b) (fun _ => 2 * q * b) U
    (by ring) (fun _ => le_rfl) hU
  refine ⟨c, ?_⟩
  by_contra hcon
  push Not at hcon
  have hUpos : (0 : ℝ) < #U := by exact_mod_cast lt_of_lt_of_le (by positivity) hU
  have hpos : ∀ h ≤ 2 * q, 0 < #(clq (hue G c) U (Fin (h * b))) := by
    intro h hh
    have h1 : 0 < #(clq (hue G c) U (Fin (2 * q * b))) := by
      by_contra h0
      have h2 : #(clq (hue G c) U (Fin (2 * q * b))) = 0 := by omega
      have h3 : (#U : ℝ) ^ (2 * q * b) ≤ 0 := by simpa [h2] using hc
      exact absurd h3 (not_le.mpr (by positivity))
    obtain ⟨y, hy⟩ := card_pos.mp h1
    rw [mem_clq] at hy
    have hle : h * b ≤ 2 * q * b := Nat.mul_le_mul_right _ hh
    exact card_pos.mpr ⟨y ∘ Fin.castLE hle, mem_clq.mpr ⟨fun i => hy.1 _, fun i j hij =>
      hy.2 _ _ fun h' => hij (Fin.castLE_injective hle h')⟩⟩
  set β : ℝ := 2 ^ (16 * q * b ^ 2)
  have key : ∀ j < q, β ^ (j + 1) * #(clq (hue G c) U (Fin ((q + (j + 1)) * b))) <
      (#U : ℝ) ^ ((q + (j + 1)) * b) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hcon (q + 1) (by omega) (hpos _ (by omega))
      rw [Nat.add_sub_cancel] at h1
      have h2 : (#(clq (hue G c) U (Fin (q * b))) : ℝ) ≤ #U ^ (q * b) := by
        have := card_clq_le (κ := Fin (q * b)) (hue G c) U
        rw [Fintype.card_fin] at this; exact_mod_cast this
      calc _ = β * #(clq (hue G c) U (Fin ((q + 1) * b))) := by rw [zero_add, pow_one]
        _ < _ := h1
        _ ≤ #U ^ (q * b) * #U ^ b := by gcongr
        _ = _ := by rw [← pow_add]; congr 1; ring
    | succ j ih =>
      intro hj
      have h1 := hcon (q + (j + 1 + 1)) (by omega) (hpos _ (by omega))
      have ih := ih (by omega)
      rw [show q + (j + 1 + 1) - 1 = q + (j + 1) by omega] at h1
      calc _ = β ^ (j + 1) * (β * #(clq (hue G c) U (Fin ((q + (j + 1 + 1)) * b)))) := by
            rw [pow_succ β (j + 1)]; ring
        _ < β ^ (j + 1) * (#(clq (hue G c) U (Fin ((q + (j + 1)) * b))) * #U ^ b) := by gcongr
        _ = β ^ (j + 1) * #(clq (hue G c) U (Fin ((q + (j + 1)) * b))) * #U ^ b := by ring
        _ ≤ #U ^ ((q + (j + 1)) * b) * #U ^ b := by gcongr
        _ = _ := by rw [← pow_add]; congr 1; ring
  have h1 := key (q - 1) (by omega)
  rw [Nat.sub_add_cancel hq, show (q + q) * b = 2 * q * b by ring] at h1
  have h2 : β ^ q = 4 ^ (2 * q * b * (4 * q * b)) := by
    simp only [β]
    rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  rw [h2] at h1
  exact absurd hc (not_le.mpr h1)

end

end SudakovDegenerateRamsey
