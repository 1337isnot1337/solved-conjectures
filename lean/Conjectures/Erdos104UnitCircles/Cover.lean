import Conjectures.Erdos104UnitCircles.Support

/-!
# Points covered by many curves
-/

open MvPolynomial ComplexConjugate Finset

namespace Erdos104UnitCircles

/-- Points with labels in `Fin m` split into at most `2 * m` blocks of bounded size, each with one
label. -/
lemma exists_blocks {α : Type*} {m N s : ℕ} (hs : 0 < s) (hN : N ≤ m * s) (P : Finset α) (hP : #P ≤ N)
    (j : α → Fin m) : ∃ (L : Finset (Σ _ : Fin m, ℕ)) (l : α → Σ _ : Fin m, ℕ), #L ≤ 2 * m ∧
      (∀ p ∈ P, l p ∈ L) ∧ (∀ p, (l p).1 = j p) ∧ ∀ x, #{p ∈ P | l p = x} ≤ s := by
  classical
  let A : Fin m → Finset α := fun k => P.filter fun p => j p = k
  let ix : Fin m → α → ℕ := fun k p => if h : p ∈ A k then ((A k).equivFin ⟨p, h⟩ : ℕ) else 0
  have hix : ∀ k, ∀ p ∈ A k, ix k p < #(A k) := fun k p hp => by
    simp only [ix, dite_eq_left hp]; exact Fin.is_lt _
  have hixinj : ∀ k, ∀ p ∈ A k, ∀ q ∈ A k, ix k p = ix k q → p = q := by
    intro k p hp q hq h
    simp only [ix, dite_eq_left hp, dite_eq_left hq] at h
    exact congrArg Subtype.val ((A k).equivFin.injective (Fin.ext h))
  let idx : α → ℕ := fun p => ix (j p) p
  have hmem : ∀ p ∈ P, p ∈ A (j p) := fun p hp => Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hidx : ∀ p ∈ P, idx p < #(A (j p)) := fun p hp => hix _ p (hmem p hp)
  have hinj : ∀ p ∈ P, ∀ q ∈ P, j p = j q → idx p = idx q → p = q := by
    intro p hp q hq hj hi
    refine hixinj (j p) p (hmem p hp) q (by rw [hj]; exact hmem q hq) (hi.trans ?_)
    simp only [idx, hj]
  refine ⟨Finset.univ.sigma fun k => Finset.range (#(A k) / s + 1), fun p => ⟨j p, idx p / s⟩, ?_, ?_,
    fun _ => rfl, ?_⟩
  · rw [Finset.card_sigma]
    simp only [Finset.card_range, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    have h1 : (∑ k, #(A k) / s) * s ≤ m * s := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun k _ => Nat.div_mul_le_self _ _).trans ?_
      rw [← Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_coe.mpr (Finset.mem_univ (j p)))]
      exact hP.trans hN
    have := Nat.le_of_mul_le_mul_right h1 hs
    omega
  · intro p hp
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (hidx p hp).le)
  · rintro ⟨k, q⟩
    have h1 : #{p ∈ P | (⟨j p, idx p / s⟩ : Σ _ : Fin m, ℕ) = ⟨k, q⟩} ≤ #(Finset.Ico (q * s) (q * s + s)) := by
      refine Finset.card_le_card_of_injOn idx (fun p hp => ?_) fun p hp p' hp' h => ?_
      · obtain ⟨-, hp⟩ := Finset.mem_filter.mp hp
        simp only [Sigma.mk.injEq, heq_eq_eq] at hp
        rw [Finset.coe_Ico, Set.mem_Ico]
        have h1 := Nat.div_add_mod (idx p) s
        have h2 := Nat.mod_lt (idx p) hs
        rw [hp.2, mul_comm] at h1
        omega
      · obtain ⟨hp1, hp⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1', hp'⟩ := Finset.mem_filter.mp hp'
        simp only [Sigma.mk.injEq, heq_eq_eq] at hp hp'
        exact hinj p hp1 p' hp1' (hp.1.trans hp'.1.symm) h
    simpa using h1

/-- The bound for points covered by `m` curves. -/
theorem card_le_cover {κ : ℕ → ℝ} {θ : ℝ} (hκ : Admissible κ θ) {m N d : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    {G : Fin m → MvPolynomial (Fin 2) ℂ} (hG : ∀ j, G j ≠ 0) (hd : ∀ j, (G j).totalDegree ≤ d)
    {P : Finset ℂ} (hPN : #P ≤ N) (hP : ∀ p ∈ P, ∃ j, aeval ![p, conj p] (G j) = 0) {T : Finset ℂ}
    (hT : ∀ c ∈ T, Spans (fun _ => P) c) :
    (#T : ℝ) ≤ 8 * (6 : ℝ) ^ θ * κ (6 * (3 * d) ^ 3) * ((m : ℝ) ^ (3 - θ) * (N : ℝ) ^ θ) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  choose! j hj using hP
  let s := N / m + 1
  have hNs : N ≤ m * s := by
    have := Nat.div_add_mod N m
    have := Nat.mod_lt N hm
    simp only [s]; nlinarith
  obtain ⟨L, l, hL, hlL, hlj, hcard⟩ := exists_blocks (Nat.succ_pos (N / m)) hNs P hPN j
  let I := Fintype.piFinset fun _ : Fin 3 => L
  let Pg : (Fin 3 → Σ _ : Fin m, ℕ) → Finset ℂ := fun g => P.filter fun p => ∃ i, l p = g i
  have hcover : T ⊆ I.biUnion fun g => T.filter (Spans fun _ => Pg g) := by
    intro c hc
    obtain ⟨p, hp, h⟩ := hT c hc
    exact Finset.mem_biUnion.mpr ⟨fun i => l (p i), Fintype.mem_piFinset.mpr fun i => hlL _ (h i).1,
      Finset.mem_filter.mpr ⟨hc, p, hp, fun i => ⟨Finset.mem_filter.mpr ⟨(h i).1, i, rfl⟩, (h i).2⟩⟩⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hθ0 : 0 ≤ θ := zero_le_one.trans hκ.one_le
  have hblock : ∀ g, (#(Pg g) : ℝ) ≤ 6 * (N / m) := by
    intro g
    have h1 : #(Pg g) ≤ 3 * s := by
      have h2 : Pg g ⊆ Finset.univ.biUnion fun i : Fin 3 => P.filter fun p => l p = g i := by
        intro p hp
        obtain ⟨hp, i, hi⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hi⟩⟩
      refine (Finset.card_le_card h2).trans (Finset.card_biUnion_le.trans ?_)
      refine (Finset.sum_le_sum fun i _ => hcard (g i)).trans (le_of_eq ?_)
      simp [s]
    have h3 : (s : ℝ) ≤ 2 * (N / m) := by
      have h4 : ((N / m : ℕ) : ℝ) ≤ N / m := Nat.cast_div_le
      have h5 : (1 : ℝ) ≤ N / m := by rw [le_div_iff₀ hm0]; exact_mod_cast (by simpa using hmN)
      simp only [s]; push_cast; linarith
    have h6 : (#(Pg g) : ℝ) ≤ 3 * s := by exact_mod_cast h1
    linarith
  have hone : ∀ g, (#(T.filter (Spans fun _ => Pg g)) : ℝ)
      ≤ κ (6 * (3 * d) ^ 3) * (6 * (N / m)) ^ θ := by
    intro g
    have hne : G (g 0).1 * G (g 1).1 * G (g 2).1 ≠ 0 := mul_ne_zero (mul_ne_zero (hG _) (hG _)) (hG _)
    have hdeg : (G (g 0).1 * G (g 1).1 * G (g 2).1).totalDegree ≤ 3 * d := by
      have := td_mul (td_mul (hd (g 0).1) (hd (g 1).1)) (hd (g 2).1)
      omega
    refine (card_le_support hκ hne (P := Pg g) ?_ fun c hc => (Finset.mem_filter.mp hc).2).trans ?_
    · intro p hp
      obtain ⟨hp, i, hi⟩ := Finset.mem_filter.mp hp
      have h0 := hj p hp
      rw [← hlj, hi] at h0
      rw [map_mul, map_mul]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 <;> simp [h0]
    · refine mul_le_mul (hκ.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdeg 3)))
        (Real.rpow_le_rpow (by positivity) (hblock g) hθ0) (by positivity) (hκ.nonneg _)
  have hI : (#I : ℝ) ≤ 8 * (m : ℝ) ^ 3 := by
    have : #I ≤ (2 * m) ^ 3 := by
      rw [Fintype.card_piFinset_const]; exact Nat.pow_le_pow_left hL 3
    calc (#I : ℝ) ≤ ((2 * m) ^ 3 : ℕ) := by exact_mod_cast this
      _ = _ := by push_cast; ring
  have hκ0 := hκ.nonneg (6 * (3 * d) ^ 3)
  calc (#T : ℝ) ≤ ∑ g ∈ I, (#(T.filter (Spans fun _ => Pg g)) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ I, κ (6 * (3 * d) ^ 3) * (6 * (N / m) : ℝ) ^ θ := Finset.sum_le_sum fun g _ => hone g
    _ = #I * (κ (6 * (3 * d) ^ 3) * (6 * (N / m) : ℝ) ^ θ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 8 * (m : ℝ) ^ 3 * (κ (6 * (3 * d) ^ 3) * (6 * (N / m) : ℝ) ^ θ) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.div_rpow hN0 hm0.le, Real.rpow_sub hm0]
      have : (m : ℝ) ^ (3 : ℝ) = (m : ℝ) ^ 3 := by norm_cast
      rw [this]
      field_simp

end Erdos104UnitCircles
