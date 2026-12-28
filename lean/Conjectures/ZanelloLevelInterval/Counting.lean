import Conjectures.ZanelloLevelInterval.Monomial
import Conjectures.ZanelloLevelInterval.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting monomials and their divisors
-/

namespace ZanelloLevelInterval

theorem two_mul_multichoose (n : ℕ) : 2 * Nat.multichoose n 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.multichoose_succ_succ, Nat.multichoose_one_right, mul_add, ih]
    ring

theorem six_mul_multichoose (n : ℕ) : 6 * Nat.multichoose n 3 = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := two_mul_multichoose (n + 1)
    rw [Nat.multichoose_succ_succ, mul_add, ih]
    linarith

variable {k : ℕ}

theorem mem_monos_divs {M : Finset (Fin k →₀ ℕ)} {j : ℕ} : divs M j ⊆ monos (Fin k) j :=
  fun _ hb => mem_monos.2 (mem_divs.1 hb).2

theorem card_monos_fin (j : ℕ) : (monos (Fin k) j).card = Nat.multichoose k j := by
  rw [card_monos, Fintype.card_fin]

/-- The number of multiples of a fixed monomial. -/
theorem card_multiples (c : Fin k →₀ ℕ) (i : ℕ) :
    ((monos (Fin k) (i + c.degree)).filter fun m => c ≤ m).card = Nat.multichoose k i := by
  rw [← card_monos_fin]
  symm
  refine Finset.card_bij (fun m _ => m + c) ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, mem_monos, map_add, mem_monos.1 hm]
    exact ⟨rfl, le_add_self⟩
  · exact fun _ _ _ _ h => add_right_cancel h
  · intro m hm
    rw [Finset.mem_filter, mem_monos] at hm
    have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le hm.2)
    rw [map_add, hm.1] at h1
    exact ⟨m - c, mem_monos.2 (by omega), tsub_add_cancel_of_le hm.2⟩

/-- If all quadratic monomials other than possibly `z ^ 2` divide members of `M`, then every
variable does. -/
theorem divs_one {M : Finset (Fin k →₀ ℕ)} (hk : 2 ≤ k) (z : Fin k)
    (h : (monos (Fin k) 2).erase (Finsupp.single z 2) ⊆ divs M 2) :
    divs M 1 = monos (Fin k) 1 := by
  have hnt : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  refine Finset.Subset.antisymm mem_monos_divs fun b hb => ?_
  obtain ⟨j, hj⟩ := exists_ne z
  have hb1 := mem_monos.1 hb
  have h1 : b + Finsupp.single j 1 ∈ divs M 2 := by
    refine h (Finset.mem_erase.2 ⟨fun h2 => ?_, mem_monos.2 ?_⟩)
    · have := DFunLike.congr_fun h2 j
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hj] at this
      omega
    · rw [map_add, hb1, Finsupp.degree_single]
  obtain ⟨⟨m, hm, hle⟩, -⟩ := mem_divs.1 h1
  exact mem_divs.2 ⟨⟨m, hm, le_self_add.trans hle⟩, hb1⟩

/-- A set of cubic monomials divisible by all quadratic monomials except `z ^ 2`. -/
theorem exists_lower (z : Fin k) {p : ℕ} (h1 : Nat.multichoose k 2 ≤ p + 1)
    (h2 : p + k ≤ Nat.multichoose k 3) :
    ∃ M : Finset (Fin k →₀ ℕ), (∀ m ∈ M, m.degree = 3) ∧ M.card = p ∧
      divs M 2 = (monos (Fin k) 2).erase (Finsupp.single z 2) := by
  classical
  have hch : ∀ b : Fin k →₀ ℕ, ∃ i, b ∈ (monos (Fin k) 2).erase (Finsupp.single z 2) →
      i ≠ z ∧ b i ≠ 0 := by
    intro b
    by_cases hb : b ∈ (monos (Fin k) 2).erase (Finsupp.single z 2)
    · by_contra! h
      have h0 : ∀ i, i ≠ z → b i = 0 := fun i hi => (h i).2 hi
      obtain ⟨hne, hb2⟩ := Finset.mem_erase.1 hb
      refine hne (Finsupp.ext fun i => ?_)
      rw [mem_monos, Finsupp.degree_eq_sum, Finset.sum_eq_single z (fun i _ hi => h0 i hi)
        (fun h => absurd (Finset.mem_univ z) h)] at hb2
      by_cases hi : i = z
      · rw [hi, hb2, Finsupp.single_eq_same]
      · rw [h0 i hi, Finsupp.single_eq_of_ne hi]
    · exact ⟨z, fun h => absurd h hb⟩
  choose f hf using hch
  let M₀ := ((monos (Fin k) 2).erase (Finsupp.single z 2)).image
    fun b => b + Finsupp.single (f b) 1
  let M₁ := (monos (Fin k) 3).filter fun m => ¬ Finsupp.single z 2 ≤ m
  have hz2 : Finsupp.single z 2 ∈ monos (Fin k) 2 := mem_monos.2 (Finsupp.degree_single _ _)
  have hM₀ : M₀.card ≤ p := by
    have := Finset.card_image_le (s := (monos (Fin k) 2).erase (Finsupp.single z 2))
      (f := fun b => b + Finsupp.single (f b) 1)
    rw [Finset.card_erase_of_mem hz2, card_monos_fin] at this
    exact this.trans (by omega)
  have hM₁ : p ≤ M₁.card := by
    have h3 := card_multiples (Finsupp.single z 2) 1
    rw [Finsupp.degree_single, Nat.multichoose_one_right] at h3
    have h4 := Finset.card_filter_add_card_filter_not (s := monos (Fin k) 3)
      (fun m => Finsupp.single z 2 ≤ m)
    rw [card_monos_fin] at h4
    change ((monos (Fin k) 3).filter _).card = k at h3
    change _ ≤ ((monos (Fin k) 3).filter _).card
    omega
  have hsub : M₀ ⊆ M₁ := by
    intro m hm
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨h3, h4⟩ := hf b hb
    have hb2 := mem_monos.1 (Finset.mem_of_mem_erase hb)
    refine Finset.mem_filter.2 ⟨mem_monos.2 (by rw [map_add, hb2, Finsupp.degree_single]), ?_⟩
    intro h
    have h5 := h z
    rw [Finsupp.single_eq_same, Finsupp.add_apply, Finsupp.single_eq_of_ne h3.symm, add_zero] at h5
    have h6 : b z + b (f b) ≤ b.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.sum_le_sum_of_subset (f := fun i => b i)
        (Finset.subset_univ ({z, f b} : Finset (Fin k)))
      rwa [Finset.sum_pair h3.symm] at this
    omega
  obtain ⟨M, hM, hM', hcard⟩ := Finset.exists_subsuperset_card_eq hsub hM₀ hM₁
  refine ⟨M, fun m hm => mem_monos.1 (Finset.mem_filter.1 (hM' hm)).1, hcard, ?_⟩
  apply Finset.Subset.antisymm
  · intro b hb
    refine Finset.mem_erase.2 ⟨?_, mem_monos_divs hb⟩
    rintro rfl
    obtain ⟨⟨m, hm, hle⟩, -⟩ := mem_divs.1 hb
    exact (Finset.mem_filter.1 (hM' hm)).2 hle
  · intro b hb
    exact mem_divs.2 ⟨⟨_, hM (Finset.mem_image_of_mem _ hb), le_self_add⟩,
      mem_monos.1 (Finset.mem_of_mem_erase hb)⟩

/-- A set of cubic monomials divisible by all quadratic monomials. -/
theorem exists_upper {p : ℕ} (h1 : Nat.multichoose k 2 ≤ p) (h2 : p ≤ Nat.multichoose k 3) :
    ∃ M : Finset (Fin k →₀ ℕ), (∀ m ∈ M, m.degree = 3) ∧ M.card = p ∧
      divs M 2 = monos (Fin k) 2 := by
  classical
  have hch : ∀ b : Fin k →₀ ℕ, ∃ m : Fin k →₀ ℕ, b.degree = 2 → m.degree = 3 ∧ b ≤ m := by
    intro b
    by_cases hb : b.degree = 2
    · obtain ⟨i, -⟩ : ∃ i, b i ≠ 0 := by
        by_contra! h
        have : b = 0 := Finsupp.ext h
        simp [this] at hb
      exact ⟨b + Finsupp.single i 1, fun _ =>
        ⟨by rw [map_add, hb, Finsupp.degree_single], le_self_add⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose f hf using hch
  have hM₀ : ((monos (Fin k) 2).image f).card ≤ p :=
    Finset.card_image_le.trans (by rwa [card_monos_fin])
  have hsub : (monos (Fin k) 2).image f ⊆ monos (Fin k) 3 := by
    intro m hm
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
    exact mem_monos.2 (hf b (mem_monos.1 hb)).1
  obtain ⟨M, hM, hM', hcard⟩ := Finset.exists_subsuperset_card_eq hsub hM₀
    (by rwa [card_monos_fin])
  refine ⟨M, fun m hm => mem_monos.1 (hM' hm), hcard,
    Finset.Subset.antisymm mem_monos_divs fun b hb => ?_⟩
  exact mem_divs.2 ⟨⟨_, hM (Finset.mem_image_of_mem _ hb), (hf b (mem_monos.1 hb)).2⟩,
    mem_monos.1 hb⟩

/-- Absorption for the number of monomials. -/
theorem succ_mul_multichoose (n m : ℕ) :
    (m + 1) * Nat.multichoose n (m + 1) = n * Nat.multichoose (n + 1) m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    rw [Nat.multichoose_eq, Nat.multichoose_eq, show l + 1 + (m + 1) - 1 = l + m + 1 by omega,
      show l + 1 + 1 + m - 1 = l + m + 1 by omega]
    have h1 := Nat.choose_succ_right_eq (l + m + 1) m
    rw [show l + m + 1 - m = l + 1 by omega] at h1
    linarith

theorem multichoose_mono {n n' : ℕ} (h : n ≤ n') (m : ℕ) :
    Nat.multichoose n m ≤ Nat.multichoose n' m := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq]
  exact Nat.choose_le_choose m (by omega)

theorem multichoose_le_succ {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Nat.multichoose n m ≤ Nat.multichoose n (m + 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  rw [Nat.multichoose_succ_succ]
  exact Nat.le_add_left _ _

end ZanelloLevelInterval
