import Conjectures.PolynomialJSets.Coloring
import Mathlib.Logic.Equiv.Finset

/-!
# The two-coloring of a polynomial J-set

Section 5 of `PROOF.md`: finite patterns with a coloring are placed one after the other, so far apart
that no triple `b, b + t, b + t ^ 2` with `t ∈ E` has points in different copies.
-/

namespace PolynomialJSets

open Polynomial

/-- The differences to be avoided: `t` and `t ^ 2` for `t ∈ E`. -/
def badDiff : Set ℤ := {z | ∃ t ∈ E, z = t ∨ z = (t : ℤ) ^ 2}

theorem thin_badDiff : Thin badDiff := by
  refine thin_of_gaps _ 0 fun j _ z hz => ?_
  obtain ⟨t, ht, hz⟩ := hz
  obtain ⟨m, -, r, h1, h2, -⟩ := FSum_top ht
  have ht0 : (1 : ℤ) ≤ t := by exact_mod_cast FSum_pos ht
  have hsq : (t : ℤ) ≤ (t : ℤ) ^ 2 := le_self_pow₀ ht0 (by norm_num)
  have hz1 : (t : ℤ) ≤ z ∧ z ≤ (t : ℤ) ^ 2 := by rcases hz with rfl | rfl <;> constructor <;> omega
  rcases le_or_gt m j with h | h
  · left
    have h3 : (t : ℤ) ≤ 2 * M j := by exact_mod_cast h2.trans (Nat.mul_le_mul_left 2 (M_mono h))
    have hM : (1 : ℤ) ≤ M j := by have := four_le_M j; exact_mod_cast (by omega : 1 ≤ M j)
    have h4 : (t : ℤ) ^ 2 ≤ (2 * M j) ^ 2 := by gcongr
    have h5 : (M j : ℤ) ^ 2 ≤ (M j : ℤ) ^ 3 := pow_le_pow_right₀ hM (by norm_num)
    have h6 : (0 : ℤ) ≤ (M j : ℤ) ^ 2 := by positivity
    rw [mul_pow] at h4
    omega
  · right
    have h3 : M (j + 1) ≤ t := (M_mono h).trans (by omega)
    have : (M (j + 1) : ℤ) ≤ t := by exact_mod_cast h3
    omega

/-- The set `G` is a two-coloring of `F` without a monochromatic triple. -/
def GoodPair (R : Finset ℤ × Finset ℤ) : Prop :=
  ∀ b : ℤ, ∀ t ∈ E, b ∈ R.1 → b + t ∈ R.1 → b + (t : ℤ) ^ 2 ∈ R.1 →
    ¬ ((b ∈ R.2 ∧ b + t ∈ R.2 ∧ b + (t : ℤ) ^ 2 ∈ R.2) ∨
      (b ∉ R.2 ∧ b + t ∉ R.2 ∧ b + (t : ℤ) ^ 2 ∉ R.2))

/-- The universal set and its coloring. -/
theorem exists_universal : ∃ A R : Set ℤ, (∀ z ∈ A, 0 < z) ∧ R ⊆ A ∧
    (∀ b : ℤ, ∀ t ∈ E, b ∈ A → b + t ∈ A → b + (t : ℤ) ^ 2 ∈ A →
      ¬ ((b ∈ R ∧ b + t ∈ R ∧ b + (t : ℤ) ^ 2 ∈ R) ∨
        (b ∉ R ∧ b + t ∉ R ∧ b + (t : ℤ) ^ 2 ∉ R))) ∧
    ∀ F G : Finset ℤ, GoodPair (F, G) → ∃ a : ℤ, 0 < a ∧ ∀ y ∈ F, a + y ∈ A ∧ (a + y ∈ R ↔ y ∈ G) := by
  classical
  obtain ⟨e, he⟩ := exists_listing (Finset ℤ × Finset ℤ)
  let r : ℕ → Finset ℤ := fun n => if GoodPair (e n) then (e n).1 else ∅
  obtain ⟨s, hs⟩ := placement thin_badDiff r
  have hr : ∀ n y, y ∈ r n → GoodPair (e n) ∧ y ∈ (e n).1 := by
    intro n y hy
    by_cases h : GoodPair (e n)
    · simp only [r, h, ite_true] at hy; exact ⟨h, hy⟩
    · simp [r, h] at hy
  -- the copy containing a point is unique
  have same : ∀ n m y y', y ∈ r n → y' ∈ r m → s n + y = s m + y' → n = m := by
    intro n m y y' hy hy' h
    rcases lt_trichotomy n m with hnm | hnm | hnm
    · have := ((hs m).2.2 n hnm y hy y' hy').1; omega
    · exact hnm
    · have := ((hs n).2.2 m hnm y' hy' y hy).1; omega
  -- points of a triple lie in the same copy
  have close : ∀ n m y y' d, y ∈ r n → y' ∈ r m → 0 < d → d ∈ badDiff → s n + y + d = s m + y' →
      n = m := by
    intro n m y y' d hy hy' hd0 hd h
    rcases lt_trichotomy n m with hnm | hnm | hnm
    · have := ((hs m).2.2 n hnm y hy y' hy').2
      rw [show s m + y' - (s n + y) = d by omega] at this
      exact absurd hd this
    · exact hnm
    · have := ((hs n).2.2 m hnm y' hy' y hy).1; omega
  let A : Set ℤ := {z | ∃ n, ∃ y ∈ r n, z = s n + y}
  let R : Set ℤ := {z | ∃ n, ∃ y ∈ r n, y ∈ (e n).2 ∧ z = s n + y}
  have hR : ∀ n, ∀ y ∈ r n, (s n + y ∈ R ↔ y ∈ (e n).2) := by
    intro n y hy
    constructor
    · rintro ⟨m, y', hy', h1, h2⟩
      obtain rfl := same n m y y' hy hy' h2
      rwa [show y = y' by omega]
    · exact fun h => ⟨n, y, hy, h, rfl⟩
  refine ⟨A, R, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨n, y, hy, rfl⟩
    exact (hs n).2.1 y hy
  · rintro z ⟨n, y, hy, -, rfl⟩
    exact ⟨n, y, hy, rfl⟩
  · rintro b t ht ⟨n, y, hy, rfl⟩ ⟨m, y', hy', h1⟩ ⟨k, y'', hy'', h2⟩
    have ht0 : (0 : ℤ) < t := by exact_mod_cast FSum_pos ht
    obtain rfl := close n m y y' t hy hy' ht0 ⟨t, ht, Or.inl rfl⟩ h1
    obtain rfl := close n k y y'' _ hy hy'' (by positivity) ⟨t, ht, Or.inr rfl⟩ h2
    have e1 : y' = y + t := by omega
    have e2 : y'' = y + (t : ℤ) ^ 2 := by omega
    rw [h1, h2, hR n y hy, hR n y' hy', hR n y'' hy'', e1, e2]
    exact (hr n y hy).1 y t ht (hr n y hy).2 (e1 ▸ (hr n _ hy').2) (e2 ▸ (hr n _ hy'').2)
  · intro F G hFG
    obtain ⟨n, hn, hen⟩ := he (F, G) 1
    have h1 : r n = F := by simp [r, hen, hFG]
    refine ⟨s n, by have := (hs n).1; omega, fun y hy => ?_⟩
    rw [← h1] at hy
    refine ⟨⟨n, y, hy, rfl⟩, ?_⟩
    rw [hR n y hy, hen]

/-- `t` ranges over sums of the sequence `M`. -/
theorem sum_M_mem (H : Finset ℕ) (hH : H.Nonempty) : ∑ h ∈ H, M h ∈ E := ⟨H, hH, by simp, rfl⟩

/-- **The theorem of `PROOF.md`.** There is a set `A` of positive integers, partitioned into `red`
and `A \ red`, such that `A` is a `J_p`-set, both in the sense of nonnegative and in the sense of
arbitrary integer coefficients, both color classes are J-sets, and neither class is a `J_p`-set in
either sense. One sequence `M` and the three polynomials `X`, `2 X`, `X + X ^ 2` witness the
failure in both classes. -/
theorem exists_jp_split : ∃ A red : Set ℕ, (∀ n ∈ A, 0 < n) ∧ red ⊆ A ∧
    IsJpNat A ∧ IsJp posInts ((fun n : ℕ => (n : ℤ)) '' A) ∧
    ∀ C : Set ℕ, C = red ∨ C = A \ red →
      IsJSetNat C ∧ ¬ IsJpNat C ∧ ¬ IsJp posInts ((fun n : ℕ => (n : ℤ)) '' C) ∧
      ¬ ∃ a : ℕ, ∃ H : Finset ℕ, H.Nonempty ∧
        ∀ P ∈ ({X, 2 * X, X + X ^ 2} : Finset ℕ[X]), a + P.eval (∑ h ∈ H, M h) ∈ C := by
  classical
  obtain ⟨A, R, hpos, hRA, hmono, huniv⟩ := exists_universal
  have image_eq : ∀ C : Set ℤ, C ⊆ A → (fun n : ℕ => (n : ℤ)) '' {n : ℕ | (n : ℤ) ∈ C} = C := by
    intro C hC
    ext z
    constructor
    · rintro ⟨n, hn, rfl⟩; exact hn
    · intro hz
      have := hpos z (hC hz)
      exact ⟨z.toNat, by
        change ((z.toNat : ℕ) : ℤ) ∈ C
        rwa [Int.toNat_of_nonneg this.le], Int.toNat_of_nonneg this.le⟩
  have hJ : IsJp posInts A := by
    intro F Q hF hQ hFS hQP
    let ι := {p : ℤ[X] × (ℕ → ℤ) // p ∈ Q ×ˢ F}
    obtain ⟨H, hH, c, hc⟩ := exists_good (ι := ι) (fun i => i.1.1) (fun i => i.1.2)
      (fun i => (hQP _ (Finset.mem_product.1 i.2).1).2)
      (fun i n => hFS _ (Finset.mem_product.1 i.2).2 n)
    let V : Finset ℤ := Finset.univ.image (val (fun i : ι => i.1.1) (fun i => i.1.2) H)
    obtain ⟨a, ha, h⟩ := huniv V (V.filter c) (by
      intro b t ht h1 h2 h3
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h2
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h3
      have := hc i j k t ⟨ht, by rw [hi, hj], by rw [hi, hk]⟩
      rw [hi, hj] at this
      simp only at h1 h2 h3
      simp only [Finset.mem_filter, h1, h2, h3, true_and]
      tauto)
    refine ⟨a, ha, H, hH, fun P hP f hf => ?_⟩
    exact (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ
      (⟨(P, f), Finset.mem_product.2 ⟨hP, hf⟩⟩ : ι)))).1
  let toN : Set ℤ → Set ℕ := fun C => {n | (n : ℤ) ∈ C}
  have classes : ∀ C : Set ℤ, C = R ∨ C = A \ R → C ⊆ A ∧ IsJSetNat (toN C) ∧
      ∀ b : ℤ, ∀ t ∈ E, ¬ (b ∈ C ∧ b + t ∈ C ∧ b + (t : ℤ) ^ 2 ∈ C) := by
    intro C hC
    have hCA : C ⊆ A := by rcases hC with rfl | rfl; exacts [hRA, Set.sdiff_subset]
    refine ⟨hCA, ?_, ?_⟩
    · intro F hF hFpos
      let ι := {f : ℕ → ℕ // f ∈ F}
      obtain ⟨H, hH, hfree⟩ := exists_free (ι := ι) (fun i n => (i.1 n : ℤ))
        (fun i n => by exact_mod_cast hFpos i.1 i.2 n)
      let V : Finset ℤ := Finset.univ.image (val (fun _ : ι => X) (fun i n => (i.1 n : ℤ)) H)
      have hgood : ∀ G, GoodPair (V, G) := by
        intro G b t ht h1 h2 h3
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h2
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h3
        exact absurd ⟨ht, by rw [hi, hj], by rw [hi, hk]⟩ (hfree i j k t)
      obtain ⟨a, ha, h⟩ : ∃ a : ℤ, 0 < a ∧ ∀ y ∈ V, a + y ∈ C := by
        rcases hC with rfl | rfl
        · obtain ⟨a, ha, h⟩ := huniv V V (hgood V)
          exact ⟨a, ha, fun y hy => (h y hy).2.2 hy⟩
        · obtain ⟨a, ha, h⟩ := huniv V ∅ (hgood ∅)
          exact ⟨a, ha, fun y hy => ⟨(h y hy).1, fun hh => by simpa using (h y hy).2.1 hh⟩⟩
      refine ⟨a.toNat, by omega, H, hH, fun f hf => ?_⟩
      have := h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨f, hf⟩ : ι)))
      change ((a.toNat + ∑ h ∈ H, f h : ℕ) : ℤ) ∈ C
      rw [Nat.cast_add, Int.toNat_of_nonneg ha.le, Nat.cast_sum]
      simpa [val] using this
    · rintro b t ht ⟨h1, h2, h3⟩
      have := hmono b t ht (hCA h1) (hCA h2) (hCA h3)
      rcases hC with rfl | rfl
      · exact this (Or.inl ⟨h1, h2, h3⟩)
      · exact this (Or.inr ⟨h1.2, h2.2, h3.2⟩)
  have hAN : IsJp posInts ((fun n : ℕ => (n : ℤ)) '' toN A) := by
    rw [image_eq A subset_rfl]; exact hJ
  refine ⟨toN A, toN R, fun n hn => by exact_mod_cast hpos _ hn, fun n hn => hRA hn,
    (isJpNat_iff _).2 (hAN.mono_poly (Set.subset_univ _)), hAN, ?_⟩
  intro C' hC'
  obtain ⟨C, hC, rfl⟩ : ∃ C, (C = R ∨ C = A \ R) ∧ C' = toN C := by
    rcases hC' with rfl | rfl
    exacts [⟨R, Or.inl rfl, rfl⟩, ⟨A \ R, Or.inr rfl, rfl⟩]
  obtain ⟨hCA, h1, h2⟩ := classes C hC
  have h3 : ¬ ∃ a : ℕ, ∃ H : Finset ℕ, H.Nonempty ∧
      ∀ P ∈ ({X, 2 * X, X + X ^ 2} : Finset ℕ[X]), a + P.eval (∑ h ∈ H, M h) ∈ toN C := by
    rintro ⟨a, H, hH, h⟩
    refine h2 (a + (∑ h ∈ H, M h : ℕ)) _ (sum_M_mem H hH) ⟨?_, ?_, ?_⟩
    · have := h X (by simp)
      simpa [toN] using this
    · have := h (2 * X) (by simp)
      simp only [toN, eval_mul, eval_X, eval_ofNat, Set.mem_ofPred_eq] at this
      convert! this using 1
      push_cast; ring
    · have := h (X + X ^ 2) (by simp)
      simp only [toN, eval_add, eval_pow, eval_X, Set.mem_ofPred_eq] at this
      convert! this using 1
      push_cast; ring
  have h4 : ¬ IsJpNat (toN C) := by
    intro h
    obtain ⟨a, -, H, hH, h⟩ := h {M} {X, 2 * X, X + X ^ 2} (by simp) (by simp)
      (by
        intro f hf n
        rw [Finset.mem_singleton.1 hf]
        have := four_le_M n; omega)
      (by
        intro P hP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl | rfl <;> simp)
    exact h3 ⟨a, H, hH, fun P hP => h P hP M (by simp)⟩
  exact ⟨h1, h4, fun h => h4 ((isJpNat_iff _).2 (h.mono_poly (Set.subset_univ _))), h3⟩

end PolynomialJSets
