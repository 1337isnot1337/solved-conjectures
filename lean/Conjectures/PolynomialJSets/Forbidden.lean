import Conjectures.PolynomialJSets.Coloring
import Conjectures.PolynomialJSets.Match

/-!
# The forbidden patterns of the uncountable example

The sparse sequence is split by the parity of the index, giving the sets `E₀, E₁` of finite sums. A
forbidden pattern is `b + (G(t) ∪ G(u))` with `t ∈ E₀`, `u ∈ E₁` and
`G(t) = {t, 2 t, t + t ^ 2, t + t ^ 3}`. `exists_not_bad` says that for every `J_p` test some `H`
gives values whose nonconstant parts of one nonzero type never have a forbidden pattern as constant
terms. This is Sections 2 to 4 of `SPLITTING.md`.
-/

namespace PolynomialJSets

/-- Finite sums of the terms with even index. -/
def E₀ : Set ℕ := FSum {i | Even i}

/-- Finite sums of the terms with odd index. -/
def E₁ : Set ℕ := FSum {i | Odd i}

/-- The four numbers `t, 2 t, t + t ^ 2, t + t ^ 3`. -/
def G (t : ℕ) : Fin 4 → ℤ := ![(t : ℤ), 2 * t, t + (t : ℤ) ^ 2, t + (t : ℤ) ^ 3]

theorem top_ne {t u : ℕ} (ht : t ∈ E₀) (hu : u ∈ E₁) : ∃ a b, a ≠ b ∧ M a ≤ t ∧ t ≤ 2 * M a ∧
    M b ≤ u ∧ u ≤ 2 * M b := by
  obtain ⟨a, ha, r, h1, h2, -⟩ := FSum_top ht
  obtain ⟨b, hb, s, h3, h4, -⟩ := FSum_top hu
  refine ⟨a, b, ?_, by omega, h2, by omega, h4⟩
  rintro rfl
  exact Nat.not_even_iff_odd.2 hb ha

theorem E₀_ne_E₁ {t u : ℕ} (ht : t ∈ E₀) (hu : u ∈ E₁) : t ≠ u := by
  obtain ⟨a, b, hab, h1, h2, h3, h4⟩ := top_ne ht hu
  have key : ∀ a b, a < b → 2 * M a < M b := by
    intro a b h
    have := four_mul_M_le a
    have := M_mono (show a + 1 ≤ b by omega)
    have := four_le_M a
    omega
  rcases lt_or_gt_of_ne hab with h | h <;> have := key _ _ h <;> omega

/-- All differences between a point of a forbidden pattern and its first point, with both signs. -/
def badDiff' : Set ℤ := {z | ∃ t ∈ E₀, ∃ u ∈ E₁, ∃ k, |z| = |G t k - t| ∨ |z| = |G u k - t|}

theorem G_bounds (t : ℕ) (ht : 1 ≤ t) (k : Fin 4) :
    (t : ℤ) ≤ G t k ∧ G t k ≤ t + (t : ℤ) ^ 3 ∧ (G t k - t = 0 ∨ (t : ℤ) ≤ G t k - t) := by
  have h1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have h2 : (t : ℤ) ≤ (t : ℤ) ^ 2 := le_self_pow₀ h1 (by norm_num)
  have h3 : (t : ℤ) ^ 2 ≤ (t : ℤ) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  fin_cases k <;> simp [G] <;> omega

theorem thin_badDiff' : Thin badDiff' := by
  refine thin_of_gaps _ 67 fun j hj z hz => ?_
  obtain ⟨t, ht, u, hu, k, hz⟩ := hz
  obtain ⟨a, b, hab, h1, h2, h3, h4⟩ := top_ne ht hu
  have ht1 : 1 ≤ t := FSum_pos ht
  have hu1 : 1 ≤ u := FSum_pos hu
  -- the size of small and large sums
  have cube : ∀ x i : ℕ, x ≤ 2 * M i → (x : ℤ) + (x : ℤ) ^ 3 ≤ 16 * (M i : ℤ) ^ 3 := by
    intro x i hx
    have hx' : (x : ℤ) ≤ 2 * M i := by exact_mod_cast hx
    have e1 : (x : ℤ) ^ 3 ≤ (2 * (M i : ℤ)) ^ 3 := by gcongr
    have e2 : (1 : ℤ) ≤ M i := by have := four_le_M i; omega
    have e3 : (M i : ℤ) ≤ (M i : ℤ) ^ 3 := le_self_pow₀ e2 (by norm_num)
    rw [mul_pow] at e1
    omega
  have mono3 : ∀ i i', i ≤ i' → (M i : ℤ) ^ 3 ≤ (M i' : ℤ) ^ 3 := by
    intro i i' h
    have : (M i : ℤ) ≤ M i' := by exact_mod_cast M_mono h
    gcongr
  have grow : ∀ i, 67 ≤ i → 64 * (M i : ℤ) ^ 3 < M (i + 1) := by
    intro i hi
    exact_mod_cast M_growth 3 64 i (by omega)
  suffices h : |z| ≤ 16 * (M j : ℤ) ^ 3 ∨ (M (j + 1) : ℤ) ≤ 2 * |z| by
    rcases abs_cases z with ⟨h0, -⟩ | ⟨h0, h0'⟩
    · rwa [h0] at h
    · left; have : (0 : ℤ) ≤ (M j : ℤ) ^ 3 := by positivity
      omega
  have monoI : ∀ i i', i ≤ i' → (M i : ℤ) ≤ M i' := fun i i' h => by exact_mod_cast M_mono h
  rcases hz with hz | hz
  · obtain ⟨g1, g2, g3⟩ := G_bounds t ht1 k
    rw [hz, abs_of_nonneg (by omega)]
    rcases le_or_gt a j with h | h
    · left
      have := cube t a h2
      have := mono3 a j h
      omega
    · rcases g3 with g3 | g3
      · left; rw [g3]; positivity
      · right
        have := monoI (j + 1) a h
        omega
  · obtain ⟨g1, g2, -⟩ := G_bounds u hu1 k
    have ct := cube t a h2
    have cu := cube u b h4
    have t3 : (0 : ℤ) ≤ (t : ℤ) ^ 3 := by positivity
    have u3 : (0 : ℤ) ≤ (u : ℤ) ^ 3 := by positivity
    rw [hz]
    by_cases hl : a ≤ j ∧ b ≤ j
    · left
      have := mono3 a j hl.1
      have := mono3 b j hl.2
      rw [abs_le]; constructor <;> omega
    · right
      rcases lt_or_gt_of_ne hab with h | h
      · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        have := grow c (by omega)
        have := mono3 a c (by omega)
        have := monoI (j + 1) (c + 1) (by omega)
        have := le_abs_self (G u k - t)
        omega
      · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
        have := grow c (by omega)
        have := mono3 b c (by omega)
        have := monoI (j + 1) (c + 1) (by omega)
        have := neg_le_abs (G u k - t)
        omega

/-- The set `R` of typed integers has no forbidden pattern whose points all have one type. -/
def Allowed {T : Type*} (R : Set (T × ℤ)) : Prop :=
  ∀ (ρ : T) (b : ℤ), ∀ t ∈ E₀, ∀ u ∈ E₁,
    ¬ ((∀ k, (ρ, b + G t k) ∈ R) ∧ ∀ k, (ρ, b + G u k) ∈ R)

/-- For countably many types there is one allowed set that contains arbitrarily late translates of
every finite allowed set, with one common shift for all types. -/
theorem exists_typed (T : Type*) [Countable T] [Nonempty T] : ∃ S : Set (T × ℤ), Allowed S ∧
    ∀ R : Finset (T × ℤ), Allowed (R : Set (T × ℤ)) → ∀ N : ℕ, ∃ a : ℤ, (N : ℤ) ≤ a ∧
      ∀ z ∈ R, (z.1, a + z.2) ∈ S := by
  classical
  obtain ⟨e, he⟩ := exists_listing (Finset (T × ℤ))
  let r : ℕ → Finset ℤ := fun n => if Allowed (e n : Set (T × ℤ)) then (e n).image Prod.snd else ∅
  obtain ⟨s, hs⟩ := placement thin_badDiff' r
  have hr : ∀ n, Allowed (e n : Set (T × ℤ)) → ∀ z ∈ e n, z.2 ∈ r n := by
    intro n hn z hz
    simp only [r, hn, ite_true]
    exact Finset.mem_image_of_mem _ hz
  have close : ∀ n m y y', y ∈ r n → y' ∈ r m → (s m + y' - (s n + y) = 0 ∨
      (s m + y' - (s n + y)) ∈ badDiff') → m = n := by
    intro n m y y' hy hy' h
    rcases lt_trichotomy n m with hnm | hnm | hnm
    · obtain ⟨h1, h2⟩ := (hs m).2.2 n hnm y hy y' hy'
      rcases h with h | h
      · omega
      · exact absurd h h2
    · exact hnm.symm
    · obtain ⟨h1, h2⟩ := (hs n).2.2 m hnm y' hy' y hy
      rcases h with h | h
      · omega
      · refine absurd ?_ h2
        rw [← neg_sub]
        obtain ⟨t, ht, u, hu, k, h⟩ := h
        exact ⟨t, ht, u, hu, k, by rwa [abs_neg]⟩
  refine ⟨{z | ∃ n, Allowed (e n : Set (T × ℤ)) ∧ (z.1, z.2 - s n) ∈ e n}, ?_, ?_⟩
  · rintro ρ b t ht u hu ⟨h1, h2⟩
    obtain ⟨n, hn, h0⟩ := h1 0
    have hG0 : G t 0 = t := rfl
    have all : ∀ z : ℤ, |z - (b + t)| ∈ {w | w = 0 ∨ w ∈ badDiff'} →
        (∃ m, Allowed (e m : Set (T × ℤ)) ∧ (ρ, z - s m) ∈ e m) → (ρ, (b - s n) + (z - b)) ∈ e n := by
      rintro z hz ⟨m, hm, hmz⟩
      have : m = n := by
        refine close n m _ _ (hr n hn _ h0) (hr m hm _ hmz) ?_
        have e1 : s m + (z - s m) - (s n + (b + G t 0 - s n)) = z - (b + t) := by rw [hG0]; ring
        simp only
        rw [e1]
        rcases hz with hz | hz
        · exact Or.inl (abs_eq_zero.1 hz)
        · obtain ⟨t, ht, u, hu, k, h⟩ := hz
          exact Or.inr ⟨t, ht, u, hu, k, by rwa [abs_abs] at h⟩
      subst this
      rwa [show b - s m + (z - b) = z - s m by ring]
    refine hn ρ (b - s n) t ht u hu ⟨fun k => ?_, fun k => ?_⟩
    · have := all (b + G t k) (Or.inr ⟨t, ht, u, hu, k, Or.inl (by
        rw [abs_abs]; congr 1; ring)⟩) (h1 k)
      rwa [add_sub_cancel_left] at this
    · have := all (b + G u k) (Or.inr ⟨t, ht, u, hu, k, Or.inr (by
        rw [abs_abs]; congr 1; ring)⟩) (h2 k)
      rwa [add_sub_cancel_left] at this
  · intro R hR N
    obtain ⟨n, hn, hen⟩ := he R N
    refine ⟨s n, by have := (hs n).1; omega, fun z hz => ⟨n, hen ▸ hR, ?_⟩⟩
    rw [hen]
    simpa using hz

section Bad

open MvPolynomial

variable {κ ι : Type*}

/-- The nonconstant part. -/
noncomputable def nc (q : MvPolynomial κ ℤ) : MvPolynomial κ ℤ := q - C (constantCoeff q)

/-- The constant terms at the eight labels `L` form a forbidden pattern at `H`, and the last labels
of the two halves have nonzero nonconstant parts that agree up to a permutation of the variables. -/
def BadAt (P : ι → Polynomial (MvPolynomial κ ℤ)) (f : ι → ℕ → MvPolynomial κ ℤ) (H : Finset ℕ)
    (L : (Fin 4 → ι) × (Fin 4 → ι)) : Prop :=
  (∃ b : ℤ, ∃ t ∈ E₀, ∃ u ∈ E₁,
    (∀ k, constantCoeff ((P (L.1 k)).eval (∑ h ∈ H, f (L.1 k) h)) = b + G t k) ∧
    ∀ k, constantCoeff ((P (L.2 k)).eval (∑ h ∈ H, f (L.2 k) h)) = b + G u k) ∧
  (∃ e : κ ≃ κ, rename e (nc ((P (L.1 3)).eval (∑ h ∈ H, f (L.1 3) h))) =
    nc ((P (L.2 3)).eval (∑ h ∈ H, f (L.2 3) h))) ∧
  nc ((P (L.2 3)).eval (∑ h ∈ H, f (L.2 3) h)) ≠ 0

theorem gap_bound {t u : ℤ} (ht : 1 ≤ t) (hu : 1 ≤ u) (h : t ≠ u) :
    t < |t + t ^ 3 - (u + u ^ 3)| := by
  have e : t + t ^ 3 - (u + u ^ 3) = (t - u) * (1 + t ^ 2 + t * u + u ^ 2) := by ring
  have h1 : t < 1 + t ^ 2 + t * u + u ^ 2 := by nlinarith
  rw [e, abs_mul, abs_of_nonneg (by nlinarith : (0 : ℤ) ≤ 1 + t ^ 2 + t * u + u ^ 2)]
  have h2 : 1 ≤ |t - u| := Int.one_le_abs (sub_ne_zero.2 h)
  nlinarith

/-- **Sections 2 to 4 of `SPLITTING.md`.** Every test has an index set without a bad pattern. -/
theorem exists_not_bad [Finite ι] (P : ι → Polynomial (MvPolynomial κ ℤ))
    (hP : ∀ i, (P i).eval 0 = 0) (f : ι → ℕ → MvPolynomial κ ℤ)
    (hf : ∀ i n, 0 < constantCoeff (f i n)) :
    ∃ H : Finset ℕ, H.Nonempty ∧ ∀ L, ¬ BadAt P f H L := by
  classical
  by_contra hno
  push Not at hno
  let c : Finset ℕ → Option ((Fin 4 → ι) × (Fin 4 → ι)) := fun H =>
    if h : H.Nonempty then some (hno H h).choose else none
  obtain ⟨B, y, W, N, col, hB, hord, hy, hsum, hW, hF⟩ :=
    exists_reblocking (fun i n => constantCoeff (f i n)) hf c
  obtain ⟨L, hL⟩ : ∃ L, ∀ H : Finset ℕ, H.Nonempty → BadAt P f (H.biUnion B) L := by
    have h0 := hB {0} (by simp)
    refine ⟨(hno _ h0.1).choose, fun H hH => ?_⟩
    have h1 := hB H hH
    have h2 := h1.2.trans h0.2.symm
    simp only [c, h0.1, h1.1, dite_true] at h2
    rw [← Option.some.inj h2]
    exact (hno _ h1.1).choose_spec
  let p : ι → Polynomial ℚ := fun i => ratPoly ((P i).map constantCoeff)
  have hPc : ∀ i, ((P i).map constantCoeff).eval 0 = 0 := fun i => by
    rw [← map_zero (constantCoeff (R := ℤ) (σ := κ)), ← hom_eval, hP]
  have hp0 : ∀ i, (p i).eval 0 = 0 := fun i => ratPoly_eval_zero (hPc i)
  let w : Finset ℕ → ι → ℚ := fun H i => ((∑ n ∈ H, y i n : ℤ) : ℚ)
  let V : Finset ℕ → ι → ℤ := fun H i =>
    constantCoeff ((P i).eval (∑ h ∈ H.biUnion B, f i h))
  have hval : ∀ H i, (p i).eval (w H i) = ((V H i : ℤ) : ℚ) := by
    intro H i
    rw [ratPoly_eval]
    simp only [V]
    rw [hom_eval, map_sum, hsum]
  let H0 : Finset ℕ := {N}
  have hH0 : H0.Nonempty := ⟨N, by simp [H0]⟩
  have hw0 : w H0 ∈ W := hW H0 (by simp [H0])
  have hpos : ∀ i, w H0 i ≠ 0 := fun i => by
    have := hy i N
    simp only [w, H0, Finset.sum_singleton]
    exact_mod_cast this.ne'
  have hne : ∀ i, ∃ w ∈ W, w i ≠ 0 := fun i => ⟨w H0, hw0, hpos i⟩
  -- each half of the pattern uses one linear form
  have side : ∀ K : Fin 4 → ι,
      (∀ H : Finset ℕ, H.Nonempty → ∃ b : ℤ, ∃ t ∈ E, ∀ k, V H (K k) = b + G t k) →
      ∃ (m : ι) (g h : Polynomial ℚ), g.eval 0 = 0 ∧ h.eval 0 = 0 ∧ ∀ w ∈ W,
        (p (K 0)).eval (w (K 0)) = g.eval (w m) ∧ (p (K 1)).eval (w (K 1)) = h.eval (w m) ∧
        (p (K 3)).eval (w (K 3)) = g.eval (w m) + (h.eval (w m) - g.eval (w m)) ^ 3 := by
    intro K hK
    have ident : ∀ v ∈ W, (p (K 2)).eval (v (K 2)) = (p (K 0)).eval (v (K 0)) +
        ((p (K 1)).eval (v (K 1)) - (p (K 0)).eval (v (K 0))) ^ 2 := by
      intro v hv
      have := hF (Polynomial.aeval (X (K 2)) (p (K 2)) - (Polynomial.aeval (X (K 0)) (p (K 0)) +
        (Polynomial.aeval (X (K 1)) (p (K 1)) - Polynomial.aeval (X (K 0)) (p (K 0))) ^ 2)) 0 (by
          intro H hH _
          obtain ⟨b, t, -, h⟩ := hK H hH
          simp only [map_sub, map_add, map_pow, eval_uni]
          have a0 := hval H (K 0)
          have a1 := hval H (K 1)
          have a2 := hval H (K 2)
          simp only [w] at a0 a1 a2
          rw [a0, a1, a2, h, h, h]
          simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          push_cast; ring) v hv
      simp only [map_sub, map_add, map_pow, eval_uni] at this
      exact sub_eq_zero.1 this
    have ident3 : ∀ v ∈ W, (p (K 3)).eval (v (K 3)) = (p (K 0)).eval (v (K 0)) +
        ((p (K 1)).eval (v (K 1)) - (p (K 0)).eval (v (K 0))) ^ 3 := by
      intro v hv
      have := hF (Polynomial.aeval (X (K 3)) (p (K 3)) - (Polynomial.aeval (X (K 0)) (p (K 0)) +
        (Polynomial.aeval (X (K 1)) (p (K 1)) - Polynomial.aeval (X (K 0)) (p (K 0))) ^ 3)) 0 (by
          intro H hH _
          obtain ⟨b, t, -, h⟩ := hK H hH
          simp only [map_sub, map_add, map_pow, eval_uni]
          have a0 := hval H (K 0)
          have a1 := hval H (K 1)
          have a2 := hval H (K 3)
          simp only [w] at a0 a1 a2
          rw [a0, a1, a2, h, h, h]
          simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          push_cast; ring) v hv
      simp only [map_sub, map_add, map_pow, eval_uni] at this
      exact sub_eq_zero.1 this
    obtain ⟨m, hm, hpm⟩ : ∃ m, (m = K 0 ∨ m = K 1) ∧ p m ≠ 0 := by
      by_contra h
      push Not at h
      have h0 := hval H0 (K 0)
      have h1 := hval H0 (K 1)
      rw [h _ (Or.inl rfl), Polynomial.eval_zero] at h0
      rw [h _ (Or.inr rfl), Polynomial.eval_zero] at h1
      obtain ⟨b, t, ht, h2⟩ := hK H0 hH0
      have e0 : V H0 (K 0) = 0 := by exact_mod_cast h0.symm
      have e1 : V H0 (K 1) = 0 := by exact_mod_cast h1.symm
      have g0 : G t 0 = t := rfl
      have g1 : G t 1 = 2 * t := rfl
      rw [h2, g0] at e0
      rw [h2, g1] at e1
      have := FSum_pos ht
      omega
    obtain ⟨g, h, hg0, hh0, hgh⟩ := step_poly W p hp0 hne hm hpm ident
    exact ⟨m, g, h, hg0, hh0, fun v hv => ⟨(hgh v hv).1, (hgh v hv).2, by
      rw [ident3 v hv, (hgh v hv).1, (hgh v hv).2]⟩⟩
  obtain ⟨m, g, h, hg0, hh0, hgh⟩ := side L.1 fun H hH => by
    obtain ⟨⟨b, t, ht, u, hu, h1, h2⟩, -⟩ := hL H hH
    exact ⟨b, t, FSum_subset _ ht, h1⟩
  obtain ⟨m', g', h', hg0', hh0', hgh'⟩ := side L.2 fun H hH => by
    obtain ⟨⟨b, t, ht, u, hu, h1, h2⟩, -⟩ := hL H hH
    exact ⟨b, u, FSum_subset _ hu, h2⟩
  -- the values of the forms at a retained finite sum
  have vals : ∀ H : Finset ℕ, H.Nonempty → (∀ n ∈ H, N ≤ n) → ∃ b : ℤ, ∃ t ∈ E₀, ∃ u ∈ E₁,
      g.eval (w H m) = b + t ∧ h.eval (w H m) = b + 2 * t ∧
      g'.eval (w H m') = b + u ∧ h'.eval (w H m') = b + 2 * u ∧
      V H (L.1 3) = b + t + (t : ℤ) ^ 3 ∧ V H (L.2 3) = b + u + (u : ℤ) ^ 3 := by
    intro H hH hHN
    obtain ⟨⟨b, t, ht, u, hu, h1, h2⟩, -⟩ := hL H hH
    refine ⟨b, t, ht, u, hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← (hgh _ (hW H hHN)).1, hval]; simp only [V]; rw [h1]; simp [G]
    · rw [← (hgh _ (hW H hHN)).2.1, hval]; simp only [V]; rw [h1]; simp [G]
    · rw [← (hgh' _ (hW H hHN)).1, hval]; simp only [V]; rw [h2]; simp [G]
    · rw [← (hgh' _ (hW H hHN)).2.1, hval]; simp only [V]; rw [h2]; simp [G]
    · simp only [V]; rw [h1]; simp [G]; ring
    · simp only [V]; rw [h2]; simp [G]; ring
  -- the two forms are independent
  have notprop : ¬ ∃ a : ℚ, ∀ v ∈ W, v m = a * v m' := by
    rintro ⟨a, ha⟩
    have hq : (h - g).comp (Polynomial.C a * Polynomial.X) = h' - g' := by
      refine unique_step (hy m') N _ _ (by simp [Polynomial.eval_comp, hg0, hh0])
        (by simp [hg0', hh0']) fun H hH hHN => ?_
      obtain ⟨b, t, ht, u, hu, e1, e2, e3, e4, -⟩ := vals H hH hHN
      constructor
      · refine ⟨t, FSum_subset _ ht, ?_⟩
        rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_sub]
        have := ha _ (hW H hHN)
        rw [← this]
        simp only [w] at e1 e2
        rw [e1, e2]; ring
      · refine ⟨u, FSum_subset _ hu, ?_⟩
        simp only [w] at e3 e4
        rw [Polynomial.eval_sub, e3, e4]; ring
    obtain ⟨b, t, ht, u, hu, e1, e2, e3, e4, -⟩ := vals H0 hH0 (by simp [H0])
    have e5 := congrArg (Polynomial.eval (w H0 m')) hq
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      ← ha _ hw0, Polynomial.eval_sub, Polynomial.eval_sub, e1, e2, e3, e4] at e5
    refine E₀_ne_E₁ ht hu ?_
    have : (t : ℚ) = u := by linear_combination e5
    exact_mod_cast this
  obtain ⟨u₁, hu₁, h11, h12⟩ := (separated_or_proportional W m m').resolve_right notprop
  obtain ⟨u₂, hu₂, h21, h22⟩ := (separated_or_proportional W m' m).resolve_right fun hh =>
    notprop (proportional_symm W (hne m') hh)
  -- the common base vanishes
  have base : ∀ v ∈ W, 2 * g.eval (v m) - h.eval (v m) = 2 * g'.eval (v m') - h'.eval (v m') := by
    intro v hv
    have := hF (C 2 * Polynomial.aeval (X m) g - Polynomial.aeval (X m) h -
      (C 2 * Polynomial.aeval (X m') g' - Polynomial.aeval (X m') h')) N (by
        intro H hH hHN
        obtain ⟨b, t, ht, u, hu, e1, e2, e3, e4, -⟩ := vals H hH hHN
        simp only [map_sub, map_mul, eval_uni, eval_C]
        simp only [w] at e1 e2 e3 e4
        rw [e1, e2, e3, e4]; ring) v hv
    simp only [map_sub, map_mul, eval_uni, eval_C] at this
    exact sub_eq_zero.1 this
  have dbl : h = Polynomial.C 2 * g := by
    refine Polynomial.funext fun s => ?_
    have := base (s • u₁) (W.smul_mem _ hu₁)
    simp only [Pi.smul_apply, smul_eq_mul, h11, h12, mul_one, mul_zero, hg0', hh0'] at this
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination -this
  have dbl' : h' = Polynomial.C 2 * g' := by
    refine Polynomial.funext fun s => ?_
    have := base (s • u₂) (W.smul_mem _ hu₂)
    simp only [Pi.smul_apply, smul_eq_mul, h21, h22, mul_one, mul_zero, hg0, hh0] at this
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination this
  have vals' : ∀ H : Finset ℕ, H.Nonempty → (∀ n ∈ H, N ≤ n) → ∃ t ∈ E₀, ∃ u ∈ E₁,
      g.eval (w H m) = t ∧ g'.eval (w H m') = u ∧
      V H (L.1 3) = t + (t : ℤ) ^ 3 ∧ V H (L.2 3) = u + (u : ℤ) ^ 3 := by
    intro H hH hHN
    obtain ⟨b, t, ht, u, hu, e1, e2, e3, e4, e5, e6⟩ := vals H hH hHN
    rw [dbl, Polynomial.eval_mul, Polynomial.eval_C, e1] at e2
    have hb : b = 0 := by
      have : (b : ℚ) = 0 := by linear_combination e2
      exact_mod_cast this
    subst hb
    exact ⟨t, ht, u, hu, by simpa using e1, by simpa using e3, by simpa using e5, by simpa using e6⟩
  -- the last label of each half has a polynomial of degree at least three in the same form
  have last : ∀ (l m : ι) (g : Polynomial ℚ) (u₁ : ι → ℚ), u₁ ∈ W → u₁ m = 1 → g.eval 0 = 0 →
      (∀ v ∈ W, (p l).eval (v l) = g.eval (v m) + g.eval (v m) ^ 3) → g.eval (w H0 m) ≠ 0 →
      V H0 l ≠ 0 →
      3 ≤ ((P l).map constantCoeff).natDegree ∧ ∃ a : ℚ, a ≠ 0 ∧ ∀ v ∈ W, v l = a * v m := by
    intro l m g u₁ hu₁ h11 hg0 hl hg hVl
    have hpl : p l ≠ 0 := by
      intro h0
      have := hval H0 l
      rw [h0, Polynomial.eval_zero] at this
      exact hVl (by exact_mod_cast this.symm)
    obtain ⟨a, ha⟩ := proportional_of_eq W (i := l) (j := m) (Q := g + g ^ 3) hpl
      (by simp [hg0]) (fun v hv => by rw [hl v hv]; simp)
    refine ⟨?_, a, ?_, ha⟩
    · have hcomp : (p l).comp (Polynomial.C a * Polynomial.X) = g + g ^ 3 := by
        refine Polynomial.funext fun s => ?_
        have h1 := hl (s • u₁) (W.smul_mem _ hu₁)
        have h2 := ha (s • u₁) (W.smul_mem _ hu₁)
        rw [h2] at h1
        simp only [Pi.smul_apply, smul_eq_mul, h11, mul_one] at h1
        simpa [Polynomial.eval_comp] using h1
      have hgd : 1 ≤ g.natDegree := by
        by_contra hd
        have h1 := Polynomial.eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0)
        rw [h1, Polynomial.eval_C] at hg0
        rw [h1, Polynomial.eval_C, hg0] at hg
        exact hg rfl
      have d1 : (g + g ^ 3).natDegree = 3 * g.natDegree := by
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_pow]
        rw [Polynomial.natDegree_pow]; omega
      have d2 : ((p l).comp (Polynomial.C a * Polynomial.X)).natDegree ≤ (p l).natDegree := by
        rw [Polynomial.natDegree_comp]
        have : (Polynomial.C a * Polynomial.X : Polynomial ℚ).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le a _).trans Polynomial.natDegree_X_le
        calc _ ≤ (p l).natDegree * 1 := Nat.mul_le_mul_left _ this
          _ = _ := mul_one _
      have d3 : (p l).natDegree ≤ ((P l).map constantCoeff).natDegree :=
        Polynomial.natDegree_map_le
      rw [hcomp, d1] at d2
      omega
    · rintro rfl
      exact hpos l (by rw [ha _ hw0, zero_mul])
  obtain ⟨t, ht, u, hu, e1, e2, e3, e4⟩ := vals' H0 hH0 (by simp [H0])
  have ht0 := FSum_pos ht
  have hu0 := FSum_pos hu
  obtain ⟨dP, a, ha0, ha⟩ := last (L.1 3) m g u₁ hu₁ h11 hg0 (fun v hv => by
      rw [(hgh v hv).2.2, dbl, Polynomial.eval_mul, Polynomial.eval_C]; ring)
    (by rw [e1]; exact_mod_cast ht0.ne') (by rw [e3]; positivity)
  obtain ⟨dQ, a', ha0', ha'⟩ := last (L.2 3) m' g' u₂ hu₂ h21 hg0' (fun v hv => by
      rw [(hgh' v hv).2.2, dbl', Polynomial.eval_mul, Polynomial.eval_C]; ring)
    (by rw [e2]; exact_mod_cast hu0.ne') (by rw [e4]; positivity)
  have ccY : ∀ i n, constantCoeff (∑ h ∈ B n, f i h) = y i n := by
    intro i n
    have := hsum {n} i
    rw [Finset.singleton_biUnion, Finset.sum_singleton] at this
    rw [map_sum, this]
  have blk : ∀ i (H : Finset ℕ), ∑ n ∈ H, ∑ h ∈ B n, f i h = ∑ h ∈ H.biUnion B, f i h :=
    fun i H => (sum_blocks hord (f i) H).symm
  refine no_match (P (L.1 3)) (P (L.2 3)) (hP _) dP dQ (fun n => ∑ h ∈ B n, f (L.1 3) h)
    (fun n => ∑ h ∈ B n, f (L.2 3) h) N ?_ ?_ ?_ ?_
  · intro m₀
    by_contra hall
    push Not at hall
    have h1 := hF (C (y (L.2 3) m₀ : ℚ) * X (L.1 3) - C (y (L.1 3) m₀ : ℚ) * X (L.2 3)) m₀ (by
      intro H _ hHm
      simp only [map_sub, map_mul, eval_C, eval_X]
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Finset.sum_eq_zero, Int.cast_zero]
      intro n hn
      have := hall n m₀ (hHm n hn) le_rfl
      simp only [ccY] at this
      linear_combination this) u₁ hu₁
    simp only [map_sub, map_mul, eval_C, eval_X, ha _ hu₁, ha' _ hu₁, h11, h12, mul_zero, sub_zero,
      mul_one] at h1
    have h2 : (y (L.2 3) m₀ : ℚ) ≠ 0 := by exact_mod_cast (hy (L.2 3) m₀).ne'
    exact (mul_ne_zero h2 ha0) h1
  · intro b
    obtain ⟨K, hK⟩ := eventually_le_pow g Polynomial.X (by
      rintro rfl
      rw [Polynomial.eval_zero] at e1
      have : (t : ℚ) ≠ 0 := by exact_mod_cast ht0.ne'
      exact this e1.symm) hg0 1 (by simp)
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hK
    refine ⟨n₀ + K * (b + 1) + 1, fun H hHN hcard => ?_⟩
    have hH : H.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨t, ht, u, hu, e1, e2, e3, e4⟩ := vals' H hH hHN
    have hle := card_le_sum (hy m) H
    have h1 := hn₀ (∑ n ∈ H, y m n).toNat (by omega)
    have e5 : (((∑ n ∈ H, y m n).toNat : ℕ) : ℚ) = w H m := by
      have : (((∑ n ∈ H, y m n).toNat : ℕ) : ℤ) = ∑ n ∈ H, y m n := Int.toNat_of_nonneg (by omega)
      change _ = ((∑ n ∈ H, y m n : ℤ) : ℚ)
      rw [← Int.cast_natCast, this]
    rw [e5, e1, Polynomial.eval_X, ← e5, pow_one, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)] at h1
    have h2 : (∑ n ∈ H, y m n).toNat ≤ K * t := by exact_mod_cast h1
    have h3 : b + 1 < t := by
      by_contra hlt
      have := Nat.mul_le_mul_left K (not_lt.1 hlt)
      omega
    have h4 := gap_bound (t := t) (u := u) (by exact_mod_cast FSum_pos ht)
      (by exact_mod_cast FSum_pos hu) (by exact_mod_cast E₀_ne_E₁ ht hu)
    rw [blk, blk]
    change _ < |V H (L.1 3) - V H (L.2 3)|
    rw [e3, e4]
    omega
  · intro H hH _
    rw [blk, blk]
    exact (hL H hH).2.1
  · intro H hH _ heq
    rw [blk] at heq
    exact (hL H hH).2.2 (sub_eq_zero.2 heq)

end Bad

end PolynomialJSets
