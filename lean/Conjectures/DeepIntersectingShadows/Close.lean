import Conjectures.DeepIntersectingShadows.Descent
import Conjectures.DeepIntersectingShadows.Bridge

/-!
# From an optimal family to a family on finitely many coordinates
-/

open Finset

namespace DeepIntersectingShadows

lemma dist_self {n a : ℕ} {T : Finset (Finset ℕ)} (hT : ∀ X ∈ T, X ⊆ range n) :
    dist a 0 n (lvl a T) T = 0 := by
  have h1 : ∀ X ∈ T, ch 0 ((a : ℤ) - #X) - 2 * (phi (lvl a T) n X : ℤ) =
      -if #X = a then 1 else 0 := fun X hX => by
    have h2 : phi (lvl a T) n X = if #X = a then 1 else 0 := by
      rw [phi]
      have : (lvl a T).filter (fun S => S ∩ range n = X) = if #X = a then {X} else ∅ := by
        ext S
        rw [mem_filter, mem_lvl]
        constructor
        · rintro ⟨⟨h3, h4⟩, h5⟩
          rw [inter_eq_left.2 (hT S h3)] at h5
          subst h5; simp [h4]
        · split_ifs with h
          · rw [mem_singleton]; rintro rfl
            exact ⟨⟨hX, h⟩, inter_eq_left.2 (hT S hX)⟩
          · simp
      rw [this]; split_ifs <;> rfl
    rw [h2]
    split_ifs with h
    · rw [h, sub_self]; rfl
    · rcases lt_or_gt_of_ne h with h | h
      · rw [ch_of_gt (by push_cast; omega)]; rfl
      · rw [ch_of_neg _ (by omega)]; rfl
  rw [dist, sum_congr rfl h1, sum_neg_distrib, lvl, card_filter]
  push_cast; ring

/-- A partial family scores no more than an optimal one. -/
lemma W_le_of_max {t r k m N : ℕ} (hn : 2 * r + t + 1 = m + N) {v : ℤ}
    (hmax : ∀ T, Adm t (range (2 * r + t + 1)) T → W (r + t) k 0 T ≤ v) {T : Finset (Finset ℕ)}
    (hT : Adm t (range m) T) : W (r + t) k N T ≤ v := by
  obtain ⟨T', h1, h2⟩ := exists_extend hT (r + t) k N
  rw [← hn] at h1
  exact h2 ▸ hmax T' h1

/-- An optimal shifted family is close to a family that depends on `t + 2 I` coordinates. -/
theorem exists_close (t k : ℕ) (ht : 1 ≤ t) (hk : 2 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, ∀ r ≥ R,
    ∀ F, Adm t (range (2 * r + t + 1)) F → Shifted F →
    (∀ T, Adm t (range (2 * r + t + 1)) T → W (r + t) k 0 T ≤ W (r + t) k 0 F) →
    ∃ H, Adm t (range (t + 2 * ((t - 1) * (k - 1) / 2))) H ∧ Shifted H ∧
      ((2 * r + t + 1 : ℕ) : ℝ) * dist (r + t) (2 * r + 1 - 2 * ((t - 1) * (k - 1) / 2))
        (t + 2 * ((t - 1) * (k - 1) / 2)) (lvl (r + t) F) H ≤
        C * (2 * r + t + 1).choose (r + t) := by
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = 10 * k + 10 + 4 * k ^ 2 * ((t - 1) * (k - 1) + 1) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = (t - 1) * (k - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 2 * k * (t + 2 * k) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2 * 4 ^ k * ((t - 1) * (k - 1) + 1) * (t + 1) := ⟨_, rfl⟩
  rw [← hI]
  refine ⟨N₀ * ((N₀ + 1) * (2 * κ + 4 * t * κ)) + E * (N₀ * (4 * t * κ)), by positivity,
    N₀ * (8 * t * κ) * 2 ^ t + 2 * N₀ + 4 * I + 2 * t + κ + k + 20, fun r hr F hF hFs hmax => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * r + t + 1 := ⟨_, rfl⟩
  have hκr : 2 * k * (t + 2 * k) ≤ r + 1 := by omega
  rw [← hn] at hF hmax ⊢
  set M : ℝ := (n.choose (r + t) : ℝ) with hM
  have hM0 : 0 < M := by rw [hM]; exact_mod_cast Nat.choose_pos (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set P := lvl (r + t) F
  have hP : P ⊆ powersetCard (r + t) (range (2 * r + t + 1)) := fun S hS =>
    mem_powersetCard.2 ⟨hn ▸ hF.sub _ (mem_lvl.1 hS).1, (mem_lvl.1 hS).2⟩
  have hPs : Shifted P := fun X hX p q h1 h2 h3 =>
    mem_lvl.2 ⟨hFs _ (mem_lvl.1 hX).1 p q h1 h2 h3, by rw [card_sw]; exact (mem_lvl.1 hX).2⟩
  have hmax' : ∀ {m N : ℕ}, n = m + N → ∀ {T}, Adm t (range m) T →
      (W (r + t) k N T : ℝ) ≤ W (r + t) k 0 F := fun h _ hT => by
    exact_mod_cast W_le_of_max (hn ▸ h) (hn ▸ hmax) hT
  -- the optimal score is not too small
  have hc0 : M ≤ 2 ^ t * 2 * (n * W (r + t) k 0 F) := by
    have h1 := c_zero_lower (t := t) (r := r) hk (by omega)
    obtain ⟨T, h2, h3⟩ := exists_extend (adm_cand t 0) (r + t) k (2 * r + 1 - 2 * 0)
    rw [W_cand] at h3
    rw [show t + 2 * 0 + (2 * r + 1 - 2 * 0) = n by omega] at h2
    have h4 : c t r k 0 ≤ W (r + t) k 0 F := h3 ▸ hmax T h2
    have h5 : (2 * M : ℝ) ≤ 2 ^ t * 4 * ((r + 2) * c t r k 0) := by
      rw [hM, hn]; exact_mod_cast h1
    have h6 : (c t r k 0 : ℝ) ≤ W (r + t) k 0 F := by exact_mod_cast h4
    have h7 : (0 : ℝ) ≤ c t r k 0 := by exact_mod_cast c_zero_nonneg _ _ _
    have h8 : ((r : ℝ) + 2) ≤ n := by exact_mod_cast (by omega : r + 2 ≤ n)
    have h9 := mul_le_mul h8 h6 h7 hn0.le
    have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 2 ^ t * 4)
    linarith
  set y : ℝ := M / n with hy
  have hy0 : 0 < y := by positivity
  have hyM : n * y = M := by rw [hy]; field_simp
  set A : ℝ := 4 * t * κ * y / n with hA
  have hA0 : 0 ≤ A := by positivity
  have hAn : n * A = 4 * t * κ * y := by rw [hA]; field_simp
  have hAy : A ≤ 4 * t * κ * y := by
    rw [← hAn]; exact le_mul_of_one_le_left hA0 (by exact_mod_cast (by omega : 1 ≤ n))
  -- the first stages
  have phase1 : ∀ N ≤ N₀, ∃ T, Adm t (range (n - N)) T ∧ Shifted T ∧
      (W (r + t) k 0 F : ℝ) - W (r + t) k N T ≤ N * A ∧
      (dist (r + t) N (n - N) P T : ℝ) ≤ N * ((N₀ + 1) * (2 * κ + 4 * t * κ) * y) := by
    intro N
    induction N with
    | zero =>
      intro _
      refine ⟨F, by simpa using hF, hFs, by simp, ?_⟩
      rw [Nat.sub_zero, dist_self hF.sub]; simp
    | succ N ih =>
      intro hN
      obtain ⟨T, h1, h2, h3, h4⟩ := ih (by omega)
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 + N := ⟨n - N - 1, by omega⟩
      rw [show n - N = m + 1 by omega] at h1 h4
      rw [show n - (N + 1) = m by omega]
      have hNr : (N : ℝ) + 1 ≤ N₀ := by exact_mod_cast hN
      have hW : 0 < W (r + t) k N T := by
        have h5 : (N : ℝ) * A ≤ N₀ * A := mul_le_mul_of_nonneg_right (by linarith) hA0
        have h6 : (N₀ : ℝ) * (8 * t * κ) * 2 ^ t < n := by
          exact_mod_cast (by omega : N₀ * (8 * t * κ) * 2 ^ t < n)
        have h7 : (N₀ : ℝ) * A < W (r + t) k 0 F := by
          refine lt_of_mul_lt_mul_left (a := 2 ^ t * 2 * (n : ℝ)) ?_ (by positivity)
          have h8 := mul_lt_mul_of_pos_right h6 hy0
          rw [hyM] at h8
          have h9 : 2 ^ t * 2 * (n : ℝ) * (N₀ * A) = 2 ^ t * 2 * N₀ * (n * A) := by ring
          rw [h9, hAn]
          linarith
        have : (0 : ℝ) < W (r + t) k N T := by linarith
        exact_mod_cast this
      have h5 := pivotal_few (by omega) hκr (by omega) (hn ▸ hm) h1 h2 hW
      obtain ⟨T', x, hx, h6, h7, h8, h9⟩ := stage_early (k := k) ht (by omega) (hn ▸ hm) (by omega)
        hP hPs h1 h2
      set S : ℝ := ((∑ X ∈ piv m T, ch N (((r + t : ℕ) : ℤ) - #X) : ℤ) : ℝ) with hSd
      have hS0 : 0 ≤ S := by
        have : (0 : ℤ) ≤ ∑ X ∈ piv m T, ch N (((r + t : ℕ) : ℤ) - #X) :=
          sum_nonneg fun _ _ => ch_nonneg _ _
        rw [hSd]; exact_mod_cast this
      rw [← hn] at h5
      have h5' : ((m : ℝ) + 1) * S ≤ κ * M := by rw [hκ]; push_cast at h5 ⊢; exact h5
      have hm2 : (n : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : n ≤ 2 * m)
      have hm0 : (0 : ℝ) < m := by linarith
      have hS : S ≤ 2 * κ * y := by
        refine le_of_mul_le_mul_left ?_ hn0
        have := mul_le_mul_of_nonneg_right hm2 hS0
        have e : (n : ℝ) * (2 * κ * y) = 2 * κ * M := by rw [← hyM]; ring
        rw [e]; linarith
      have hloss : (W (r + t) k N T : ℝ) - W (r + t) k (N + 1) T' + x ≤ A := by
        refine le_of_mul_le_mul_left (h8.trans ?_) hm0
        have h10 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ t)
        have h11 := mul_le_mul_of_nonneg_right hm2 hA0
        rw [hAn] at h11
        linarith
      have hmx := hmax' (by omega : n = m + (N + 1)) h6
      refine ⟨T', h6, h7, by push_cast; linarith, h9.trans ?_⟩
      have hx' : x ≤ (N₀ + 1) * A := by
        have := mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) ≤ N₀) hA0
        linarith
      have h12 : ((N : ℝ) + 1) * S ≤ (N₀ + 1) * (2 * κ * y) :=
        mul_le_mul (by linarith) hS hS0 (by positivity)
      have h13 := mul_le_mul_of_nonneg_left hAy (by positivity : (0 : ℝ) ≤ N₀ + 1)
      push_cast
      linarith
  obtain ⟨T₀, a1, a2, a3, a4⟩ := phase1 N₀ le_rfl
  -- the later stages
  have hE0 : (0 : ℝ) < E := by rw [hE]; positivity
  set η : ℝ := 1 / (E * n) with hη
  have hη0 : 0 < η := by positivity
  have hηE : η * (E * n) = 1 := by rw [hη]; field_simp
  have hη1 : η * (2 * 4 ^ k * ((t - 1) * (k - 1) + 1 : ℕ) * (t + 1) * (2 * r + t + 1 : ℕ)) ≤ 1 := by
    rw [← hn]; rw [hE] at hηE; push_cast at hηE ⊢; linarith
  have phase2 : ∀ N, N₀ ≤ N → N ≤ n - (t + 2 * I) → ∃ T, Adm t (range (n - N)) T ∧ Shifted T ∧
      η * dist (r + t) N (n - N) P T - W (r + t) k N T ≤
        η * dist (r + t) N₀ (n - N₀) P T₀ - W (r + t) k N₀ T₀ := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => intro _; exact ⟨T₀, a1, a2, le_rfl⟩
    | succ N hN ih =>
      intro hN'
      obtain ⟨T, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 + N := ⟨n - N - 1, by omega⟩
      rw [show n - N = m + 1 by omega] at h1 h3
      rw [show n - (N + 1) = m by omega]
      obtain ⟨T', h4, h5, h6⟩ := stage_late (k := k) ht (by omega) (hn ▸ hm) (by omega)
        (by omega) (by omega) hη0.le hη1 hP hPs h1 h2
      exact ⟨T', h4, h5, by linarith⟩
  obtain ⟨H, b1, b2, b3⟩ := phase2 (n - (t + 2 * I)) (by omega) le_rfl
  rw [show n - (n - (t + 2 * I)) = t + 2 * I by omega] at b1 b3
  rw [show n - (t + 2 * I) = 2 * r + 1 - 2 * I by omega] at b3
  refine ⟨H, b1, b2, ?_⟩
  have hmx := hmax' (by omega : n = t + 2 * I + (2 * r + 1 - 2 * I)) b1
  set δ : ℝ := ((dist (r + t) (2 * r + 1 - 2 * I) (t + 2 * I) P H : ℤ) : ℝ)
  have h1 : η * δ ≤ η * (N₀ * ((N₀ + 1) * (2 * κ + 4 * t * κ) * y)) + N₀ * A := by
    have := mul_le_mul_of_nonneg_left a4 hη0.le
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (E * n) * n)
  have h3 : (E * n * n : ℝ) * (η * δ) = n * δ := by
    linear_combination (n * δ : ℝ) * hηE
  have h4 : (E * n * n : ℝ) * (η * (N₀ * ((N₀ + 1) * (2 * κ + 4 * t * κ) * y)) + N₀ * A) =
      (N₀ * ((N₀ + 1) * (2 * κ + 4 * t * κ)) + E * (N₀ * (4 * t * κ))) * M := by
    linear_combination (n * (N₀ * ((N₀ + 1) * (2 * κ + 4 * t * κ) * y)) : ℝ) * hηE +
      (E * n * N₀ : ℝ) * hAn + (N₀ * ((N₀ + 1) * (2 * κ + 4 * t * κ)) + E * (N₀ * (4 * t * κ))) * hyM
  rw [h3, h4] at h2
  exact h2

end DeepIntersectingShadows
