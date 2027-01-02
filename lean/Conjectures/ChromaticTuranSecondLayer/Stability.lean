import Conjectures.ChromaticTuranSecondLayer.Ties

/-!
# Stable distributions: the maximizer and the extremal graph
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset

section Table

/-- The excesses of a state as integers. -/
def stZ (s : Fin 15) (i : Fin 4) : ℤ := stE s i

/-- A replacement of two states that keeps the blocks and the number of additional vertices and
increases the eigenvalue. -/
def Improves (x y x' y' : Fin 15) (m : ℕ) : Prop :=
  stC x' = stC x ∧ stC y' = stC y ∧ stW x' + stW y' = stW x + stW y ∧ 2 ≤ m ∧ m ≤ 3 ∧
    Better (stC x) (stC y) (stZ x) (stZ y) (stZ x') (stZ y') m

lemma improves_of {x y x' y' : Fin 15} {m : ℕ} {c₁ c₂ : ℕ} {e₁ e₂ e₁' e₂' : Fin 4 → ℤ}
    (h : Better c₁ c₂ e₁ e₂ e₁' e₂' m) (h1 : stC x = c₁ ∧ stC x' = c₁ ∧ stC y = c₂ ∧ stC y' = c₂)
    (h2 : stW x' + stW y' = stW x + stW y) (hm : 2 ≤ m ∧ m ≤ 3)
    (h3 : stZ x = e₁ ∧ stZ y = e₂ ∧ stZ x' = e₁' ∧ stZ y' = e₂') : Improves x y x' y' m := by
  obtain ⟨rfl, h4, rfl, h5⟩ := h1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
  exact ⟨h4, h5, h2, hm.1, hm.2, h⟩

/-- Every bad pair can be improved. -/
theorem bad_improves {x y : Fin 15} (h : (x, y) ∈ bad) : ∃ x' y' m, Improves x y x' y' m := by
  simp only [bad, mem_insert, mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨4, 2, _, improves_of better_P1_P1 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨6, 2, _, improves_of better_D0_P1 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨6, 3, _, improves_of better_D0_P12 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨8, 2, _, improves_of better_D1_P1 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨8, 3, _, improves_of better_D1_P12 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨6, 6, _, improves_of better_D0_D13 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨11, 11, _, improves_of better_Q0_Q14 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨11, 5, _, improves_of better_Q0_D1 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨11, 6, _, improves_of better_Q0_D13 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨12, 5, _, improves_of better_Q1_D1 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨12, 6, _, improves_of better_Q1_D13 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨13, 8, _, improves_of better_Q14_D123 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨14, 12, _, improves_of better_Q124_Q124 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨14, 8, _, improves_of better_Q124_D123 (by decide) (by decide) (by decide) (by decide)⟩

end Table

section Exchange

open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- The change of a sum over the blocks under a change of two blocks. -/
lemma sum_change {M : Type*} [AddCommGroup M] (F : ι → Fin 15 → M) (s : ι → Fin 15) {b b' : ι}
    (hne : b ≠ b') (x y : Fin 15) :
    ∑ a, F a (Function.update (Function.update s b x) b' y a)
      = ∑ a, F a (s a) + ((F b x + F b' y) - (F b (s b) + F b' (s b'))) := by
  have h1 : ∑ a, (F a (Function.update (Function.update s b x) b' y a) - F a (s a))
      = (F b x - F b (s b)) + (F b' y - F b' (s b')) := by
    rw [Finset.sum_eq_add b b' hne (fun a _ ha => ?_) (by simp) (by simp)]
    · simp [Function.update_of_ne hne]
    · simp [Function.update_of_ne ha.1, Function.update_of_ne ha.2]
  rw [sum_sub_distrib, sub_eq_iff_eq_add] at h1
  rw [h1]; abel

lemma sum_change_one {M : Type*} [AddCommGroup M] (F : ι → Fin 15 → M) (s : ι → Fin 15) (b : ι)
    (x : Fin 15) :
    ∑ a, F a (Function.update s b x a) = ∑ a, F a (s a) + (F b x - F b (s b)) := by
  have h1 : ∑ a, (F a (Function.update s b x a) - F a (s a)) = F b x - F b (s b) := by
    rw [Finset.sum_eq_single_of_mem b (mem_univ _) fun a _ ha => by simp [Function.update_of_ne ha]]
    simp
  rw [sum_sub_distrib, sub_eq_iff_eq_add] at h1
  rw [h1]; abel

variable {c : ι → ℕ} [Nonempty ι]

/-- **A spectral maximizer is in a stable state.** -/
theorem stable_of_max {p : ℕ} (hp : 4 ≤ p) {s : ι → Fin 15} (hs : ∀ b, c b = stC (s b))
    (hr : 3 ≤ ∑ b, (c b + 1)) {t : ℝ} (ht : swapBound (Fintype.card ι) ≤ t)
    (hrho : rho (blow (joinGraph c) (joinWeight c (ordOf c p fun b => stE (s b)))) = t)
    (hmax : ∀ s' : ι → Fin 15, (∀ b, c b = stC (s' b)) → ∑ b, stW (s' b) = ∑ b, stW (s b) →
      rho (blow (joinGraph c) (joinWeight c (ordOf c p fun b => stE (s' b)))) ≤ t)
    {q : ℕ} {u : ℤ} (hq : ∀ b, c b = q ∨ c b = q + 1) (hu : ∀ b, okAt u (s b)) : Stable q u s := by
  have hc : ∀ b, c b ≤ 3 := fun b => hs b ▸ stC_le _
  have base := fun {s' : ι → Fin 15} (h1 : ∀ b, c b = stC (s' b))
      (h2 : ∑ b, stW (s' b) = ∑ b, stW (s b)) {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) =>
    fun (hlow : ∀ j < m, ∀ g : ℝ, ∑ b, bcoef (c b) (stZ (s b)) g j = ∑ b, bcoef (c b) (stZ (s' b)) g j)
      (hhigh : ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 2 → ∑ b, bcoef (c b) (stZ (s b)) g m + 1 / 32
        ≤ ∑ b, bcoef (c b) (stZ (s' b)) g m) =>
    not_lt.2 (hmax s' h1 h2) (lt_rho_exchange hc hp (fun b i => stE_le _ _) (fun b i => stE_le _ _) hr ht
      hrho hm2 hm3 hlow hhigh)
  refine ⟨fun b => hs b ▸ hq b, hu, fun b hb => ?_, fun b b' hne hbad => ?_⟩
  · have hb2 : c b = 2 := by rw [hs, hb]; rfl
    have hB := better_D3_D3
    have e7 : stZ (s b) = ![0, 0, 1, 0] := by rw [hb]; decide
    have e6 : stZ 6 = ![1, 0, 0, 0] := by decide
    refine base (s' := Function.update s b 6) (fun a => ?_) ?_ (m := 3) (by norm_num) le_rfl
      (fun j hj g => ?_) fun g h0 h1 => ?_
    · by_cases h : a = b
      · subst h; rw [Function.update_self, hb2]; rfl
      · rw [Function.update_of_ne h, hs]
    · have h3 := sum_change_one (fun _ x => (stW x : ℤ)) s b 6
      rw [hb] at h3
      have h4 : (stW 6 : ℤ) - stW 7 = 0 := by decide
      rw [h4, add_zero] at h3
      exact_mod_cast h3
    · have h3 := hB.low j hj g
      rw [sum_change_one (fun a x => bcoef (c a) (stZ x) g j), hb2, e7, e6]; linarith
    · have h3 := hB.high g h0 h1
      rw [sum_change_one (fun a x => bcoef (c a) (stZ x) g 3), hb2, e7, e6]; linarith
  · obtain ⟨x', y', m, i1, i2, i3, i4, i5, hB⟩ := bad_improves hbad
    rw [← hs, ← hs] at hB
    refine base (s' := Function.update (Function.update s b x') b' y') (fun a => ?_) ?_ i4 i5
      (fun j hj g => ?_) fun g h0 h1 => ?_
    · by_cases h : a = b'
      · subst h; rw [Function.update_self, hs, i2]
      · by_cases h2 : a = b
        · subst h2; rw [Function.update_of_ne h, Function.update_self, hs, i1]
        · rw [Function.update_of_ne h, Function.update_of_ne h2, hs]
    · have h3 := sum_change (fun _ x => (stW x : ℤ)) s hne x' y'
      have h4 : (stW x' : ℤ) + stW y' = stW (s b) + stW (s b') := by exact_mod_cast i3
      rw [h4, sub_self, add_zero] at h3
      exact_mod_cast h3
    · rw [sum_change (fun a x => bcoef (c a) (stZ x) g j) s hne, hB.low j hj g, sub_self, add_zero]
    · have h3 := hB.high g h0 h1
      rw [sum_change (fun a x => bcoef (c a) (stZ x) g m) s hne]; linarith

end Exchange

section Extremal

variable {m : ℕ} {c : Fin m → ℕ}

/-- The blocks of the extremal graph are normalized. -/
lemma normal_extra (s : ℕ) (b : Fin m) : Normal (c b) fun a => extra c s b (Fin.ofNat 4 a) := by
  have hle := fun i => extra_le (c := c) s b i
  constructor
  · intro h1
    have h2 : extra c s b 1 = 1 → extra c s b 0 = 1 := extra_mono (by simp [key, stage, second, h1])
    have := hle 0; have := hle 1
    change extra c s b 1 ≤ extra c s b 0
    omega
  · intro h1
    have h2 : extra c s b 3 = 1 → extra c s b 0 = 1 := extra_mono (key_lt (by rw [h1]; decide))
    have h3 : extra c s b 2 = 1 → extra c s b 1 = 1 := extra_mono (by simp [key, stage, second, h1])
    have := hle 0; have := hle 1; have := hle 2; have := hle 3
    change extra c s b 3 < extra c s b 0 ∨ extra c s b 3 = extra c s b 0 ∧ extra c s b 2 ≤ extra c s b 1
    omega

/-- **The extremal graph is in a stable state.** -/
theorem stable_extra {a : ℕ} {s : Fin m → Fin 15} (hs : ∀ b, c b = stC (s b))
    (he : ∀ b, ∀ i ∈ parts (c b), extra c a b i = stE (s b) i)
    {q : ℕ} {u : ℤ} (hq : ∀ b, c b = q ∨ c b = q + 1) (hu : ∀ b, okAt u (s b)) : Stable q u s := by
  have key1 : ∀ b b' (i i' : Fin 4), i ∈ parts (stC (s b)) → i' ∈ parts (stC (s b')) →
      key c b i < key c b' i' → stE (s b) i = 0 → stE (s b') i' = 1 → False := by
    intro b b' i i' hi hi' h1 h2 h3
    rw [← he b i (by rw [hs]; exact hi)] at h2
    rw [← he b' i' (by rw [hs]; exact hi')] at h3
    have := extra_mono h1 h3
    omega
  refine ⟨fun b => hs b ▸ hq b, hu, fun b hb => ?_, fun b b' hne hbad => ?_⟩
  · refine key1 b b 0 2 (by rw [hb]; decide) (by rw [hb]; decide) (key_lt ?_) (by rw [hb]; rfl)
      (by rw [hb]; rfl)
    rw [hs, hb]; decide
  · have h1 : ∀ z ∈ bad, (z.1 ≠ z.2 ∧ ∃ i i' : Fin 4, i ∈ parts (stC z.1) ∧ i' ∈ parts (stC z.2) ∧
        stage (stC z.1) i < stage (stC z.2) i' ∧ stE z.1 i = 0 ∧ stE z.2 i' = 1) ∨
        (z.1 = z.2 ∧ ∃ i i' : Fin 4, i ∈ parts (stC z.1) ∧ i' ∈ parts (stC z.2) ∧
        stage (stC z.1) i = stage (stC z.2) i' ∧ stE z.1 i = 0 ∧ stE z.2 i' = 1) := by decide +kernel
    rcases h1 _ hbad with ⟨-, i, i', h2, h3, h4, h5, h6⟩ | ⟨h7, i, i', h2, h3, h4, h5, h6⟩
    · exact key1 b b' i i' h2 h3 (key_lt (by rw [hs, hs b']; exact h4)) h5 h6
    · simp only at h7 h2 h3 h4 h5 h6
      rcases lt_or_gt_of_ne hne with h8 | h8
      · exact key1 b b' i i' h2 h3 (key_lt_block (by rw [hs, hs b']; exact h4) h8) h5 h6
      · exact key1 b' b i i' (h7 ▸ h2) (h7 ▸ h3)
          (key_lt_block (by rw [hs, hs b, h7]; rw [h7] at h4; exact h4) h8) (h7 ▸ h5) (h7 ▸ h6)

end Extremal

end ChromaticTuranSecondLayer
