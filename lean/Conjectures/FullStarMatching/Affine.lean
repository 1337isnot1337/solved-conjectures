import Conjectures.FullStarMatching.Upper

/-!
# The linear coefficient and affine planes

Equality of the linear coefficient with the bounds in (5) for `s = r ^ 2` and `s = r ^ 2 - 1`
is equivalent to the existence of an affine plane of order `r = q - 1`.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {r s : ℕ}

/-- There is an affine plane of order `r`. -/
def PlaneExists (r : ℕ) : Prop := ∃ L : Finset (Finset (Fin (r ^ 2))), IsAffinePlane r L

theorem PlaneExists.of_plane {P : Type*} [Fintype P] (hr : 2 ≤ r) {L : Finset (Finset P)}
    (h : IsAffinePlane r L) : PlaneExists r := by
  let e : P ≃ Fin (r ^ 2) := Fintype.equivFinOfCardEq h.points
  let F : {ℓ // ℓ ∈ L} → Finset (Fin (r ^ 2)) := fun ℓ => ℓ.1.map e.toEmbedding
  have hF : ∀ ℓ p, p ∈ F ℓ ↔ e.symm p ∈ ℓ.1 := by
    intro ℓ p; simp [F, mem_map_equiv]
  refine ⟨_, IsAffinePlane.of_family hr (by simp) F (fun k => ?_) (fun p p' hne => ?_) ?_⟩
  · rw [card_map]; exact h.size _ k.2
  · obtain ⟨ℓ, ⟨h1, h2, h3⟩, -⟩ := h.join (e.symm p) (e.symm p') (fun h => hne (e.symm.injective h))
    exact ⟨⟨ℓ, h1⟩, (hF _ _).2 h2, (hF _ _).2 h3⟩
  · intro k k' p p' hne h1 h2 h3 h4
    rw [hF] at h1 h2 h3 h4
    have := (h.join (e.symm p) (e.symm p') (fun h => hne (e.symm.injective h))).unique
      ⟨k.2, h1, h2⟩ ⟨k'.2, h3, h4⟩
    simp only [F, this]

/-- The two bounds in (5) coincide for `s = r ^ 2`. -/
theorem turan_full (hr : 2 ≤ r) : (SimpleGraph.turanNumber (r ^ 2) r : ℝ) =
    lam (r + 1) * ((r ^ 2).choose 2 : ℕ) := by
  have h1 := turanNumber_real (q := r) (by omega) r 0 (by omega)
  rw [add_zero, ← pow_two] at h1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (0 : ℝ) < r + 1 := by positivity
  rw [h1, Nat.cast_choose_two, lam, lam]
  push_cast
  field_simp
  ring

/-- The two bounds in (5) coincide for `s = r ^ 2 - 1`. -/
theorem turan_punctured (hr : 2 ≤ r) : (SimpleGraph.turanNumber (r ^ 2 - 1) r : ℝ) =
    lam (r + 1) * ((r ^ 2 - 1).choose 2 : ℕ) := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  have h1 := turanNumber_real (q := t + 1) (by omega) t t (by omega)
  have h2 : (t + 1) ^ 2 - 1 = (t + 1) * t + t := by
    rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring
  have hr1 : (0 : ℝ) < t + 1 + 1 := by positivity
  rw [h2, h1, Nat.cast_choose_two, lam, lam]
  push_cast
  field_simp
  ring

/-! ### Planes from equality -/

/-- Equality in (5) gives lines on the centers. -/
theorem lines_of_rho {q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q) (hρ : rho s q = lam q * (s.choose 2 : ℕ))
    (ht : (SimpleGraph.turanNumber s (q - 1) : ℝ) = lam q * (s.choose 2 : ℕ)) :
    ∃ b : Fin s → Fin s → Fin q, IsLines b ∧
      ∀ a j, ∃ j' < q - 1, ldeg b a j + 1 = s / (q - 1) + if j' < s % (q - 1) then 1 else 0 := by
  obtain ⟨b, p, -, hp, hr, -⟩ := exists_rho hs hq
  choose T hT1 hT2 using exists_gVal hq b
  have hT : Tight b p (fun v => v) T := by
    refine ⟨hp.1, fun v _ => hT1 v, hp.2, ?_, ht⟩
    rw [← hρ, hr]; exact sum_congr rfl fun v _ => by rw [hT2]
  exact ⟨b, hT.lines hs hq⟩

theorem plane_of_rho_full (hr : 2 ≤ r)
    (hρ : rho (r ^ 2) (r + 1) = lam (r + 1) * ((r ^ 2).choose 2 : ℕ)) : PlaneExists r := by
  obtain ⟨b, h1, h2⟩ := lines_of_rho (Nat.one_le_pow _ _ (by omega)) (by omega) hρ (turan_full hr)
  exact h1.plane hr (by simp) (sizes_full hr h2)

theorem one_le_punctured (hr : 2 ≤ r) : 1 ≤ r ^ 2 - 1 ∧ r ^ 2 - 1 + 1 = r ^ 2 := by
  have h6 : 2 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
  omega

theorem plane_of_rho_punctured (hr : 2 ≤ r)
    (hρ : rho (r ^ 2 - 1) (r + 1) = lam (r + 1) * ((r ^ 2 - 1).choose 2 : ℕ)) : PlaneExists r := by
  obtain ⟨b, h1, h2⟩ := lines_of_rho (one_le_punctured hr).1 (by omega) hρ (turan_punctured hr)
  obtain ⟨σ, hσ⟩ := sizes_punctured hr h2
  obtain ⟨L, hL⟩ := h1.plane_option hr (by simpa using (one_le_punctured hr).2) σ hσ
  exact PlaneExists.of_plane hr hL

/-! ### The constant words -/

section Directions

variable {P : Type*} [Fintype P] {b : P → P → Fin (r + 1)}

/-- The lines of one direction do not meet unless they are equal. -/
theorem IsDirections.Ln_eq (hb : IsDirections r b) {p p' : P} {j : Fin (r + 1)}
    (h : p' ∈ Ln b p j) : Ln b p j = Ln b p' j := by
  rcases mem_Ln.1 h with rfl | ⟨h1, rfl⟩
  · rfl
  · rw [hb.lines.Ln_eq h1, hb.symm p' p]

/-- Pairs of centers placed on different lines of direction `j`. -/
def dirGraph (b : P → P → Fin (r + 1)) (hb : ∀ a c, b a c = b c a) (f : Fin s → P)
    (j : Fin (r + 1)) : SimpleGraph (Fin s) where
  Adj a c := f a ≠ f c ∧ b (f a) (f c) ≠ j
  symm := ⟨fun a c h => ⟨h.1.symm, by rw [hb]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem dirGraph_cliqueFree (hr : 2 ≤ r) (hP : Fintype.card P = r ^ 2) (hb : IsDirections r b)
    (f : Fin s → P) (j : Fin (r + 1)) : (dirGraph b hb.symm f j).CliqueFree (r + 1) := by
  intro K hK
  have hd : ∀ a ∈ K, ∀ c ∈ K, a ≠ c → Disjoint (Ln b (f a) j) (Ln b (f c) j) := by
    intro a ha c hc hac
    have h1 := hK.isClique ha hc hac
    rw [disjoint_left]
    intro x hx hx'
    have h2 : f c ∈ Ln b (f a) j := by
      rw [hb.Ln_eq hx, ← hb.Ln_eq hx']; exact mem_Ln.2 (Or.inl rfl)
    rcases mem_Ln.1 h2 with h3 | ⟨-, h3⟩
    · exact h1.1 h3.symm
    · exact h1.2 h3
  have h1 : (K.biUnion fun a => Ln b (f a) j).card = (r + 1) * r := by
    rw [card_biUnion hd, sum_congr rfl fun a _ => by rw [card_Ln, hb.size], sum_const, hK.card_eq,
      smul_eq_mul]
    congr 1; omega
  have h2 := card_le_univ (K.biUnion fun a => Ln b (f a) j)
  rw [h1, hP] at h2
  nlinarith

theorem dirGraph_allowed (hr : 2 ≤ r) (hP : Fintype.card P = r ^ 2) (hb : IsDirections r b)
    (f : Fin s → P) (j : Fin (r + 1)) :
    Allowed (fun a c => b (f a) (f c)) (fun _ => j) (dirGraph b hb.symm f j) :=
  ⟨fun _ _ h => ⟨h.ne, h.2.symm, fun e => h.2 ((hb.symm _ _).trans e.symm)⟩, dirGraph_cliqueFree hr hP hb f j⟩

/-- The value of the uniform distribution on constant words. -/
theorem dirGraph_le_rho (hs : 1 ≤ s) (hr : 2 ≤ r) (hP : Fintype.card P = r ^ 2)
    (hb : IsDirections r b) (f : Fin s → P) :
    ∑ j, (ne (dirGraph b hb.symm f j) : ℝ) ≤ rho s (r + 1) * (r + 1) := by
  have h := family_le_rho hs (show 2 ≤ r + 1 by omega) (fun a c => b (f a) (f c))
    (fun _ : Fin (r + 1) => (1 : ℝ)) (fun _ => zero_le_one) (fun j _ => j)
    (dirGraph b hb.symm f) (fun j _ => dirGraph_allowed hr hP hb f j) (κ := 1) one_pos (by
      intro a j; rw [filter_eq' univ j]; simp)
  simpa using h

/-- For distinct points the linear coefficient is the second bound in (5). -/
theorem rho_of_injective (hs : 1 ≤ s) (hr : 2 ≤ r) (hP : Fintype.card P = r ^ 2)
    (hb : IsDirections r b) (f : Fin s → P) (hf : Function.Injective f) :
    rho s (r + 1) = lam (r + 1) * (s.choose 2 : ℕ) := by
  refine le_antisymm (rho_le_pairs hs (by omega)) ?_
  have h := dirGraph_le_rho hs hr hP hb f
  have h1 : (2 * ∑ j, (ne (dirGraph b hb.symm f j) : ℝ)) = r * (s * (s - 1)) := by
    have k1 : ∀ j, (2 * ne (dirGraph b hb.symm f j) : ℝ) =
        ∑ a, ∑ c, if (dirGraph b hb.symm f j).Adj a c then 1 else 0 := by
      intro j; exact_mod_cast two_mul_ne (dirGraph b hb.symm f j)
    rw [mul_sum, sum_congr rfl fun j _ => k1 j, sum_comm]
    have k2 : ∀ a c : Fin s, (∑ j, if (dirGraph b hb.symm f j).Adj a c then (1 : ℝ) else 0) =
        r - if a = c then (r : ℝ) else 0 := by
      intro a c
      have k3 : ∀ j, (dirGraph b hb.symm f j).Adj a c ↔ f a ≠ f c ∧ b (f a) (f c) ≠ j :=
        fun _ => Iff.rfl
      by_cases hac : a = c
      · simp [hac]
      · have hne : f a ≠ f c := fun h => hac (hf h)
        have : ∀ j, (if (dirGraph b hb.symm f j).Adj a c then (1 : ℝ) else 0) =
            1 - if b (f a) (f c) = j then 1 else 0 := by
          intro j; by_cases h : b (f a) (f c) = j <;> simp [k3, hne, h]
        rw [sum_congr rfl fun j _ => this j, sum_sub_distrib]; simp [hac]
    rw [sum_congr rfl fun a _ => sum_comm]
    simp only [k2, sum_sub_distrib, sum_ite_eq]
    simp; ring
  have hr1 : (0 : ℝ) < r + 1 := by positivity
  have h2 : lam (r + 1) * ((s.choose 2 : ℕ) : ℝ) * (r + 1) = r * (s * (s - 1)) / 2 := by
    rw [Nat.cast_choose_two, lam]; push_cast; field_simp; ring
  refine le_of_mul_le_mul_right ?_ hr1
  rw [h2]; linarith

end Directions

/-- If there is an affine plane of order `r`, then `ρ = r / (r + 1) * s.choose 2` for all
`s ≤ r ^ 2`. -/
theorem rho_of_plane (hr : 2 ≤ r) (h : PlaneExists r) (hs : 1 ≤ s) (hsr : s ≤ r ^ 2) :
    rho s (r + 1) = lam (r + 1) * (s.choose 2 : ℕ) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨b, hb⟩ := hL.exists_directions hr
  exact rho_of_injective hs hr (by simp) hb (Fin.castLE hsr) (Fin.castLE_injective hsr)

end FullStarMatching
