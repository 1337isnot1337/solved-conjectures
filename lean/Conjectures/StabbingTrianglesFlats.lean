import Conjectures.StabbingTrianglesFlats.Count
import Conjectures.StabbingTrianglesFlats.Diagonal
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The sharp constant for stabbing triangles by flats of codimension two

This formalizes `results/stabbing-triangles-flats/PROOF.md`. For `d ≥ 2` and every `n` there is
a set of `n` points in general position in `ℝ ^ d` such that every `(d - 2)`-flat meets at most
`n³ / 24 (1 - 1 / (2 d - 1)²) + (d - 1) n²` of the closed triangles spanned by the set, and lies
in a closed halfspace with at most `(d - 1) / (2 d - 1) n + 2 d - 1` of the points.

Main statements:

* `exists_points`: both bounds, for the same set, without any hypothesis;
* `stabbingConstant_le`: the upper bound for the constant `c_{d,d-2}`, without any hypothesis;
* `stabbingConstant_eq`: the value of `c_{d,d-2}`, from the lower bound of Bukh, Matoušek and
  Nivasch, which is the explicit hypothesis `BukhMatousekNivaschLowerBound`.
-/

namespace StabbingTrianglesFlats

open Finset Module Filter

/-! ## Definitions -/

/-- A finite set in `ℝ ^ d` is in general position if every subset of at most `d + 1` points is
affinely independent. -/
def GeneralPosition {d : ℕ} (S : Finset (Fin d → ℝ)) : Prop :=
  ∀ T ⊆ S, T.card ≤ d + 1 → AffineIndependent ℝ fun x : T => (x : Fin d → ℝ)

/-- A `k`-flat: a nonempty affine subspace of dimension `k`. -/
def IsFlat {d : ℕ} (k : ℕ) (F : AffineSubspace ℝ (Fin d → ℝ)) : Prop :=
  (F : Set (Fin d → ℝ)).Nonempty ∧ finrank ℝ F.direction = k

open Classical in
/-- The number of closed triangles with vertices in `S` that meet `F`. -/
noncomputable def stabbed {d : ℕ} (S : Finset (Fin d → ℝ)) (F : AffineSubspace ℝ (Fin d → ℝ)) :
    ℕ :=
  ((S.powersetCard 3).filter fun T : Finset (Fin d → ℝ) =>
    (convexHull ℝ (T : Set (Fin d → ℝ)) ∩ (F : Set (Fin d → ℝ))).Nonempty).card

/-- Every set of `n` points in general position in `ℝ ^ d` admits a `(d - 2)`-flat that meets at
least `c n³ - o(n³)` of the triangles. -/
def Admissible (d : ℕ) (c : ℝ) : Prop :=
  ∃ g : ℕ → ℝ, g =o[atTop] (fun n : ℕ => (n : ℝ) ^ 3) ∧
    ∀ (n : ℕ) (S : Finset (Fin d → ℝ)), S.card = n → GeneralPosition S →
      ∃ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat (d - 2) F ∧
        c * (n : ℝ) ^ 3 - g n ≤ stabbed S F

/-- The constant `c_{d,d-2}`. -/
noncomputable def stabbingConstant (d : ℕ) : ℝ := sSup {c | Admissible d c}

/-- The lower bound for `c_{d,d-2}` that follows from Theorem 1.6 of Bukh, Matoušek and Nivasch,
Stabbing simplices by points and flats (see `lowerBound_of_quadratic_error`). That theorem is
published and is not proved here. -/
def BukhMatousekNivaschLowerBound : Prop :=
  ∀ d : ℕ, 2 ≤ d → Admissible d (1 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2))

/-! ## The point set -/

/-- The first `n` points of the stretched diagonal. -/
noncomputable def diagonal {A : ℝ} (hA : 1 < A) {N : ℕ} (hN : 1 ≤ N) {d : ℕ} (hd : 1 ≤ d)
    (n : ℕ) : Finset (Fin d → ℝ) :=
  (range n).map ⟨pt A N n d, pt_injective hA hN hd⟩

lemma generalPosition_diagonal {A : ℝ} (hA : 8 ≤ A) {N : ℕ} (hN : 1 ≤ N) {d : ℕ} (hd : 1 ≤ d)
    (hAd : (d : ℝ) * Real.exp (-(A / 16)) < 1) (n : ℕ) :
    GeneralPosition (diagonal (by linarith : 1 < A) hN hd n) := by
  classical
  intro T hT hcard
  have hinj := pt_injective (n := n) (by linarith : 1 < A) hN hd
  obtain ⟨I, hI, rfl⟩ := subset_map_iff.1 hT
  rw [card_map] at hcard
  rcases I.eq_empty_or_nonempty with rfl | hne
  · have : IsEmpty {x // x ∈ (∅ : Finset ℕ).map ⟨pt A N n d, hinj⟩} := ⟨fun x => by
      simpa using x.2⟩
    exact affineIndependent_of_subsingleton ℝ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
  have hind := affineIndependent_pt hA hN hAd (k := k) (by omega) (I.orderEmbOfFin hk)
    (I.orderEmbOfFin hk).strictMono fun l => mem_range.1 (hI (I.orderEmbOfFin_mem hk l))
  let e : Fin (k + 1) → {x // x ∈ I.map ⟨pt A N n d, hinj⟩} := fun l =>
    ⟨pt A N n d (I.orderEmbOfFin hk l), mem_map.2 ⟨_, I.orderEmbOfFin_mem hk l, rfl⟩⟩
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      exact (I.orderEmbOfFin hk).injective (hinj (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
      have : j ∈ Set.range (I.orderEmbOfFin hk) := by
        rw [range_orderEmbOfFin]; exact hj
      obtain ⟨l, rfl⟩ := this
      exact ⟨l, rfl⟩
  exact (affineIndependent_equiv (Equiv.ofBijective e he)).1 hind

/-! ## The two bounds -/

/-- The sign pattern of the projected points for a flat of codimension two. -/
lemma exists_signPattern {d : ℕ} (hd : 2 ≤ d) {A : ℝ} (hA : 8 ≤ A)
    (hAd : ((d : ℝ) + 1) ^ 2 * Real.exp (-(A / 2)) ≤ 1 / 2)
    (hcrit : ∀ (N t : ℕ) (c : ℕ → ℝ × ℝ),
      (∀ a b, a < b → b ≤ d → br (c a) (c b) ≠ 0) → ∀ C : Finset ℕ,
      (∀ r ∈ C, ∃ a b a' b', a < b ∧ b ≤ d ∧ a' < b' ∧ b' ≤ d ∧
        A ^ (N * r + t + 1) ≤ |lw c a b - lw c a' b'| ∧
        |lw c a b - lw c a' b'| < A ^ (N * (r + 1) + t)) →
      C.card ≤ 2 * d - 2) (n : ℕ) (c : ℕ → ℝ × ℝ)
    (hc : ∃ a b, a < b ∧ b ≤ d ∧ br (c a) (c b) ≠ 0) :
    ∃ X ⊆ range n, X.card ≤ 2 * d - 2 ∧ (∀ j, blk X j < 2 * d - 1) ∧
      SignPattern (fun i j => br (aff c (pt A ((d + 1) ^ 4 + 3) n d i))
        (aff c (pt A ((d + 1) ^ 4 + 3) n d j))) (range n \ X) (blk X) := by
  obtain ⟨X, hXn, hX, h⟩ := sign_pattern hd hA hAd hcrit n c hc
  refine ⟨X, hXn, hX, fun j => by have := blk_le X j; omega, ?_⟩
  simp only [aff_pt]
  constructor
  · exact fun i j => br_swap _ _
  · exact blk_mono X
  · intro i hi j hj hij
    simp only [Finset.mem_sdiff, mem_range] at hi hj
    exact (h i j hij hj.1 hi.2 hj.2).1
  · intro i hi j hj hij i' hi' j' hj' hij' h1 h2
    simp only [Finset.mem_sdiff, mem_range] at hi hj hi' hj'
    exact (h i j hij hj.1 hi.2 hj.2).2 i' j' hij' hj'.1 hi'.2 hj'.2 h1 h2

/-- The bound of `exists_shallow` for `2 x - 1` blocks. -/
lemma half_block_bound (m x : ℝ) (hx : 0 < 2 * x - 1) :
    m / 2 * (1 - 1 / (2 * x - 1)) = (x - 1) / (2 * x - 1) * m := by
  field_simp
  ring

/-- **The upper bound of Theorem 1, and Theorem 2.** For every `d ≥ 2` and every
`n` there is a set of `n` points in general
position in `ℝ ^ d` such that every `(d - 2)`-flat meets at most
`n³ / 24 (1 - 1 / (2 d - 1)²) + (d - 1) n²` of the triangles and lies in a closed halfspace
`{x | r ≤ f x}` with at most `(d - 1) / (2 d - 1) n + 2 d - 1` of the points. -/
theorem exists_points (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    ∃ S : Finset (Fin d → ℝ), S.card = n ∧ GeneralPosition S ∧
      (∀ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat (d - 2) F →
        (stabbed S F : ℝ) ≤
          (n : ℝ) ^ 3 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2) + ((d : ℝ) - 1) * (n : ℝ) ^ 2) ∧
      ∀ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat (d - 2) F →
        ∃ (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (r : ℝ), f ≠ 0 ∧ (∀ x ∈ F, r ≤ f x) ∧
          ((S.filter fun x => r ≤ f x).card : ℝ) ≤
            ((d : ℝ) - 1) / (2 * (d : ℝ) - 1) * n + (2 * (d : ℝ) - 1) := by
  classical
  obtain ⟨A, hA₀⟩ := exists_base hd
  obtain ⟨hA, hAd, hAd', hcrit⟩ := hA₀ A le_rfl
  have hd1 : 1 ≤ d := by omega
  have hN : 1 ≤ (d + 1) ^ 4 + 3 := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hM : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hM2 : ((2 * d - 2 : ℕ) : ℝ) = 2 * (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hinj := pt_injective (n := n) (by linarith : 1 < A) hN hd1
  refine ⟨diagonal (by linarith : 1 < A) hN hd1 n, by simp [diagonal],
    generalPosition_diagonal hA hN hd1 hAd' n, ?_, ?_⟩
  · rintro F ⟨hF, hdim⟩
    obtain ⟨c, ψ, -, haff, hzero, hminor⟩ := exists_projection hd F hF hdim
    obtain ⟨X, hXn, hX, hblk, hpat⟩ := exists_signPattern hd hA hAd hcrit n c hminor
    set V := range n \ X
    set p := pt A ((d + 1) ^ 4 + 3) n d
    let 𝒯 := ((range n).powersetCard 3).filter fun T =>
      (convexHull ℝ ((T.map ⟨p, hinj⟩ : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ∩
        (F : Set (Fin d → ℝ))).Nonempty
    have hst : stabbed (diagonal (by linarith : 1 < A) hN hd1 n) F = 𝒯.card := by
      unfold stabbed diagonal
      rw [powersetCard_map, filter_map, card_map]
      rfl
    have h1 := card_touching_le n X (𝒯.filter fun T => ∃ x ∈ X, x ∈ T) fun T hT => by
      obtain ⟨hT, hx⟩ := mem_filter.1 hT
      obtain ⟨a, b⟩ := mem_powersetCard.1 (mem_filter.1 hT).1
      exact ⟨a, b, hx⟩
    have h2 := hpat.card_cyclic_le (fun v _ => hblk v) (𝒯.filter fun T => ¬ ∃ x ∈ X, x ∈ T)
      (fun T hT => by
        obtain ⟨hT, hx⟩ := mem_filter.1 hT
        obtain ⟨a, b⟩ := mem_powersetCard.1 (mem_filter.1 hT).1
        exact ⟨fun x hxT => mem_sdiff.2 ⟨a hxT, fun hxX => hx ⟨x, hxX, hxT⟩⟩, b⟩)
      (fun u v w huv hvw hwu hT => by
        obtain ⟨hT, hx⟩ := mem_filter.1 hT
        obtain ⟨hT, x, hx1, hx2⟩ := mem_filter.1 hT
        obtain ⟨a, -⟩ := mem_powersetCard.1 hT
        have mem : ∀ y ∈ ({u, v, w} : Finset ℕ), y ∈ V := fun y hy =>
          mem_sdiff.2 ⟨a hy, fun hyX => hx ⟨y, hyX, hy⟩⟩
        have hu := mem u (by simp)
        have hv := mem v (by simp)
        have hw := mem w (by simp)
        have hx1' : x ∈ convexHull ℝ ({p u, p v, p w} : Set (Fin d → ℝ)) := by
          simpa [Set.image_insert_eq] using hx1
        obtain ⟨α, β, γ, hα, hβ, hγ, hs, h0⟩ := exists_weights haff hx1' (hzero x hx2)
        exact same_sign hα hβ hγ hs h0 (hpat.ne' hu hv huv) (hpat.ne' hv hw hvw)
          (hpat.ne' hw hu hwu))
    have h3 : (𝒯.card : ℝ) = (𝒯.filter fun T => ∃ x ∈ X, x ∈ T).card +
        (𝒯.filter fun T => ¬ ∃ x ∈ X, x ∈ T).card := by
      exact_mod_cast (card_filter_add_card_filter_not _).symm
    have hX' : (X.card : ℝ) ≤ 2 * (d : ℝ) - 2 := by rw [← hM2]; exact_mod_cast hX
    have hV : (V.card : ℝ) ≤ n := by
      exact_mod_cast (card_le_card sdiff_subset).trans (card_range n).le
    rw [hM] at h2
    have h4 : 0 ≤ 1 - 1 / (2 * (d : ℝ) - 1) ^ 2 := by
      rw [sub_nonneg, div_le_one (by nlinarith)]
      nlinarith
    have h5 : (V.card : ℝ) ^ 3 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2) ≤
        (n : ℝ) ^ 3 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2) := by gcongr
    have h6 : (X.card : ℝ) * ((n : ℝ) ^ 2 / 2) ≤ (2 * (d : ℝ) - 2) * ((n : ℝ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hX' (by positivity)
    rw [hst, h3]
    linarith
  · rintro F ⟨hF, hdim⟩
    obtain ⟨c, ψ, hψ, haff, hzero, hminor⟩ := exists_projection hd F hF hdim
    obtain ⟨X, hXn, hX, hblk, hpat⟩ := exists_signPattern hd hA hAd hcrit n c hminor
    set V := range n \ X
    set p := pt A ((d + 1) ^ 4 + 3) n d
    let L : ℝ × ℝ → (ℝ × ℝ) →ₗ[ℝ] ℝ := fun v =>
      v.1 • LinearMap.snd ℝ ℝ ℝ - v.2 • LinearMap.fst ℝ ℝ ℝ
    have hL : ∀ v y, L v y = br v y := fun v y => by simp [L, br]
    have hspace : ∀ v : ℝ × ℝ, v ≠ 0 → (L v ∘ₗ ψ) ≠ 0 ∧
        ∀ x, -L v (c 0) ≤ (L v ∘ₗ ψ) x ↔ 0 ≤ br v (aff c x) := by
      intro v hv
      constructor
      · intro h0
        obtain ⟨x, hx⟩ := hψ (-v.2, v.1)
        have h1 := LinearMap.congr_fun h0 x
        rw [LinearMap.comp_apply, hx, hL] at h1
        simp only [br, LinearMap.zero_apply] at h1
        have a1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        have a2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        exact hv (Prod.ext a1 a2)
      · intro x
        rw [← hL, haff, map_add, LinearMap.comp_apply]
        constructor <;> intro h <;> linarith
    have hF0 : ∀ v : ℝ × ℝ, ∀ x ∈ F, 0 ≤ br v (aff c x) := by
      intro v x hx
      rw [hzero x hx]; simp [br]
    have hq : 0 ≤ ((d : ℝ) - 1) / (2 * (d : ℝ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    have hsplit : n = X.card + V.card := by
      have := card_sdiff_add_card_eq_card hXn
      rw [card_range] at this
      simp only [V]; omega
    have hX' : (X.card : ℝ) ≤ 2 * (d : ℝ) - 2 := by rw [← hM2]; exact_mod_cast hX
    rcases le_or_gt V.card 1 with hV1 | hV1
    · obtain ⟨h1, h2⟩ := hspace (1, 0) (by simp)
      refine ⟨_, _, h1, fun x hx => (h2 x).2 (hF0 _ x hx), ?_⟩
      have h3 := card_le_card (filter_subset (fun x => -L (1, 0) (c 0) ≤ (L (1, 0) ∘ₗ ψ) x)
        (diagonal (by linarith : 1 < A) hN hd1 n))
      have h4 : (diagonal (by linarith : 1 < A) hN hd1 n).card = n := by simp [diagonal]
      rw [h4] at h3
      have h5 : (n : ℝ) ≤ 2 * (d : ℝ) - 1 := by rw [← hM]; exact_mod_cast (by omega)
      have h6 := mul_nonneg hq (Nat.cast_nonneg (α := ℝ) n)
      have h7 : ((filter (fun x => -L (1, 0) (c 0) ≤ (L (1, 0) ∘ₗ ψ) x)
        (diagonal (by linarith : 1 < A) hN hd1 n)).card : ℝ) ≤ n := by exact_mod_cast h3
      linarith
    · obtain ⟨u, hu, s, hs, hcard⟩ := hpat.exists_shallow (M := 2 * d - 1) (by omega)
        (fun v _ => hblk v) (card_pos.1 (by omega))
      have hu0 : aff c (p u) ≠ 0 := by
        intro h0
        obtain ⟨w, hw, hwu⟩ := exists_mem_ne hV1 u
        have := hpat.ne' hu hw hwu.symm
        exact this (by simp only [p] at h0 ⊢; rw [h0]; simp [br])
      obtain ⟨h1, h2⟩ := hspace (s • aff c (p u)) (smul_ne_zero hs hu0)
      refine ⟨_, _, h1, fun x hx => (h2 x).2 (hF0 _ x hx), ?_⟩
      have h3 : (filter (fun x => -L (s • aff c (p u)) (c 0) ≤
          (L (s • aff c (p u)) ∘ₗ ψ) x) (diagonal (by linarith : 1 < A) hN hd1 n)).card ≤
          X.card + (V.filter fun v => 0 ≤ s * br (aff c (p u)) (aff c (p v))).card := by
        unfold diagonal
        rw [filter_map, card_map]
        refine (card_le_card fun j hj => ?_).trans (card_union_le _ _)
        obtain ⟨hj, hj'⟩ := mem_filter.1 hj
        rw [mem_union]
        by_cases hjX : j ∈ X
        · exact Or.inl hjX
        · refine Or.inr (mem_filter.2 ⟨mem_sdiff.2 ⟨hj, hjX⟩, ?_⟩)
          have h4 := (h2 (p j)).1 hj'
          have h5 : br (s • aff c (p u)) (aff c (p j)) = s * br (aff c (p u)) (aff c (p j)) := by
            simp only [br, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rwa [h5] at h4
      have h3' : ((filter (fun x => -L (s • aff c (p u)) (c 0) ≤
          (L (s • aff c (p u)) ∘ₗ ψ) x) (diagonal (by linarith : 1 < A) hN hd1 n)).card : ℝ) ≤
          X.card + (V.filter fun v => 0 ≤ s * br (aff c (p u)) (aff c (p v))).card := by
        exact_mod_cast h3
      have hV : (V.card : ℝ) ≤ n := by exact_mod_cast (by omega)
      have e : (V.card : ℝ) / 2 * (1 - 1 / ((2 * d - 1 : ℕ) : ℝ)) =
          ((d : ℝ) - 1) / (2 * (d : ℝ) - 1) * V.card := by
        rw [hM]; exact half_block_bound _ _ (by linarith)
      rw [e] at hcard
      have h6 := mul_le_mul_of_nonneg_left hV hq
      linarith

/-! ## The constant -/

/-- Every admissible constant is at most the value of Theorem 1; no hypothesis is used. -/
theorem admissible_le (d : ℕ) (hd : 2 ≤ d) (c : ℝ) (hc : Admissible d c) :
    c ≤ 1 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2) := by
  obtain ⟨g, hg, h⟩ := hc
  set v := 1 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2) with hv
  have hle : ∀ᶠ n : ℕ in atTop, c ≤ v + ((d : ℝ) - 1) * (1 / (n : ℝ)) + g n / (n : ℝ) ^ 3 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨S, h1, h2, h3, -⟩ := exists_points d hd n
    obtain ⟨F, hF, h4⟩ := h n S h1 h2
    have h5 := h4.trans (h3 F hF)
    have e : ∀ v k x y : ℝ, 0 < x →
        v + k * (1 / x) + y / x ^ 3 = (v * x ^ 3 + k * x ^ 2 + y) / x ^ 3 := by
      intro v k x y hx
      field_simp
    rw [e _ _ _ _ hn', le_div_iff₀ (by positivity)]
    rw [hv]
    linarith
  have hlim : Tendsto (fun n : ℕ => v + ((d : ℝ) - 1) * (1 / (n : ℝ)) + g n / (n : ℝ) ^ 3) atTop
      (nhds (v + ((d : ℝ) - 1) * 0 + 0)) :=
    (tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)).add
      hg.tendsto_div_nhds_zero
  simpa using ge_of_tendsto hlim hle

/-- The upper bound for `c_{d,d-2}`, without any hypothesis. -/
theorem stabbingConstant_le (d : ℕ) (hd : 2 ≤ d) :
    stabbingConstant d ≤ 1 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2) := by
  refine Real.sSup_le (fun c hc => admissible_le d hd c hc) ?_
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : 1 / (2 * (d : ℝ) - 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by nlinarith)]
    nlinarith
  linarith

/-- **The sharp constant**, from the published lower bound: the value is the largest admissible
constant. -/
theorem isGreatest_admissible (hBMN : BukhMatousekNivaschLowerBound) (d : ℕ) (hd : 2 ≤ d) :
    IsGreatest {c | Admissible d c} (1 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2)) :=
  ⟨hBMN d hd, fun c hc => admissible_le d hd c hc⟩

/-- **The sharp constant**, from the published lower bound. -/
theorem stabbingConstant_eq (hBMN : BukhMatousekNivaschLowerBound) (d : ℕ) (hd : 2 ≤ d) :
    stabbingConstant d = 1 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2) :=
  (isGreatest_admissible hBMN d hd).csSup_eq

/-- There is a flat of dimension `d - 2`. -/
lemma exists_isFlat (d : ℕ) : ∃ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat (d - 2) F := by
  have h := finrank_span_eq_card ((Pi.basisFun ℝ (Fin d)).linearIndependent.comp
    (Fin.castLE (Nat.sub_le d 2)) (Fin.castLE_injective _))
  exact ⟨AffineSubspace.mk' 0 _, ⟨0, AffineSubspace.self_mem_mk' 0 _⟩, by
    rw [AffineSubspace.direction_mk', h, Fintype.card_fin]⟩

/-- The constant `0` is admissible. -/
lemma admissible_zero (d : ℕ) : Admissible d 0 := by
  obtain ⟨F, hF⟩ := exists_isFlat d
  exact ⟨fun _ => 0, Asymptotics.isLittleO_zero _ _, fun n S _ _ => ⟨F, hF, by simp⟩⟩

/-- The supremum in the definition of `c_{d,d-2}` is a genuine least upper bound. -/
theorem isLUB_stabbingConstant (d : ℕ) (hd : 2 ≤ d) :
    IsLUB {c | Admissible d c} (stabbingConstant d) :=
  isLUB_csSup ⟨0, admissible_zero d⟩ ⟨_, fun c hc => admissible_le d hd c hc⟩

/-- The sharp constant in one dimension `d` needs the lower bound only for this `d`. -/
theorem stabbingConstant_eq_of_admissible (d : ℕ) (hd : 2 ≤ d)
    (h : Admissible d (1 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2))) :
    stabbingConstant d = 1 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2) :=
  IsGreatest.csSup_eq ⟨h, fun c hc => admissible_le d hd c hc⟩

/-- Theorem 1.6 of Bukh, Matoušek and Nivasch as printed, for arbitrary finite sets and with an
error `O(n²)`, implies `BukhMatousekNivaschLowerBound`. -/
theorem lowerBound_of_quadratic_error
    (h : ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ S : Finset (Fin d → ℝ),
      ∃ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat (d - 2) F ∧
        1 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2) * (S.card : ℝ) ^ 3 - C * (S.card : ℝ) ^ 2 ≤
          stabbed S F) :
    BukhMatousekNivaschLowerBound := by
  intro d hd
  obtain ⟨C, hC⟩ := h d hd
  refine ⟨fun n => C * (n : ℝ) ^ 2, ?_, ?_⟩
  · refine Asymptotics.isLittleO_of_tendsto (fun n hn => ?_) ?_
    · have : (n : ℝ) = 0 := by simpa using hn
      simp [this]
    · have h0 : Tendsto (fun n : ℕ => C * (1 / (n : ℝ))) atTop (nhds (C * 0)) :=
        tendsto_one_div_atTop_nhds_zero_nat.const_mul C
      rw [mul_zero] at h0
      refine h0.congr fun n => ?_
      rcases eq_or_ne (n : ℝ) 0 with h | h
      · simp [h]
      · field_simp
  · rintro n S rfl -
    exact hC S

end StabbingTrianglesFlats
