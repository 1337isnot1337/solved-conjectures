import Conjectures.Erdos84CycleSets.Reps
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Pigeonhole

/-!
# The links stored at the nodes of the median decomposition

Sections 2.1 to 2.3 of `SQUARE-ROOT.md`. A node stores at most `O(q²)` links. At one depth there are
`O(q / √u)` nodes that store at least `u` links, and the sums over all nodes follow.
-/

set_option linter.style.header false

open Finset

namespace Erdos84CycleSets

/-! ### One node -/

/-- The properties of the rows of a family that bound the number of its descriptions: all lists of
bases of at least `b` entries are short, and the configuration `Dominated` is absent. -/
structure ShortRows (F : Finset (ℤ × ℤ)) (b K Q : ℕ) : Prop where
  list : ∀ z, ∀ A ⊆ colOf F z, b ≤ #A → #(farList F z A) ≤ Q
  free : ¬ Dominated F b K

lemma colOf_subset {F F' : Finset (ℤ × ℤ)} (h : F' ⊆ F) (z : ℤ) : colOf F' z ⊆ colOf F z :=
  image_subset_image (filter_subset_filter _ h)

lemma ShortRows.subset {F F' : Finset (ℤ × ℤ)} {b K Q : ℕ} (h : ShortRows F b K Q) (hF : F' ⊆ F) :
    ShortRows F' b K Q where
  list z A hA hb := (card_le_card (image_subset_image (filter_subset_filter _ hF))).trans
    (h.list z A (hA.trans (colOf_subset hF z)) hb)
  free := fun ⟨T, z₀, A, P, r, h1, h2, h3, h4, h5, h6⟩ =>
    h.free ⟨T, z₀, A, P, r, h1, h2, fun a ha => hF (h3 a ha), h4, h5.trans hF, h6⟩

/-- Every row is short. -/
lemma ShortRows.card_row {F : Finset (ℤ × ℤ)} {b K Q : ℕ} (h : ShortRows F b K Q) (hb : 2 ≤ b)
    (hbQ : b ≤ Q) (z : ℤ) : #(colOf F z) ≤ Q := by
  classical
  rcases lt_or_ge #(colOf F z) b with h1 | h1
  · omega
  refine le_trans (card_le_card fun u hu => ?_) (h.list z _ subset_rfl h1)
  refine mem_image.2 ⟨(z, u), mem_filter.2 ⟨mem_colOf.1 hu, ?_⟩, rfl⟩
  have h2 : (colOf F z).erase u ⊆ {a ∈ colOf F z | |z - (z, u).1| < |(z, u).2 - a|} := by
    intro a ha
    obtain ⟨h3, h4⟩ := mem_erase.1 ha
    refine mem_filter.2 ⟨h4, ?_⟩
    simpa [sub_eq_zero] using fun h => h3 h.symm
  have h3 := card_le_card h2
  rw [card_erase_of_mem hu] at h3
  omega

lemma ShortRows.card_le {F : Finset (ℤ × ℤ)} {b K Q R : ℕ} (h : ShortRows F b K Q) (hb : 2 ≤ b)
    (hbQ : b ≤ Q) (hR : #(F.image Prod.fst) ≤ R) : #F ≤ Q * R := by
  classical
  refine (card_le_mul_card_image (f := Prod.fst) F Q fun z _ => ?_).trans
    (Nat.mul_le_mul_left _ hR)
  refine le_trans (le_of_eq ?_) (h.card_row hb hbQ z)
  refine (card_image_of_injOn fun p hp q hq h => ?_).symm
  exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h

section

variable {F : Finset (ℤ × ℤ)} {Len : Finset (ℤ × ℤ) → Set ℤ} {K s : ℤ} {q L : ℕ}

/-- The links at one cut split into two families with few and short rows. In the second family the
two coordinates are exchanged. -/
lemma CertSystem.shortRows (h : CertSystem F Len K s q L) {b : ℕ} (hb : 2 ≤ b)
    (hbq : (b + 40 * q / b + 2) * L ^ 2 ≤ q) (hL : 1 ≤ L) :
    ∃ Fx Fy : Finset (ℤ × ℤ), Fx ⊆ F ∧ Fy.image Prod.swap ⊆ F ∧ F ⊆ Fx ∪ Fy.image Prod.swap ∧
      #(Fx.image Prod.fst) ≤ 32 * q ∧ #(Fy.image Prod.fst) ≤ 32 * q ∧
      ShortRows Fx b (4 * q / b + 1) (40 * q) ∧ ShortRows Fy b (4 * q / b + 1) (40 * q) := by
  classical
  obtain ⟨Fx, Fy, hFxF, hFyF, hcov, hrx, hry⟩ := h.split (by omega) hbq hL
  have hss : (Fy.image Prod.swap).image Prod.swap = Fy := by
    rw [image_image, Prod.swap_swap_eq, image_id]
  have hsw : ∀ p ∈ Fy.image Prod.swap, p.swap ∈ Fy := fun p hp => by
    rw [← hss]; exact mem_image_of_mem _ hp
  refine ⟨Fx, Fy.image Prod.swap, hFxF, by rwa [hss], by rwa [hss], hrx,
    by rw [image_image]; exact hry, ⟨fun z A hA hbA => ?_, fun hd => ?_⟩,
    ⟨fun z A hA hbA => ?_, fun hd => ?_⟩⟩
  · exact cert_list (e := id) h (fun p hp => hFxF hp)
      (fun p hp p' hp' => h.pair_snd p (hFxF hp) p' (hFxF hp')) (by omega) hbq z hA hbA
  · obtain ⟨X, hX, hXc, T, hT, hT2⟩ := dominated_x (h.subset hFxF) hd
    have := h.dominated_few hb hbq X (hX.trans hFxF) hXc T hT2
    omega
  · exact cert_list (e := Prod.swap) h (fun p hp => hFyF (hsw p hp))
      (fun p hp p' hp' hlt => h.pair_fst p.swap (hFyF (hsw p hp)) p'.swap (hFyF (hsw p' hp')) hlt)
      (by omega) hbq z hA hbA
  · obtain ⟨X, hX, hXc, T, hT, hT2⟩ := dominated_y (h.subset hFyF).forcing hd
    have := h.dominated_few hb hbq X (hX.trans hFyF) hXc T fun l hl => by
      obtain ⟨Y, h1, -, h3⟩ := hT2 l hl
      exact h.mono _ _ h1 h3
    have h4 : (b - 1) * (4 * q / b + 1) ≤ (b - 1) * (4 * q / b + 1 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end

/-- A base size for the certificate estimates. -/
lemma exists_base {q L : ℕ} (hL : 1 ≤ L) (hq : 2000 * L ^ 4 ≤ q) :
    ∃ b : ℕ, 2 ≤ b ∧ b ≤ Nat.sqrt q + 1 ∧ b ≤ q ∧ 4 * q / b ≤ 4 * (Nat.sqrt q + 1) ∧
      (b + 40 * q / b + 2) * L ^ 2 ≤ q := by
  have hL4 : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ hL
  set v := Nat.sqrt q with hv
  have h1 : v * v ≤ q := Nat.sqrt_le q
  have h2 : q < (v + 1) * (v + 1) := Nat.lt_succ_sqrt q
  have h3 : 44 * L ^ 2 ≤ v := by
    rw [hv, Nat.le_sqrt]
    calc 44 * L ^ 2 * (44 * L ^ 2) = 1936 * L ^ 4 := by ring
      _ ≤ q := by omega
  have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  have hdiv : ∀ k, k * q / (v + 1) ≤ k * (v + 1) := fun k => by
    refine Nat.div_le_of_le_mul ?_
    calc k * q ≤ k * ((v + 1) * (v + 1)) := Nat.mul_le_mul_left _ h2.le
      _ = _ := by ring
  refine ⟨v + 1, by omega, le_rfl, by nlinarith, hdiv 4, ?_⟩
  have h4 : v + 1 + 40 * q / (v + 1) + 2 ≤ 44 * v := by
    have := hdiv 40
    omega
  calc _ ≤ 44 * v * L ^ 2 := Nat.mul_le_mul_right _ h4
    _ = 44 * L ^ 2 * v := by ring
    _ ≤ v * v := Nat.mul_le_mul_right _ h3
    _ ≤ q := h1

/-! ### Many lengths at a node -/

section

variable {n q L : ℕ} {G : SimpleGraph (Fin n)} {c : ℕ → Fin n} {h s : ℕ} {w : ℕ × ℕ → Fin n}
  {F : Finset (ℕ × ℕ)} {lo hi j : ℕ}

/-- A node with `t²` stored links has `t` path lengths, each from at most two links. -/
lemma Links.exists_path_lengths (hL : Links G c h s w F) (hlo : 1 ≤ lo) (hhi : hi ≤ h)
    (hcut : ∀ p ∈ F, lo ≤ p.1 ∧ p.1 ≤ j ∧ j < p.2 ∧ p.2 ≤ hi) {t : ℕ} (ht : t ^ 2 ≤ #F) :
    ∃ T : Finset ℕ, t ≤ #T ∧ ∀ ℓ ∈ T, ∃ X ⊆ F, #X ≤ 4 ∧ ℓ ∈ pathLens c h s w lo hi X := by
  classical
  have hone : ∀ p, ∃ ℓ : ℕ, p ∈ F → ℓ ∈ pathLens c h s w lo hi {p} ∧
      (ℓ : ℤ) = hi - lo - (p.2 - p.1) + s := fun p => by
    by_cases hp : p ∈ F
    · obtain ⟨ℓ, h1, h2⟩ := hL.path_one hlo hhi hp (hcut p hp).1 (hcut p hp).2.2.2
      exact ⟨ℓ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose f hf using hone
  rcases le_or_gt t #(F.image f) with h1 | h1
  · refine ⟨_, h1, fun ℓ hℓ => ?_⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hℓ
    exact ⟨{p}, by simpa, by simp, (hf p hp).1⟩
  -- many links with the same difference
  obtain ⟨ℓ, -, h2⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := F)
    (t := F.image f) (f := f) (n := t) (fun p hp => mem_image_of_mem f hp) (by
      calc #(F.image f) * t < t * t := Nat.mul_lt_mul_of_pos_right h1 (by omega)
        _ = t ^ 2 := by ring
        _ ≤ #F := ht)
  set R := {p ∈ F | f p = ℓ} with hR
  obtain ⟨p₀, hp₀, hmin⟩ := exists_min_image R Prod.fst (card_pos.1 (by omega))
  obtain ⟨hp₀F, hp₀ℓ⟩ := mem_filter.1 hp₀
  have hdiff : ∀ p ∈ R, (p.2 : ℤ) - p.1 = p₀.2 - p₀.1 := fun p hp => by
    obtain ⟨h3, h4⟩ := mem_filter.1 hp
    have h5 := (hf p h3).2
    have h6 := (hf p₀ hp₀F).2
    rw [h4] at h5
    rw [hp₀ℓ] at h6
    omega
  have htwo : ∀ p, ∃ ℓ : ℕ, p ∈ R.erase p₀ → ℓ ∈ pathLens c h s w lo hi {p₀, p} ∧
      (ℓ : ℤ) = hi - lo - (p.1 + p.2 - (p₀.1 + p₀.2)) + 2 * s := fun p => by
    by_cases hp : p ∈ R.erase p₀
    · obtain ⟨h3, h4⟩ := mem_erase.1 hp
      have h5 := hdiff p h4
      have h6 := hmin p h4
      have h7 : p₀.1 ≠ p.1 := fun h => h3 (Prod.ext h.symm (by omega))
      have hpF := (mem_filter.1 h4).1
      have c1 := hcut p hpF
      have c2 := hcut p₀ hp₀F
      obtain ⟨ℓ, h1, h2⟩ := hL.path_cross hlo hhi hp₀F hpF c2.1 (by omega) c1.2.1 c2.2.2.1
        (by omega) c1.2.2.2
      exact ⟨ℓ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose g hg using htwo
  refine ⟨(R.erase p₀).image g, ?_, fun ℓ hℓ => ?_⟩
  · rw [card_image_of_injOn, card_erase_of_mem hp₀]
    · omega
    · intro p hp p' hp' he
      have h3 := (hg p hp).2
      have h4 := (hg p' hp').2
      have h5 := hdiff p (mem_of_mem_erase hp)
      have h6 := hdiff p' (mem_of_mem_erase hp')
      rw [he] at h3
      exact Prod.ext (by omega) (by omega)
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hℓ
    refine ⟨{p₀, p}, ?_, card_le_two.trans (by norm_num), (hg p hp).1⟩
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hp₀F, (mem_filter.1 (mem_of_mem_erase hp)).1⟩

/-- **One node** (`SQUARE-ROOT.md`, Section 2.1). At most `2560 q²` links cross one cut. -/
lemma Links.card_cut (hL : Links G c h s w F) (hcut : ∀ p ∈ F, p.1 ≤ j ∧ j < p.2) (hL1 : 1 ≤ L)
    (hq : 2000 * L ^ 4 ≤ q)
    (hC : ∀ X ⊆ F, #X * L ^ 2 ≤ q → ∀ T : Finset ℕ, (T : Set ℕ) ⊆ cycLens c h s w X → #T < q) :
    #F ≤ 2560 * q ^ 2 := by
  classical
  obtain ⟨b, hb, -, hbq, -, hbL⟩ := exists_base hL1 hq
  obtain ⟨Fx, Fy, -, -, h3, h4, h5, h6, h7⟩ := (hL.certSystem hcut hC).shortRows hb hbL hL1
  have h8 := h6.card_le hb (by omega) h4
  have h9 := h7.card_le hb (by omega) h5
  have h10 := (card_le_card h3).trans (card_union_le _ _)
  rw [card_image_of_injective _ coord_injective] at h10
  have h11 := card_image_le (s := Fy) (f := Prod.swap)
  have h12 : 40 * q * (32 * q) = 1280 * q ^ 2 := by ring
  omega

/-- **Large nodes at one depth** (`SQUARE-ROOT.md`, Section 2.2). If `u ≥ (6400 D ^ 2 + 1) ^ 2`, there
are at most `1100 q / √u` disjoint nodes that store at least `u` links. -/
lemma Links.card_large_nodes {D : ℕ} (hL : Links G c h s w F) (hD1 : 1 ≤ D)
    (hfew : ∀ X ⊆ F, #X * D ≤ q → ∀ T : Finset ℕ, (T : Set ℕ) ⊆ cycLens c h s w X → #T < q)
    {N : Finset (ℕ × ℕ × ℕ)} (hN1 : ∀ v ∈ N, 1 ≤ v.1 ∧ v.1 < v.2.2 ∧ v.2.2 ≤ h)
    (hN2 : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → v.2.2 < v'.1 ∨ v'.2.2 < v.1)
    (hN3 : ∀ v ∈ N, #(stored F v) ≤ 2560 * q ^ 2) (hq : 6400 * D ^ 2 ≤ q) {u : ℝ}
    (hu : ((6400 * D ^ 2 + 1 : ℕ) : ℝ) ^ 2 ≤ u) :
    (#{v ∈ N | u ≤ #(stored F v)} : ℝ) * √u ≤ 1100 * q := by
  classical
  have hu0 : 0 ≤ u := (by positivity : (0 : ℝ) ≤ _).trans hu
  set M := {v ∈ N | u ≤ #(stored F v)} with hM
  rcases M.eq_empty_or_nonempty with he | ⟨v₀, hv₀⟩
  · rw [he]; simp
  set t := ⌊√u⌋₊ with ht
  have ht1 : (t : ℝ) ≤ √u := Nat.floor_le (Real.sqrt_nonneg _)
  have ht2 : √u < t + 1 := Nat.lt_floor_add_one _
  have ht3 : 6400 * D ^ 2 + 1 ≤ t := Nat.le_floor (Real.le_sqrt_of_sq_le hu)
  have ht4 : (t : ℝ) ^ 2 ≤ u := by
    calc (t : ℝ) ^ 2 ≤ √u ^ 2 := by gcongr
      _ = u := Real.sq_sqrt hu0
  have hsq : ∀ v ∈ M, t ^ 2 ≤ #(stored F v) := fun v hv => by
    have := ht4.trans (mem_filter.1 hv).2
    exact_mod_cast this
  have ht51 : t ≤ 51 * q := by
    have h1 := (hsq v₀ hv₀).trans (hN3 v₀ (mem_filter.1 hv₀).1)
    by_contra! h2
    nlinarith
  have hlens : ∀ v ∈ M, t ≤ (nodeLens c h s w F v).ncard := by
    intro v hv
    have hv1 := hN1 v (mem_filter.1 hv).1
    obtain ⟨T, hT, hT2⟩ := (hL.subset (filter_subset _ _ : stored F v ⊆ F)).exists_path_lengths
      hv1.1 hv1.2.2 (j := v.2.1) (fun p hp => (mem_filter.1 hp).2) (hsq v hv)
    have h2 := Set.ncard_le_ncard (s := (T : Set ℕ)) (fun ℓ hℓ => hT2 ℓ hℓ) (nodeLens_finite v)
    rw [Set.ncard_coe_finset] at h2
    exact hT.trans h2
  have hmain := hL.card_nodes hfew (N := M) (fun v hv => hN1 v (mem_filter.1 hv).1)
    (fun v hv v' hv' => hN2 v (mem_filter.1 hv).1 v' (mem_filter.1 hv').1) (t := min t q) hD1
    (by omega) (min_le_right _ _) fun v hv => (min_le_left _ _).trans (hlens v hv)
  have h1 : t ≤ 51 * min t q := by omega
  have h2 : #M * (t + 1) ≤ 1100 * q := by
    have h3 : #M * (t + 1) ≤ 102 * (#M * min t q) := by
      calc #M * (t + 1) ≤ #M * (102 * min t q) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    omega
  calc (#M : ℝ) * √u ≤ #M * (t + 1) := by gcongr
    _ ≤ 1100 * q := by exact_mod_cast h2

end

/-! ### Dyadic sums -/

/-- If at most `K / √u` of some numbers in `[0, M]` are at least `u`, for all `u ≥ U`, then the sum of
the `κ`-th powers of those that are at least `U` is `O(K M ^ (κ - 1/2))`, where `κ > 1/2`. -/
lemma exists_dyadic_bound {κ : ℝ} (hκ : 1 / 2 < κ) (hκ1 : κ ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type} (N : Finset ι) (m : ι → ℕ) (K U M : ℝ), 0 ≤ K → 1 ≤ U → 0 ≤ M →
      (∀ v ∈ N, (m v : ℝ) ≤ M) → (∀ u : ℝ, U ≤ u → (#{v ∈ N | u ≤ m v} : ℝ) * √u ≤ K) →
      ∑ v ∈ N with U ≤ m v, (m v : ℝ) ^ κ ≤ A * K * M ^ (κ - 1 / 2) := by
  classical
  set δ := κ - 1 / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have h2δ : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ0
  have h2δ' : (2 : ℝ) ^ δ ≤ 2 := by
    calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one _
  have h2κ : (2 : ℝ) ^ κ ≤ 2 := by
    calc (2 : ℝ) ^ κ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ1
      _ = 2 := Real.rpow_one _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 / (2 ^ δ - 1) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; exact div_pos two_pos (by linarith)
  have hA2 : A + 2 = A * 2 ^ δ := by
    have : A * (2 ^ δ - 1) = 2 := by rw [hA]; exact div_mul_cancel₀ _ (by linarith)
    linarith
  refine ⟨2 * A, by linarith, fun N m K U M hK hU hM hmM hN => ?_⟩
  have key : ∀ J : ℕ, ∑ v ∈ N with U ≤ m v ∧ (m v : ℝ) < 2 ^ J * U, (m v : ℝ) ^ κ ≤
      A * K * (2 ^ J * U) ^ δ := by
    intro J
    induction J with
    | zero =>
      rw [filter_false_of_mem fun v _ h => by linarith [h.1, h.2, pow_zero (2 : ℝ)], sum_empty]
      positivity
    | succ J ih =>
      set u := 2 ^ J * U with hu
      have hu1 : U ≤ u := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
      have hu0 : 0 < u := by linarith
      have hstep : (2 : ℝ) ^ (J + 1) * U = 2 * u := by rw [hu, pow_succ]; ring
      rw [hstep]
      have h1 : ∑ v ∈ N with U ≤ m v ∧ (m v : ℝ) < 2 * u, (m v : ℝ) ^ κ ≤
          (∑ v ∈ N with U ≤ m v ∧ (m v : ℝ) < u, (m v : ℝ) ^ κ) +
            ∑ v ∈ N with u ≤ m v ∧ (m v : ℝ) < 2 * u, (m v : ℝ) ^ κ := by
        rw [← sum_union (disjoint_filter.2 fun v _ h1 h2 => by linarith [h1.2, h2.1])]
        refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => by positivity
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 hv
        rw [mem_union, mem_filter, mem_filter]
        rcases lt_or_ge (m v : ℝ) u with h4 | h4
        · exact .inl ⟨h1, h2, h4⟩
        · exact .inr ⟨h1, h4, h3⟩
      have h2 : ∑ v ∈ N with u ≤ m v ∧ (m v : ℝ) < 2 * u, (m v : ℝ) ^ κ ≤ 2 * (K * u ^ δ) := by
        calc _ ≤ ∑ v ∈ N with u ≤ m v ∧ (m v : ℝ) < 2 * u, (2 * u) ^ κ :=
              sum_le_sum fun v hv => Real.rpow_le_rpow (by positivity)
                (mem_filter.1 hv).2.2.le (by linarith)
          _ = #{v ∈ N | u ≤ m v ∧ (m v : ℝ) < 2 * u} * (2 * u) ^ κ := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ #{v ∈ N | u ≤ m v} * (2 * u) ^ κ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast card_le_card fun v hv => by
                rw [mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1⟩
          _ = 2 ^ κ * (#{v ∈ N | u ≤ m v} * √u * u ^ δ) := by
              rw [Real.mul_rpow (by norm_num) hu0.le, Real.sqrt_eq_rpow, mul_assoc,
                ← Real.rpow_add hu0, hδ, add_sub_cancel]
              ring
          _ ≤ 2 * (K * u ^ δ) := by
              have := hN u hu1
              gcongr
      calc _ ≤ A * K * u ^ δ + 2 * (K * u ^ δ) := h1.trans (add_le_add ih h2)
        _ = (A + 2) * K * u ^ δ := by ring
        _ = A * K * (2 * u) ^ δ := by rw [hA2, Real.mul_rpow (by norm_num) hu0.le]; ring
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (M / U) (show (1 : ℝ) < 2 by norm_num)
  classical
  have hex : ∃ J : ℕ, M / U < 2 ^ J := ⟨J, hJ⟩
  set J₀ := Nat.find hex with hJ₀
  have hJ1 : M < 2 ^ J₀ * U := (div_lt_iff₀ (by linarith)).1 (Nat.find_spec hex)
  have h1 := key J₀
  rw [show (N.filter fun v => U ≤ m v ∧ (m v : ℝ) < 2 ^ J₀ * U) = N.filter fun v => U ≤ m v from
    filter_congr fun v hv => ⟨fun h => h.1, fun h => ⟨h, (hmM v hv).trans_lt hJ1⟩⟩] at h1
  rcases Nat.eq_zero_or_pos J₀ with h0 | h0
  · rw [filter_false_of_mem fun v hv h => ?_, sum_empty]
    · positivity
    · rw [h0, pow_zero, one_mul] at hJ1
      linarith [hmM v hv]
  refine h1.trans ?_
  have h2 : 2 ^ J₀ * U ≤ 2 * M := by
    have h3 := not_lt.1 (Nat.find_min hex (show J₀ - 1 < J₀ by omega))
    rw [le_div_iff₀ (by linarith)] at h3
    calc 2 ^ J₀ * U = 2 * (2 ^ (J₀ - 1) * U) := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h0]
      _ ≤ 2 * M := by linarith
  calc A * K * (2 ^ J₀ * U) ^ δ ≤ A * K * (2 * M) ^ δ := by gcongr
    _ = A * K * (2 ^ δ * M ^ δ) := by rw [Real.mul_rpow (by norm_num) hM]
    _ ≤ A * K * (2 * M ^ δ) := by gcongr
    _ = _ := by ring

/-! ### All nodes -/

/-- The median decomposition of a family of links without certificates. The nodes at depth `i` are
`N i`, and the depths are below `d`. -/
structure NodeTree (F : Finset (ℕ × ℕ)) (N : ℕ → Finset (ℕ × ℕ × ℕ)) (h q d : ℕ) : Prop where
  cover : ∀ p ∈ F, ∃ i < d, ∃ v ∈ N i, p ∈ stored F v
  bounds : ∀ i, ∀ v ∈ N i, 1 ≤ v.1 ∧ v.1 < v.2.2 ∧ v.2.2 ≤ h ∧ v.2.1 ≤ h
  disj : ∀ i, ∀ v ∈ N i, ∀ v' ∈ N i, v ≠ v' → v.2.2 < v'.1 ∨ v'.2.2 < v.1
  card : ∀ i, #(N i) ≤ q
  node : ∀ i, ∀ v ∈ N i, #(stored F v) ≤ 2560 * q ^ 2
  depth : ∀ i, ∀ v ∈ N i, #(stored F v) * 2 ^ i < 2 ^ d

section

variable {n q L : ℕ} {G : SimpleGraph (Fin n)} {c : ℕ → Fin n} {h s : ℕ} {w : ℕ × ℕ → Fin n}
  {F : Finset (ℕ × ℕ)}

lemma NoCertificate.exists_nodeTree (hC : NoCertificate n q L (cycleLengths G))
    (hL : Links G c h s w F) (hL1 : 1 ≤ L) (hq : 2000 * L ^ 4 ≤ q) {d : ℕ} (hd : #F < 2 ^ d) :
    ∃ N, NodeTree F N h q d := by
  have hL4 : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ hL1
  obtain ⟨N, n1, n2, n3, n4⟩ := exists_nodes d F 1 h hd fun p hp =>
    ⟨hL.left p hp, by have := hL.gap p hp; omega, hL.right p hp⟩
  refine ⟨N, ⟨fun p hp => ?_, fun i v hv => ?_, n3, fun i => ?_, fun i v hv => ?_, fun i v hv => ?_⟩⟩
  · obtain ⟨i, hi, v, hv, h1⟩ := n1 p hp
    exact ⟨i, hi, v, hv, mem_filter.2 ⟨hp, h1⟩⟩
  · obtain ⟨h1, h2, p, hp, h3, h4⟩ := n2 i v hv
    have := hL.gap p hp
    have := (n4 i v hv).1
    exact ⟨h1, by omega, h2, by omega⟩
  · exact hC.card_depth (by omega) hL (fun v hv => (n2 i v hv).2.2) (n3 i)
  · have hsF : stored F v ⊆ F := filter_subset _ _
    exact (hL.subset hsF).card_cut (j := v.2.1)
      (fun p hp => ⟨(mem_filter.1 hp).2.2.1, (mem_filter.1 hp).2.2.2.1⟩) hL1 hq
      fun X hX hXc T hT => hC.links hL (hX.trans hsF) hXc hT
  · refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_card fun p hp => ?_)) (n4 i v hv).2
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨h1, h2.1, h2.2.2.2⟩

/-- The sum of the `κ`-th powers of the numbers of links stored at the large nodes is
`O(q (2 ^ d) ^ (κ - 1/2))`. -/
theorem exists_sum_bound {κ : ℝ} (hκ : 1 / 2 < κ) (hκ1 : κ ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n q D d h s : ℕ} {G : SimpleGraph (Fin n)} {c : ℕ → Fin n}
      {w : ℕ × ℕ → Fin n} {F : Finset (ℕ × ℕ)} {N : ℕ → Finset (ℕ × ℕ × ℕ)},
      NoDescribed n q D (cycleLengths G) → Links G c h s w F → NodeTree F N h q d → 1 ≤ D →
      6400 * D ^ 2 ≤ q → ∑ i ∈ range d, ∑ v ∈ N i with
        ((6400 * D ^ 2 + 1 : ℕ) : ℝ) ^ 2 ≤ #(stored F v), (#(stored F v) : ℝ) ^ κ ≤
          A * q * ((2 : ℝ) ^ d) ^ (κ - 1 / 2) := by
  obtain ⟨A, hA, hdy⟩ := exists_dyadic_bound hκ hκ1
  set δ := κ - 1 / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 / 2 : ℝ) ^ δ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by rw [hρ]; exact Real.rpow_lt_one (by norm_num) (by norm_num) hδ0
  refine ⟨A * 1100 / (1 - ρ), div_pos (by positivity) (by linarith), ?_⟩
  intro n q D d h s G c w F N hC hL hT hD1 hq
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : ∀ i ∈ range d, ∑ v ∈ N i with
      ((6400 * D ^ 2 + 1 : ℕ) : ℝ) ^ 2 ≤ #(stored F v), (#(stored F v) : ℝ) ^ κ ≤
        A * (1100 * q) * ((2 : ℝ) ^ d) ^ δ * ρ ^ i := by
    intro i _
    refine (hdy (N i) (fun v => #(stored F v)) (1100 * q) _ (2 ^ d / 2 ^ i) (by positivity) ?_
      (by positivity) (fun v hv => ?_) fun u hu => ?_).trans (le_of_eq ?_)
    · refine one_le_pow₀ ?_
      push_cast
      nlinarith [sq_nonneg (D : ℝ)]
    · rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (hT.depth i v hv).le
    · exact hL.card_large_nodes hD1 (fun X hX hXc T hT => hC.links hL hX hXc hT)
        (fun v hv => ⟨(hT.bounds i v hv).1, (hT.bounds i v hv).2.1, (hT.bounds i v hv).2.2.1⟩)
        (hT.disj i) (hT.node i) hq hu
    · have h3 : ((1 : ℝ) / 2 ^ i) ^ δ = ρ ^ i := by
        rw [hρ, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ δ) i, ← Real.rpow_mul (by norm_num),
          mul_comm δ, Real.rpow_mul (by norm_num), Real.rpow_natCast, one_div_pow]
      rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by positivity), h3]
      ring
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have h2 : ∑ i ∈ range d, ρ ^ i ≤ 1 / (1 - ρ) := by
    rw [one_div, ← tsum_geometric_of_lt_one hρ0.le hρ1]
    exact (summable_geometric_of_lt_one hρ0.le hρ1).sum_le_tsum _ fun i _ => by positivity
  calc _ ≤ A * (1100 * q) * ((2 : ℝ) ^ d) ^ δ * (1 / (1 - ρ)) := by gcongr
    _ = _ := by ring

/-- The number of links in terms of the large nodes. -/
lemma NodeTree.card_le {N : ℕ → Finset (ℕ × ℕ × ℕ)} {d : ℕ} (hT : NodeTree F N h q d) {U : ℝ}
    (hU : 0 ≤ U) : (#F : ℝ) ≤ d * q * U + ∑ i ∈ range d, ∑ v ∈ N i with U ≤ #(stored F v),
      (#(stored F v) : ℝ) := by
  classical
  have h1 : F ⊆ (range d).biUnion fun i => (N i).biUnion (stored F) := fun p hp => by
    obtain ⟨i, hi, v, hv, h1⟩ := hT.cover p hp
    exact mem_biUnion.2 ⟨i, mem_range.2 hi, mem_biUnion.2 ⟨v, hv, h1⟩⟩
  have h2 : (#F : ℝ) ≤ ∑ i ∈ range d, ∑ v ∈ N i, (#(stored F v) : ℝ) := by
    exact_mod_cast (card_le_card h1).trans (card_biUnion_le.trans
      (sum_le_sum fun i _ => card_biUnion_le))
  have h3 : ∀ i ∈ range d, ∑ v ∈ N i, (#(stored F v) : ℝ) ≤
      q * U + ∑ v ∈ N i with U ≤ #(stored F v), (#(stored F v) : ℝ) := by
    intro i _
    rw [← sum_filter_add_sum_filter_not (N i) fun v => U ≤ (#(stored F v) : ℝ), add_comm]
    refine add_le_add_left ?_ _
    calc _ ≤ ∑ v ∈ N i with ¬ U ≤ (#(stored F v) : ℝ), U :=
          sum_le_sum fun v hv => (not_le.1 (mem_filter.1 hv).2).le
      _ = #{v ∈ N i | ¬ U ≤ (#(stored F v) : ℝ)} * U := by rw [sum_const, nsmul_eq_mul]
      _ ≤ q * U := by
          gcongr
          exact_mod_cast (card_filter_le _ _).trans (hT.card i)
  refine h2.trans ((sum_le_sum h3).trans (le_of_eq ?_))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

/-- The number of links satisfies an inequality that forces it to be `O(q²)`. -/
theorem exists_links_bound : ∃ A : ℝ, 0 < A ∧ ∀ {n q L D h s : ℕ} {G : SimpleGraph (Fin n)}
    {c : ℕ → Fin n} {w : ℕ × ℕ → Fin n} {F : Finset (ℕ × ℕ)},
    NoCertificate n q L (cycleLengths G) → NoDescribed n q D (cycleLengths G) →
    Links G c h s w F → 1 ≤ L → 1 ≤ D → 2000 * L ^ 4 ≤ q → 6400 * D ^ 2 ≤ q →
      (#F : ℝ) ≤ (Nat.log 2 #F + 1 : ℕ) * q * ((6400 * D ^ 2 + 1 : ℕ) : ℝ) ^ 2 +
        A * q * √(#F : ℝ) := by
  obtain ⟨A, hA, hsum⟩ := exists_sum_bound (κ := 1) (by norm_num) le_rfl
  refine ⟨2 * A, by linarith, fun {n q L D h s G c w F} hC hD hL hL1 hD1 hq1 hq2 => ?_⟩
  rcases Nat.eq_zero_or_pos #F with h0 | h0
  · rw [h0]; simp; positivity
  obtain ⟨N, hN⟩ := hC.exists_nodeTree hL hL1 hq1 (Nat.lt_pow_succ_log_self (by norm_num) #F)
  have h1 := hsum hD hL hN hD1 hq2
  simp only [Real.rpow_one] at h1
  refine (hN.card_le (by positivity)).trans (add_le_add_right (h1.trans ?_) _)
  have h2 : (2 : ℝ) ^ (Nat.log 2 #F + 1) ≤ 4 * #F := by
    have h3 := Nat.pow_log_le_self 2 h0.ne'
    have h4 : (2 : ℝ) ^ Nat.log 2 #F ≤ #F := by exact_mod_cast h3
    have h5 : (0 : ℝ) ≤ #F := Nat.cast_nonneg _
    rw [pow_succ]; linarith
  calc _ ≤ A * q * (4 * (#F : ℝ)) ^ (1 - 1 / 2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    _ = A * q * (2 * √(#F : ℝ)) := by
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    _ = _ := by ring

end

end Erdos84CycleSets
