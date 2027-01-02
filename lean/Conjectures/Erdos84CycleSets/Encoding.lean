import Conjectures.Erdos84CycleSets.CutLemma

/-!
# The encoding bound

The encoding bound of `SQUARE-ROOT.md`, Section 2. Without certificates a family of links on a rim
has `O(q²)` members, and there are `2 ^ O(q²)` such families.
-/

set_option linter.style.header false

open Finset Filter

namespace Erdos84CycleSets

/-- Estimates that hold for all large `n` and all `q ≥ n ^ 0.49`. -/
private lemma eventually_large (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (n : ℝ) ^ (0.49 : ℝ) ≤ q →
    C * (Nat.clog 2 n : ℝ) ^ 11 ≤ q := by
  filter_upwards [eventually_clog_pow_le_rpow C 11 (show (0 : ℝ) < 0.49 by norm_num)] with n hn q hq
  exact hn.trans hq

/-! ### The number of links -/

/-- **The encoding bound, first part** (`SQUARE-ROOT.md`, Section 2). Without certificates there are
at most `C q²` links. -/
theorem exists_size_bound : ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
    (n : ℝ) ^ (0.49 : ℝ) ≤ q → ∀ {G : SimpleGraph (Fin n)} {c : ℕ → Fin n} {h s : ℕ}
      {w : ℕ × ℕ → Fin n} {F : Finset (ℕ × ℕ)}, Links G c h s w F →
      NoCertificate n q (Nat.clog 2 n) (cycleLengths G) → #F ≤ C * q ^ 2 := by
  obtain ⟨A, hA, hlinks⟩ := exists_links_bound
  refine ⟨⌈(A + 1) ^ 2⌉₊, Nat.ceil_pos.2 (by positivity), ?_⟩
  filter_upwards [tendsto_clog.eventually_ge_atTop 1, eventually_large (10 ^ 9)] with n hL hbig
  intro q hq G c h s w F hF hC
  have hbig := hbig q hq
  set L := Nat.clog 2 n with hLdef
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : ∀ k : ℕ, (1 : ℝ) ≤ (L : ℝ) ^ k := fun k => one_le_pow₀ hL'
  have hL4 : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 11 := pow_le_pow_right₀ hL' (by norm_num)
  have hq1 : 2000 * L ^ 4 ≤ q := by
    have : 2000 * (L : ℝ) ^ 4 ≤ q := by linarith [hL1 11]
    exact_mod_cast this
  have hq2 : 6400 * (L ^ 2) ^ 2 ≤ q := by
    have : 6400 * ((L : ℝ) ^ 2) ^ 2 ≤ q := by
      rw [show ((L : ℝ) ^ 2) ^ 2 = (L : ℝ) ^ 4 by ring]; linarith [hL1 11]
    exact_mod_cast this
  have h1 := hlinks hC hC hF hL (Nat.one_le_pow _ _ hL) hq1 hq2
  have hnL : n ≤ 2 ^ L := le_two_pow_clog n
  have hcard : #F ≤ 2 ^ (2 * L) := by
    have h2 : F ⊆ Icc 1 n ×ˢ Icc 1 n := fun p hp => by
      have g1 := hF.left p hp
      have g2 := hF.right p hp
      have g3 := hF.gap p hp
      have g4 := hF.rim.le_card
      rw [mem_product, mem_Icc, mem_Icc]; omega
    have h3 := card_le_card h2
    rw [card_product, Nat.card_Icc] at h3
    calc #F ≤ n * n := h3
      _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hnL hnL
      _ = _ := by rw [← pow_add]; congr 1; ring
  have hlog : Nat.log 2 #F ≤ 2 * L :=
    (Nat.log_mono_right hcard).trans (Nat.log_pow (by norm_num) _).le
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h2 : ((Nat.log 2 #F + 1 : ℕ) : ℝ) * q * ((6400 * (L ^ 2) ^ 2 + 1 : ℕ) : ℝ) ^ 2 ≤
      (q : ℝ) ^ 2 := by
    have h3 : ((Nat.log 2 #F + 1 : ℕ) : ℝ) ≤ 3 * L := by
      have : ((Nat.log 2 #F : ℕ) : ℝ) ≤ 2 * L := by exact_mod_cast hlog
      push_cast; linarith
    have h4 : ((6400 * (L ^ 2) ^ 2 + 1 : ℕ) : ℝ) ≤ 6401 * (L : ℝ) ^ 4 := by
      push_cast; rw [show ((L : ℝ) ^ 2) ^ 2 = (L : ℝ) ^ 4 by ring]; linarith [hL1 4]
    calc _ ≤ 3 * (L : ℝ) * q * (6401 * (L : ℝ) ^ 4) ^ 2 := by gcongr
      _ = q * (3 * 6401 ^ 2 * (L : ℝ) ^ 9) := by ring
      _ ≤ q * q := by
          gcongr
          have : (L : ℝ) ^ 9 ≤ (L : ℝ) ^ 11 := pow_le_pow_right₀ hL' (by norm_num)
          linarith [hL1 11]
      _ = _ := by ring
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = √(#F : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ Real.sqrt_nonneg _
  have hx2 : x ^ 2 = #F := by rw [hx]; exact Real.sq_sqrt (Nat.cast_nonneg _)
  rw [← hx] at h1
  have h3 : x ≤ (A + 1) * q := by
    by_contra! h4
    have h5 : (q : ℝ) ≤ x := by nlinarith
    have h6 : 0 < x := by nlinarith
    nlinarith [mul_pos (sub_pos.2 h4) h6, mul_nonneg hq0 (sub_nonneg.2 h5)]
  have h4 : (#F : ℝ) ≤ ⌈(A + 1) ^ 2⌉₊ * (q : ℝ) ^ 2 := by
    calc (#F : ℝ) = x ^ 2 := hx2.symm
      _ ≤ ((A + 1) * q) ^ 2 := by gcongr
      _ = (A + 1) ^ 2 * (q : ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  exact_mod_cast h4

/-! ### The cost of one node -/

/-- Listing the links. -/
private lemma card_listed {n L m : ℕ} (hL : 2 ≤ L) (hn : n ≤ 2 ^ L)
    {𝒮 : Finset (Finset (ℕ × ℕ))} (h𝒮 : ∀ F ∈ 𝒮, (∀ p ∈ F, p.1 ≤ n ∧ p.2 ≤ n) ∧ #F ≤ m) :
    #𝒮 ≤ 2 ^ (4 * L * m) := by
  classical
  have h1 : 𝒮 ⊆ (range (n + 1) ×ˢ range (n + 1)).powerset.filter fun F => #F ≤ m := fun F hF => by
    refine mem_filter.2 ⟨mem_powerset.2 fun p hp => ?_, (h𝒮 F hF).2⟩
    have := (h𝒮 F hF).1 p hp
    rw [mem_product, mem_range, mem_range]; omega
  refine (card_le_card h1).trans ((card_small_subsets _ _).trans ?_)
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ m
  rw [card_product, card_range, show 4 * L = (L + L) + (L + L) by ring, pow_add, pow_add]
  have h2 : 4 ≤ 2 ^ L := (Nat.pow_le_pow_right (by norm_num) hL : 2 ^ 2 ≤ 2 ^ L)
  generalize 2 ^ L = N at hn h2
  calc (n + 1) * (n + 1) + 1 ≤ (2 * N) * (2 * N) + 1 := by gcongr <;> omega
    _ ≤ 16 * (N * N) := by nlinarith
    _ ≤ (N * N) * (N * N) := by gcongr; nlinarith

/-- The cost of recording the links stored at one node. -/
private lemma exists_node_cost : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q m : ℕ,
    (n : ℝ) ^ (0.49 : ℝ) ≤ q → q ≤ n → m ≤ 2560 * q ^ 2 →
    ∀ (c : ℕ → Fin n) (h s j : ℕ) (w : ℕ → Fin n), 3 ≤ h → Set.InjOn c (Set.Icc 1 h) →
      (s = 1 ∨ s = 2) → ∀ 𝒮 : Finset (Finset (ℕ × ℕ)),
        (∀ F ∈ 𝒮, LinkFamily c h s w F ∧ #F = m ∧ (∀ p ∈ F, p.1 ≤ j ∧ j < p.2) ∧
          ∀ X ⊆ F, #X * Nat.clog 2 n ^ 2 ≤ q → (forced c h s w X).ncard < q) →
        (#𝒮 : ℝ) ≤ 2 ^ (C * √(q : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, hC, hcut⟩ := cut_lemma
  refine ⟨300 * C + 4, by linarith, ?_⟩
  filter_upwards [hcut, tendsto_clog.eventually_ge_atTop 2, eventually_ge_atTop 1]
    with n hcut hL hn1
  intro q m hq1 hq2 hmq c h s j w hh hc hs 𝒮 h𝒮
  rcases 𝒮.eq_empty_or_nonempty with rfl | hne
  · rw [card_empty, Nat.cast_zero]; positivity
  have hnL : n ≤ 2 ^ Nat.clog 2 n := le_two_pow_clog n
  have hcut := hcut q m hq1 hq2
  set L := Nat.clog 2 n with hLdef
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hcard : (0 : ℝ) < #𝒮 := by exact_mod_cast card_pos.2 hne
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : 𝒮 ⊆ {∅} := fun F hF => mem_singleton.2 (card_eq_zero.1 (h𝒮 F hF).2.1)
    have h2 := card_le_card h1
    rw [card_singleton] at h2
    refine le_trans (by exact_mod_cast h2) (Real.one_le_rpow (by norm_num) (by positivity))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = √(q : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ Real.sqrt_pos.2 hq0
  have hy2 : y ^ 2 = q := by rw [hy]; exact Real.sq_sqrt hq0.le
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (m : ℝ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha4 : a ^ 4 = m := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
  have ha3 : (m : ℝ) ^ (3 / 4 : ℝ) = a ^ 3 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
  rw [← hy, ha3]
  have hlhs : 0 < y * a ^ 3 := by positivity
  rcases lt_or_ge (m : ℝ) ((q : ℝ) ^ 2 / (L : ℝ) ^ 8) with h1 | h1
  · -- few links
    have h2 : a ≤ y / (L : ℝ) ^ 2 := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      rw [ha4, div_pow, ← pow_mul]
      calc (m : ℝ) ≤ (q : ℝ) ^ 2 / (L : ℝ) ^ 8 := h1.le
        _ = _ := by rw [← hy2]; ring
    have h3 := card_listed (m := m) hL hnL (𝒮 := 𝒮) fun F hF => ⟨fun p hp => by
      have g2 := (h𝒮 F hF).1.right p hp
      have g3 := (h𝒮 F hF).1.gap p hp
      have g4 := ((h𝒮 F hF).1.links hh hc hs).rim.le_card
      omega, (h𝒮 F hF).2.1.le⟩
    calc (#𝒮 : ℝ) ≤ 2 ^ ((4 * L * m : ℕ) : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast h3
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          have h4 : a * (L : ℝ) ≤ y := by
            rw [le_div_iff₀ (by positivity)] at h2
            refine le_trans ?_ h2
            gcongr
            nlinarith
          have h5 : 4 * (L : ℝ) * m ≤ 4 * (y * a ^ 3) := by
            rw [← ha4]
            calc 4 * (L : ℝ) * a ^ 4 = 4 * ((a * L) * a ^ 3) := by ring
              _ ≤ _ := by gcongr
          nlinarith [mul_pos hC hlhs]
  · have h2 := hcut h1 c h s j w hh hc hs 𝒮 h𝒮
    rw [Real.logb_le_iff_le_rpow (by norm_num) hcard] at h2
    refine h2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have h3 : (m : ℝ) * (1 + max 0 (Real.logb 2 ((q : ℝ) ^ 2 / m))) ^ 2 ≤ 300 * (y * a ^ 3) := by
      rcases le_total ((q : ℝ) ^ 2) m with h4 | h4
      · rw [max_eq_left (Real.logb_nonpos (by norm_num) (by positivity) ((div_le_one hm0).2 h4))]
        have h5 : a ≤ 8 * y := by
          refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
          have h6 : (m : ℝ) ≤ 2560 * (q : ℝ) ^ 2 := by exact_mod_cast hmq
          rw [ha4, mul_pow, show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2]
          nlinarith [sq_nonneg (q : ℝ)]
        calc (m : ℝ) * (1 + 0) ^ 2 = a * a ^ 3 := by rw [← ha4]; ring
          _ ≤ 8 * y * a ^ 3 := by gcongr
          _ ≤ _ := by linarith
      · have h5 : (1 : ℝ) ≤ (q : ℝ) ^ 2 / m := (one_le_div hm0).2 h4
        rw [max_eq_right (Real.logb_nonneg (by norm_num) h5)]
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (q : ℝ) ^ 2 / m := ⟨_, rfl⟩
        rw [← ht] at h5 ⊢
        have h6 : t ^ (1 / 4 : ℝ) = y / a := by
          have : t = (y / a) ^ 4 := by rw [ht, div_pow, ha4, ← hy2]; ring
          rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have h7 : 1 + Real.logb 2 t ≤ 17 * t ^ (1 / 8 : ℝ) := by
          have g1 := Real.log_le_rpow_div (x := t) (ε := 1 / 8) (by linarith) (by norm_num)
          have g2 : 1 / 2 ≤ Real.log 2 := by
            have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
            norm_num at this ⊢; exact this
          have g3 : 1 ≤ t ^ (1 / 8 : ℝ) := Real.one_le_rpow h5 (by norm_num)
          have g4 : Real.logb 2 t ≤ 16 * t ^ (1 / 8 : ℝ) := by
            rw [Real.logb, div_le_iff₀ (by linarith)]
            have : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by linarith
            nlinarith
          linarith
        have h8 : (1 + Real.logb 2 t) ^ 2 ≤ 289 * (y / a) := by
          calc _ ≤ (17 * t ^ (1 / 8 : ℝ)) ^ 2 := by
                have := Real.logb_nonneg (b := 2) (by norm_num) h5
                gcongr
            _ = 289 * t ^ (1 / 4 : ℝ) := by
                rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / 8 : ℝ)), ← Real.rpow_mul (by linarith)]
                norm_num
            _ = _ := by rw [h6]
        calc _ ≤ (m : ℝ) * (289 * (y / a)) := by gcongr
          _ = 289 * (y * a ^ 3) := by rw [← ha4]; field_simp
          _ ≤ _ := by linarith
    nlinarith

/-! ### All nodes -/

/-- The nodes of a decomposition with the numbers of their stored links. -/
private def record (F : Finset (ℕ × ℕ)) (N : ℕ → Finset (ℕ × ℕ × ℕ)) (d : ℕ) :
    Finset ((ℕ × ℕ × ℕ) × ℕ) :=
  ((range d).sigma N).image fun x => (x.2, #(stored F x.2))

private lemma mem_record {F : Finset (ℕ × ℕ)} {N : ℕ → Finset (ℕ × ℕ × ℕ)} {d : ℕ}
    {z : (ℕ × ℕ × ℕ) × ℕ} : z ∈ record F N d ↔
      ∃ i < d, z.1 ∈ N i ∧ z.2 = #(stored F z.1) := by
  simp only [record, mem_image, mem_sigma, mem_range]
  constructor
  · rintro ⟨⟨i, v⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨i, h1, h2, rfl⟩
  · rintro ⟨i, h1, h2, h3⟩; exact ⟨⟨i, z.1⟩, ⟨h1, h2⟩, Prod.ext rfl h3.symm⟩

/-- The number of families with the same record is at most the product of the numbers of
possibilities at the nodes. -/
private lemma card_record_fiber {h q d : ℕ} (𝒮 : Finset (Finset (ℕ × ℕ)))
    (N : Finset (ℕ × ℕ) → ℕ → Finset (ℕ × ℕ × ℕ)) (hN : ∀ F ∈ 𝒮, NodeTree F (N F) h q d)
    (ζ : Finset ((ℕ × ℕ × ℕ) × ℕ)) :
    #{F ∈ 𝒮 | record F (N F) d = ζ} ≤
      ∏ z ∈ ζ, #(({F ∈ 𝒮 | record F (N F) d = ζ}).image fun F => stored F z.1) := by
  classical
  rw [← card_pi]
  refine card_le_card_of_injOn (fun F z _ => stored F z.1) (fun F hF => ?_) fun F hF F' hF' he => ?_
  · rw [mem_coe, Finset.mem_pi]
    exact fun z _ => mem_image_of_mem _ hF
  · have key : ∀ F₁ F₂, F₁ ∈ {F ∈ 𝒮 | record F (N F) d = ζ} →
        ((fun (z : (ℕ × ℕ × ℕ) × ℕ) (_ : z ∈ ζ) => stored F₁ z.1) = fun z _ => stored F₂ z.1) →
          F₁ ⊆ F₂ := by
      intro F₁ F₂ h1 h2 p hp
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      obtain ⟨i, hi, v, hv, h5⟩ := (hN F₁ h3).cover p hp
      have h6 : (v, #(stored F₁ v)) ∈ ζ := by
        rw [← h4]; exact mem_record.2 ⟨i, hi, hv, rfl⟩
      have h7 := congrFun (congrFun h2 (v, #(stored F₁ v))) h6
      simp only at h7
      rw [h7] at h5
      exact (mem_filter.1 h5).1
    exact subset_antisymm (key F F' hF he) (key F' F hF' he.symm)

/-- **The encoding bound** (`SQUARE-ROOT.md`, Section 2). There is an absolute constant `C` such that
the following holds for all sufficiently large `n` and all integers `q` with `n ^ 0.49 ≤ q ≤ n`,
where `L = ⌈log₂ n⌉`. Fix a rim, the length `s` of the links and the outside vertices. Consider the
sets `F` of links such that the cycle lengths of the union of the rim and `F` contain no certificate.
Every such set has at most `C q²` links, and there are at most `2 ^ (C q²)` such sets. -/
theorem encoding_bound : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (n : ℝ) ^ (0.49 : ℝ) ≤ q → q ≤ n →
    ∀ (c : ℕ → Fin n) (h s : ℕ) (w : ℕ → Fin n), 3 ≤ h → Set.InjOn c (Set.Icc 1 h) →
      (s = 1 ∨ s = 2) → ∃ 𝒮 : Finset (Finset (ℕ × ℕ)),
        (∀ F, LinkFamily c h s w F → NoCertificate n q (Nat.clog 2 n) (forced c h s w F) →
          F ∈ 𝒮) ∧ (∀ F ∈ 𝒮, #F ≤ C * q ^ 2) ∧ #𝒮 ≤ 2 ^ (C * q ^ 2) := by
  classical
  obtain ⟨C₀, hC₀, hsize⟩ := exists_size_bound
  obtain ⟨C₁, hC₁, hnode⟩ := exists_node_cost
  obtain ⟨A, hA, hsum⟩ := exists_sum_bound (κ := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨max C₀ ⌈2 * C₀ * C₁ * A + 2⌉₊, ?_⟩
  filter_upwards [hsize, hnode, tendsto_clog.eventually_ge_atTop 13,
    tendsto_clog.eventually_ge_atTop C₀, eventually_large (10 ^ 10)]
    with n hsize hnode hL hLC hbig
  intro q hq1 hq2 c h s w hh hc hs
  have hsize := fun {G c h s w F} => hsize q hq1 (G := G) (c := c) (h := h) (s := s) (w := w) (F := F)
  have hnode := fun m hm => hnode q m hq1 hq2 hm c h s
  have hbig := hbig q hq1
  have hnL : n ≤ 2 ^ Nat.clog 2 n := le_two_pow_clog n
  set L := Nat.clog 2 n with hLdef
  have hL' : (13 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : ∀ k : ℕ, (1 : ℝ) ≤ (L : ℝ) ^ k := fun k => one_le_pow₀ (by linarith)
  have hLk : ∀ k ≤ 11, (L : ℝ) ^ k ≤ (L : ℝ) ^ 11 := fun k hk => pow_le_pow_right₀ (by linarith) hk
  have hq0 : (0 : ℝ) < q := by linarith [hL1 11]
  have hqpos : 0 < q := by exact_mod_cast hq0
  have hqA : 2000 * L ^ 4 ≤ q := by
    have : 2000 * (L : ℝ) ^ 4 ≤ q := by linarith [hL1 11, hLk 4 (by norm_num)]
    exact_mod_cast this
  have hqB : 6400 * (L ^ 2) ^ 2 ≤ q := by
    have : 6400 * ((L : ℝ) ^ 2) ^ 2 ≤ q := by
      rw [show ((L : ℝ) ^ 2) ^ 2 = (L : ℝ) ^ 4 by ring]; linarith [hL1 11, hLk 4 (by norm_num)]
    exact_mod_cast this
  -- all families
  set 𝒮 := (range (n + 1) ×ˢ range (n + 1)).powerset.filter fun F => LinkFamily c h s w F ∧
    NoCertificate n q L (forced c h s w F) with h𝒮
  have hlk : ∀ F ∈ 𝒮, LinkFamily c h s w F ∧ NoCertificate n q L (forced c h s w F) :=
    fun F hF => (mem_filter.1 hF).2
  have hLn : ∀ F, LinkFamily c h s w F →
      Links (linkGraph c h s (fun p => w p.1) F) c h s (fun p => w p.1) F :=
    fun F hF => hF.links hh hc hs
  have hmem : ∀ F, LinkFamily c h s w F → NoCertificate n q L (forced c h s w F) → F ∈ 𝒮 := by
    intro F h1 h2
    refine mem_filter.2 ⟨mem_powerset.2 fun p hp => ?_, h1, h2⟩
    have g2 := h1.right p hp
    have g3 := h1.gap p hp
    have g4 := (hLn F h1).rim.le_card
    rw [mem_product, mem_range, mem_range]; omega
  have hFc : ∀ F ∈ 𝒮, #F ≤ C₀ * q ^ 2 := fun F hF => hsize (hLn F (hlk F hF).1) (hlk F hF).2
  refine ⟨𝒮, hmem, fun F hF => (hFc F hF).trans (Nat.mul_le_mul_right _ (le_max_left _ _)), ?_⟩
  -- the depth
  have hP : C₀ * q ^ 2 ≠ 0 := by positivity
  set d := Nat.log 2 (C₀ * q ^ 2) + 1 with hd
  have hd1 : C₀ * q ^ 2 < 2 ^ d := Nat.lt_pow_succ_log_self (by norm_num) _
  have hd2 : 2 ^ d ≤ 2 * (C₀ * q ^ 2) := by
    rw [hd, pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hP)
  have hdL : d ≤ 4 * L := by
    have h1 : C₀ * q ^ 2 ≤ 2 ^ (3 * L) := by
      calc C₀ * q ^ 2 ≤ 2 ^ L * (2 ^ L) ^ 2 :=
            Nat.mul_le_mul (hLC.trans Nat.lt_two_pow_self.le)
              (Nat.pow_le_pow_left (hq2.trans hnL) 2)
        _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have h2 := (Nat.log_mono_right (b := 2) h1).trans (Nat.log_pow (by norm_num) _).le
    omega
  have htree : ∀ F, ∃ N, F ∈ 𝒮 → NodeTree F N h q d := fun F => by
    by_cases hF : F ∈ 𝒮
    · obtain ⟨N, hN⟩ := NoCertificate.exists_nodeTree (hlk F hF).2 (hLn F (hlk F hF).1)
        (by omega) hqA ((hFc F hF).trans_lt hd1)
      exact ⟨N, fun _ => hN⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hF⟩
  choose N hN using htree
  -- the number of records
  set box : Finset ((ℕ × ℕ × ℕ) × ℕ) := (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)) ×ˢ
    range (2560 * q ^ 2 + 1) with hbox
  have hrec : ∀ F ∈ 𝒮, record F (N F) d ∈ box.powerset.filter fun ζ => #ζ ≤ d * q := by
    intro F hF
    have hT := hN F hF
    refine mem_filter.2 ⟨mem_powerset.2 fun z hz => ?_, ?_⟩
    · obtain ⟨i, hi, h1, h2⟩ := mem_record.1 hz
      have h3 := hT.bounds i _ h1
      have h4 := hT.node i _ h1
      have h5 := (hLn F (hlk F hF).1).rim.le_card
      simp only [hbox, mem_product, mem_range]
      omega
    · refine card_image_le.trans ?_
      rw [card_sigma]
      refine (sum_le_sum fun i _ => hT.card i).trans ?_
      rw [sum_const, card_range, smul_eq_mul]
  have hrecc : #(box.powerset.filter fun ζ => #ζ ≤ d * q) ≤ 2 ^ (28 * L ^ 2 * q) := by
    refine (card_small_subsets _ _).trans ?_
    have h1 : #box + 1 ≤ 2 ^ (7 * L) := by
      rw [hbox, card_product, card_product, card_product, card_range, card_range]
      have h2 : 2 ^ 13 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
      have h3 : n + 1 ≤ 2 ^ (L + 1) := by rw [pow_succ]; omega
      have h4 : 2560 * q ^ 2 + 1 ≤ 2 ^ (2 * L + 12) := by
        have : q ^ 2 ≤ 2 ^ (2 * L) := by
          rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (hq2.trans hnL) 2
        have h5 : 2 ^ (2 * L + 12) = 2 ^ (2 * L) * 4096 := by rw [pow_add]; norm_num
        have h6 : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
        omega
      calc _ ≤ 2 ^ (L + 1) * (2 ^ (L + 1) * 2 ^ (L + 1)) * 2 ^ (2 * L + 12) + 1 := by gcongr
        _ = 2 ^ (5 * L + 15) + 1 := by rw [← pow_add, ← pow_add, ← pow_add]; congr 2; ring
        _ ≤ 2 ^ (5 * L + 15) * 2 := by have := Nat.one_le_two_pow (n := 5 * L + 15); omega
        _ = 2 ^ (5 * L + 16) := (pow_succ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc _ ≤ (2 ^ (7 * L)) ^ (d * q) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (7 * L * (d * q)) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
          calc 7 * L * (d * q) ≤ 7 * L * (4 * L * q) := by gcongr
            _ = _ := by ring)
  -- the cost of a record
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = ((6400 * (L ^ 2) ^ 2 + 1 : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hU1 : U ≤ 10 ^ 8 * (L : ℝ) ^ 8 := by
    have h4 : ((6400 * (L ^ 2) ^ 2 + 1 : ℕ) : ℝ) ≤ 10 ^ 4 * (L : ℝ) ^ 4 := by
      push_cast; rw [show ((L : ℝ) ^ 2) ^ 2 = (L : ℝ) ^ 4 by ring]; linarith [hL1 4]
    calc U ≤ (10 ^ 4 * (L : ℝ) ^ 4) ^ 2 := by rw [hU]; gcongr
      _ = _ := by ring
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = √(q : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ Real.sqrt_pos.2 hq0
  have hy2 : y ^ 2 = q := by rw [hy]; exact Real.sq_sqrt hq0.le
  let β : ℕ → ℝ := fun m => if U ≤ m then C₁ * y * (m : ℝ) ^ (3 / 4 : ℝ) else 4 * L * U
  have hβ0 : ∀ m, 0 ≤ β m := fun m => by simp only [β]; split_ifs <;> positivity
  have hβ : ∀ F ∈ 𝒮, ∑ z ∈ record F (N F) d, β z.2 ≤ (2 * C₀ * C₁ * A + 1) * (q : ℝ) ^ 2 := by
    intro F hF
    have hT := hN F hF
    have h1 : ∑ z ∈ record F (N F) d, β z.2 ≤
        ∑ i ∈ range d, ∑ v ∈ N F i, β #(stored F v) := by
      rw [sum_sigma' (range d) (N F) fun _ v => β #(stored F v)]
      exact sum_image_le_of_nonneg fun x _ => hβ0 _
    have h2 : ∀ i ∈ range d, ∑ v ∈ N F i, β #(stored F v) ≤
        C₁ * y * (∑ v ∈ N F i with U ≤ #(stored F v), (#(stored F v) : ℝ) ^ (3 / 4 : ℝ)) +
          q * (4 * L * U) := by
      intro i _
      rw [← sum_filter_add_sum_filter_not (N F i) fun v => U ≤ (#(stored F v) : ℝ), mul_sum]
      refine add_le_add (sum_le_sum fun v hv => ?_) ?_
      · simp only [β]; rw [ite_eq_left (mem_filter.1 hv).2]
      · refine (sum_le_sum fun v hv => (?_ : _ ≤ 4 * L * U)).trans ?_
        · simp only [β]; rw [ite_eq_right (mem_filter.1 hv).2]
        · rw [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (card_filter_le _ _).trans (hT.card i)
    have h3 := hsum (hlk F hF).2 (hLn F (hlk F hF).1) hT (Nat.one_le_pow _ _ (by omega)) hqB
    rw [← hU] at h3
    have h4 : ((2 : ℝ) ^ d) ^ (3 / 4 - 1 / 2 : ℝ) ≤ 2 * C₀ * y := by
      have hC₀' : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
      calc ((2 : ℝ) ^ d) ^ (3 / 4 - 1 / 2 : ℝ) ≤ ((2 * C₀ * y) ^ 4) ^ (3 / 4 - 1 / 2 : ℝ) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            have h5 : (2 : ℝ) ^ d ≤ 2 * (C₀ * (q : ℝ) ^ 2) := by exact_mod_cast hd2
            refine h5.trans ?_
            calc 2 * (C₀ * (q : ℝ) ^ 2) = (2 * C₀) * (q : ℝ) ^ 2 := by ring
              _ ≤ (2 * C₀ : ℝ) ^ 4 * (q : ℝ) ^ 2 := by
                  gcongr
                  exact le_self_pow₀ (by linarith) (by norm_num)
              _ = _ := by rw [← hy2]; ring
        _ = 2 * C₀ * y := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h5 : (d : ℝ) * (q * (4 * L * U)) ≤ (q : ℝ) ^ 2 := by
      have h6 : (d : ℝ) ≤ 4 * L := by exact_mod_cast hdL
      calc _ ≤ 4 * (L : ℝ) * (q * (4 * L * (10 ^ 8 * (L : ℝ) ^ 8))) := by gcongr
        _ = q * (16 * 10 ^ 8 * (L : ℝ) ^ 10) := by ring
        _ ≤ q * q := by gcongr; linarith [hLk 10 (by norm_num), hL1 11]
        _ = _ := by ring
    refine h1.trans ((sum_le_sum h2).trans ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have h6 : C₁ * y * (A * q * ((2 : ℝ) ^ d) ^ (3 / 4 - 1 / 2 : ℝ)) ≤
        2 * C₀ * C₁ * A * (q : ℝ) ^ 2 := by
      calc _ ≤ C₁ * y * (A * q * (2 * C₀ * y)) := by gcongr
        _ = 2 * C₀ * C₁ * A * q * y ^ 2 := by ring
        _ = _ := by rw [hy2]; ring
    have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C₁ * y by positivity)
    linarith
  -- the families with one record
  have hfiber : ∀ ζ ∈ box.powerset.filter fun ζ => #ζ ≤ d * q,
      #{F ∈ 𝒮 | record F (N F) d = ζ} ≤ ⌊(2 : ℝ) ^ ((2 * C₀ * C₁ * A + 1) * (q : ℝ) ^ 2)⌋₊ := by
    intro ζ _
    refine Nat.le_floor ?_
    rcases ({F ∈ 𝒮 | record F (N F) d = ζ}).eq_empty_or_nonempty with h0 | ⟨F₀, hF₀⟩
    · rw [h0, card_empty, Nat.cast_zero]; positivity
    obtain ⟨hF₁, rfl⟩ := mem_filter.1 hF₀
    have h1 := card_record_fiber 𝒮 N hN (record F₀ (N F₀) d)
    calc _ ≤ ∏ z ∈ record F₀ (N F₀) d, (#(({F ∈ 𝒮 | record F (N F) d = record F₀ (N F₀) d}).image
          fun F => stored F z.1) : ℝ) := by exact_mod_cast h1
      _ ≤ ∏ z ∈ record F₀ (N F₀) d, (2 : ℝ) ^ β z.2 := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun z hz => ?_
          have hX : ∀ X ∈ ({F ∈ 𝒮 | record F (N F) d = record F₀ (N F₀) d}).image
              fun F => stored F z.1, LinkFamily c h s w X ∧ #X = z.2 ∧
                (∀ p ∈ X, p.1 ≤ z.1.2.1 ∧ z.1.2.1 < p.2) ∧
                ∀ Y ⊆ X, #Y * L ^ 2 ≤ q → (forced c h s w Y).ncard < q := by
            intro X hX
            obtain ⟨F, hF, rfl⟩ := mem_image.1 hX
            obtain ⟨hF, hFr⟩ := mem_filter.1 hF
            rw [← hFr] at hz
            obtain ⟨i, hi, -, h3⟩ := mem_record.1 hz
            have hsF : stored F z.1 ⊆ F := filter_subset _ _
            refine ⟨(hlk F hF).1.subset hsF, h3.symm,
              fun p hp => ⟨(mem_filter.1 hp).2.2.1, (mem_filter.1 hp).2.2.2.1⟩,
              fun Y hY hYc => ?_⟩
            have hfin : (forced c h s w Y).Finite := cycleLengths_finite _
            rw [Set.ncard_eq_toFinset_card _ hfin]
            exact NoCertificate.links (hlk F hF).2 (hLn F (hlk F hF).1) (hY.trans hsF) hYc
              (by rw [Set.Finite.coe_toFinset])
          simp only [β]
          split_ifs with hm
          · obtain ⟨i, hi, h2, h3⟩ := mem_record.1 hz
            have h4 := (hN F₀ hF₁).node i _ h2
            rw [hy]
            exact hnode z.2 (by omega) z.1.2.1 w hh hc hs _ hX
          · have h2 := card_listed (m := z.2) (by omega) hnL fun X hXm => ⟨fun p hp => by
              have g2 := (hX X hXm).1.right p hp
              have g3 := (hX X hXm).1.gap p hp
              have g4 := (hLn X (hX X hXm).1).rim.le_card
              omega, (hX X hXm).2.1.le⟩
            calc _ ≤ (2 : ℝ) ^ ((4 * L * z.2 : ℕ) : ℝ) := by
                  rw [Real.rpow_natCast]; exact_mod_cast h2
              _ ≤ _ := by
                  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                  push_cast
                  gcongr
                  exact (not_le.1 hm).le
      _ = 2 ^ ∑ z ∈ record F₀ (N F₀) d, β z.2 := (Real.rpow_sum_of_pos (by norm_num) _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (hβ F₀ hF₁)
  have hfin := card_le_mul_card_image_of_maps_to hrec _ hfiber
  have h1 : (#𝒮 : ℝ) ≤ 2 ^ ((2 * C₀ * C₁ * A + 1) * (q : ℝ) ^ 2) *
      2 ^ ((28 * L ^ 2 * q : ℕ) : ℝ) := by
    calc (#𝒮 : ℝ) ≤ ⌊(2 : ℝ) ^ ((2 * C₀ * C₁ * A + 1) * (q : ℝ) ^ 2)⌋₊ *
          #(box.powerset.filter fun ζ => #ζ ≤ d * q) := by exact_mod_cast hfin
      _ ≤ _ := by
          gcongr
          · exact Nat.floor_le (by positivity)
          · rw [Real.rpow_natCast]; exact_mod_cast hrecc
  rw [← Real.rpow_add (by norm_num)] at h1
  have h2 : (#𝒮 : ℝ) ≤ 2 ^ ((max C₀ ⌈2 * C₀ * C₁ * A + 2⌉₊ * q ^ 2 : ℕ) : ℝ) := by
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have h3 : 28 * (L : ℝ) ^ 2 * q ≤ (q : ℝ) ^ 2 := by
      rw [sq (q : ℝ)]; gcongr; linarith [hLk 2 (by norm_num), hL1 11]
    have h4 : 2 * C₀ * C₁ * A + 2 ≤ ((max C₀ ⌈2 * C₀ * C₁ * A + 2⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (q : ℝ))
    rw [Nat.cast_mul (max _ _), Nat.cast_pow]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    push_cast at h3 h5 ⊢
    linarith
  rw [Real.rpow_natCast] at h2
  exact_mod_cast h2

end Erdos84CycleSets
