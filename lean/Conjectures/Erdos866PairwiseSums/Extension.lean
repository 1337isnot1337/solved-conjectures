import Conjectures.Erdos866PairwiseSums.Basic
import Conjectures.Erdos866PairwiseSums.Incidence

/-!
# Section 1: the extension by two summands and the general upper comparison

For `A ⊆ [1,2N]` avoiding `s+2` summands put `E = {e : 2e ∈ A}`, `M` = the odd numbers of
`[1,2N]` missing from `A`, `m = |M|`, `L = 8s(m+1)` and `E° = E ∩ [L+1, N-L]`.
`ecore_avoids` : `E°` has no `s` distinct summands with all pairwise sums in `2·E°`.
`eset_cubeFree` : `E` contains no `(s+1)`-cube.
`T_le_F_add` : `T_{s+2}(N) ≤ F_s(N) + O_s(1)` for `s ≥ 4`.
-/

namespace Erdos866PairwiseSums

open Finset

/-- `E = {e ∈ [1,N] : 2e ∈ A}`. -/
def Eset (N : ℕ) (A : Finset ℤ) : Finset ℤ := (Icc 1 (N : ℤ)).filter (fun e => 2 * e ∈ A)

/-- `M` = odd numbers of `[1,2N]` not in `A`. -/
def Mset (N : ℕ) (A : Finset ℤ) : Finset ℤ := (odds N).filter (fun z => z ∉ A)

/-- `L = 8 s (m+1)`. -/
def Lpar (s m : ℕ) : ℕ := 8 * s * (m + 1)

/-- `E° = E ∩ [L+1, N-L]`. -/
def Ecore (N s : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (Eset N A).filter (fun e => (Lpar s (Mset N A).card : ℤ) + 1 ≤ e ∧
    e ≤ N - (Lpar s (Mset N A).card : ℤ))

lemma mem_Eset {N : ℕ} {A : Finset ℤ} {e : ℤ} :
    e ∈ Eset N A ↔ 1 ≤ e ∧ e ≤ N ∧ 2 * e ∈ A := by
  unfold Eset; rw [mem_filter, mem_Icc]; tauto

lemma mem_Mset {N : ℕ} {A : Finset ℤ} {z : ℤ} :
    z ∈ Mset N A ↔ 1 ≤ z ∧ z ≤ 2 * N ∧ z % 2 = 1 ∧ z ∉ A := by
  unfold Mset; rw [mem_filter, mem_odds]; tauto

lemma mem_Ecore {N s : ℕ} {A : Finset ℤ} {e : ℤ} :
    e ∈ Ecore N s A ↔ e ∈ Eset N A ∧ (Lpar s (Mset N A).card : ℤ) + 1 ≤ e ∧
      e ≤ N - (Lpar s (Mset N A).card : ℤ) := by
  unfold Ecore; rw [mem_filter]

lemma Ecore_subset (N s : ℕ) (A : Finset ℤ) : Ecore N s A ⊆ Eset N A := filter_subset _ _

lemma Eset_subset (N : ℕ) (A : Finset ℤ) : Eset N A ⊆ Icc 1 (N : ℤ) := filter_subset _ _

/-- `|A| + m = N + |E|`. -/
lemma card_A_add_m {N : ℕ} {A : Finset ℤ} (hA : A ⊆ Icc 1 (2 * N)) :
    A.card + (Mset N A).card = N + (Eset N A).card := by
  classical
  have h1 := card_filter_add_card_filter_not (s := A) (fun z => z % 2 = 1)
  have hev : (A.filter (fun z => ¬ z % 2 = 1)) = (Eset N A).image (fun e => 2 * e) := by
    ext z
    simp only [mem_filter, mem_image, mem_Eset]
    constructor
    · rintro ⟨hz, hodd⟩
      have := mem_Icc.1 (hA hz)
      refine ⟨z / 2, ⟨by omega, by omega, ?_⟩, by omega⟩
      rwa [show 2 * (z / 2) = z by omega]
    · rintro ⟨e, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h3, by omega⟩
  have hevc : (A.filter (fun z => ¬ z % 2 = 1)).card = (Eset N A).card := by
    rw [hev, card_image_of_injective _ (by intro a b h; simp at h; omega)]
  have hU : A.filter (fun z => z % 2 = 1) ∪ Mset N A = odds N := by
    ext z
    simp only [mem_union, mem_filter, mem_Mset, mem_odds]
    constructor
    · rintro (⟨hz, h⟩ | ⟨h1, h2, h3, -⟩)
      · have := mem_Icc.1 (hA hz); exact ⟨by omega, by omega, h⟩
      · exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hz : z ∈ A
      · exact Or.inl ⟨hz, h3⟩
      · exact Or.inr ⟨h1, h2, h3, hz⟩
  have hdisj : Disjoint (A.filter (fun z => z % 2 = 1)) (Mset N A) := by
    rw [disjoint_left]
    intro z hz hz'
    exact (mem_Mset.1 hz').2.2.2 (mem_filter.1 hz).1
  have hodd : (A.filter (fun z => z % 2 = 1)).card + (Mset N A).card = N := by
    rw [← card_union_of_disjoint hdisj, hU, card_odds]
  omega

/-- **Extension by two summands** (Section 1): for `s ≥ 4`, `E°` has no `s` distinct summands
with all pairwise sums in `2·E°`. -/
lemma ecore_avoids {pos : Bool} {s N : ℕ} {A : Finset ℤ} (hs : 4 ≤ s)
    (hav : Avoids pos (s + 2) A) : Avoids pos s (dil (Ecore N s A)) := by
  classical
  rintro X ⟨hXc, hXd, hXs⟩
  set m := (Mset N A).card with hm
  set L : ℤ := (Lpar s m : ℤ) with hL
  have hLdef : L = 8 * s * (m + 1) := by rw [hL]; unfold Lpar; push_cast; ring
  have hcore : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∃ e : ℤ, x + y = 2 * e ∧ 2 * e ∈ A ∧ L + 1 ≤ e ∧ e ≤ N - L := by
    intro x hx y hy hxy
    obtain ⟨e, he, hxy'⟩ := mem_image.1 (hXs x hx y hy hxy)
    rw [mem_Ecore, mem_Eset] at he
    exact ⟨e, hxy'.symm, he.1.2.2, he.2.1, he.2.2⟩
  have hpar : ∀ x ∈ X, ∀ y ∈ X, x % 2 = y % 2 := by
    intro x hx y hy
    by_cases hxy : x = y
    · rw [hxy]
    · obtain ⟨e, he, -⟩ := hcore x hx y hy hxy
      omega
  have hne : X.Nonempty := card_pos.1 (by omega)
  set b1 := X.min' hne with hb1
  set bs := X.max' hne with hbs
  have hb1X : b1 ∈ X := min'_mem _ _
  have hbsX : bs ∈ X := max'_mem _ _
  have hne1 : (X.erase b1).Nonempty := card_pos.1 (by rw [card_erase_of_mem hb1X]; omega)
  have hnes : (X.erase bs).Nonempty := card_pos.1 (by rw [card_erase_of_mem hbsX]; omega)
  set b2 := (X.erase b1).min' hne1 with hb2
  set bt := (X.erase bs).max' hnes with hbt
  have hb2m : b2 ∈ X.erase b1 := min'_mem _ _
  have hbtm : bt ∈ X.erase bs := max'_mem _ _
  have hb2X : b2 ∈ X := mem_of_mem_erase hb2m
  have hbtX : bt ∈ X := mem_of_mem_erase hbtm
  have hb21 : b2 ≠ b1 := ne_of_mem_erase hb2m
  have hbts : bt ≠ bs := ne_of_mem_erase hbtm
  have hmin : ∀ x ∈ X, b1 ≤ x := fun x hx => min'_le _ _ hx
  have hmax : ∀ x ∈ X, x ≤ bs := fun x hx => le_max' _ _ hx
  have hmin2 : ∀ x ∈ X, x ≠ b1 → b2 ≤ x := fun x hx h => min'_le _ _ (mem_erase.2 ⟨h, hx⟩)
  have hmax2 : ∀ x ∈ X, x ≠ bs → x ≤ bt := fun x hx h => le_max' _ _ (mem_erase.2 ⟨h, hx⟩)
  have hsmall : ∀ T : Finset ℤ, X ⊆ T → T.card < 4 → False := by
    intro T hT hTc
    have := card_le_card hT
    omega
  have hb2s : b2 ≠ bs := by
    intro h
    apply hsmall {b1, bs}
    · intro x hx
      by_cases hx1 : x = b1
      · simp [hx1]
      · have := hmin2 x hx hx1; have := hmax x hx
        simp only [mem_insert, mem_singleton]; omega
    · exact (card_le_two).trans_lt (by norm_num)
  have hb2t : b2 ≤ bt := hmax2 b2 hb2X hb2s
  have hb2t' : b2 ≠ bt := by
    intro h
    apply hsmall {b1, bs, b2}
    · intro x hx
      by_cases hx1 : x = b1
      · simp [hx1]
      by_cases hxs : x = bs
      · simp [hxs]
      have := hmin2 x hx hx1; have := hmax2 x hx hxs
      simp only [mem_insert, mem_singleton]; omega
    · exact (card_le_three).trans_lt (by norm_num)
  have hb1s : b1 ≤ b2 := hmin b2 hb2X
  obtain ⟨d, hd, hdA, hdL, hdU⟩ := hcore b2 hb2X bt hbtX hb2t'
  obtain ⟨e1, he1, -, he1L, -⟩ := hcore b1 hb1X b2 hb2X (Ne.symm hb21)
  obtain ⟨e2, he2, -, -, he2U⟩ := hcore bt hbtX bs hbsX hbts
  have hrange : ∀ x ∈ X, 2 * L + 2 ≤ x + d ∧ x + d ≤ 2 * N - 2 * L := by
    intro x hx
    have := hmin x hx; have := hmax x hx
    constructor <;> omega
  -- choose the shift `u`
  set r : ℤ := (b1 + d + 1) % 2 with hr
  set L2 : ℕ := 4 * s * (m + 1) with hL2
  set U : Finset ℤ := (Icc 1 (L2 : ℤ)).image (fun t => 2 * t - r) with hU
  set Bad : Finset ℤ := X.biUnion (fun x => (Mset N A).image (fun z => z - x - d) ∪
    (Mset N A).image (fun z => x + d - z)) with hBad
  have hUc : U.card = L2 := by
    rw [hU, card_image_of_injective _ (by intro a b h; simp at h; omega)]
    simp
  have hBadc : Bad.card ≤ s * (2 * m) := by
    rw [hBad]
    refine (card_biUnion_le).trans ?_
    rw [← hXc, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x _
    refine (card_union_le _ _).trans ?_
    have := card_image_le (s := Mset N A) (f := fun z => z - x - d)
    have := card_image_le (s := Mset N A) (f := fun z => x + d - z)
    omega
  have hlt : Bad.card < U.card := by
    rw [hUc, hL2]
    have : s * (2 * m) < 4 * s * (m + 1) := by nlinarith
    omega
  obtain ⟨u, huU, huB⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨t, ht, rfl⟩ := mem_image.1 huU
  rw [mem_Icc] at ht
  have hL2' : (L2 : ℤ) * 2 = L := by rw [hLdef, hL2]; push_cast; ring
  set u := 2 * t - r with hu
  have hu1 : 1 ≤ u := by omega
  have huL : u ≤ L := by omega
  have hupar : (d + u) % 2 ≠ b1 % 2 := by omega
  have hupar' : (d - u) % 2 ≠ b1 % 2 := by omega
  have hnotM : ∀ x ∈ X, x + (d + u) ∉ Mset N A ∧ x + (d - u) ∉ Mset N A := by
    intro x hx
    constructor
    · intro hz
      apply huB
      rw [hBad, mem_biUnion]
      exact ⟨x, hx, mem_union_left _ (mem_image.2 ⟨_, hz, by ring⟩)⟩
    · intro hz
      apply huB
      rw [hBad, mem_biUnion]
      exact ⟨x, hx, mem_union_right _ (mem_image.2 ⟨_, hz, by ring⟩)⟩
  have hcross : ∀ x ∈ X, x + (d + u) ∈ A ∧ x + (d - u) ∈ A := by
    intro x hx
    have hxp := hpar x hx b1 hb1X
    obtain ⟨h1, h2⟩ := hrange x hx
    obtain ⟨n1, n2⟩ := hnotM x hx
    constructor
    · by_contra hc
      exact n1 (mem_Mset.2 ⟨by omega, by omega, by omega, hc⟩)
    · by_contra hc
      exact n2 (mem_Mset.2 ⟨by omega, by omega, by omega, hc⟩)
  have hdu1 : d + u ∉ X := fun h => hupar (hpar _ h b1 hb1X)
  have hdu2 : d - u ∉ insert (d + u) X := by
    rw [mem_insert, not_or]
    exact ⟨by omega, fun h => hupar' (hpar _ h b1 hb1X)⟩
  have hXA : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ∈ A := by
    intro x hx y hy hxy
    obtain ⟨e, he, heA, -⟩ := hcore x hx y hy hxy
    rw [he]; exact heA
  apply hav (insert (d - u) (insert (d + u) X))
  refine ⟨?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hdu2, card_insert_of_notMem hdu1, hXc]
  · intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · intro _; omega
    rcases mem_insert.1 hz with rfl | hz
    · intro _; omega
    · exact hXd z hz
  · intro a ha b hb hab
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
    · exact absurd rfl hab
    · rcases mem_insert.1 hb with rfl | hb
      · rw [show d - u + (d + u) = 2 * d by ring]; exact hdA
      · rw [add_comm]; exact (hcross b hb).2
    · rcases mem_insert.1 ha with rfl | ha
      · rw [show d + u + (d - u) = 2 * d by ring]; exact hdA
      · exact (hcross a ha).2
    · rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
      · exact absurd rfl hab
      · rw [add_comm]; exact (hcross b hb).1
      · exact (hcross a ha).1
      · exact hXA a ha b hb hab

/-- `E` contains no cube of dimension `j` when `A` avoids `j+1` summands. -/
lemma eset_cubeFree {pos : Bool} {j N : ℕ} {A : Finset ℤ} (hav : Avoids pos (j + 1) A) :
    CubeFree (Eset N A) ∅ j := by
  classical
  rintro c V hV ⟨hdir, hsub⟩
  have hc : c ∈ Eset N A := by simpa using hsub ∅ (empty_subset _)
  have hc1 := (mem_Eset.1 hc).1
  have hvE : ∀ v ∈ V, c + v ∈ Eset N A := by
    intro v hv
    simpa using hsub {v} (singleton_subset_iff.2 hv)
  have hvwE : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → c + v + w ∈ Eset N A := by
    intro v hv w hw hvw
    have hvw' : ({v, w} : Finset ℤ) ⊆ V := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := hsub {v, w} hvw'
    rw [sum_pair hvw] at this
    rwa [add_assoc]
  have hinj : Set.InjOn (fun v => c + 2 * v) V := by
    intro a _ b _ h; simp only at h; omega
  have hcnot : c ∉ V.image (fun v => c + 2 * v) := by
    intro h
    obtain ⟨v, hv, hv'⟩ := mem_image.1 h
    have := (hdir v hv).1
    omega
  apply hav (insert c (V.image (fun v => c + 2 * v)))
  refine ⟨?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hcnot, card_image_of_injOn hinj, hV]
  · intro z hz _
    rcases mem_insert.1 hz with rfl | hz
    · omega
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
      have := (hdir v hv).1
      omega
  · intro a ha b hb hab
    have key : ∀ v ∈ V, c + (c + 2 * v) ∈ A := by
      intro v hv
      have := (mem_Eset.1 (hvE v hv)).2.2
      rwa [show c + (c + 2 * v) = 2 * (c + v) by ring]
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
    · exact absurd rfl hab
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
      exact key v hv
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      rw [add_comm]; exact key v hv
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
      have hvw : v ≠ w := by intro h; exact hab (by rw [h])
      have := (mem_Eset.1 (hvwE v hv w hw hvw)).2.2
      rwa [show c + 2 * v + (c + 2 * w) = 2 * (c + v + w) by ring]

lemma cubeFree_mono {S S' P : Finset ℤ} {j : ℕ} (h : CubeFree S P j) (hS : S' ⊆ S) :
    CubeFree S' P j := by
  rintro c V hV ⟨hdir, hsub⟩
  exact h c V hV ⟨hdir, fun I hI => hS (hsub I hI)⟩

/-- A sublinear power is absorbed: `K x^α ≤ x + C` for `x ≥ 0`, `0 ≤ α < 1`. -/
lemma sublinear_absorb {α K : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → K * x ^ α ≤ x + C := by
  set x0 : ℝ := K ^ (1 / (1 - α)) with hx0
  have hx00 : 0 ≤ x0 := Real.rpow_nonneg hK _
  refine ⟨K * x0 ^ α, ?_⟩
  intro x hx
  have hβ : 0 < 1 - α := by linarith
  by_cases hcase : K ≤ x ^ (1 - α)
  · have : K * x ^ α ≤ x ^ (1 - α) * x ^ α :=
      mul_le_mul_of_nonneg_right hcase (Real.rpow_nonneg hx _)
    have h2 : x ^ (1 - α) * x ^ α = x := by
      rcases hx.lt_or_eq with hx' | hx'
      · rw [← Real.rpow_add hx']; simp
      · rw [← hx']; simp [Real.zero_rpow hβ.ne']
    have : 0 ≤ K * x0 ^ α := mul_nonneg hK (Real.rpow_nonneg hx00 _)
    linarith
  · push Not at hcase
    have hxx0 : x ≤ x0 := by
      have h1 : (x ^ (1 - α)) ^ (1 / (1 - α)) = x := by
        rw [← Real.rpow_mul hx]; field_simp; simp
      rw [← h1, hx0]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hx _) hcase.le (by positivity)
    have : K * x ^ α ≤ K * x0 ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxx0 hα0) hK
    linarith

/-- The discarded end pieces: `|E \ E°| ≪_s (m+1)^{1-2^{-s}}`. -/
lemma card_Eset_sdiff_core (s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (pos : Bool) (N : ℕ) (A : Finset ℤ),
    Avoids pos (s + 2) A →
    ((Eset N A \ Ecore N s A).card : ℝ) ≤ C * (((Mset N A).card : ℝ) + 1) ^ (1 - (1 / 2 : ℝ) ^ s) := by
  classical
  obtain ⟨C, hC, hb⟩ := interval_bound (s + 1) 0
  set α : ℝ := 1 - (1 / 2 : ℝ) ^ s with hα
  have hα' : 1 - 2 * (1 / 2 : ℝ) ^ (s + 1) = α := by rw [hα, pow_succ]; ring
  have hα0 : 0 ≤ α := by
    have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  refine ⟨2 * C * (8 * s : ℝ) ^ α, by positivity, ?_⟩
  intro pos N A hav
  set m := (Mset N A).card
  set L := Lpar s m with hL
  have hcf : CubeFree (Eset N A) ∅ (s + 1) := eset_cubeFree hav
  set S1 := (Eset N A).filter (fun e => e < (L : ℤ) + 1)
  set S2 := (Eset N A).filter (fun e => (N : ℤ) - L < e)
  have hsub : Eset N A \ Ecore N s A ⊆ S1 ∪ S2 := by
    intro e he
    rw [mem_sdiff, mem_Ecore] at he
    rw [mem_union, mem_filter, mem_filter]
    by_contra hc
    push Not at hc
    exact he.2 ⟨he.1, hc.1 he.1, hc.2 he.1⟩
  have h1 : (S1.card : ℝ) ≤ C * (L : ℝ) ^ α := by
    rw [← hα']
    apply hb S1 ∅ 1 L (by simp) (cubeFree_mono hcf (filter_subset _ _))
    intro e he
    rw [mem_filter, mem_Eset] at he
    rw [mem_Ico]; omega
  have h2 : (S2.card : ℝ) ≤ C * (L : ℝ) ^ α := by
    rw [← hα']
    apply hb S2 ∅ ((N : ℤ) - L + 1) L (by simp) (cubeFree_mono hcf (filter_subset _ _))
    intro e he
    rw [mem_filter, mem_Eset] at he
    rw [mem_Ico]; omega
  have hLr : (L : ℝ) ^ α = (8 * s : ℝ) ^ α * ((m : ℝ) + 1) ^ α := by
    rw [hL, Lpar, ← Real.mul_rpow (by positivity) (by positivity)]
    push_cast; ring_nf
  calc ((Eset N A \ Ecore N s A).card : ℝ) ≤ ((S1 ∪ S2).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ S1.card + S2.card := by exact_mod_cast card_union_le _ _
    _ ≤ C * (L : ℝ) ^ α + C * (L : ℝ) ^ α := add_le_add h1 h2
    _ = 2 * C * (8 * s : ℝ) ^ α * ((m : ℝ) + 1) ^ α := by rw [hLr]; ring

/-- **General upper comparison** (Section 1): for `s ≥ 4` there is `C` with
`|A| ≤ N + F_s(N) + C` for every `A ⊆ [1,2N]` avoiding `s+2` summands, under either
convention. -/
theorem card_le_F_add (s : ℕ) (hs : 4 ≤ s) : ∃ C : ℝ, ∀ (pos : Bool) (N : ℕ) (A : Finset ℤ),
    A ⊆ Icc 1 (2 * N) → Avoids pos (s + 2) A → (A.card : ℝ) ≤ N + F pos s N + C := by
  obtain ⟨C, hC, hb⟩ := card_Eset_sdiff_core s
  set α : ℝ := 1 - (1 / 2 : ℝ) ^ s with hα
  have hα0 : 0 ≤ α := by
    have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hα1 : α < 1 := by
    have : 0 < (1 / 2 : ℝ) ^ s := by positivity
    linarith
  obtain ⟨C', hC'⟩ := sublinear_absorb hα0 hα1 hC
  refine ⟨C' + 1, ?_⟩
  intro pos N A hA hav
  have hcard := card_A_add_m hA
  have hcore : (Ecore N s A).card ≤ F pos s N :=
    card_le_F ((Ecore_subset N s A).trans (Eset_subset N A)) (ecore_avoids hs hav)
  have hsd := hb pos N A hav
  have hsplit : (Eset N A).card = (Eset N A \ Ecore N s A).card + (Ecore N s A).card :=
    (card_sdiff_add_card_eq_card (Ecore_subset N s A)).symm
  have habs := hC' (((Mset N A).card : ℝ) + 1) (by positivity)
  have h1 : (A.card : ℝ) + (Mset N A).card = N + (Eset N A).card := by exact_mod_cast hcard
  have h2 : ((Eset N A).card : ℝ) = (Eset N A \ Ecore N s A).card + (Ecore N s A).card := by
    exact_mod_cast hsplit
  have h3 : ((Ecore N s A).card : ℝ) ≤ F pos s N := by exact_mod_cast hcore
  linarith

/-- **General comparison**, upper half: `T_{s+2}(N) ≤ F_s(N) + O_s(1)` for `s ≥ 4`. -/
theorem T_le_F_add (s : ℕ) (hs : 4 ≤ s) : ∃ C : ℝ, ∀ (pos : Bool) (N : ℕ),
    (T pos (s + 2) N : ℝ) ≤ F pos s N + C := by
  obtain ⟨C, hC⟩ := card_le_F_add s hs
  refine ⟨C + 1, fun pos N => ?_⟩
  obtain ⟨A, hA, hav, hc⟩ := exists_maxAvoid pos (by omega : 2 ≤ s + 2) N
  have := hC pos N A hA hav
  rw [hc] at this
  unfold T
  push_cast
  linarith

end Erdos866PairwiseSums
