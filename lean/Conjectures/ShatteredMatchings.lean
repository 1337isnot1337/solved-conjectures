import Conjectures.ShatteredMatchings.SliceAsymptotic
import Conjectures.ShatteredMatchings.Separable

/-!
# Shattered matchings in maximal intersecting families

An `r`-system is a set of pairwise disjoint `r`-element sets, its blocks. A family of sets shatters
a system if every choice of one element from each block is the trace of a member on the union of the
blocks. This file states the main results of the folder `results/shattered-matchings`.

* `kstar_bounds` (Theorem 1): for `r ≥ 2` the largest size `kstar r n` of an `r`-system that every
  maximal intersecting family of subsets of an `n`-element set must shatter is at least
  `⌊n / (2 r - 1)⌋` and at most `n / (2 r - 1) + C n (log n / n) ^ β` with
  `β = (r - 1) / (2 (2 r - 1))`, where `C` depends only on `r`. The case `r = 2` answers Problem 15
  of Frankl and Pach asymptotically (`kstar_two_isBigO`).
* `kSlice_bounds` and `kSlice_eventually_le` (Corollary 6): bounds for maximal intersecting families
  of `n / 2`-element sets.
* `kSlice_eventually_le_improved` (Theorem 7): the better upper bound with the constant `c_r`, and
  `kSlice_two_bounds` for `r = 2`. `div_four_le_kSlice_two` is the lower bound `n / 4` without
  rounding for even `n ≥ 4`.
* `sepNum_formula` (Theorem 11): the number of sets that forces a `t`-separable family.
* `repNum_formula` (Proposition 12, Füredi and Quinn): the number of sets that forces `t`
  disjointly representable members.

The random columns of the written proof have values in `[0, 1]`. Here they have finitely many
values and ties are broken by the order of the ground set, so all probabilities are finite averages.
-/

namespace ShatteredMatchings

open Finset Filter Asymptotics

/-- **Theorem 1.** For every `r ≥ 2` there is a constant `C` such that for all `n ≥ 2` the
guaranteed size `kstar r n` lies between `⌊n / (2 r - 1)⌋` and
`n / (2 r - 1) + C n (log n / n) ^ ((r - 1) / (2 (2 r - 1)))`. -/
theorem kstar_bounds {r : ℕ} (hr : 2 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    n / (2 * r - 1) ≤ kstar r n ∧
    (kstar r n : ℝ) ≤ n / (2 * r - 1) +
      C * n * (Real.log n / n) ^ (((r : ℝ) - 1) / (2 * (2 * r - 1))) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨C, hC, h⟩ := exists_uniform_const (f := kstar r) (d := 2 * r - 1) (β := errExp r)
    (by linarith) (fun _ => True) (fun n hn _ => kstar_le (by omega) hn) (by norm_num)
    ((eventually_kstar_le hr).mono fun n h _ => h)
  exact ⟨C, hC, fun n hn => ⟨div_le_kstar (by omega) (by omega), h n hn trivial⟩⟩

lemma tendsto_error {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ => (Real.log n / n) ^ errExp r) atTop (nhds 0) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hβ : 0 < errExp r := div_pos (by linarith) (by linarith)
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).rpow_const (p := errExp r) (Or.inr hβ.le)
  rwa [Real.zero_rpow hβ.ne'] at h2

lemma sub_one_le_div (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d - 1 ≤ (n / d : ℕ) := by
  have h : (n : ℝ) < (n / d : ℕ) * d + d := by exact_mod_cast Nat.lt_div_mul_add (a := n) hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_le_iff_le_add, div_le_iff₀ hd']
  linarith

/-- The guaranteed size is `(1 / (2 r - 1) + o(1)) n`. -/
theorem tendsto_kstar_div {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ => (kstar r n : ℝ) / n) atTop (nhds (1 / (2 * r - 1))) := by
  have hlow : Tendsto (fun n : ℕ => (1 / (2 * r - 1) - 1 / n : ℝ)) atTop
      (nhds (1 / (2 * r - 1))) := by
    simpa using (tendsto_const_nhds (x := (1 / (2 * r - 1) : ℝ))).sub
      tendsto_one_div_atTop_nhds_zero_nat
  have hup : Tendsto (fun n : ℕ => (1 / (2 * r - 1) + 1800 * (Real.log n / n) ^ errExp r : ℝ))
      atTop (nhds (1 / (2 * r - 1))) := by
    simpa using (tendsto_const_nhds (x := (1 / (2 * r - 1) : ℝ))).add
      ((tendsto_error hr).const_mul 1800)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := sub_one_le_div n (2 * r - 1) (by omega)
    have h2 : ((n / (2 * r - 1) : ℕ) : ℝ) ≤ kstar r n :=
      Nat.cast_le.2 (div_le_kstar (by omega) hn)
    have h3 : ((2 * r - 1 : ℕ) : ℝ) = 2 * r - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h3] at h1
    rw [le_div_iff₀ hn']
    calc (1 / (2 * r - 1) - 1 / n : ℝ) * n = n / (2 * r - 1) - 1 := by field_simp
      _ ≤ _ := h1.trans h2
  · filter_upwards [eventually_kstar_le hr, eventually_ge_atTop 1] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    refine h.trans (le_of_eq (by ring))

/-- The case `r = 2` of Theorem 1: `k*(n) = n / 3 + O(n ^ (5/6) (log n) ^ (1/6))`. -/
theorem kstar_two_isBigO : (fun n : ℕ => (kstar 2 n : ℝ) - n / 3) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ (5 / 6 : ℝ) * (Real.log n) ^ (1 / 6 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1800 ?_
  filter_upwards [eventually_kstar_le (r := 2) le_rfl, eventually_params,
    eventually_ge_atTop 1] with n h ⟨hL, _⟩ hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hg : 1 ≤ (n : ℝ) ^ (5 / 6 : ℝ) * (Real.log n) ^ (1 / 6 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn1 (by norm_num))
      (Real.one_le_rpow hL (by norm_num))
  have he : (n : ℝ) * (Real.log n / n) ^ errExp 2 =
      (n : ℝ) ^ (5 / 6 : ℝ) * (Real.log n) ^ (1 / 6 : ℝ) := by
    have h1 : errExp 2 = 1 / 6 := by norm_num [errExp]
    rw [h1, Real.div_rpow (by linarith) hn0.le]
    have h2 : (n : ℝ) = (n : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    have h3 : (0 : ℝ) < (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn0 _
    calc (n : ℝ) * (Real.log n ^ (1 / 6 : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ))
        = ((n : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) *
          (Real.log n ^ (1 / 6 : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ)) := by rw [← h2]
      _ = _ := by field_simp
  have h1 := sub_one_le_div n 3 (by norm_num)
  have h2 : ((n / 3 : ℕ) : ℝ) ≤ kstar 2 n := Nat.cast_le.2 (div_le_kstar (r := 2) (by omega) hn)
  push_cast at h1 h
  rw [mul_assoc (1800 : ℝ), he, show (2 * 2 - 1 : ℝ) = 3 by norm_num] at h
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith), abs_le]
  constructor <;> linarith

/-- **Corollary 6** with the error term of Theorem 1: for every `r ≥ 2` there is a constant `C`
such that for all even `n ≥ 2` the guaranteed size `kSlice r n` for families of `n / 2`-element
sets lies between `⌊n / (2 r)⌋` and `n / (2 r - 1) + C n (log n / n) ^ ((r - 1) / (2 (2 r - 1)))`. -/
theorem kSlice_bounds {r : ℕ} (hr : 2 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → Even n →
    n / (2 * r) ≤ kSlice r n ∧
    (kSlice r n : ℝ) ≤ n / (2 * r - 1) +
      C * n * (Real.log n / n) ^ (((r : ℝ) - 1) / (2 * (2 * r - 1))) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨C, hC, h⟩ := exists_uniform_const (f := kSlice r) (d := 2 * r - 1) (β := errExp r)
    (by linarith) Even (fun n hn he => kSlice_le (by omega) hn he) (by norm_num)
    (eventually_kSlice_le hr)
  exact ⟨C, hC, fun n hn he => ⟨div_le_kSlice (by omega) he, h n hn he⟩⟩

/-- The upper bound of **Corollary 6** in the form `(1 / (2 r - 1) + o(1)) n`. -/
theorem kSlice_eventually_le {r : ℕ} (hr : 2 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Even n → (kSlice r n : ℝ) ≤ (1 / (2 * r - 1) + η) * n := by
  filter_upwards [eventually_kSlice_le hr,
    (tendsto_error hr).eventually (eventually_le_nhds (show (0 : ℝ) < η / 1800 by positivity))]
    with n h hη' he
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (h he).trans ?_
  calc (n : ℝ) / (2 * r - 1) + 1800 * n * (Real.log n / n) ^ errExp r
      ≤ n / (2 * r - 1) + 1800 * n * (η / 1800) := by gcongr
    _ = _ := by ring

/-- **Theorem 7.** Let `r ≥ 2` and `c_r = ∫₀¹ max (t ^ (r - 1), 1 - t ^ (r - 1)) dt`, which equals
`1 / r + (1 - 1 / r) 2 ^ (-1 / (r - 1))`. Then `kSlice r n ≤ (1 / (r (1 + c_r)) + o(1)) n` for even
`n`. -/
theorem kSlice_eventually_le_improved {r : ℕ} (hr : 2 ≤ r) :
    cSlice r = 1 / r + (1 - 1 / r) * (2 : ℝ) ^ (-(1 / ((r : ℝ) - 1))) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, Even n →
      (kSlice r n : ℝ) ≤ (1 / (r * (1 + cSlice r)) + η) * n :=
  ⟨cSlice_eq hr, fun _ hη => eventually_kSlice_le_cSlice hr hη⟩

/-- The case `r = 2` of Theorem 7, with the lower bound `⌊n / 4⌋`. -/
theorem kSlice_two_bounds : (∀ n : ℕ, Even n → n / 4 ≤ kSlice 2 n) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, Even n → (kSlice 2 n : ℝ) ≤ (2 / 7 + η) * n := by
  refine ⟨fun n he => div_le_kSlice (r := 2) (by norm_num) he, fun η hη => ?_⟩
  have h := eventually_kSlice_le_cSlice (r := 2) le_rfl hη
  rw [cSlice_two] at h
  have h7 : 1 / (((2 : ℕ) : ℝ) * (1 + 3 / 4)) = 2 / 7 := by norm_num
  rwa [h7] at h

/-- The integer part in the lower bound `⌊n / 4⌋` cannot be omitted for `n = 2`. -/
theorem kSlice_two_two : kSlice 2 2 = 0 := by
  have huniv : ∀ M : Finset (Finset (Fin 2)), IsSystem 2 M → #M = 1 → M = {univ} := by
    intro M hM h1
    obtain ⟨A, rfl⟩ := card_eq_one.1 h1
    rw [(card_eq_iff_eq_univ A).1 (by simpa using hM.1 A (mem_singleton_self A))]
  have h := kSlice_lt (r := 2) (n := 2) (k := 1) (by norm_num) one_pos
    (not_guarantee_slice_of_crossing (α := Fin 2) (h := 2 / 2) (by simp) (fun _ => {0})
      (fun M hM h1 => by
        rw [huniv M hM h1]
        exact ⟨by simp [verts], by simp⟩)
      fun M M' hM h1 hM' h1' => Or.inr (by simp))
  omega

/-- **Theorem 11.** For `2 ≤ t ≤ n` the least number of subsets of an `n`-element set that forces
a `t`-separable family is `1 + ∏_{i=0}^{t-2} (⌊(n + i) / (t - 1)⌋ + 1)`. -/
theorem sepNum_formula {n t : ℕ} (ht : 2 ≤ t) (_ : t ≤ n) :
    sepNum n t = 1 + ∏ i ∈ range (t - 1), ((n + i) / (t - 1) + 1) :=
  sepNum_eq ht

/-- **Proposition 12** (Füredi and Quinn). For `2 ≤ t ≤ n` the least number of subsets of an
`n`-element set that forces `t` disjointly representable members is
`1 + ∑_{i=0}^{t-1} (n choose i)`. -/
theorem repNum_formula {n t : ℕ} (ht : 2 ≤ t) (_ : t ≤ n) :
    repNum n t = 1 + ∑ i ∈ range t, n.choose i :=
  repNum_eq (by omega)

/-! ## The lower bound of Frankl and Pach without rounding -/

section FranklPachExact

variable {α : Type*} [DecidableEq α]

/-- A set with `2 * (k + 1)` elements is the union of the blocks of a matching of size `k + 1` that
contains a given pair. -/
lemma exists_matching_with_pair {k : ℕ} {V : Finset α} (hV : #V = 2 * (k + 1)) {x y : α}
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) :
    ∃ M, IsSystem 2 M ∧ #M = k + 1 ∧ verts M = V ∧ {x, y} ∈ M := by
  have hsub : ({x, y} : Finset α) ⊆ V := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hx
    · rwa [mem_singleton.1 hz]
  have hp : #({x, y} : Finset α) = 2 := card_pair hxy
  obtain ⟨M, hM, hk, hMV⟩ := exists_isSystem (r := 2) (by norm_num) k (V \ {x, y})
    (by rw [card_sdiff_of_subset hsub]; omega)
  have hd : ∀ B ∈ M, Disjoint ({x, y} : Finset α) B := fun B hB =>
    disjoint_right.2 fun z hz => (Finset.mem_sdiff.1 (hMV (subset_verts hB hz))).2
  have hn : ({x, y} : Finset α) ∉ M := fun h => by
    have := card_eq_zero.2 (disjoint_self.1 (hd _ h))
    omega
  have hsys : IsSystem 2 (insert {x, y} M) := by
    refine ⟨fun B hB => ?_, ?_⟩
    · rcases mem_insert.1 hB with rfl | hB
      · exact hp
      · exact hM.1 B hB
    · rw [coe_insert]
      exact hM.2.insert fun B hB _ => hd B hB
  have hc : #(insert {x, y} M) = k + 1 := by rw [card_insert_of_notMem hn, hk]
  refine ⟨_, hsys, hc, eq_of_subset_of_card_le (fun z hz => ?_) ?_, mem_insert_self _ _⟩
  · obtain ⟨B, hB, hz⟩ := mem_verts.1 hz
    rcases mem_insert.1 hB with rfl | hB
    · exact hsub hz
    · exact (Finset.mem_sdiff.1 (hMV (mem_verts.2 ⟨B, hB, hz⟩))).1
  · rw [hsys.card_verts, hc, hV]

/-- On `4 * m + 2` points with `m ≥ 1` every maximal intersecting family of sets of half the size
shatters a matching of size `m + 1`. -/
theorem guarantee_slice_two_succ [Fintype α] {m : ℕ} (hm : 1 ≤ m)
    (hα : Fintype.card α = 2 * (2 * m + 1)) :
    Guarantee (α := α) (IsMaxIntersectingSlice (2 * m + 1)) 2 (m + 1) := by
  intro F hF
  by_contra hcon
  push Not at hcon
  -- every matching has a transversal `T` all of whose extensions are members
  have key : ∀ M, IsSystem 2 M → #M = m + 1 → ∃ T, IsTransversal M T ∧ #T = m + 1 ∧
      ∀ D : Finset α, #D = 2 * m + 1 → D ∩ verts M = T → D ∈ F := by
    intro M hM hk
    have h1 := hcon M hM hk
    simp only [Shatters, not_forall] at h1
    obtain ⟨S, hS, hno⟩ := h1
    push Not at hno
    have hT : IsTransversal M (verts M \ S) := by
      refine ⟨sdiff_subset, fun A hA => ?_⟩
      have h2 : (verts M \ S) ∩ A = A \ (S ∩ A) := by
        ext x
        have := @subset_verts _ _ M A hA x
        simp only [mem_inter, Finset.mem_sdiff]
        tauto
      rw [h2, card_sdiff_of_subset inter_subset_right, hM.1 A hA, hS.2 A hA]
    refine ⟨_, hT, by rw [hT.card hM, hk], fun D hD hDV => ?_⟩
    by_contra hDF
    refine hno _ (hF.compl_mem (by omega) hα hD hDF) ?_
    ext x
    have h3 := congrArg (x ∈ ·) hDV
    have h4 := @hS.1 x
    simp only [mem_inter, Finset.mem_sdiff, eq_iff_iff] at h3
    simp only [mem_inter, mem_compl]
    tauto
  choose! T hTt hTc hTF using key
  -- two matchings whose vertex sets cover the ground set and share two elements
  have cross : ∀ M M', IsSystem 2 M → #M = m + 1 → IsSystem 2 M' → #M' = m + 1 → ∀ a b, a ≠ b →
      verts M' = (verts M)ᶜ ∪ {a, b} → a ∈ T M → b ∉ T M → b ∈ verts M → a ∉ T M' →
      b ∈ T M' → False := by
    intro M M' hM hk hM' hk' a b hab hV ha hb hbV ha' hb'
    have haV : a ∈ verts M := (hTt M hM hk).1 ha
    have hTV := (hTt M hM hk).1
    have hTV' := (hTt M' hM' hk').1
    have hVc : #(verts M) = 2 * (m + 1) := by rw [hM.card_verts, hk]
    have hmem' : ∀ x, x ∈ verts M' ↔ x ∉ verts M ∨ x = a ∨ x = b := by
      intro x
      simp only [hV, mem_union, mem_compl, mem_insert, mem_singleton]
    set D : Finset α := T M ∪ ((verts M)ᶜ \ T M') with hD
    have hinter : (verts M)ᶜ ∩ T M' = (T M').erase b := by
      ext x
      have h1 := hmem' x
      have h2 := @hTV' x
      simp only [mem_inter, mem_compl, mem_erase]
      constructor
      · exact fun h => ⟨fun e => h.1 (e ▸ hbV), h.2⟩
      · rintro ⟨h3, h4⟩
        refine ⟨?_, h4⟩
        rcases h1.1 (h2 h4) with h | rfl | h
        · exact h
        · exact absurd h4 ha'
        · exact absurd h h3
    have hDc : #D = 2 * m + 1 := by
      have h1 := card_sdiff_add_card_inter (verts M)ᶜ (T M')
      rw [hinter, card_erase_of_mem hb', hTc M' hM' hk', card_compl, hα, hVc] at h1
      rw [hD, card_union_of_disjoint (disjoint_left.2 fun x hx hx' =>
        mem_compl.1 (Finset.mem_sdiff.1 hx').1 (hTV hx)), hTc M hM hk]
      omega
    have h1 : D ∈ F := hTF M hM hk D hDc (by
      ext x
      have := @hTV x
      simp only [hD, mem_inter, mem_union, Finset.mem_sdiff, mem_compl]
      tauto)
    have h2 : Dᶜ ∈ F := hTF M' hM' hk' _ (by rw [card_compl, hDc]; omega) (by
      ext x
      have h3 := @hTV x
      have h4 := hmem' x
      have h5 := @hTV' x
      simp only [hD, mem_inter, mem_union, Finset.mem_sdiff, mem_compl]
      by_cases hxa : x = a
      · subst hxa; tauto
      by_cases hxb : x = b
      · subst hxb; tauto
      tauto)
    exact hF.1.1 h1 h2 disjoint_compl_right
  -- the transversal depends only on the vertex set
  have hsame : ∀ M M', IsSystem 2 M → #M = m + 1 → IsSystem 2 M' → #M' = m + 1 →
      verts M = verts M' → T M ⊆ T M' := by
    intro M M' hM hk hM' hk' hVV a ha
    by_contra ha'
    obtain ⟨b, hb', hb⟩ : ∃ b ∈ T M', b ∉ T M := by
      by_contra h
      push Not at h
      have := eq_of_subset_of_card_le h (by rw [hTc M hM hk, hTc M' hM' hk'])
      exact ha' (this ▸ ha)
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have haV : a ∈ verts M := (hTt M hM hk).1 ha
    have hbV : b ∈ verts M := hVV ▸ (hTt M' hM' hk').1 hb'
    have hc : #((verts M)ᶜ ∪ {a, b}) = 2 * (m + 1) := by
      rw [card_union_of_disjoint, card_compl, hα, hM.card_verts, hk, card_pair hab]
      · omega
      · refine disjoint_right.2 fun x hx hx' => mem_compl.1 hx' ?_
        rcases mem_insert.1 hx with rfl | hx
        · exact haV
        · rwa [mem_singleton.1 hx]
    obtain ⟨N, hN, hNk, hNV, hNab⟩ := exists_matching_with_pair hc (x := a) (y := b)
      (by simp) (by simp) hab
    have h1 := (hTt N hN hNk).2 _ hNab
    by_cases haN : a ∈ T N
    · have hbN : b ∉ T N := fun hbN => by
        have h2 : T N ∩ {a, b} = {a, b} := inter_eq_right.2 (by
          intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · exact haN
          · rwa [mem_singleton.1 hx])
        rw [h2, card_pair hab] at h1
        omega
      exact cross M' N hM' hk' hN hNk b a hab.symm (by rw [hNV, hVV, pair_comm]) hb' ha'
        (hVV ▸ haV) hbN haN
    · have hbN : b ∈ T N := by
        by_contra hbN
        have h2 : T N ∩ {a, b} = ∅ := by
          ext x
          simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and, not_or]
          exact fun hx => ⟨fun e => haN (e ▸ hx), fun e => hbN (e ▸ hx)⟩
        rw [h2] at h1
        simp at h1
      exact cross M N hM hk hN hNk a b hab hNV ha hb hbV haN hbN
  -- a matching with a pair inside the common transversal
  obtain ⟨M, hM, hk, _⟩ := exists_isSystem (r := 2) (by norm_num) (m + 1) (univ : Finset α)
    (by rw [card_univ]; omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #(T M) by rw [hTc M hM hk]; omega)
  have hTV := (hTt M hM hk).1
  obtain ⟨N, hN, hNk, hNV, hNxy⟩ := exists_matching_with_pair (k := m)
    (by rw [hM.card_verts, hk]) (hTV hx) (hTV hy) hxy
  have hsub := hsame M N hM hk hN hNk hNV.symm
  have h1 := (hTt N hN hNk).2 _ hNxy
  have h2 : T N ∩ {x, y} = {x, y} := inter_eq_right.2 (by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hsub hx
    · rw [mem_singleton.1 hz]; exact hsub hy)
  rw [h2, card_pair hxy] at h1
  omega

end FranklPachExact

/-- The lower bound `n / 4 ≤ k_2(n)` of Frankl and Pach without rounding, for every even `n ≥ 4`.
By `kSlice_two_two` it fails for `n = 2`. -/
theorem div_four_le_kSlice_two {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    (n : ℝ) / 4 ≤ kSlice 2 n := by
  have h : n ≤ 4 * kSlice 2 n := by
    have h1 := div_le_kSlice (r := 2) (by norm_num) he
    obtain ⟨h, rfl⟩ := he
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' h
    · omega
    · have hg := guarantee_slice_two_succ (α := Fin (2 * m + 1 + (2 * m + 1))) (m := m) (by omega)
        (by rw [Fintype.card_fin]; ring)
      have h2 := (isGreatest_kSlice (r := 2) (n := 2 * m + 1 + (2 * m + 1)) (by norm_num) (by omega)
        ⟨_, rfl⟩).2 (show Guarantee _ 2 (m + 1) by
          rwa [show (2 * m + 1 + (2 * m + 1)) / 2 = 2 * m + 1 by omega])
      omega
  have h' : (n : ℝ) ≤ 4 * kSlice 2 n := by exact_mod_cast h
  linarith

end ShatteredMatchings
