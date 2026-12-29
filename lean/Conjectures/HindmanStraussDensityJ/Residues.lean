import Conjectures.HindmanStraussDensityJ.Shifts

/-!
# A translate that avoids negative residues

For `j ≥ 16` the set `U j` contains the positive multiples `n` of `2 ^ j` whose residues modulo
`2 ^ k` are at most `2 ^ k - j k` for each `k ≥ j`. These sets have positive density and belong to
one idempotent ultrafilter all of whose members have positive density. The set `U 16 - 1` contains,
for each `m ≥ 2`, no integer congruent to `-m` modulo some power of two.
-/

open Finset Filter Matrix
open scoped Classical

namespace HindmanStraussDensityJ

open EssentialCrMatrixPreimages (Regular Essential IsJSet)
open EssentialCrMatrixPreimages.Scalar (toInt)

attribute [local instance] Ultrafilter.add

/-- The multiples of `2 ^ j` whose residues modulo higher powers of two stay away from the top. -/
def U (j : ℕ) : Set ℕ+ := {n | 2 ^ j ∣ (n : ℕ) ∧ ∀ k, j ≤ k → (n : ℕ) % 2 ^ k + j * k ≤ 2 ^ k}

theorem mul_le_two_pow {j : ℕ} (hj : 16 ≤ j) : ∀ k, j ≤ k → 2 * (j * k) ≤ 2 ^ k := by
  have h1 : 4 * (j * (4 * j)) ≤ 4 * 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih => rw [pow_succ]; nlinarith
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => nlinarith
  | succ k hk ih => rw [pow_succ]; nlinarith

theorem four_mul_sq_le {j : ℕ} (hj : 16 ≤ j) : j * (4 * j) ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; nlinarith

theorem U_anti {i j : ℕ} (h16 : 16 ≤ i) (h : i ≤ j) : U j ⊆ U i := by
  intro n hn
  refine ⟨(pow_dvd_pow 2 h).trans hn.1, fun k hk => ?_⟩
  rcases le_total j k with h1 | h1
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right k h) _).trans (hn.2 k h1)
  · rw [Nat.dvd_iff_mod_eq_zero.1 ((pow_dvd_pow 2 h1).trans hn.1), zero_add]
    have := mul_le_two_pow h16 k hk
    omega

theorem add_mem_U {j l : ℕ} (hj : 16 ≤ j) {x y : ℕ+} (hx : x ∈ U j) (hl : j + x < l)
    (hy : y ∈ U l) : x + y ∈ U j := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [PNat.add_coe]
    exact dvd_add hx.1 ((pow_dvd_pow 2 (by omega)).trans hy.1)
  rw [PNat.add_coe]
  rcases le_total k l with h1 | h1
  · have h2 : (y : ℕ) % 2 ^ k = 0 := Nat.dvd_iff_mod_eq_zero.1 ((pow_dvd_pow 2 h1).trans hy.1)
    rw [Nat.add_mod, h2, add_zero, Nat.mod_mod]
    exact hx.2 k hk
  · have h2 := hy.2 k h1
    have h3 : (j + x) * k + k ≤ l * k := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hl
    have h4 : (x : ℕ) ≤ x * k := Nat.le_mul_of_pos_right _ (by omega)
    have h5 : 0 < k := by omega
    have h6 : (x : ℕ) % 2 ^ k ≤ x := Nat.mod_le _ _
    have h7 : (x + y : ℕ) % 2 ^ k ≤ x + (y : ℕ) % 2 ^ k := by
      rw [Nat.add_mod]
      exact (Nat.mod_le _ _).trans (by omega)
    rw [add_mul] at h3
    omega

/-- The elements of `U j` below `2 ^ m`, with the conditions up to level `m`. -/
noncomputable def low (j m : ℕ) : Finset ℕ := (range (2 ^ m)).filter fun n =>
  0 < n ∧ 2 ^ j ∣ n ∧ ∀ k, j ≤ k → k ≤ m → n % 2 ^ k + j * k ≤ 2 ^ k

theorem low_subset {j m n : ℕ} (hj : 16 ≤ j) (hn : n ∈ low j m) :
    ∃ u ∈ U j, (u : ℕ) = n := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hn
  refine ⟨⟨n, h2⟩, ⟨h3, fun k hk => ?_⟩, rfl⟩
  rcases le_or_gt k m with h | h
  · exact h4 k hk h
  · have h5 := mem_range.1 h1
    have h6 := mul_le_two_pow hj k hk
    have h7 : 2 * 2 ^ m ≤ 2 ^ k := by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos h
    change n % 2 ^ k + j * k ≤ 2 ^ k
    have := Nat.mod_le n (2 ^ k)
    omega

theorem card_low_base {j : ℕ} (hj : 16 ≤ j) : 2 ^ (3 * j) ≤ #(low j (4 * j)) + 1 := by
  have h1 : (Ico 1 (2 ^ (3 * j))).image (2 ^ j * ·) ⊆ low j (4 * j) := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hn
    have hi := Finset.mem_Ico.1 hi
    refine mem_filter.2 ⟨mem_range.2 ?_, Nat.mul_pos (by positivity) hi.1, dvd_mul_right _ _,
      fun k h1 h2 => ?_⟩
    · rw [show 4 * j = j + 3 * j by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_left hi.2 (by positivity)
    · -- a multiple of `2 ^ j` below `2 ^ k` is at most `2 ^ k - 2 ^ j`
      have h3 : 2 ^ j * i % 2 ^ k = 2 ^ j * (i % 2 ^ (k - j)) := by
        rw [← Nat.mul_mod_mul_left, ← pow_add, Nat.add_sub_cancel' h1]
      have h4 := Nat.mod_lt i (show 0 < 2 ^ (k - j) by positivity)
      have h5 : 2 ^ j * (i % 2 ^ (k - j) + 1) ≤ 2 ^ k := by
        refine (Nat.mul_le_mul_left _ h4).trans (le_of_eq ?_)
        rw [← pow_add, Nat.add_sub_cancel' h1]
      have h6 := (Nat.mul_le_mul_left j h2).trans (four_mul_sq_le hj)
      rw [h3]
      rw [mul_add, mul_one] at h5
      omega
  have h2 := card_le_card h1
  rw [card_image_of_injective _ fun a b h => Nat.eq_of_mul_eq_mul_left (by positivity) h,
    Nat.card_Ico] at h2
  omega

theorem card_low_step {j m : ℕ} (hjm : j ≤ m) :
    2 * #(low j m) ≤ #(low j (m + 1)) + j * (m + 1) := by
  let τ : ℕ ↪ ℕ := addRightEmbedding (2 ^ m)
  let T : Finset ℕ := (range (j * (m + 1))).image fun i => 2 ^ (m + 1) - i
  have h1 : low j m ∪ (low j m).map τ ⊆ low j (m + 1) ∪ T := by
    have key : ∀ n, n < 2 ^ (m + 1) → 0 < n → 2 ^ j ∣ n →
        (∀ k, j ≤ k → k ≤ m → n % 2 ^ k + j * k ≤ 2 ^ k) → n ∈ low j (m + 1) ∪ T := by
      intro n h1 h2 h3 h4
      by_cases h5 : n + j * (m + 1) ≤ 2 ^ (m + 1)
      · refine mem_union_left _ (mem_filter.2 ⟨mem_range.2 h1, h2, h3, fun k hk hk' => ?_⟩)
        rcases hk'.eq_or_lt with rfl | h
        · rwa [Nat.mod_eq_of_lt h1]
        · exact h4 k hk (by omega)
      · exact mem_union_right _ (mem_image.2 ⟨2 ^ (m + 1) - n, mem_range.2 (by omega), by omega⟩)
    intro n hn
    rcases mem_union.1 hn with h | h
    · obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 h
      have := mem_range.1 h1
      exact key n (by rw [pow_succ]; omega) h2 h3 h4
    · obtain ⟨n', h', rfl⟩ := Finset.mem_map.1 h
      obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 h'
      have := mem_range.1 h1
      change n' + 2 ^ m ∈ _
      refine key _ (by rw [pow_succ]; omega) (by omega) (dvd_add h3 (pow_dvd_pow 2 hjm))
        fun k hk hk' => ?_
      rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.1 (pow_dvd_pow 2 hk'), add_zero, Nat.mod_mod]
      exact h4 k hk hk'
  have h2 : Disjoint (low j m) ((low j m).map τ) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨n', -, rfl⟩ := Finset.mem_map.1 hn'
    have : n' + 2 ^ m < 2 ^ m := mem_range.1 (mem_filter.1 hn).1
    omega
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  rw [card_union_of_disjoint h2, card_map] at h3
  have h4 : #T ≤ j * (m + 1) := card_image_le.trans (card_range _).le
  omega

theorem card_low {j : ℕ} (hj : 16 ≤ j) : ∀ m, 4 * j ≤ m →
    2 ^ (m - j - 1) + j * (m + 2) ≤ #(low j m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have h1 := card_low_base hj
    have h2 : 2 ^ (3 * j) = 2 * 2 ^ (4 * j - j - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 := four_mul_sq_le hj
    have h4 : 4 * 2 ^ j ≤ 2 ^ (4 * j - j - 1) := by
      rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    nlinarith
  | succ m hm ih =>
    have h1 := card_low_step (show j ≤ m by omega)
    have h2 : 2 ^ (m + 1 - j - 1) = 2 * 2 ^ (m - j - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2]
    nlinarith

/-- The sets `U j` have positive density. -/
theorem density_U {j : ℕ} (hj : 16 ≤ j) : 0 < upperDensity (U j) := by
  let b : Boxes Unit := ⟨fun _ _ => 0, fun L _ => 2 ^ (L + 4 * j), fun L _ => by
    have := Nat.lt_two_pow_self (n := L + 4 * j)
    omega⟩
  have hc : (0 : ℝ) < 1 / 2 ^ (j + 1) := by positivity
  have h1 : 1 / 2 ^ (j + 1) ≤ b.mean.mass {x | x () ∈ ints (U j)} := by
    refine b.le_mass fun L => ?_
    refine (sub_le_self _ (by positivity)).trans ?_
    set m := L + 4 * j with hm
    have h2 : #(b.B L) = 2 ^ m := by rw [Boxes.B, card_zbox]; simp [b, hm]
    have h3 : #(low j m) ≤ #((b.B L).filter (· ∈ {x : Unit → ℤ | x () ∈ ints (U j)})) := by
      refine card_le_card_of_injOn (fun n _ => (n : ℤ)) (fun n hn => ?_) fun a _ c _ h => ?_
      · obtain ⟨u, hu, h4⟩ := low_subset hj hn
        have h5 := mem_range.1 (mem_filter.1 hn).1
        refine mem_filter.2 ⟨mem_zbox.2 fun _ => ⟨Int.natCast_nonneg _, ?_⟩, u, hu, ?_⟩
        · simp only [b, zero_add]
          exact_mod_cast h5
        · simp only [toInt, h4]
      · exact Nat.cast_injective (R := ℤ) (congrFun h ())
    have h4 := (Nat.le_add_right _ _).trans ((card_low hj m (by omega)).trans h3)
    unfold proportion
    rw [h2, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h5 : 2 ^ m = 2 ^ (m - j - 1) * 2 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
    have h6 := Nat.mul_le_mul_right (2 ^ (j + 1)) h4
    rw [← h5] at h6
    exact_mod_cast h6
  refine upperDensity_pos_iff.2 ⟨b.mean.map fun x => x (), b.inv_mean.map (fun _ _ => rfl)
    fun x => ⟨fun _ => x, rfl⟩, fun K => ?_, hc.trans_le h1⟩
  rw [← b.far_mean (fun _ _ => le_rfl) K]
  exact congrArg b.mean.mass (Set.ext fun x => ⟨fun h _ => h, fun h => h ()⟩)

theorem regular_upperDensity : Regular fun C : Set ℕ+ => 0 < upperDensity C where
  empty := regular_density.empty
  split := fun h1 h2 => regular_density.split h1 fun _ hx => h2 hx
  shift := fun x _ h => regular_density.shift (fun _ => x) _ h

/-- An idempotent ultrafilter that contains all sets `U j`, all of whose members have positive
density. -/
theorem exists_idempotent_U : ∃ p : Ultrafilter ℕ+, p + p = p ∧ (∀ D ∈ p, 0 < upperDensity D) ∧
    ∀ j, 16 ≤ j → U j ∈ p := by
  let 𝓕 : Filter ℕ+ :=
    { sets := {B | ∃ j, 16 ≤ j ∧ U j ⊆ B}
      univ_sets := ⟨16, le_rfl, Set.subset_univ _⟩
      sets_of_superset := fun ⟨j, hj, h1⟩ h2 => ⟨j, hj, h1.trans h2⟩
      inter_sets := by
        rintro B D ⟨i, hi, h1⟩ ⟨j, hj, h2⟩
        exact ⟨max i j, hi.trans (le_max_left _ _), Set.subset_inter
          ((U_anti hi (le_max_left _ _)).trans h1) ((U_anti hj (le_max_right _ _)).trans h2)⟩ }
  obtain ⟨p, hp, hp𝓕, hL⟩ := regular_upperDensity.exists_idempotent 𝓕
    (by rintro B ⟨j, hj, h⟩; exact regular_upperDensity.mono (density_U hj) h)
    (by
      rintro B ⟨j, hj, h⟩
      refine ⟨j, hj, fun x hx => ⟨j + x + 1, by omega, fun y hy => h ?_⟩⟩
      exact add_mem_U hj hx (Nat.lt_succ_self _) hy)
  exact ⟨p, hp, hL, fun j hj => hp𝓕 ⟨j, hj, subset_rfl⟩⟩

/-- A set of positive integers of positive density is a J-set. -/
theorem isJSet_of_upperDensity {C : Set ℕ+} (h : 0 < upperDensity C) : IsJSet C := by
  intro k hk x
  obtain ⟨a, H, hH, h1⟩ := isJSet_of_density h k hk fun t c _ => x t c
  refine ⟨a (), H, hH, fun c => ?_⟩
  have h2 : EssentialCrMatrixPreimages.shiftSum a (fun t => fun _ : Unit => x t c) H () =
      EssentialCrMatrixPreimages.shiftSum (a ()) (fun t => x t c) H := by
    apply EssentialCrMatrixPreimages.Scalar.toInt_injective
    rw [EssentialCrMatrixPreimages.toInt_shiftSum]
    have h3 := congrFun
      (EssentialCrMatrixPreimages.toInt_shiftSum_pi a (fun t => fun _ : Unit => x t c) H) ()
    rwa [Pi.add_apply, Finset.sum_apply] at h3
  rw [← h2]
  exact h1 c

/-- The set `U 16 - 1`. -/
def signSet : Set ℕ+ := {c | 1 + c ∈ U 16}

/-- For each `m ≥ 2` the set `U 16 - 1` contains no integer congruent to `-m` modulo some power of
two. -/
theorem signSet_avoids {m : ℕ} (hm : 2 ≤ m) : ∃ k, ∀ c ∈ signSet, ¬ 2 ^ k ∣ (c : ℕ) + m := by
  refine ⟨m + 16, fun c hc hdvd => ?_⟩
  have h1 := hc.2 (m + 16) (by omega)
  rw [PNat.add_coe, PNat.one_coe] at h1
  have h2 := mul_le_two_pow le_rfl (m + 16) (by omega)
  set q := 2 ^ (m + 16)
  have h3 : ((1 + c : ℕ) % q + (m - 1)) % q = 0 := by
    rw [Nat.mod_add_mod, show 1 + (c : ℕ) + (m - 1) = c + m by omega]
    exact Nat.dvd_iff_mod_eq_zero.1 hdvd
  have h4 := Nat.le_of_dvd (by omega) (Nat.dvd_iff_mod_eq_zero.2 h3)
  omega

/-- The set `U 16 - 1` satisfies the negative convention for each property that holds for all sets of
positive density. -/
theorem negShift_signSet {L : Set ℕ+ → Prop} (hL : ∀ D, 0 < upperDensity D → L D) :
    NegShift L signSet := by
  obtain ⟨p, hp, h1, h2⟩ := exists_idempotent_U
  refine ⟨1, p, hp, fun D hD => hL D (h1 D hD), mem_of_superset (h2 16 le_rfl) fun y hy => ?_⟩
  have h3 : 1 < y := by
    have h4 := Nat.le_of_dvd y.pos hy.1
    refine PNat.coe_lt_coe _ _ |>.1 ?_
    rw [PNat.one_coe]
    omega
  refine ⟨y - 1, ?_, PNat.add_sub_of_lt h3⟩
  change 1 + (y - 1) ∈ U 16
  rwa [PNat.add_sub_of_lt h3]

end HindmanStraussDensityJ
