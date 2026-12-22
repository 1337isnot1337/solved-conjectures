import Conjectures.EdgePolytopeEhrhart.Geometry
import Conjectures.EdgePolytopeEhrhart.Series

/-!
# Lattice points in the dilates, as power-series coefficients
-/

namespace EdgePolytopeEhrhart

open PowerSeries

/-- The number of integer points in the `t`-th dilate. -/
noncomputable def latticeCount {V : Type*} (P : Set (V → ℝ)) (t : ℕ) : ℕ :=
  (latticePoints P t).ncard

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type}
  [∀ r, Fintype (C r)] [∀ r, DecidableEq (C r)]

omit [Fintype ι] [DecidableEq ι] [∀ r, DecidableEq (C r)] in
theorem disjointCliques_nonempty [Nonempty ι] (h : ∀ r, 2 ≤ Fintype.card (C r))
    [DecidableEq (Σ r, C r)] : (edgePolytope (disjointCliques C)).Nonempty := by
  obtain ⟨r⟩ := ‹Nonempty ι›
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (h r)
  exact ⟨_, edgeVector_mem (G := disjointCliques C) (u := ⟨r, i⟩) (v := ⟨r, j⟩)
    ⟨rfl, fun he => hij (by simpa using he)⟩⟩

theorem mem_latticePoints_disjoint (hne : (edgePolytope (disjointCliques C)).Nonempty) (t : ℕ)
    (x : (Σ r, C r) → ℤ) : x ∈ latticePoints (edgePolytope (disjointCliques C)) t ↔
      (∀ v, 0 ≤ x v) ∧ ∑ r, ∑ i, x ⟨r, i⟩ = 2 * t ∧ ∀ r i, 2 * x ⟨r, i⟩ ≤ ∑ j, x ⟨r, j⟩ := by
  unfold latticePoints
  rw [Set.mem_ofPred_eq, mem_smul_disjointCliques hne (Nat.cast_nonneg t), Fintype.sum_sigma]
  norm_cast

theorem latticeCount_disjoint [Nonempty ι] (h : ∀ r, 2 ≤ Fintype.card (C r)) (t : ℕ) :
    (latticeCount (edgePolytope (disjointCliques C)) t : ℚ) =
      coeff (2 * t) (∏ r, gf (fun x : Bal (C r) => ∑ j, x.1 j)) := by
  have hne := disjointCliques_nonempty (C := C) h
  rw [← (gf_pi_aux (fun r => Bal (C r)) (fun r x => ∑ j, x.1 j) (fun r => finFib_bal)).2, coeff_gf]
  congr 1
  unfold latticeCount
  rw [← Nat.card_coe_set_eq]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨fun v => ((x.1 v.1).1 v.2 : ℤ), ?_⟩) ⟨?_, ?_⟩)
  · rw [mem_latticePoints_disjoint hne]
    refine ⟨fun v => Int.natCast_nonneg _, by exact_mod_cast x.2, fun r i => ?_⟩
    exact_mod_cast (x.1 r).2 i
  · intro x y hxy
    apply Subtype.ext
    funext r
    apply Subtype.ext
    funext i
    exact Int.ofNat_inj.1 (congrFun (congrArg Subtype.val hxy) ⟨r, i⟩)
  · rintro ⟨x, hx⟩
    rw [mem_latticePoints_disjoint hne] at hx
    obtain ⟨h0, h1, h2⟩ := hx
    lift x to (Σ r, C r) → ℕ using h0
    have h1' : ∑ r, ∑ i, x ⟨r, i⟩ = 2 * t := by
      simp only at h1
      exact_mod_cast h1
    exact ⟨⟨fun r => ⟨fun i => x ⟨r, i⟩, fun i => by
        have := h2 r i
        simp only at this ⊢
        exact_mod_cast this⟩, h1'⟩, rfl⟩

omit [DecidableEq ι] [∀ r, Fintype (C r)] [∀ r, DecidableEq (C r)] [Fintype ι] in
theorem hubCliques_nonempty [Nonempty ι] (u : ∀ r, C r) [DecidableEq (Option (Σ r, C r))] :
    (edgePolytope (hubCliques C u)).Nonempty := by
  obtain ⟨r⟩ := ‹Nonempty ι›
  exact ⟨_, edgeVector_mem (G := hubCliques C u) (u := none) (v := some ⟨r, u r⟩) rfl⟩

omit [DecidableEq ι] [Fintype ι] in
theorem hubFeasible_iff {C : Type} [Fintype C] [DecidableEq C] (u : C) (x : C → ℕ) (w : ℝ) :
    HubFeasible u (fun i => (x i : ℝ)) w ↔ (∀ i, i ≠ u → 2 * x i ≤ ∑ j, x j) ∧
      (loW u x : ℝ) ≤ ∑ j, (x j : ℝ) + w ∧ ∑ j, (x j : ℝ) + w ≤ hiW u x := by
  have hxu : (x u : ℝ) ≤ ∑ j, (x j : ℝ) :=
    Finset.single_le_sum (f := fun j => (x j : ℝ)) (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ u)
  have hlo : (loW u x : ℝ) ≤ ∑ j, (x j : ℝ) + w ↔ 0 ≤ w ∧ 2 * (x u : ℝ) - ∑ j, (x j : ℝ) ≤ w := by
    unfold loW
    push_cast
    rw [max_le_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hlo]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hv : ∀ i, i ≠ u → 2 * x i ≤ ∑ j, x j := fun i hi => by
      have := h4 i hi
      have : 2 * (x i : ℝ) ≤ ∑ j, (x j : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨hv, ⟨h1, h3⟩, ?_⟩
    have hm : 2 * (offMax u x : ℝ) + w ≤ ∑ j, (x j : ℝ) := by
      by_cases hE : (Finset.univ.erase u).Nonempty
      · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ hE x
        have := h4 i (Finset.mem_erase.1 hi).1
        unfold offMax; rw [he]; exact this
      · rw [Finset.not_nonempty_iff_eq_empty] at hE
        simp only [offMax, hE, Finset.sup_empty, bot_eq_zero', Nat.cast_zero]
        linarith
    have hm' : 2 * offMax u x ≤ ∑ j, x j := by
      have : 2 * (offMax u x : ℝ) ≤ ∑ j, (x j : ℝ) := by linarith
      exact_mod_cast this
    unfold hiW
    push_cast [Nat.cast_sub hm']
    rw [← sub_le_iff_le_add', le_min_iff]
    constructor <;> linarith
  · rintro ⟨hv, ⟨h1, h3⟩, h2⟩
    have hm' : 2 * offMax u x ≤ ∑ j, x j := by
      have : offMax u x ≤ (∑ j, x j) / 2 := offMax_le fun i hi => by have := hv i hi; omega
      omega
    unfold hiW at h2
    push_cast [Nat.cast_sub hm'] at h2
    rw [← sub_le_iff_le_add', le_min_iff] at h2
    refine ⟨h1, by linarith, h3, fun i hi => ?_⟩
    have : (x i : ℝ) ≤ offMax u x := by exact_mod_cast le_offMax x hi
    linarith [h2.2]

theorem loW_le_hiW {C : Type} [Fintype C] [DecidableEq C] (u : C) (x : Valid u) :
    loW u x.1 ≤ hiW u x.1 := by
  have hv := x.2
  have h1 : 2 * offMax u x.1 ≤ ∑ j, x.1 j - x.1 u + (∑ j, x.1 j - x.1 u) := by
    have : offMax u x.1 ≤ ∑ j, x.1 j - x.1 u := offMax_le fun i hi => by
      have := two_le_sum (x := x.1) hi; omega
    omega
  have h2 : offMax u x.1 ≤ (∑ j, x.1 j) / 2 :=
    offMax_le fun i hi => by have := hv i hi; omega
  have h3 := Finset.single_le_sum (f := x.1) (fun i _ => Nat.zero_le _) (Finset.mem_univ u)
  unfold loW hiW
  rcases min_choice (x.1 u) (∑ j, x.1 j - 2 * offMax u x.1) with h | h <;>
    rw [h] <;> apply max_le <;> omega

omit [DecidableEq ι] in
theorem hub_exists_iff (u : ∀ r, C r) (x : ∀ r, C r → ℕ) (c : ℝ) :
    (∃ w : ι → ℝ, ∑ r, w r = c ∧ ∀ r, HubFeasible (u r) (fun i => (x r i : ℝ)) (w r)) ↔
      (∀ r i, i ≠ u r → 2 * x r i ≤ ∑ j, x r j) ∧
      ∑ r, (loW (u r) (x r) : ℝ) ≤ ∑ r, ∑ j, (x r j : ℝ) + c ∧
      ∑ r, ∑ j, (x r j : ℝ) + c ≤ ∑ r, (hiW (u r) (x r) : ℝ) := by
  constructor
  · rintro ⟨w, rfl, hw⟩
    have h := fun r => (hubFeasible_iff (u r) (x r) (w r)).1 (hw r)
    refine ⟨fun r => (h r).1, ?_, ?_⟩ <;> rw [← Finset.sum_add_distrib]
    · exact Finset.sum_le_sum fun r _ => (h r).2.1
    · exact Finset.sum_le_sum fun r _ => (h r).2.2
  · rintro ⟨hv, hl, hh⟩
    have hle : ∀ r, (loW (u r) (x r) : ℝ) - ∑ j, (x r j : ℝ) ≤
        (hiW (u r) (x r) : ℝ) - ∑ j, (x r j : ℝ) := by
      intro r
      have : (loW (u r) (x r) : ℝ) ≤ hiW (u r) (x r) := by
        exact_mod_cast loW_le_hiW (u r) ⟨x r, hv r⟩
      linarith
    obtain ⟨w, hw, hs⟩ := exists_between_sum hle (c := c)
      (by rw [Finset.sum_sub_distrib]; linarith) (by rw [Finset.sum_sub_distrib]; linarith)
    refine ⟨w, hs, fun r => (hubFeasible_iff (u r) (x r) (w r)).2 ⟨hv r, ?_, ?_⟩⟩
    · linarith [(hw r).1]
    · linarith [(hw r).2]

theorem mem_latticePoints_hub (u : ∀ r, C r) (hne : (edgePolytope (hubCliques C u)).Nonempty)
    (t : ℕ) (x : Option (Σ r, C r) → ℕ) :
    (fun v => (x v : ℤ)) ∈ latticePoints (edgePolytope (hubCliques C u)) t ↔
      x none + ∑ r, ∑ i, x (some ⟨r, i⟩) = 2 * t ∧
      (∀ r i, i ≠ u r → 2 * x (some ⟨r, i⟩) ≤ ∑ j, x (some ⟨r, j⟩)) ∧
      ∑ r, loW (u r) (fun i => x (some ⟨r, i⟩)) ≤ 2 * t ∧
      2 * t ≤ ∑ r, hiW (u r) (fun i => x (some ⟨r, i⟩)) := by
  unfold latticePoints
  rw [Set.mem_ofPred_eq, mem_smul_hubCliques u hne (Nat.cast_nonneg t), Fintype.sum_option,
    Fintype.sum_sigma]
  simp only [Int.cast_natCast]
  rw [hub_exists_iff u (fun r i => x (some ⟨r, i⟩))]
  constructor
  · rintro ⟨-, hs, hv, hl, hh⟩
    rw [add_comm, hs] at hl hh
    exact ⟨by exact_mod_cast hs, hv, by exact_mod_cast hl, by exact_mod_cast hh⟩
  · rintro ⟨hs, hv, hl, hh⟩
    have hs' : (x none : ℝ) + ∑ r, ∑ i, (x (some ⟨r, i⟩) : ℝ) = 2 * t := by exact_mod_cast hs
    refine ⟨fun v => Nat.cast_nonneg _, hs', hv, ?_, ?_⟩
    · rw [add_comm, hs']; exact_mod_cast hl
    · rw [add_comm, hs']; exact_mod_cast hh

theorem latticeCount_hub [Nonempty ι] (u : ∀ r, C r) (t : ℕ) :
    (latticeCount (edgePolytope (hubCliques C u)) t : ℚ) =
      coeff (2 * t) ((∏ r, gf (fun x : Valid (u r) => loW (u r) x.1) -
        X * ∏ r, gf (fun x : Valid (u r) => hiW (u r) x.1)) * gf (fun n : ℕ => 1 * n)) := by
  have hne := hubCliques_nonempty u
  obtain ⟨a1, a2⟩ := gf_pi_aux (fun r => Valid (u r)) (fun r x => loW (u r) x.1)
    (fun r => finFib_loW _)
  obtain ⟨b1, b2⟩ := gf_pi_aux (fun r => Valid (u r)) (fun r x => hiW (u r) x.1)
    (fun r => finFib_hiW _)
  have b3 : FinFib (fun x : ∀ r, Valid (u r) => ∑ r, hiW (u r) (x r).1 + 1) :=
    b1.of_inj id Function.injective_id fun x => Nat.le_succ _
  have b4 := gf_shift (fun x : ∀ r, Valid (u r) => ∑ r, hiW (u r) (x r).1) 1
  rw [pow_one] at b4
  rw [← a2, ← b2, ← b4, sub_mul, map_sub, coeff_gf_cum a1, coeff_gf_cum b3]
  have := a1.finite_le (2 * t)
  have hlh : ∀ x : ∀ r, Valid (u r), ∑ r, loW (u r) (x r).1 ≤ ∑ r, hiW (u r) (x r).1 :=
    fun x => Finset.sum_le_sum fun r _ => loW_le_hiW _ _
  rw [card_split fun x : {x : ∀ r, Valid (u r) // ∑ r, loW (u r) (x r).1 ≤ 2 * t} =>
    2 * t ≤ ∑ r, hiW (u r) (x.1 r).1]
  have e : Nat.card {x : {x : ∀ r, Valid (u r) // ∑ r, loW (u r) (x r).1 ≤ 2 * t} //
      ¬ 2 * t ≤ ∑ r, hiW (u r) (x.1 r).1} =
      Nat.card {x : ∀ r, Valid (u r) // ∑ r, hiW (u r) (x r).1 + 1 ≤ 2 * t} :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, by have := x.2; omega⟩,
      fun x => ⟨⟨x.1, by have := hlh x.1; have := x.2; omega⟩, by
        have := x.2; simp only; omega⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [e, Nat.cast_add, add_sub_cancel_right]
  congr 1
  unfold latticeCount
  rw [← Nat.card_coe_set_eq]
  symm
  have hle : ∀ x : ∀ r, Valid (u r), ∑ r, ∑ i, (x r).1 i ≤ ∑ r, loW (u r) (x r).1 := fun x =>
    Finset.sum_le_sum fun r _ => le_max_left _ _
  let φ : (∀ r, Valid (u r)) → Option (Σ r, C r) → ℕ := fun x v =>
    match v with
    | none => 2 * t - ∑ r, ∑ i, (x r).1 i
    | some v => (x v.1).1 v.2
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨fun v => (φ x.1.1 v : ℤ), ?_⟩) ⟨?_, ?_⟩)
  · rw [mem_latticePoints_hub u hne]
    have h1 := x.1.2
    have h2 := hle x.1.1
    refine ⟨?_, fun r => (x.1.1 r).2, x.1.2, x.2⟩
    simp only [φ]
    omega
  · intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    funext r
    apply Subtype.ext
    funext i
    exact Int.ofNat_inj.1 (congrFun (congrArg Subtype.val hxy) (some ⟨r, i⟩))
  · rintro ⟨x, hx⟩
    have h0 : ∀ v, 0 ≤ x v := fun v => by
      exact_mod_cast (nonneg_and_sum_of_mem (Nat.cast_nonneg t) hx).1 v
    lift x to Option (Σ r, C r) → ℕ using h0
    have hx' := (mem_latticePoints_hub u hne t x).1 hx
    obtain ⟨hs, hv, hl, hh⟩ := hx'
    refine ⟨⟨⟨fun r => ⟨fun i => x (some ⟨r, i⟩), hv r⟩, hl⟩, hh⟩, ?_⟩
    apply Subtype.ext
    funext v
    rcases v with _ | v
    · change ((2 * t - ∑ r, ∑ i, x (some ⟨r, i⟩) : ℕ) : ℤ) = x none
      rw [← hs, Nat.add_sub_cancel]
    · rfl

omit [DecidableEq ι] in
theorem disjoint_series : (∏ r, gf (fun x : Bal (C r) => ∑ j, x.1 j)) *
    (1 - X ^ 2) ^ (∑ r, Fintype.card (C r)) =
      ∏ r, ((1 + X) ^ Fintype.card (C r) - (Fintype.card (C r) : ℚ⟦X⟧) * X * (1 + X)) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ => gf_bal

omit [DecidableEq ι] in
theorem hub_series (u : ∀ r, C r) : ((∏ r, gf (fun x : Valid (u r) => loW (u r) x.1) -
      X * ∏ r, gf (fun x : Valid (u r) => hiW (u r) x.1)) * gf (fun n : ℕ => 1 * n)) *
      (1 - X ^ 2) ^ (∑ r, Fintype.card (C r) + 1) =
    (1 + X) * (∏ r, ((1 + X) ^ Fintype.card (C r) -
        (Fintype.card (C r) : ℚ⟦X⟧) * X * (1 + X) + X ^ 2) -
      X * ∏ r, ((1 + X) ^ (Fintype.card (C r) - 1) -
        ((Fintype.card (C r) - 1 : ℕ) : ℚ⟦X⟧) * X)) := by
  have h1 : (∏ r, gf (fun x : Valid (u r) => loW (u r) x.1)) *
      (1 - X ^ 2) ^ (∑ r, Fintype.card (C r)) = ∏ r, ((1 + X) ^ Fintype.card (C r) -
        (Fintype.card (C r) : ℚ⟦X⟧) * X * (1 + X) + X ^ 2) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => gf_loW _
  have h2 : (∏ r, gf (fun x : Valid (u r) => hiW (u r) x.1)) *
      (1 - X ^ 2) ^ (∑ r, Fintype.card (C r)) = ∏ r, ((1 + X) ^ (Fintype.card (C r) - 1) -
        ((Fintype.card (C r) - 1 : ℕ) : ℚ⟦X⟧) * X) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => gf_hiW _
  have h3 := gf_mul one_pos
  rw [pow_one] at h3
  rw [← h1, ← h2, pow_succ]
  linear_combination (∏ r, gf (fun x : Valid (u r) => loW (u r) x.1) -
      X * ∏ r, gf (fun x : Valid (u r) => hiW (u r) x.1)) *
      (1 - X ^ 2) ^ (∑ r, Fintype.card (C r)) * (1 + X) * h3

end EdgePolytopeEhrhart
