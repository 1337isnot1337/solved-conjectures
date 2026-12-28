import Conjectures.AlonTorusSpine.Defs
import Conjectures.AlonTorusSpine.Level
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Alon's upper bound

`spineNumber_upper` proves Alon's theorem `S₁(m, d) ≤ c (log d) m^(d-1)` for `d ≥ 2`, with `c = 24`
and for every side `m ≥ 3`, odd or even. A level set `B` of a product function on the torus avoids
the hyperplanes `x i = 0`, so no nontrivial cycle lies in one of its translates, and it has few
outer neighbours (`exists_block`). Translates of `B` are then removed one after the other, together
with their outer neighbours, and the outer neighbours are put into the spine (`exists_cover`).
-/

namespace AlonTorusSpine

open SimpleGraph Finset

theorem ediv_succ_eq {m a : ℤ} (hm : 0 < m) (h : ¬ m ∣ a + 1) : (a + 1) / m = a / m := by
  have h1 := Int.emod_add_mul_ediv a m
  have h2 := Int.emod_nonneg a hm.ne'
  have h3 := Int.emod_lt_of_pos a hm
  have h4 : a % m + 1 ≠ m := fun h5 => h ⟨a / m + 1, by linarith [mul_add m (a / m) 1]⟩
  have h5 : a % m + 1 < m := by omega
  rw [Int.ediv_eq_iff_of_pos hm]
  constructor <;> nlinarith

/-- A nontrivial closed walk meets every hyperplane arrangement `⋃ i, {x | x i = r i}`. -/
theorem exists_mem_hyperplane {m d : ℕ} (hm : 3 ≤ m) (r a : Fin d → ZMod m)
    (c : (torus m d).Walk a a) (hc : IsNontrivial c) : ∃ v ∈ c.support, ∃ i, v i = r i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, y, w, hw, hne⟩ := hc
  obtain ⟨s, rfl⟩ := proj_surjective m d r
  have hm0 : (0 : ℤ) < m := by omega
  have hA : ∀ u ∈ w.support, ∀ i, ¬ (m : ℤ) ∣ u i - s i := by
    intro u hu i hd
    refine hcon (proj m u) (hw ▸ List.mem_map_of_mem hu) i ?_
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 hd).symm
  have hdiv : ∀ i, (y i - s i) / (m : ℤ) = (x i - s i) / m := by
    clear hw hne hcon
    induction w with
    | nil => simp
    | @cons x z y h w ih =>
      intro i
      rw [ih (fun u hu => hA u (by simp [hu])) i]
      obtain ⟨j, h1, h2⟩ := lattice_adj.1 h
      by_cases hij : i = j
      · subst hij
        have hx := hA x (by simp) i
        have hz := hA z (by simp) i
        rcases h1 with h1 | h1
        · have h3 : z i - s i = (x i - s i) + 1 := by omega
          rw [h3] at hz ⊢
          exact ediv_succ_eq hm0 hz
        · have h3 : x i - s i = (z i - s i) + 1 := by omega
          rw [h3] at hx ⊢
          exact (ediv_succ_eq hm0 hx).symm
      · rw [h2 i hij]
  have hends : proj m x = proj m y := by
    have h1 : (w.support.map (proj m)).head? = c.support.head? := by rw [hw]
    have h2 : (w.support.map (proj m)).getLast? = c.support.getLast? := by rw [hw]
    rw [List.head?_map, List.head?_eq_some_head w.support_ne_nil,
      List.head?_eq_some_head c.support_ne_nil, Walk.head_support, Walk.head_support] at h1
    rw [List.getLast?_map, List.getLast?_eq_some_getLast w.support_ne_nil,
      List.getLast?_eq_some_getLast c.support_ne_nil, Walk.getLast_support,
      Walk.getLast_support] at h2
    simp only [Option.map_some, Option.some.injEq] at h1 h2
    rw [h1, h2]
  obtain ⟨v, rfl⟩ := proj_eq_iff.1 hends
  refine hne (funext fun i => ?_)
  have h1 := hdiv i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  rw [show x i + m * v i - s i = (x i - s i) + m * v i by ring,
    Int.add_mul_ediv_left _ _ hm0.ne'] at h1
  have h2 : v i = 0 := by omega
  rw [h2]; ring

theorem torus_adj_sub {m d : ℕ} {x y : Fin d → ZMod m} (v : Fin d → ZMod m)
    (h : (torus m d).Adj x y) : (torus m d).Adj (x - v) (y - v) := by
  obtain ⟨hne, i, h1, h2⟩ := h
  refine ⟨fun h => hne (sub_left_injective h), i, ?_, fun j hj => by simp [h2 j hj]⟩
  simp only [Pi.sub_apply]
  rcases h1 with h1 | h1
  · left; rw [h1]; ring
  · right; rw [h1]; ring

/-- Removing translates of a block `B` with few outer neighbours `N`, one after the other. -/
theorem exists_cover {m d : ℕ} [NeZero m] (hm : 3 ≤ m) {B N : Finset (Fin d → ZMod m)}
    (hB : B.Nonempty) {h : ℝ} (hh : 0 ≤ h) (hN : (#N : ℝ) ≤ h * #B)
    (hadj : ∀ x ∈ B, ∀ y, (torus m d).Adj x y → y ∈ B ∨ y ∈ N)
    (h0 : ∀ x ∈ B, ∀ i, x i ≠ 0) (n : ℕ) : ∀ A : Finset (Fin d → ZMod m), #A = n →
      ∃ S ⊆ A, (#S : ℝ) ≤ h * #A ∧ ∀ (a : Fin d → ZMod m) (c : (torus m d).Walk a a),
        IsNontrivial c → (∀ v ∈ c.support, v ∈ A) → ∃ v ∈ c.support, v ∈ S := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Subset.rfl, by simp, fun a c _ hc => absurd (hc a c.start_mem_support) (by simp)⟩
  -- a translate that meets `A` and has few outer neighbours in `A`
  have hcount : ∀ C : Finset (Fin d → ZMod m),
      ∑ v : Fin d → ZMod m, #(A.filter fun x => x - v ∈ C) = #A * #C := by
    intro C
    simp only [card_filter]
    rw [sum_comm]
    have h1 : ∀ x ∈ A, ∑ v : Fin d → ZMod m, (if x - v ∈ C then 1 else 0) = #C := by
      intro x _
      refine (Equiv.sum_comp (Equiv.subLeft x) (fun v => if v ∈ C then 1 else 0)).trans ?_
      simp
    rw [sum_congr rfl h1, sum_const, smul_eq_mul]
  obtain ⟨v, hv, hvN⟩ : ∃ v : Fin d → ZMod m, (A.filter fun x => x - v ∈ B).Nonempty ∧
      (#(A.filter fun x => x - v ∈ N) : ℝ) ≤ h * #(A.filter fun x => x - v ∈ B) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha⟩ := hne
    obtain ⟨b, hb⟩ := hB
    have h1 : ∑ v : Fin d → ZMod m, h * (#(A.filter fun x => x - v ∈ B) : ℝ)
        < ∑ v : Fin d → ZMod m, (#(A.filter fun x => x - v ∈ N) : ℝ) := by
      refine sum_lt_sum (fun v _ => ?_) ⟨a - b, mem_univ _, hcon _ ⟨a, by simp [ha, hb]⟩⟩
      rcases (A.filter fun x => x - v ∈ B).eq_empty_or_nonempty with he | he
      · rw [he]; simp
      · exact (hcon v he).le
    rw [← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, hcount, hcount] at h1
    push_cast at h1
    have h2 : (0 : ℝ) ≤ #A := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hN h2]
  set A₁ := A.filter fun x => x - v ∈ B with hA₁
  set A₂ := A.filter fun x => x - v ∈ N with hA₂
  have hsub : A₁ ∪ A₂ ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have hlt : #(A \ (A₁ ∪ A₂)) < n := by
    rw [← hA]
    refine card_lt_card (sdiff_ssubset hsub (hv.mono subset_union_left))
  obtain ⟨S, hS, hScard, hSc⟩ := ih _ hlt _ rfl
  refine ⟨S ∪ A₂, union_subset (hS.trans sdiff_subset) (filter_subset _ _), ?_, ?_⟩
  · have h1 : (#(S ∪ A₂) : ℝ) ≤ #S + #A₂ := by exact_mod_cast card_union_le _ _
    have h2 : (#(A \ (A₁ ∪ A₂)) : ℝ) + #A₁ ≤ #A := by
      have h3 := card_sdiff_add_card_eq_card hsub
      have h4 := card_le_card (subset_union_left (s₁ := A₁) (s₂ := A₂))
      exact_mod_cast (by omega : #(A \ (A₁ ∪ A₂)) + #A₁ ≤ #A)
    nlinarith [mul_le_mul_of_nonneg_left h2 hh]
  · intro a c hc hcA
    by_contra hcon
    push Not at hcon
    have hcon' : ∀ u ∈ c.support, u - v ∉ N := fun u hu hN' =>
      hcon u hu (mem_union_right _ (mem_filter.2 ⟨hcA u hu, hN'⟩))
    by_cases hmeet : ∃ u ∈ c.support, u - v ∈ B
    · obtain ⟨u, hu, huB⟩ := hmeet
      have hall := support_subset_of_closed (G := torus m d) (fun u => u - v ∈ B)
        (fun u => u - v ∉ N)
        (fun x y hxy hx hy => (hadj _ hx _ (torus_adj_sub v hxy)).resolve_right hy) c hcon' hu huB
      obtain ⟨t, ht, i, hi⟩ := exists_mem_hyperplane hm v a c hc
      exact h0 _ (hall t ht) i (by simp [hi])
    · push Not at hmeet
      obtain ⟨u, hu, huS⟩ := hSc a c hc fun u hu => by
        simp only [mem_sdiff, mem_union, hA₁, hA₂, mem_filter, not_or, not_and]
        exact ⟨hcA u hu, fun _ => hmeet u hu, fun _ => hcon' u hu⟩
      exact hcon u hu (mem_union_left _ huS)

/-- The distance of a residue to `0` on the cycle of length `m`. -/
def cycDist {m : ℕ} (y : ZMod m) : ℕ := min y.val (m - y.val)

theorem cycDist_step {m : ℕ} (hm : 3 ≤ m) {y y' : ZMod m} (h : y' = y + 1 ∨ y' = y - 1) :
    cycDist y' ≤ cycDist y + 1 := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have key : ∀ z : ZMod m, (z + 1).val = z.val + 1 ∨ (z.val = m - 1 ∧ (z + 1).val = 0) := by
    intro z
    have hz := z.val_lt
    rw [ZMod.val_add, ZMod.val_one]
    by_cases h1 : z.val + 1 = m
    · right; exact ⟨by omega, by rw [h1, Nat.mod_self]⟩
    · left; exact Nat.mod_eq_of_lt (by omega)
  have hy := y.val_lt
  have hy' := y'.val_lt
  unfold cycDist
  rcases h with rfl | h
  · have := key y; omega
  · have h2 : y = y' + 1 := by rw [h]; ring
    have := key y'
    rw [← h2] at this
    omega

/-- The weight `0` at `0` and `q^(distance to 0)` elsewhere. -/
noncomputable def weight {m : ℕ} (q : ℝ) (y : ZMod m) : ℝ := if y = 0 then 0 else q ^ cycDist y

theorem weight_nonneg {m : ℕ} {q : ℝ} (hq : 1 ≤ q) (y : ZMod m) : 0 ≤ weight q y := by
  unfold weight; split_ifs <;> positivity

theorem weight_step {m : ℕ} (hm : 3 ≤ m) {q : ℝ} (hq : 1 ≤ q) {y y' : ZMod m}
    (h : y' = y + 1 ∨ y' = y - 1) : weight q y' ≤ q * weight q y + if y = 0 then q else 0 := by
  have h1 := cycDist_step hm h
  have h2 : weight q y' ≤ q ^ (cycDist y + 1) := by
    unfold weight
    split_ifs
    · positivity
    · exact pow_le_pow_right₀ hq h1
  refine h2.trans (le_of_eq ?_)
  unfold weight
  split_ifs with h3
  · subst h3; simp [cycDist]
  · rw [pow_succ]; ring

theorem weight_sum {m d k : ℕ} [NeZero m] (hkm : 2 * k ≤ m) (hk : 1 ≤ k) {q : ℝ} (hq : 1 < q)
    (hqk : (d : ℝ) + 1 ≤ q ^ k) : d * q ≤ (q - 1) * ∑ y : ZMod m, weight q y := by
  have h1 : ∑ j ∈ Finset.range k, q ^ (j + 1) ≤ ∑ y : ZMod m, weight q y := by
    have hval : ∀ j < k, ((j + 1 : ℕ) : ZMod m).val = j + 1 := fun j hj =>
      ZMod.val_cast_of_lt (by omega)
    have hinj : Set.InjOn (fun j : ℕ => ((j + 1 : ℕ) : ZMod m)) (Finset.range k) := by
      intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      have := congrArg ZMod.val hij
      simp only [hval i hi, hval j hj] at this
      omega
    calc ∑ j ∈ Finset.range k, q ^ (j + 1)
        = ∑ j ∈ Finset.range k, weight q ((j + 1 : ℕ) : ZMod m) := by
          refine sum_congr rfl fun j hj => ?_
          have hj' := mem_range.1 hj
          have h2 : ((j + 1 : ℕ) : ZMod m) ≠ 0 := fun h => by
            have := hval j hj'; rw [h, ZMod.val_zero] at this; omega
          rw [weight, ite_eq_right h2, cycDist, hval j hj', min_eq_left (by omega)]
      _ = ∑ y ∈ (Finset.range k).image (fun j : ℕ => ((j + 1 : ℕ) : ZMod m)), weight q y :=
          (sum_image hinj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun y _ _ => weight_nonneg hq.le y
  have h2 : (q - 1) * ∑ j ∈ Finset.range k, q ^ (j + 1) = q * (q ^ k - 1) := by
    simp only [pow_succ, ← sum_mul]
    rw [← geom_sum_mul q k]; ring
  calc d * q ≤ q * (q ^ k - 1) := by nlinarith
    _ ≤ _ := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by linarith)

/-- A nonempty set of vertices that avoids the hyperplanes `x i = 0` and has at most
`2(q - 1)|B|` outer neighbours. -/
theorem exists_block {m d k : ℕ} [NeZero m] (hm : 3 ≤ m) (hd : 1 ≤ d) (hkm : 2 * k ≤ m)
    (hk : 1 ≤ k) {q : ℝ} (hq : 1 < q) (hqk : (d : ℝ) + 1 ≤ q ^ k) :
    ∃ B N : Finset (Fin d → ZMod m), B.Nonempty ∧ (#N : ℝ) ≤ 2 * (q - 1) * #B ∧
      (∀ x ∈ B, ∀ y, (torus m d).Adj x y → y ∈ B ∨ y ∈ N) ∧ ∀ x ∈ B, ∀ i, x i ≠ 0 := by
  classical
  have : Fact (1 < m) := ⟨by omega⟩
  let z : (Fin d → ZMod m) → ℝ := fun x => ∏ i, weight q (x i)
  -- an upper bound for `z` at the neighbours of `x`
  let R : (Fin d → ZMod m) → ℝ := fun x =>
    ∑ i, ∏ j, if j = i then (if x j = 0 then 1 else 0) else weight q (x j)
  let M : (Fin d → ZMod m) → ℝ := fun x => q * z x + q * R x
  have hz0 : ∀ x, 0 ≤ z x := fun x => prod_nonneg fun i _ => weight_nonneg hq.le _
  have hR0 : ∀ x, 0 ≤ R x := fun x => sum_nonneg fun i _ => prod_nonneg fun j _ => by
    split_ifs <;> first | exact weight_nonneg hq.le _ | norm_num
  have hM : ∀ x y, (torus m d).Adj x y → z y ≤ M x := by
    rintro x y ⟨-, i, h1, h2⟩
    have h3 := weight_step hm hq.le h1
    have h4 : ∏ j ∈ univ.erase i, weight q (y j) = ∏ j ∈ univ.erase i, weight q (x j) :=
      prod_congr rfl fun j hj => by rw [h2 j (ne_of_mem_erase hj)]
    have h5 : 0 ≤ ∏ j ∈ univ.erase i, weight q (x j) :=
      prod_nonneg fun j _ => weight_nonneg hq.le _
    have h6 : (if x i = 0 then 1 else 0) * ∏ j ∈ univ.erase i, weight q (x j) ≤ R x := by
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i => ∏ j, if j = i then
        (if x j = 0 then (1 : ℝ) else 0) else weight q (x j)) (fun i _ => prod_nonneg fun j _ => by
          split_ifs <;> first | exact weight_nonneg hq.le _ | norm_num) (mem_univ i))
      rw [← mul_prod_erase univ _ (mem_univ i)]
      simp only [ite_true]
      congr 1
      exact prod_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj)]
    simp only [M, z]
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), h4]
    calc _ ≤ (q * weight q (x i) + if x i = 0 then q else 0) * _ :=
          mul_le_mul_of_nonneg_right h3 h5
      _ = q * (weight q (x i) * ∏ j ∈ univ.erase i, weight q (x j))
          + q * ((if x i = 0 then 1 else 0) * ∏ j ∈ univ.erase i, weight q (x j)) := by
          split_ifs <;> ring
      _ ≤ _ := by gcongr
  set F : ℝ := ∑ y : ZMod m, weight q y with hF
  have hFq := weight_sum (d := d) hkm hk hq hqk
  have hzsum : ∑ x, z x = F ^ d := by
    have h1 := Finset.prod_univ_sum (fun _ : Fin d => (univ : Finset (ZMod m)))
      (fun _ y => weight q y)
    rw [prod_const, card_univ, Fintype.card_fin, Fintype.piFinset_univ] at h1
    exact h1.symm
  have hRsum : ∑ x, R x = d * F ^ (d - 1) := by
    simp only [R]
    rw [sum_comm]
    have h1 : ∀ i : Fin d, ∑ x : Fin d → ZMod m, ∏ j, (if j = i then
        (if x j = 0 then (1 : ℝ) else 0) else weight q (x j)) = F ^ (d - 1) := by
      intro i
      have h2 := Finset.prod_univ_sum (fun _ : Fin d => (univ : Finset (ZMod m)))
        (fun j y => if j = i then (if y = 0 then (1 : ℝ) else 0) else weight q y)
      rw [Fintype.piFinset_univ] at h2
      rw [← h2, ← mul_prod_erase univ _ (mem_univ i)]
      have h3 : ∀ j ∈ univ.erase i, ∑ y : ZMod m, (if j = i then
          (if y = 0 then (1 : ℝ) else 0) else weight q y) = F := fun j hj => by
        simp [ne_of_mem_erase hj, hF]
      rw [prod_congr rfl h3, prod_const, card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin]
      simp
    rw [sum_congr rfl fun i _ => h1 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hFpos : 0 < F := by
    have h1 : (0 : ℝ) < d * q := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    exact pos_of_mul_pos_right (h1.trans_le hFq) (by linarith)
  -- the largest value of `z`
  obtain ⟨x₀, -, hx₀⟩ := exists_max_image univ z univ_nonempty
  have hx₀pos : 0 < z x₀ := by
    by_contra hcon
    have h1 : ∑ x, z x ≤ 0 := sum_nonpos fun x hx => (hx₀ x hx).trans (not_lt.1 hcon)
    rw [hzsum] at h1
    exact absurd (pow_pos hFpos d) (not_lt.2 h1)
  obtain ⟨t, ht, hle⟩ := exists_level univ z M hx₀pos (2 * (q - 1))
  have hS1 : ∑ x, max (min (z x₀) (M x) - max 0 (z x)) 0 ≤ (q - 1) * F ^ d
      + q * (d * F ^ (d - 1)) := by
    rw [← hzsum, ← hRsum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => max_le ?_ ?_
    · rw [max_eq_right (hz0 x)]
      have := min_le_right (z x₀) (M x)
      simp only [M] at this ⊢
      linarith
    · have := mul_nonneg (sub_pos.2 hq).le (hz0 x)
      have := mul_nonneg (zero_le_one.trans hq.le) (hR0 x)
      linarith
  have hS2 : ∑ x, max (min (z x₀) (z x) - 0) 0 = F ^ d := by
    rw [← hzsum]
    exact sum_congr rfl fun x hx => by
      rw [min_eq_right (hx₀ x hx), sub_zero, max_eq_left (hz0 x)]
  have hS3 : q * (d * F ^ (d - 1)) ≤ (q - 1) * F ^ d := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    have := mul_le_mul_of_nonneg_right hFq (pow_nonneg hFpos.le e)
    nlinarith
  rw [hS2, sub_zero] at hle
  have hcard : (#(univ.filter fun x => z x ≤ t ∧ t < M x) : ℝ)
      ≤ 2 * (q - 1) * #(univ.filter fun x => t < z x) := by
    have h1 := nonpos_of_mul_nonpos_right (hle.trans (by linarith)) hx₀pos
    linarith
  refine ⟨univ.filter fun x => t < z x, univ.filter fun x => z x ≤ t ∧ t < M x,
    ⟨x₀, by simpa using ht.2⟩, hcard, ?_, ?_⟩
  · intro x hx y hxy
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rcases lt_or_ge t (z y) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hx.trans_le (hM y x hxy.symm)⟩
  · intro x hx i h0
    simp only [mem_filter, mem_univ, true_and] at hx
    have h1 : z x = 0 := prod_eq_zero (mem_univ i) (by simp [weight, h0])
    rw [h1] at hx
    exact absurd ht.1 (not_le.2 hx)

/-- **Alon's theorem**, with an explicit constant and for every side `m ≥ 3`:
`S₁(m, d) ≤ 24 (log d) m^(d-1)` for `d ≥ 2`. -/
theorem spineNumber_upper {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    (spineNumber m d : ℝ) ≤ 24 * Real.log d * (m : ℝ) ^ (d - 1) := by
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hcardV : #(univ : Finset (Fin d → ZMod m)) = m ^ d := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hpow : (m : ℝ) ^ d = m * (m : ℝ) ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hlog2 : 0 < Real.log d := Real.log_pos (by linarith)
  have hlogd : Real.log (d + 1) ≤ 2 * Real.log d := by
    rw [← Real.log_rpow (by linarith), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hL : 0 < Real.log (d + 1) := Real.log_pos (by linarith)
  set k := m / 2 with hkdef
  have hk : 1 ≤ k := by omega
  have hkm : 2 * k ≤ m := by omega
  have hmk : (m : ℝ) ≤ 3 * k := by exact_mod_cast (by omega : m ≤ 3 * k)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rcases le_or_gt (Real.log (d + 1)) k with hcase | hcase
  · -- remove translates of the block
    set q := Real.exp (Real.log (d + 1) / k) with hqdef
    have hq : 1 < q := Real.one_lt_exp_iff.2 (by positivity)
    have hqk : (d : ℝ) + 1 ≤ q ^ k := by
      rw [hqdef, ← Real.exp_nat_mul, mul_div_cancel₀ _ hkpos.ne', Real.exp_log (by linarith)]
    have hq2 : q - 1 ≤ 2 * (Real.log (d + 1) / k) := by
      have h1 : Real.log (d + 1) / k ≤ 1 := (div_le_one hkpos).2 hcase
      have h2 : 0 < Real.log (d + 1) / k := by positivity
      have h3 := Real.abs_exp_sub_one_le (x := Real.log (d + 1) / k) (by rwa [abs_of_pos h2])
      rw [abs_of_pos h2] at h3
      exact (le_abs_self _).trans h3
    obtain ⟨B, N, hB, hN, hadj, h0⟩ := exists_block hm (by omega : 1 ≤ d) hkm hk hq hqk
    obtain ⟨S, -, hS, hSp⟩ := exists_cover hm hB (by linarith) hN hadj h0 _ univ rfl
    have hsp : IsSpine m d S := fun a c _ hc => hSp a c hc fun v _ => mem_univ v
    have h1 : (spineNumber m d : ℝ) ≤ #S := by exact_mod_cast spineNumber_le hsp
    refine h1.trans (hS.trans ?_)
    rw [hcardV, Nat.cast_pow, hpow]
    have h2 : (q - 1) * m ≤ 12 * Real.log d := by
      calc (q - 1) * m ≤ (2 * (Real.log (d + 1) / k)) * (3 * k) := by gcongr
        _ = 6 * Real.log (d + 1) := by field_simp; ring
        _ ≤ _ := by linarith
    have h3 : (0 : ℝ) ≤ (m : ℝ) ^ (d - 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  · -- short sides: take all vertices
    have h1 : (spineNumber m d : ℝ) ≤ (m : ℝ) ^ d := by
      have := spineNumber_le (isSpine_univ m d)
      rw [hcardV] at this
      exact_mod_cast this
    refine h1.trans ?_
    rw [hpow]
    have h3 : (0 : ℝ) ≤ (m : ℝ) ^ (d - 1) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) h3

end AlonTorusSpine
