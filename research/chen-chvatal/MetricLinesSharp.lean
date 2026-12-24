import MetricLinesLower

/-! Block metrics for every order and the two bounds on the attained minimum. -/
noncomputable section
open Finset
open scoped Classical
namespace MetricLines

/-- An attainable number of lines in an n-point space of aspect ratio at most two. -/
def Attained (n m : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : MetricSpace X), Fintype.card X = n ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ u v : X, u ≠ v → δ ≤ dist u v ∧ dist u v ≤ 2 * δ) ∧
    #(lines X) = m

variable {X : Type*}

def blockDist (f : X → ℕ) (u v : X) : ℝ :=
  if u = v then 0 else if f u = f v then 2 else 1

/-- The partition construction from Chiniforooshan and Chvátal. -/
@[instance_reducible] def blockMetric (f : X → ℕ) : MetricSpace X where
  dist := blockDist f
  dist_self x := by simp [blockDist]
  dist_comm x y := by
    simp only [blockDist, eq_comm (a := x) (b := y), eq_comm (a := f x) (b := f y)]
  dist_triangle x y z := by
    by_cases a : x = y
    · subst y; simp [blockDist]
    by_cases b : y = z
    · subst y; simp [blockDist]
    unfold blockDist
    rw [ite_eq_right a, ite_eq_right b]
    split_ifs <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hn
    unfold blockDist at h
    rw [ite_eq_right hn] at h
    split at h <;> norm_num at h

theorem across (f : X → ℕ) (u v : X) (h : f u ≠ f v) :
    letI := blockMetric f
    line u v = {x | f x = f u ∨ f x = f v} := by
  let _ := blockMetric f
  ext x
  by_cases ux : u = x
  · subst x; exact iff_of_true (left_mem _ _) (.inl rfl)
  by_cases vx : v = x
  · subst x; exact iff_of_true (right_mem _ _) (.inr rfl)
  have uv : u ≠ v := fun e => h (congrArg f e)
  change (blockDist f u v = blockDist f u x + blockDist f v x ∨
    blockDist f u x = blockDist f u v + blockDist f v x ∨
    blockDist f v x = blockDist f u v + blockDist f u x) ↔ _
  simp only [blockDist, ite_eq_right uv, ite_eq_right ux, ite_eq_right vx,
    ite_eq_right h, Set.mem_ofPred_eq]
  by_cases a : f u = f x
  · have b : f v ≠ f x := fun e => h (a.trans e.symm)
    norm_num [a, b, Ne.symm b]
  · by_cases b : f v = f x
    · norm_num [a, b, Ne.symm a]
    · norm_num [a, b, Ne.symm a, Ne.symm b]

/-- Use consecutive blocks of size r, allowing a shorter last block. -/
theorem block_count {n r : ℕ} (hr : 0 < r) (hn : n ≤ r^3) :
    ∃ m, Attained n m ∧ m ≤ n * r + r^4 := by
  let f := fun x : Fin n => x.val / r
  let _ := blockMetric f
  refine ⟨#(lines (Fin n)), ⟨Fin n, inferInstance, blockMetric f, Fintype.card_fin n,
    ⟨1, by norm_num, ?_⟩, rfl⟩, ?_⟩
  · intro u v h
    change 1 ≤ blockDist f u v ∧ blockDist f u v ≤ 2 * 1
    unfold blockDist
    rw [ite_eq_right h]
    split <;> norm_num
  have bounded : ∀ x : Fin n, f x ∈ range (r^2) := by
    intro x
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hr).mpr
    exact x.isLt.trans_le (hn.trans (by rw [show 3 = 2 + 1 from rfl, pow_succ]))
  let A := pairs univ univ (fun x y : Fin n => f x = f y)
  have countA : #A ≤ n * r := by
    have h : #A ≤ #(univ : Finset (Fin n)) * r := by
      apply row_bound
      intro u _
      rw [← card_range r]
      apply card_le_card_of_injOn (fun x : Fin n => x.val % r)
      · exact fun x _ => mem_range.mpr (Nat.mod_lt x.val hr)
      · intro x hx y hy e
        have div : x.val / r = y.val / r := (mem_keep.mp hx).2.symm.trans (mem_keep.mp hy).2
        change x.val % r = y.val % r at e
        apply Fin.ext
        exact (Nat.div_add_mod x.val r).symm.trans (by rw [div, e, Nat.div_add_mod])
    simpa using h
  let C := A.image fun p => line p.1 p.2
  let B := (range (r^2) ×ˢ range (r^2)).image fun p =>
    {x : Fin n | f x = p.1 ∨ f x = p.2}
  have countC : #C ≤ n * r := card_image_le.trans countA
  have countB : #B ≤ r^4 := by
    apply card_image_le.trans
    rw [card_product, card_range]
    exact le_of_eq (by ring)
  apply le_trans _ (Nat.add_le_add countC countB)
  apply split_card
  intro L hL
  obtain ⟨⟨u, v⟩, _, rfl⟩ := mem_image.mp hL
  by_cases h : f u = f v
  · exact .inl (mem_image.mpr ⟨(u, v), mem_pairs.mpr ⟨mem_univ _, mem_univ _, h⟩, rfl⟩)
  · exact .inr (mem_image.mpr ⟨(f u, f v), mem_product.mpr ⟨bounded u, bounded v⟩,
      (across f u v h).symm⟩)

theorem upper {n : ℕ} (hn : 2 ≤ n) : ∃ m, Attained n m ∧ m^3 ≤ 18^3 * n^4 := by
  obtain ⟨r, hr, h, k⟩ := choose_scale (show 1 ≤ n by omega) (by decide : 0 < 3)
  obtain ⟨m, hm, mc⟩ := block_count hr h
  have mt : m ≤ 9 * n * r := by nlinarith only [mc, Nat.mul_le_mul_right r k]
  refine ⟨m, hm, ?_⟩
  calc
    m^3 ≤ (9 * n * r)^3 := Nat.pow_le_pow_left mt _
    _ = (9 * n)^3 * r^3 := mul_pow ..
    _ ≤ (9 * n)^3 * (2^3 * n) := Nat.mul_le_mul_left _ k
    _ = _ := by ring

/-- The actual minimum exists and has order n^(4/3), expressed without
fractional powers. No assertion of optimal constants is intended. -/
theorem sharp_order {n : ℕ} (hn : 2 ≤ n) :
    ∃ m, Attained n m ∧ (∀ k, Attained n k → m ≤ k) ∧
      n^4 ≤ 448^4 * m^3 ∧ m^3 ≤ 18^3 * n^4 := by
  obtain ⟨k, hk, hu⟩ := upper hn
  have ex : ∃ m, Attained n m := ⟨k, hk⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, fun _ => Nat.find_min' ex, ?_,
    (Nat.pow_le_pow_left (Nat.find_min' ex hk) 3).trans hu⟩
  obtain ⟨Y, fy, my, hy, ⟨δ, hd, h⟩, he⟩ := Nat.find_spec ex
  have lb := lower (X := Y) (hn.trans hy.ge) hd h
  rwa [hy, he] at lb

end MetricLines
