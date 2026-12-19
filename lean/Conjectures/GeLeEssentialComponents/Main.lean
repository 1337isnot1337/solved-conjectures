import Conjectures.GeLeEssentialComponents.Coordinates

/-!
# One set that resists every finitely generated polynomial semigroup

The witness, its density and the expansion estimate (`polynomial.md`, sections *A ball with
small total expansion* and *One infinite witness*), for the truncated sumsets `A_n + H_n` of
Ge and Lê.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GeLeEssentialComponents

open Polynomial Finset Filter Topology

attribute [local instance 10] Classical.propDecidable

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

variable (F) in
/-- The polynomials of degree less than `n` (Ge–Lê's `G_n`). -/
def V (n : ℕ) : Set F[X] := {x | x.degree < n}

theorem coe_Vfin (n : ℕ) : (Vfin F n : Set F[X]) = V F n := by
  ext x; simp [V, mem_Vfin]

/-- Sums of at most `k` members of `S`. -/
def sumsUpTo (k : ℕ) (S : Set F[X]) : Set F[X] :=
  {h | ∃ m ≤ k, ∃ f : Fin m → F[X], (∀ l, f l ∈ S) ∧ h = ∑ l, f l}

variable (F) in
/-- The witness: a nonzero `x` of height `l = deg x + 1` belongs to `A` exactly when its
first `l` transformed coordinates have at most `rad l` nonzero entries. -/
def witness (α : ℝ) : Set F[X] :=
  {x | x ≠ 0 ∧ W F (x.natDegree + 1) x ≤ rad F α (x.natDegree + 1)}

variable (F) in
/-- `A_n` as a finset. -/
noncomputable def Afin (α : ℝ) (n : ℕ) : Finset F[X] := (Vfin F n).filter (· ∈ witness F α)

theorem coe_Afin (α : ℝ) (n : ℕ) : (Afin F α n : Set F[X]) = witness F α ∩ V F n := by
  ext x; simp [Afin, mem_Vfin, V, and_comm]

theorem card_W_le (n r : ℕ) : #{x ∈ Vfin F n | W F n x ≤ r} = ball F n r := by
  have := card_Vfin_filter_Φ (F := F) n (fun z => wt z ≤ r)
  simp only [wt_Φ] at this
  rw [this]; rfl

theorem card_W_add_le (n r g : ℕ) :
    #{x ∈ Vfin F n | W F n x + g ≤ r} = #{z : Fin n → F | wt z + g ≤ r} := by
  have := card_Vfin_filter_Φ (F := F) n (fun z => wt z + g ≤ r)
  simp only [wt_Φ] at this
  exact this

theorem natDegree_lt_of_mem_V {n : ℕ} {x : F[X]} (hx : x.degree < n) (h0 : x ≠ 0) :
    x.natDegree < n := (natDegree_lt_iff_degree_lt h0).mpr hx

/-- Members of `A_n` outside `V_{n-g}` lie in the ball of radius `rad n + g`. -/
theorem witness_W_le {α : ℝ} (hα : α ≤ 1) {n g : ℕ} {x : F[X]} (hx : x.degree < n)
    (hA : x ∈ witness F α) (hxg : ¬ x.degree < ((n - g : ℕ) : WithBot ℕ)) :
    W F n x ≤ rad F α n + g := by
  obtain ⟨h0, hW⟩ := hA
  set l := x.natDegree + 1
  have hl : l ≤ n := natDegree_lt_of_mem_V hx h0
  have hlg : n - g < l := by
    by_contra h; push Not at h
    apply hxg
    rw [degree_eq_natDegree h0]
    exact_mod_cast (show x.natDegree < n - g by omega)
  have h1 := W_le_add (F := F) hl x
  have h2 := rad_mono (F := F) hα hl
  omega

/-- Points outside `V_{n-g}` in the ball of radius `rad n - g` belong to `A`. -/
theorem mem_witness_of {α : ℝ} (hα : α ≤ 1) {n g : ℕ} {x : F[X]} (hx : x.degree < n)
    (hxg : ¬ x.degree < ((n - g : ℕ) : WithBot ℕ)) (hW : W F n x + g ≤ rad F α n) :
    x ∈ witness F α := by
  have h0 : x ≠ 0 := by rintro rfl; exact hxg (by simp)
  refine ⟨h0, ?_⟩
  set l := x.natDegree + 1
  have hl : l ≤ n := natDegree_lt_of_mem_V hx h0
  have hlg : n - g < l := by
    by_contra h; push Not at h
    apply hxg
    rw [degree_eq_natDegree h0]
    exact_mod_cast (show x.natDegree < n - g by omega)
  have h1 := W_mono (F := F) hl x
  have h2 := rad_le_add (F := F) hα hl
  omega

theorem card_Afin_le {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1) (n g : ℕ) :
    (#(Afin F α n) : ℝ) ≤ α * (Fintype.card F : ℝ) ^ n + (g + 1) * atomBd F n +
      (Fintype.card F : ℝ) ^ (n - g) := by
  have hsub : Afin F α n ⊆ (Vfin F n).filter (fun x => W F n x ≤ rad F α n + g) ∪ Vfin F (n - g) := by
    intro x hx
    rw [Afin, mem_filter] at hx
    rw [mem_union, mem_filter, mem_Vfin, mem_Vfin]
    by_cases hxg : x.degree < ((n - g : ℕ) : WithBot ℕ)
    · right; exact hxg
    · left; exact ⟨mem_Vfin.mp hx.1, witness_W_le hα (mem_Vfin.mp hx.1) hx.2 hxg⟩
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_W_le, card_Vfin] at h1
  have h1' : (#(Afin F α n) : ℝ) ≤ ball F n (rad F α n + g) + (Fintype.card F : ℝ) ^ (n - g) := by
    exact_mod_cast h1
  have h2 := ball_add_le (F := F) n (rad F α n) g
  have h3 := ball_rad_le (F := F) hα0 n
  nlinarith [atomBd_nonneg (F := F) n]

theorem card_Afin_ge {α : ℝ} (hα : α ≤ 1) (n g : ℕ) :
    α * (Fintype.card F : ℝ) ^ n - g * atomBd F n - (Fintype.card F : ℝ) ^ (n - g) ≤
      (#(Afin F α n) : ℝ) := by
  have hsub : (Vfin F n).filter (fun x => W F n x + g ≤ rad F α n) ⊆ Afin F α n ∪ Vfin F (n - g) := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_union, Afin, mem_filter]
    by_cases hxg : x.degree < ((n - g : ℕ) : WithBot ℕ)
    · right; exact mem_Vfin.mpr hxg
    · left; exact ⟨hx.1, mem_witness_of hα (mem_Vfin.mp hx.1) hxg hx.2⟩
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_W_add_le, card_Vfin] at h1
  have h1' : (#{z : Fin n → F | wt z + g ≤ rad F α n} : ℝ) ≤
      #(Afin F α n) + (Fintype.card F : ℝ) ^ (n - g) := by exact_mod_cast h1
  have h2 := ball_le_sub (F := F) n (rad F α n) g
  have h3 := rad_spec (F := F) hα n
  linarith

/-! ### The expansion estimate -/

open Pointwise

theorem Φ_sum {ι : Type*} (s : Finset ι) (f : ι → F[X]) (n : ℕ) :
    Φ F n (∑ l ∈ s, f l) = ∑ l ∈ s, Φ F n (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Φ_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Φ_add, ih]

variable (F) in
/-- Projections of sums of `k` shifts of type `i`. -/
noncomputable def Uset (i k n : ℕ) : Finset (Fin n → F) :=
  (Fintype.piFinset (fun _ : Fin k => projSet F i n)).image fun f => ∑ l, f l

theorem zero_mem_projSet (i n : ℕ) (hn : 1 ≤ n) : (0 : Fin n → F) ∈ projSet F i n := by
  have := Φ_shift_mem (F := F) i n hn 0 0 (fun _ => 0)
  have h0 : shiftPoly (0 : F) 0 (fun _ : Gen F i => 0) = 0 := by simp [shiftPoly]
  rwa [h0, Φ_zero] at this

theorem Φ_mem_Uset {i k n : ℕ} (hn : 1 ≤ n) {h : F[X]} (hh : h ∈ sumsUpTo k (Sset F i)) :
    Φ F n h ∈ Uset F i k n := by
  obtain ⟨m, hm, f, hf, rfl⟩ := hh
  set g : ℕ → (Fin n → F) := fun j => if hj : j < m then Φ F n (f ⟨j, hj⟩) else 0
  unfold Uset
  rw [mem_image]
  refine ⟨fun l => g l.1, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro l
    simp only [g]
    split_ifs with hj
    · obtain ⟨c0, a, b, hb⟩ := hf ⟨l.1, hj⟩
      rw [hb]; exact Φ_shift_mem i n hn c0 a b
    · exact zero_mem_projSet i n hn
  · rw [Φ_sum, Fin.sum_univ_eq_sum_range (fun j => g j) k]
    rw [← sum_subset (range_subset_range.mpr hm)]
    · rw [← Fin.sum_univ_eq_sum_range (fun j => g j) m]
      apply sum_congr rfl
      intro l _
      simp [g, l.2]
    · intro j _ hj
      simp only [mem_range, not_lt] at hj
      simp [g, show ¬ j < m by omega]

theorem card_Uset_le (i k n : ℕ) (hn : 1 ≤ n) :
    #(Uset F i k n) ≤ ((Fintype.card F * n) ^ (Ngen F i + 1)) ^ k := by
  unfold Uset
  refine card_image_le.trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left (card_projSet i n hn) k

theorem wt_Uset_le {i k n : ℕ} {K η : ℝ}
    (hsp : ∀ (c0 : F) (a : ℕ) (b : Gen F i → ℕ), (W F n (shiftPoly c0 a b) : ℝ) ≤ K * (n : ℝ) ^ (1 - η))
    {u : Fin n → F} (hu : u ∈ Uset F i k n) : (wt u : ℝ) ≤ k * (K * (n : ℝ) ^ (1 - η)) := by
  unfold Uset at hu
  rw [mem_image] at hu
  obtain ⟨f, hf, rfl⟩ := hu
  rw [Fintype.mem_piFinset] at hf
  have h1 : (wt (∑ l, f l) : ℝ) ≤ ∑ l, (wt (f l) : ℝ) := by exact_mod_cast wt_sum_le _ _
  refine h1.trans ?_
  have : ∀ l, (wt (f l) : ℝ) ≤ K * (n : ℝ) ^ (1 - η) := by
    intro l
    have := hf l
    unfold projSet at this
    rw [mem_image] at this
    obtain ⟨p, _, hp⟩ := this
    rw [← hp, wt_Φ]
    exact hsp _ _ _
  calc ∑ l, (wt (f l) : ℝ) ≤ ∑ _l : Fin k, K * (n : ℝ) ^ (1 - η) := sum_le_sum fun l _ => this l
    _ = k * (K * (n : ℝ) ^ (1 - η)) := by simp

variable (F) in
/-- `H_n` as a finset. -/
noncomputable def Hfin (H : Set F[X]) (n : ℕ) : Finset F[X] := (Vfin F n).filter (· ∈ H)

theorem card_Hfin_le {i k n : ℕ} (hn : 1 ≤ n) {H : Set F[X]} (hH : H ⊆ sumsUpTo k (Sset F i)) :
    #(Hfin F H n) ≤ #(Uset F i k n) := by
  apply card_le_card_of_injOn (Φ F n)
  · intro h hh
    rw [mem_coe, Hfin, mem_filter] at hh
    exact Φ_mem_Uset hn (hH hh.2)
  · intro x hx y hy hxy
    rw [mem_coe, Hfin, mem_filter, mem_Vfin] at hx hy
    exact Φ_injOn n hx.1 hy.1 hxy

/-- **The combined expansion bound** (inequality (3) and the three cases of the written
proof, for the truncated sumset). -/
theorem card_sum_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {i k n : ℕ} (hn : 1 ≤ n)
    {H : Set F[X]} (hH : H ⊆ sumsUpTo k (Sset F i)) (g D s : ℕ) (hs : 0 < s) (hD : 0 < D)
    (hwt : ∀ u ∈ Uset F i k n, wt u ≤ s) :
    (#(Afin F α n + Hfin F H n) : ℝ) ≤ α * (Fintype.card F : ℝ) ^ n + (g + D + 1) * atomBd F n +
      #(Uset F i k n) * ((Fintype.card F : ℝ) ^ n * Real.exp (-((D : ℝ) ^ 2) / (2 * s))) +
      #(Uset F i k n) * (Fintype.card F : ℝ) ^ (n - g) := by
  set T1 := (Vfin F n).filter (fun y => W F n y ≤ rad F α n + g + D)
  set T2 := (Uset F i k n).biUnion
    (fun u => (Vfin F n).filter (fun y => wt (Φ F n y - u) + D < wt (Φ F n y)))
  set T3 := (Vfin F (n - g) ×ˢ Hfin F H n).image (fun p => p.1 + p.2)
  have hsub : Afin F α n + Hfin F H n ⊆ T1 ∪ T2 ∪ T3 := by
    intro y hy
    rw [Finset.mem_add] at hy
    obtain ⟨x, hx, h, hh, rfl⟩ := hy
    have hx' := mem_filter.mp hx
    have hh' := mem_filter.mp hh
    by_cases hxg : x.degree < ((n - g : ℕ) : WithBot ℕ)
    · apply mem_union_right
      rw [mem_image]
      exact ⟨(x, h), mem_product.mpr ⟨mem_Vfin.mpr hxg, hh⟩, rfl⟩
    · have hW := witness_W_le hα1 (mem_Vfin.mp hx'.1) hx'.2 hxg
      have hy : x + h ∈ Vfin F n :=
        mem_Vfin.mpr ((degree_add_le _ _).trans_lt (max_lt (mem_Vfin.mp hx'.1) (mem_Vfin.mp hh'.1)))
      apply mem_union_left
      by_cases h1 : W F n (x + h) ≤ rad F α n + g + D
      · exact mem_union_left _ (mem_filter.mpr ⟨hy, h1⟩)
      · apply mem_union_right
        rw [mem_biUnion]
        refine ⟨Φ F n h, Φ_mem_Uset hn (hH hh'.2), mem_filter.mpr ⟨hy, ?_⟩⟩
        rw [Φ_add, add_sub_cancel_right, wt_Φ, ← Φ_add, wt_Φ]
        omega
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hT1 : #T1 = ball F n (rad F α n + g + D) := card_W_le n _
  have hT2 : (#T2 : ℝ) ≤ #(Uset F i k n) *
      ((Fintype.card F : ℝ) ^ n * Real.exp (-((D : ℝ) ^ 2) / (2 * s))) := by
    have h1 : #T2 ≤ ∑ u ∈ Uset F i k n,
        #((Vfin F n).filter (fun y => wt (Φ F n y - u) + D < wt (Φ F n y))) := card_biUnion_le
    have h2 : ∀ u ∈ Uset F i k n,
        (#((Vfin F n).filter (fun y => wt (Φ F n y - u) + D < wt (Φ F n y))) : ℝ) ≤
          (Fintype.card F : ℝ) ^ n * Real.exp (-((D : ℝ) ^ 2) / (2 * s)) := by
      intro u hu
      have e1 := card_Vfin_filter_Φ (F := F) n (fun z => wt (z - u) + D < wt z)
      have e2 := hoeffding u s hs (hwt u hu) D (by exact_mod_cast hD)
      have e3 : (#{z : Fin n → F | wt (z - u) + D < wt z} : ℝ) =
          #{z : Fin n → F | (wt (z - u) : ℝ) + D < wt z} := by
        congr 2; ext z; simp only [mem_filter, mem_univ, true_and]; norm_cast
      rw [e1, e3]; exact e2
    calc (#T2 : ℝ) ≤ ∑ u ∈ Uset F i k n,
          (#((Vfin F n).filter (fun y => wt (Φ F n y - u) + D < wt (Φ F n y))) : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ _u ∈ Uset F i k n, (Fintype.card F : ℝ) ^ n * Real.exp (-((D : ℝ) ^ 2) / (2 * s)) :=
          sum_le_sum h2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hT3 : (#T3 : ℝ) ≤ #(Uset F i k n) * (Fintype.card F : ℝ) ^ (n - g) := by
    have h1 : #T3 ≤ Fintype.card F ^ (n - g) * #(Hfin F H n) := by
      refine card_image_le.trans ?_
      rw [card_product, card_Vfin]
    have h2 := card_Hfin_le (F := F) hn hH (n := n)
    have : #T3 ≤ #(Uset F i k n) * Fintype.card F ^ (n - g) := by
      calc #T3 ≤ Fintype.card F ^ (n - g) * #(Hfin F H n) := h1
        _ ≤ Fintype.card F ^ (n - g) * #(Uset F i k n) := Nat.mul_le_mul_left _ h2
        _ = _ := mul_comm _ _
    exact_mod_cast this
  have hb1 := ball_add_le (F := F) n (rad F α n) (g + D)
  have hb2 := ball_rad_le (F := F) hα0 n
  have hc' : (#(Afin F α n + Hfin F H n) : ℝ) ≤ #T1 + #T2 + #T3 := by exact_mod_cast hc
  rw [hT1, show rad F α n + g + D = rad F α n + (g + D) by ring] at hc'
  push_cast at hb1
  nlinarith [atomBd_nonneg (F := F) n]

end GeLeEssentialComponents
