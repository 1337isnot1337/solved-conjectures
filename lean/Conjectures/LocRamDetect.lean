import Conjectures.LocRamDominate
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-!
# Short lists that detect large matchings

Random sublists of the vertex sets meet every large matching between two of
them. The four-way merge deletes the ends of the small matchings that remain.
-/

namespace LocRam

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- `M` is a set of pairs from `X × Y` satisfying `bad`, with distinct first and
distinct second coordinates. -/
structure IsMatching (bad : V → V → Prop) (X Y : Finset V) (M : Finset (V × V)) : Prop where
  sub : ∀ r ∈ M, r.1 ∈ X ∧ r.2 ∈ Y
  isBad : ∀ r ∈ M, bad r.1 r.2
  fst : ∀ r ∈ M, ∀ r' ∈ M, r.1 = r'.1 → r = r'
  snd : ∀ r ∈ M, ∀ r' ∈ M, r.2 = r'.2 → r = r'

/-- A largest matching meets every bad pair. -/
theorem exists_max_matching (bad : V → V → Prop) (X Y : Finset V) :
    ∃ M, IsMatching bad X Y M ∧ ∀ x ∈ X, ∀ y ∈ Y, bad x y →
      x ∈ M.image Prod.fst ∨ y ∈ M.image Prod.snd := by
  classical
  obtain ⟨M, hM, hmax⟩ := exists_max_image
    (univ.filter fun M : Finset (V × V) => IsMatching bad X Y M) card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by constructor <;> simp⟩⟩
  have hM := (mem_filter.mp hM).2
  refine ⟨M, hM, fun x hx y hy hb => ?_⟩
  by_contra! h
  have h1 (r) (hr : r ∈ M) : r.1 ≠ x := fun e => h.1 (mem_image.mpr ⟨r, hr, e⟩)
  have h2 (r) (hr : r ∈ M) : r.2 ≠ y := fun e => h.2 (mem_image.mpr ⟨r, hr, e⟩)
  have hn : (x, y) ∉ M := fun hr => h1 _ hr rfl
  have hM' : IsMatching bad X Y (insert (x, y) M) := by
    constructor
    · exact forall_mem_insert _ _ _ |>.mpr ⟨⟨hx, hy⟩, hM.sub⟩
    · exact forall_mem_insert _ _ _ |>.mpr ⟨hb, hM.isBad⟩
    · intro r hr r' hr' e
      rcases mem_insert.mp hr with rfl | hr <;> rcases mem_insert.mp hr' with rfl | hr'
      · rfl
      · exact absurd e.symm (h1 _ hr')
      · exact absurd e (h1 _ hr)
      · exact hM.fst _ hr _ hr' e
    · intro r hr r' hr' e
      rcases mem_insert.mp hr with rfl | hr <;> rcases mem_insert.mp hr' with rfl | hr'
      · rfl
      · exact absurd e.symm (h2 _ hr')
      · exact absurd e (h2 _ hr)
      · exact hM.snd _ hr _ hr' e
  have := hmax _ (mem_filter.mpr ⟨mem_univ _, hM'⟩)
  rw [card_insert_of_notMem hn] at this
  omega

/-- Lists of length at most `h` that meet all large matchings. -/
theorem detect (A : I → Finset V) {a m h : ℕ} (hA : ∀ i, #(A i) ≤ a)
    {bad : V → V → Prop} (M : I → I → Finset (V × V))
    (hM : ∀ i j, IsMatching bad (A i) (A j) (M i j)) {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (hz : Fintype.card I*(Real.exp (z*a)/2^(h+1))+
      (Fintype.card I:ℝ)^2*Real.exp (-(z^2*m)) < 1) :
    ∃ W : I → Finset V, (∀ i, W i ⊆ A i ∧ #(W i) ≤ h) ∧
      ∀ i j, i ≠ j → m ≤ #(M i j) → ∃ r ∈ M i j, r.1 ∈ W i ∧ r.2 ∈ W j := by
  classical
  let P : I × V → ℝ := fun _ => z
  let W (x : I × V → Bool) (i : I) : Finset V := (A i).filter fun v => x (i, v) = true
  let f₁ (i : I) (x : I × V → Bool) : ℝ := if h < #(W x i) then 1 else 0
  let f₂ (e : I × I) (x : I × V → Bool) : ℝ :=
    if e.1 ≠ e.2 ∧ m ≤ #(M e.1 e.2) ∧ ∀ r ∈ M e.1 e.2, ¬(r.1 ∈ W x e.1 ∧ r.2 ∈ W x e.2)
      then 1 else 0
  have f₁0 (i x) : 0 ≤ f₁ i x := by simp only [f₁]; split <;> norm_num
  have f₂0 (e x) : 0 ≤ f₂ e x := by simp only [f₂]; split <;> norm_num
  -- long lists are unlikely
  have h1 (i : I) : ex P (f₁ i) ≤ Real.exp (z*a)/2^(h+1) := by
    have e1 : ex P (fun x => ∏ v ∈ A i, if x (i, v) = true then (2:ℝ) else 1) = (1+z)^#(A i) := by
      rw [ex_prod_blocks (A i) (fun v => {(i, v)})]
      · rw [← prod_const]
        refine prod_congr rfl fun v _ => ?_
        have h2 := ex_bit (p := P) (i, v) fun b => if b = true then (2:ℝ) else 1
        rw [h2]; simp only [P, ite_true, Bool.false_eq_true, ite_false]; ring
      · intro v _ w _ hvw
        simpa using hvw
      · intro v _ x y hxy
        rw [hxy _ (mem_singleton_self _)]
    have e2 : ex P (fun x => 2^(h+1)*f₁ i x) ≤ (1+z)^#(A i) := by
      rw [← e1]
      refine ex_mono (fun _ => z0) (fun _ => z1) fun x => ?_
      rw [prod_ite, prod_const_one, mul_one, prod_const]
      simp only [f₁]
      split_ifs with hl
      · rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) hl
      · rw [mul_zero]; positivity
    rw [ex_mul_left] at e2
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine e2.trans ?_
    calc (1+z)^#(A i) ≤ (1+z)^a := pow_le_pow_right₀ (by linarith) (hA i)
      _ ≤ (Real.exp z)^a := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp z]) _
      _ = Real.exp (z*a) := by rw [← Real.exp_nat_mul, mul_comm]
  -- missing a large matching is unlikely
  have h2 (e : I × I) : ex P (f₂ e) ≤ Real.exp (-(z^2*m)) := by
    obtain ⟨i, j⟩ := e
    by_cases hij : i ≠ j ∧ m ≤ #(M i j)
    · have e0 (r : V × V) (hr : r ∈ M i j) : ex P (fun x =>
          if x (i, r.1) = true ∧ x (j, r.2) = true then (0:ℝ) else 1) = 1-z^2 := by
        have h3 := ex_cylinder (p := P) {(i, r.1), (j, r.2)} fun _ => true
        have hne : (i, r.1) ≠ (j, r.2) := fun h => hij.1 (congrArg Prod.fst h)
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ite_true] at h3
        have h4 : (fun x : I × V → Bool => if x (i, r.1) = true ∧ x (j, r.2) = true
            then (0:ℝ) else 1) =
            fun x => 1-if x (i, r.1) = true ∧ x (j, r.2) = true then (1:ℝ) else 0 := by
          funext x; split_ifs <;> norm_num
        rw [h4, ex_sub, ex_const, h3, prod_pair hne]; ring
      have e1 : ex P (fun x => ∏ r ∈ M i j,
          if x (i, r.1) = true ∧ x (j, r.2) = true then (0:ℝ) else 1) = (1-z^2)^#(M i j) := by
        rw [ex_prod_blocks (M i j) (fun r => {(i, r.1), (j, r.2)}), prod_congr rfl e0, prod_const]
        · intro r hr r' hr' hne
          rw [disjoint_left]
          intro k hk hk'
          simp only [mem_insert, mem_singleton] at hk hk'
          rcases hk with rfl | rfl <;> rcases hk' with hk | hk
          · exact hne ((hM i j).fst r hr r' hr' (Prod.mk.inj hk).2)
          · exact hij.1 (congrArg Prod.fst hk)
          · exact hij.1 (congrArg Prod.fst hk).symm
          · exact hne ((hM i j).snd r hr r' hr' (Prod.mk.inj hk).2)
        · intro r _ x y hxy
          rw [hxy (i, r.1) (by simp), hxy (j, r.2) (by simp)]
      refine (ex_mono (fun _ => z0) (fun _ => z1) (g := fun x => ∏ r ∈ M i j,
          if x (i, r.1) = true ∧ x (j, r.2) = true then (0:ℝ) else 1) fun x => ?_).trans ?_
      · simp only [f₂]
        split_ifs with h3
        · refine (prod_eq_one fun r hr => ite_eq_right fun h4 => h3.2.2 r hr ?_).ge
          exact ⟨mem_filter.mpr ⟨((hM i j).sub r hr).1, h4.1⟩,
            mem_filter.mpr ⟨((hM i j).sub r hr).2, h4.2⟩⟩
        · exact prod_nonneg fun r _ => by split <;> norm_num
      · rw [e1]
        have hz2 : z^2 ≤ 1 := pow_le_one₀ z0 z1
        calc (1-z^2)^#(M i j) ≤ (1-z^2)^m :=
              pow_le_pow_of_le_one (by linarith) (by linarith [sq_nonneg z]) hij.2
          _ ≤ (Real.exp (-z^2))^m := pow_le_pow_left₀ (by linarith)
              (by linarith [Real.add_one_le_exp (-z^2)]) _
          _ = Real.exp (-(z^2*m)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    · have : f₂ (i, j) = fun _ => 0 := by
        funext x; exact ite_eq_right fun h3 => hij ⟨h3.1, h3.2.1⟩
      rw [this, ex_const]; positivity
  obtain ⟨x, hx⟩ : ∃ x, ∑ i, f₁ i x+∑ e, f₂ e x < 1 := by
    refine exists_lt_of_ex (p := P) (fun _ => z0) (fun _ => z1) ?_
    rw [ex_add, ex_sum, ex_sum]
    refine lt_of_le_of_lt (add_le_add (sum_le_sum fun i _ => h1 i) (sum_le_sum fun e _ => h2 e)) ?_
    simpa [Fintype.card_prod, sq] using hz
  have s1 := sum_nonneg fun i (_ : i ∈ univ) => f₁0 i x
  have s2 := sum_nonneg fun e (_ : e ∈ univ) => f₂0 e x
  refine ⟨W x, fun i => ⟨filter_subset _ _, ?_⟩, fun i j hij hm => ?_⟩
  · by_contra! hl
    have h3 := single_le_sum (fun i _ => f₁0 i x) (mem_univ i)
    have : f₁ i x = 1 := ite_eq_left hl
    linarith
  · by_contra! hl
    have h3 := single_le_sum (fun e _ => f₂0 e x) (mem_univ (i, j))
    have : f₂ (i, j) x = 1 := ite_eq_left ⟨hij, hm, fun r hr h => hl r hr h.1 h.2⟩
    linarith

end LocRam
