import Conjectures.Erdos84CycleSets.Count
import Conjectures.Erdos84CycleSets.KatzTao
import Conjectures.Erdos84CycleSets.Savings
import Conjectures.Erdos84CycleSets.Scales
import Mathlib.Data.Fintype.Powerset

/-!
# Most sets have few rich lengths

Section 2 of `POWER.md`. All but a few subsets of `{1, …, n}` have at most `q ^ β` rich elements.
-/

set_option linter.style.header false

open Finset Filter

namespace Erdos84CycleSets

/-! ### Entries with many representations -/

/-- The sum of any `s` submultisets of `E` is the sum of one submultiset of `D`. -/
private def Covers (s : ℕ) (D E : Multiset ℕ) : Prop :=
  ∀ g : ℕ → Multiset ℕ, (∀ i, g i ≤ E) → ∃ D' ≤ D, D'.sum = ∑ i ∈ range s, (g i).sum

private lemma Covers.two_mul {s : ℕ} {D E E' : Multiset ℕ} (h : Covers s D E) (h' : Covers 2 E E') :
    Covers (2 * s) D E' := by
  intro g hg
  have h1 : ∀ i, ∃ B ≤ E, B.sum = (g (2 * i)).sum + (g (2 * i + 1)).sum := by
    intro i
    obtain ⟨B, hB, h2⟩ := h' (fun j => g (2 * i + j)) fun j => hg _
    exact ⟨B, hB, by simpa [sum_range_succ] using h2⟩
  choose B hB h2 using h1
  obtain ⟨D', h3, h4⟩ := h B hB
  refine ⟨D', h3, h4.trans ?_⟩
  clear h3 h4
  induction s with
  | zero => simp
  | succ s ih =>
    have h5 : Covers s D E := by
      intro g' hg'
      obtain ⟨D', h6, h7⟩ := h (fun i => if i < s then g' i else 0) fun i => by
        split_ifs
        · exact hg' i
        · exact Multiset.zero_le _
      refine ⟨D', h6, h7.trans ?_⟩
      rw [sum_range_succ]
      simp only [lt_self_iff_false, ite_false, Multiset.sum_zero, add_zero]
      exact sum_congr rfl fun i hi => by rw [mem_range] at hi; simp [hi]
    rw [sum_range_succ, ih h5, h2, show 2 * (s + 1) = 2 * s + 1 + 1 by ring, sum_range_succ,
      sum_range_succ]
    ring

/-- A multiset with many elements and a small sum contains two disjoint nonempty submultisets with
equal sums. -/
private lemma exists_equal_sums {D : Multiset ℕ} {n u : ℕ} (hpos : ∀ x ∈ D, 0 < x)
    (hsum : D.sum ≤ n) (hcard : D.card = u) (hu : n + 1 < 2 ^ u) :
    ∃ A₁ A₂ : Multiset ℕ, A₁ + A₂ ≤ D ∧ A₁.sum = A₂.sum ∧ 0 < A₁.sum := by
  classical
  obtain ⟨l, rfl⟩ := Quot.exists_rep D
  change (Multiset.card (l : Multiset ℕ)) = u at hcard
  rw [Multiset.coe_card] at hcard
  subst hcard
  set x : Fin l.length → ℕ := fun i => l.get i with hx
  have hl : (univ : Finset (Fin l.length)).val.map x = (l : Multiset ℕ) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  change ∀ y ∈ (l : Multiset ℕ), 0 < y at hpos
  change (l : Multiset ℕ).sum ≤ n at hsum
  change ∃ A₁ A₂ : Multiset ℕ, A₁ + A₂ ≤ (l : Multiset ℕ) ∧ A₁.sum = A₂.sum ∧ 0 < A₁.sum
  have hxp : ∀ i, 0 < x i := fun i => hpos _ (by rw [← hl]; exact Multiset.mem_map_of_mem _ (mem_univ_val i))
  have hS : ∑ i, x i ≤ n := by
    have : ∑ i, x i = (l : Multiset ℕ).sum := by rw [← hl]; rfl
    omega
  obtain ⟨I, -, I', -, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (univ : Finset (Finset (Fin l.length)))) (t := range (n + 1))
    (f := fun I => ∑ i ∈ I, x i) (by
      rw [card_range, card_univ, Fintype.card_finset, Fintype.card_fin]; exact hu) fun I _ => by
      rw [coe_range, Set.mem_Iio]
      have := sum_le_sum_of_subset (f := x) (subset_univ I)
      change ∑ i ∈ I, x i < n + 1
      omega
  have h1 : ∑ i ∈ I \ I', x i = ∑ i ∈ I' \ I, x i := sum_sdiff_eq_sum_sdiff_iff.2 he
  have hmap : ∀ A B : Finset (Fin l.length), Disjoint A B →
      A.val.map x + B.val.map x ≤ (l : Multiset ℕ) := by
    intro A B hAB
    rw [← Multiset.map_add, ← hl]
    refine Multiset.map_le_map ?_
    rw [← disjUnion_val A B hAB]
    exact val_le_iff.2 (subset_univ _)
  refine ⟨(I \ I').val.map x, (I' \ I).val.map x, hmap _ _ disjoint_sdiff_sdiff, h1, ?_⟩
  change 0 < ∑ i ∈ I \ I', x i
  by_contra! h4
  have h5 : ∀ A : Finset (Fin l.length), ∑ i ∈ A, x i ≤ 0 → A = ∅ := by
    intro A hA
    by_contra hA'
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hA'
    have := single_le_sum (f := x) (fun _ _ => Nat.zero_le _) hi
    have := hxp i
    omega
  have h6 := h5 _ h4
  have h7 := h5 _ (h1 ▸ h4)
  rw [sdiff_eq_empty_iff_subset] at h6 h7
  exact hne (subset_antisymm h6 h7)

private lemma le_add_split' {D D₁ D₂ : Multiset ℕ} (h : D ≤ D₁ + D₂) :
    ∃ E₁ ≤ D₁, ∃ E₂ ≤ D₂, D = E₁ + E₂ :=
  ⟨D ∩ D₁, Multiset.inter_le_right, D - D₁, Multiset.sub_le_iff_le_add'.2 h, by
    rw [add_comm, Multiset.sub_add_inter]⟩

private lemma exists_le_card {D : Multiset ℕ} {u : ℕ} (h : u ≤ D.card) :
    ∃ B ≤ D, B.card = u := by
  have h1 : 0 < (Multiset.powersetCard u D).card := by
    rw [Multiset.card_powersetCard]; exact Nat.choose_pos h
  obtain ⟨B, hB⟩ := Multiset.card_pos_iff_exists_mem.1 h1
  exact ⟨B, Multiset.mem_powersetCard.1 hB⟩

/-- One round of collapsing blocks. -/
private lemma exists_collapse {n u : ℕ} (hu : n + 1 < 2 ^ u) :
    ∀ (x : ℕ) (D : Multiset ℕ), (∀ y ∈ D, 0 < y) → D.sum ≤ n → x * u ≤ D.card →
      ∃ E : Multiset ℕ, E.card = x ∧ (∀ y ∈ E, 0 < y) ∧ Covers 2 D E := by
  intro x
  induction x with
  | zero =>
    intro D _ _ _
    refine ⟨0, rfl, by simp, fun g hg => ⟨0, Multiset.zero_le _, ?_⟩⟩
    have : ∀ i, g i = 0 := fun i => Multiset.le_zero.1 (hg i)
    simp [this]
  | succ x ih =>
    intro D hpos hsum hcard
    obtain ⟨B, hB, hBc⟩ := exists_le_card (D := D) (u := u) (by nlinarith)
    obtain ⟨D₁, rfl⟩ := Multiset.le_iff_exists_add.1 hB
    rw [Multiset.sum_add] at hsum
    rw [Multiset.card_add, hBc] at hcard
    obtain ⟨A₁, A₂, hA, hAs, hA0⟩ := exists_equal_sums (n := n)
      (fun y hy => hpos y (Multiset.mem_add.2 (.inl hy))) (by omega) hBc hu
    obtain ⟨E, hE, hEp, hc⟩ := ih D₁ (fun y hy => hpos y (Multiset.mem_add.2 (.inr hy)))
      (by omega) (by rw [Nat.succ_mul] at hcard; omega)
    refine ⟨{A₁.sum} + E, by simp [hE, add_comm], fun y hy => ?_, fun g hg => ?_⟩
    · rcases Multiset.mem_add.1 hy with h | h
      · rw [Multiset.mem_singleton] at h; omega
      · exact hEp y h
    · have h1 : ∀ i, ∃ P ≤ ({A₁.sum} : Multiset ℕ), ∃ R ≤ E, g i = P + R := fun i =>
        le_add_split' (hg i)
      choose P hP R hR h2 using h1
      obtain ⟨D', h3, h4⟩ := hc R hR
      have h5 : ∀ i (A : Multiset ℕ), A.sum = A₁.sum → ∃ A' ≤ A, A'.sum = (P i).sum := by
        intro i A h6
        rcases Multiset.le_singleton.1 (hP i) with h7 | h7
        · exact ⟨0, Multiset.zero_le _, by rw [h7]⟩
        · exact ⟨A, le_rfl, by rw [h7, h6, Multiset.sum_singleton]⟩
      obtain ⟨Q₁, h6, h7⟩ := h5 0 A₁ rfl
      obtain ⟨Q₂, h8, h9⟩ := h5 1 A₂ hAs.symm
      refine ⟨Q₁ + Q₂ + D', add_le_add ((add_le_add h6 h8).trans hA) h3, ?_⟩
      simp only [sum_range_succ, range_zero, sum_empty, zero_add] at h4 ⊢
      rw [Multiset.sum_add, Multiset.sum_add, h7, h9, h4, h2 0, h2 1, Multiset.sum_add,
        Multiset.sum_add]
      ring

/-- After `a` rounds every entry has `2 ^ a` independent representations. -/
private lemma exists_rounds {n u : ℕ} (hu : n + 1 < 2 ^ u) {D : Multiset ℕ} (hpos : ∀ y ∈ D, 0 < y)
    (hsum : D.sum ≤ n) : ∀ (a t : ℕ), t * u ^ a ≤ D.card →
      ∃ E : Multiset ℕ, t ≤ E.card ∧ (∀ y ∈ E, 0 < y) ∧ Covers (2 ^ a) D E := by
  intro a
  induction a with
  | zero =>
    intro t ht
    exact ⟨D, by simpa using ht, hpos, fun g hg => ⟨g 0, hg 0, by simp⟩⟩
  | succ a ih =>
    intro t ht
    obtain ⟨E, h1, h2, h3⟩ := ih (t * u) (by rw [mul_assoc, ← pow_succ']; exact ht)
    have hEs : E.sum ≤ n := by
      obtain ⟨D', h4, h5⟩ := h3 (fun i => if i = 0 then E else 0) fun i => by
        split_ifs
        · exact le_rfl
        · exact Multiset.zero_le _
      have h6 : E.sum ≤ ∑ i ∈ range (2 ^ a), (if i = 0 then E else 0).sum := by
        have := single_le_sum (f := fun i => (if i = 0 then E else 0).sum)
          (fun _ _ => Nat.zero_le _) (mem_range.2 (show 0 < 2 ^ a by positivity))
        simpa using this
      have h7 := le_sum_of_mem_subsetSums ⟨D', h4, rfl⟩
      omega
    obtain ⟨E', h4, h5, h6⟩ := exists_collapse hu t E h2 hEs h1
    exact ⟨E', h4.ge, h5, by rw [pow_succ']; exact h3.two_mul h6⟩

/-- The positive subset sums of a multiset. -/
noncomputable def posSums (M : Multiset ℕ) : Finset ℕ := (subsetSums_finite M).toFinset.erase 0

lemma mem_posSums {M : Multiset ℕ} {d : ℕ} : d ∈ posSums M ↔ 0 < d ∧ d ∈ subsetSums M := by
  simp [posSums, Nat.pos_iff_ne_zero]

private lemma card_posSums (M : Multiset ℕ) : #(posSums M) + 1 = (subsetSums M).ncard := by
  rw [Set.ncard_eq_toFinset_card _ (subsetSums_finite M), posSums]
  exact card_erase_add_one (by simpa using ⟨0, Multiset.zero_le _, rfl⟩)

/-- A submultiset with few distinct values and many subset sums. -/
private lemma exists_short {E : Multiset ℕ} {t : ℕ} (hpos : ∀ y ∈ E, 0 < y) (ht : t ≤ E.card) :
    ∃ M ≤ E, #M.toFinset ≤ ⌈3 * √(t : ℝ)⌉₊ ∧ t ≤ #(posSums M) := by
  by_cases hc : #E.toFinset ≤ ⌈3 * √(t : ℝ)⌉₊
  · refine ⟨E, le_rfl, hc, ?_⟩
    have := card_lt_subsetSums E hpos
    have := card_posSums E
    omega
  · push Not at hc
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hc.le
    have h1 : S.val ≤ E := (Multiset.le_iff_subset S.nodup).2 fun x hx =>
      Multiset.mem_toFinset.1 (hS hx)
    refine ⟨S.val, h1, by rw [val_toFinset, hSc], ?_⟩
    have h2 := sq_le_subsetSums S fun x hx => hpos x (Multiset.mem_of_le h1 hx)
    have h3 := card_posSums S.val
    have h4 : (3 * √(t : ℝ)) ≤ #S := hSc ▸ Nat.le_ceil _
    have h5 : (9 * t : ℝ) ≤ #S ^ 2 := by
      have h6 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)
      have h7 := Real.sqrt_nonneg (t : ℝ)
      nlinarith
    have h6 : 9 * t ≤ #S ^ 2 := by exact_mod_cast h5
    nlinarith

/-- The short description attached to a rich length. -/
private lemma exists_description {S : Set ℕ} {n u r a t m : ℕ} (hu : n + 1 < 2 ^ u) (hm : m ≤ n)
    (hr : t * u ^ a ≤ r) (h : Rich S r m) :
    ∃ M ∈ fewValues n ⌈3 * √(t : ℝ)⌉₊, t ≤ #(posSums M) ∧
      ∀ d ∈ posSums M, ∀ j ≤ 2 ^ a, j * d ≤ m ∧ m - j * d ∈ S := by
  obtain ⟨D, hD, hpos, hsub⟩ := h
  have hsum : D.sum ≤ n := by obtain ⟨x, -, h1⟩ := hsub D le_rfl; omega
  obtain ⟨E, h1, h2, h3⟩ := exists_rounds hu hpos hsum a t (hD ▸ hr)
  obtain ⟨M, h4, h5, h6⟩ := exists_short h2 h1
  have h7 : ∀ d ∈ subsetSums M, ∀ j ≤ 2 ^ a, j * d ≤ m ∧ m - j * d ∈ S := by
    rintro d ⟨I, hI, rfl⟩ j hj
    obtain ⟨D', h8, h9⟩ := h3 (fun i => if i < j then I else 0) fun i => by
      split_ifs
      · exact hI.trans h4
      · exact Multiset.zero_le _
    have h10 : D'.sum = j * I.sum := by
      rw [h9]
      have : ∀ i, (if i < j then I else 0).sum = if i < j then I.sum else 0 := fun i => by
        split_ifs <;> simp
      simp_rw [this]
      rw [← sum_filter, sum_const, smul_eq_mul]
      congr 1
      have : (range (2 ^ a)).filter (fun i => i < j) = range j := by
        ext i; simp only [mem_filter, mem_range]; omega
      rw [this, card_range]
    obtain ⟨x, hx, h11⟩ := hsub D' h8
    rw [h10] at h11
    exact ⟨by omega, by rwa [show m - j * I.sum = x by omega]⟩
  refine ⟨M, mem_fewValues (fun y hy => h2 y (Multiset.mem_of_le h4 hy)) ?_ h5, h6, fun d hd =>
    h7 d (mem_posSums.1 hd).2⟩
  have := (h7 M.sum ⟨M, le_rfl, rfl⟩ 1 Nat.one_le_two_pow).1
  omega

/-! ### One small common subset -/

/-- Either a union of few members contains `q` elements of `S`, or a subset with fewer than `q`
elements nearly contains every member inside `S`. -/
private lemma exists_union_or_stuck (𝒵 : Finset (Finset ℕ)) (S : Finset ℕ) {b q s : ℕ}
    (hs : q ≤ s * b) : (∃ Y ∈ unions 𝒵 s, Y ⊆ S ∧ q ≤ #Y) ∨
      ∃ Y ⊆ S, #Y < q ∧ ∀ Z ∈ 𝒵, Z ⊆ S → #(Z \ Y) < b := by
  by_contra! hcon
  obtain ⟨h1, h2⟩ := hcon
  have key : ∀ i ≤ s, ∃ Y ∈ unions 𝒵 i, Y ⊆ S ∧ i * b ≤ #Y := by
    intro i
    induction i with
    | zero => intro _; exact ⟨∅, by simp [unions], empty_subset _, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨Y, h3, h4, h5⟩ := ih (by omega)
      obtain ⟨Z, h6, h7, h8⟩ := h2 Y h4 (h1 Y (unions_mono 𝒵 (by omega) h3) h4)
      refine ⟨Z ∪ Y, mem_image.2 ⟨(Z, Y), by simp [h6, h3], rfl⟩, union_subset h7 h4, ?_⟩
      have h9 : #(Z ∪ Y) = #(Z \ Y) + #Y := by
        rw [← sdiff_union_self_eq_union, card_union_of_disjoint sdiff_disjoint]
      rw [h9, Nat.succ_mul]; omega
  obtain ⟨Y, h3, h4, h5⟩ := key s le_rfl
  have := h1 Y h3 h4
  omega

private lemma exists_common_multiple (T : Finset ℚ) (hT : ∀ t ∈ T, 0 < t) :
    ∃ N : ℕ, 0 < N ∧ ∀ t ∈ T, ∃ j : ℕ, 0 < j ∧ (N : ℚ) = j * t := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert t T _ ih =>
    obtain ⟨N, hN, h1⟩ := ih fun t ht => hT t (mem_insert_of_mem ht)
    have ht := hT t (mem_insert_self _ _)
    have hnum : 0 < t.num := Rat.num_pos.2 ht
    have hnum' : ((t.num.toNat : ℕ) : ℚ) = t.num := by
      have : ((t.num.toNat : ℕ) : ℤ) = t.num := Int.toNat_of_nonneg hnum.le
      exact_mod_cast this
    refine ⟨N * t.num.toNat, Nat.mul_pos hN (by omega), fun t' ht' => ?_⟩
    rcases mem_insert.1 ht' with rfl | ht'
    · refine ⟨N * t'.den, Nat.mul_pos hN t'.pos, ?_⟩
      push_cast
      rw [hnum', mul_assoc, Rat.den_mul_eq_num]
    · obtain ⟨j, hj, h2⟩ := h1 t' ht'
      exact ⟨j * t.num.toNat, Nat.mul_pos hj (by omega), by push_cast; rw [h2]; ring⟩

/-- The number of bits in the description of a union of blocks. -/
private lemma description_size {δ j L q t P u b s : ℝ} (hδ : 0 < δ) (hj : 1 ≤ j) (hL : 1 ≤ L)
    (hq : 0 ≤ q) (ht1 : 1 ≤ t) (ht : (160 * j / δ * L) ^ 2 ≤ t) (htP : t ≤ P)
    (hu0 : 0 ≤ u) (hu : u ≤ 2 * L) (htb : t ≤ 4 * j * b) (hb : 1 ≤ b) (hs : s ≤ q / b + 1)
    (hP1 : 40 / δ * L ≤ P) (hP2 : P * P ≤ q) :
    ((2 * (⌈3 * √t⌉₊ : ℝ) + 1) * u + 1) * s ≤ δ * q := by
  set w : ℝ := (⌈3 * √t⌉₊ : ℝ) with hw
  set y := √t with hy
  have hy2 : y ^ 2 = t := Real.sq_sqrt (by linarith)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hylow : 160 * j / δ * L ≤ y := Real.le_sqrt_of_sq_le ht
  have hy1 : 1 ≤ y := Real.one_le_sqrt.2 ht1
  have hw1 : w ≤ 3 * y + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hw0 : 0 ≤ w := Nat.cast_nonneg _
  clear_value w y
  have h4 : (2 * w + 1) * u + 1 ≤ 20 * y * L := by
    have h5 : 2 * w + 1 ≤ 9 * y := by linarith
    have h6 : 1 ≤ y * L := one_le_mul_of_one_le_of_one_le hy1 hL
    calc (2 * w + 1) * u + 1 ≤ (2 * w + 1) * (2 * L) + y * L :=
          add_le_add (mul_le_mul_of_nonneg_left hu (by linarith)) h6
      _ ≤ 9 * y * (2 * L) + y * L := by
          have := mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ 2 * L)
          linarith
      _ ≤ 20 * y * L := by nlinarith
  have h5 : s ≤ 4 * j * q / y ^ 2 + 1 := by
    have h8 : 0 < b := by linarith
    have h9 : q / b ≤ 4 * j * q / y ^ 2 := by
      rw [div_le_div_iff₀ h8 (by positivity), hy2]
      calc q * t ≤ q * (4 * j * b) := mul_le_mul_of_nonneg_left htb hq
        _ = _ := by ring
    linarith
  have h6 : 80 * j * q * L / y ≤ δ * q / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h7 : 160 * j * L ≤ δ * y := by
      have := mul_le_mul_of_nonneg_left hylow hδ.le
      calc 160 * j * L = δ * (160 * j / δ * L) := by field_simp
        _ ≤ _ := this
    have := mul_le_mul_of_nonneg_left h7 hq
    linarith
  have h7 : 20 * y * L ≤ δ * q / 2 := by
    have h8 : y ≤ P := by nlinarith
    have h9 : 40 * L ≤ δ * P := by
      have h10 := mul_le_mul_of_nonneg_left hP1 hδ.le
      calc 40 * L = δ * (40 / δ * L) := by field_simp
        _ ≤ _ := h10
    have hP0 : 0 ≤ P := by linarith
    calc 20 * y * L = y * (40 * L) / 2 := by ring
      _ ≤ P * (δ * P) / 2 := by gcongr
      _ = δ * (P * P) / 2 := by ring
      _ ≤ δ * q / 2 := by gcongr
  have h8 : 0 ≤ 4 * j * q / y ^ 2 + 1 := by positivity
  calc ((2 * w + 1) * u + 1) * s ≤ ((2 * w + 1) * u + 1) * (4 * j * q / y ^ 2 + 1) := by gcongr
    _ ≤ 20 * y * L * (4 * j * q / y ^ 2 + 1) := mul_le_mul_of_nonneg_right h4 h8
    _ = 80 * j * q * L / y + 20 * y * L := by field_simp; ring
    _ ≤ δ * q / 2 + δ * q / 2 := add_le_add h6 h7
    _ = δ * q := by ring

open Classical in
/-- The elements of `{1, …, n}` that are rich in `S`. -/
noncomputable def richSet (n r : ℕ) (S : Set ℕ) : Finset ℕ := (Icc 1 n).filter (Rich S r)

/-- **Few rich lengths** (`POWER.md`, Section 2). Let `α` be the root of `x³ - 4 x + 2` in `(1, 2)`
and let `β > α`. Let `ε, δ > 0`. For all sufficiently large `n` and all `q` with `n ^ ε ≤ q ≤ n`, at
most `2 ^ (n - q + δ q)` subsets `S` of `{1, …, n}` have more than `q ^ β` elements that are rich in
`S` with parameter `2 ^ ⌈√⌈log₂ n⌉⌉`. -/
theorem few_rich {α : ℝ} (h1 : 1 < α) (hroot : α ^ 3 - 4 * α + 2 = 0) {β : ℝ} (hβ : α < β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (n : ℝ) ^ ε ≤ q → q ≤ n →
      (#((Icc 1 n).powerset.filter fun S : Finset ℕ =>
        (q : ℝ) ^ β < #(richSet n (2 ^ rootLog n) (S : Set ℕ))) : ℝ) ≤
        2 ^ ((n : ℝ) - q + δ * q) := by
  classical
  obtain ⟨T, hT, hproj⟩ := card_le_of_projections h1 hroot hβ
  obtain ⟨N, hN, hNj⟩ := exists_common_multiple T hT
  have hj : ∀ t, ∃ j : ℕ, t ∈ T → 0 < j ∧ (N : ℚ) = j * t := fun t => by
    by_cases ht : t ∈ T
    · obtain ⟨j, hj⟩ := hNj t ht; exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose jj hjj using hj
  set J : Finset ℕ := insert 1 (T.image jj) with hJ
  obtain ⟨a, ha⟩ : ∃ a, ∀ j ∈ J, j ≤ 2 ^ a := by
    refine ⟨J.sup id, fun j hj => (le_sup (f := id) hj).trans Nat.lt_two_pow_self.le⟩
  have hJ1 : 1 ≤ #J := card_pos.2 ⟨1, mem_insert_self _ _⟩
  set g : ℝ := (160 * #J / δ) ^ 2 + 2 * #J + 1 with hg
  filter_upwards [tendsto_clog.eventually_ge_atTop 1, eventually_ge_atTop 2,
    eventually_clog_pow_le (2 ^ a * g) (a + 2), eventually_clog_pow_le (40 / δ) 1,
    eventually_two_pow_le 2 hε] with n hL hn2 hlog1 hlog2 hlog3
  intro q hq hqn
  set L := Nat.clog 2 n with hLdef
  set k := rootLog n with hk
  set u := L + 1 with hu
  set t := 2 ^ k / u ^ a with ht
  set b := t / (2 * #J) with hb
  set s := q / b + 1 with hs
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hJ1' : (1 : ℝ) ≤ #J := by exact_mod_cast hJ1
  have hnu : n + 1 < 2 ^ u := by
    have : n ≤ 2 ^ L := le_two_pow_clog n
    rw [hu, pow_succ]; omega
  have hua : 0 < u ^ a := by positivity
  have htr : t * u ^ a ≤ 2 ^ k := Nat.div_mul_le_self _ _
  -- the size of `t`
  have htlow : (160 * #J / δ * L) ^ 2 + 2 * #J ≤ (t : ℝ) := by
    have h2 : (2 ^ k : ℝ) < (t + 1) * (u : ℝ) ^ a := by
      have := Nat.lt_div_mul_add (a := 2 ^ k) hua
      have h3 : 2 ^ k < (t + 1) * u ^ a := by rw [add_mul, one_mul]; exact this
      exact_mod_cast h3
    have h3 : (u : ℝ) ^ a ≤ 2 ^ a * (L : ℝ) ^ a := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ a
      rw [hu]; push_cast; linarith
    have h4 : g * (L : ℝ) ^ 2 ≤ t + 1 := by
      have h5 : 2 ^ a * (L : ℝ) ^ a * (g * (L : ℝ) ^ 2) ≤ 2 ^ a * (L : ℝ) ^ a * (t + 1) := by
        calc _ = 2 ^ a * g * (L : ℝ) ^ (a + 2) := by ring
          _ ≤ 2 ^ k := hlog1
          _ ≤ (t + 1) * (u : ℝ) ^ a := h2.le
          _ ≤ (t + 1) * (2 ^ a * (L : ℝ) ^ a) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left h5 (by positivity)
    have h5 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
    have h6 : g * (L : ℝ) ^ 2 = (160 * #J / δ * L) ^ 2 + (2 * #J + 1) * (L : ℝ) ^ 2 := by
      rw [hg]; ring
    nlinarith
  have htJ : 2 * #J ≤ t := by
    have : (2 * #J : ℝ) ≤ t := by nlinarith [sq_nonneg (160 * #J / δ * (L : ℝ))]
    exact_mod_cast this
  have ht1 : 1 ≤ t := by omega
  have hb1 : 1 ≤ b := (Nat.one_le_div_iff (by omega)).2 htJ
  have hbt : 2 * b * #J ≤ t := by
    have := Nat.div_mul_le_self t (2 * #J)
    calc 2 * b * #J = b * (2 * #J) := by ring
      _ ≤ t := this
  have hsb : q ≤ s * b := by
    have := Nat.lt_div_mul_add (a := q) (b := b) (by omega)
    rw [hs, add_mul, one_mul]; exact this.le
  have hq1 : 1 ≤ q := by
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hε.le
    exact_mod_cast h2.trans hq
  -- the blocks
  set w := ⌈3 * √(t : ℝ)⌉₊ with hw
  let Zof : ℕ × Multiset ℕ → Finset ℕ := fun p =>
    (posSums p.2 ×ˢ J).image fun x => p.1 - x.2 * x.1
  set 𝒵 := (range (n + 1) ×ˢ fewValues n w).image Zof with h𝒵
  have h𝒵c : #𝒵 ≤ (n + 1) ^ (2 * w + 1) := by
    refine card_image_le.trans ?_
    rw [card_product, card_range, pow_succ']
    exact Nat.mul_le_mul_left _ (card_fewValues _ _)
  have hcount : #((Icc 1 n).powerset.filter fun S : Finset ℕ =>
      (q : ℝ) ^ β < #(richSet n (2 ^ k) (S : Set ℕ))) ≤ #(unions 𝒵 s) * 2 ^ (n - q) := by
    have h2 := card_supersets (U := Icc 1 n) (𝒮 := (Icc 1 n).powerset.filter fun S : Finset ℕ =>
      (q : ℝ) ^ β < #(richSet n (2 ^ k) (S : Set ℕ))) (𝒞 := unions 𝒵 s) (q := q)
      (fun S hS => mem_powerset.1 (mem_filter.1 hS).1) ?_
    · simpa using h2
    intro S hS
    obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    refine (exists_union_or_stuck 𝒵 S hsb).resolve_right ?_
    rintro ⟨Y, hY, hYq, hYZ⟩
    refine absurd hS2 (not_lt.2 ?_)
    set R := richSet n (2 ^ k) (S : Set ℕ) with hR
    have hd : ∀ m, ∃ d, m ∈ R → 0 < d ∧ ∀ j ∈ J, j * d ≤ m ∧ m - j * d ∈ Y := by
      intro m
      by_cases hm : m ∈ R
      swap
      · exact ⟨0, fun h => absurd h hm⟩
      obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
      rw [mem_Icc] at hm1
      obtain ⟨M, h3, h4, h5⟩ := exists_description hnu hm1.2 htr hm2
      have h6 : Zof (m, M) ⊆ S := by
        intro y hy
        obtain ⟨⟨d, j⟩, h7, rfl⟩ := mem_image.1 hy
        obtain ⟨h8, h9⟩ := mem_product.1 h7
        exact (h5 d h8 j (ha j h9)).2
      have h7 := hYZ _ (mem_image_of_mem _ (mem_product.2 ⟨mem_range.2 (by omega), h3⟩)) h6
      by_contra! h8
      have h9 : posSums M ⊆ (((Zof (m, M)) \ Y) ×ˢ J).image fun x => (m - x.1) / x.2 := by
        intro d hd
        obtain ⟨j, hj, h10⟩ := (h8 d).2 (mem_posSums.1 hd).1
        have h11 := h5 d hd j (ha j hj)
        have h12 := h10 h11.1
        have hj0 : 0 < j := by
          rcases mem_insert.1 hj with rfl | hj
          · exact one_pos
          · obtain ⟨t, ht, rfl⟩ := mem_image.1 hj; exact (hjj t ht).1
        refine mem_image.2 ⟨(m - j * d, j), mem_product.2 ⟨mem_sdiff.2 ⟨mem_image.2 ⟨(d, j),
          mem_product.2 ⟨hd, hj⟩, rfl⟩, h12⟩, hj⟩, ?_⟩
        simp only
        rw [Nat.sub_sub_self h11.1, Nat.mul_div_cancel_left _ hj0]
      have h10 := (card_le_card h9).trans card_image_le
      rw [card_product] at h10
      have h11 : #(Zof (m, M) \ Y) * #J ≤ b * #J := Nat.mul_le_mul_right _ h7.le
      have h12 : 1 ≤ b * #J := Nat.mul_pos hb1 hJ1
      have h13 : 2 * b * #J = 2 * (b * #J) := by ring
      omega
    choose d hd using hd
    have hcast : Function.Injective fun m : ℕ => (m : ℚ) := Nat.cast_injective
    have h3 := hproj (R.image fun m : ℕ => (m : ℚ)) (fun x => -(N * d x.num.toNat)) q hq1 ?_
    · rwa [card_image_of_injective _ hcast] at h3
    intro t ht
    obtain ⟨h4, h5⟩ := hjj t ht
    have h6 : ((R.image fun m : ℕ => (m : ℚ)).image fun x => -((N : ℚ) * d x.num.toNat) + t * x) ⊆
        Y.image fun y : ℕ => t * (y : ℚ) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hx
      obtain ⟨h7, h8⟩ := (hd m hm).2 (jj t) (mem_insert_of_mem (mem_image_of_mem _ ht))
      refine mem_image.2 ⟨_, h8, ?_⟩
      simp only [Rat.num_natCast, Int.toNat_natCast]
      rw [Nat.cast_sub h7, h5]; push_cast; ring
    exact ((card_le_card h6).trans card_image_le).trans hYq.le
  -- the size of the description
  have hsize : ((#(unions 𝒵 s) : ℕ) : ℝ) ≤ 2 ^ (δ * q) := by
    have h2 : #(unions 𝒵 s) ≤ 2 ^ (((2 * w + 1) * u + 1) * s) := by
      refine (card_unions 𝒵 s).trans ?_
      rw [pow_mul]
      refine Nat.pow_le_pow_left ?_ s
      have h3 : #𝒵 ≤ 2 ^ ((2 * w + 1) * u) := by
        refine h𝒵c.trans ?_
        rw [mul_comm (2 * w + 1) u, pow_mul 2 u]
        exact Nat.pow_le_pow_left hnu.le _ |>.trans' (Nat.pow_le_pow_left (by omega) _)
      have h4 : 1 ≤ 2 ^ ((2 * w + 1) * u) := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have h3 : ((#(unions 𝒵 s) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((2 * w + 1) * u + 1) * s : ℕ) := by
      exact_mod_cast h2
    refine h3.trans ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    exact description_size (j := #J) (L := L) (t := t) (P := 2 ^ k) (b := b) hδ (by exact_mod_cast hJ1) hL1 (Nat.cast_nonneg q)
      (by exact_mod_cast ht1) (by nlinarith) (by
        have : t ≤ 2 ^ k := Nat.div_le_self _ _
        exact_mod_cast this) (Nat.cast_nonneg u) (by rw [hu]; push_cast; linarith) (by
        have h7 := Nat.lt_div_mul_add (a := t) (b := 2 * #J) (by omega)
        have h9 : 2 * #J ≤ b * (2 * #J) := Nat.le_mul_of_pos_left _ hb1
        have h8 : t ≤ 4 * #J * b := by
          calc t ≤ b * (2 * #J) + 2 * #J := h7.le
            _ ≤ b * (2 * #J) + b * (2 * #J) := by omega
            _ = _ := by ring
        exact_mod_cast h8) (by exact_mod_cast hb1)
      (by rw [hs]; push_cast; exact add_le_add_left Nat.cast_div_le _)
      (by simpa using hlog2) (by
        refine le_trans (le_of_eq ?_) (hlog3.trans hq)
        rw [← pow_add, ← Real.rpow_natCast]; congr 1; push_cast; ring)
  calc _ ≤ ((#(unions 𝒵 s) * 2 ^ (n - q) : ℕ) : ℝ) := by exact_mod_cast hcount
    _ = (#(unions 𝒵 s) : ℝ) * 2 ^ ((n : ℝ) - q) := by
        rw [← Nat.cast_sub hqn, Real.rpow_natCast]; push_cast; rfl
    _ ≤ 2 ^ (δ * q) * 2 ^ ((n : ℝ) - q) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

end Erdos84CycleSets
