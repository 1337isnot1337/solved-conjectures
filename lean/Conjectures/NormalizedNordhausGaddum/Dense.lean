import Conjectures.NormalizedNordhausGaddum.DenseAux

/-!
# Both graphs have positive density

If `n² / 10⁷ ≤ s ≤ s̄`, every row is nearly parallel to the row of an intermediate vertex `i₀`,
so every neighbourhood is close in Hamming distance to `N(i₀)` or to its complement.  A
symmetry count then shows that `G` is close to two cliques or to a complete bipartite graph
on the sides `N(i₀)`, `N(i₀)ᶜ`, and the corresponding cut test contradicts
`λ₂ ≥ 1 - c²` in `G` or in `Gᶜ`.
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V : Type*} [Fintype V]

/-! ### An intermediate vertex -/

lemma sum_rowv_sub_le (G : SimpleGraph V) (b : V) (S : Finset V) :
    (S.card : ℝ) - 1 - dg Gᶜ b ≤ ∑ v ∈ S, rowv G b v := by
  have e : ∀ v, rowv G b v = (if b = v then 0 else 1) - rowv Gᶜ b v := by
    intro v; rw [rowv_compl]; ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ v ∈ S, rowv Gᶜ b v ≤ dg Gᶜ b := by
    rw [← sum_rowv Gᶜ b]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => rowv_nonneg Gᶜ b v)
  have h2 : (S.card : ℝ) - 1 ≤ ∑ v ∈ S, (if b = v then (0:ℝ) else 1) := by
    have e2 : ∀ v, (if b = v then (0:ℝ) else 1) = 1 - (if b = v then 1 else 0) := by
      intro v; split_ifs <;> norm_num
    simp_rw [e2]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ∑ v ∈ S, (if b = v then (1:ℝ) else 0) ≤ ∑ v, (if b = v then (1:ℝ) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun v _ _ => by split_ifs <;> norm_num)
    have hu : ∑ v, (if b = v then (1:ℝ) else 0) = 1 := by simp
    linarith
  linarith

theorem exists_mid (G : SimpleGraph V) (hn100 : (100:ℝ) ≤ Fintype.card V)
    (hs : (Fintype.card V : ℝ) ^ 2 / 10 ^ 7 ≤ sdeg G) (hss : sdeg G ≤ sdeg Gᶜ) :
    ∃ i0, (Fintype.card V : ℝ) / 10 ^ 15 ≤ dg G i0 ∧
      (Fintype.card V : ℝ) / 10 ^ 15 ≤ dg Gᶜ i0 := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  by_contra hno
  push Not at hno
  set e := n / 10 ^ 15 with he_def
  have hn : 0 < n := by linarith
  have he0 : 0 < e := by positivity
  set Bs := Finset.univ.filter (fun i => e ≤ dg G i) with hBs_def
  set Ss := Finset.univ.filter (fun i => ¬ e ≤ dg G i) with hSs_def
  have hcard : (Bs.card : ℝ) + (Ss.card : ℝ) = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => e ≤ dg G i)
    simp only [Bs, Ss, hn_def]; exact_mod_cast this
  have hsplit : sdeg G = ∑ i ∈ Bs, dg G i + ∑ i ∈ Ss, dg G i := by
    unfold sdeg
    rw [Finset.sum_filter_add_sum_filter_not]
  have hSsum : ∑ i ∈ Ss, dg G i ≤ (Ss.card : ℝ) * e := by
    have : ∑ i ∈ Ss, dg G i ≤ ∑ i ∈ Ss, e := by
      apply Finset.sum_le_sum; intro i hi
      rw [Finset.mem_filter] at hi; push Not at hi; exact hi.2.le
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hBle : ∑ i ∈ Bs, dg G i ≤ (Bs.card : ℝ) * n := by
    have : ∑ i ∈ Bs, dg G i ≤ ∑ i ∈ Bs, n := by
      apply Finset.sum_le_sum; intro i _
      have := dg_le G i; linarith
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hBge : (Bs.card : ℝ) * (n - 1 - e) ≤ ∑ i ∈ Bs, dg G i := by
    have : ∑ i ∈ Bs, (n - 1 - e) ≤ ∑ i ∈ Bs, dg G i := by
      apply Finset.sum_le_sum; intro i hi
      rw [Finset.mem_filter] at hi
      have h1 := hno i hi.2
      have h2 := dg_compl G i
      linarith
    simp only [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have hhalf : sdeg G ≤ n * (n - 1) / 2 := by
    have := sdeg_compl G; linarith
  have hS0 : (0:ℝ) ≤ Ss.card := Nat.cast_nonneg _
  have hB0 : (0:ℝ) ≤ Bs.card := Nat.cast_nonneg _
  -- lower bound on the number of big vertices
  have hBlow : n / (2 * 10 ^ 7) ≤ (Bs.card : ℝ) := by
    have h1 : n ^ 2 / 10 ^ 7 ≤ (Ss.card : ℝ) * e + (Bs.card : ℝ) * n := by linarith
    have h2 : (Ss.card : ℝ) * e ≤ n * e := mul_le_mul_of_nonneg_right (by linarith) he0.le
    have h3 : n * (n / (2 * 10 ^ 7)) ≤ n * (Bs.card : ℝ) := by
      have : n * e = n ^ 2 / 10 ^ 15 := by rw [he_def]; ring
      nlinarith
    exact le_of_mul_le_mul_left h3 hn
  have hSnn : 0 ≤ ∑ i ∈ Ss, dg G i := Finset.sum_nonneg (fun i _ => dg_nonneg G i)
  -- upper bound on the number of big vertices
  have hBup : (Bs.card : ℝ) ≤ 3 * n / 5 := by
    by_contra hc
    push Not at hc
    have hpos : 0 < n - 1 - e := by rw [he_def]; nlinarith
    have h1 : 3 * n / 5 * (n - 1 - e) < (Bs.card : ℝ) * (n - 1 - e) :=
      mul_lt_mul_of_pos_right hc hpos
    have h2 : n * (n - 1) / 2 ≤ 3 * n / 5 * (n - 1 - e) := by rw [he_def]; nlinarith
    linarith
  -- cross count
  have hcross : ∑ b ∈ Bs, ((Ss.card : ℝ) - 1 - e) ≤ ∑ v ∈ Ss, dg G v := by
    calc ∑ b ∈ Bs, ((Ss.card : ℝ) - 1 - e) ≤ ∑ b ∈ Bs, ∑ v ∈ Ss, rowv G b v := by
          apply Finset.sum_le_sum; intro b hb
          have h1 := sum_rowv_sub_le G b Ss
          rw [Finset.mem_filter] at hb
          have h2 := hno b hb.2
          linarith
      _ = ∑ v ∈ Ss, ∑ b ∈ Bs, rowv G v b := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _
          apply Finset.sum_congr rfl; intro b _
          exact rowv_symm G b v
      _ ≤ ∑ v ∈ Ss, dg G v := by
          apply Finset.sum_le_sum; intro v _
          rw [← sum_rowv G v]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun b _ _ => rowv_nonneg G v b)
  simp only [Finset.sum_const, nsmul_eq_mul] at hcross
  have hSbig : n / 3 ≤ (Ss.card : ℝ) - 1 - e := by rw [he_def]; nlinarith
  have h1 : (n / (2 * 10 ^ 7)) * (n / 3) ≤ (Bs.card : ℝ) * ((Ss.card : ℝ) - 1 - e) :=
    mul_le_mul hBlow hSbig (by positivity) hB0
  have h2 : (Ss.card : ℝ) * e ≤ n * e := mul_le_mul_of_nonneg_right (by linarith) he0.le
  have h3 : n * e < (n / (2 * 10 ^ 7)) * (n / 3) := by
    rw [he_def]; nlinarith
  linarith

/-! ### Counting and cuts -/

omit [Fintype V] in
lemma mismatch (G : SimpleGraph V) (i0 : V) (good : V → Prop) (i j : V)
    (h : ¬((good i ↔ G.Adj i0 i) ↔ (good j ↔ G.Adj i0 j))) :
    1 / 2 ≤ (rowv G i j - (if good i then rowv G i0 j else 1 - rowv G i0 j)) ^ 2 +
      (rowv G j i - (if good j then rowv G i0 i else 1 - rowv G i0 i)) ^ 2 := by
  rw [rowv_symm G j i]
  have hr := rowv_zero_one G i j
  set r := rowv G i j
  have k1 : ∀ x : ℝ, 1 / 2 ≤ (x - 1) ^ 2 + (x - 0) ^ 2 := fun x => by nlinarith [sq_nonneg (2*x-1)]
  unfold rowv
  by_cases h1 : good i <;> by_cases h2 : good j <;> by_cases h3 : G.Adj i0 i <;>
    by_cases h4 : G.Adj i0 j <;> simp [h1, h2, h3, h4] at h ⊢ <;>
    rcases hr with hr | hr <;> rw [hr] <;> norm_num

lemma double_sum_le (f : V → V → ℝ) (hf : ∀ i j, 0 ≤ f i j) (A B : Finset V) :
    ∑ i ∈ A, ∑ j ∈ B, f i j ≤ ∑ i, ∑ j, f i j := by
  calc ∑ i ∈ A, ∑ j ∈ B, f i j ≤ ∑ i ∈ A, ∑ j, f i j := by
        apply Finset.sum_le_sum; intro i _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => hf i j)
    _ ≤ ∑ i, ∑ j, f i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => Finset.sum_nonneg (fun j _ => hf i j))

theorem count_bound (G : SimpleGraph V) (i0 : V) (good : V → Prop) (h : ℝ)
    (hham : ∀ i, ∑ j, (rowv G i j - (if good i then rowv G i0 j else 1 - rowv G i0 j)) ^ 2 ≤ h) :
    ((Finset.univ.filter (fun i => (good i ↔ G.Adj i0 i))).card : ℝ) *
      ((Finset.univ.filter (fun i => ¬ (good i ↔ G.Adj i0 i))).card : ℝ) ≤
        4 * (Fintype.card V : ℝ) * h := by
  set Tp := Finset.univ.filter (fun i => (good i ↔ G.Adj i0 i))
  set Tm := Finset.univ.filter (fun i => ¬ (good i ↔ G.Adj i0 i))
  set f : V → V → ℝ := fun i j =>
    (rowv G i j - (if good i then rowv G i0 j else 1 - rowv G i0 j)) ^ 2 with hf_def
  have hf0 : ∀ i j, 0 ≤ f i j := fun i j => sq_nonneg _
  have htot : ∑ i, ∑ j, f i j ≤ (Fintype.card V : ℝ) * h := by
    have : ∑ i, ∑ j, f i j ≤ ∑ _i : V, h := Finset.sum_le_sum (fun i _ => hham i)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have h1 : ∑ i ∈ Tp, ∑ j ∈ Tm, (1 / 2 : ℝ) ≤ ∑ i ∈ Tp, ∑ j ∈ Tm, (f i j + f j i) := by
    apply Finset.sum_le_sum; intro i hi
    apply Finset.sum_le_sum; intro j hj
    rw [Finset.mem_filter] at hi hj
    apply mismatch G i0 good i j
    intro hc; exact hj.2 (hc.mp hi.2)
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib)] at h1
  rw [Finset.sum_add_distrib] at h1
  have h2 := double_sum_le f hf0 Tp Tm
  have h3 : ∑ i ∈ Tp, ∑ j ∈ Tm, f j i ≤ ∑ i, ∑ j, f i j := by
    rw [Finset.sum_comm]; exact double_sum_le f hf0 Tm Tp
  simp only [Finset.sum_const, nsmul_eq_mul] at h1
  nlinarith

lemma ind_eq (G : SimpleGraph V) (i0 j : V) :
    (if j ∈ G.neighborFinset i0 then (0:ℝ) else 1) = 1 - rowv G i0 j := by
  rw [rowv_eq_ite]; split_ifs <;> norm_num

lemma card_filter_real (p : V → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) = ∑ i, (if p i then (1:ℝ) else 0) := by
  rw [Finset.card_filter]; push_cast; rfl

theorem cut_boundG (G : SimpleGraph V) (i0 : V) (good : V → Prop) (h : ℝ) (hh : 0 ≤ h)
    (hham : ∀ i, good i → ∑ j, (rowv G i j - rowv G i0 j) ^ 2 ≤ h) :
    cut G (G.neighborFinset i0) ≤ (Fintype.card V : ℝ) * h +
      (Fintype.card V : ℝ) *
        ((Finset.univ.filter (fun i => ¬ (good i ↔ G.Adj i0 i))).card : ℝ) := by
  rw [cut_eq, card_filter_real]
  simp_rw [ind_eq]
  have hpt : ∀ i ∈ G.neighborFinset i0, ∑ j, rowv G i j * (1 - rowv G i0 j) ≤
      h + (Fintype.card V : ℝ) * (if ¬ (good i ↔ G.Adj i0 i) then 1 else 0) := by
    intro i hi
    rw [SimpleGraph.mem_neighborFinset] at hi
    by_cases ht : (good i ↔ G.Adj i0 i)
    · have hg : good i := ht.mpr hi
      have : ∑ j, rowv G i j * (1 - rowv G i0 j) ≤ ∑ j, (rowv G i j - rowv G i0 j) ^ 2 := by
        apply Finset.sum_le_sum; intro j _
        rcases rowv_zero_one G i j with h1 | h1 <;> rcases rowv_zero_one G i0 j with h2 | h2 <;>
          rw [h1, h2] <;> norm_num
      have := hham i hg
      simp only [ht, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
      linarith
    · simp only [ht, not_false_eq_true, ↓reduceIte, mul_one]
      have : ∑ j, rowv G i j * (1 - rowv G i0 j) ≤ ∑ _j : V, (1:ℝ) := by
        apply Finset.sum_le_sum; intro j _
        have := rowv_nonneg G i j; have := rowv_le_one G i j
        have := rowv_nonneg G i0 j; have := rowv_le_one G i0 j
        nlinarith
      simp at this
      linarith
  calc ∑ i ∈ G.neighborFinset i0, ∑ j, rowv G i j * (1 - rowv G i0 j)
      ≤ ∑ i ∈ G.neighborFinset i0,
          (h + (Fintype.card V : ℝ) * (if ¬ (good i ↔ G.Adj i0 i) then 1 else 0)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ i, (h + (Fintype.card V : ℝ) * (if ¬ (good i ↔ G.Adj i0 i) then 1 else 0)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => by split_ifs <;> positivity)
    _ = (Fintype.card V : ℝ) * h + (Fintype.card V : ℝ) *
          ∑ i, (if ¬ (good i ↔ G.Adj i0 i) then (1:ℝ) else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Finset.sum_const, nsmul_eq_mul]

theorem cut_boundGc (G : SimpleGraph V) (i0 : V) (good : V → Prop) (h : ℝ) (hh : 0 ≤ h)
    (hham : ∀ i, ¬ good i → ∑ j, (rowv G i j - (1 - rowv G i0 j)) ^ 2 ≤ h) :
    cut Gᶜ (G.neighborFinset i0) ≤ (Fintype.card V : ℝ) * h +
      (Fintype.card V : ℝ) *
        ((Finset.univ.filter (fun i => (good i ↔ G.Adj i0 i))).card : ℝ) := by
  rw [cut_eq, card_filter_real]
  simp_rw [ind_eq]
  have hpt : ∀ i ∈ G.neighborFinset i0, ∑ j, rowv Gᶜ i j * (1 - rowv G i0 j) ≤
      h + (Fintype.card V : ℝ) * (if (good i ↔ G.Adj i0 i) then 1 else 0) := by
    intro i hi
    rw [SimpleGraph.mem_neighborFinset] at hi
    by_cases ht : (good i ↔ G.Adj i0 i)
    · simp only [ht, ↓reduceIte, mul_one]
      have : ∑ j, rowv Gᶜ i j * (1 - rowv G i0 j) ≤ ∑ _j : V, (1:ℝ) := by
        apply Finset.sum_le_sum; intro j _
        have := rowv_nonneg Gᶜ i j; have := rowv_le_one Gᶜ i j
        have := rowv_nonneg G i0 j; have := rowv_le_one G i0 j
        nlinarith
      simp at this
      linarith
    · have hg : ¬ good i := fun hg => ht ⟨fun _ => hi, fun _ => hg⟩
      have : ∑ j, rowv Gᶜ i j * (1 - rowv G i0 j) ≤
          ∑ j, (rowv G i j - (1 - rowv G i0 j)) ^ 2 := by
        apply Finset.sum_le_sum; intro j _
        rw [rowv_compl]
        rcases rowv_zero_one G i j with h1 | h1 <;> rcases rowv_zero_one G i0 j with h2 | h2 <;>
          rw [h1, h2] <;> split_ifs <;> norm_num
      have := hham i hg
      simp only [ht, ↓reduceIte, mul_zero, add_zero]
      linarith
  calc ∑ i ∈ G.neighborFinset i0, ∑ j, rowv Gᶜ i j * (1 - rowv G i0 j)
      ≤ ∑ i ∈ G.neighborFinset i0,
          (h + (Fintype.card V : ℝ) * (if (good i ↔ G.Adj i0 i) then 1 else 0)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ i, (h + (Fintype.card V : ℝ) * (if (good i ↔ G.Adj i0 i) then 1 else 0)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => by split_ifs <;> positivity)
    _ = (Fintype.card V : ℝ) * h + (Fintype.card V : ℝ) *
          ∑ i, (if (good i ↔ G.Adj i0 i) then (1:ℝ) else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Finset.sum_const, nsmul_eq_mul]

lemma vol_lower (F : SimpleGraph V) (S : Finset V) (L : ℝ) (hL : ∀ i, L ≤ dg F i) :
    (S.card : ℝ) * L ≤ vol F S := by
  unfold vol
  have : ∑ _i ∈ S, L ≤ ∑ i ∈ S, dg F i := Finset.sum_le_sum (fun i _ => hL i)
  simpa [Finset.sum_const, nsmul_eq_mul] using this

lemma card_compl_real (S : Finset V) :
    ((Sᶜ).card : ℝ) = (Fintype.card V : ℝ) - S.card := by
  have := Finset.card_add_card_compl S
  have h' : ((S.card : ℕ) : ℝ) + ((Sᶜ.card : ℕ) : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast this
  linarith

/-- Volume bounds for the cut `N(i₀)` in `F ∈ {G, Gᶜ}`. -/
lemma vols (F G : SimpleGraph V) (i0 : V) (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ i, L ≤ dg F i)
    (ha : (Fintype.card V : ℝ) / 10 ^ 15 ≤ dg G i0)
    (hb : (Fintype.card V : ℝ) / 10 ^ 15 ≤ (Fintype.card V : ℝ) - dg G i0) :
    (Fintype.card V : ℝ) / 10 ^ 15 * L ≤ vol F (G.neighborFinset i0) ∧
      (Fintype.card V : ℝ) / 10 ^ 15 * L ≤ vol F (G.neighborFinset i0)ᶜ := by
  have h1 := vol_lower F (G.neighborFinset i0) L hL
  have h2 := vol_lower F (G.neighborFinset i0)ᶜ L hL
  rw [card_nbr] at h1
  rw [card_compl_real, card_nbr] at h2
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right ha hL0) h1
  · exact le_trans (mul_le_mul_of_nonneg_right hb hL0) h2

/-! ### The dense regime -/

set_option maxHeartbeats 4000000 in
theorem dense_false {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN)
    (heps : 6 * c ^ 2 + 2 * 10 ^ 7 * (iN + c ^ 2) ≤ 1 / 10 ^ 50) (_hc : c ^ 2 ≤ 1 / 2)
    (hd : (Fintype.card V : ℝ) ^ 2 / 10 ^ 7 ≤ sdeg G) (hss : sdeg G ≤ sdeg Gᶜ) : False := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn : 0 < n := h.hn
  set eps := 6 * c ^ 2 + 2 * 10 ^ 7 * (iN + c ^ 2) with heps_def
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hiN0 : 0 ≤ iN := le_trans (by positivity) h.hiN
  have heps0 : 0 ≤ eps := by positivity
  have hnbig : 10 ^ 12 ≤ n := by
    have h1 : 1 / n ≤ iN := h.hiN
    have h2 : iN ≤ 1 / 10 ^ 12 := by nlinarith
    have h3 : 1 / n ≤ 1 / 10 ^ 12 := le_trans h1 h2
    rw [div_le_div_iff₀ hn (by norm_num)] at h3
    linarith
  have hdc : n ^ 2 / 10 ^ 7 ≤ sdeg Gᶜ := le_trans hd hss
  have hrowG := all_rows h hd
  have hrowGc := all_rows h.symm hdc
  obtain ⟨i0, h0a, h0c⟩ := exists_mid G (by linarith) hd hss
  have hdc0 := dg_compl G i0
  have h0b : n / 10 ^ 15 ≤ n - dg G i0 := by linarith
  have h0d : n / 10 ^ 15 ≤ n - dg Gᶜ i0 := by linarith
  have hg := gvec_dot_one G hn
  have hgc := gvec_dot_one Gᶜ hn
  have hlowG : ∀ i, n / 10 ^ 16 ≤ dg G i :=
    deg_lower G (gvec G) hg hn eps heps0 heps hrowG h.hdeg i0 h0a h0b
  have hlowGc : ∀ i, n / 10 ^ 16 ≤ dg Gᶜ i :=
    deg_lower Gᶜ (gvec Gᶜ) hgc hn eps heps0 heps hrowGc h.hdegc i0 h0c h0d
  set η := 10 ^ 16 * eps with hη_def
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 10 ^ 34 := by simp only [hη_def]; linarith
  have hrel : ∀ i, Pr (gvec G) (cv G i) ⬝ᵥ Pr (gvec G) (cv G i) ≤ η * (cv G i ⬝ᵥ cv G i) := by
    intro i
    apply rel_err (gvec G) hg hn G i eps η (1 / 10 ^ 16) (by norm_num) hη0 (hrowG i)
    · have := hlowGc i; have := dg_compl G i; linarith
    · simp only [hη_def]; linarith
  set hh := 8 * η * n with hhh
  have hh0 : 0 ≤ hh := by positivity
  set good : V → Prop := fun i =>
    0 ≤ n * (rowv G i ⬝ᵥ rowv G i0) - dg G i0 * dg G i with hgood
  have hvh : ∀ i, _ := fun i => vertex_ham (gvec G) hg hn G i i0 η hη0 (by linarith) (hrel i)
    (hrel i0) (by linarith [h.hdeg i0]) (by linarith [dg_le G i0]) (by linarith [h.hdeg i])
    (by linarith [dg_le G i])
  have hham1 : ∀ i, good i → ∑ j, (rowv G i j - rowv G i0 j) ^ 2 ≤ hh := by
    intro i hgi
    rw [ham_eq1]
    have := (hvh i).1 hgi
    linarith
  have hham2 : ∀ i, ¬ good i → ∑ j, (rowv G i j - (1 - rowv G i0 j)) ^ 2 ≤ hh := by
    intro i hgi
    rw [ham_eq2]
    have := (hvh i).2 (lt_of_not_ge hgi)
    linarith
  have hham : ∀ i, ∑ j, (rowv G i j -
      (if good i then rowv G i0 j else 1 - rowv G i0 j)) ^ 2 ≤ hh := by
    intro i
    by_cases hgi : good i
    · simp only [hgi, ↓reduceIte]; exact hham1 i hgi
    · simp only [hgi, ↓reduceIte]; exact hham2 i hgi
  have hprod := count_bound G i0 good hh hham
  set Tp := Finset.univ.filter (fun i => (good i ↔ G.Adj i0 i)) with hTp
  set Tm := Finset.univ.filter (fun i => ¬ (good i ↔ G.Adj i0 i)) with hTm
  have hTsum : (Tp.card : ℝ) + (Tm.card : ℝ) = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => (good i ↔ G.Adj i0 i))
    simp only [Tp, Tm, hn_def]; exact_mod_cast this
  have hTp0 : (0:ℝ) ≤ Tp.card := Nat.cast_nonneg _
  have hTm0 : (0:ℝ) ≤ Tm.card := Nat.cast_nonneg _
  have hcase : (Tm.card : ℝ) ≤ 8 * hh ∨ (Tp.card : ℝ) ≤ 8 * hh := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hm, hp⟩ := hcon
    rcases le_total (n / 2) (Tp.card : ℝ) with hbig | hbig
    · have : n / 2 * (8 * hh) < (Tp.card : ℝ) * (Tm.card : ℝ) :=
        mul_lt_mul' hbig hm (by positivity) (by linarith)
      nlinarith
    · have hbig' : n / 2 ≤ (Tm.card : ℝ) := by linarith
      have : n / 2 * (8 * hh) < (Tm.card : ℝ) * (Tp.card : ℝ) :=
        mul_lt_mul' hbig' hp (by positivity) (by linarith)
      nlinarith
  set L := n / 10 ^ 15 * (n / 10 ^ 16) with hL_def
  have hL0 : 0 < L := by positivity
  have hfinal : 2 * (n * hh + n * (8 * hh)) / L ≤ 1 / 4 := by
    rw [div_le_iff₀ hL0]
    have e : 2 * (n * hh + n * (8 * hh)) = 144 * η * n ^ 2 := by simp only [hhh]; ring
    have e2 : 1 / 4 * L = n ^ 2 / (4 * 10 ^ 31) := by simp only [hL_def]; ring
    rw [e, e2]
    have : η * n ^ 2 ≤ (1 / 10 ^ 34) * n ^ 2 := mul_le_mul_of_nonneg_right hη1 (by positivity)
    nlinarith
  rcases hcase with hsm | hsm
  · -- `G` is close to two cliques
    have hcut := cut_boundG G i0 good hh hh0 hham1
    have hcut' : cut G (G.neighborFinset i0) ≤ n * hh + n * (8 * hh) := by
      have := mul_le_mul_of_nonneg_left hsm hn.le
      linarith
    obtain ⟨hv1, hv2⟩ := vols G G i0 (n / 10 ^ 16) (by positivity) hlowG h0a h0b
    have hlam := lambda2_le_cut' G h.h2 _ L _ hL0 hv1 hv2 hcut'
    have := h.lam_ge
    linarith
  · -- `G` is close to a complete bipartite graph
    have hcut := cut_boundGc G i0 good hh hh0 hham2
    have hcut' : cut Gᶜ (G.neighborFinset i0) ≤ n * hh + n * (8 * hh) := by
      have := mul_le_mul_of_nonneg_left hsm hn.le
      linarith
    obtain ⟨hv1, hv2⟩ := vols Gᶜ G i0 (n / 10 ^ 16) (by positivity) hlowGc h0a h0b
    have hlam := lambda2_le_cut' Gᶜ h.h2 _ L _ hL0 hv1 hv2 hcut'
    have := h.symm.lam_ge
    linarith

end NormalizedNordhausGaddum
