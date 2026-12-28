import Conjectures.GriffithsRestrictedSums.Pairs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

/-!
# Averages over independent offsets

For offsets sampled independently from a finite uniform space `Ω` through a value map `w`, `g w s`
is the expected fraction of distinct subset sums of `s` offsets. The average number of distinct
`j`-fold restricted sums of the union of the pairs is expressed through `g w`.
-/

namespace GriffithsRestrictedSums

open Finset

section V

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

lemma V_map (d : ι → ℕ) (e : κ ↪ ι) (S : Finset κ) : V d (S.map e) = V (d ∘ e) S := by
  unfold V
  congr 1
  ext z
  simp only [mem_image, mem_powerset]
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨T', hT', rfl⟩ := subset_map_iff.1 hT
    exact ⟨T', hT', by simp [sum_map]⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T.map e, map_subset_map.2 hT, by simp [sum_map]⟩

lemma V_insert_le (d : ι → ℕ) (i : ι) (I : Finset ι) (hi : i ∉ I) :
    V d (insert i I) ≤ 2 * V d I := by
  unfold V
  rw [powerset_insert, image_union]
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  refine Nat.add_le_add_left ?_ _
  have : (I.powerset.image (insert i)).image (fun T => ∑ i ∈ T, d i) =
      (I.powerset.image (fun T => ∑ i ∈ T, d i)).image (fun x => d i + x) := by
    rw [image_image, image_image]
    refine image_congr fun T hT => ?_
    have : i ∉ T := fun h => hi (mem_powerset.1 hT h)
    simp [sum_insert this]
  rw [this]
  exact card_image_le

end V

section law

variable {Ω : Type*} [Fintype Ω] (w : Ω → ℕ)

/-- The expected fraction of distinct subset sums of `s` independent offsets. -/
noncomputable def g (s : ℕ) : ℝ :=
  (∑ ω : Fin s → Ω, (V (w ∘ ω) univ : ℝ)) / ((Fintype.card Ω : ℝ) ^ s * 2 ^ s)

lemma sum_restrict {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι)
    (f : ({i // i ∈ I} → Ω) → ℝ) :
    ∑ ω : ι → Ω, f (fun i => ω i) =
      (Fintype.card Ω : ℝ) ^ (Fintype.card ι - I.card) * ∑ ω, f ω := by
  classical
  rw [Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Ω))
    (fun ω => f fun i => ω i) (fun x => f x.1) (fun ω => rfl), Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum]
  congr 1
  rw [Fintype.card_fun, Fintype.card_subtype_compl]
  simp

lemma sum_V [Nonempty Ω] {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) :
    ∑ ω : ι → Ω, (V (w ∘ ω) I : ℝ) =
      (Fintype.card Ω : ℝ) ^ Fintype.card ι * (2 ^ I.card * g w I.card) := by
  classical
  have h1 : ∀ ω : ι → Ω, V (w ∘ ω) I = V (w ∘ fun i : {i // i ∈ I} => ω i) univ := by
    intro ω
    have : I = (univ : Finset {i // i ∈ I}).map (Function.Embedding.subtype _) := by
      ext; simp
    conv_lhs => rw [this]
    rw [V_map]
    rfl
  simp only [h1]
  rw [sum_restrict I (fun ω => (V (w ∘ ω) univ : ℝ))]
  let e : Fin I.card ≃ {i // i ∈ I} := I.equivFin.symm
  have h2 : ∑ ω : {i // i ∈ I} → Ω, (V (w ∘ ω) univ : ℝ) =
      ∑ ω : Fin I.card → Ω, (V (w ∘ ω) univ : ℝ) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ fun ω => ?_
    have : (univ : Finset {i // i ∈ I}) = univ.map e.toEmbedding := by simp
    rw [this, V_map]
    rfl
  rw [h2]
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h3 : (Fintype.card Ω : ℝ) ^ Fintype.card ι =
      (Fintype.card Ω : ℝ) ^ (Fintype.card ι - I.card) * (Fintype.card Ω : ℝ) ^ I.card := by
    rw [← pow_add, Nat.sub_add_cancel (card_le_univ I)]
  rw [h3]
  unfold g
  field_simp

lemma g_nonneg (s : ℕ) : 0 ≤ g w s := by unfold g; positivity

lemma g_zero [Nonempty Ω] : g w 0 = 1 := by
  simp [g, V]

lemma g_succ_le [Nonempty Ω] (s : ℕ) : g w (s + 1) ≤ g w s := by
  have h1 := sum_V w (univ : Finset (Fin (s + 1)))
  have h2 := sum_V w ((univ : Finset (Fin s)).map Fin.castSuccEmb)
  have h3 : (univ : Finset (Fin (s + 1))) =
      insert (Fin.last s) ((univ : Finset (Fin s)).map Fin.castSuccEmb) := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  have h4 : ∑ ω : Fin (s + 1) → Ω, (V (w ∘ ω) univ : ℝ) ≤
      2 * ∑ ω : Fin (s + 1) → Ω,
        (V (w ∘ ω) ((univ : Finset (Fin s)).map Fin.castSuccEmb) : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    rw [h3]
    exact_mod_cast V_insert_le _ _ _ (by simp)
  rw [h1, h2] at h4
  simp only [card_univ, Fintype.card_fin, card_map] at h4
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have h5 : 0 < (Fintype.card Ω : ℝ) ^ (s + 1) * 2 ^ (s + 1) := by positivity
  refine le_of_mul_le_mul_left ?_ h5
  calc _ = _ := by ring
    _ ≤ _ := h4
    _ = _ := by ring

lemma g_antitone [Nonempty Ω] : Antitone (g w) := antitone_nat_of_succ_le (g_succ_le w)

end law

/-! ### Weights of the occupancy patterns -/

/-- The number of selections with `t` singleton pairs and `a` full pairs among `N` pairs. -/
def M (N t a : ℕ) : ℕ := N.choose t * (N - t).choose a * 2 ^ t

lemma mul_choose_pred (n a : ℕ) :
    (n : ℝ) * (n - 1).choose a = ((n : ℝ) - a) * n.choose a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases a <;> simp
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_cases ha : a ≤ n + 1
  · have := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq n a)
    push_cast [Nat.cast_sub ha] at this
    simp only [Nat.add_sub_cancel]
    push_cast
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 - 1 < a),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < a)]
    simp

lemma M_rec_zero (N a : ℕ) : ((2 * N : ℝ) - 2 * a) * M N 0 a = M N 1 a := by
  have := mul_choose_pred N a
  unfold M
  simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, pow_zero, mul_one, Nat.choose_one_right,
    pow_one]
  push_cast
  linarith

lemma M_rec_succ (N t a : ℕ) : ((2 * N : ℝ) - (t + 1) - 2 * a) * M N (t + 1) a =
    (t + 2) * M N (t + 2) a + 2 * (a + 1) * M N t (a + 1) := by
  unfold M
  by_cases h : t + 1 ≤ N
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h1 := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq (n + (t + 1)) (t + 1))
    have h2 := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq (n + (t + 1)) t)
    have h3 := mul_choose_pred n a
    have h4 := congrArg (fun x : ℕ => (x : ℝ)) (Nat.add_one_mul_choose_eq n a)
    rw [show n + (t + 1) - (t + 1) = n by omega] at h1 ⊢
    rw [show n + (t + 1) - t = n + 1 by omega] at h2 ⊢
    rw [show n + (t + 1) - (t + 2) = n - 1 by omega]
    push_cast at h1 h2 h4 ⊢
    set c := ((n + (t + 1)).choose (t + 1) : ℝ)
    set y := (n.choose a : ℝ)
    have e1 : ((t : ℝ) + 2) * (((n + (t + 1)).choose (t + 2) : ℝ) * ((n - 1).choose a) *
        2 ^ (t + 2)) = c * ((n - a) * y) * 2 ^ (t + 2) := by
      rw [← h3]; linear_combination ((n - 1).choose a : ℝ) * 2 ^ (t + 2) * h1
    have e2 : 2 * ((a : ℝ) + 1) * (((n + (t + 1)).choose t : ℝ) * ((n + 1).choose (a + 1)) *
        2 ^ t) = c * (t + 1) * y * 2 ^ (t + 1) := by
      rw [pow_succ]
      linear_combination (-2 * ((n + (t + 1)).choose t : ℝ) * 2 ^ t) * h4 - 2 * y * 2 ^ t * h2
    rw [e1, e2, pow_succ 2 (t + 1)]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < t + 1),
      Nat.choose_eq_zero_of_lt (by omega : N < t + 2)]
    rcases (by omega : t = N ∨ N < t) with rfl | h
    · simp
    · rw [Nat.choose_eq_zero_of_lt h]; simp

/-- The number of selections of `j` elements with `s` singleton pairs. -/
def cnt (N j s : ℕ) : ℕ := if s ≤ j ∧ (j - s) % 2 = 0 then M N s ((j - s) / 2) else 0

lemma cnt_of_gt {N j s : ℕ} (h : j < s) : cnt N j s = 0 := by
  unfold cnt; rw [ite_eq_right (by omega)]

lemma cnt_rec_zero (N j : ℕ) : ((2 * N : ℝ) - j) * cnt N j 0 = cnt N (j + 1) 1 := by
  unfold cnt
  by_cases h : j % 2 = 0
  · obtain ⟨a, rfl⟩ : ∃ a, j = 2 * a := ⟨j / 2, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [show (2 * a - 0) / 2 = a by omega, show (2 * a + 1 - 1) / 2 = a by omega, ← M_rec_zero]
    push_cast; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp

lemma cnt_rec_succ (N j t : ℕ) : ((2 * N : ℝ) - j) * cnt N j (t + 1) =
    (t + 2) * cnt N (j + 1) (t + 2) + (j + 1 - t) * cnt N (j + 1) t := by
  unfold cnt
  by_cases h : t + 1 ≤ j ∧ (j - (t + 1)) % 2 = 0
  · obtain ⟨a, rfl⟩ : ∃ a, j = t + 1 + 2 * a := ⟨(j - (t + 1)) / 2, by omega⟩
    rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [show (t + 1 + 2 * a - (t + 1)) / 2 = a by omega,
      show (t + 1 + 2 * a + 1 - (t + 2)) / 2 = a by omega,
      show (t + 1 + 2 * a + 1 - t) / 2 = a + 1 by omega]
    have := M_rec_succ N t a
    push_cast
    linear_combination this
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    by_cases h' : t ≤ j + 1 ∧ (j + 1 - t) % 2 = 0
    · have : t = j + 1 := by omega
      subst this
      push_cast; simp
    · rw [ite_eq_right h']; simp

/-- Deleting one element: summation form. -/
lemma sum_cnt_step (N j K : ℕ) (hK : j + 1 < K) (f : ℕ → ℝ) :
    ((2 * N : ℝ) - j) * ∑ s ∈ range K, cnt N j s * f s =
      ∑ s ∈ range K, cnt N (j + 1) s * (s * f (s - 1) + (j + 1 - s) * f (s + 1)) := by
  obtain ⟨K, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  have z1 : cnt N (j + 1) (K + 2) = 0 := cnt_of_gt (by omega)
  simp only [mul_add, sum_add_distrib]
  have e1 : ∑ s ∈ range (K + 2), (cnt N (j + 1) s : ℝ) * (s * f (s - 1)) =
      ∑ s ∈ range (K + 2), (cnt N (j + 1) (s + 1) : ℝ) * ((s + 1) * f s) := by
    rw [sum_range_succ', sum_range_succ _ (K + 1), show K + 1 + 1 = K + 2 from rfl, z1]
    simp
  have z2 : (cnt N (j + 1) (K + 1) : ℝ) * ((j + 1 - ((K + 1 : ℕ) : ℝ)) * f (K + 1 + 1)) = 0 := by
    rcases (by omega : j = K ∨ j < K) with rfl | h
    · push_cast; ring
    · rw [cnt_of_gt (by omega)]; simp
  rw [e1, sum_range_succ (fun s => (cnt N (j + 1) s : ℝ) * ((j + 1 - s) * f (s + 1))), z2,
    sum_range_succ', sum_range_succ' (fun s => (cnt N (j + 1) (s + 1) : ℝ) * ((s + 1) * f s)),
    mul_add, add_zero]
  have r0 := cnt_rec_zero N j
  rw [← mul_assoc, r0]
  have : (2 * (N : ℝ) - j) * ∑ s ∈ range (K + 1), (cnt N j (s + 1) : ℝ) * f (s + 1) =
      ∑ s ∈ range (K + 1), (cnt N (j + 1) (s + 1 + 1) : ℝ) * (((s + 1 : ℕ) + 1) * f (s + 1)) +
      ∑ s ∈ range (K + 1), (cnt N (j + 1) s : ℝ) * ((j + 1 - s) * f (s + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    have := cnt_rec_succ N j t
    push_cast
    linear_combination f (t + 1) * this
  rw [this]
  push_cast
  ring

lemma sum_cnt (N : ℕ) : ∀ j K, j < K → j ≤ 2 * N →
    ∑ s ∈ range K, (cnt N j s : ℝ) = (2 * N).choose j
  | 0, K, hK, _ => by
    rw [sum_eq_single_of_mem 0 (by simpa using hK) (fun s _ hs => by
      rw [cnt_of_gt (by omega)]; simp)]
    simp [cnt, M]
  | j + 1, K, hK, hj => by
    have h1 := sum_cnt_step N j K hK (fun _ => 1)
    have h2 := sum_cnt N j K (by omega) (by omega)
    have h3 := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq (2 * N) j)
    simp only [mul_one] at h1
    push_cast [Nat.cast_sub (by omega : j ≤ 2 * N)] at h3
    have h4 : ∑ s ∈ range K, (cnt N (j + 1) s : ℝ) * (s + (j + 1 - s)) =
        (∑ s ∈ range K, (cnt N (j + 1) s : ℝ)) * (j + 1) := by
      rw [sum_mul]; exact sum_congr rfl fun s _ => by ring
    rw [h2, h4] at h1
    have : (0 : ℝ) < j + 1 := by positivity
    refine mul_right_cancel₀ this.ne' ?_
    rw [← h1, h3]; ring

lemma sum_pats (N j : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ pats N j, 2 ^ p.1.card * f p.1.card = ∑ s ∈ range (j + 1), cnt N j s * f s := by
  have h1 : pats N j = ((univ : Finset (Fin N)).powerset.sigma fun I =>
      Iᶜ.powerset.filter fun F => I.card + 2 * F.card = j).image fun x => (x.1, x.2) := by
    ext ⟨I, F⟩
    simp only [pats, mem_filter, mem_univ, true_and, mem_image, mem_sigma, mem_powerset,
      subset_univ, Sigma.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨I, F, ⟨subset_compl_iff_disjoint_left.2 h, h'⟩, rfl, rfl⟩
    · rintro ⟨_, _, ⟨h, h'⟩, rfl, rfl⟩
      exact ⟨subset_compl_iff_disjoint_left.1 h, h'⟩
  rw [h1, sum_image (by rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h; simpa using h), sum_sigma]
  have h2 : ∀ I : Finset (Fin N), ∑ F ∈ Iᶜ.powerset.filter (fun F => I.card + 2 * F.card = j),
      (2 : ℝ) ^ I.card * f I.card = (if I.card ≤ j ∧ (j - I.card) % 2 = 0 then
        ((N - I.card).choose ((j - I.card) / 2) : ℝ) else 0) * (2 ^ I.card * f I.card) := by
    intro I
    rw [sum_const, nsmul_eq_mul]
    congr 1
    split_ifs with h
    · have : Iᶜ.powerset.filter (fun F => I.card + 2 * F.card = j) =
          Iᶜ.powersetCard ((j - I.card) / 2) := by
        ext F
        simp only [mem_filter, mem_powerset, mem_powersetCard]
        refine and_congr_right fun _ => ?_
        omega
      rw [this, card_powersetCard, card_compl, Fintype.card_fin]
    · rw [filter_eq_empty_iff.2]
      · simp
      · intro F _; omega
  simp only [h2]
  rw [sum_powerset_apply_card (fun s => (if s ≤ j ∧ (j - s) % 2 = 0 then
        ((N - s).choose ((j - s) / 2) : ℝ) else 0) * (2 ^ s * f s))]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ∀ s, (N.choose s : ℝ) * ((if s ≤ j ∧ (j - s) % 2 = 0 then
        ((N - s).choose ((j - s) / 2) : ℝ) else 0) * (2 ^ s * f s)) = cnt N j s * f s := by
    intro s
    unfold cnt M
    split_ifs <;> push_cast <;> ring
  simp only [h3]
  rw [sum_subset (range_subset_range.2 (Nat.le_add_right (N + 1) (j + 1))),
    sum_subset (range_subset_range.2 (Nat.le_add_left (j + 1) (N + 1)))]
  · intro s _ hs
    rw [cnt_of_gt (by simpa using hs)]; simp
  · intro s _ hs
    unfold cnt M
    rw [Nat.choose_eq_zero_of_lt (by simpa using hs)]; simp

/-- The probability that a uniform `j`-subset of `N` pairs has `s` singleton pairs. -/
noncomputable def q (N j s : ℕ) : ℝ := cnt N j s / (2 * N).choose j

lemma sum_q (N j K : ℕ) (hK : j < K) (hj : j ≤ 2 * N) : ∑ s ∈ range K, q N j s = 1 := by
  unfold q
  rw [← sum_div, sum_cnt N j K hK hj, div_self]
  exact_mod_cast (Nat.choose_pos hj).ne'

section average

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] (w : Ω → ℕ)

lemma avg_P {N B : ℕ} (hw : ∀ x, 0 < w x) (hB : ∀ ω : Fin N → Ω, 2 * ∑ i, w (ω i) < B) (j : ℕ) :
    ∑ ω : Fin N → Ω, P (pairSet (w ∘ ω) B) j =
      (Fintype.card Ω : ℝ) ^ N * ∑ s ∈ range (j + 1), q N j s * g w s := by
  have h1 : ∀ ω : Fin N → Ω, P (pairSet (w ∘ ω) B) j =
      (∑ p ∈ pats N j, (V (w ∘ ω) p.1 : ℝ)) / (2 * N).choose j := by
    intro ω
    have hle : ∀ i, (w ∘ ω) i < B := fun i => by
      have h2 := hB ω
      have h3 : w (ω i) ≤ ∑ i, w (ω i) :=
        single_le_sum (f := fun i => w (ω i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
      simp only [Function.comp]; omega
    unfold P
    rw [card_pairSet (d := w ∘ ω) (fun i => hw _) hle, W_pairSet (d := w ∘ ω) (fun i => hw _) (hB ω)]
    push_cast; rfl
  simp only [h1]
  rw [← sum_div, sum_comm]
  simp only [sum_V, Fintype.card_fin]
  rw [← mul_sum, sum_pats, mul_div_assoc, sum_div]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  unfold q; ring

/-- The expected difference of consecutive normalized counts, in terms of the drops of `g`. -/
lemma avg_diff {N B : ℕ} (hw : ∀ x, 0 < w x) (hB : ∀ ω : Fin N → Ω, 2 * ∑ i, w (ω i) < B)
    {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ 2 * N) :
    ∑ ω : Fin N → Ω, (P (pairSet (w ∘ ω) B) j - P (pairSet (w ∘ ω) B) (j - 1)) =
      (Fintype.card Ω : ℝ) ^ N * ∑ s ∈ range (j + 1), q N j s *
        ((j - s) / j * (g w s - g w (s + 1)) - s / j * (g w (s - 1) - g w s)) := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [sum_sub_distrib, avg_P w hw hB, avg_P w hw hB, ← mul_sub, Nat.add_sub_cancel]
  congr 1
  have h1 : ∑ s ∈ range (j + 1), q N j s * g w s = ∑ s ∈ range (j + 2), q N j s * g w s := by
    rw [sum_range_succ _ (j + 1), q, cnt_of_gt (Nat.lt_succ_self j)]; simp
  have h2 := sum_cnt_step N j (j + 2) (by omega) (g w)
  have h3 := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq (2 * N) j)
  push_cast [Nat.cast_sub (by omega : j ≤ 2 * N)] at h3
  have hc : (0 : ℝ) < (2 * N).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have hc' : (0 : ℝ) < (2 * N).choose (j + 1) := by exact_mod_cast Nat.choose_pos hjN
  have hj0 : (0 : ℝ) < j + 1 := by positivity
  have hN : (0 : ℝ) < 2 * N - j := by
    have : ((j + 1 : ℕ) : ℝ) ≤ (2 * N : ℕ) := by exact_mod_cast hjN
    push_cast at this; linarith
  have h4 : ∑ s ∈ range (j + 2), q N j s * g w s = ∑ s ∈ range (j + 2), q N (j + 1) s *
      ((s * g w (s - 1) + (j + 1 - s) * g w (s + 1)) / (j + 1)) := by
    unfold q
    have e1 : ∑ s ∈ range (j + 2), (cnt N j s : ℝ) / (2 * N).choose j * g w s =
        (∑ s ∈ range (j + 2), (cnt N j s : ℝ) * g w s) / (2 * N).choose j := by
      rw [sum_div]; exact sum_congr rfl fun _ _ => by ring
    have e2 : ∑ s ∈ range (j + 2), (cnt N (j + 1) s : ℝ) / (2 * N).choose (j + 1) *
        ((s * g w (s - 1) + (j + 1 - s) * g w (s + 1)) / (j + 1)) =
        (∑ s ∈ range (j + 2), (cnt N (j + 1) s : ℝ) *
          (s * g w (s - 1) + (j + 1 - s) * g w (s + 1))) /
          ((2 * N).choose (j + 1) * (j + 1)) := by
      rw [sum_div]; exact sum_congr rfl fun _ _ => by field_simp
    rw [e1, e2, ← h2, h3]
    field_simp
  rw [h1, h4, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  push_cast
  field_simp
  ring

end average

end GriffithsRestrictedSums
