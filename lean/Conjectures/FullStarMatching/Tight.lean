import Conjectures.FullStarMatching.Linear
import Conjectures.FullStarMatching.Plane

/-!
# Equality in (5)

If the linear program attains the common value of the two bounds in (5), the optimal graphs are
balanced and their nonadjacent pairs are exactly the pairs excluded by a letter. This gives lines
on the centers.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {s q : ℕ}

/-- The size of a residue class in `Fin n`. -/
theorem card_mod (n r j : ℕ) (hj : j < r) :
    (univ.filter fun x : Fin n => x.val % r = j).card = n / r + if j < n % r then 1 else 0 := by
  have hr : 0 < r := by omega
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (univ.filter fun x : Fin (n + 1) => x.val % r = j).card =
        (univ.filter fun x : Fin n => x.val % r = j).card + if n % r = j then 1 else 0 := by
      simp only [card_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [h1, ih]
    have h2 := Nat.div_add_mod n r
    have h3 := Nat.mod_lt n hr
    by_cases h4 : n % r + 1 = r
    · have h5 : (n + 1) / r = n / r + 1 := by
        rw [Nat.div_eq_iff_eq_mul_left hr ⟨n / r + 1, by rw [mul_add]; omega⟩, add_mul,
          mul_comm (n / r)]; omega
      have h6 : (n + 1) % r = 0 := by
        rw [show n + 1 = r * (n / r + 1) by rw [mul_add]; omega]; exact Nat.mul_mod_right _ _
      rw [h5, h6]; split_ifs <;> omega
    · have h5 : (n + 1) / r = n / r ∧ (n + 1) % r = n % r + 1 := by
        rw [Nat.div_mod_unique hr]; omega
      rw [h5.1, h5.2]; split_ifs <;> omega

/-- Nonadjacency in a balanced extremal graph. -/
theorem turan_classes {r : ℕ} (hr : 1 ≤ r) {T : SimpleGraph (Fin s)} (hT : T.CliqueFree (r + 1))
    (hn : ne T = SimpleGraph.turanNumber s r) :
    (∀ a c d, ¬ T.Adj a c → ¬ T.Adj c d → ¬ T.Adj a d) ∧
      ∀ a, ∃ j < r, (univ.filter fun c => a ≠ c ∧ ¬ T.Adj a c).card + 1 =
        s / r + if j < s % r then 1 else 0 := by
  have hM : T.IsTuranMaximal r := by
    refine ⟨hT, fun H _ hH => ?_⟩
    have h1 := ne_le_turan hH
    rw [Fintype.card_fin, ← hn] at h1
    unfold ne at h1
    convert h1
  refine ⟨fun a c d => hM.not_adj_trans, fun a => ?_⟩
  obtain ⟨f⟩ := hM.nonempty_iso_turanGraph
  refine ⟨(f a).val % r, Nat.mod_lt _ hr, ?_⟩
  have h1 := card_mod (Fintype.card (Fin s)) r ((f a).val % r) (Nat.mod_lt _ hr)
  have h2 : (univ.filter fun c => ¬ T.Adj a c).card =
      (univ.filter fun x : Fin (Fintype.card (Fin s)) => x.val % r = (f a).val % r).card := by
    refine card_equiv f.toEquiv fun c => ?_
    simp only [mem_filter, mem_univ, true_and]
    have h3 : T.Adj a c ↔ (f a).val % r ≠ (f c).val % r := by
      rw [← SimpleGraph.turanGraph_adj]; exact f.map_rel_iff.symm
    rw [h3, not_not]; exact eq_comm
  have h3 : (univ.filter fun c => ¬ T.Adj a c) = insert a (univ.filter fun c => a ≠ c ∧ ¬ T.Adj a c) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases h : c = a
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← h2, h3, card_insert_of_notMem (by simp)] at h1
  rw [h1]; simp only [Fintype.card_fin]

/-- A distribution on words, given by a weighted family with allowed graphs, attaining the common
value of the two bounds in (5). -/
structure Tight {ι : Type*} [Fintype ι] (b : Fin s → Fin s → Fin q) (z : ι → ℝ) (w : ι → Word s q)
    (T : ι → SimpleGraph (Fin s)) : Prop where
  nonneg : ∀ i, 0 ≤ z i
  allowed : ∀ i, z i ≠ 0 → Allowed b (w i) (T i)
  marg : ∀ a j, ∑ i ∈ univ.filter (fun i => w i a = j), z i = 1 / q
  value : ∑ i, z i * ne (T i) = lam q * (s.choose 2 : ℕ)
  turan : (SimpleGraph.turanNumber s (q - 1) : ℝ) = lam q * (s.choose 2 : ℕ)

section
variable {ι : Type*} [Fintype ι] {b : Fin s → Fin s → Fin q} {z : ι → ℝ} {w : ι → Word s q}
  {T : ι → SimpleGraph (Fin s)}

theorem Tight.sum_eq (hs : 1 ≤ s) (hq : 1 ≤ q) (h : Tight b z w T) : ∑ i, z i = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun i => w i ⟨0, hs⟩)
    (fun _ _ => mem_univ _), sum_congr rfl fun j _ => h.marg ⟨0, hs⟩ j]
  simp [hq0]

/-- Equation (11). -/
theorem Tight.adj_iff (hs : 1 ≤ s) (hq : 1 ≤ q) (h : Tight b z w T) {i : ι} (hi : z i ≠ 0)
    {a d : Fin s} (had : a ≠ d) : (T i).Adj a d ↔ w i a ≠ b a d := by
  refine ⟨fun h' => ((h.allowed i hi).1 h').2.1, fun hne => ?_⟩
  by_contra hno
  let f : ι × Fin s × Fin s → ℝ := fun x => z x.1 * if (T x.1).Adj x.2.1 x.2.2 then 1 else 0
  let g : ι × Fin s × Fin s → ℝ := fun x =>
    z x.1 * if x.2.1 = x.2.2 then 0 else if w x.1 x.2.1 ≠ b x.2.1 x.2.2 then 1 else 0
  have hf : ∑ x, f x = 2 * (lam q * (s.choose 2 : ℕ)) := by
    rw [← h.value, mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have h1 : (2 * ne (T i) : ℝ) = ∑ a, ∑ c, if (T i).Adj a c then 1 else 0 := by
      exact_mod_cast two_mul_ne (T i)
    simp only [f]
    rw [← mul_sum, Fintype.sum_prod_type, ← h1]; ring
  have hg : ∑ x, g x = 2 * (lam q * (s.choose 2 : ℕ)) := by
    rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
    have h1 : ∀ a d : Fin s, ∑ i, g (i, a, d) = lam q - if a = d then lam q else 0 := by
      intro a d
      by_cases had : a = d
      · simp [g, had]
      · have h2 := h.marg a (b a d)
        have h3 := h.sum_eq hs hq
        rw [sum_filter] at h2
        have h4 : ∀ i, g (i, a, d) = z i - if w i a = b a d then z i else 0 := by
          intro i; by_cases h5 : w i a = b a d <;> simp [g, had, h5]
        rw [sum_congr rfl fun i _ => h4 i, sum_sub_distrib, h2, h3]
        simp [had, lam]
    simp_rw [h1, sum_sub_distrib, sum_ite_eq]
    rw [Nat.cast_choose_two]; simp; ring
  have hle : ∀ x ∈ univ, f x ≤ g x := by
    rintro ⟨i, a, d⟩ -
    by_cases hz : z i = 0
    · simp [f, g, hz]
    · refine mul_le_mul_of_nonneg_left ?_ (h.nonneg i)
      by_cases h1 : (T i).Adj a d
      · have := (h.allowed i hz).1 h1
        simp [h1, this.1, this.2.1]
      · simp only [h1, ite_false]; split_ifs <;> norm_num
  have h1 := (sum_eq_sum_iff_of_le hle).1 (hf.trans hg.symm) (i, a, d) (mem_univ _)
  simp [f, g, hno, had, hne] at h1
  exact hi h1.symm

theorem Tight.ne_eq (hs : 1 ≤ s) (hq : 2 ≤ q) (h : Tight b z w T) {i : ι} (hi : z i ≠ 0) :
    ne (T i) = SimpleGraph.turanNumber s (q - 1) := by
  have hle : ∀ i, z i ≠ 0 → ne (T i) ≤ SimpleGraph.turanNumber s (q - 1) := by
    intro i hi
    have h2 : (T i).CliqueFree (q - 1 + 1) := by
      rw [Nat.sub_add_cancel (by omega)]; exact (h.allowed i hi).2
    simpa using ne_le_turan h2
  have h1 : ∑ i, z i * ne (T i) = ∑ i, z i * SimpleGraph.turanNumber s (q - 1) := by
    rw [← sum_mul, h.sum_eq hs (by omega), one_mul, h.value, h.turan]
  have h2 := (sum_eq_sum_iff_of_le (s := univ) fun i _ => by
    by_cases hz : z i = 0
    · simp [hz]
    · have h3 : (ne (T i) : ℝ) ≤ SimpleGraph.turanNumber s (q - 1) := Nat.cast_le.2 (hle i hz)
      exact mul_le_mul_of_nonneg_left h3 (h.nonneg i)).1 h1 i (mem_univ i)
  have h3 := mul_left_cancel₀ hi h2
  exact_mod_cast h3

/-- Every letter at every center is used. -/
theorem Tight.exists_letter (hq : 1 ≤ q) (h : Tight b z w T) (a : Fin s) (j : Fin q) :
    ∃ i, z i ≠ 0 ∧ w i a = j := by
  by_contra! hno
  have h1 := h.marg a j
  rw [sum_eq_zero fun i hi => by
    by_contra hz; exact hno i hz (mem_filter.1 hi).2] at h1
  have : (0 : ℝ) < 1 / q := by positivity
  linarith

/-- The lines through the centers and their sizes. -/
theorem Tight.lines (hs : 1 ≤ s) (hq : 2 ≤ q) (h : Tight b z w T) :
    IsLines b ∧ ∀ a j, ∃ j' < q - 1, ldeg b a j + 1 =
      s / (q - 1) + if j' < s % (q - 1) then 1 else 0 := by
  have hT : ∀ i, z i ≠ 0 → (T i).CliqueFree (q - 1 + 1) := by
    intro i hi; rw [Nat.sub_add_cancel (by omega)]; exact (h.allowed i hi).2
  constructor
  · intro a c d h1 h2 h3 h4
    obtain ⟨i, hi, hw⟩ := h.exists_letter (by omega) a (b a c)
    have k1 : ¬ (T i).Adj a c := by rw [h.adj_iff hs (by omega) hi h1]; simp [hw]
    have k2 : ¬ (T i).Adj a d := by rw [h.adj_iff hs (by omega) hi h2]; simp [hw, h4]
    have k3 : ¬ (T i).Adj c a := fun e => k1 e.symm
    have k4 := (turan_classes (by omega) (hT i hi) (h.ne_eq hs hq hi)).1 c a d k3 k2
    rw [h.adj_iff hs (by omega) hi h1.symm, not_not] at k3
    rw [h.adj_iff hs (by omega) hi h3, not_not] at k4
    rw [← k3, ← k4]
  · intro a j
    obtain ⟨i, hi, hw⟩ := h.exists_letter (by omega) a j
    obtain ⟨j', h1, h2⟩ := (turan_classes (by omega) (hT i hi) (h.ne_eq hs hq hi)).2 a
    refine ⟨j', h1, ?_⟩
    rw [← h2, ldeg]
    congr 2
    ext c
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_right fun hac => ?_
    rw [h.adj_iff hs (by omega) hi hac, not_not, hw]; exact eq_comm

end

theorem sum_ldeg {A : Type*} [Fintype A] (b : A → A → Fin q) (a : A) :
    ∑ j, ldeg b a j = Fintype.card A - 1 := by
  have h1 : (univ.filter fun c => a ≠ c).card = Fintype.card A - 1 := by
    rw [← card_univ, ← card_erase_of_mem (mem_univ a)]
    congr 1; ext c; simp [eq_comm]
  rw [← h1, card_eq_sum_card_fiberwise (f := b a) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [ldeg, filter_filter]

section Sizes

variable {r : ℕ}

theorem sizes_full (hr : 2 ≤ r) {b : Fin (r ^ 2) → Fin (r ^ 2) → Fin (r + 1)}
    (h : ∀ a j, ∃ j' < r, ldeg b a j + 1 = r ^ 2 / r + if j' < r ^ 2 % r then 1 else 0) (a) (j) :
    ldeg b a j = r - 1 := by
  obtain ⟨j', -, h1⟩ := h a j
  have h2 : r ^ 2 / r = r := by rw [pow_two]; exact Nat.mul_div_cancel _ (by omega)
  have h3 : r ^ 2 % r = 0 := by rw [pow_two]; exact Nat.mul_mod_left _ _
  rw [h2, h3] at h1
  simp at h1; omega

theorem sq_sub_one (hr : 2 ≤ r) : (r ^ 2 - 1) / r = r - 1 ∧ (r ^ 2 - 1) % r = r - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
  rw [Nat.div_mod_unique (by omega)]
  refine ⟨?_, by omega⟩
  have : (t + 2) ^ 2 = (t + 2) * (t + 1) + (t + 1) + 1 := by ring
  rw [this]; simp only [Nat.add_sub_cancel, show t + 2 - 1 = t + 1 by omega]; omega

theorem sizes_punctured (hr : 2 ≤ r) {b : Fin (r ^ 2 - 1) → Fin (r ^ 2 - 1) → Fin (r + 1)}
    (h : ∀ a j, ∃ j' < r, ldeg b a j + 1 =
      (r ^ 2 - 1) / r + if j' < (r ^ 2 - 1) % r then 1 else 0) :
    ∃ σ : Fin (r ^ 2 - 1) → Fin (r + 1),
      ∀ a j, ldeg b a j + (if j = σ a then 1 else 0) = r - 1 := by
  have h1 : ∀ a j, ldeg b a j = r - 1 ∨ ldeg b a j + 1 = r - 1 := by
    intro a j
    obtain ⟨j', -, h1⟩ := h a j
    rw [(sq_sub_one hr).1, (sq_sub_one hr).2] at h1
    split_ifs at h1 <;> omega
  have h2 : ∀ a, ∃ j, ∀ j', ldeg b a j' + (if j' = j then 1 else 0) = r - 1 := by
    intro a
    have h3 : ∀ j, ldeg b a j + (if ldeg b a j + 1 = r - 1 then 1 else 0) = r - 1 := by
      intro j; rcases h1 a j with h | h <;> split_ifs <;> omega
    have h4 := sum_congr rfl fun j (_ : j ∈ (univ : Finset (Fin (r + 1)))) => h3 j
    rw [sum_add_distrib, sum_ldeg, sum_const, card_univ, Fintype.card_fin, Fintype.card_fin,
      ← card_filter, smul_eq_mul] at h4
    have h5 : (r + 1) * (r - 1) = r ^ 2 - 1 := by
      obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      have : (t + 1) ^ 2 = (t + 1 + 1) * t + 1 := by ring
      rw [this]; simp
    have h6 : 2 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
    obtain ⟨j, hj⟩ := card_eq_one.1 (show (univ.filter fun j => ldeg b a j + 1 = r - 1).card = 1
      by omega)
    refine ⟨j, fun j' => ?_⟩
    have h7 : ldeg b a j' + 1 = r - 1 ↔ j' = j := by
      have h8 : j' ∈ (univ.filter fun j => ldeg b a j + 1 = r - 1) ↔ j' ∈ ({j} : Finset _) := by
        rw [hj]
      simpa using h8
    have := h3 j'
    simp only [h7] at this
    exact this
  choose σ hσ using h2
  exact ⟨σ, hσ⟩

end Sizes

end FullStarMatching
