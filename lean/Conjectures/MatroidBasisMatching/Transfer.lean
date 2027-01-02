import Conjectures.MatroidBasisMatching.Crossing

/-!
# Transferring units between the final two tests of a chain

The sets avoiding a chain of tests are counted by rows (`Rows.lean`).  `Ev` is the number of
`r`-sets avoiding the earlier tests and two final tests with cores of sizes `A < W`.  `transfer`
is the written inequality (1): as units move between the last two tests, the number of avoiding
sets is at least its smaller endpoint value.  `exists_single` iterates this to a single test.
-/

namespace MatroidBasisMatching

open Finset

section Rows

lemma cut_add (k : ℕ) (y z : ℕ → ℕ) :
    cut k (fun j => y j + z j) = fun j => cut k y j + cut k z j := by
  ext j; simp only [cut]; split_ifs <;> rfl

lemma iter_pos {z : ℕ → ℕ} {s : ℕ} (hs : 1 ≤ s) (hz : ∀ j < s, 0 < z j) (e : ℕ) :
    ∀ j < s + e, 0 < adj^[e] z j := by
  induction e with
  | zero => exact hz
  | succ e ih =>
    intro j hj
    rw [Function.iterate_succ_apply']
    rcases j with _ | j
    · rw [adj_zero]; exact ih 0 (by omega)
    · rw [adj_succ]; exact Nat.add_pos_right _ (ih j (by omega))

lemma iter_zero {z : ℕ → ℕ} {s : ℕ} (hz : ∀ j, s ≤ j → z j = 0) (e : ℕ) :
    ∀ j, s + e ≤ j → adj^[e] z j = 0 := by
  induction e with
  | zero => exact hz
  | succ e ih =>
    intro j hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply', adj_succ, ih _ (by omega), ih _ (by omega)]

lemma cut_eq_self {z : ℕ → ℕ} {t : ℕ} (hz : ∀ j, t ≤ j → z j = 0) : cut t z = z := by
  ext j; rw [cut]; split_ifs with h
  · rfl
  · exact (hz j (by omega)).symm

end Rows

section Transfer

variable (Y : ℕ → ℕ) (D₀ n r t k : ℕ)

/-- Number of `r`-sets avoiding the earlier tests (row `Y` at position `D₀`) and the tests with
cores of sizes `A`, `W` and thresholds `t`, `k`. -/
def Ev (A W : ℕ) : ℕ := adj^[n - W] (cut k (adj^[W - A] (cut t (adj^[A - D₀] Y)))) r

/-- The sets newly accepted when the smaller core grows by `t`. -/
def Gn (A W : ℕ) : ℕ := ∑ x ∈ range t, ∑ i ∈ range (k - t),
  adj^[A + x - D₀] Y (t - 1) * (W - A - x - 1).choose i * (n - W).choose (r - t - i)

/-- The sets no longer accepted when the larger core then shrinks by `k - t`. -/
def Ls (A W : ℕ) : ℕ := ∑ h ∈ range (k - t), ∑ j ∈ range t,
  adj^[A + t - D₀] Y j * (W - A - t - h - 1).choose (k - 1 - j) * (n - W + h).choose (r - k)

variable {Y D₀ n r t k}

lemma Ev_succ_left {A W : ℕ} (ht : 1 ≤ t) (hkr : k ≤ r) (hA : D₀ ≤ A)
    (hAW : A < W) : Ev Y D₀ n r t k A W = Ev Y D₀ n r t k (A + 1) W +
      ∑ i ∈ range (k - t), adj^[A - D₀] Y (t - 1) * (W - A - 1).choose i *
        (n - W).choose (r - t - i) := by
  rw [Ev, show W - A = (W - A - 1) + 1 by omega, Function.iterate_succ_apply, adj_cut t ht,
    iter_add, cut_add, iter_add]
  beta_reduce
  rw [← Function.iterate_succ_apply' adj, Ev, show W - (A + 1) = W - A - 1 by omega,
    show A + 1 - D₀ = (A - D₀).succ by omega]
  congr 1
  rw [iter_eq_sum]
  set c := adj^[A - D₀] Y (t - 1)
  have e : ∀ j ∈ range (r + 1), cut k (adj^[W - A - 1] fun j => if j = t then c else 0) j *
      (n - W).choose (r - j) = if j ∈ Ico t k then
        c * (W - A - 1).choose (j - t) * (n - W).choose (r - j) else 0 := by
    intro j _
    rw [cut, iter_point]
    by_cases h1 : j < k
    · by_cases h2 : t ≤ j
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (mem_Ico.2 ⟨h2, h1⟩)]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (by rw [mem_Ico]; omega), zero_mul]
    · rw [ite_eq_right h1, ite_eq_right (by rw [mem_Ico]; omega), zero_mul]
  rw [sum_congr rfl e, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (by
    intro j hj; rw [mem_Ico] at hj; rw [mem_range]; omega), sum_Ico_eq_sum_range]
  exact sum_congr rfl fun i _ => by
    rw [show t + i - t = i by omega, show r - (t + i) = r - t - i by omega, Nat.add_sub_cancel]

lemma Ev_add_left (ht : 1 ≤ t) (hkr : k ≤ r) {A W : ℕ} (hA : D₀ ≤ A)
    (hAW : A + t ≤ W) :
    Ev Y D₀ n r t k A W = Ev Y D₀ n r t k (A + t) W + Gn Y D₀ n r t k A W := by
  suffices h : ∀ s ≤ t, Ev Y D₀ n r t k A W = Ev Y D₀ n r t k (A + s) W +
      ∑ x ∈ range s, ∑ i ∈ range (k - t),
        adj^[A + x - D₀] Y (t - 1) * (W - A - x - 1).choose i * (n - W).choose (r - t - i) from
    h t le_rfl
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    rw [ih (by omega), sum_range_succ, Ev_succ_left ht hkr (by omega : D₀ ≤ A + s) (by omega),
      show W - (A + s) - 1 = W - A - s - 1 by omega, ← add_assoc A s 1]
    ring

lemma Ev_pred_right (htk : t < k) (hkr : k ≤ r) {A W : ℕ} (hAW : A ≤ W) (hWn : W < n) :
    Ev Y D₀ n r t k A W = Ev Y D₀ n r t k A (W + 1) +
      ∑ j ∈ range t, adj^[A - D₀] Y j * (W - A).choose (k - 1 - j) * (n - W - 1).choose (r - k) := by
  rw [Ev, show n - W = (n - W - 1) + 1 by omega, Function.iterate_succ_apply,
    adj_cut k (by omega), iter_add]
  beta_reduce
  rw [← Function.iterate_succ_apply' adj, Ev, show n - (W + 1) = n - W - 1 by omega,
    show W + 1 - A = (W - A).succ by omega]
  congr 1
  rw [iter_point, ite_eq_left hkr, iter_eq_sum, sum_mul, show k - 1 + 1 = k by omega]
  have hs : range t ⊆ range k := range_subset_range.2 htk.le
  rw [← sum_subset hs]
  · exact sum_congr rfl fun j hj => by rw [cut, ite_eq_left (mem_range.1 hj)]; simp
  · intro j _ hj
    rw [cut, ite_eq_right (by rw [mem_range] at hj; exact hj)]; simp

lemma Ev_sub_right (htk : t < k) (hkr : k ≤ r) {A W : ℕ} (hAW : A + t + (k - t) ≤ W)
    (hWn : W ≤ n) :
    Ev Y D₀ n r t k (A + t) (W - (k - t)) =
      Ev Y D₀ n r t k (A + t) W + Ls Y D₀ n r t k A W := by
  suffices h : ∀ s ≤ k - t, Ev Y D₀ n r t k (A + t) (W - s) = Ev Y D₀ n r t k (A + t) W +
      ∑ h ∈ range s, ∑ j ∈ range t, adj^[A + t - D₀] Y j *
        (W - A - t - h - 1).choose (k - 1 - j) * (n - W + h).choose (r - k) from h _ le_rfl
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    rw [Ev_pred_right htk hkr (by omega : A + t ≤ W - (s + 1)) (by omega),
      show W - (s + 1) + 1 = W - s by omega, ih (by omega), sum_range_succ,
      show W - (s + 1) - (A + t) = W - A - t - s - 1 by omega,
      show n - (W - (s + 1)) - 1 = n - W + s by omega]
    ring

/-- The written comparison of gains and losses as one more unit is transferred. -/
lemma cross_gain_loss {t₀ : ℕ} (hLC : LC Y) (ht₀ : 1 ≤ t₀) (hY : ∀ j < t₀, 0 < Y j)
    (htk : t < k) {A W : ℕ} (hA : D₀ + (t - t₀) ≤ A) (hAW : A + t + (2 * k - t) + (k - t) ≤ W)
    (hWn : W ≤ n) :
    Gn Y D₀ n r t k A W * Ls Y D₀ n r t k (A + t) (W - (k - t)) ≤
      Gn Y D₀ n r t k (A + t) (W - (k - t)) * Ls Y D₀ n r t k A W := by
  simp only [Gn, Ls, sum_mul_sum]
  refine sum_le_sum fun x hx => sum_le_sum fun h hh => ?_
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [mem_range] at hx hh hi hj
  have pos : ∀ e, t - t₀ ≤ e → ∀ l < t, 0 < adj^[e] Y l := fun e he l hl =>
    iter_pos ht₀ hY e l (by omega)
  have c1 := row_chain hLC (A + x - D₀) (t - x) (show j ≤ t - 1 by omega)
    (pos _ (by omega) _ (by omega)) (pos _ (by omega) _ hj) t
  have c2 := choose_cross (x := W - (k - t) - (A + t) - t - h - 1)
    (y := W - (k - t) - (A + t) - x - 1) (u := i) (v := k - 1 - j) (by omega) (by omega) k
  have c3 := choose_cross (x := n - W) (y := n - W + h) (u := r - k) (v := r - t - i)
    (by omega) (by omega) (k - t)
  rw [show A + x - D₀ + (t - x) + t = A + t + t - D₀ by omega,
    show A + x - D₀ + t = A + t + x - D₀ by omega,
    show A + x - D₀ + (t - x) = A + t - D₀ by omega] at c1
  rw [show W - (k - t) - (A + t) - t - h - 1 + k = W - A - t - h - 1 by omega,
    show W - (k - t) - (A + t) - x - 1 + k = W - A - x - 1 by omega] at c2
  rw [show n - W + h + (k - t) = n - (W - (k - t)) + h by omega,
    show n - W + (k - t) = n - (W - (k - t)) by omega] at c3
  calc _ = (adj^[A + x - D₀] Y (t - 1) * adj^[A + t + t - D₀] Y j) *
        ((W - (k - t) - (A + t) - t - h - 1).choose (k - 1 - j) * (W - A - x - 1).choose i) *
        ((n - W).choose (r - t - i) * (n - (W - (k - t)) + h).choose (r - k)) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul c1 c2) c3
    _ = _ := by ring

lemma Ls_pos {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hY : ∀ j < t₀, 0 < Y j) (ht : 1 ≤ t) (htk : t < k)
    {A W : ℕ} (hA : D₀ + (t - t₀) ≤ A) (hAW : A + t + 1 + (k - t) ≤ W) (hWn : W + (r - k) ≤ n) :
    0 < Ls Y D₀ n r t k A W := by
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by rw [mem_range]; omega, ?_⟩
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨t - 1, by rw [mem_range]; omega, ?_⟩
  refine Nat.mul_pos (Nat.mul_pos (iter_pos ht₀ hY _ _ (by omega)) (Nat.choose_pos (by omega)))
    (Nat.choose_pos (by omega))

/-- **Transferring units** (written inequality (1) of the chain argument): with `a` units at
threshold `t` and `c - a` at threshold `k > t`, the number of avoiding sets is at least the
smaller of its values at `a = 0` and `a = c`. -/
theorem transfer {t₀ S c a : ℕ} (hLC : LC Y) (ht₀ : 1 ≤ t₀) (hY : ∀ j < t₀, 0 < Y j)
    (ht₀t : t₀ ≤ t) (htk : t < k) (hkr : k ≤ r)
    (hn : S + (c + 1) * k - 1 + (r - k) ≤ n) (ha : a ≤ c) :
    let E := fun a => Ev Y (S + t₀ - 1) n r t k (S + a * t + t - 1)
      (S + a * t + (c - a) * k + k - 1)
    min (E 0) (E c) ≤ E a := by
  intro E
  set D₀ := S + t₀ - 1 with hD
  let A := fun a => S + a * t + t - 1
  let W := fun a => S + a * t + (c - a) * k + k - 1
  have hc1 : (c + 1) * k = c * k + k := by ring
  have hWn : ∀ a ≤ c, W a + (r - k) ≤ n := by
    intro a ha
    have h1 : a * t ≤ a * k := Nat.mul_le_mul_left _ htk.le
    have h2 : a * k + (c - a) * k = c * k := by rw [← Nat.add_mul, Nat.add_sub_cancel' ha]
    simp only [W]; omega
  have hA : ∀ a, D₀ + (t - t₀) ≤ A a := by intro a; simp only [A]; omega
  have hAs : ∀ a, A (a + 1) = A a + t := by
    intro a; simp only [A]; rw [Nat.add_mul]; omega
  have hck : ∀ a < c, (c - a) * k = (c - (a + 1)) * k + k := by
    intro a ha; rw [show c - a = c - (a + 1) + 1 by omega]; ring
  have hWs : ∀ a < c, W (a + 1) = W a - (k - t) := by
    intro a ha
    simp only [W]; rw [hck a ha, Nat.add_mul]; omega
  have hgap : ∀ a < c, A a + t + (k - t) + (k - t) ≤ W a := by
    intro a ha
    simp only [A, W]; rw [hck a ha]; omega
  have step : ∀ a < c, E (a + 1) + Gn Y D₀ n r t k (A a) (W a) =
      E a + Ls Y D₀ n r t k (A a) (W a) := by
    intro a ha
    have h1 := Ev_add_left (Y := Y) (D₀ := D₀) (n := n) (by omega : 1 ≤ t) hkr
      (show D₀ ≤ A a by have := hA a; omega) (show A a + t ≤ W a by have := hgap a ha; omega)
    have h2 := Ev_sub_right (Y := Y) (D₀ := D₀) (n := n) htk hkr
      (show A a + t + (k - t) ≤ W a by have := hgap a ha; omega)
      (by have := hWn a ha.le; omega)
    rw [← hWs a ha, ← hAs a] at h2
    rw [← hAs a] at h1
    change Ev Y D₀ n r t k (A (a + 1)) (W (a + 1)) + _ = Ev Y D₀ n r t k (A a) (W a) + _
    omega
  have sign : ∀ a, a + 1 < c → E (a + 1) ≤ E a → E (a + 2) ≤ E (a + 1) := by
    intro a ha hle
    have s1 := step a (by omega)
    have s2 := step (a + 1) ha
    have hL := Ls_pos (r := r) (n := n) (k := k) ht₀ hY (by omega : 1 ≤ t) htk (hA a)
      (by have := hgap a (by omega); omega) (hWn a (by omega))
    have hx := cross_gain_loss (r := r) (n := n) hLC ht₀ hY htk (hA a) (W := W a)
      (by have h1 := hck a (by omega); have h2 := hck (a + 1) ha
          simp only [A, W]; rw [h1, h2]; omega)
      (by have := hWn a (by omega); omega)
    rw [← hWs a (by omega), ← hAs a] at hx
    have hGL : Ls Y D₀ n r t k (A a) (W a) ≤ Gn Y D₀ n r t k (A a) (W a) := by omega
    have h3 := (Nat.mul_le_mul_right (Ls Y D₀ n r t k (A (a + 1)) (W (a + 1))) hGL).trans hx
    rw [mul_comm (Gn Y D₀ n r t k (A (a + 1)) (W (a + 1)))] at h3
    have h4 := Nat.le_of_mul_le_mul_left h3 hL
    change E (a + 1 + 1) ≤ E (a + 1)
    omega
  by_cases h : ∃ j, j < a ∧ E (j + 1) ≤ E j
  · obtain ⟨j, hja, hj⟩ := h
    have dn : ∀ i, j ≤ i → i < c → E (i + 1) ≤ E i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => hj
      | succ i _ ih => exact fun hq => sign i hq (ih (by omega))
    have : ∀ i, a ≤ i → i ≤ c → E i ≤ E a := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i _ ih => exact fun hq => (dn i (by omega) hq).trans (ih (by omega))
    exact min_le_of_right_le (this c ha le_rfl)
  · push Not at h
    have : ∀ i, i ≤ a → E 0 ≤ E i := by
      intro i
      induction i with
      | zero => exact fun _ => le_rfl
      | succ i ih => exact fun hi => (ih (by omega)).trans (h i hi).le
    exact min_le_of_left_le (this a le_rfl)

end Transfer

section Lists

/-- Total packed size of a list of tests `(count, threshold)`, last test first. -/
def packed : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: L => packed L + x.1 * x.2

/-- The last threshold of a list of tests (`1` for the empty list). -/
def lastT : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: _ => x.2

/-- The size `S_i + t_i - 1` of the last enlarged core. -/
def coreSize (L : List (ℕ × ℕ)) : ℕ := packed L + lastT L - 1

/-- The row of subsets of the last enlarged core that avoid all tests of the list. -/
def avoidRow : List (ℕ × ℕ) → ℕ → ℕ
  | [] => unit0
  | x :: L => cut x.2 (adj^[coreSize (x :: L) - coreSize L] (avoidRow L))

/-- The sum of the counts. -/
def total : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: L => total L + x.1

/-- Strictly increasing thresholds (last test first), all between `1` and `r`. -/
def Valid (r : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | x :: L => lastT L ≤ x.2 ∧ (L = [] ∨ lastT L < x.2) ∧ x.2 ≤ r ∧ Valid r L

/-- The number of `r`-subsets of an `n`-set avoiding all enlarged tests of the list. -/
def avoidCount (n r : ℕ) (L : List (ℕ × ℕ)) : ℕ := adj^[n - coreSize L] (avoidRow L) r

lemma Valid.one_le {r : ℕ} : ∀ {L : List (ℕ × ℕ)}, Valid r L → 1 ≤ lastT L
  | [], _ => le_rfl
  | _ :: _, h => (Valid.one_le h.2.2.2).trans h.1

lemma Valid.packed_le {r : ℕ} : ∀ {L : List (ℕ × ℕ)}, Valid r L → packed L ≤ total L * lastT L
  | [], _ => by simp [packed]
  | x :: L, h => by
    have h1 := Valid.packed_le h.2.2.2
    have h2 := Nat.mul_le_mul_left (total L) h.1
    simp only [packed, total, lastT]
    rw [Nat.add_mul]; omega

lemma coreSize_sub {x : ℕ × ℕ} {L : List (ℕ × ℕ)} {r : ℕ} (h : Valid r (x :: L)) :
    coreSize (x :: L) - coreSize L = x.1 * x.2 + (x.2 - lastT L) ∧
      coreSize L ≤ coreSize (x :: L) := by
  have h1 := Valid.one_le h.2.2.2
  have h2 := h.1
  simp only [coreSize, packed]
  change packed L + x.1 * x.2 + x.2 - 1 - (packed L + lastT L - 1) = _ ∧
    _ ≤ packed L + x.1 * x.2 + x.2 - 1
  omega

lemma avoidRow_spec {r : ℕ} : ∀ {L : List (ℕ × ℕ)}, Valid r L →
    LC (avoidRow L) ∧ (∀ j < lastT L, 0 < avoidRow L j) ∧ ∀ j, lastT L ≤ j → avoidRow L j = 0
  | [], _ => ⟨lc_unit0, fun j hj => by
      have : j = 0 := by simp only [lastT] at hj; omega
      subst this; simp [avoidRow, unit0], fun j hj => by
      have : j ≠ 0 := by simp only [lastT] at hj; omega
      simp [avoidRow, unit0, this]⟩
  | x :: L, h => by
    obtain ⟨h1, h2, _⟩ := avoidRow_spec h.2.2.2
    refine ⟨(h1.iter _).cut _, fun j hj => ?_, fun j hj => ?_⟩
    · change j < x.2 at hj
      have e := (coreSize_sub h).1
      rw [avoidRow, cut, ite_eq_left hj]
      exact iter_pos (Valid.one_le h.2.2.2) h2 _ _ (by omega)
    · change x.2 ≤ j at hj
      rw [avoidRow, cut, ite_eq_right (by omega)]

lemma avoidRow_zero {k r : ℕ} {L : List (ℕ × ℕ)} (h : Valid r ((0, k) :: L)) :
    avoidRow ((0, k) :: L) = adj^[k - lastT L] (avoidRow L) ∧
      coreSize ((0, k) :: L) = coreSize L + (k - lastT L) := by
  obtain ⟨e1, e2⟩ := coreSize_sub h
  have h1 : lastT L ≤ k := h.1
  simp only [zero_mul, zero_add] at e1
  refine ⟨?_, by omega⟩
  rw [avoidRow, e1]
  exact cut_eq_self fun j hj => iter_zero (avoidRow_spec h.2.2.2).2.2 _ _ (by omega)

/-- A final test with count zero is redundant. -/
lemma avoidCount_zero {n k r : ℕ} {L : List (ℕ × ℕ)} (h : Valid r ((0, k) :: L))
    (hn : coreSize ((0, k) :: L) ≤ n) : avoidCount n r ((0, k) :: L) = avoidCount n r L := by
  obtain ⟨h1, h2⟩ := avoidRow_zero h
  rw [avoidCount, avoidCount, h1, ← Function.iterate_add_apply]
  exact congrArg (fun m => adj^[m] (avoidRow L) r) (by omega)

/-- A penultimate test with count zero is redundant. -/
lemma avoidCount_zero' {n b k t r : ℕ} {L : List (ℕ × ℕ)} (h : Valid r ((b, k) :: (0, t) :: L)) :
    avoidCount n r ((b, k) :: (0, t) :: L) = avoidCount n r ((b, k) :: L) := by
  obtain ⟨h1, h2⟩ := avoidRow_zero h.2.2.2
  obtain ⟨e1, e2⟩ := coreSize_sub h
  have e3 : coreSize ((b, k) :: (0, t) :: L) = coreSize ((b, k) :: L) := by
    simp [coreSize, packed, lastT]
  have e4 : avoidRow ((b, k) :: (0, t) :: L) = avoidRow ((b, k) :: L) := by
    change cut k (adj^[coreSize ((b, k) :: (0, t) :: L) - coreSize ((0, t) :: L)]
      (avoidRow ((0, t) :: L))) = cut k (adj^[coreSize ((b, k) :: L) - coreSize L] (avoidRow L))
    rw [h1, ← Function.iterate_add_apply]
    exact congrArg (fun m => cut k (adj^[m] (avoidRow L))) (by omega)
  rw [avoidCount, avoidCount, e3, e4]

/-- **Reduction to one test.**  If the counts sum to `c` and `n ≥ (c + 1) r`, some single test
with core size `(c + 1) t - 1` has at most as many avoiding sets. -/
theorem exists_single {n r c : ℕ} (hn : (c + 1) * r ≤ n) (hc : 1 ≤ c) : ∀ (m : ℕ)
    (L : List (ℕ × ℕ)), L.length = m → Valid r L → total L = c →
      ∃ t, 1 ≤ t ∧ t ≤ r ∧ avoidCount n r [(c, t)] ≤ avoidCount n r L := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro L hm hV ht
    match L, hm, hV, ht with
    | [], _, _, ht => simp only [total] at ht; omega
    | [(a, t)], _, hV, ht =>
      simp only [total, zero_add] at ht
      subst ht
      exact ⟨t, hV.1, hV.2.2.1, le_rfl⟩
    | (b, k) :: (a, t) :: L', hm, hV, ht =>
      obtain ⟨hk1, hk2, hkr, hV1⟩ := hV
      obtain ⟨ht1, ht2, htr, hV'⟩ := hV1
      have htk : t < k := by
        rcases hk2 with h | h
        · simp at h
        · exact h
      change lastT L' ≤ t at ht1
      change L' = [] ∨ lastT L' < t at ht2
      change k ≤ r at hkr
      change t ≤ r at htr
      simp only [total] at ht
      set e := a + b with he
      have hone := Valid.one_le hV'
      obtain ⟨hLC, hpos, -⟩ := avoidRow_spec hV'
      have hpk := Valid.packed_le hV'
      have v1 : Valid r ((e, k) :: L') := ⟨ht1.trans htk.le, Or.inr (ht1.trans_lt htk), hkr, hV'⟩
      have v2 : Valid r ((e, t) :: L') := ⟨ht1, ht2, htr, hV'⟩
      have v3 : ∀ x y, Valid r ((x, k) :: (y, t) :: L') := fun x y =>
        ⟨htk.le, Or.inr htk, hkr, ht1, ht2, htr, hV'⟩
      have hsize : packed L' + (e + 1) * k - 1 + (r - k) ≤ n := by
        have h1 : packed L' ≤ total L' * k :=
          hpk.trans (Nat.mul_le_mul_left _ (ht1.trans htk.le))
        have h2 : total L' * k + (e + 1) * k = (c + 1) * k := by
          rw [← Nat.add_mul]; congr 1; omega
        have h3 : (c + 1) * k + (c + 1) * (r - k) = (c + 1) * r := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' hkr]
        have h4 : 1 * (r - k) ≤ (c + 1) * (r - k) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hE : ∀ x ≤ e, avoidCount n r ((e - x, k) :: (x, t) :: L') =
          Ev (avoidRow L') (packed L' + lastT L' - 1) n r t k (packed L' + x * t + t - 1)
            (packed L' + x * t + (e - x) * k + k - 1) := by
        intro x _; rfl
      have htr' := transfer (n := n) (S := packed L') (c := e) (a := a) hLC hone hpos ht1 htk hkr
        hsize (by omega)
      simp only at htr'
      rw [← hE 0 (by omega), ← hE e le_rfl, ← hE a (by omega), show e - a = b by omega,
        Nat.sub_zero, Nat.sub_self, avoidCount_zero' (v3 e 0),
        avoidCount_zero (v3 0 e) (by
          have h1 : e * t ≤ e * k := Nat.mul_le_mul_left _ htk.le
          have h2 : (e + 1) * k = e * k + k := by ring
          simp only [coreSize, packed, lastT, zero_mul, add_zero]; omega)] at htr'
      simp only [List.length_cons] at hm
      rcases min_le_iff.1 htr' with h | h
      · obtain ⟨u, h1, h2, h3⟩ := ih (L'.length + 1) (by omega) ((e, k) :: L') (by simp) v1
          (by simp only [total]; omega)
        exact ⟨u, h1, h2, h3.trans h⟩
      · obtain ⟨u, h1, h2, h3⟩ := ih (L'.length + 1) (by omega) ((e, t) :: L') (by simp) v2
          (by simp only [total]; omega)
        exact ⟨u, h1, h2, h3.trans h⟩

lemma avoidCount_single {n r c t : ℕ} (ht : 1 ≤ t) (hn : (c + 1) * t - 1 ≤ n) :
    F (c + 1) r t n + avoidCount n r [(c, t)] = n.choose r := by
  have e : coreSize [(c, t)] = (c + 1) * t - 1 := by
    simp only [coreSize, packed, lastT]; rw [Nat.add_mul]; omega
  have e0 : coreSize [] = 0 := rfl
  rw [avoidCount, avoidRow, e, e0, Nat.sub_zero, F]
  exact thrCount_add_avoid hn

end Lists

end MatroidBasisMatching
