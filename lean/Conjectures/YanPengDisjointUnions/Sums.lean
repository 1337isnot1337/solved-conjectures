import Conjectures.YanPengDisjointUnions.Expansion

/-!
# Injective sums over weighted sets and their second-order expansion
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengDisjointUnions

variable {V : Type*} [DecidableEq V]

/-- Sum over injective `k`-tuples from `X` of the product of the weights. -/
noncomputable def II (k : ℕ) (X : Finset V) (w : V → ℝ) : ℝ := (k.factorial : ℝ) * esym k X w

theorem II_zero (X : Finset V) (w : V → ℝ) : II 0 X w = 1 := by simp [II, esym]

theorem II_nonneg (k : ℕ) (X : Finset V) {w : V → ℝ} (h : ∀ i ∈ X, 0 ≤ w i) : 0 ≤ II k X w :=
  mul_nonneg (by positivity) (esym_nonneg k X h)

theorem II_erase (k : ℕ) {X : Finset V} (w : V → ℝ) {i : V} (hi : i ∈ X) :
    II (k + 1) (X.erase i) w = II (k + 1) X w - (k + 1) * w i * II k (X.erase i) w := by
  have h := esym_insert k (notMem_erase i X) w
  rw [insert_erase hi] at h
  unfold II
  rw [h, Nat.factorial_succ]; push_cast; ring

theorem II_succ (k : ℕ) (X : Finset V) (w : V → ℝ) :
    II (k + 1) X w = ∑ i ∈ X, w i * II k (X.erase i) w := by
  induction X using Finset.induction_on generalizing k with
  | empty => simp [II, esym,
      show powersetCard (k + 1) (∅ : Finset V) = ∅ from powersetCard_eq_empty.2 (by simp)]
  | insert a X ha ih =>
    rw [sum_insert ha, erase_insert ha]
    have h1 : II (k + 1) (insert a X) w = II (k + 1) X w + (k + 1) * w a * II k X w := by
      have := II_erase k w (mem_insert_self a X)
      rw [erase_insert ha] at this; linarith
    have h2 : ∀ i ∈ X, w i * II k ((insert a X).erase i) w =
        w i * II k (X.erase i) w + (k : ℝ) * w a * (w i * II (k - 1) (X.erase i) w) := by
      intro i hi
      have hia : a ≠ i := fun h => ha (h ▸ hi)
      rw [erase_insert_of_ne hia]
      have ha' : a ∉ X.erase i := fun h => ha (mem_of_mem_erase h)
      cases k with
      | zero => simp [II_zero]
      | succ k =>
        have := II_erase k w (mem_insert_self a (X.erase i))
        rw [erase_insert ha'] at this
        simp only [Nat.add_sub_cancel]; push_cast
        linear_combination (-w i) * this
    rw [sum_congr rfl h2, sum_add_distrib, ← ih k, ← mul_sum, h1]
    cases k with
    | zero => simp [II_zero]; ring
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [← ih k]; push_cast; ring

theorem II_le_pow (k : ℕ) (X : Finset V) {w : V → ℝ} (h : ∀ i ∈ X, 0 ≤ w i) :
    II k X w ≤ (∑ i ∈ X, w i) ^ k := by
  induction k generalizing X with
  | zero => simp [II_zero]
  | succ k ih =>
    rw [II_succ, pow_succ, mul_comm, sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h i hi)
    refine (ih _ fun j hj => h j (mem_of_mem_erase hj)).trans ?_
    exact pow_le_pow_left₀ (sum_nonneg fun j hj => h j (mem_of_mem_erase hj))
      (sum_le_sum_of_subset_of_nonneg (erase_subset i X) fun j hj _ => h j hj) k

/-- Normalized differences of power sums. -/
noncomputable def vv (X : Finset V) (w : V → ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ X, (w i ^ (j + 1) - w i)) / ∑ i ∈ X, w i

theorem vv_zero (X : Finset V) (w : V → ℝ) : vv X w 0 = 0 := by simp [vv]

/-- `m_i = w_i (1 - w_i)`. -/
def mm (w : V → ℝ) (i : V) : ℝ := w i * (1 - w i)
noncomputable def MM (X : Finset V) (w : V → ℝ) : ℝ := ∑ i ∈ X, mm w i
noncomputable def UU (X : Finset V) (w : V → ℝ) : ℝ := ∑ i ∈ X, |mm w i|
/-- Total weight. -/
noncomputable def ss (X : Finset V) (w : V → ℝ) : ℝ := ∑ i ∈ X, w i

theorem UU_nonneg (X : Finset V) (w : V → ℝ) : 0 ≤ UU X w := sum_nonneg fun _ _ => abs_nonneg _
theorem abs_MM_le (X : Finset V) (w : V → ℝ) : |MM X w| ≤ UU X w := abs_sum_le_sum_abs _ _

theorem UU_mono {X Y : Finset V} (h : X ⊆ Y) (w : V → ℝ) : UU X w ≤ UU Y w :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => abs_nonneg _

theorem abs_mm_le {w : V → ℝ} {W : ℝ} {i : V} (h0 : 0 ≤ w i) (h1 : w i ≤ W) :
    |mm w i| ≤ (1 + W) * w i := by
  unfold mm
  rw [abs_mul, abs_of_nonneg h0, mul_comm]
  gcongr
  rw [abs_le]; constructor <;> linarith

theorem UU_le {X : Finset V} {w : V → ℝ} {W : ℝ} (h0 : ∀ i ∈ X, 0 ≤ w i)
    (h1 : ∀ i ∈ X, w i ≤ W) : UU X w ≤ (1 + W) * ss X w := by
  unfold UU ss; rw [mul_sum]
  exact sum_le_sum fun i hi => abs_mm_le (h0 i hi) (h1 i hi)

theorem vv_one {X : Finset V} {w : V → ℝ} : vv X w 1 = -MM X w / ss X w := by
  unfold vv MM ss mm
  rw [← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem pow_diff {W x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ W) (j : ℕ) :
    |x ^ (j + 1) - x| ≤ (1 + W) ^ j * |x * (1 - x)| := by
  induction j with
  | zero => simp only [zero_add, pow_one, sub_self, abs_zero, pow_zero, one_mul]; positivity
  | succ j ih =>
    have hW0 : 0 ≤ W := h0.trans h1
    have e : x ^ (j + 1 + 1) - x = x * (x ^ (j + 1) - x) - x * (1 - x) := by ring
    rw [e]
    have hW : 1 ≤ (1 + W) ^ j := one_le_pow₀ (by linarith)
    calc _ ≤ |x * (x ^ (j + 1) - x)| + |x * (1 - x)| := abs_sub _ _
      _ ≤ W * ((1 + W) ^ j * |x * (1 - x)|) + (1 + W) ^ j * |x * (1 - x)| := by
          rw [abs_mul, abs_of_nonneg h0]
          have : |x * (1 - x)| ≤ (1 + W) ^ j * |x * (1 - x)| := le_mul_of_one_le_left (abs_nonneg _) hW
          gcongr
      _ = _ := by ring

theorem sum_pow_diff {X : Finset V} {w : V → ℝ} {W : ℝ} (h0 : ∀ i ∈ X, 0 ≤ w i)
    (h1 : ∀ i ∈ X, w i ≤ W) (j : ℕ) :
    |∑ i ∈ X, (w i ^ (j + 1) - w i)| ≤ (1 + W) ^ j * UU X w := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold UU; rw [mul_sum]
  exact sum_le_sum fun i hi => pow_diff (h0 i hi) (h1 i hi) j

theorem vv_bound {X : Finset V} {w : V → ℝ} {W : ℝ} (h0 : ∀ i ∈ X, 0 ≤ w i)
    (h1 : ∀ i ∈ X, w i ≤ W) (hs : 0 < ss X w) (j : ℕ) :
    |vv X w j| ≤ (1 + W) ^ j * (UU X w / ss X w) := by
  unfold vv
  rw [abs_div, ← mul_div_assoc]
  change _ / |ss X w| ≤ _
  rw [abs_of_pos hs]
  gcongr
  exact sum_pow_diff h0 h1 j

theorem aa_eq (X : Finset V) (w : V → ℝ) (hs : ss X w ≠ 0) (k : ℕ) : ∀ j,
    aa (1 / ss X w) (vv X w) k j =
      (∑ i ∈ X, w i ^ (j + 1) * II k (X.erase i) w) / ss X w ^ (k + 1) := by
  have hv : ∀ j, 1 + vv X w j = (∑ i ∈ X, w i ^ (j + 1)) / ss X w := by
    intro j
    have : (∑ i ∈ X, w i ^ (j + 1)) = ss X w + ∑ i ∈ X, (w i ^ (j + 1) - w i) := by
      rw [sum_sub_distrib]; unfold ss; ring
    rw [this, add_div, div_self hs]; rfl
  induction k with
  | zero => intro j; simp only [aa, II_zero, hv]; simp
  | succ k ih =>
    intro j
    rw [aa, hv, ih, ih]
    have h1 : ∑ i ∈ X, w i ^ (0 + 1) * II k (X.erase i) w = II (k + 1) X w := by
      rw [II_succ]; simp
    have h2 : ∑ i ∈ X, w i ^ (j + 1) * II (k + 1) (X.erase i) w =
        (∑ i ∈ X, w i ^ (j + 1)) * II (k + 1) X w -
          (k + 1) * ∑ i ∈ X, w i ^ (j + 1 + 1) * II k (X.erase i) w := by
      rw [sum_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [II_erase k w hi]; ring
    rw [h1, h2]
    field_simp
    ring

theorem II_eq_aa (X : Finset V) (w : V → ℝ) (hs : ss X w ≠ 0) (k : ℕ) :
    II (k + 1) X w / ss X w ^ (k + 1) = aa (1 / ss X w) (vv X w) k 0 := by
  rw [aa_eq X w hs, II_succ]; simp

theorem II_erase_eq_gg (X : Finset V) (w : V → ℝ) (hs : ss X w ≠ 0) {i : V} (hi : i ∈ X) (k : ℕ) :
    II k (X.erase i) w / ss X w ^ k = gg (1 / ss X w) (vv X w) (w i) k := by
  induction k with
  | zero => simp [II_zero, gg]
  | succ k ih =>
    rw [gg, ← ih, ← II_eq_aa X w hs, II_erase k w hi]
    field_simp
    ring

/-- `C = binom r 2`. -/
noncomputable def CC (r : ℕ) : ℝ := (r * (r - 1) / 2 : ℝ)

theorem CC_ge {r : ℕ} (hr : 3 ≤ r) : 3 ≤ CC r := by
  have : (3 : ℝ) ≤ r := by exact_mod_cast hr
  unfold CC; nlinarith

/-- The remainder of the second-order expansion. -/
noncomputable def Ex (r : ℕ) (X : Finset V) (w : V → ℝ) : ℝ :=
  ss X w ^ 2 * (II r X w / ss X w ^ r - Dp r (1 / ss X w)) / CC r - MM X w

theorem Ex_spec {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) {r : ℕ} (hr : 3 ≤ r) :
    ∃ H : ℝ → (ℕ → ℝ) → ℝ, Lip0 κ R H ∧ ∀ {V : Type} [DecidableEq V] (X : Finset V) (w : V → ℝ),
      ss X w ≠ 0 → Ex r X w = H (1 / ss X w) (vv X w) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨H, hH, h⟩ := aa_second hκ hR k
  refine ⟨fun δ v => (1 / CC (k + 1)) * H δ v, Lip0.smul hR _ hH, ?_⟩
  intro V _ X w hs
  have hC : CC (k + 1) ≠ 0 := by have := CC_ge hr; positivity
  unfold Ex
  rw [II_eq_aa X w hs, h _ _ (vv_zero X w), vv_one]
  have hC2 : ((k + 1) * k / 2 : ℝ) = CC (k + 1) := by unfold CC; push_cast; ring
  rw [hC2]
  field_simp
  ring

theorem Ex_bounds {W : ℝ} (hW : 0 ≤ W) {r : ℕ} (hr : 3 ≤ r) : ∃ c, 0 ≤ c ∧
    (∀ {V : Type} [DecidableEq V] (X : Finset V) (w : V → ℝ), (∀ i ∈ X, 0 ≤ w i) →
      (∀ i ∈ X, w i ≤ W) → 1 ≤ ss X w → |Ex r X w| ≤ c * (UU X w / ss X w)) ∧
    (∀ {V : Type} [DecidableEq V] (X A : Finset V) (w : V → ℝ), (∀ i ∈ X, 0 ≤ w i) →
      (∀ i ∈ X, w i ≤ W) → A ⊆ X → 2 ≤ ss X w → ss X w / 2 ≤ ss (X \ A) w →
      |Ex r (X \ A) w - Ex r X w| ≤
        c * (UU A w / ss X w + (ss A w / ss X w) * (UU X w / ss X w))) := by
  obtain ⟨H, ⟨c, hc, hH⟩, h⟩ := Ex_spec (κ := 1 + W) (R := 2 * (1 + W)) (by positivity)
    (by positivity) hr
  refine ⟨4 * c, by positivity, ?_, ?_⟩
  · intro V _ X w h0 h1 hs
    have hs0 : 0 < ss X w := by linarith
    rw [h X w hs0.ne']
    have hU : UU X w / ss X w ≤ 1 + W := by
      rw [div_le_iff₀ hs0]; exact UU_le h0 h1
    have hU0 : 0 ≤ UU X w / ss X w := div_nonneg (UU_nonneg _ _) hs0.le
    have hd : |1 / ss X w| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one hs0]; exact hs
    have hv := vv_bound h0 h1 hs0
    refine (hH (1 / ss X w) (1 / ss X w) (vv X w) (vv X w) (UU X w / ss X w) 0 0
      ⟨hU0, by linarith, hd, hd, hv, hv, by simp, by simp⟩).1.trans ?_
    gcongr; linarith
  · intro V _ X A w h0 h1 hA hs hB
    set B := X \ A with hBdef
    have hN : 0 < ss X w := by linarith
    have hsB : 0 < ss B w := by linarith
    have hBX : B ⊆ X := sdiff_subset
    have hsum : ss A w + ss B w = ss X w := by
      unfold ss; rw [add_comm]; exact sum_sdiff hA
    have hsA : 0 ≤ ss A w := sum_nonneg fun i hi => h0 i (hA hi)
    rw [h X w hN.ne', h B w hsB.ne']
    have hUX := UU_nonneg X w
    have hUA := UU_nonneg A w
    have hUB := UU_mono hBX w
    have hinv : 1 / ss B w ≤ 2 / ss X w := by
      rw [div_le_div_iff₀ hsB hN]; linarith
    have hinv0 : (0 : ℝ) < 1 / ss B w := by positivity
    have hdiff : 1 / ss B w - 1 / ss X w = ss A w * (1 / ss B w) * (1 / ss X w) := by
      field_simp; linarith
    have hdiff0 : 0 ≤ 1 / ss B w - 1 / ss X w := by rw [hdiff]; positivity
    have hdiffb : 1 / ss B w - 1 / ss X w ≤ 2 * ss A w / ss X w ^ 2 := by
      rw [hdiff]
      calc ss A w * (1 / ss B w) * (1 / ss X w) ≤ ss A w * (2 / ss X w) * (1 / ss X w) := by gcongr
        _ = _ := by field_simp
    have hn : Near (1 + W) (2 * (1 + W)) (1 / ss B w) (1 / ss X w) (vv B w) (vv X w)
        (2 * (UU X w / ss X w)) (2 * (UU A w / ss X w) + UU X w * (2 * ss A w / ss X w ^ 2))
        (2 * ss A w / ss X w ^ 2) := by
      refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have : UU X w / ss X w ≤ 1 + W := by
          rw [div_le_iff₀ hN]; exact UU_le h0 h1
        linarith
      · rw [abs_of_pos hinv0]
        refine hinv.trans ?_
        rw [div_le_one hN]; exact hs
      · rw [abs_of_pos (by positivity), div_le_one hN]; linarith
      · intro j
        refine (vv_bound (fun i hi => h0 i (hBX hi)) (fun i hi => h1 i (hBX hi)) hsB j).trans ?_
        gcongr
        calc UU B w / ss B w = UU B w * (1 / ss B w) := by ring
          _ ≤ UU X w * (2 / ss X w) := by gcongr
          _ = _ := by ring
      · intro j
        refine (vv_bound h0 h1 hN j).trans ?_
        gcongr
        have : 0 ≤ UU X w / ss X w := by positivity
        linarith
      · intro j
        have e1 := sum_pow_diff (fun i hi => h0 i (hA hi)) (fun i hi => h1 i (hA hi)) j
        have e2 := sum_pow_diff h0 h1 j
        have e3 : ∑ i ∈ B, (w i ^ (j + 1) - w i) =
            ∑ i ∈ X, (w i ^ (j + 1) - w i) - ∑ i ∈ A, (w i ^ (j + 1) - w i) := by
          rw [← sum_sdiff hA]; ring
        have e4 : vv B w j - vv X w j =
            -(∑ i ∈ A, (w i ^ (j + 1) - w i)) * (1 / ss B w) +
              (∑ i ∈ X, (w i ^ (j + 1) - w i)) * (1 / ss B w - 1 / ss X w) := by
          have : vv B w j = (∑ i ∈ B, (w i ^ (j + 1) - w i)) / ss B w := rfl
          rw [this, e3]
          have : vv X w j = (∑ i ∈ X, (w i ^ (j + 1) - w i)) / ss X w := rfl
          rw [this]; ring
        rw [e4]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hinv0, abs_of_nonneg hdiff0]
        have hp : (0 : ℝ) ≤ (1 + W) ^ j := by positivity
        calc _ ≤ ((1 + W) ^ j * UU A w) * (2 / ss X w) +
              ((1 + W) ^ j * UU X w) * (2 * ss A w / ss X w ^ 2) := by gcongr
          _ = _ := by ring
      · rw [abs_of_nonneg hdiff0]; exact hdiffb
    refine (hH _ _ _ _ _ _ _ hn).2.trans ?_
    have hx : 2 * ss A w / ss X w ^ 2 * (2 * (UU X w / ss X w)) ≤
        2 * (ss A w / ss X w * (UU X w / ss X w)) := by
      have e : 2 * ss A w / ss X w ^ 2 * (2 * (UU X w / ss X w)) =
        (2 * (ss A w / ss X w * (UU X w / ss X w))) * (2 / ss X w) := by ring
      rw [e]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one hN]; exact hs
    have hy : UU X w * (2 * ss A w / ss X w ^ 2) = 2 * (ss A w / ss X w * (UU X w / ss X w)) := by
      field_simp
    rw [hy]
    have hz : 0 ≤ UU A w / ss X w := by positivity
    calc _ ≤ c * ((2 * (UU A w / ss X w) + 2 * (ss A w / ss X w * (UU X w / ss X w))) +
          2 * (ss A w / ss X w * (UU X w / ss X w))) := by gcongr
      _ ≤ 4 * c * (UU A w / ss X w + ss A w / ss X w * (UU X w / ss X w)) := by nlinarith

/-- The main lower bound for a sub-host of total weight `s`, against the clique value at `u`. -/
theorem density_lower {r : ℕ} (hr : 3 ≤ r) : ∃ c, 0 ≤ c ∧
    ∀ {V : Type} [DecidableEq V] (X : Finset V) (w : V → ℝ) (u m : ℝ), 1 ≤ ss X w → 1 ≤ u →
      ss X w / u * (ss X w - u) - c * |ss X w - u| * (1 / u + ss X w / u ^ 2) + MM X w
          + Ex r X w - m / (CC r * ss X w ^ (r - 2)) ≤
        ss X w ^ 2 * ((II r X w - m) / ss X w ^ r - Dp r (1 / u)) / CC r := by
  obtain ⟨c, hc, h⟩ := Dp_diff r
  have hC := CC_ge hr
  have hC0 : 0 < CC r := by linarith
  refine ⟨c / CC r, by positivity, ?_⟩
  intro V _ X w u m hs hu
  set s := ss X w
  have hs0 : 0 < s := by linarith
  have hu0 : 0 < u := by linarith
  have h1 := h (1 / s) (1 / u) (by positivity) (by rw [div_le_one hs0]; exact hs) (by positivity)
    (by rw [div_le_one hu0]; exact hu)
  have h2 := (abs_le.1 h1).1
  have habs : |1 / s - 1 / u| = |s - u| / (s * u) := by
    have : 1 / s - 1 / u = -(s - u) / (s * u) := by field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos (by positivity : 0 < s * u)]
  rw [habs] at h2
  have hsr : s ^ r = s ^ 2 * s ^ (r - 2) := by rw [← pow_add]; congr 1; omega
  have hEx : Ex r X w = s ^ 2 * (II r X w / s ^ r - Dp r (1 / s)) / CC r - MM X w := rfl
  rw [hEx]
  have e1 : s ^ 2 * ((II r X w - m) / s ^ r - Dp r (1 / u)) / CC r =
      s ^ 2 * (II r X w / s ^ r - Dp r (1 / s)) / CC r - m / (CC r * s ^ (r - 2)) +
        s ^ 2 / CC r * (Dp r (1 / s) - Dp r (1 / u)) := by
    rw [hsr]; field_simp; ring
  rw [e1]
  have h3 : s ^ 2 / CC r * (-(c * (|s - u| / (s * u)) * (1 / s + 1 / u)) - CC r * (1 / s - 1 / u)) ≤
      s ^ 2 / CC r * (Dp r (1 / s) - Dp r (1 / u)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change -(c * (|s - u| / (s * u)) * (1 / s + 1 / u)) ≤ _ + CC r * (1 / s - 1 / u) at h2
    linarith
  have e2 : s ^ 2 / CC r * (-(c * (|s - u| / (s * u)) * (1 / s + 1 / u)) - CC r * (1 / s - 1 / u)) =
      s / u * (s - u) - c / CC r * |s - u| * (1 / u + s / u ^ 2) := by
    field_simp; ring
  linarith

end YanPengDisjointUnions
