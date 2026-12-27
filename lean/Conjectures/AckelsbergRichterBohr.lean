import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Filter Finset Topology Pointwise

/-!
# Ackelsberg-Richter density Freiman question: lower bounds for common-radius Bohr sets (partial)

Formalizes the negative direction of `results/ackelsberg-richter-density-freiman/PROOF.md`,
section 5.  A Bohr set of rank `s` is `{n ≥ 1 : ‖(n - t) θ_i‖ ≤ ρ for 1 ≤ i ≤ s}` with an integer
translate `t` (`t = 0` is the centered case) and one common radius `ρ`.

* `bohrT_lowerDensity_ge`: if `ρ ≥ 1/q` the lower density is at least `q^{-s}`.
* `translate_common_radius_log_dimension` and `_log`: for `A_Q = {Q m : m ≡ 0 or 1 (mod p)}`
  (density `α = 2/(pQ)`, `A_Q + A_Q` of density `3/(pQ)`), a translate of a common-radius Bohr set
  containing `A_Q` with lower density at most `C α` has `s ≥ log (1/(C α)) / log (2p+1)`.
* `centered_common_radius_log_dimension` and `_log`: the centered one-class version at doubling one.

Not covered: the positive direction (separate widths, the upper bounds, Kneser case), which needs
Freiman's theorem in `ℤ` (Green-Ruzsa) and is not formalized here.
-/

namespace AckelsbergRichterBohr

/-- Distance from a real number to the nearest integer. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub (x : ℝ) (z : ℤ) : distInt x ≤ |x - z| := round_le x z

lemma distInt_add_int (x : ℝ) (z : ℤ) : distInt (x + z) = distInt x := by
  unfold distInt
  rw [round_add_intCast]
  congr 1
  push_cast
  ring

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · calc distInt (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := distInt_le_abs_sub _ _
      _ = distInt x := by
        unfold distInt
        rw [← abs_neg]
        congr 1
        push_cast
        ring
  · calc distInt x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distInt_le_abs_sub _ _
      _ = distInt (-x) := by
        unfold distInt
        rw [← abs_neg]
        congr 1
        push_cast
        ring

lemma distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  calc distInt (x + y) ≤ |x + y - ((round x + round y : ℤ) : ℝ)| := distInt_le_abs_sub _ _
    _ = |(x - round x) + (y - round y)| := by
        congr 1
        push_cast
        ring
    _ ≤ distInt x + distInt y := abs_add_le _ _

lemma distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  rw [sub_eq_add_neg]
  have := distInt_add_le x (-y)
  rwa [distInt_neg] at this

lemma distInt_eq_self {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) : distInt a = a := by
  unfold distInt
  rcases lt_or_eq_of_le h1 with h | h
  · have : round a = 0 := by
      rw [round_eq]
      apply Int.floor_eq_zero_iff.mpr
      constructor <;> linarith
    rw [this]
    simp [abs_of_nonneg h0]
  · subst h
    have : round ((1 : ℝ) / 2) = 1 := by
      rw [round_eq]
      norm_num
    rw [this]
    norm_num [abs_of_nonneg]

lemma distInt_int_mul_add (x : ℝ) (k : ℕ) (z : ℤ) :
    distInt (k * (x + z)) = distInt (k * x) := by
  have : (k : ℝ) * (x + z) = k * x + ((k * z : ℤ) : ℝ) := by push_cast; ring
  rw [this, distInt_add_int]

/-- A real number whose every natural multiple is within `1/4` of an integer is an integer. -/
lemma distInt_eq_zero_of_forall_mul_lt {z : ℝ} (h : ∀ k : ℕ, distInt (k * z) < 1 / 4) :
    distInt z = 0 := by
  set t := z - round z with ht
  have hz : z = t + ((round z : ℤ) : ℝ) := by rw [ht]; ring
  have hk : ∀ k : ℕ, distInt (k * |t|) < 1 / 4 := by
    intro k
    have hk' := h k
    rw [hz, distInt_int_mul_add] at hk'
    rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩
    · rwa [h1]
    · rw [h1]
      have e : (k : ℝ) * -t = -(k * t) := by ring
      rw [e, distInt_neg]; exact hk'
  have htabs : |t| ≤ 1 / 2 := abs_sub_round z
  by_contra hne
  have hz0 : distInt z = |t| := rfl
  have hpos : 0 < |t| := by
    rcases (abs_nonneg t).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (by rw [hz0]; exact h'.symm) hne
  by_cases hq : 1 / 4 ≤ |t|
  · have := hk 1
    rw [Nat.cast_one, one_mul, distInt_eq_self (abs_nonneg t) htabs] at this
    linarith
  · push Not at hq
    set k := ⌈1 / (4 * |t|)⌉₊ with hkdef
    have hx : 0 ≤ 1 / (4 * |t|) := by positivity
    have h1 : 1 / (4 * |t|) ≤ k := Nat.le_ceil _
    have h2 : (k : ℝ) < 1 / (4 * |t|) + 1 := Nat.ceil_lt_add_one hx
    have e1 : 1 / 4 ≤ (k : ℝ) * |t| := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      have e : 1 / (4 * |t|) * |t| = 1 / 4 := by field_simp
      linarith
    have e2 : (k : ℝ) * |t| < 1 / 2 := by
      have := mul_lt_mul_of_pos_right h2 hpos
      have e : (1 / (4 * |t|) + 1) * |t| = 1 / 4 + |t| := by field_simp
      linarith
    have := hk k
    rw [distInt_eq_self (by positivity) e2.le] at this
    linarith

/-! ## Density and Bohr sets -/

open Classical in
/-- Number of elements of `S` in `{1, …, N}`. -/
noncomputable def cnt (S : Set ℕ) (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter (· ∈ S)).card

/-- `S ⊆ ℕ` has natural density `d`. -/
def HasDensity (S : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (cnt S N : ℝ) / N) atTop (𝓝 d)

/-- The lower natural density of `S` is at most `c`. -/
def LowerDensityLE (S : Set ℕ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, (cnt S N : ℝ) ≤ (c + ε) * N

/-- A centered Bohr set of dimension `s` with common radius `ρ`, inside the positive integers. -/
def bohr {s : ℕ} (θ : Fin s → ℝ) (ρ : ℝ) : Set ℕ :=
  {n | 0 < n ∧ ∀ i, distInt (n * θ i) ≤ ρ}

lemma cnt_mono {S T : Set ℕ} (h : S ⊆ T) (N : ℕ) : cnt S N ≤ cnt T N := by
  classical
  unfold cnt
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, h hn.2⟩

lemma HasDensity.lowerDensityLE {S : Set ℕ} {d : ℝ} (h : HasDensity S d) :
    LowerDensityLE S d := by
  intro ε hε
  have := (h.eventually (gt_mem_nhds (lt_add_of_pos_right d hε)))
  apply Eventually.frequently
  filter_upwards [this, eventually_gt_atTop 0] with N h1 h2
  have hN : (0 : ℝ) < N := by exact_mod_cast h2
  rw [div_lt_iff₀ hN] at h1
  exact h1.le

/-- If `cnt S N ≥ a N - b` for all `N` and the lower density of `S` is at most `c`, then `a ≤ c`. -/
lemma le_of_cnt_lower {S : Set ℕ} {a b c : ℝ} (hcnt : ∀ N : ℕ, a * N - b ≤ cnt S N)
    (hc : LowerDensityLE S c) : a ≤ c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  by_contra hlt
  push Not at hlt
  have hδ : 0 < a - (c + ε) := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (b / (a - (c + ε)))
  obtain ⟨N, ⟨hN1, hN2⟩⟩ := ((hc ε hε).and_eventually (eventually_gt_atTop M)).exists
  have h1 := hcnt N
  have hMN : (M : ℝ) < N := by exact_mod_cast hN2
  have : b / (a - (c + ε)) < N := lt_trans hM hMN
  rw [div_lt_iff₀ hδ] at this
  nlinarith

/-! ## Pigeonhole lower bound for the density of a Bohr set -/

lemma cnt_bohr_ge {s : ℕ} (θ : Fin s → ℝ) {ρ : ℝ} {q : ℕ} (hq : 0 < q)
    (hρ : 1 / (q : ℝ) ≤ ρ) (N : ℕ) : N / q ^ s ≤ cnt (bohr θ ρ) N := by
  classical
  let f : ℕ → (Fin s → ℕ) := fun n i => ⌊Int.fract ((n : ℝ) * θ i) * q⌋₊
  let t : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ => Finset.range q)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have htcard : t.card = q ^ s := by simp [t]
  have hmaps : ∀ n ∈ Finset.range (N + 1), f n ∈ t := by
    intro n _
    simp only [t, Fintype.mem_piFinset, Finset.mem_range, f]
    intro i
    rw [Nat.floor_lt (by have := Int.fract_nonneg ((n : ℝ) * θ i); positivity)]
    have := Int.fract_lt_one ((n : ℝ) * θ i)
    nlinarith
  have hlt : t.card * (N / q ^ s) < (Finset.range (N + 1)).card := by
    rw [htcard, Finset.card_range]
    have := Nat.mul_div_le N (q ^ s)
    omega
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
  set F := (Finset.range (N + 1)).filter (fun n => f n = y) with hF
  have hFne : F.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hy)
  set n0 := F.min' hFne with hn0
  have hn0F : n0 ∈ F := Finset.min'_mem F hFne
  have hn0le : ∀ n ∈ F, n0 ≤ n := fun n hn => Finset.min'_le F n hn
  have hG : (F.erase n0).card = F.card - 1 := Finset.card_erase_of_mem hn0F
  have himg : (F.erase n0).image (fun n => n - n0) ⊆
      (Finset.Icc 1 N).filter (· ∈ bohr θ ρ) := by
    intro m hm
    simp only [Finset.mem_image, Finset.mem_erase, hF, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨n, ⟨hne, hnlt, hfn⟩, rfl⟩ := hm
    have hn0F' := hn0F
    simp only [hF, Finset.mem_filter, Finset.mem_range] at hn0F'
    have hle : n0 ≤ n := hn0le n (by simp only [hF, Finset.mem_filter, Finset.mem_range]; exact ⟨hnlt, hfn⟩)
    have hlt' : n0 < n := lt_of_le_of_ne hle (Ne.symm hne)
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    intro i
    have hi : ∀ m : ℕ, f m = y → ⌊Int.fract ((m : ℝ) * θ i) * q⌋₊ = y i := fun m hm => by
      rw [← hm]
    have e1 := hi n hfn
    have e2 := hi n0 hn0F'.2
    set a := Int.fract ((n : ℝ) * θ i) with ha
    set b := Int.fract ((n0 : ℝ) * θ i) with hb
    have ha0 : 0 ≤ a * q := by have := Int.fract_nonneg ((n : ℝ) * θ i); positivity
    have hb0 : 0 ≤ b * q := by have := Int.fract_nonneg ((n0 : ℝ) * θ i); positivity
    have fa := Nat.floor_le ha0
    have fa' := Nat.lt_floor_add_one (a * q)
    have fb := Nat.floor_le hb0
    have fb' := Nat.lt_floor_add_one (b * q)
    rw [e1] at fa fa'
    rw [e2] at fb fb'
    have hdiff : |a - b| < 1 / q := by
      rw [lt_div_iff₀ hqR]
      have h3 : |(a - b) * q| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      rwa [abs_mul, abs_of_pos hqR] at h3
    have hcast : ((n - n0 : ℕ) : ℝ) = (n : ℝ) - n0 := by rw [Nat.cast_sub hle]
    calc distInt (((n - n0 : ℕ) : ℝ) * θ i)
        ≤ |((n - n0 : ℕ) : ℝ) * θ i - ((⌊(n : ℝ) * θ i⌋ - ⌊(n0 : ℝ) * θ i⌋ : ℤ) : ℝ)| :=
          distInt_le_abs_sub _ _
      _ = |a - b| := by
          congr 1
          rw [hcast, ha, hb, Int.fract, Int.fract]
          push_cast
          ring
      _ ≤ ρ := (hdiff.trans_le hρ).le
  have hinj : Set.InjOn (fun n => n - n0) (F.erase n0 : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at ha hb
    have := hn0le a ha.1
    have := hn0le b hb.1
    simp only at hab
    omega
  calc N / q ^ s ≤ F.card - 1 := by omega
    _ = (F.erase n0).card := hG.symm
    _ = ((F.erase n0).image (fun n => n - n0)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ cnt (bohr θ ρ) N := Finset.card_le_card himg

/-! ## The sets `A'_Q = {Qm : m ≡ 1 (mod p)}` and their densities -/

lemma natDiv_real_ge (N M : ℕ) (hM : 0 < M) : (N : ℝ) / M - 1 ≤ ((N / M : ℕ) : ℝ) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : N = M * (N / M) + N % M := (Nat.div_add_mod N M).symm
  have h2 : N % M < M := Nat.mod_lt _ hM
  have h3 : (N : ℝ) < M * ((N / M : ℕ) : ℝ) + M := by
    have : N < M * (N / M) + M := by omega
    exact_mod_cast this
  rw [sub_le_iff_le_add, div_le_iff₀ hMR]
  nlinarith

lemma natDiv_real_le (N M : ℕ) : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := Nat.cast_div_le

lemma modEq_decomp {n v M : ℕ} (hv : v < M) (h : n ≡ v [MOD M]) :
    v ≤ n ∧ ∃ j, n = v + M * j := by
  have hle : v ≤ n := by
    by_contra hlt
    push Not at hlt
    have h1 : n % M = n := Nat.mod_eq_of_lt (lt_trans hlt hv)
    have h2 : v % M = v := Nat.mod_eq_of_lt hv
    have : n = v := by rw [← h1, ← h2]; exact h
    omega
  refine ⟨hle, ?_⟩
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).mp h.symm
  exact ⟨j, by omega⟩

lemma hasDensity_modEq {M v : ℕ} (hv : 0 < v) (hvM : v < M) :
    HasDensity {n | 0 < n ∧ n ≡ v [MOD M]} (1 / (M : ℝ)) := by
  have hM : 0 < M := lt_trans hv hvM
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hcnt : ∀ N : ℕ, cnt {n | 0 < n ∧ n ≡ v [MOD M]} N =
      (N + 1) / M + (if v % M < (N + 1) % M then 1 else 0) := by
    intro N
    rw [← Nat.count_modEq_card (N + 1) hM v, Nat.count_eq_card_filter_range]
    unfold cnt
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, h2⟩, _, h3⟩
      exact ⟨by omega, h3⟩
    · rintro ⟨h1, h2⟩
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0
          have := h2
          unfold Nat.ModEq at this
          rw [Nat.zero_mod, Nat.mod_eq_of_lt hvM] at this
          omega
        · exact h0
      exact ⟨⟨hn, by omega⟩, hn, h2⟩
  have hlow : ∀ N : ℕ, (N : ℝ) / M - 1 ≤ cnt {n | 0 < n ∧ n ≡ v [MOD M]} N := by
    intro N
    rw [hcnt N]
    have := natDiv_real_ge (N + 1) M hM
    have h2 : (0 : ℝ) ≤ (if v % M < (N + 1) % M then 1 else 0 : ℕ) := Nat.cast_nonneg _
    push_cast at this ⊢
    have h3 : (N : ℝ) / M ≤ ((N : ℝ) + 1) / M := by
      apply div_le_div_of_nonneg_right <;> [linarith; exact hMR.le]
    split_ifs <;> linarith
  have hup : ∀ N : ℕ, (cnt {n | 0 < n ∧ n ≡ v [MOD M]} N : ℝ) ≤ (N : ℝ) / M + 2 := by
    intro N
    rw [hcnt N]
    have := natDiv_real_le (N + 1) M
    push_cast at this ⊢
    have h3 : ((N : ℝ) + 1) / M ≤ (N : ℝ) / M + 1 := by
      rw [add_div]
      have : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one hMR]; exact hM1
      linarith
    split_ifs <;> linarith
  have tl : Tendsto (fun N : ℕ => 1 / (M : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / (M : ℝ))) := by
    have := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    simpa using (tendsto_const_nhds (x := 1 / (M : ℝ))).sub this
  have tu : Tendsto (fun N : ℕ => 1 / (M : ℝ) + 2 / (N : ℝ)) atTop (𝓝 (1 / (M : ℝ))) := by
    have := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
    simpa using (tendsto_const_nhds (x := 1 / (M : ℝ))).add this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tl tu
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    rw [le_div_iff₀ hNR]
    have := hlow N
    have e : (1 / (M : ℝ) - 1 / N) * N = N / M - 1 := by field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hNR]
    have := hup N
    have e : (1 / (M : ℝ) + 2 / N) * N = N / M + 2 := by field_simp
    linarith

/-- `A'_Q = {Q m : m ≥ 1, m ≡ 1 (mod p)}`, written as the positive integers `≡ Q (mod pQ)`. -/
def ap (p Q : ℕ) : Set ℕ := {n | 0 < n ∧ n ≡ Q [MOD p * Q]}

lemma mem_ap_iff {p Q n : ℕ} (hp : 1 < p) (hQ : 0 < Q) :
    n ∈ ap p Q ↔ ∃ k : ℕ, n = Q * (1 + p * k) := by
  have hlt : Q < p * Q := by nlinarith
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨_, j, hj⟩ := modEq_decomp hlt h
    exact ⟨j, by rw [hj]; ring⟩
  · rintro ⟨k, rfl⟩
    refine ⟨by positivity, ?_⟩
    have : Q * (1 + p * k) = Q + (p * Q) * k := by ring
    rw [this]
    exact Nat.add_mul_mod_self_left Q (p * Q) k

lemma hasDensity_ap {p Q : ℕ} (hp : 1 < p) (hQ : 0 < Q) :
    HasDensity (ap p Q) (1 / ((p : ℝ) * Q)) := by
  have := hasDensity_modEq (M := p * Q) (v := Q) hQ (by nlinarith)
  simpa [ap] using this

lemma ap_add_ap {p Q : ℕ} (hp : 2 < p) (hQ : 0 < Q) :
    ap p Q + ap p Q = {n | 0 < n ∧ n ≡ 2 * Q [MOD p * Q]} := by
  have hlt : 2 * Q < p * Q := by nlinarith
  ext n
  simp only [Set.mem_add, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ⟨ha0, ha⟩, b, ⟨hb0, hb⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    have := ha.add hb
    rwa [← two_mul] at this
  · rintro ⟨hn, h⟩
    obtain ⟨hle, j, hj⟩ := modEq_decomp hlt h
    refine ⟨Q, ⟨hQ, Nat.ModEq.refl _⟩, Q + (p * Q) * j, ⟨by positivity, ?_⟩, by omega⟩
    exact Nat.add_mul_mod_self_left Q (p * Q) j

lemma hasDensity_ap_add_ap {p Q : ℕ} (hp : 2 < p) (hQ : 0 < Q) :
    HasDensity (ap p Q + ap p Q) (1 / ((p : ℝ) * Q)) := by
  rw [ap_add_ap hp hQ]
  have := hasDensity_modEq (M := p * Q) (v := 2 * Q) (by omega) (by nlinarith)
  simpa using this

/-! ## Small radius forces all multiples of `Q` -/

lemma multiples_mem_bohr {p Q s : ℕ} {θ : Fin s → ℝ} {ρ : ℝ} (hp : 4 < p) (hQ : 0 < Q)
    (hsub : ap p Q ⊆ bohr θ ρ) (hρ : ρ < 1 / (2 * (p : ℝ))) :
    ∀ m : ℕ, 0 < m → Q * m ∈ bohr θ ρ := by
  intro m hm
  have hpR : (4 : ℝ) < p := by exact_mod_cast hp
  have hQmem : Q ∈ ap p Q := ⟨hQ, Nat.ModEq.refl _⟩
  refine ⟨by positivity, fun i => ?_⟩
  have h0 : distInt ((Q : ℝ) * θ i) ≤ ρ := by
    have := (hsub hQmem).2 i
    exact this
  have hρ0 : 0 ≤ ρ := le_trans (distInt_nonneg _) h0
  have hk : ∀ k : ℕ, distInt ((k : ℝ) * ((p : ℝ) * Q * θ i)) < 1 / 4 := by
    intro k
    have hmem : Q + (p * Q) * k ∈ ap p Q :=
      ⟨by positivity, Nat.add_mul_mod_self_left Q (p * Q) k⟩
    have h1 := (hsub hmem).2 i
    have e : (k : ℝ) * ((p : ℝ) * Q * θ i) =
        ((Q + (p * Q) * k : ℕ) : ℝ) * θ i - (Q : ℝ) * θ i := by push_cast; ring
    rw [e]
    have h2 := distInt_sub_le (((Q + (p * Q) * k : ℕ) : ℝ) * θ i) ((Q : ℝ) * θ i)
    have h3 : 1 / (p : ℝ) < 1 / 4 := by
      apply one_div_lt_one_div_of_lt <;> linarith
    have h4 : 2 * ρ < 1 / (p : ℝ) := by
      have : 1 / (2 * (p : ℝ)) = (1 / (p : ℝ)) / 2 := by field_simp
      linarith
    linarith
  have hz := distInt_eq_zero_of_forall_mul_lt hk
  unfold distInt at hz
  have hz' : (p : ℝ) * ((Q : ℝ) * θ i) = (round ((p : ℝ) * Q * θ i) : ℤ) := by
    have := abs_eq_zero.mp hz
    linarith
  set w := (Q : ℝ) * θ i with hw
  have hmz : ((round ((p : ℝ) * Q * θ i) - p * round w : ℤ) : ℝ) = (p : ℝ) * (w - round w) := by
    push_cast
    rw [← hz']
    ring
  have hlt : |(p : ℝ) * (w - round w)| < 1 := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < p)]
    have h5 : |w - round w| ≤ ρ := h0
    have h6 : (p : ℝ) * ρ < 1 / 2 := by
      have : ρ * (2 * p) < 1 := by
        rwa [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * p)] at hρ
      nlinarith
    nlinarith [abs_nonneg (w - round w)]
  rw [← hmz] at hlt
  have hint : round ((p : ℝ) * Q * θ i) - p * round w = 0 := by
    have : |round ((p : ℝ) * Q * θ i) - p * round w| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp this
  have hw0 : w = round w := by
    have : ((round ((p : ℝ) * Q * θ i) - p * round w : ℤ) : ℝ) = 0 := by rw [hint]; simp
    rw [hmz] at this
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have := (mul_eq_zero.mp this).resolve_left hp0
    linarith
  have : ((Q * m : ℕ) : ℝ) * θ i = ((m * round w : ℤ) : ℝ) := by
    have e : ((Q * m : ℕ) : ℝ) * θ i = (m : ℝ) * w := by rw [hw]; push_cast; ring
    rw [e]
    push_cast
    rw [← hw0]
  rw [this]
  have : distInt (((m * round w : ℤ) : ℝ)) = 0 := by
    unfold distInt
    rw [round_intCast]
    simp
  rw [this]
  exact hρ0

/-! ## Main theorem -/

lemma cnt_multiples_ge {S : Set ℕ} {Q : ℕ} (hQ : 0 < Q) (h : ∀ m : ℕ, 0 < m → Q * m ∈ S)
    (N : ℕ) : N / Q ≤ cnt S N := by
  classical
  unfold cnt
  have : ((Finset.Icc 1 (N / Q)).image (fun m => Q * m)) ⊆ (Finset.Icc 1 N).filter (· ∈ S) := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_Icc] at hn
    obtain ⟨m, ⟨hm1, hm2⟩, rfl⟩ := hn
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos hQ hm1, ?_⟩, h m hm1⟩
    calc Q * m ≤ Q * (N / Q) := Nat.mul_le_mul_left _ hm2
      _ ≤ N := Nat.mul_div_le N Q
  have hinj : Set.InjOn (fun m => Q * m) (Finset.Icc 1 (N / Q) : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hQ hab
  calc N / Q = (Finset.Icc 1 (N / Q)).card := by simp
    _ = ((Finset.Icc 1 (N / Q)).image (fun m => Q * m)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card this

/-- **Centered one-class example at doubling one.**  Let `C ≥ 1`, let `p` be an integer with
`p > 4` and `p > 2C`, and let `Q ≥ 1`.  The set `A'_Q = {Q m : m ≥ 1, m ≡ 1 (mod p)}` and its sumset
`A'_Q + A'_Q` both have natural density `α = 1/(pQ)`.  If a centered Bohr set of dimension `s`
and one common radius `ρ` contains `A'_Q` and has lower density at most `C α`, then
`p Q ≤ C (2p+1)^s`; hence `s ≥ log (1/(C α)) / log (2p+1)`. -/
theorem centered_common_radius_log_dimension (C : ℝ) (hC : 1 ≤ C) (p Q : ℕ) (hp4 : 4 < p)
    (hpC : 2 * C < p) (hQ : 0 < Q) :
    HasDensity (ap p Q) (1 / ((p : ℝ) * Q)) ∧
    HasDensity (ap p Q + ap p Q) (1 / ((p : ℝ) * Q)) ∧
    ∀ (s : ℕ) (θ : Fin s → ℝ) (ρ : ℝ), ap p Q ⊆ bohr θ ρ →
      LowerDensityLE (bohr θ ρ) (C * (1 / ((p : ℝ) * Q))) →
      (p : ℝ) * Q ≤ C * ((2 * p + 1 : ℕ) : ℝ) ^ s := by
  have hp1 : 1 < p := by omega
  refine ⟨hasDensity_ap hp1 hQ, hasDensity_ap_add_ap (by omega) hQ, ?_⟩
  intro s θ ρ hsub hdens
  have hpR : (4 : ℝ) < p := by exact_mod_cast hp4
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hpQ : (0 : ℝ) < (p : ℝ) * Q := by positivity
  by_cases hρ : ρ < 1 / (2 * (p : ℝ))
  · exfalso
    have hmul := multiples_mem_bohr (by omega) hQ hsub hρ
    have hcnt : ∀ N : ℕ, (1 / (Q : ℝ)) * N - 1 ≤ cnt (bohr θ ρ) N := by
      intro N
      have h1 := natDiv_real_ge N Q hQ
      have h2 : ((N / Q : ℕ) : ℝ) ≤ cnt (bohr θ ρ) N := by
        exact_mod_cast cnt_multiples_ge hQ hmul N
      have : (1 / (Q : ℝ)) * N = N / Q := by ring
      linarith
    have := le_of_cnt_lower hcnt hdens
    rw [div_le_iff₀ hQR] at this
    have e : C * (1 / ((p : ℝ) * Q)) * Q = C / p := by field_simp
    rw [e, le_div_iff₀ (by linarith)] at this
    linarith
  · push Not at hρ
    have hq : 0 < 2 * p + 1 := by omega
    have hqR : (0 : ℝ) < ((2 * p + 1 : ℕ) : ℝ) := by exact_mod_cast hq
    have hρ' : 1 / (((2 * p + 1 : ℕ)) : ℝ) ≤ ρ := by
      refine le_trans ?_ hρ
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith
    have hcnt : ∀ N : ℕ, (1 / ((2 * p + 1 : ℕ) : ℝ) ^ s) * N - 1 ≤ cnt (bohr θ ρ) N := by
      intro N
      have h1 := natDiv_real_ge N ((2 * p + 1) ^ s) (by positivity)
      have h2 : ((N / (2 * p + 1) ^ s : ℕ) : ℝ) ≤ cnt (bohr θ ρ) N := by
        exact_mod_cast cnt_bohr_ge θ hq hρ' N
      have : (1 / ((2 * p + 1 : ℕ) : ℝ) ^ s) * N = N / (((2 * p + 1) ^ s : ℕ) : ℝ) := by
        push_cast; ring
      linarith
    have := le_of_cnt_lower hcnt hdens
    have hqs : (0 : ℝ) < ((2 * p + 1 : ℕ) : ℝ) ^ s := by positivity
    calc (p : ℝ) * Q = (p * Q) * ((1 / ((2 * p + 1 : ℕ) : ℝ) ^ s) * ((2 * p + 1 : ℕ) : ℝ) ^ s) := by
          field_simp
      _ = (p * Q) * (1 / ((2 * p + 1 : ℕ) : ℝ) ^ s) * ((2 * p + 1 : ℕ) : ℝ) ^ s := by ring
      _ ≤ (p * Q) * (C * (1 / ((p : ℝ) * Q))) * ((2 * p + 1 : ℕ) : ℝ) ^ s := by gcongr
      _ = C * ((2 * p + 1 : ℕ) : ℝ) ^ s := by field_simp

/-- Logarithmic form: `s log (2p+1) ≥ log (1/(C α))` with `α = 1/(pQ)`. -/
theorem centered_common_radius_log_dimension_log (C : ℝ) (hC : 1 ≤ C) (p Q : ℕ) (hp4 : 4 < p)
    (hpC : 2 * C < p) (hQ : 0 < Q) (s : ℕ) (θ : Fin s → ℝ) (ρ : ℝ) (hsub : ap p Q ⊆ bohr θ ρ)
    (hdens : LowerDensityLE (bohr θ ρ) (C * (1 / ((p : ℝ) * Q)))) :
    Real.log (1 / (C * (1 / ((p : ℝ) * Q)))) ≤ s * Real.log ((2 * p + 1 : ℕ) : ℝ) := by
  have h := (centered_common_radius_log_dimension C hC p Q hp4 hpC hQ).2.2 s θ ρ hsub hdens
  have hpR : (4 : ℝ) < p := by exact_mod_cast hp4
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hpQ : (0 : ℝ) < (p : ℝ) * Q := by positivity
  have hC0 : 0 < C := by linarith
  have e : 1 / (C * (1 / ((p : ℝ) * Q))) = (p * Q) / C := by field_simp
  rw [e, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ hC0]
  linarith


/-! ## Translates and the general lower bound -/

/-- Integer translate by `t` of the Bohr set of rank `s` and common radius `ρ`, inside the
positive integers: `‖(n - t) θ_i‖ ≤ ρ` for every `i`. -/
def bohrT {s : ℕ} (t : ℤ) (θ : Fin s → ℝ) (ρ : ℝ) : Set ℕ :=
  {n | 0 < n ∧ ∀ i, distInt (((n : ℝ) - t) * θ i) ≤ ρ}

lemma cnt_bohrT_ge {s : ℕ} (t : ℤ) (θ : Fin s → ℝ) (ρ : ℝ) (N : ℕ) :
    cnt (bohr θ ρ) (N - t.natAbs) ≤ cnt (bohrT t θ ρ) N + t.natAbs := by
  classical
  set T := t.natAbs with hT
  unfold cnt
  have hsplit : (Finset.Icc 1 (N - T)).filter (· ∈ bohr θ ρ) ⊆
      (Finset.Icc 1 T) ∪ (((Finset.Icc (T + 1) (N - T)).filter (· ∈ bohr θ ρ))) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hm ⊢
    by_cases h : m ≤ T
    · left; omega
    · right; exact ⟨⟨by omega, hm.1.2⟩, hm.2⟩
  have himg : ((Finset.Icc (T + 1) (N - T)).filter (· ∈ bohr θ ρ)).image
      (fun m : ℕ => ((m : ℤ) + t).toNat) ⊆ (Finset.Icc 1 N).filter (· ∈ bohrT t θ ρ) := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨m, ⟨⟨hm1, hm2⟩, hmb⟩, rfl⟩ := hn
    have hTt : (T : ℤ) = |t| := by rw [hT]; exact Int.natCast_natAbs t
    have hab : -(T : ℤ) ≤ t := by rw [hTt]; exact neg_abs_le t
    have hba : t ≤ T := by rw [hTt]; exact le_abs_self t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have h1 : (1 : ℤ) ≤ (m : ℤ) + t := by omega
    have hcast : (((m : ℤ) + t).toNat : ℝ) = (m : ℝ) + t := by
      have : ((((m : ℤ) + t).toNat : ℤ) : ℝ) = (((m : ℤ) + t : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at this
      exact_mod_cast this
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    intro i
    rw [hcast]
    have := hmb.2 i
    simpa using this
  have hinj : Set.InjOn (fun m : ℕ => ((m : ℤ) + t).toNat)
      (((Finset.Icc (T + 1) (N - T)).filter (· ∈ bohr θ ρ) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at ha hb
    have hTt : (T : ℤ) = |t| := by rw [hT]; exact Int.natCast_natAbs t
    have hab' : -(T : ℤ) ≤ t := by rw [hTt]; exact neg_abs_le t
    simp only at hab
    omega
  calc ((Finset.Icc 1 (N - T)).filter (· ∈ bohr θ ρ)).card
      ≤ ((Finset.Icc 1 T) ∪ (((Finset.Icc (T + 1) (N - T)).filter (· ∈ bohr θ ρ)))).card :=
        Finset.card_le_card hsplit
    _ ≤ (Finset.Icc 1 T).card + ((Finset.Icc (T + 1) (N - T)).filter (· ∈ bohr θ ρ)).card :=
        Finset.card_union_le _ _
    _ ≤ T + ((Finset.Icc 1 N).filter (· ∈ bohrT t θ ρ)).card := by
        have h1 : (Finset.Icc 1 T).card = T := by simp
        have h2 : ((Finset.Icc (T + 1) (N - T)).filter (· ∈ bohr θ ρ)).card =
            (((Finset.Icc (T + 1) (N - T)).filter (· ∈ bohr θ ρ)).image
              (fun m : ℕ => ((m : ℤ) + t).toNat)).card :=
          (Finset.card_image_of_injOn hinj).symm
        have h3 := Finset.card_le_card himg
        omega
    _ = _ := add_comm _ _

/-- **Lower bound for the density of a translated Bohr set.**  Let `q ≥ 1` and `ρ ≥ 1/q`.  Every
integer translate of a Bohr set of rank `s` and common radius `ρ` has lower natural density at
least `q^{-s}`: if its lower density is at most `c`, then `1/q^s ≤ c`. -/
theorem bohrT_lowerDensity_ge {s : ℕ} (t : ℤ) (θ : Fin s → ℝ) {ρ : ℝ} {q : ℕ} (hq : 0 < q)
    (hρ : 1 / (q : ℝ) ≤ ρ) {c : ℝ} (hc : LowerDensityLE (bohrT t θ ρ) c) :
    1 / (q : ℝ) ^ s ≤ c := by
  have hqs : (0 : ℝ) < (q : ℝ) ^ s := by positivity
  apply le_of_cnt_lower (b := 2 * t.natAbs + 1) _ hc
  intro N
  have h1 := cnt_bohr_ge θ hq hρ (N - t.natAbs)
  have h2 := natDiv_real_ge (N - t.natAbs) (q ^ s) (by positivity)
  have h3 := cnt_bohrT_ge t θ ρ N
  have h4 : ((N - t.natAbs : ℕ) : ℝ) ≥ (N : ℝ) - t.natAbs := by
    have : N ≤ (N - t.natAbs) + t.natAbs := by omega
    have h : (N : ℝ) ≤ ((N - t.natAbs : ℕ) : ℝ) + t.natAbs := by exact_mod_cast this
    linarith
  have h5 : ((N - t.natAbs) / q ^ s : ℕ) ≤ cnt (bohr θ ρ) (N - t.natAbs) := h1
  have h5' : (((N - t.natAbs) / q ^ s : ℕ) : ℝ) ≤ cnt (bohr θ ρ) (N - t.natAbs) := by
    exact_mod_cast h5
  have h3' : (cnt (bohr θ ρ) (N - t.natAbs) : ℝ) ≤ cnt (bohrT t θ ρ) N + t.natAbs := by
    exact_mod_cast h3
  have h6 : (((N - t.natAbs : ℕ) : ℝ)) / ((q ^ s : ℕ) : ℝ) ≥
      ((N : ℝ) - t.natAbs) / (q : ℝ) ^ s := by
    push_cast
    exact div_le_div_of_nonneg_right h4 hqs.le
  have hT0 : (0 : ℝ) ≤ t.natAbs := Nat.cast_nonneg _
  have h7 : (t.natAbs : ℝ) / (q : ℝ) ^ s ≤ t.natAbs := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast hq)
    exact div_le_self hT0 hq1
  have e : (1 / (q : ℝ) ^ s) * N = (N : ℝ) / (q : ℝ) ^ s := by ring
  have e2 : ((N : ℝ) - t.natAbs) / (q : ℝ) ^ s = N / (q : ℝ) ^ s - t.natAbs / (q : ℝ) ^ s := by
    ring
  push_cast at h2 h6
  linarith

/-! ## Density bookkeeping -/

lemma hasDensity_of_bounds {S : Set ℕ} {a b : ℝ} (h1 : ∀ N : ℕ, a * N - b ≤ cnt S N)
    (h2 : ∀ N : ℕ, (cnt S N : ℝ) ≤ a * N + b) : HasDensity S a := by
  have tl : Tendsto (fun N : ℕ => a - b / (N : ℝ)) atTop (𝓝 a) := by
    have := tendsto_const_div_atTop_nhds_zero_nat b
    simpa using (tendsto_const_nhds (x := a)).sub this
  have tu : Tendsto (fun N : ℕ => a + b / (N : ℝ)) atTop (𝓝 a) := by
    have := tendsto_const_div_atTop_nhds_zero_nat b
    simpa using (tendsto_const_nhds (x := a)).add this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tl tu
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    rw [le_div_iff₀ hNR]
    have := h1 N
    have e : (a - b / N) * N = a * N - b := by field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hNR]
    have := h2 N
    have e : (a + b / N) * N = a * N + b := by field_simp
    linarith

lemma cnt_union_of_disjoint {S T : Set ℕ} (h : Disjoint S T) (N : ℕ) :
    cnt (S ∪ T) N = cnt S N + cnt T N := by
  classical
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext n
    simp only [Finset.mem_filter, Set.mem_union, Finset.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [Finset.mem_filter] at hn hn'
    exact Set.disjoint_left.mp h hn.2 hn'.2

lemma hasDensity_union {S T : Set ℕ} {a b : ℝ} (hS : HasDensity S a) (hT : HasDensity T b)
    (h : Disjoint S T) : HasDensity (S ∪ T) (a + b) := by
  have := hS.add hT
  unfold HasDensity at *
  refine this.congr (fun N => ?_)
  rw [cnt_union_of_disjoint h N]
  push_cast
  ring

lemma cnt_union_le (S T : Set ℕ) (N : ℕ) : cnt (S ∪ T) N ≤ cnt S N + cnt T N := by
  classical
  unfold cnt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro n hn
  simp only [Finset.mem_filter, Set.mem_union, Finset.mem_union] at hn ⊢
  tauto

lemma cnt_pair_le (a b : ℕ) (N : ℕ) : cnt ({a, b} : Set ℕ) N ≤ 2 := by
  classical
  unfold cnt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_le_two (a := a) (b := b))
  intro n hn
  simp only [Finset.mem_filter, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact hn.2

/-- Removing finitely many (here at most two) points does not change a natural density. -/
lemma hasDensity_of_sandwich {U T : Set ℕ} {d : ℝ} {a b : ℕ} (hU : HasDensity U d)
    (hTU : T ⊆ U) (hUT : U ⊆ T ∪ {a, b}) : HasDensity T d := by
  have tl : Tendsto (fun N : ℕ => (cnt U N : ℝ) / N - 2 / (N : ℝ)) atTop (𝓝 d) := by
    have := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
    simpa using hU.sub this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tl hU
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : cnt U N ≤ cnt T N + 2 := by
      have := cnt_mono hUT N
      have := cnt_union_le T {a, b} N
      have := cnt_pair_le a b N
      omega
    have h2 : (cnt U N : ℝ) ≤ cnt T N + 2 := by exact_mod_cast h1
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hNR.le
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    exact div_le_div_of_nonneg_right (by exact_mod_cast cnt_mono hTU N) hNR.le

/-! ## The sets `A_Q` -/

/-- `A_Q = {Q m : m ≥ 1, m ≡ 0 or 1 (mod p)}`. -/
def AQ (p Q : ℕ) : Set ℕ := {n | ∃ m : ℕ, 0 < m ∧ (m % p = 0 ∨ m % p = 1) ∧ n = Q * m}

/-- Positive multiples of `M`. -/
def mult (M : ℕ) : Set ℕ := {n | 0 < n ∧ M ∣ n}

lemma hasDensity_mult {M : ℕ} (hM : 0 < M) : HasDensity (mult M) (1 / (M : ℝ)) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hc : ∀ N : ℕ, cnt (mult M) N = N / M := by
    intro N
    classical
    rw [← Nat.card_multiples' N M]
    unfold cnt
    refine congrArg Finset.card (Finset.ext fun n => ?_)
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_Icc, Finset.mem_range, mult, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨by omega, by omega, h4⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by omega, by omega⟩, by omega, h3⟩
  apply hasDensity_of_bounds (b := 1)
  · intro N
    rw [hc N]
    have := natDiv_real_ge N M hM
    have e : 1 / (M : ℝ) * N = N / M := by ring
    linarith
  · intro N
    rw [hc N]
    have := natDiv_real_le N M
    have e : 1 / (M : ℝ) * N = N / M := by ring
    linarith

lemma AQ_eq {p Q : ℕ} (hp : 1 < p) (hQ : 0 < Q) : AQ p Q = mult (p * Q) ∪ ap p Q := by
  have hlt : Q < p * Q := by nlinarith
  ext n
  simp only [AQ, mult, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm, hmp, rfl⟩
    have hdecomp : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
    rcases hmp with h | h
    · left
      refine ⟨by positivity, ?_⟩
      refine ⟨m / p, ?_⟩
      rw [h] at hdecomp
      nlinarith
    · right
      refine (mem_ap_iff hp hQ).mpr ⟨m / p, ?_⟩
      rw [h] at hdecomp
      congr 1
      linarith
  · rintro (⟨hn, k, rfl⟩ | h)
    · refine ⟨p * k, ?_, Or.inl (Nat.mul_mod_right _ _), by ring⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hn
      · positivity
    · obtain ⟨k, rfl⟩ := (mem_ap_iff hp hQ).mp h
      refine ⟨1 + p * k, by positivity, Or.inr ?_, rfl⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]

lemma disjoint_mult_ap {p Q : ℕ} (hp : 1 < p) (hQ : 0 < Q) : Disjoint (mult (p * Q)) (ap p Q) := by
  have hlt : Q < p * Q := by nlinarith
  rw [Set.disjoint_left]
  rintro n ⟨hn, hd⟩ ⟨_, h⟩
  have h1 : n % (p * Q) = 0 := Nat.mod_eq_zero_of_dvd hd
  have h2 : n % (p * Q) = Q := by
    have := h
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt hlt]
  omega

lemma hasDensity_AQ {p Q : ℕ} (hp : 1 < p) (hQ : 0 < Q) :
    HasDensity (AQ p Q) (2 / ((p : ℝ) * Q)) := by
  rw [AQ_eq hp hQ]
  have hpQ : 0 < p * Q := by positivity
  have := hasDensity_union (hasDensity_mult hpQ) (hasDensity_ap hp hQ) (disjoint_mult_ap hp hQ)
  convert this using 1
  push_cast
  ring


/-- The residue class `2Q` modulo `pQ`, inside the positive integers. -/
def two (p Q : ℕ) : Set ℕ := {n | 0 < n ∧ n ≡ 2 * Q [MOD p * Q]}

lemma hasDensity_two {p Q : ℕ} (hp : 2 < p) (hQ : 0 < Q) :
    HasDensity (two p Q) (1 / ((p : ℝ) * Q)) := by
  have := hasDensity_modEq (M := p * Q) (v := 2 * Q) (by omega) (by nlinarith)
  simpa [two] using this

lemma mod_of_mem_mult {p Q n : ℕ} (h : n ∈ mult (p * Q)) : n % (p * Q) = 0 :=
  Nat.mod_eq_zero_of_dvd h.2

lemma mod_of_mem_ap {p Q n : ℕ} (hp : 1 < p) (hQ : 0 < Q) (h : n ∈ ap p Q) :
    n % (p * Q) = Q := by
  have hlt : Q < p * Q := by nlinarith
  have := h.2
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt hlt]

lemma mod_of_mem_two {p Q n : ℕ} (hp : 2 < p) (hQ : 0 < Q) (h : n ∈ two p Q) :
    n % (p * Q) = 2 * Q := by
  have hlt : 2 * Q < p * Q := by nlinarith
  have := h.2
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt hlt]

lemma hasDensity_U {p Q : ℕ} (hp : 2 < p) (hQ : 0 < Q) :
    HasDensity (mult (p * Q) ∪ ap p Q ∪ two p Q) (3 / ((p : ℝ) * Q)) := by
  have hpQ : 0 < p * Q := by positivity
  have h1 := hasDensity_union (hasDensity_mult hpQ) (hasDensity_ap (by omega) hQ)
    (disjoint_mult_ap (by omega) hQ)
  have hd : Disjoint (mult (p * Q) ∪ ap p Q) (two p Q) := by
    rw [Set.disjoint_left]
    intro n hn h2
    have := mod_of_mem_two hp hQ h2
    rcases hn with hn | hn
    · have := mod_of_mem_mult hn; omega
    · have := mod_of_mem_ap (by omega) hQ hn; omega
  have h2 := hasDensity_union h1 (hasDensity_two hp hQ) hd
  convert h2 using 1
  push_cast
  ring

lemma AQ_add_subset {p Q : ℕ} (hp : 2 < p) (hQ : 0 < Q) :
    AQ p Q + AQ p Q ⊆ mult (p * Q) ∪ ap p Q ∪ two p Q := by
  rintro n ⟨a, ⟨m1, hm1, h1, rfl⟩, b, ⟨m2, hm2, h2, rfl⟩, rfl⟩
  have hsum : Q * m1 + Q * m2 = Q * (m1 + m2) := by ring
  show Q * m1 + Q * m2 ∈ _
  rw [hsum]
  set m := m1 + m2 with hm
  have hmod : m % p = m1 % p + m2 % p := by
    rw [hm, Nat.add_mod]
    apply Nat.mod_eq_of_lt
    omega
  have hdec : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
  have hmpos : 0 < m := by omega
  set k := m / p with hk
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · left; left
    have : m % p = 0 := by omega
    refine ⟨by positivity, k, ?_⟩
    rw [this] at hdec
    rw [show m = p * k by omega]; ring
  · left; right
    have : m % p = 1 := by omega
    refine (mem_ap_iff (by omega) hQ).mpr ⟨k, ?_⟩
    rw [this] at hdec
    congr 1; omega
  · left; right
    have : m % p = 1 := by omega
    refine (mem_ap_iff (by omega) hQ).mpr ⟨k, ?_⟩
    rw [this] at hdec
    congr 1; omega
  · right
    have : m % p = 2 := by omega
    refine ⟨by positivity, ?_⟩
    rw [this] at hdec
    have e : Q * m = 2 * Q + (p * Q) * k := by
      have : m = 2 + p * k := by omega
      rw [this]; ring
    rw [e]
    exact Nat.add_mul_mod_self_left (2 * Q) (p * Q) k

lemma subset_AQ_add {p Q : ℕ} (hp : 2 < p) (hQ : 0 < Q) :
    mult (p * Q) ∪ ap p Q ∪ two p Q ⊆ (AQ p Q + AQ p Q) ∪ {Q, p * Q} := by
  have hmemAQ : ∀ m : ℕ, 0 < m → (m % p = 0 ∨ m % p = 1) → Q * m ∈ AQ p Q :=
    fun m hm h => ⟨m, hm, h, rfl⟩
  intro n hn
  by_cases hex : n = Q ∨ n = p * Q
  · right; simpa [Set.mem_insert_iff] using hex
  left
  push Not at hex
  have hQp : Q < p * Q := by nlinarith
  rcases hn with (hn | hn) | hn
  · obtain ⟨hn0, k, rfl⟩ := hn
    have hk : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k
        · simp at hn0
        · exact absurd (by ring) hex.2
      · exact h
    refine ⟨Q * p, hmemAQ p (by omega) (Or.inl (Nat.mod_self p)), Q * (p * (k - 1)),
      hmemAQ _ (Nat.mul_pos (by omega) (by omega)) (Or.inl (Nat.mul_mod_right _ _)), ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  · obtain ⟨k, rfl⟩ := (mem_ap_iff (by omega) hQ).mp hn
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; exact absurd (by ring) hex.1
      · exact h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨Q * p, hmemAQ p (by omega) (Or.inl (Nat.mod_self p)), Q * (1 + p * j),
      hmemAQ _ (by positivity) (Or.inr ?_), ?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · ring
  · obtain ⟨hle, j, hj⟩ := modEq_decomp (by nlinarith : 2 * Q < p * Q) hn.2
    refine ⟨Q * 1, hmemAQ 1 (by omega) (Or.inr (Nat.mod_eq_of_lt (by omega))), Q * (1 + p * j),
      hmemAQ _ (by positivity) (Or.inr ?_), ?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · rw [hj]; ring

lemma hasDensity_AQ_add {p Q : ℕ} (hp : 2 < p) (hQ : 0 < Q) :
    HasDensity (AQ p Q + AQ p Q) (3 / ((p : ℝ) * Q)) :=
  hasDensity_of_sandwich (hasDensity_U hp hQ) (U := mult (p * Q) ∪ ap p Q ∪ two p Q)
    (AQ_add_subset hp hQ) (subset_AQ_add hp hQ)


/-! ## Small radius forces all multiples of `Q` (translated case) -/

lemma multiples_mem_bohrT {p Q s : ℕ} {θ : Fin s → ℝ} {ρ : ℝ} {t : ℤ} (hp : 4 < p) (hQ : 0 < Q)
    (hsub : AQ p Q ⊆ bohrT t θ ρ) (hρ : ρ < 1 / (2 * (p : ℝ))) :
    ∀ m : ℕ, 0 < m → Q * m ∈ bohrT t θ ρ := by
  intro m hm
  have hpR : (4 : ℝ) < p := by exact_mod_cast hp
  have hp1 : 1 < p := by omega
  have hmem : ∀ m : ℕ, 0 < m → (m % p = 0 ∨ m % p = 1) → Q * m ∈ bohrT t θ ρ :=
    fun m hm h => hsub ⟨m, hm, h, rfl⟩
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt hp1
  refine ⟨by positivity, fun i => ?_⟩
  have hA : ∀ m : ℕ, 0 < m → (m % p = 0 ∨ m % p = 1) →
      distInt (((m : ℝ) * ((Q : ℝ) * θ i)) - t * θ i) ≤ ρ := by
    intro m hm' h
    have := (hmem m hm' h).2 i
    have e : (((Q * m : ℕ) : ℝ) - t) * θ i = (m : ℝ) * ((Q : ℝ) * θ i) - t * θ i := by
      push_cast; ring
    rwa [e] at this
  set w := (Q : ℝ) * θ i with hw
  set y := (t : ℝ) * θ i with hy
  have h1 : distInt (w - y) ≤ ρ := by
    have := hA 1 (by omega) (Or.inr h1mod)
    simpa using this
  have hρ0 : 0 ≤ ρ := le_trans (distInt_nonneg _) h1
  have h2ρ : 2 * ρ < 1 / (p : ℝ) := by
    have : 1 / (2 * (p : ℝ)) = (1 / (p : ℝ)) / 2 := by field_simp
    linarith
  have hp14 : 1 / (p : ℝ) < 1 / 4 := by
    apply one_div_lt_one_div_of_lt <;> linarith
  -- differences of members of the class `m ≡ 1`
  have hk : ∀ k : ℕ, distInt ((k : ℝ) * ((p : ℝ) * w)) < 1 / 4 := by
    intro k
    have hk1 := hA (1 + p * k) (by positivity) (Or.inr (by
      rw [Nat.add_mul_mod_self_left, h1mod]))
    have e : (k : ℝ) * ((p : ℝ) * w) =
        (((1 + p * k : ℕ) : ℝ) * w - y) - (w - y) := by push_cast; ring
    rw [e]
    have := distInt_sub_le (((1 + p * k : ℕ) : ℝ) * w - y) (w - y)
    linarith
  have hz := distInt_eq_zero_of_forall_mul_lt hk
  have hzr : (p : ℝ) * w = (round ((p : ℝ) * w) : ℤ) := by
    have := abs_eq_zero.mp hz
    linarith
  -- comparing the two classes
  have hcmp : distInt ((p : ℝ) * w - w) ≤ 2 * ρ := by
    have hp0 := hA p (by omega) (Or.inl (Nat.mod_self p))
    have h := distInt_sub_le (((p : ℝ) * w) - y) (w - y)
    have e : ((p : ℝ) * w - y) - (w - y) = (p : ℝ) * w - w := by ring
    rw [e] at h
    have hp0' : distInt (((p : ℝ) * w) - y) ≤ ρ := by
      simpa [hw, mul_comm, mul_assoc, mul_left_comm] using hp0
    linarith
  have hfin : ∀ n : ℤ, distInt ((n : ℝ) - y) = distInt y := by
    intro n
    have : (n : ℝ) - y = -y + n := by ring
    rw [this, distInt_add_int, distInt_neg]
  have hw2 : distInt w ≤ 2 * ρ := by
    have e : (p : ℝ) * w - w = -w + ((round ((p : ℝ) * w) : ℤ) : ℝ) := by rw [← hzr]; ring
    rw [e, distInt_add_int, distInt_neg] at hcmp
    exact hcmp
  have hwint : w = (round w : ℤ) := by
    set r := round w with hr
    have he : |w - r| ≤ 2 * ρ := hw2
    have hmz : ((round ((p : ℝ) * w) - p * r : ℤ) : ℝ) = (p : ℝ) * (w - r) := by
      push_cast
      rw [← hzr]
      ring
    have hlt : |(p : ℝ) * (w - r)| < 1 := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < p)]
      have h6 : (p : ℝ) * (2 * ρ) < 1 := by
        have : (2 * ρ) * p < 1 := by
          rwa [lt_div_iff₀ (by linarith : (0 : ℝ) < p)] at h2ρ
        linarith
      nlinarith [abs_nonneg (w - r)]
    rw [← hmz] at hlt
    have hint : round ((p : ℝ) * w) - p * r = 0 := by
      have : |round ((p : ℝ) * w) - p * r| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.mp this
    have : ((round ((p : ℝ) * w) - p * r : ℤ) : ℝ) = 0 := by rw [hint]; simp
    rw [hmz] at this
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have := (mul_eq_zero.mp this).resolve_left hp0
    linarith
  have hy1 : distInt y ≤ ρ := by
    have := hfin (round w)
    rw [← hwint] at this
    rw [← this]; exact h1
  have e : (((Q * m : ℕ) : ℝ) - t) * θ i = ((m * round w : ℤ) : ℝ) - y := by
    have e1 : (((Q * m : ℕ) : ℝ) - t) * θ i = (m : ℝ) * w - y := by
      rw [hw, hy]; push_cast; ring
    rw [e1]
    push_cast
    rw [← hwint]
  rw [e, hfin]
  exact hy1


/-- **Two-class example with integer translates (`PROOF.md`, section 5).**  Let `C ≥ 1`, let `p`
be an integer with `p > 4` and `p > 2C`, and let `Q ≥ 1`.  The set
`A_Q = {Q m : m ≥ 1, m ≡ 0 or 1 (mod p)}` has natural density `α = 2/(pQ)` and `A_Q + A_Q` has
natural density `3/(pQ)`.  If an integer translate of a Bohr set of rank `s` and one common
radius `ρ` contains `A_Q` and has lower density at most `C α`, then `p Q ≤ 2 C (2p+1)^s`. -/
theorem translate_common_radius_log_dimension (C : ℝ) (hC : 1 ≤ C) (p Q : ℕ) (hp4 : 4 < p)
    (hpC : 2 * C < p) (hQ : 0 < Q) :
    HasDensity (AQ p Q) (2 / ((p : ℝ) * Q)) ∧
    HasDensity (AQ p Q + AQ p Q) (3 / ((p : ℝ) * Q)) ∧
    ∀ (s : ℕ) (θ : Fin s → ℝ) (ρ : ℝ) (t : ℤ), AQ p Q ⊆ bohrT t θ ρ →
      LowerDensityLE (bohrT t θ ρ) (C * (2 / ((p : ℝ) * Q))) →
      (p : ℝ) * Q ≤ 2 * C * ((2 * p + 1 : ℕ) : ℝ) ^ s := by
  have hp1 : 1 < p := by omega
  refine ⟨hasDensity_AQ hp1 hQ, hasDensity_AQ_add (by omega) hQ, ?_⟩
  intro s θ ρ t hsub hdens
  have hpR : (4 : ℝ) < p := by exact_mod_cast hp4
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hpQ : (0 : ℝ) < (p : ℝ) * Q := by positivity
  by_cases hρ : ρ < 1 / (2 * (p : ℝ))
  · exfalso
    have hmul := multiples_mem_bohrT hp4 hQ hsub hρ
    have hcnt : ∀ N : ℕ, (1 / (Q : ℝ)) * N - 1 ≤ cnt (bohrT t θ ρ) N := by
      intro N
      have h1 := natDiv_real_ge N Q hQ
      have h2 : ((N / Q : ℕ) : ℝ) ≤ cnt (bohrT t θ ρ) N := by
        exact_mod_cast cnt_multiples_ge hQ hmul N
      have : (1 / (Q : ℝ)) * N = N / Q := by ring
      linarith
    have := le_of_cnt_lower hcnt hdens
    rw [div_le_iff₀ hQR] at this
    have e : C * (2 / ((p : ℝ) * Q)) * Q = 2 * C / p := by field_simp
    rw [e, le_div_iff₀ (by linarith)] at this
    linarith
  · push Not at hρ
    have hq : 0 < 2 * p + 1 := by omega
    have hρ' : 1 / (((2 * p + 1 : ℕ)) : ℝ) ≤ ρ := by
      refine le_trans ?_ hρ
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith
    have := bohrT_lowerDensity_ge t θ hq hρ' hdens
    have hqs : (0 : ℝ) < ((2 * p + 1 : ℕ) : ℝ) ^ s := by positivity
    calc (p : ℝ) * Q = (p * Q) * ((1 / ((2 * p + 1 : ℕ) : ℝ) ^ s) * ((2 * p + 1 : ℕ) : ℝ) ^ s) := by
          field_simp
      _ = (p * Q) * (1 / ((2 * p + 1 : ℕ) : ℝ) ^ s) * ((2 * p + 1 : ℕ) : ℝ) ^ s := by ring
      _ ≤ (p * Q) * (C * (2 / ((p : ℝ) * Q))) * ((2 * p + 1 : ℕ) : ℝ) ^ s := by gcongr
      _ = 2 * C * ((2 * p + 1 : ℕ) : ℝ) ^ s := by field_simp

/-- Logarithmic form: `s log (2p+1) ≥ log (1/(C α))` with `α = 2/(pQ)`. -/
theorem translate_common_radius_log_dimension_log (C : ℝ) (hC : 1 ≤ C) (p Q : ℕ) (hp4 : 4 < p)
    (hpC : 2 * C < p) (hQ : 0 < Q) (s : ℕ) (θ : Fin s → ℝ) (ρ : ℝ) (t : ℤ)
    (hsub : AQ p Q ⊆ bohrT t θ ρ)
    (hdens : LowerDensityLE (bohrT t θ ρ) (C * (2 / ((p : ℝ) * Q)))) :
    Real.log (1 / (C * (2 / ((p : ℝ) * Q)))) / Real.log ((2 * p + 1 : ℕ) : ℝ) ≤ s := by
  have h := (translate_common_radius_log_dimension C hC p Q hp4 hpC hQ).2.2 s θ ρ t hsub hdens
  have hpR : (4 : ℝ) < p := by exact_mod_cast hp4
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hpQ : (0 : ℝ) < (p : ℝ) * Q := by positivity
  have hC0 : 0 < C := by linarith
  have hlog : 0 < Real.log ((2 * p + 1 : ℕ) : ℝ) := by
    apply Real.log_pos
    have : (9 : ℝ) ≤ ((2 * p + 1 : ℕ) : ℝ) := by
      have : 5 ≤ p := hp4
      exact_mod_cast (by omega : 9 ≤ 2 * p + 1)
    linarith
  have e : 1 / (C * (2 / ((p : ℝ) * Q))) = (p * Q) / (2 * C) := by field_simp
  rw [div_le_iff₀ hlog, e, mul_comm, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

end AckelsbergRichterBohr
