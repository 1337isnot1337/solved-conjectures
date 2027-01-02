import Conjectures.AckelsbergRichterStability.PrefixInequality
import Conjectures.AckelsbergRichterStability.RotationRepair

/-!
# The repair in the sparse case

The first set is kept and the second is replaced by all classes but one together with one point of
the remaining class.  The prefix inequality bounds the density of the discarded elements.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

variable {α β : ℝ} {h r y : ℕ}

theorem cnt_add_le (S : Set ℕ) (M k : ℕ) : cnt S (M + k) ≤ cnt S M + k := by
  classical
  have h1 : pre S (M + k) ⊆ pre S M ∪ Ioc M (M + k) := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_pre.1 hn
    rcases le_or_gt n M with h3 | h3
    · exact mem_union_left _ (mem_pre.2 ⟨⟨h1.1, h3⟩, h2⟩)
    · exact mem_union_right _ (mem_Ioc.2 ⟨h3, h1.2⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rwa [Nat.card_Ioc, Nat.add_sub_cancel_left] at h2

/-- Counting a set inside one class after rescaling. -/
theorem cnt_rescale {S : Set ℕ} (hr : r < h) (hS : ∀ a ∈ S, a % h = r) (K : ℕ) :
    cnt {j | r + h * j ∈ S} K ≤ cnt S (r + h * K) ∧
      cnt S (r + h * K) ≤ cnt {j | r + h * j ∈ S} K + 1 := by
  classical
  have hh : 0 < h := by omega
  constructor
  · refine card_le_card_of_injOn (s := pre {j | r + h * j ∈ S} K) (t := pre S (r + h * K))
      (fun j => r + h * j) ?_ fun i _ j _ hij =>
        Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel hij)
    intro j hj
    obtain ⟨h1, h2⟩ := mem_pre.1 (mem_coe.1 hj)
    have h3 := Nat.mul_le_mul_left h h1.2
    have h4 := Nat.mul_le_mul_left h h1.1
    exact mem_coe.2 (mem_pre.2 ⟨⟨by change 1 ≤ r + h * j; omega, by
      change r + h * j ≤ _; omega⟩, h2⟩)
  · have h1 : #(pre S (r + h * K)) ≤ #(pre {j | r + h * j ∈ S} K ∪ {0}) := by
      refine card_le_card_of_injOn (fun a => a / h) ?_ ?_
      · intro a ha
        obtain ⟨h1, h2⟩ := mem_pre.1 (mem_coe.1 ha)
        have h3 := Nat.mod_add_div a h
        rw [hS a h2] at h3
        refine mem_coe.2 ?_
        change a / h ∈ _
        rcases Nat.eq_zero_or_pos (a / h) with h4 | h4
        · rw [h4]; exact mem_union_right _ (mem_singleton.2 rfl)
        · refine mem_union_left _ (mem_pre.2 ⟨⟨h4, ?_⟩, ?_⟩)
          · exact Nat.le_of_mul_le_mul_left (by omega) hh
          · change r + h * (a / h) ∈ S; rwa [h3]
      · intro a ha b hb hab
        have h1 := hS a (mem_pre.1 (mem_coe.1 ha)).2
        have h2 := hS b (mem_pre.1 (mem_coe.1 hb)).2
        have hab : a / h = b / h := hab
        rw [← Nat.mod_add_div a h, ← Nat.mod_add_div b h, h1, h2, hab]
    exact h1.trans (card_union_le _ _)

theorem density_rescale {A : Set ℕ} (hr : r < h) (hA : HasDensity A α)
    (hAr : ∀ a ∈ A, a % h = r) : HasDensity {j | r + h * j ∈ A} (h * α) := by
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
  have ht : Tendsto (fun K : ℕ => r + h * K) atTop atTop := by
    refine tendsto_atTop_mono (fun K => ?_) tendsto_id
    have := Nat.le_mul_of_pos_left K (show 0 < h by omega)
    change K ≤ r + h * K
    omega
  have h1 : Tendsto (fun K : ℕ => ((r + h * K : ℕ) : ℝ) / K) atTop (𝓝 h) := by
    have h2 := (tendsto_natCast_atTop_atTop.const_div_atTop (r : ℝ)).add_const (h : ℝ)
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    push_cast; field_simp
  have h2 : Tendsto (fun K : ℕ => (cnt A (r + h * K) : ℝ) / K) atTop (𝓝 (h * α)) := by
    have h3 := h1.mul (hA.comp ht)
    refine h3.congr fun K => ?_
    simp only [Function.comp_apply]
    rw [cnt_eq_dens]; ring
  have h3 := h2.sub (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ))
  rw [sub_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 h2 (fun K => ?_) fun K => ?_
  · have h4 : dens {j | r + h * j ∈ A} K = (cnt {j | r + h * j ∈ A} K : ℝ) / K := rfl
    rw [h4, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : (cnt A (r + h * K) : ℝ) ≤ cnt {j | r + h * j ∈ A} K + 1 := by
      exact_mod_cast (cnt_rescale hr hAr K).2
    linarith
  · exact div_le_div_of_nonneg_right (Nat.cast_le.2 (cnt_rescale hr hAr K).1) (Nat.cast_nonneg _)

/-- All classes but one, together with one point of the remaining class. -/
def punctured (h y : ℕ) : Set ℕ := {n | 1 ≤ n ∧ n % h ≠ y} ∪ {y + h}

theorem density_punctured (hy : y < h) : HasDensity (punctured h y) (1 - 1 / h) := by
  refine (density_other hy).of_close (c := 1) fun M => ?_
  have h1 : cnt {n | 1 ≤ n ∧ n % h ≠ y} M ≤ cnt (punctured h y) M :=
    cnt_mono Set.subset_union_left M
  have h2 := cnt_union_le {n | 1 ≤ n ∧ n % h ≠ y} {y + h} M
  have h3 : cnt {y + h} M ≤ 1 := by
    rw [← card_pre]
    exact card_le_one.2 fun a ha b hb =>
      (Set.mem_singleton_iff.1 (mem_pre.1 ha).2).trans (Set.mem_singleton_iff.1 (mem_pre.1 hb).2).symm
  have h4 : cnt (punctured h y) M ≤ cnt {n | 1 ≤ n ∧ n % h ≠ y} M + 1 := by
    unfold punctured; omega
  have h5 : (cnt {n | 1 ≤ n ∧ n % h ≠ y} M : ℝ) ≤ cnt (punctured h y) M := by exact_mod_cast h1
  have h6 : (cnt (punctured h y) M : ℝ) ≤ cnt {n | 1 ≤ n ∧ n % h ≠ y} M + 1 := by exact_mod_cast h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem density_shift {A : Set ℕ} (hA : HasDensity A α) (hA0 : 0 ∉ A) (p : ℕ) :
    HasDensity (A + {p}) α := by
  refine hA.of_close (c := p) fun M => ?_
  have h1 : cnt (A + {p}) M ≤ cnt A M := by
    refine card_le_card_of_injOn (s := pre (A + {p}) M) (t := pre A M) (fun n => n - p) ?_ ?_
    · intro n hn
      obtain ⟨h1, h2⟩ := mem_pre.1 (mem_coe.1 hn)
      obtain ⟨a, ha, q, hq, rfl⟩ := Set.mem_add.1 h2
      obtain rfl := Set.mem_singleton_iff.1 hq
      have h3 : a + q - q = a := Nat.add_sub_cancel _ _
      refine mem_coe.2 ?_
      change a + q - q ∈ _
      rw [h3]
      exact mem_pre.2 ⟨⟨Nat.one_le_iff_ne_zero.2 fun h => hA0 (h ▸ ha), by omega⟩, ha⟩
    · intro n hn m hm hnm
      have key : ∀ n ∈ pre (A + {p}) M, p ≤ n := fun n hn => by
        obtain ⟨a, ha, q, hq, rfl⟩ := Set.mem_add.1 (mem_pre.1 hn).2
        obtain rfl := Set.mem_singleton_iff.1 hq
        omega
      have h1 := key n (mem_coe.1 hn)
      have h2 := key m (mem_coe.1 hm)
      have hnm : n - p = m - p := hnm
      omega
  have h2 : cnt A M ≤ cnt (A + {p}) M + p := by
    refine le_trans ?_ (cnt_add_le _ M p)
    refine card_le_card_of_injOn (s := pre A M) (t := pre (A + {p}) (M + p)) (fun n => n + p) ?_
      fun _ _ _ _ h => Nat.add_right_cancel h
    intro n hn
    obtain ⟨h1, h2⟩ := mem_pre.1 (mem_coe.1 hn)
    exact mem_coe.2 (mem_pre.2 ⟨⟨by change 1 ≤ n + p; omega, by change n + p ≤ _; omega⟩,
      Set.mem_add.2 ⟨n, h2, p, rfl, rfl⟩⟩)
  have h3 : (cnt (A + {p}) M : ℝ) ≤ cnt A M := by exact_mod_cast h1
  have h4 : (cnt A M : ℝ) ≤ cnt (A + {p}) M + p := by exact_mod_cast h2
  exact abs_le.2 ⟨by linarith, by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]⟩

/-- The sum after the repair has the expected density. -/
theorem density_sum_punctured {A : Set ℕ} (hA : HasDensity A α) (hα : 0 < α) (hA0 : 0 ∉ A)
    (hy : y < h) (hAr : ∀ a ∈ A, a % h = r) :
    HasDensity (A + punctured h y) (1 - 1 / h + α) := by
  classical
  have hh : 0 < h := by omega
  have hyh : (y + h) % h = y := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  obtain ⟨a₀, ha₀⟩ : A.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    have h1 : ∀ M, dens ∅ M = 0 := fun M => by simp [dens, cnt]
    exact hα.ne' (tendsto_nhds_unique hA (tendsto_const_nhds.congr fun M => (h1 M).symm))
  have h1 : ∀ a ∈ A, ∀ b, (a + b) % h = (r + y) % h → b % h = y := by
    intro a ha b hb
    have h2 : a + b ≡ a + y [MOD h] := by
      rw [Nat.ModEq, hb, Nat.add_mod a y, hAr a ha, Nat.mod_eq_of_lt hy]
    have h3 := Nat.ModEq.add_left_cancel' a h2
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hy] at h3
  have hD := (density_other (Nat.mod_lt (r + y) hh)).union (density_shift hA hA0 (y + h))
    (Set.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, ha, q, hq, rfl⟩ := Set.mem_add.1 hn'
      obtain rfl := Set.mem_singleton_iff.1 hq
      exact hn.2 (by rw [Nat.add_mod, hAr a ha, hyh]))
  set D := {n | 1 ≤ n ∧ n % h ≠ (r + y) % h} ∪ (A + {y + h})
  refine hD.of_close (c := a₀) fun M => ?_
  have h2 : cnt (A + punctured h y) M ≤ cnt D M := by
    refine cnt_mono ?_ M
    rintro n ⟨a, ha, b, hb | hb, rfl⟩
    · exact .inl ⟨by have := hb.1; change 1 ≤ a + b; omega, fun h3 => hb.2 (h1 a ha b h3)⟩
    · exact .inr (Set.mem_add.2 ⟨a, ha, b, hb, rfl⟩)
  have h3 : cnt D M ≤ cnt (A + punctured h y) M + a₀ := by
    have h4 : pre D M ⊆ pre (A + punctured h y) M ∪ Icc 1 a₀ := by
      intro n hn
      obtain ⟨h5, h6⟩ := mem_pre.1 hn
      rcases le_or_gt n a₀ with h7 | h7
      · exact mem_union_right _ (mem_Icc.2 ⟨h5.1, h7⟩)
      refine mem_union_left _ (mem_pre.2 ⟨h5, ?_⟩)
      rcases h6 with h6 | h6
      · refine Set.mem_add.2 ⟨a₀, ha₀, n - a₀, .inl ⟨by omega, fun h8 => h6.2 ?_⟩, by omega⟩
        have h9 : a₀ + (n - a₀) = n := by omega
        rw [← h9, Nat.add_mod, hAr a₀ ha₀, h8]
      · exact Set.add_subset_add_left Set.subset_union_right h6
    have h5 := (card_le_card h4).trans (card_union_le _ _)
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at h5
  have h4 : (cnt (A + punctured h y) M : ℝ) ≤ cnt D M := by exact_mod_cast h2
  have h5 : (cnt D M : ℝ) ≤ cnt (A + punctured h y) M + a₀ := by exact_mod_cast h3
  exact abs_le.2 ⟨by linarith, by linarith [(Nat.cast_nonneg a₀ : (0 : ℝ) ≤ a₀)]⟩

/-- **The repair in the sparse case.** -/
theorem sparse_repair {A B : Set ℕ} {c : ℝ} {N : ℕ → ℕ} (hα : 0 < α) (hh : 0 < h)
    (hu1 : h * α < 1) (hB0 : 0 ∉ B) (hA : HasDensity A α)
    (hB : HasDensity B β) (hm : MeetsAll B) (H : NearSparse β A B N h)
    (hN : Tendsto N nu atTop) (hc : Tendsto (fun s => dens (A + B) (N s)) nu (𝓝 c)) :
    ∃ r < h, ∃ y < h, (∀ a ∈ A, a % h = r) ∧
      ∀ q, Tendsto (fun s => dens (symmDiff B (punctured h y)) (N s)) nu (𝓝 q) →
        q ≤ 2 * (c - (α + β)) / (1 - h * α) := by
  classical
  obtain ⟨hv, r, hr, y, hy, hAr, hmiss⟩ := H
  refine ⟨r, hr, y, hy, hAr, fun q hq => ?_⟩
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
  have hβ : β = 1 - 1 / h := by field_simp; linarith
  set u := (h : ℝ) * α with hu
  have hu0 : 0 < u := mul_pos hhR hα
  set z := (r + y) % h
  set By := {b | b ∈ B ∧ b % h = y}
  set X := {j | r + h * j ∈ A}
  set Y := {j | y + h * j ∈ By}
  have hX : HasDensity X u := density_rescale hr hA hAr
  have hY : MeetsAll Y := by
    intro q hq t
    obtain ⟨b, hb, hb'⟩ := hm (h * q) (Nat.mul_pos hh hq) (y + h * t)
    have h1 : b % h = y := by
      have := hb'.of_dvd (dvd_mul_right h q)
      rwa [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy] at this
    have h2 : y + h * (b / h) = b := by rw [← h1, Nat.mod_add_div]
    refine ⟨b / h, ⟨by rwa [h2], by rw [h2]; exact h1⟩, ?_⟩
    rw [← h2] at hb'
    exact Nat.ModEq.mul_left_cancel' hh.ne' (Nat.ModEq.add_left_cancel' y hb')
  obtain ⟨b, hb, hbl⟩ := exists_lim_Icc nu (a := 0) (b := 1) (f := fun s => dens By (N s))
    (Eventually.of_forall fun s => ⟨dens_nonneg _ _, dens_le_one _ _⟩)
  have hNR : Tendsto (fun s => (N s : ℝ)) nu atTop := tendsto_natCast_atTop_atTop.comp hN
  -- the discarded elements
  have hqb : q ≤ 2 * b := by
    have hO := (density_other hy).comp hN
    have h1 := (((hO.sub (hB.comp hN)).add hbl).add hbl).add (hNR.const_div_atTop 1)
    have h2 : 1 - 1 / (h : ℝ) - β + b + b + 0 = 2 * b := by rw [hβ]; ring
    rw [h2] at h1
    refine le_of_tendsto_of_tendsto' hq h1 fun s => ?_
    simp only [Function.comp_apply, dens]
    rw [← sub_div, ← add_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    set O := {n | 1 ≤ n ∧ n % h ≠ y}
    have h3 : symmDiff B (punctured h y) ⊆ (By ∪ (O \ (B \ By))) ∪ {y + h} := by
      intro n hn
      rcases Set.mem_symmDiff.1 hn with ⟨h3, h4⟩ | ⟨h3 | h3, h4⟩
      · refine .inl (.inl ⟨h3, ?_⟩)
        by_contra h5
        exact h4 (.inl ⟨Nat.one_le_iff_ne_zero.2 fun h => hB0 (h ▸ h3), h5⟩)
      · exact .inl (.inr ⟨h3, fun h5 => h4 h5.1⟩)
      · exact .inr h3
    have h4 := (cnt_mono h3 (N s)).trans ((cnt_union_le _ _ _).trans
      (Nat.add_le_add_right (cnt_union_le _ _ _) _))
    have h5 : cnt {y + h} (N s) ≤ 1 := by
      rw [← card_pre]
      exact card_le_one.2 fun a ha b hb => (Set.mem_singleton_iff.1 (mem_pre.1 ha).2).trans
        (Set.mem_singleton_iff.1 (mem_pre.1 hb).2).symm
    have h6 := cnt_sdiff (S := B \ By) (T := O) (fun n hn =>
      ⟨Nat.one_le_iff_ne_zero.2 fun h => hB0 (h ▸ hn.1), fun h => hn.2 ⟨hn.1, h⟩⟩) (N s)
    have h7 := cnt_sdiff (S := By) (T := B) (fun n hn => hn.1) (N s)
    have h8 : (cnt (O \ (B \ By)) (N s) : ℝ) + cnt (B \ By) (N s) = cnt O (N s) := by
      exact_mod_cast h6
    have h9 : (cnt (B \ By) (N s) : ℝ) + cnt By (N s) = cnt B (N s) := by exact_mod_cast h7
    have h10 : (cnt (symmDiff B (punctured h y)) (N s) : ℝ)
        ≤ cnt By (N s) + cnt (O \ (B \ By)) (N s) + 1 := by exact_mod_cast h4.trans (by omega)
    linarith
  -- the sumset
  have hsum : (1 - u) * b ≤ c - (α + β) := by
    set K : ℕ → ℕ := fun s => (N s - (r + y)) / h
    have hKt : Tendsto K nu atTop :=
      (Nat.tendsto_div_const_atTop hh.ne').comp ((tendsto_sub_atTop_nat (r + y)).comp hN)
    have hKN : ∀ᶠ s in (nu : Filter ℕ), r + y + h * K s ≤ N s ∧ N s ≤ h * K s + 3 * h := by
      filter_upwards [hN.eventually_ge_atTop (r + y)] with s hs
      have h1 := Nat.div_add_mod (N s - (r + y)) h
      have h2 := Nat.mod_lt (N s - (r + y)) hh
      change r + y + h * ((N s - (r + y)) / h) ≤ N s ∧ N s ≤ h * ((N s - (r + y)) / h) + 3 * h
      omega
    have hKlim : Tendsto (fun s => (K s : ℝ) / N s) nu (𝓝 (1 / h)) := by
      have h1 := (hNR.const_div_atTop 3).const_sub (1 / (h : ℝ))
      rw [sub_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
      · filter_upwards [hKN, hN.eventually_gt_atTop 0] with s h2 h3
        have hNs : (0 : ℝ) < N s := Nat.cast_pos.2 h3
        have h4 : (N s : ℝ) ≤ h * K s + 3 * h := by exact_mod_cast h2.2
        have h5 : (1 : ℝ) / h - 3 / N s = (N s - 3 * h) / h / N s := by field_simp
        rw [h5]
        refine div_le_div_of_nonneg_right ?_ hNs.le
        rw [div_le_iff₀ hhR]; linarith
      · filter_upwards [hKN, hN.eventually_gt_atTop 0] with s h2 h3
        have hNs : (0 : ℝ) < N s := Nat.cast_pos.2 h3
        have h4 : (h : ℝ) * K s ≤ N s := by
          have : h * K s ≤ N s := by omega
          exact_mod_cast this
        rw [div_le_div_iff₀ hNs hhR]; linarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpre := hKt.eventually (prefix_inequality hX hu0 hu1 hY hε)
    have hlow := ((((density_other (Nat.mod_lt (r + y) hh)).comp hN).sub hmiss).add
      (hKlim.mul_const (u - ε))).add ((hbl.sub (hNR.const_div_atTop (3 * h + 1 : ℝ))).const_mul
        (1 - u))
    have hle := le_of_tendsto_of_tendsto hlow hc (by
      filter_upwards [hpre, hKN, hN.eventually_gt_atTop 0, hKt.eventually_gt_atTop 0]
        with s h1 h2 h3 h4
      have hNs : (0 : ℝ) < N s := Nat.cast_pos.2 h3
      have hKs : (0 : ℝ) < K s := Nat.cast_pos.2 h4
      set O := {n | 1 ≤ n ∧ n % h ≠ z}
      have e1 : cnt O (N s) ≤ #((pre (A + B) (N s)).filter fun n => ¬ n % h = z)
          + #((Icc 1 (N s)).filter fun t => t % h ≠ z ∧ t ∉ A + B) := by
        have h5 : pre O (N s) ⊆ (pre (A + B) (N s)).filter (fun n => ¬ n % h = z) ∪
            (Icc 1 (N s)).filter fun t => t % h ≠ z ∧ t ∉ A + B := by
          intro n hn
          obtain ⟨h6, h7⟩ := mem_pre.1 hn
          by_cases h8 : n ∈ A + B
          · exact mem_union_left _ (mem_filter.2 ⟨mem_pre.2 ⟨h6, h8⟩, h7.2⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 h6, h7.2, h8⟩)
        exact (card_le_card h5).trans (card_union_le _ _)
      have e2 : cnt (X + Y) (K s) ≤ #((pre (A + B) (N s)).filter fun n => n % h = z) := by
        refine card_le_card_of_injOn (s := pre (X + Y) (K s)) (fun j => r + y + h * j) ?_
          fun i _ j _ hij => Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel hij)
        intro j hj
        obtain ⟨h6, h7⟩ := mem_pre.1 (mem_coe.1 hj)
        obtain ⟨i, hi, k, hk, rfl⟩ := Set.mem_add.1 h7
        have h8 := Nat.mul_le_mul_left h h6.2
        have h9 := Nat.mul_le_mul_left h h6.1
        refine mem_coe.2 (mem_filter.2 ⟨mem_pre.2 ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩)
        · change 1 ≤ r + y + h * (i + k); omega
        · change r + y + h * (i + k) ≤ N s; omega
        · exact Set.mem_add.2 ⟨r + h * i, hi, y + h * k, hk.1, by ring⟩
        · change (r + y + h * (i + k)) % h = z
          exact Nat.add_mul_mod_self_left _ _ _
      have e3 := card_filter_add_card_filter_not (s := pre (A + B) (N s)) (fun n => n % h = z)
      have e4 : cnt By (N s) ≤ cnt Y (K s) + (3 * h + 1) := by
        have h5 := (cnt_rescale (S := By) hy (fun b hb => hb.2) (K s)).2
        have h6 := cnt_add_le By (y + h * K s) (N s - (y + h * K s))
        rw [Nat.add_sub_cancel' (by omega)] at h6
        have h7 : N s - (y + h * K s) ≤ 3 * h := by omega
        change cnt By (y + h * K s) ≤ cnt Y (K s) + 1 at h5
        omega
      have f1 : (cnt O (N s) : ℝ) ≤ #((pre (A + B) (N s)).filter fun n => ¬ n % h = z)
          + #((Icc 1 (N s)).filter fun t => t % h ≠ z ∧ t ∉ A + B) := by exact_mod_cast e1
      have f2 : (cnt (X + Y) (K s) : ℝ) ≤ #((pre (A + B) (N s)).filter fun n => n % h = z) := by
        exact_mod_cast e2
      have f3 : (#((pre (A + B) (N s)).filter fun n => n % h = z) : ℝ)
          + #((pre (A + B) (N s)).filter fun n => ¬ n % h = z) = cnt (A + B) (N s) := by
        exact_mod_cast e3
      have f4 : (cnt By (N s) : ℝ) ≤ cnt Y (K s) + (3 * h + 1) := by exact_mod_cast e4
      have f5 : (u - ε) * K s + (1 - u) * cnt Y (K s) ≤ cnt (X + Y) (K s) := by
        rw [cnt_eq_dens, cnt_eq_dens (X + Y)]
        have := mul_le_mul_of_nonneg_right h1 hKs.le
        linarith
      have f6 : (1 - u) * (cnt By (N s) - (3 * h + 1)) ≤ (1 - u) * cnt Y (K s) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      simp only [Function.comp_apply, dens]
      rw [← sub_div, ← sub_div, div_mul_eq_mul_div, ← add_div, ← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hNs.le
      linarith)
    have h5 : 1 - 1 / (h : ℝ) - 0 + 1 / h * (u - ε) + (1 - u) * (b - 0)
        = β + α - ε / h + (1 - u) * b := by rw [hβ, hu]; field_simp; ring
    rw [h5] at hle
    have h6 : ε / h ≤ ε := div_le_self hε.le (by exact_mod_cast hh)
    linarith
  rw [le_div_iff₀ (by linarith)]
  have h1 := mul_le_mul_of_nonneg_right hqb (show 0 ≤ 1 - u by linarith)
  linarith

end AckelsbergRichterStability
