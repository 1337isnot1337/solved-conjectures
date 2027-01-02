import Conjectures.AckelsbergRichterStability.Rotation
import Conjectures.AckelsbergRichterStability.Hull
import Conjectures.AckelsbergRichterStability.Rows

/-!
# Missing sums of two sets in rotation templates

Let `A` be contained in a rotation interval of length `U` inside a class, and let `B` be contained
in the union of the other classes and a parallel rotation interval of length `V`.  Every missing
sum inside the template of the sumset lies near one of its ends, and it can be charged to a missing
element of `A`, or to a missing element of `B`.  This gives two lower bounds for the density of the
sumset.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

local notation "𝕋" => UnitAddCircle

/-- Two sets of given densities inside parallel templates of lengths `U` and `V`. -/
structure Templates (α β : ℝ) (A B : Set ℕ) (h r y : ℕ) (θ d e : 𝕋) (U V l : ℝ) : Prop where
  hr : r < h
  hy : y < h
  irr : ¬ IsOfFinAddOrder θ
  densA : HasDensity A α
  densB : HasDensity B β
  subA : A ⊆ rot h r θ d (U / 2)
  subB : B ⊆ cot h y θ e (V / 2)
  lt : U + V < 1
  hl : 0 < l
  lU : 2 * l < U
  lV : 2 * l < V
  lossB : 1 - 1 / h + V / h - β < α
  loss : (U / h - α) + (1 - 1 / h + V / h - β) < l / h

variable {α β : ℝ} {A B : Set ℕ} {h r y : ℕ} {θ d e : 𝕋} {U V l : ℝ}

theorem Templates.gapA (T : Templates α β A B h r y θ d e U V l) :
    HasDensity (rot h r θ d (U / 2) \ A) (U / h - α) := by
  have h1 := density_rot T.irr T.hr d (ρ := U / 2) (by linarith [T.lU, T.hl])
    (by linarith [T.lt, T.lV, T.hl])
  rw [mul_div_cancel₀ _ two_ne_zero] at h1
  exact h1.sdiff T.densA T.subA

theorem Templates.gapB (T : Templates α β A B h r y θ d e U V l) :
    HasDensity (cot h y θ e (V / 2) \ B) (1 - 1 / h + V / h - β) := by
  have h1 := density_cot T.irr T.hy e (ρ := V / 2) (by linarith [T.lV, T.hl])
    (by linarith [T.lt, T.lU, T.hl])
  rw [mul_div_cancel₀ _ two_ne_zero] at h1
  exact h1.sdiff T.densB T.subB

theorem tendsto_one_div_nat : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.const_div_atTop 1

/-- Every large integer in the other classes is a sum. -/
theorem Templates.other (T : Templates α β A B h r y θ d e U V l) :
    ∀ᶠ n in atTop, n % h ≠ (r + y) % h → n ∈ A + B := by
  classical
  have h1 := (Tendsto.sub T.densA T.gapB).sub tendsto_one_div_nat
  rw [sub_zero] at h1
  filter_upwards [h1.eventually_const_lt (sub_pos.2 T.lossB), eventually_gt_atTop 0]
    with n h2 hn hne
  by_contra hmem
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h3 : cnt A n ≤ cnt (cot h y θ e (V / 2) \ B) n + 1 := by
    have h4 : #(pre A n) ≤ #(pre (cot h y θ e (V / 2) \ B) n ∪ {0}) := by
      refine card_le_card_of_injOn (fun a => n - a) ?_ ?_
      · intro a ha
        obtain ⟨h5, h6⟩ := mem_pre.1 (mem_coe.1 ha)
        refine mem_coe.2 ?_
        change n - a ∈ _
        rcases h5.2.eq_or_lt with h7 | h7
        · rw [h7, Nat.sub_self]; exact mem_union_right _ (mem_singleton.2 rfl)
        · refine mem_union_left _ (mem_pre.2 ⟨by omega, ⟨by omega, fun h8 => ?_⟩,
            fun h8 => hmem (Set.mem_add.2 ⟨a, h6, _, h8, by omega⟩)⟩)
          refine (hne ?_).elim
          have h9 : n = a + (n - a) := by omega
          rw [h9, Nat.add_mod, (T.subA h6).2.1, h8]
      · intro a ha b hb hab
        have h5 := (mem_pre.1 (mem_coe.1 ha)).1
        have h6 := (mem_pre.1 (mem_coe.1 hb)).1
        have hab : n - a = n - b := hab
        omega
    exact h4.trans (card_union_le _ _)
  have h4 : (cnt A n : ℝ) ≤ cnt (cot h y θ e (V / 2) \ B) n + 1 := by exact_mod_cast h3
  rw [dens, dens, ← sub_div, ← sub_div, lt_div_iff₀ hn'] at h2
  linarith

/-- Every large integer in the template of the sumset away from its ends is a sum. -/
theorem Templates.middle (T : Templates α β A B h r y θ d e U V l) :
    ∀ᶠ n : ℕ in atTop, n % h = (r + y) % h → ‖n • θ - (d + e)‖ ≤ (U + V) / 2 - l → n ∈ A + B := by
  classical
  by_contra hcon
  obtain ⟨N, hN, hfail⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at hfail
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 (by have := T.hr; omega)
  have hNt : Tendsto N nu atTop := hN.tendsto_atTop.mono_left nu_le
  have hl := T.hl
  choose c hc using fun s => exists_middle (ψ := N s • θ) (l := l) (by linarith [T.lU])
    (by linarith [T.lV]) (hfail s).2.1
  obtain ⟨c₀, hc₀⟩ := exists_lim nu c
  set g := (U / h - α) + (1 - 1 / h + V / h - β)
  have hg : g * h < l := by have := T.loss; rwa [lt_div_iff₀ hhR] at this
  have hg0 : 0 ≤ g * h := by
    have h1 : 0 ≤ U / h - α := ge_of_tendsto' T.gapA fun M => dens_nonneg _ _
    have h2 : 0 ≤ 1 - 1 / h + V / h - β := ge_of_tendsto' T.gapB fun M => dens_nonneg _ _
    exact mul_nonneg (add_nonneg h1 h2) hhR.le
  set ρ := (g * h + l) / 4
  have hρ : 2 * ρ / h ≤ g + 0 := by
    have h1 := (density_rot T.irr T.hr c₀ (ρ := ρ) (by positivity)
      (by simp only [ρ]; linarith [T.lU, T.lV, T.lt])).comp hNt
    have h2 := ((Tendsto.add T.gapA T.gapB).add tendsto_one_div_nat).comp hNt
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [Metric.tendsto_nhds.1 hc₀ (l / 2 - ρ) (by simp only [ρ]; linarith),
      hNt.eventually_gt_atTop 0] with s h3 h4
    have hn' : (0 : ℝ) < N s := Nat.cast_pos.2 h4
    have h5 : cnt (rot h r θ c₀ ρ) (N s) ≤ cnt (rot h r θ d (U / 2) \ A) (N s)
        + cnt (cot h y θ e (V / 2) \ B) (N s) + 1 := by
      have h6 : pre (rot h r θ c₀ ρ) (N s) ⊆ (pre (rot h r θ d (U / 2) \ A) (N s) ∪
          (pre (cot h y θ e (V / 2) \ B) (N s)).image fun t => N s - t) ∪ {N s} := by
        intro t ht
        obtain ⟨b1, b2, b3, b4⟩ := mem_pre.1 ht
        rcases b1.2.eq_or_lt with b5 | b5
        · exact mem_union_right _ (mem_singleton.2 b5)
        refine mem_union_left _ ?_
        have b6 : ‖t • θ - c s‖ < l / 2 := by
          rw [dist_comm, dist_eq_norm] at h3
          rw [← sub_add_sub_cancel _ c₀]
          exact (norm_add_le _ _).trans_lt (by linarith)
        obtain ⟨b7, b8⟩ := hc s _ b6
        have b9 : N s • θ - t • θ = (N s - t) • θ := by
          rw [sub_eq_iff_eq_add, ← add_nsmul, Nat.sub_add_cancel b1.2]
        rw [b9] at b8
        by_cases b10 : t ∈ A
        · refine mem_union_right _ (mem_image.2 ⟨N s - t, mem_pre.2 ⟨by omega,
            ⟨by omega, fun _ => b8⟩, fun b11 => (hfail s).2.2 (Set.mem_add.2 ⟨t, b10, _, b11,
              by omega⟩)⟩, by omega⟩)
        · exact mem_union_left _ (mem_pre.2 ⟨b1, ⟨b2, b3, b7⟩, b10⟩)
      refine (card_le_card h6).trans ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
    have h7 : (cnt (rot h r θ c₀ ρ) (N s) : ℝ) ≤ cnt (rot h r θ d (U / 2) \ A) (N s)
        + cnt (cot h y θ e (V / 2) \ B) (N s) + 1 := by exact_mod_cast h5
    simp only [Function.comp_apply, dens]
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right h7 hn'.le
  rw [add_zero, div_le_iff₀ hhR] at hρ
  simp only [ρ] at hρ
  linarith

/-- Missing sums near the two ends are charged to different missing elements of `S`. -/
theorem strip_charge {S E : Set ℕ} {h s w c₀ c₁ : ℕ} {θ d e : 𝕋} {U V l ρ t₀ t₁ : ℝ}
    (hs : s < h) (hV0 : 0 < V) (hUV : U + V < 1) (hlU : 2 * l < U) (hl : 0 < l) (ht₀ : 0 ≤ t₀)
    (ht₀' : t₀ ≤ ρ) (ht₁ : 0 ≤ t₁) (ht₁' : t₁ ≤ ρ) (hc₀ : c₀ % h = w) (hc₁ : c₁ % h = w)
    (hp₀ : c₀ • θ = e + ((-(V / 2) + t₀ : ℝ) : 𝕋)) (hp₁ : c₁ • θ = e + ((V / 2 - t₁ : ℝ) : 𝕋))
    (hE : ∀ n ∈ E, n % h = (s + w) % h ∧ ‖n • θ - (d + e)‖ ≤ (U + V) / 2 - ρ ∧
      (U + V) / 2 - l ≤ ‖n • θ - (d + e)‖ ∧ (c₀ < n → n - c₀ ∉ S) ∧ (c₁ < n → n - c₁ ∉ S)) (M : ℕ) :
    cnt E M ≤ cnt (rot h s θ d (U / 2) \ S) M + (c₀ + c₁) := by
  classical
  choose τ hτ1 hτ2 _ using fun n : ℕ => exists_lift (n • θ - (d + e))
  have hclass : ∀ n c, c < n → c % h = w → n % h = (s + w) % h → (n - c) % h = s := by
    intro n c h1 h2 h3
    have h4 : n - c + c ≡ s + c [MOD h] := by
      rw [Nat.sub_add_cancel h1.le, Nat.ModEq, h3, Nat.add_mod s c, h2, Nat.add_mod s w,
        ← h2, Nat.mod_mod]
    have h5 := Nat.ModEq.add_right_cancel' c h4
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hs] at h5
  have hsubθ : ∀ n c : ℕ, c < n → (n - c) • θ = n • θ - c • θ := fun n c h1 => by
    rw [eq_sub_iff_add_eq, ← add_nsmul, Nat.sub_add_cancel h1.le]
  have hneg : ∀ n ∈ E, c₀ < n → τ n < 0 → ∃ σ : ℝ, (n - c₀) • θ - d = (σ : 𝕋) ∧
      -(U / 2) ≤ σ ∧ σ ≤ -(U / 2) + l := by
    intro n hn h1 h2
    obtain ⟨-, h3, h4, -⟩ := hE n hn
    rw [← hτ2, abs_of_neg h2] at h3 h4
    refine ⟨τ n + V / 2 - t₀, ?_, by linarith, by linarith⟩
    rw [hsubθ n c₀ h1, hp₀, show τ n + V / 2 - t₀ = τ n - (-(V / 2) + t₀) by ring,
      AddCircle.coe_sub, hτ1]
    abel
  have hnonneg : ∀ n ∈ E, c₁ < n → 0 ≤ τ n → ∃ σ : ℝ, (n - c₁) • θ - d = (σ : 𝕋) ∧
      U / 2 - l ≤ σ ∧ σ ≤ U / 2 := by
    intro n hn h1 h2
    obtain ⟨-, h3, h4, -⟩ := hE n hn
    rw [← hτ2, abs_of_nonneg h2] at h3 h4
    refine ⟨τ n - V / 2 + t₁, ?_, by linarith, by linarith⟩
    have h5 : ((τ n - V / 2 + t₁ : ℝ) : 𝕋) = (τ n : 𝕋) - ((V / 2 - t₁ : ℝ) : 𝕋) := by
      rw [show τ n - V / 2 + t₁ = τ n - (V / 2 - t₁) by ring]
      exact AddCircle.coe_sub _ _ _
    rw [hsubθ n c₁ h1, hp₁, h5, hτ1]
    abel
  have hcross : ∀ σ σ' : ℝ, -(U / 2) ≤ σ → σ ≤ -(U / 2) + l → U / 2 - l ≤ σ' → σ' ≤ U / 2 →
      (σ : 𝕋) ≠ (σ' : 𝕋) := by
    intro σ σ' h1 h2 h3 h4 h5
    have h6 : ((σ' - σ : ℝ) : 𝕋) = 0 := by rw [AddCircle.coe_sub, h5, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h6
    have hk' : (k : ℝ) = σ' - σ := by simpa using hk
    have h7 : (0 : ℝ) < k := by rw [hk']; linarith
    have h8 : (k : ℝ) < 1 := by rw [hk']; linarith
    have h9 : 0 < k := by exact_mod_cast h7
    have h10 : k < 1 := by exact_mod_cast h8
    omega
  have h1 : #(pre E M) ≤ #((Icc 1 (c₀ + c₁)) ∪ (pre E M).filter fun n => c₀ + c₁ < n) := by
    refine card_le_card fun n hn => ?_
    have h4 := (mem_pre.1 hn).1
    rcases le_or_gt n (c₀ + c₁) with h5 | h5
    · exact mem_union_left _ (mem_Icc.2 ⟨h4.1, h5⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hn, h5⟩)
  have h2 : #((pre E M).filter fun n => c₀ + c₁ < n)
      ≤ #(pre (rot h s θ d (U / 2) \ S) M) := by
    refine card_le_card_of_injOn (fun n => if τ n < 0 then n - c₀ else n - c₁) ?_ ?_
    · intro n hn
      obtain ⟨b0, b3⟩ := mem_filter.1 (mem_coe.1 hn)
      obtain ⟨b1, b2⟩ := mem_pre.1 b0
      obtain ⟨b4, -, -, b5, b6⟩ := hE n b2
      refine mem_coe.2 ?_
      change (if τ n < 0 then n - c₀ else n - c₁) ∈ _
      split_ifs with b7
      · obtain ⟨σ, b8, b9, b10⟩ := hneg n b2 (by omega) b7
        refine mem_pre.2 ⟨by omega, ⟨by omega, hclass n c₀ (by omega) hc₀ b4, ?_⟩,
          b5 (by omega)⟩
        rw [b8]; exact (norm_coe_le _).trans (abs_le.2 ⟨b9, by linarith⟩)
      · obtain ⟨σ, b8, b9, b10⟩ := hnonneg n b2 (by omega) (not_lt.1 b7)
        refine mem_pre.2 ⟨by omega, ⟨by omega, hclass n c₁ (by omega) hc₁ b4, ?_⟩,
          b6 (by omega)⟩
        rw [b8]; exact (norm_coe_le _).trans (abs_le.2 ⟨by linarith, b10⟩)
    · intro n hn m hm hnm
      obtain ⟨b0, b3⟩ := mem_filter.1 (mem_coe.1 hn)
      obtain ⟨c1, c3⟩ := mem_filter.1 (mem_coe.1 hm)
      obtain ⟨-, b2⟩ := mem_pre.1 b0
      obtain ⟨-, c2⟩ := mem_pre.1 c1
      have hnm : (if τ n < 0 then n - c₀ else n - c₁) = if τ m < 0 then m - c₀ else m - c₁ := hnm
      split_ifs at hnm with b7 c7 c7
      · omega
      · obtain ⟨σ, b8, b9, b10⟩ := hneg n b2 (by omega) b7
        obtain ⟨σ', c8, c9, c10⟩ := hnonneg m c2 (by omega) (not_lt.1 c7)
        exact (hcross σ σ' b9 b10 c9 c10 (by rw [← b8, ← c8, hnm])).elim
      · obtain ⟨σ, b8, b9, b10⟩ := hnonneg n b2 (by omega) (not_lt.1 b7)
        obtain ⟨σ', c8, c9, c10⟩ := hneg m c2 (by omega) c7
        exact (hcross σ' σ c9 c10 b9 b10 (by rw [← b8, ← c8, hnm])).elim
      · omega
  refine h1.trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Icc, Nat.add_sub_cancel, add_comm]
  exact Nat.add_le_add_right h2 _

/-- The lower bound obtained from a charging of the missing sums to a set of density `g`. -/
theorem Templates.lower (T : Templates α β A B h r y θ d e U V l) {X : Set ℕ} {g : ℝ}
    (hX : HasDensity X g) (hch : ∀ ρ > 0, ∃ c : ℕ, ∀ E : Set ℕ, (∀ n ∈ E, n % h = (r + y) % h ∧
      ‖n • θ - (d + e)‖ ≤ (U + V) / 2 - ρ ∧ (U + V) / 2 - l ≤ ‖n • θ - (d + e)‖ ∧ n ∉ A + B) →
      ∀ M, cnt E M ≤ cnt X M + c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, 1 - 1 / h + (U + V) / h - g - ε ≤ dens (A + B) M := by
  classical
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 (by have := T.hr; omega)
  have hl := T.hl
  have hlU := T.lU
  have hlV := T.lV
  have hlt := T.lt
  set ρ := min (ε * h / 4) l
  have hρ : 0 < ρ := lt_min (by positivity) hl
  have hρ1 : ρ ≤ ε * h / 4 := min_le_left _ _
  have hρ2 : ρ ≤ l := min_le_right _ _
  obtain ⟨c, hc⟩ := hch ρ hρ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (T.other.and T.middle)
  set Z := cot h ((r + y) % h) θ (d + e) ((U + V) / 2 - ρ)
  have hZ : HasDensity Z (1 - 1 / h + 2 * ((U + V) / 2 - ρ) / h) :=
    density_cot T.irr (Nat.mod_lt _ (by have := T.hr; omega)) _ (by linarith) (by linarith)
  set E := {n | (n % h = (r + y) % h ∧ ‖n • θ - (d + e)‖ ≤ (U + V) / 2 - ρ ∧
    (U + V) / 2 - l ≤ ‖n • θ - (d + e)‖ ∧ n ∉ A + B)}
  have hE := hc E fun n hn => hn
  have hcov : ∀ M, cnt Z M ≤ cnt (A + B) M + (cnt X M + c) + n₀ := by
    intro M
    have h1 : pre Z M ⊆ (pre (A + B) M ∪ pre E M) ∪ Icc 1 n₀ := by
      intro n hn
      obtain ⟨h2, h3⟩ := mem_pre.1 hn
      rcases le_or_gt n n₀ with h4 | h4
      · exact mem_union_right _ (mem_Icc.2 ⟨h2.1, h4⟩)
      refine mem_union_left _ ?_
      by_cases h5 : n ∈ A + B
      · exact mem_union_left _ (mem_pre.2 ⟨h2, h5⟩)
      obtain ⟨h6, h7⟩ := hn₀ n h4.le
      have h8 : n % h = (r + y) % h := by
        by_contra h8; exact h5 (h6 h8)
      refine mem_union_right _ (mem_pre.2 ⟨h2, h8, h3.2 h8, ?_, h5⟩)
      by_contra h9
      exact h5 (h7 h8 (not_le.1 h9).le)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
    exact h2.trans (Nat.add_le_add_right (Nat.add_le_add_left (hE M) _) _)
  have hlim := (Tendsto.sub hZ hX).sub (tendsto_natCast_atTop_atTop.const_div_atTop ((c + n₀ : ℕ) : ℝ))
  rw [sub_zero] at hlim
  have htar : 1 - 1 / h + (U + V) / h - g - ε < 1 - 1 / h + 2 * ((U + V) / 2 - ρ) / h - g := by
    have h1 : 2 * ((U + V) / 2 - ρ) / h = (U + V) / h - 2 * ρ / h := by field_simp
    have h2 : 2 * ρ / h ≤ ε / 2 := by rw [div_le_iff₀ hhR]; linarith
    rw [h1]; linarith
  filter_upwards [hlim.eventually_const_lt htar, eventually_gt_atTop 0] with M h1 h2
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 h2
  refine h1.le.trans ?_
  rw [dens, dens, dens, ← sub_div, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ hM.le
  have h3 : (cnt Z M : ℝ) ≤ cnt (A + B) M + (cnt X M + c) + n₀ := by exact_mod_cast hcov M
  push_cast
  linarith

/-- The set of phases of the elements of `S` in the class `s`. -/
def phases (S : Set ℕ) (h s : ℕ) (θ : 𝕋) : Set 𝕋 := {φ | ∃ n ∈ S, n % h = s ∧ n • θ = φ}

/-- The lower bound from the missing elements of the first set. -/
theorem Templates.lower_first (T : Templates α β A B h r y θ d e U V l)
    (H : IsHull (phases B h y θ) e V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, α + (1 - 1 / h + V / h) - ε ≤ dens (A + B) M := by
  refine (T.lower T.gapA (fun ρ hρ => ?_) hε).mono fun M hM => le_trans (le_of_eq ?_) hM
  · obtain ⟨-, ⟨b₀, hb₀, hy₀, rfl⟩, t₀, h1, h2, h3⟩ := H.left ρ hρ
    obtain ⟨-, ⟨b₁, hb₁, hy₁, rfl⟩, t₁, h4, h5, h6⟩ := H.right ρ hρ
    refine ⟨b₀ + b₁, fun E hE M => strip_charge T.hr (by linarith [T.lV, T.hl]) T.lt T.lU T.hl
      h1 h2 h4 h5 hy₀ hy₁ h3 h6 (fun n hn => ?_) M⟩
    obtain ⟨e1, e2, e3, e4⟩ := hE n hn
    exact ⟨e1, e2, e3, fun h7 h8 => e4 (Set.mem_add.2 ⟨_, h8, _, hb₀, by omega⟩),
      fun h7 h8 => e4 (Set.mem_add.2 ⟨_, h8, _, hb₁, by omega⟩)⟩
  · rw [add_div]; ring

/-- The lower bound from the missing elements of the second set. -/
theorem Templates.lower_second (T : Templates α β A B h r y θ d e U V l)
    (H : IsHull (phases A h r θ) d U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, β + U / h - ε ≤ dens (A + B) M := by
  refine (T.lower T.gapB (fun ρ hρ => ?_) hε).mono fun M hM => le_trans (le_of_eq ?_) hM
  · obtain ⟨-, ⟨b₀, hb₀, hy₀, rfl⟩, t₀, h1, h2, h3⟩ := H.left ρ hρ
    obtain ⟨-, ⟨b₁, hb₁, hy₁, rfl⟩, t₁, h4, h5, h6⟩ := H.right ρ hρ
    refine ⟨b₀ + b₁, fun E hE M => (strip_charge (S := B) (d := e) (e := d) (U := V) (V := U)
      (l := l) T.hy (by linarith [T.lU, T.hl]) (by linarith [T.lt]) T.lV T.hl
      h1 h2 h4 h5 hy₀ hy₁ h3 h6 (fun n hn => ?_) M).trans ?_⟩
    · obtain ⟨e1, e2, e3, e4⟩ := hE n hn
      rw [add_comm d e, add_comm U V] at e2 e3
      rw [add_comm r y] at e1
      exact ⟨e1, e2, e3, fun h7 h8 => e4 (Set.mem_add.2 ⟨_, hb₀, _, h8, by omega⟩),
        fun h7 h8 => e4 (Set.mem_add.2 ⟨_, hb₁, _, h8, by omega⟩)⟩
    · refine Nat.add_le_add_right (cnt_mono ?_ M) _
      exact fun n hn => ⟨⟨hn.1.1, fun _ => hn.1.2.2⟩, hn.2⟩
  · rw [add_div]; ring

end AckelsbergRichterStability
