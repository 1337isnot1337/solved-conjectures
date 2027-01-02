import Conjectures.AckelsbergRichterStability.Removal
import Conjectures.AckelsbergRichterStability.ShiftChoice
import Conjectures.AckelsbergRichterStability.Parseval
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# The local cyclic comparison

`comparison` is the theorem of `COMPARISON.md` in a finite form. For two sets of integers there is
one length `H` such that for all but `ε N` starts `n` in `[1, N]` the sum of the window of either
set at `n` with an arbitrary subset `P` of `[1, H]` is modelled by a sumset in a cyclic group of
order `Q`, up to `ε H` changes.  Here `Q` is a multiple of any integer `D` prescribed in advance and
`H ≤ Q ≤ (1 + ε) H`.
-/

namespace AckelsbergRichterStability

open Finset
open scoped Pointwise

/-- The window `(S - n) ∩ [0, Q)`. -/
noncomputable def window (S : Set ℕ) (n Q : ℕ) : Finset ℕ :=
  open Classical in (range Q).filter fun t => n + t ∈ S

theorem mem_window {S : Set ℕ} {n Q t : ℕ} : t ∈ window S n Q ↔ t < Q ∧ n + t ∈ S := by
  simp [window]

/-- The residues in `[0, Q)` of the sums of `X` and `Y`. -/
def cyc (Q : ℕ) (X Y : Finset ℕ) : Finset ℕ := (X ×ˢ Y).image fun p => (p.1 + p.2) % Q

theorem mem_cyc {Q z : ℕ} {X Y : Finset ℕ} :
    z ∈ cyc Q X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, (x + y) % Q = z := by
  simp only [cyc, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨x, y, h, e⟩ => ⟨x, h.1, y, h.2, e⟩, fun ⟨x, hx, y, hy, e⟩ => ⟨x, y, ⟨hx, hy⟩, e⟩⟩

/-- The cyclic model at the start `n`: after few deletions the cyclic sum lies, up to few errors,
in the local sumset. All elements of `P` up to `w` are retained. -/
def CyclicModel (S : Set ℕ) (P : Finset ℕ) (n H Q w : ℕ) (ε : ℝ) : Prop :=
  ∃ X ⊆ window S n Q, ∃ Y ⊆ P, (∀ b ∈ P, b ≤ w → b ∈ Y) ∧
    (#(window S n Q \ X) : ℝ) ≤ ε * H ∧ (#(P \ Y) : ℝ) ≤ ε * H ∧
    (#(cyc Q X Y \ window (S + (P : Set ℕ)) n Q) : ℝ) ≤ ε * H

/-- The number of cyclic representations with a value outside the actual local sumset. -/
theorem card_bad_triples {S : Set ℕ} {P : Finset ℕ} {n H Q : ℕ} {η : ℝ} (hH : 0 < H)
    (hn : H ≤ n) (hHQ : H ≤ Q) (hQ : Q ≤ 2 * H) (hP : P ⊆ Icc 1 H) (hη : 0 ≤ η)
    (hF : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ u ∈ range H, (S.indicator (1 : ℕ → ℂ) (n - H + u + Q)
      - S.indicator (1 : ℕ → ℂ) (n - H + u)) * z ^ u‖ ≤ η * H) :
    (#((window S n Q ×ˢ P).filter fun p =>
      (p.1 + p.2) % Q ∈ range Q \ window (S + (P : Set ℕ)) n Q) : ℝ) ≤ 2 * η * H ^ 2 := by
  classical
  set Z := range Q \ window (S + (P : Set ℕ)) n Q
  set g : ℕ → ℂ := fun u => S.indicator (1 : ℕ → ℂ) (n - H + u + Q)
      - S.indicator (1 : ℕ → ℂ) (n - H + u)
  have hQ0 : 0 < Q := hH.trans_le hHQ
  have hcount : ((#((window S n Q ×ˢ P).filter fun p => (p.1 + p.2) % Q ∈ Z) : ℕ) : ℂ)
      = ∑ z ∈ Z, conv g H P (z + H) := by
    have h1 : #((window S n Q ×ˢ P).filter fun p => (p.1 + p.2) % Q ∈ Z)
        = ∑ z ∈ Z, ∑ b ∈ P, if n + (if b ≤ z then z - b else z + Q - b) ∈ S then 1 else 0 := by
      simp_rw [← card_filter]
      rw [← card_sigma]
      refine card_nbij' (fun p => ⟨(p.1 + p.2) % Q, p.2⟩)
        (fun q => (if q.2 ≤ q.1 then q.1 - q.2 else q.1 + Q - q.2, q.2)) ?_ ?_ ?_ ?_
      · rintro ⟨x, b⟩ h
        simp only [coe_filter, mem_product, mem_window, Set.mem_ofPred_eq] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        have hb := mem_Icc.1 (hP h3)
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter]
        refine ⟨h4, h3, ?_⟩
        have : (if b ≤ (x + b) % Q then (x + b) % Q - b else (x + b) % Q + Q - b) = x := by
          rcases lt_or_ge (x + b) Q with h | h
          · rw [Nat.mod_eq_of_lt h, ite_eq_left (by omega)]; omega
          · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
            omega
        rwa [this]
      · rintro ⟨z, b⟩ h
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter] at h
        obtain ⟨h1, h2, h3⟩ := h
        have hb := mem_Icc.1 (hP h2)
        have hz := mem_range.1 (mem_sdiff.1 h1).1
        simp only [coe_filter, mem_product, mem_window, Set.mem_ofPred_eq]
        refine ⟨⟨⟨by split_ifs <;> omega, h3⟩, h2⟩, ?_⟩
        have : ((if b ≤ z then z - b else z + Q - b) + b) % Q = z := by
          split_ifs with h
          · rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hz]
          · rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hz]
        rwa [this]
      · rintro ⟨x, b⟩ h
        simp only [coe_filter, mem_product, mem_window, Set.mem_ofPred_eq] at h
        have hb := mem_Icc.1 (hP h.1.2)
        have := h.1.1.1
        simp only [Prod.mk.injEq, and_true]
        rcases lt_or_ge (x + b) Q with h | h
        · rw [Nat.mod_eq_of_lt h, ite_eq_left (by omega)]; omega
        · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
          omega
      · rintro ⟨z, b⟩ h
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter] at h
        have hb := mem_Icc.1 (hP h.2.1)
        have hz := mem_range.1 (mem_sdiff.1 h.1).1
        simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
        split_ifs with h
        · rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hz]
        · rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hz]
    rw [h1]
    push_cast
    refine sum_congr rfl fun z hz => sum_congr rfl fun b hb => ?_
    have hb' := mem_Icc.1 (hP hb)
    have hz' := mem_range.1 (mem_sdiff.1 hz).1
    have hno : n + z - b ∉ S := by
      intro h
      refine (mem_sdiff.1 hz).2 (mem_window.2 ⟨hz', ?_⟩)
      exact Set.mem_add.2 ⟨_, h, b, hb, by omega⟩
    by_cases hbz : b ≤ z
    · rw [ite_eq_left hbz, show n + (z - b) = n + z - b by omega, ite_eq_right hno, eq_comm]
      refine sum_eq_zero fun u hu => ?_
      have := mem_range.1 hu
      rw [ite_eq_right (by omega)]
    · have h3 : z + H - b ∈ range H := mem_range.2 (by omega)
      have h4 : ∀ u ∈ range H, u ≠ z + H - b → (if u + b = z + H then g u else 0) = 0 := by
        intro u _ hu
        rw [ite_eq_right_iff]
        intro h5
        exact (hu (by omega)).elim
      have h5 : z + H - b + b = z + H := by omega
      rw [ite_eq_right hbz, sum_eq_single_of_mem _ h3 h4, ite_eq_left h5]
      simp only [g]
      rw [show n - H + (z + H - b) + Q = n + (z + Q - b) by omega,
        show n - H + (z + H - b) = n + z - b by omega, Set.indicator_of_notMem hno]
      split_ifs with h2
      · rw [Set.indicator_of_mem h2]; simp
      · rw [Set.indicator_of_notMem h2]; simp
  set t := #((window S n Q ×ˢ P).filter fun p => (p.1 + p.2) % Q ∈ Z)
  have h2 : (t : ℝ) ≤ ∑ z ∈ Z, ‖conv g H P (z + H)‖ := by
    have : ‖((t : ℕ) : ℂ)‖ ≤ ∑ z ∈ Z, ‖conv g H P (z + H)‖ := by
      rw [hcount]; exact norm_sum_le _ _
    simpa using this
  have h3 : ∑ z ∈ Z, ‖conv g H P (z + H)‖ ^ 2 ≤ (η * H) ^ 2 * #P := by
    refine le_trans ?_ (sum_sq_conv_le (M := Q + H) hH (by omega)
      (fun b hb => by have := (mem_Icc.1 (hP hb)).2; omega) hF)
    have h4 : ∑ z ∈ Z, ‖conv g H P (z + H)‖ ^ 2
        = ∑ k ∈ Z.image (· + H), ‖conv g H P k‖ ^ 2 := by
      rw [sum_image fun _ _ _ _ h => Nat.add_right_cancel h]
    rw [h4]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro k hk
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hk
    have := mem_range.1 (mem_sdiff.1 hz).1
    exact mem_range.2 (by omega)
  have h4 := sq_sum_le_card_mul_sum_sq (s := Z) (f := fun z => ‖conv g H P (z + H)‖)
  have hZ : (#Z : ℝ) ≤ 2 * H := by
    have : #Z ≤ Q := (card_le_card sdiff_subset).trans (card_range Q).le
    exact_mod_cast this.trans hQ
  have hPc : (#P : ℝ) ≤ H := by
    have := card_le_card hP
    rw [Nat.card_Icc] at this
    exact_mod_cast this
  have h5 : (t : ℝ) ^ 2 ≤ (2 * η * H ^ 2) ^ 2 := by
    calc (t : ℝ) ^ 2 ≤ (∑ z ∈ Z, ‖conv g H P (z + H)‖) ^ 2 := by gcongr
      _ ≤ #Z * ∑ z ∈ Z, ‖conv g H P (z + H)‖ ^ 2 := h4
      _ ≤ 2 * H * ((η * H) ^ 2 * #P) := by gcongr
      _ ≤ 2 * H * ((η * H) ^ 2 * H) := by gcongr
      _ = 2 * (η ^ 2 * H ^ 4) := by ring
      _ ≤ 4 * (η ^ 2 * H ^ 4) := by
          have : 0 ≤ η ^ 2 * (H : ℝ) ^ 4 := by positivity
          linarith
      _ = (2 * η * H ^ 2) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h5

theorem cast_inj_range {Q : ℕ} [NeZero Q] {x y : ℕ} (hx : x < Q) (hy : y < Q)
    (h : (x : ZMod Q) = y) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  exact Nat.ModEq.eq_of_lt_of_lt h hx hy

theorem cast_inj_Icc {Q : ℕ} [NeZero Q] {x y : ℕ} (hx : 1 ≤ x ∧ x ≤ Q) (hy : 1 ≤ y ∧ y ≤ Q)
    (h : (x : ZMod Q) = y) : x = y := by
  have h1 : ((x - 1 : ℕ) : ZMod Q) = (y - 1 : ℕ) := by
    rw [Nat.cast_sub hx.1, Nat.cast_sub hy.1, h]
  have := cast_inj_range (Q := Q) (by omega) (by omega) h1
  omega

/-- The passage from the Fourier estimate to the cyclic model. -/
theorem cyclicModel_of_fourier {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ w : ℕ, ∃ H₀ : ℕ,
    ∀ (S : Set ℕ) (P : Finset ℕ) (n H Q : ℕ), 0 < H → H₀ ≤ H → H ≤ n → H ≤ Q →
      (Q : ℝ) ≤ (1 + η) * H → P ⊆ Icc 1 H →
      (∀ z : ℂ, ‖z‖ = 1 → ‖∑ u ∈ range H, (S.indicator (1 : ℕ → ℂ) (n - H + u + Q)
        - S.indicator (1 : ℕ → ℂ) (n - H + u)) * z ^ u‖ ≤ η * H) →
      CyclicModel S P n H Q w ε := by
  classical
  obtain ⟨δ, hδ, hrem⟩ := arith_removal (ε / 4) (by positivity)
  refine ⟨min 1 (δ / 2), by positivity, min_le_left _ _, fun w => ⟨⌈2 * w / ε⌉₊, ?_⟩⟩
  intro S P n H Q hH hHw hn hHQ hQ hP hF
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hη1 : min 1 (δ / 2) ≤ 1 := min_le_left _ _
  have hη2 : min 1 (δ / 2) ≤ δ / 2 := min_le_right _ _
  have hη0 : 0 ≤ min 1 (δ / 2) := by positivity
  have hQ2 : Q ≤ 2 * H := by
    have : (Q : ℝ) ≤ 2 * H := hQ.trans (by nlinarith)
    exact_mod_cast this
  have hQ0 : 0 < Q := hH.trans_le hHQ
  have : NeZero Q := ⟨hQ0.ne'⟩
  have hQ2' : (Q : ℝ) ≤ 2 * H := by exact_mod_cast hQ2
  have hHQ' : (H : ℝ) ≤ Q := by exact_mod_cast hHQ
  have hw : (w : ℝ) ≤ ε / 2 * H := by
    have h1 : 2 * w / ε ≤ (⌈2 * w / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 * w / ε⌉₊ : ℕ) : ℝ) ≤ H := by exact_mod_cast hHw
    have h3 := h1.trans h2
    rw [div_le_iff₀ hε] at h3
    linarith
  set X₀ := window S n Q
  set Z := range Q \ window (S + (P : Set ℕ)) n Q
  have ht := card_bad_triples hH hn hHQ hQ2 hP hη0 hF
  set c : ℕ → ZMod Q := Nat.cast
  have hX₀ : ∀ x ∈ X₀, x < Q := fun x hx => (mem_window.1 hx).1
  have hPQ : ∀ x ∈ P, 1 ≤ x ∧ x ≤ Q := fun x hx => by
    have := mem_Icc.1 (hP hx); omega
  have hZ : ∀ x ∈ Z, x < Q := fun x hx => mem_range.1 (mem_sdiff.1 hx).1
  have hcount : #((X₀.image c ×ˢ P.image c).filter fun p => p.1 + p.2 ∈ Z.image c)
      ≤ #((X₀ ×ˢ P).filter fun p => (p.1 + p.2) % Q ∈ Z) := by
    refine (card_le_card ?_).trans (card_image_le (f := fun p : ℕ × ℕ => (c p.1, c p.2)))
    rintro ⟨_, _⟩ h
    rw [mem_filter, mem_product] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
    obtain ⟨b, hb, rfl⟩ := mem_image.1 h2
    obtain ⟨z, hz, hze⟩ := mem_image.1 h3
    refine mem_image.2 ⟨(x, b), mem_filter.2 ⟨mem_product.2 ⟨hx, hb⟩, ?_⟩, rfl⟩
    have : (x + b) % Q = z := by
      refine cast_inj_range (Q := Q) (Nat.mod_lt _ hQ0) (hZ z hz) ?_
      rw [ZMod.natCast_mod]; push_cast; exact hze.symm
    simpa only [this] using hz
  obtain ⟨X', hX', Y', hY', Z', hZ', r1, r2, r3, r4⟩ := hrem (ZMod Q) (X₀.image c) (P.image c)
    (Z.image c) (by
      rw [ZMod.card]
      have h1 : (#((X₀.image c ×ˢ P.image c).filter fun p => p.1 + p.2 ∈ Z.image c) : ℝ)
          ≤ #((X₀ ×ˢ P).filter fun p => (p.1 + p.2) % Q ∈ Z) := by exact_mod_cast hcount
      refine (h1.trans ht).trans ?_
      have h2 : (H : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := by gcongr
      calc 2 * min 1 (δ / 2) * (H : ℝ) ^ 2 ≤ 2 * (δ / 2) * (H : ℝ) ^ 2 := by gcongr
        _ ≤ 2 * (δ / 2) * (Q : ℝ) ^ 2 := by gcongr
        _ = δ * (Q : ℝ) ^ 2 := by ring)
  rw [ZMod.card] at r1 r2 r3
  have pull : ∀ (T : Finset ℕ) (T' : Finset (ZMod Q)),
      (∀ x ∈ T, ∀ y ∈ T, c x = c y → x = y) → (#(T.image c \ T') : ℝ) ≤ ε / 4 * Q →
      (#(T \ T.filter fun x => c x ∈ T') : ℝ) ≤ ε / 2 * H := by
    intro T T' hinj hT
    have h1 : #(T \ T.filter fun x => c x ∈ T') ≤ #(T.image c \ T') := by
      refine card_le_card_of_injOn c ?_ ?_
      · intro x hx
        rw [mem_coe, mem_sdiff, mem_filter, not_and] at hx
        exact mem_coe.2 (mem_sdiff.2 ⟨mem_image_of_mem _ hx.1, hx.2 hx.1⟩)
      · intro x hx y hy h
        exact hinj x (mem_sdiff.1 (mem_coe.1 hx)).1 y (mem_sdiff.1 (mem_coe.1 hy)).1 h
    have h2 : (#(T \ T.filter fun x => c x ∈ T') : ℝ) ≤ #(T.image c \ T') := by exact_mod_cast h1
    nlinarith
  have s1 := pull X₀ X' (fun x hx y hy h => cast_inj_range (hX₀ x hx) (hX₀ y hy) h) r1
  have s2 := pull P Y' (fun x hx y hy h => cast_inj_Icc (hPQ x hx) (hPQ y hy) h) r2
  have s3 := pull Z Z' (fun x hx y hy h => cast_inj_range (hZ x hx) (hZ y hy) h) r3
  refine ⟨X₀.filter fun x => c x ∈ X', filter_subset _ _,
    P.filter (fun x => c x ∈ Y' ∨ x ≤ w), filter_subset _ _,
    fun b hb hbw => mem_filter.2 ⟨hb, .inr hbw⟩, by nlinarith, ?_, ?_⟩
  · have : #(P \ P.filter fun x => c x ∈ Y' ∨ x ≤ w) ≤ #(P \ P.filter fun x => c x ∈ Y') := by
      refine card_le_card (sdiff_subset_sdiff le_rfl fun x hx => ?_)
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, .inl hx.2⟩
    have h2 : (#(P \ P.filter fun x => c x ∈ Y' ∨ x ≤ w) : ℝ)
        ≤ #(P \ P.filter fun x => c x ∈ Y') := by exact_mod_cast this
    nlinarith
  · have hsub : cyc Q (X₀.filter fun x => c x ∈ X') (P.filter fun x => c x ∈ Y' ∨ x ≤ w)
        \ window (S + (P : Set ℕ)) n Q ⊆ (Z \ Z.filter fun x => c x ∈ Z') ∪ range w := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_cyc.1 h1
      rw [mem_filter] at hx hy
      have hzQ := Nat.mod_lt (x + y) hQ0
      have hzZ : (x + y) % Q ∈ Z := mem_sdiff.2 ⟨mem_range.2 hzQ, h2⟩
      rw [mem_union]
      rcases hy.2 with h | h
      · left
        refine mem_sdiff.2 ⟨hzZ, fun h3 => r4 _ hx.2 _ h ?_⟩
        have h4 := (mem_filter.1 h3).2
        simp only [c] at h4 ⊢
        rw [ZMod.natCast_mod] at h4
        push_cast at h4
        exact h4
      · right
        have hxw := mem_window.1 hx.1
        have hy1 := hPQ y hy.1
        rcases lt_or_ge (x + y) Q with h5 | h5
        · refine (h2 (mem_window.2 ⟨hzQ, ?_⟩)).elim
          rw [Nat.mod_eq_of_lt h5]
          exact Set.mem_add.2 ⟨n + x, hxw.2, y, hy.1, by ring⟩
        · rw [Nat.mod_eq_sub_mod h5, Nat.mod_eq_of_lt (by omega), mem_range]
          omega
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at h1
    have h2 : (#(cyc Q (X₀.filter fun x => c x ∈ X') (P.filter fun x => c x ∈ Y' ∨ x ≤ w)
        \ window (S + (P : Set ℕ)) n Q) : ℝ) ≤ #(Z \ Z.filter fun x => c x ∈ Z') + w := by
      exact_mod_cast h1
    linarith

/-- **The local cyclic comparison.** Every sufficiently large base scale `τ` has a comparable
length `H`, common to `S₁` and `S₂`.  For all but at most `ε N` starts `n` in `[1, N]` there is one
order `Q` divisible by `D`, with `H ≤ Q ≤ (1 + ε) H`, such that both sets have a cyclic model of
order `Q` at `n` for every subset `P` of `[1, H]`.  The constants `K` and `τ₀` depend only on `ε`,
`D` and `w`. -/
theorem comparison {ε : ℝ} (hε : 0 < ε) (D w : ℕ) (hD : 0 < D) :
    ∃ K τ₀ : ℕ, 0 < K ∧ ∀ τ ≥ τ₀, ∀ N, K * τ ≤ N → ∀ S₁ S₂ : Set ℕ,
      ∃ H, 0 < H ∧ τ ≤ H ∧ H ≤ K * τ ∧ ∃ bad : Finset ℕ, (#bad : ℝ) ≤ ε * N ∧
        ∀ n ∈ Icc 1 N, n ∉ bad → ∃ Q, D ∣ Q ∧ H ≤ Q ∧ (Q : ℝ) ≤ (1 + ε) * H ∧
          ∀ P ⊆ Icc 1 H, CyclicModel S₁ P n H Q w ε ∧ CyclicModel S₂ P n H Q w ε := by
  obtain ⟨η, hη, hη1, hmod⟩ := cyclicModel_of_fourier hε
  obtain ⟨H₀, hH₀⟩ := hmod w
  have hζ : 0 < min η ε := lt_min hη hε
  obtain ⟨K, τ₀, hK, hτ₀, hsh⟩ := shift_choice hζ ((min_le_left _ _).trans hη1) D hD
  refine ⟨K, max τ₀ H₀, hK, fun τ hτ N hN S₁ S₂ => ?_⟩
  obtain ⟨H, h1, h2, bad, h3, h4⟩ := hsh τ ((le_max_left _ _).trans hτ) N hN
    ![S₁.indicator 1, S₂.indicator 1] (by
      have : ∀ (S : Set ℕ) x, ‖S.indicator (1 : ℕ → ℂ) x‖ ≤ 1 := by
        intro S x
        by_cases h : x ∈ S <;> simp [h]
      intro i x
      fin_cases i <;> exact this _ _)
  have hτ1 := (le_max_left _ _).trans hτ
  have hH : 0 < H := by omega
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have m1 : min η ε ≤ η := min_le_left _ _
  have m2 : min η ε ≤ ε := min_le_right _ _
  refine ⟨H, hH, h1, h2, bad, h3.trans (by gcongr), fun n hn hnb => ?_⟩
  obtain ⟨hHn, Q, q1, q2, q3, q4⟩ := h4 n hn hnb
  refine ⟨Q, q1, q2, q3.trans (by gcongr), fun P hP => ⟨?_, ?_⟩⟩
  · exact hH₀ _ _ _ _ _ hH (((le_max_right _ _).trans hτ).trans h1) hHn q2
      (q3.trans (by gcongr)) hP fun z hz => (q4 0 z hz).trans (by gcongr)
  · exact hH₀ _ _ _ _ _ hH (((le_max_right _ _).trans hτ).trans h1) hHn q2
      (q3.trans (by gcongr)) hP fun z hz => (q4 1 z hz).trans (by gcongr)

end AckelsbergRichterStability
