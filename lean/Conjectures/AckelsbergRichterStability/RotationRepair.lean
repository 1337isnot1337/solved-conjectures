import Conjectures.AckelsbergRichterStability.Dichotomy
import Conjectures.AckelsbergRichterStability.Strips

/-!
# The repair in the rotation case

The two sets are replaced by rotation sets inside the interval hulls of their phases.  The lower
bounds for the sumset control the lengths of these hulls.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

local notation "𝕋" => UnitAddCircle

theorem cnt_union_le (S T : Set ℕ) (M : ℕ) : cnt (S ∪ T) M ≤ cnt S M + cnt T M := by
  classical
  have h1 : #(pre (S ∪ T) M) ≤ #(pre S M ∪ pre T M) := by
    refine card_le_card fun n hn => ?_
    obtain ⟨h1, h2 | h2⟩ := mem_pre.1 hn
    · exact mem_union_left _ (mem_pre.2 ⟨h1, h2⟩)
    · exact mem_union_right _ (mem_pre.2 ⟨h1, h2⟩)
  exact h1.trans (card_union_le _ _)

/-- Two sets of density `s` inside a set of density `t` differ by density at most `2 (t - s)`. -/
theorem symmDiff_le {S S' T : Set ℕ} {s t p : ℝ} (hS : HasDensity S s) (hS' : HasDensity S' s)
    (hT : HasDensity T t) (h : S ⊆ T) (h' : S' ⊆ T) {N : ℕ → ℕ} (hN : Tendsto N nu atTop)
    (hp : Tendsto (fun k => dens (symmDiff S S') (N k)) nu (𝓝 p)) : p ≤ 2 * (t - s) := by
  have h1 := (Tendsto.add (hT.sdiff hS' h') (hT.sdiff hS h)).comp hN
  have h2 : t - s + (t - s) = 2 * (t - s) := by ring
  rw [h2] at h1
  refine le_of_tendsto_of_tendsto' hp h1 fun k => ?_
  simp only [Function.comp_apply, dens]
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h3 : cnt (symmDiff S S') (N k) ≤ cnt (T \ S') (N k) + cnt (T \ S) (N k) := by
    rw [Set.symmDiff_def]
    exact (cnt_union_le _ _ _).trans (Nat.add_le_add
      (cnt_mono (Set.sdiff_subset_sdiff_left h) _) (cnt_mono (Set.sdiff_subset_sdiff_left h') _))
  exact_mod_cast h3

variable {α β : ℝ} {h r y : ℕ} {θ : 𝕋}

/-- The hull of the phases of a full rotation interval. -/
theorem hull_cot (hθ : ¬ IsOfFinAddOrder θ) (hy : y < h) (e : 𝕋) {V : ℝ} (hV : 0 < V) :
    IsHull (phases (cot h y θ e (V / 2)) h y θ) e V := by
  have key : ∀ ρ > 0, ∀ c : ℝ, (c = -(V / 2) + min ρ V / 2 ∨ c = V / 2 - min ρ V / 2) →
      ∃ φ ∈ phases (cot h y θ e (V / 2)) h y θ, ∃ s : ℝ, |s| ≤ min ρ V / 2 ∧
        φ = e + ((c + s : ℝ) : 𝕋) := by
    intro ρ hρ c hc
    have h0 : 0 < min ρ V := lt_min hρ hV
    have h1 : min ρ V ≤ V := min_le_right _ _
    obtain ⟨n, hn, hny, hnρ⟩ := exists_phase hθ hy (e + (c : 𝕋)) (half_pos h0)
    obtain ⟨s, hs1, hs2, -⟩ := exists_lift (n • θ - (e + (c : 𝕋)))
    have h2 : n • θ = e + ((c + s : ℝ) : 𝕋) := by rw [AddCircle.coe_add, hs1]; abel
    rw [← hs2] at hnρ
    refine ⟨n • θ, ⟨n, ⟨hn, fun _ => ?_⟩, hny, rfl⟩, s, hnρ, h2⟩
    rw [h2, add_sub_cancel_left]
    refine (norm_coe_le _).trans ?_
    obtain ⟨h3, h4⟩ := abs_le.1 hnρ
    rcases hc with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨hV.le, ?_, fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · rintro φ ⟨n, hn, hny, rfl⟩; exact hn.2 hny
  · obtain ⟨φ, hφ, s, hs, he⟩ := key ρ hρ _ (.inl rfl)
    obtain ⟨h3, h4⟩ := abs_le.1 hs
    have h1 : min ρ V ≤ ρ := min_le_left _ _
    exact ⟨φ, hφ, min ρ V / 2 + s, by linarith, by linarith, by rw [he, add_assoc]⟩
  · obtain ⟨φ, hφ, s, hs, he⟩ := key ρ hρ _ (.inr rfl)
    obtain ⟨h3, h4⟩ := abs_le.1 hs
    have h1 : min ρ V ≤ ρ := min_le_left _ _
    exact ⟨φ, hφ, min ρ V / 2 - s, by linarith, by linarith, by rw [he]; congr 2; ring⟩

/-- The sum of two parallel rotation sets has the expected density. -/
theorem density_sum (hθ : ¬ IsOfFinAddOrder θ) (hr : r < h) (hy : y < h) (d e : 𝕋)
    (hα : 0 < α) (hv : 0 < h * β - h + 1) (hσ : h * α + (h * β - h + 1) < 1) :
    HasDensity (rot h r θ d (h * α / 2)) α ∧
    HasDensity (cot h y θ e ((h * β - h + 1) / 2)) β ∧
    HasDensity (rot h r θ d (h * α / 2) + cot h y θ e ((h * β - h + 1) / 2)) (α + β) := by
  have hh : 0 < h := by omega
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
  set u := (h : ℝ) * α with hu
  set v := (h : ℝ) * β - h + 1 with hvdef
  have hu0 : 0 < u := mul_pos hhR hα
  have hα' : u / h = α := by rw [hu]; field_simp
  have hβ' : 1 - 1 / h + v / h = β := by rw [hvdef]; field_simp; ring
  have h1 := density_rot hθ hr d (ρ := u / 2) (by positivity) (by linarith)
  have h2 := density_cot hθ hy e (ρ := v / 2) (by positivity) (by linarith)
  rw [mul_div_cancel₀ _ two_ne_zero, hα'] at h1
  rw [mul_div_cancel₀ _ two_ne_zero, hβ'] at h2
  refine ⟨h1, h2, ?_⟩
  have hl : 0 < min u v / 4 := by positivity
  have hl1 := min_le_left u v
  have hl2 := min_le_right u v
  have T : Templates α β (rot h r θ d (u / 2)) (cot h y θ e (v / 2)) h r y θ d e u v
      (min u v / 4) := by
    refine ⟨hr, hy, hθ, h1, h2, le_rfl, le_rfl, hσ, hl, by linarith, by linarith, ?_, ?_⟩
    · rw [hβ', sub_self]; exact hα
    · rw [hα', hβ', sub_self, sub_self, add_zero]; positivity
  have h3 : HasDensity (cot h ((r + y) % h) θ (d + e) ((u + v) / 2)) (α + β) := by
    have h4 := density_cot hθ (Nat.mod_lt (r + y) hh) (d + e) (ρ := (u + v) / 2) (by positivity)
      (by linarith)
    have h5 : 1 - 1 / h + 2 * ((u + v) / 2) / h = α + β := by
      rw [mul_div_cancel₀ _ two_ne_zero, add_div, hα', ← hβ']; ring
    rwa [h5] at h4
  have hsub : rot h r θ d (u / 2) + cot h y θ e (v / 2)
      ⊆ cot h ((r + y) % h) θ (d + e) ((u + v) / 2) := by
    rintro n ⟨a, ⟨ha1, ha2, ha3⟩, b, ⟨hb1, hb2⟩, rfl⟩
    refine ⟨by change 1 ≤ a + b; omega, fun hn => ?_⟩
    have h4 : b % h = y := by
      have h5 : a + b ≡ a + y [MOD h] := by
        have h6 : (a + b) % h = (r + y) % h := hn
        rw [Nat.ModEq, h6, Nat.add_mod a y, ha2, Nat.mod_eq_of_lt hy]
      have h6 := Nat.ModEq.add_left_cancel' a h5
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hy] at h6
    have h5 : (a + b) • θ - (d + e) = (a • θ - d) + (b • θ - e) := by rw [add_nsmul]; abel
    change ‖(a + b) • θ - (d + e)‖ ≤ _
    rw [h5]
    exact (norm_add_le _ _).trans (by linarith [hb2 h4])
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [T.lower_first (hull_cot hθ hy e hv) (half_pos hε),
    Metric.tendsto_nhds.1 h3 ε hε] with M h4 h5
  rw [Real.dist_eq, abs_lt] at h5 ⊢
  have h6 : dens (rot h r θ d (u / 2) + cot h y θ e (v / 2)) M
      ≤ dens (cot h ((r + y) % h) θ (d + e) ((u + v) / 2)) M :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 (cnt_mono hsub M)) (Nat.cast_nonneg _)
  rw [hβ'] at h4
  exact ⟨by linarith, by linarith⟩

/-- **The repair in the rotation case.** -/
theorem rotation_repair {A B : Set ℕ} {η c : ℝ} (hα : 0 < α) (hA0 : 0 ∉ A)
    (hB0 : 0 ∉ B) (hA : HasDensity A α) (hB : HasDensity B β) (hm : MeetsAll B)
    (H : NearRotation α β η A B h) (hη : 0 < η) (hη1 : 16 * η < h * α)
    (hη2 : 16 * η < h * β - h + 1) (hη3 : 4 * η < 1 - (h * α + (h * β - h + 1)))
    {N : ℕ → ℕ} (hN : Tendsto N nu atTop)
    (hc : Tendsto (fun s => dens (A + B) (N s)) nu (𝓝 c)) :
    ∃ r < h, ∃ y < h, ∃ θ d e : 𝕋, ¬ IsOfFinAddOrder θ ∧
      (∀ p, Tendsto (fun s => dens (symmDiff A (rot h r θ d (h * α / 2))) (N s)) nu (𝓝 p) →
        p ≤ 2 * (c - (α + β))) ∧
      ∀ q, Tendsto (fun s => dens (symmDiff B (cot h y θ e ((h * β - h + 1) / 2))) (N s)) nu
        (𝓝 q) → q ≤ 2 * (c - (α + β)) := by
  obtain ⟨hv, r, hr, y, hy, θ, d₀, e₀, hθ, hAd, hBe⟩ := H
  have hh : 0 < h := by omega
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
  set u := (h : ℝ) * α with hu
  set v := (h : ℝ) * β - h + 1 with hvdef
  have hα' : u / h = α := by rw [hu]; field_simp
  have hβ' : 1 - 1 / h + v / h = β := by rw [hvdef]; field_simp; ring
  have hAne : (phases A h r θ).Nonempty := by
    by_contra hne
    have h1 : ∀ M, dens A M = 0 := fun M => by
      have : cnt A M = 0 := by
        rw [← card_pre, card_eq_zero, eq_empty_iff_forall_notMem]
        intro a ha
        have ha := (mem_pre.1 ha).2
        exact hne ⟨_, a, ha, (hAd a ha).1, rfl⟩
      rw [dens, this, Nat.cast_zero, zero_div]
    have h2 := tendsto_nhds_unique hA (tendsto_const_nhds.congr fun M => (h1 M).symm)
    exact hα.ne' h2
  have hBne : (phases B h y θ).Nonempty := by
    obtain ⟨b, hb, hb'⟩ := hm h hh y
    exact ⟨_, b, hb, by rw [hb', Nat.mod_eq_of_lt hy], rfl⟩
  obtain ⟨d, U, hU, HA⟩ := exists_hull hAne (d := d₀) (ρ := u / 2 + η) (by
    rintro φ ⟨a, ha, -, rfl⟩; exact (hAd a ha).2)
  obtain ⟨e, V, hV, HB⟩ := exists_hull hBne (d := e₀) (ρ := v / 2 + η) (by
    rintro φ ⟨b, hb, hby, rfl⟩; exact hBe b hb hby)
  have hsA : A ⊆ rot h r θ d (U / 2) := fun a ha =>
    ⟨Nat.one_le_iff_ne_zero.2 fun h => hA0 (h ▸ ha), (hAd a ha).1,
      HA.sub _ ⟨a, ha, (hAd a ha).1, rfl⟩⟩
  have hsB : B ⊆ cot h y θ e (V / 2) := fun b hb =>
    ⟨Nat.one_le_iff_ne_zero.2 fun h => hB0 (h ▸ hb), fun hby => HB.sub _ ⟨b, hb, hby, rfl⟩⟩
  have hdU := density_rot hθ hr d (ρ := U / 2) (by linarith [HA.nonneg]) (by linarith)
  have hdV := density_cot hθ hy e (ρ := V / 2) (by linarith [HB.nonneg]) (by linarith)
  rw [mul_div_cancel₀ _ two_ne_zero] at hdU hdV
  have huU : u ≤ U := by
    have := hA.le hdU hsA
    rwa [← hα', div_le_div_iff_of_pos_right hhR] at this
  have hvV : v ≤ V := by
    have := hB.le hdV hsB
    rw [← hβ', add_le_add_iff_left, div_le_div_iff_of_pos_right hhR] at this
    exact this
  have hgB : 1 - 1 / h + V / h - β = (V - v) / h := by rw [← hβ']; ring
  have hgA : U / h - α = (U - u) / h := by rw [← hα']; ring
  have T : Templates α β A B h r y θ d e U V (5 * η) := by
    refine ⟨hr, hy, hθ, hA, hB, hsA, hsB, by linarith, by positivity, by linarith, by linarith,
      ?_, ?_⟩
    · rw [hgB, div_lt_iff₀ hhR]; linarith
    · rw [hgA, hgB, ← add_div, div_lt_div_iff_of_pos_right hhR]; linarith
  have hcV : (V - v) / h ≤ c - (α + β) := by
    rw [← hgB]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := ge_of_tendsto hc (hN.eventually (T.lower_first HB hε))
    linarith
  have hcU : (U - u) / h ≤ c - (α + β) := by
    rw [← hgA]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := ge_of_tendsto hc (hN.eventually (T.lower_second HA hε))
    linarith
  obtain ⟨h1, h2, -⟩ := density_sum hθ hr hy d e hα hv (by linarith)
  refine ⟨r, hr, y, hy, θ, d, e, hθ, fun p hp => ?_, fun q hq => ?_⟩
  · have h3 := symmDiff_le hA h1 hdU hsA (fun n hn => ⟨hn.1, hn.2.1, hn.2.2.trans (by linarith)⟩)
      hN hp
    rw [hgA] at h3
    linarith
  · have h3 := symmDiff_le hB h2 hdV hsB (fun n hn => ⟨hn.1, fun h => (hn.2 h).trans (by linarith)⟩)
      hN hq
    rw [hgB] at h3
    linarith

end AckelsbergRichterStability
