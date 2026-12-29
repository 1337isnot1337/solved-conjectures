import Conjectures.PolynomialRemovalThresholdsDense.Circular
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Order.Lattice.Nat

/-!
# Tight cycles of optimal circular colourings

Lemma 5 of the written proof. For an `r`-circular colouring `θ` with `r = χ_c(H) > 2`, the directed
graph of the edges with `θ(v) = θ(u) + 1/r` has a directed cycle, and its directed cycles have
length at least `3`. We also choose a colouring for which the shortest directed cycle is as long as
possible.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

/-- The arcs of the directed graph `D_θ`: edges `uv` with `θ(v) = θ(u) + 1/r`. -/
def Tight {W : Type*} (H : SimpleGraph W) (r : ℝ) (θ : W → UnitAddCircle) (u v : W) : Prop :=
  H.Adj u v ∧ θ v = θ u + ((1 / r : ℝ) : UnitAddCircle)

/-- `c 0 → c 1 → ⋯ → c ℓ = c 0` is a closed directed walk of length `ℓ > 0`. -/
def IsDiwalk {W : Type*} (R : W → W → Prop) (ℓ : ℕ) (c : ℕ → W) : Prop :=
  0 < ℓ ∧ c ℓ = c 0 ∧ ∀ i < ℓ, R (c i) (c (i + 1))

/-- A directed cycle is a closed directed walk without repeated vertices. -/
def IsDicycle {W : Type*} (R : W → W → Prop) (ℓ : ℕ) (c : ℕ → W) : Prop :=
  IsDiwalk R ℓ c ∧ Set.InjOn c {i | i < ℓ}

variable {W : Type*}

/-- A shortest closed directed walk is a directed cycle. -/
theorem IsDiwalk.injOn {R : W → W → Prop} {ℓ : ℕ} {c : ℕ → W} (h : IsDiwalk R ℓ c)
    (hmin : ∀ ℓ' c', IsDiwalk R ℓ' c' → ℓ ≤ ℓ') : IsDicycle R ℓ c := by
  refine ⟨h, ?_⟩
  have key : ∀ i j, i < j → j < ℓ → c i ≠ c j := fun i j hij hj he => by
    have := hmin (j - i) (fun k => c (i + k)) ⟨by omega, by
      simp only [add_zero]; rw [he]; congr 1; omega, fun k hk => h.2.2 (i + k) (by omega)⟩
    omega
  intro i hi j hj he
  simp only [Set.mem_ofPred_eq] at hi hj
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd he (key i j h1 hj)
  · exact h1
  · exact absurd he.symm (key j i h1 hi)

theorem exists_dicycle_of_diwalk {R : W → W → Prop} {ℓ : ℕ} {c : ℕ → W} (h : IsDiwalk R ℓ c) :
    ∃ g ≤ ℓ, ∃ c', IsDicycle R g c' ∧ ∀ ℓ' c', IsDiwalk R ℓ' c' → g ≤ ℓ' := by
  classical
  have hex : ∃ g, ∃ c', IsDiwalk R g c' := ⟨ℓ, c, h⟩
  obtain ⟨c', hc'⟩ := Nat.find_spec hex
  have hmin : ∀ ℓ' c', IsDiwalk R ℓ' c' → Nat.find hex ≤ ℓ' := fun ℓ' c' h' =>
    Nat.find_min' hex ⟨c', h'⟩
  exact ⟨_, hmin _ _ h, c', hc'.injOn hmin, hmin⟩

theorem exists_diwalk_of_transGen {R : W → W → Prop} {a b : W} (h : Relation.TransGen R a b) :
    ∃ (ℓ : ℕ) (c : ℕ → W), 0 < ℓ ∧ c 0 = a ∧ c ℓ = b ∧ ∀ i < ℓ, R (c i) (c (i + 1)) := by
  induction h with
  | @single b h =>
    refine ⟨1, fun i => if i = 0 then a else b, one_pos, by simp, by simp, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simpa using h
  | @tail b d _ hbd ih =>
    obtain ⟨ℓ, c, h0, h1, h2, h3⟩ := ih
    refine ⟨ℓ + 1, fun i => if i ≤ ℓ then c i else d, by omega, by simpa using h1, by simp,
      fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · simpa [h.le, Nat.succ_le_of_lt h] using h3 i h
    · simpa [h2] using hbd

/-- Without directed cycles there is a rank function that increases along arcs. -/
theorem exists_rank [Finite W] {R : W → W → Prop} (h : ∀ ℓ c, ¬ IsDiwalk R ℓ c) :
    ∃ f : W → ℕ, ∀ u v, R u v → f u < f v := by
  classical
  have := Fintype.ofFinite W
  refine ⟨fun v => (univ.filter fun u => Relation.TransGen R u v).card, fun u v huv => ?_⟩
  refine card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.tail huv
  · have : u ∈ univ.filter fun x => Relation.TransGen R x u :=
      hs (by simpa using Relation.TransGen.single huv)
    simp only [mem_filter, mem_univ, true_and] at this
    obtain ⟨ℓ, c, h0, h1, h2, h3⟩ := exists_diwalk_of_transGen this
    exact h ℓ c ⟨h0, h2.trans h1.symm, h3⟩

theorem norm_eq_iff_shift {r : ℝ} {z : UnitAddCircle} (h : ‖z‖ = 1 / r) :
    z = ((1 / r : ℝ) : UnitAddCircle) ∨ -z = ((1 / r : ℝ) : UnitAddCircle) := by
  have hz := coe_rep z
  have h1 := rep_mem z
  rw [← hz, UnitAddCircle.norm_eq] at h
  set k := round (rep z) with hk
  have h2 : ((rep z - k : ℝ) : UnitAddCircle) = z := by
    have : ((k : ℝ) : UnitAddCircle) = 0 := coe_eq_zero_iff_int.2 ⟨k, rfl⟩
    rw [AddCircle.coe_sub, this, sub_zero, hz]
  rcases abs_choice (rep z - k) with h3 | h3 <;> rw [h3] at h
  · left; rw [← h, h2]
  · right; rw [← h, AddCircle.coe_neg, h2]

/-- A graph with an `r`-circular colouring without directed cycle of tight arcs has a circular
colouring for a smaller parameter. -/
theorem exists_smaller [Finite W] {H : SimpleGraph W} {r : ℝ} (hr : 2 < r)
    {θ : W → UnitAddCircle} (hθ : IsCircularColouring H r θ)
    (h : ∀ ℓ c, ¬ IsDiwalk (Tight H r θ) ℓ c) : ∃ r', 2 ≤ r' ∧ r' < r ∧ CircularColourable H r' := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨f, hf⟩ := exists_rank h
  have hr0 : 0 < 1 / r := by positivity
  have hrh : 1 / r < 1 / 2 := one_div_lt_one_div_of_lt two_pos hr
  let φ : ℝ → W → UnitAddCircle := fun t v => θ v + ((t * f v : ℝ) : UnitAddCircle)
  have hφ : ∀ t u v, φ t v - φ t u = (θ v - θ u) + ((t * ((f v : ℝ) - f u) : ℝ)) := by
    intro t u v
    simp only [φ]
    rw [mul_sub, AddCircle.coe_sub]
    abel
  have hcont : ∀ u v, Continuous fun t => ‖φ t v - φ t u‖ := by
    intro u v
    have : ∀ w, Continuous fun t : ℝ => φ t w := fun w =>
      continuous_const.add ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_mul_const _))
    exact ((this v).sub (this u)).norm
  have tightcase : ∀ u v, Tight H r θ u v →
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / r < ‖φ t v - φ t u‖ := by
    intro u v huv
    have hk : (1 : ℝ) ≤ (f v : ℝ) - f u := by
      have : (f u : ℝ) + 1 ≤ f v := by exact_mod_cast hf u v huv
      linarith
    have h1 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        1 / r + t * ((f v : ℝ) - f u) < 1 / 2 := by
      refine Filter.Tendsto.eventually_lt_const hrh ?_
      have : Filter.Tendsto (fun t : ℝ => 1 / r + t * ((f v : ℝ) - f u)) (nhds 0)
          (nhds (1 / r + 0 * ((f v : ℝ) - f u))) :=
        (continuous_const.add (continuous_mul_const _)).tendsto 0
      rw [zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
    have ht0' : 0 < t := ht0
    have h2 : 0 < t * ((f v : ℝ) - f u) := mul_pos ht0' (by linarith)
    rw [hφ, huv.2, add_sub_cancel_left, ← AddCircle.coe_add, norm_coe_eq_abs, abs_of_pos] <;>
      first | linarith | (rw [abs_of_pos] <;> linarith)
  have hev : ∀ x : W × W, H.Adj x.1 x.2 →
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / r < ‖φ t x.2 - φ t x.1‖ := by
    rintro ⟨u, v⟩ huv
    simp only at huv ⊢
    rcases (hθ u v huv).lt_or_eq with hlt | heq
    · have h0 : ‖φ 0 v - φ 0 u‖ = ‖θ v - θ u‖ := by simp [φ]
      have := ((hcont u v).tendsto 0).eventually_const_lt (h0 ▸ hlt)
      exact this.filter_mono nhdsWithin_le_nhds
    · rcases norm_eq_iff_shift heq.symm with h1 | h1
      · exact tightcase u v ⟨huv, by rw [← h1]; abel⟩
      · have := tightcase v u ⟨huv.symm, by rw [← h1]; abel⟩
        filter_upwards [this] with t ht
        rwa [norm_sub_rev]
  have hall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ x : W × W, H.Adj x.1 x.2 → 1 / r < ‖φ t x.2 - φ t x.1‖ := by
    rw [Filter.eventually_all]
    intro x
    by_cases hx : H.Adj x.1 x.2
    · filter_upwards [hev x hx] with t ht _ using ht
    · exact Filter.Eventually.of_forall fun t h => absurd h hx
  obtain ⟨t, ht⟩ := hall.exists
  let E : Finset (W × W) := univ.filter fun x => H.Adj x.1 x.2
  by_cases hE : E.Nonempty
  swap
  · refine ⟨2, le_rfl, hr, fun _ => 0, fun u v h => ?_⟩
    exact absurd ⟨(u, v), by simpa [E] using h⟩ hE
  obtain ⟨x, hx, hmin⟩ := E.exists_min_image (fun x => ‖φ t x.2 - φ t x.1‖) hE
  set M := ‖φ t x.2 - φ t x.1‖ with hM
  have hM1 : 1 / r < M := ht x (by simpa [E] using hx)
  have hM2 : M ≤ 1 / 2 := norm_circle_le _
  have hM0 : 0 < M := hr0.trans hM1
  refine ⟨1 / M, ?_, ?_, φ t, fun u v huv => ?_⟩
  · rw [le_div_iff₀ hM0]; linarith
  · have := one_div_lt_one_div_of_lt hr0 hM1
    rwa [one_div_one_div] at this
  · rw [one_div_one_div]
    exact hmin (u, v) (by simpa [E] using huv)

/-- The length of a closed directed walk of tight arcs is a multiple of `r`. -/
theorem winding_of_diwalk {H : SimpleGraph W} {r : ℝ} (hr : 0 < r) {θ : W → UnitAddCircle}
    {ℓ : ℕ} {c : ℕ → W} (h : IsDiwalk (Tight H r θ) ℓ c) : ∃ n : ℕ, 1 ≤ n ∧ (ℓ : ℝ) = n * r := by
  have h1 : ∀ i ≤ ℓ, θ (c i) = θ (c 0) + ((i / r : ℝ) : UnitAddCircle) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [(h.2.2 i (by omega)).2, ih (by omega), add_assoc, ← AddCircle.coe_add]
      congr 2
      push_cast
      ring
  have h2 := h1 ℓ le_rfl
  rw [h.2.1, left_eq_add, coe_eq_zero_iff_int] at h2
  obtain ⟨n, hn⟩ := h2
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast h.1
  have hn0 : (0 : ℝ) < n := hn ▸ div_pos hl hr
  have hn1 : 0 < n := by exact_mod_cast hn0
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn1.le
  refine ⟨m, by omega, ?_⟩
  rw [div_eq_iff hr.ne'] at hn
  exact_mod_cast hn

/-- Closed directed walks of tight arcs have length at least `3`. -/
theorem three_le_of_diwalk {H : SimpleGraph W} {r : ℝ} (hr : 2 < r) {θ : W → UnitAddCircle}
    {ℓ : ℕ} {c : ℕ → W} (h : IsDiwalk (Tight H r θ) ℓ c) : 3 ≤ ℓ := by
  obtain ⟨n, hn, h1⟩ := winding_of_diwalk (by linarith) h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (2 : ℝ) < ℓ := by nlinarith
  exact_mod_cast this

/-- **Lemma 5.** Let `r = χ_c(H) > 2`. For every `r`-circular colouring `θ` of `H` the directed graph
`D_θ` has a directed cycle, and every directed cycle of `D_θ` has length at least `3`. -/
theorem lemma_5 [Finite W] {H : SimpleGraph W} (hr : 2 < circularChromaticNumber H)
    {θ : W → UnitAddCircle} (hθ : IsCircularColouring H (circularChromaticNumber H) θ) :
    (∃ ℓ c, IsDicycle (Tight H (circularChromaticNumber H) θ) ℓ c) ∧
      ∀ ℓ c, IsDicycle (Tight H (circularChromaticNumber H) θ) ℓ c → 3 ≤ ℓ := by
  refine ⟨?_, fun ℓ c h => three_le_of_diwalk hr h.1⟩
  by_contra hne
  push Not at hne
  have h0 : ∀ ℓ c, ¬ IsDiwalk (Tight H (circularChromaticNumber H) θ) ℓ c := fun ℓ c h => by
    obtain ⟨g, -, c', h', -⟩ := exists_dicycle_of_diwalk h
    exact hne g c' h'
  obtain ⟨r', h1, h2, h3⟩ := exists_smaller hr hθ h0
  exact absurd ((isLeast_circularChromaticNumber H).2 ⟨h1, h3⟩) (not_le.2 h2)

/-- If `χ_c(H) > 2`, then `χ_c(H)` is a fraction whose numerator is at most the number of
vertices. -/
theorem circularChromaticNumber_eq_div [Fintype W] {H : SimpleGraph W}
    (hr : 2 < circularChromaticNumber H) :
    ∃ ℓ k : ℕ, 1 ≤ k ∧ ℓ ≤ Fintype.card W ∧ circularChromaticNumber H = ℓ / k := by
  obtain ⟨θ, hθ⟩ := circularColourable_circularChromaticNumber H
  obtain ⟨⟨ℓ, c, h⟩, -⟩ := lemma_5 hr hθ
  obtain ⟨k, hk, h1⟩ := winding_of_diwalk (by linarith) h.1
  refine ⟨ℓ, k, hk, ?_, ?_⟩
  · have := Fintype.card_le_of_injective (fun i : Fin ℓ => c i)
      fun i j hij => Fin.ext (h.2 i.2 j.2 hij)
    simpa using this
  · rw [eq_div_iff (by positivity), h1, mul_comm]

/-- There is an `r`-circular colouring, `r = χ_c(H)`, whose shortest directed cycles have the
largest possible length `g`. -/
theorem exists_max_girth [Finite W] {H : SimpleGraph W} (hr : 2 < circularChromaticNumber H) :
    ∃ (θ : W → UnitAddCircle) (g : ℕ), IsCircularColouring H (circularChromaticNumber H) θ ∧
      (∃ c, IsDicycle (Tight H (circularChromaticNumber H) θ) g c) ∧
      (∀ ℓ c, IsDiwalk (Tight H (circularChromaticNumber H) θ) ℓ c → g ≤ ℓ) ∧
      ∀ φ, IsCircularColouring H (circularChromaticNumber H) φ →
        ∃ ℓ ≤ g, ∃ c, IsDiwalk (Tight H (circularChromaticNumber H) φ) ℓ c := by
  classical
  have := Fintype.ofFinite W
  set r := circularChromaticNumber H
  let S : Set ℕ := {g | ∃ θ, IsCircularColouring H r θ ∧ (∃ c, IsDicycle (Tight H r θ) g c) ∧
    ∀ ℓ c, IsDiwalk (Tight H r θ) ℓ c → g ≤ ℓ}
  have hS : ∀ θ, IsCircularColouring H r θ → ∃ g, (∃ c, IsDicycle (Tight H r θ) g c) ∧
      ∀ ℓ c, IsDiwalk (Tight H r θ) ℓ c → g ≤ ℓ := by
    intro θ hθ
    obtain ⟨⟨ℓ, c, h⟩, -⟩ := lemma_5 hr hθ
    obtain ⟨g, -, c', h1, h2⟩ := exists_dicycle_of_diwalk h.1
    exact ⟨g, ⟨c', h1⟩, h2⟩
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card W, ?_⟩
    rintro g ⟨θ, -, ⟨c, hc⟩, -⟩
    have := card_le_card_of_injOn (s := range g) (t := univ) c (fun _ _ => by simp)
      (fun i hi j hj h => hc.2 (by simpa using hi) (by simpa using hj) h)
    simpa using this
  obtain ⟨θ₀, hθ₀⟩ := circularColourable_circularChromaticNumber H
  have hne : S.Nonempty := by
    obtain ⟨g, hg⟩ := hS θ₀ hθ₀
    exact ⟨g, θ₀, hθ₀, hg⟩
  obtain ⟨θ, h1, h2, h3⟩ := Nat.sSup_mem hne hbdd
  refine ⟨θ, sSup S, h1, h2, h3, fun φ hφ => ?_⟩
  obtain ⟨g, ⟨c, hc⟩, hg⟩ := hS φ hφ
  exact ⟨g, le_csSup hbdd ⟨φ, hφ, ⟨c, hc⟩, hg⟩, c, hc.1⟩

end PolynomialRemovalThresholdsDense
