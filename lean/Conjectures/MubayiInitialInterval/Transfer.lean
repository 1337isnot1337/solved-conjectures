import Conjectures.Erdos1075UniformityFour
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From relative Lagrangians to Turán densities and non-jumps

`Approx r x y` says that some finite simple `r`-graph has relative Lagrangian at most `y` and
larger than `x`. Blow-ups turn such graphs into dense hosts. The Turán density of a family of
forbidden `r`-graphs is the limit of the normalized extremal numbers.
-/

open Finset Filter Topology
open Erdos1075UniformityFour (Pg blowup IsJump)

namespace MubayiInitialInterval

/-! ## Hypergraphs, families and densities -/

/-- All edges have `r` vertices. -/
def Unif {V : Type*} (r : ℕ) (E : Finset (Finset V)) : Prop := ∀ e ∈ E, e.card = r

/-- The hypergraph `F` contains a (not necessarily induced) copy of `H`. -/
def Contains {W V : Type*} (H : Finset (Finset W)) (F : Finset (Finset V)) : Prop :=
  ∃ f : W ↪ V, ∀ e ∈ H, e.map f ∈ F

/-- A family of forbidden hypergraphs, each on a vertex set `Fin m`. -/
abbrev Family := Set (Σ m : ℕ, Finset (Finset (Fin m)))

/-- `F` is an `r`-uniform hypergraph containing no member of the family. -/
def IsFree {V : Type*} (r : ℕ) (𝓕 : Family) (F : Finset (Finset V)) : Prop :=
  Unif r F ∧ ∀ H ∈ 𝓕, ¬ Contains H.2 F

open Classical in
/-- The Turán number of a family. -/
noncomputable def ex (r : ℕ) (𝓕 : Family) (n : ℕ) : ℕ :=
  (univ.filter (fun F : Finset (Finset (Fin n)) => IsFree r 𝓕 F)).sup card

/-- `x` is the ordinary Turán density `lim ex(n, 𝓕) / binom(n, r)` of some family of
`r`-uniform hypergraphs. -/
def IsTuranDensity (r : ℕ) (x : ℝ) : Prop :=
  ∃ 𝓕 : Family, (∀ H ∈ 𝓕, Unif r H.2) ∧
    Tendsto (fun n : ℕ => (ex r 𝓕 n : ℝ) / (n.choose r : ℝ)) atTop (𝓝 x)

/-- `α_r = r! / r^r`. -/
noncomputable def alpha (r : ℕ) : ℝ := (r.factorial : ℝ) / (r : ℝ) ^ r

/-- The edge polynomial is at most `Y` on nonnegative weightings of total weight `r`
(stated homogeneously): the relative Lagrangian is at most `Y`. -/
def RelLe {V : Type*} [Fintype V] (r : ℕ) (E : Finset (Finset V)) (Y : ℝ) : Prop :=
  ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → Pg E w ≤ Y * ((∑ v, w v) / r) ^ r

/-- Some finite simple `r`-graph has relative Lagrangian in `(x, y]`. -/
def Approx (r : ℕ) (x y : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (E : Finset (Finset V)), Unif r E ∧
    RelLe r E y ∧ ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ ∑ v, w v = r ∧ x < Pg E w

theorem Approx.mono {r : ℕ} {x x' y : ℝ} (h : Approx r x y) (hx : x' ≤ x) : Approx r x' y := by
  obtain ⟨V, i, j, E, h1, h2, w, h3, h4, h5⟩ := h
  exact ⟨V, i, j, E, h1, h2, w, h3, h4, hx.trans_lt h5⟩

theorem Pg_nonneg {V : Type*} (E : Finset (Finset V)) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ Pg E w := sum_nonneg fun _ _ => prod_nonneg fun v _ => hw v

theorem Pg_smul {V : Type*} {r : ℕ} {E : Finset (Finset V)} (hE : Unif r E) (a : ℝ) (w : V → ℝ) :
    Pg E (fun v => a * w v) = a ^ r * Pg E w := by
  unfold Pg
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [prod_mul_distrib, prod_const, hE e he]

theorem Pg_continuous {V : Type*} (E : Finset (Finset V)) : Continuous (Pg E) := by
  unfold Pg
  exact continuous_finsetSum _ fun e _ => continuous_finsetProd _ fun v _ => continuous_apply v

/-! ## Single edge and added vertices -/

/-- One step of the arithmetic-geometric mean inequality. -/
theorem amgm_step {r : ℕ} (hr : 0 < r) {S z : ℝ} (hS : 0 ≤ S) (hz : 0 ≤ z) :
    (S / r) ^ r * z ≤ ((S + z) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rcases hS.eq_or_lt with h | h
  · subst h
    rw [zero_div, zero_pow hr.ne', zero_mul]
    positivity
  · have ha : 0 < S / r := by positivity
    have hb := one_add_mul_le_pow (a := (z / (S / r) - 1) / ((r + 1 : ℕ) : ℝ))
      (by
        have h1 : (0:ℝ) ≤ z / (S / r) := by positivity
        have h2 : (1:ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [le_div_iff₀ (by linarith)]; linarith) (r + 1)
    have e1 : 1 + ((r + 1 : ℕ) : ℝ) * ((z / (S / r) - 1) / ((r + 1 : ℕ) : ℝ)) = z / (S / r) := by
      have : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have e2 : (S + z) / ((r + 1 : ℕ) : ℝ)
        = (S / r) * (1 + (z / (S / r) - 1) / ((r + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    rw [e1] at hb
    rw [e2, mul_pow]
    calc (S / r) ^ r * z = (S / r) ^ (r + 1) * (z / (S / r)) := by
          rw [pow_succ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-- Add one new vertex to all edges. -/
def cone {V : Type*} [DecidableEq V] (E : Finset (Finset V)) : Finset (Finset (Option V)) :=
  E.image fun e => insertNone e

theorem Pg_cone {V : Type*} [DecidableEq V] (E : Finset (Finset V)) (w : Option V → ℝ) :
    Pg (cone E) w = w none * Pg E (fun v => w (some v)) := by
  unfold cone Pg
  rw [sum_image (fun a _ b _ h => insertNone.injective h), mul_sum]
  exact sum_congr rfl fun e _ => prod_insertNone _ _

theorem Approx.cone {r : ℕ} (hr : 0 < r) {x y : ℝ} (hy : 0 ≤ y) (h : Approx r x y) :
    Approx (r + 1) x y := by
  obtain ⟨V, i, j, E, h1, h2, w, h3, h4, h5⟩ := h
  refine ⟨Option V, inferInstance, inferInstance, MubayiInitialInterval.cone E, ?_, ?_,
    fun v => v.elim 1 w, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    rw [card_insertNone, h1 e' he']
  · intro z hz
    rw [Pg_cone, Fintype.sum_option]
    have := h2 (fun v => z (some v)) fun v => hz _
    have hs : 0 ≤ ∑ v, z (some v) := sum_nonneg fun v _ => hz _
    calc z none * Pg E (fun v => z (some v)) ≤ z none * (y * ((∑ v, z (some v)) / r) ^ r) :=
          mul_le_mul_of_nonneg_left this (hz _)
      _ = y * (((∑ v, z (some v)) / r) ^ r * z none) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hy
          rw [add_comm (z none)]
          exact amgm_step hr hs (hz _)
  · intro v; cases v
    · simp
    · exact h3 _
  · rw [Fintype.sum_option]; simp [h4, add_comm]
  · rw [Pg_cone]; simpa using h5

theorem Approx.lift {r : ℕ} (hr : 0 < r) {x y : ℝ} (hy : 0 ≤ y) (h : Approx r x y) (k : ℕ) :
    Approx (r + k) x y := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.cone (Nat.add_pos_left hr k) hy

/-- A single edge has relative Lagrangian one. -/
theorem single_edge {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : x < 1) : Approx r x 1 := by
  have h1 : Approx 1 x 1 := by
    refine ⟨Unit, inferInstance, inferInstance, {{()}}, ?_, ?_, fun _ => 1, ?_, ?_, ?_⟩
    · intro e he; rw [mem_singleton.1 he]; rfl
    · intro w _; simp [Pg]
    · simp
    · simp
    · simpa [Pg] using hx
  have := h1.lift one_pos zero_le_one (r - 1)
  rwa [show 1 + (r - 1) = r by omega] at this

/-! ## Blow-ups -/

section blow
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem blowup_unif {r : ℕ} {E : Finset (Finset α)} {F : α → Finset β}
    (hF : ∀ v v', v ≠ v' → Disjoint (F v) (F v')) (hE : Unif r E) : Unif r (blowup E F) := by
  intro T hT
  obtain ⟨e, he, hT⟩ := mem_biUnion.1 hT
  obtain ⟨g, hg, rfl⟩ := mem_image.1 hT
  rw [card_image_of_injective _ (Erdos1075UniformityFour.blowup_inj F hF hg), card_attach, hE e he]

theorem sum_biUnion_le' {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (s : Finset ι)
    (t : ι → Finset κ) (f : κ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ s.biUnion t, f k ≤ ∑ i ∈ s, ∑ k ∈ t i, f k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h1 := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ k ∈ t i ∩ s.biUnion t, f k := sum_nonneg fun k _ => hf k
    linarith

theorem Pg_blowup_le {E : Finset (Finset α)} {F : α → Finset β}
    (hF : ∀ v v', v ≠ v' → Disjoint (F v) (F v')) {z : β → ℝ} (hz : ∀ b, 0 ≤ z b) :
    Pg (blowup E F) z ≤ Pg E (fun v => ∑ b ∈ F v, z b) := by
  unfold blowup
  refine (sum_biUnion_le' _ _ _ fun e => prod_nonneg fun b _ => hz b).trans ?_
  refine sum_le_sum fun e _ => ?_
  rw [prod_sum]
  refine (sum_image_le_of_nonneg (fun _ _ => prod_nonneg fun b _ => hz b)).trans ?_
  refine sum_le_sum fun g hg => ?_
  rw [prod_image fun a _ b _ h => Erdos1075UniformityFour.blowup_inj F hF hg h]

theorem blowup_relLe [Fintype α] [Fintype β] {r : ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    {E : Finset (Finset α)} {F : α → Finset β}
    (hF : ∀ v v', v ≠ v' → Disjoint (F v) (F v')) (h : RelLe r E Y) :
    RelLe r (blowup E F) Y := by
  intro z hz
  refine (Pg_blowup_le hF hz).trans ((h _ fun v => sum_nonneg fun b _ => hz b).trans ?_)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (sum_nonneg fun v _ =>
    sum_nonneg fun b _ => hz b) (Nat.cast_nonneg _)) ?_ r) hY
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← sum_biUnion fun v _ v' _ hv => hF v v' hv]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hz b

end blow

/-! ## Dense hosts -/

theorem choose_ratio (r : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ r / (n.choose r : ℝ)) atTop (𝓝 (r.factorial : ℝ)) := by
  have h := (isEquivalent_choose r).symm
  have hne : ∀ᶠ n : ℕ in atTop, ((n.choose r : ℕ) : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop r] with n hn
    exact_mod_cast (Nat.choose_pos hn).ne'
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hne).1 h
  have h2 := h1.const_mul (r.factorial : ℝ)
  rw [mul_one] at h2
  refine h2.congr fun n => ?_
  have : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  simp only [Pi.div_apply]
  field_simp

theorem dense_host {r : ℕ} (hr : 0 < r) {x y : ℝ} (hy : 0 ≤ y) (h : Approx r x y) :
    ∀ᶠ N : ℕ in atTop, ∃ H : Finset (Finset (Fin N)), Unif r H ∧ RelLe r H y ∧
      alpha r * x * (N.choose r : ℝ) < H.card := by
  obtain ⟨V, i, j, E, h1, h2, w, h3, h4, h5⟩ := h
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hf0 : (0:ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  let k : ℕ → V → ℕ := fun N v => ⌊w v / r * N⌋₊
  have hk : ∀ N, ∑ v, k N v ≤ N := by
    intro N
    have : ∑ v, (k N v : ℝ) ≤ N := by
      calc ∑ v, (k N v : ℝ) ≤ ∑ v, w v / r * N :=
            sum_le_sum fun v _ => Nat.floor_le (by have := h3 v; positivity)
        _ = N := by rw [← sum_mul, ← sum_div, h4, div_self hr'.ne', one_mul]
    exact_mod_cast this
  have lim : Tendsto (fun N : ℕ => Pg E (fun v => (k N v : ℝ) / N)) atTop
      (𝓝 (Pg E (fun v => w v / r))) := by
    refine ((Pg_continuous E).tendsto _).comp (tendsto_pi_nhds.2 fun v => ?_)
    exact (tendsto_nat_floor_mul_div_atTop (R := ℝ) (div_nonneg (h3 v) hr'.le)).comp
      tendsto_natCast_atTop_atTop
  have lim2 := lim.mul (choose_ratio r)
  have e : Pg E (fun v => w v / r) * (r.factorial : ℝ) = alpha r * Pg E w := by
    have := Pg_smul h1 (1 / r) w
    rw [show (fun v => w v / (r:ℝ)) = fun v => 1 / (r:ℝ) * w v by funext v; ring, this]
    unfold alpha; rw [one_div, inv_pow]; field_simp
  rw [e] at lim2
  have ha : 0 < alpha r := by unfold alpha; positivity
  filter_upwards [lim2.eventually_const_lt (mul_lt_mul_of_pos_left h5 ha),
    eventually_ge_atTop r] with N hN hNr
  obtain ⟨F, hFc, hFd⟩ := Erdos1075UniformityFour.exists_classes N (k N) (hk N)
  refine ⟨blowup E F, blowup_unif hFd h1, blowup_relLe hy hFd h2, ?_⟩
  have hc : ((blowup E F).card : ℝ) = Pg E (fun v => (k N v : ℝ)) := by
    rw [Erdos1075UniformityFour.blowup_card E F hFd]; push_cast; simp only [hFc]; rfl
  have hN0 : (0:ℝ) < N := by exact_mod_cast hr.trans_le hNr
  have hC : (0:ℝ) < N.choose r := by exact_mod_cast Nat.choose_pos hNr
  have e2 : Pg E (fun v => (k N v : ℝ) / N) * N ^ r = Pg E (fun v => (k N v : ℝ)) := by
    have := Pg_smul h1 (N : ℝ) (fun v => (k N v : ℝ) / N)
    rw [mul_comm, ← this]
    congr 1; funext v; field_simp
  rw [hc, ← e2, ← lt_div_iff₀ hC, mul_div_assoc]
  exact hN

/-- The edges inside a vertex set of size `t`. -/
theorem RelLe.card_sub {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {H : Finset (Finset V)}
    {y : ℝ} (h : RelLe r H y) (S : Finset V) :
    ((H.filter fun e => e ⊆ S).card : ℝ) ≤ y * ((S.card : ℝ) / r) ^ r := by
  have := h (fun v => if v ∈ S then 1 else 0) fun v => by split_ifs <;> norm_num
  simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one] at this
  refine le_trans ?_ this
  rw [card_filter]; push_cast
  refine sum_le_sum fun e _ => ?_
  split_ifs with he
  · rw [prod_congr rfl fun v hv => ite_eq_left (he hv)]; simp
  · exact prod_nonneg fun v _ => by split_ifs <;> norm_num

theorem scale_eq (r : ℕ) (y t : ℝ) :
    y * (t / r) ^ r = alpha r * y * (t ^ r / (r.factorial : ℝ)) := by
  have hf0 : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  unfold alpha; rw [div_pow]; field_simp

/-- **Non-jump criterion.** If relative Lagrangians of finite `r`-graphs occur in every interval
`(x, y]` with `y > x`, then `α_r x` is not a jump. -/
theorem not_isJump_of_approx {r : ℕ} (hr : 0 < r) {x : ℝ}
    (h : ∀ δ > 0, ∃ x' y, x < x' ∧ y < x + δ ∧ 0 ≤ y ∧ Approx r x' y) :
    ¬ IsJump r (alpha r * x) := by
  rintro ⟨c, hc, hj⟩
  have hf0 : (0:ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have ha : 0 < alpha r := by unfold alpha; positivity
  obtain ⟨x', y, h1, h2, h3, h4⟩ := h (c / alpha r) (by positivity)
  have h2' : alpha r * y < alpha r * x + c := by
    have := mul_lt_mul_of_pos_left h2 ha
    rwa [mul_add, mul_div_cancel₀ _ ha.ne'] at this
  -- the size of the local set
  have lim : Tendsto (fun t : ℕ => alpha r * y * ((t:ℝ) ^ r / (t.choose r : ℝ)
      / (r.factorial : ℝ))) atTop (𝓝 (alpha r * y)) := by
    have := ((choose_ratio r).div_const (r.factorial : ℝ)).const_mul (alpha r * y)
    rwa [div_self hf0.ne', mul_one] at this
  obtain ⟨t, ht, htr⟩ := ((lim.eventually_lt_const h2').and (eventually_ge_atTop r)).exists
  obtain ⟨n0, hn0⟩ := hj (alpha r * (x' - x)) (mul_pos ha (by linarith)) t htr
  obtain ⟨N, ⟨H, hH1, hH2, hH3⟩, hN⟩ := ((dense_host hr h3 h4).and (eventually_ge_atTop n0)).exists
  obtain ⟨S, hS, hS2⟩ := hn0 N hN H hH1 (by
    rw [show alpha r * x + alpha r * (x' - x) = alpha r * x' by ring]; exact hH3.le)
  have h5 := hH2.card_sub S
  rw [hS, scale_eq] at h5
  have hC : (0:ℝ) < t.choose r := by exact_mod_cast Nat.choose_pos htr
  have h6 := mul_lt_mul_of_pos_right ht hC
  have e : alpha r * y * ((t:ℝ) ^ r / (t.choose r : ℝ) / (r.factorial : ℝ)) * (t.choose r : ℝ)
      = alpha r * y * ((t:ℝ) ^ r / (r.factorial : ℝ)) := by field_simp
  rw [e] at h6
  linarith

/-! ## Turán densities of families -/

/-- A subgraph copy inherits the bound on the relative Lagrangian. -/
theorem RelLe.of_contains {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {r : ℕ} {y : ℝ} {H : Finset (Finset W)} {F : Finset (Finset V)} (h : RelLe r F y)
    (hc : Contains H F) : RelLe r H y := by
  obtain ⟨f, hf⟩ := hc
  intro w hw
  let z : V → ℝ := fun v => ∑ a, if f a = v then w a else 0
  have hz : ∀ v, 0 ≤ z v := fun v => sum_nonneg fun a _ => by split_ifs <;> simp [hw]
  have hzf : ∀ a, z (f a) = w a := by intro a; simp [z]
  have hs : ∑ v, z v = ∑ a, w a := by
    simp only [z]; rw [sum_comm]; exact sum_congr rfl fun a _ => by simp
  have h1 := h z hz
  rw [hs] at h1
  refine le_trans ?_ h1
  have h2 : Pg H w = ∑ e ∈ H.image (fun e => e.map f), ∏ v ∈ e, z v := by
    rw [sum_image fun a _ b _ hab => map_injective f hab]
    exact sum_congr rfl fun e _ => by rw [prod_map]; exact prod_congr rfl fun a _ => (hzf a).symm
  rw [h2]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => prod_nonneg fun v _ => hz v
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_image.1 he
  exact hf e' he'

/-- **Density criterion.** If relative Lagrangians of finite `r`-graphs occur in every interval
`(x, y]` with `x < y`, then `α_r y` is the Turán density of the family of all `r`-graphs of
relative Lagrangian larger than `y`. -/
theorem isTuranDensity_of_approx {r : ℕ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y)
    (h : ∀ x < y, Approx r x y) : IsTuranDensity r (alpha r * y) := by
  classical
  have hf0 : (0:ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have ha : 0 < alpha r := by unfold alpha; positivity
  let 𝓕 : Family := {H | Unif r H.2 ∧ ¬ RelLe r H.2 y}
  have free : ∀ n (F : Finset (Finset (Fin n))), IsFree r 𝓕 F ↔ Unif r F ∧ RelLe r F y := by
    intro n F
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra h3
      refine h2 ⟨n, F⟩ ⟨h1, h3⟩ ⟨Function.Embedding.refl _, fun e he => by simpa using he⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun H hH hc => hH.2 (h2.of_contains hc)⟩
  refine ⟨𝓕, fun H hH => hH.1, ?_⟩
  have up : ∀ n, (ex r 𝓕 n : ℝ) ≤ alpha r * y * ((n:ℝ) ^ r / (r.factorial : ℝ)) := by
    intro n
    obtain ⟨F, hF, hFe⟩ : ∃ F : Finset (Finset (Fin n)), IsFree r 𝓕 F ∧ ex r 𝓕 n = F.card := by
      have hne : (univ.filter (fun F : Finset (Finset (Fin n)) => IsFree r 𝓕 F)).Nonempty := by
        refine ⟨∅, mem_filter.2 ⟨mem_univ _, (free n ∅).2 ⟨by intro e he; simp at he, ?_⟩⟩⟩
        intro w hw
        have : 0 ≤ ∑ v, w v := sum_nonneg fun v _ => hw v
        simp only [Pg, sum_empty]; positivity
      obtain ⟨F, hF, hFe⟩ := exists_mem_eq_sup _ hne card
      exact ⟨F, (mem_filter.1 hF).2, by unfold ex; convert hFe⟩
    have := ((free n F).1 hF).2.card_sub univ
    rw [filter_true_of_mem fun e _ => subset_univ e, card_univ, Fintype.card_fin, scale_eq] at this
    rw [hFe]; exact this
  rw [tendsto_order]
  constructor
  · intro b hb
    have hx : b / alpha r < y := by rw [div_lt_iff₀ ha]; linarith
    filter_upwards [dense_host hr hy (h _ hx), eventually_ge_atTop r] with n ⟨H, hH1, hH2, hH3⟩ hn
    have hC : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hn
    rw [mul_div_cancel₀ _ ha.ne'] at hH3
    rw [lt_div_iff₀ hC]
    refine hH3.trans_le ?_
    have : H.card ≤ ex r 𝓕 n := by
      unfold ex
      exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, (free n H).2 ⟨hH1, hH2⟩⟩)
    exact_mod_cast this
  · intro b hb
    have lim : Tendsto (fun t : ℕ => alpha r * y * ((t:ℝ) ^ r / (t.choose r : ℝ)
        / (r.factorial : ℝ))) atTop (𝓝 (alpha r * y)) := by
      have := ((choose_ratio r).div_const (r.factorial : ℝ)).const_mul (alpha r * y)
      rwa [div_self hf0.ne', mul_one] at this
    filter_upwards [lim.eventually_lt_const hb, eventually_ge_atTop r] with n h1 hn
    have hC : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hn
    refine lt_of_le_of_lt ?_ h1
    rw [div_le_iff₀ hC]
    refine (up n).trans (le_of_eq ?_)
    field_simp

/-- The interval statement for uniformity five transfers to all larger uniformities. -/
theorem interval_transfer {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x y, 1 < x → x < y → y ≤ 1 + ε → Approx 5 x y) :
    ∀ r, 5 ≤ r → ∀ z ∈ Set.Icc (alpha r) ((1 + ε / 2) * alpha r),
      IsTuranDensity r z ∧ ¬ IsJump r z := by
  intro r hr z hz
  have hr0 : 0 < r := by omega
  have ha : 0 < alpha r := by
    have : (0:ℝ) < r := by exact_mod_cast hr0
    unfold alpha; positivity
  have hup : ∀ x y, 1 < x → x < y → y ≤ 1 + ε → Approx r x y := by
    intro x y h1 h2 h3
    have := (h x y h1 h2 h3).lift (by norm_num) (by linarith) (r - 5)
    rwa [show 5 + (r - 5) = r by omega] at this
  obtain ⟨y, rfl⟩ : ∃ y, z = alpha r * y := ⟨z / alpha r, by field_simp⟩
  have h1 : 1 ≤ y := by
    have := hz.1; nlinarith
  have h2 : y ≤ 1 + ε / 2 := by
    have := hz.2; rw [mul_comm] at this; exact le_of_mul_le_mul_right this ha
  constructor
  · refine isTuranDensity_of_approx hr0 (by linarith) fun x hx => ?_
    rcases h1.eq_or_lt with h3 | h3
    · subst h3; exact single_edge hr0 hx
    · have h4 : max x ((1 + y) / 2) < y := max_lt hx (by linarith)
      exact (hup _ y (lt_max_of_lt_right (by linarith)) h4 (by linarith)).mono (le_max_left _ _)
  · refine not_isJump_of_approx hr0 fun δ hδ => ?_
    have hm : 0 < min δ (ε / 2) := lt_min hδ (by linarith)
    have hm1 := min_le_left δ (ε / 2)
    have hm2 := min_le_right δ (ε / 2)
    exact ⟨y + min δ (ε / 2) / 4, y + min δ (ε / 2) / 2, by linarith, by linarith, by linarith,
      hup _ _ (by linarith) (by linarith) (by linarith)⟩

end MubayiInitialInterval
