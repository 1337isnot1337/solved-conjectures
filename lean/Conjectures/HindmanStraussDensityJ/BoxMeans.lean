import Conjectures.HindmanStraussDensityJ.Means
import Mathlib.Data.Int.Interval
import Mathlib.Data.PNat.Interval
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Upper Banach density and invariant means

The upper Banach density of a set of positive integer vectors is the limiting supremum of its
proportions in boxes as the shortest side tends to infinity. It is at least `α > 0` exactly when some
translation invariant mean on the integer vectors, concentrated on vectors with large entries, gives
the set mass at least `α`.
-/

open Finset Filter Topology
open scoped Classical

namespace HindmanStraussDensityJ

variable {κ : Type*} [Fintype κ]

/-- The box with lowest corner `a` and side lengths `n`. -/
noncomputable def box (a n : κ → ℕ+) : Finset (κ → ℕ+) :=
  Fintype.piFinset fun j => Ico (a j) (a j + n j)

theorem mem_box {a n x : κ → ℕ+} : x ∈ box a n ↔ ∀ j, a j ≤ x j ∧ x j < a j + n j := by
  simp [box]

/-- The proportion of the elements of `B` that belong to `U`. -/
noncomputable def proportion {X : Type*} (U : Set X) (B : Finset X) : ℝ :=
  #(B.filter (· ∈ U)) / #B

/-- The upper Banach density of a set of positive integer vectors: the limit, as `L` tends to
infinity, of the supremum of its proportions in boxes with all sides at least `L`. The supremum
decreases with `L`, so the limit is the infimum. -/
noncomputable def upperBanachDensity (U : Set (κ → ℕ+)) : ℝ :=
  ⨅ L : ℕ+, ⨆ p : {p : (κ → ℕ+) × (κ → ℕ+) // ∀ j, L ≤ p.2 j}, proportion U (box p.1.1 p.1.2)

theorem proportion_nonneg {X : Type*} (U : Set X) (B : Finset X) : 0 ≤ proportion U B := by
  unfold proportion; positivity

theorem proportion_le_one {X : Type*} (U : Set X) (B : Finset X) : proportion U B ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

theorem proportion_eq {X : Type*} (U : Set X) (B : Finset X) :
    proportion U B = (∑ x ∈ B, ind U x) / #B := by
  unfold proportion ind
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-! ### Limits of averages over boxes of integer vectors -/

/-- A box of integer vectors. -/
noncomputable def zbox (a : κ → ℤ) (n : κ → ℕ) : Finset (κ → ℤ) :=
  Fintype.piFinset fun j => Ico (a j) (a j + n j)

theorem card_zbox (a : κ → ℤ) (n : κ → ℕ) : #(zbox a n) = ∏ j, n j := by
  simp [zbox, Fintype.card_piFinset]

theorem mem_zbox {a : κ → ℤ} {n : κ → ℕ} {x : κ → ℤ} :
    x ∈ zbox a n ↔ ∀ j, a j ≤ x j ∧ x j < a j + n j := by simp [zbox]

/-- The average over a finite set. -/
noncomputable def avg {X : Type*} (B : Finset X) (f : X → ℝ) : ℝ := (∑ x ∈ B, f x) / #B

theorem abs_avg_le {X : Type*} {B : Finset X} {f : X → ℝ} {K : ℝ} (hK : ∀ x, |f x| ≤ K)
    (hK0 : 0 ≤ K) : |avg B f| ≤ K := by
  unfold avg
  rw [abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hK0 ((abs_sum_le_sum_abs _ _).trans ?_)
  refine (sum_le_sum fun x _ => hK x).trans (by rw [sum_const, nsmul_eq_mul, mul_comm])

variable (κ) in
/-- A sequence of boxes whose sides tend to infinity. -/
structure Boxes where
  /-- The lowest corners. -/
  a : ℕ → κ → ℤ
  /-- The side lengths. -/
  n : ℕ → κ → ℕ
  le : ∀ L j, L + 1 ≤ n L j

namespace Boxes

variable (b : Boxes κ)

/-- The boxes. -/
noncomputable def B (L : ℕ) : Finset (κ → ℤ) := zbox (b.a L) (b.n L)

theorem card_pos (L : ℕ) : (0 : ℝ) < #(b.B L) := by
  rw [B, card_zbox]
  exact_mod_cast prod_pos fun j _ => by have := b.le L j; omega

theorem exists_tendsto {f : (κ → ℤ) → ℝ} (hf : Bd f) :
    ∃ c, Tendsto (fun L => avg (b.B L) f) (hyperfilter ℕ) (𝓝 c) := by
  obtain ⟨K, hK⟩ := hf
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  obtain ⟨c, -, hc⟩ := (isCompact_Icc (a := -K) (b := K)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun L => avg (b.B L) f) (by
      rw [le_principal_iff]
      change ∀ᶠ L in (hyperfilter ℕ : Filter ℕ), avg (b.B L) f ∈ Set.Icc (-K) K
      exact Eventually.of_forall fun L => abs_le.1 (abs_avg_le hK hK0))
  exact ⟨c, hc⟩

/-- The limit of the averages over the boxes along an ultrafilter. -/
noncomputable def lim (f : (κ → ℤ) → ℝ) : ℝ :=
  limUnder (hyperfilter ℕ : Filter ℕ) fun L => avg (b.B L) f

theorem tendsto_lim {f : (κ → ℤ) → ℝ} (hf : Bd f) :
    Tendsto (fun L => avg (b.B L) f) (hyperfilter ℕ) (𝓝 (b.lim f)) :=
  tendsto_nhds_limUnder (b.exists_tendsto hf)

/-- The mean given by a sequence of boxes. -/
noncomputable def mean : Mean (κ → ℤ) where
  val := b.lim
  add {f g} hf hg := by
    refine tendsto_nhds_unique (b.tendsto_lim (hf.add hg)) ?_
    refine ((b.tendsto_lim hf).add (b.tendsto_lim hg)).congr fun L => ?_
    simp only [avg, sum_add_distrib, add_div]
  smul {f} c hf := by
    refine tendsto_nhds_unique (b.tendsto_lim (hf.smul c)) ?_
    refine ((b.tendsto_lim hf).const_mul c).congr fun L => ?_
    simp only [avg, ← mul_sum, mul_div_assoc]
  nonneg {f} hf h := ge_of_tendsto' (b.tendsto_lim hf) fun L =>
    div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)
  one := by
    refine tendsto_nhds_unique (b.tendsto_lim (Bd.const 1)) ?_
    refine tendsto_const_nhds.congr fun L => ?_
    have := b.card_pos L
    simp only [avg, sum_const, nsmul_eq_mul, mul_one]
    rw [div_self this.ne']

/-- The part of a box that stays in it after a shift by `-t`. -/
theorem card_core (t : κ → ℕ) (L : ℕ) :
    #(zbox (fun j => b.a L j + t j) fun j => b.n L j - t j) = ∏ j, (b.n L j - t j) :=
  card_zbox _ _

theorem tendsto_core (t : κ → ℕ) :
    Tendsto (fun L => (#(zbox (fun j => b.a L j + t j) fun j => b.n L j - t j) : ℝ) / #(b.B L))
      atTop (𝓝 1) := by
  have h1 : ∀ j, Tendsto (fun L => ((b.n L j - t j : ℕ) : ℝ) / b.n L j) atTop (𝓝 1) := by
    intro j
    have h2 : Tendsto (fun L : ℕ => 1 - (t j : ℝ) * (1 / ((L : ℝ) + 1))) atTop (𝓝 1) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t j : ℝ)
        |>.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun L => ?_)
      fun L => div_le_one_of_le₀ (Nat.cast_le.2 (Nat.sub_le _ _)) (Nat.cast_nonneg _)
    have h3 : ((L : ℝ) + 1) ≤ b.n L j := by exact_mod_cast b.le L j
    have h4 : (0 : ℝ) < b.n L j := by linarith [show (0 : ℝ) ≤ L from Nat.cast_nonneg L]
    have h5 : ((b.n L j : ℝ) - t j) ≤ ((b.n L j - t j : ℕ) : ℝ) := by
      have h6 : b.n L j ≤ b.n L j - t j + t j := le_tsub_add
      rw [sub_le_iff_le_add]
      exact_mod_cast h6
    dsimp only
    rw [le_div_iff₀ h4]
    refine le_trans ?_ h5
    have h6 : (1 : ℝ) ≤ 1 / ((L : ℝ) + 1) * b.n L j := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    nlinarith [show (0 : ℝ) ≤ t j from Nat.cast_nonneg _]
  have h2 := tendsto_finsetProd univ fun j (_ : j ∈ univ) => h1 j
  simp only [prod_const_one] at h2
  refine h2.congr fun L => ?_
  rw [B, card_core, card_zbox, prod_div_distrib]
  push_cast
  rfl

theorem core_subset (t : κ → ℕ) (L : ℕ) :
    zbox (fun j => b.a L j + t j) (fun j => b.n L j - t j) ⊆ b.B L := by
  intro x hx
  rw [B, mem_zbox]
  rw [mem_zbox] at hx
  intro j
  have := hx j
  omega

theorem abs_avg_shift_le (t : κ → ℕ) (L : ℕ) {f : (κ → ℤ) → ℝ} {K : ℝ} (hK : ∀ x, |f x| ≤ K) :
    |avg (b.B L) (fun x => f (x + fun j => (t j : ℤ))) - avg (b.B L) f| ≤
      2 * K * (1 - (#(zbox (fun j => b.a L j + t j) fun j => b.n L j - t j) : ℝ) / #(b.B L)) := by
  set C := zbox (fun j => b.a L j + t j) fun j => b.n L j - t j with hC
  have hc := b.card_pos L
  let τ : (κ → ℤ) ↪ (κ → ℤ) := addRightEmbedding fun j => (t j : ℤ)
  have h1 : ∑ x ∈ b.B L, f (x + fun j => (t j : ℤ)) = ∑ x ∈ (b.B L).map τ, f x := by
    rw [sum_map]; rfl
  have h2 : C ⊆ (b.B L).map τ := by
    intro x hx
    rw [hC, mem_zbox] at hx
    refine Finset.mem_map.2 ⟨x - fun j => (t j : ℤ), ?_, by simp [τ]⟩
    rw [B, mem_zbox]
    intro j
    have := hx j
    simp only [Pi.sub_apply]
    omega
  have h3 : C ⊆ b.B L := b.core_subset t L
  have h4 : ∀ D : Finset (κ → ℤ), C ⊆ D → #D = #(b.B L) →
      |∑ x ∈ D, f x - ∑ x ∈ C, f x| ≤ K * (#(b.B L) - #C) := by
    intro D hD hDc
    rw [← sum_sdiff hD, add_sub_cancel_right]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hK x).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hD, Nat.cast_sub (card_le_card hD), hDc, mul_comm]
  unfold avg
  rw [h1, ← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ hc, mul_assoc, sub_mul, one_mul,
    div_mul_cancel₀ _ hc.ne']
  have h5 := h4 _ h2 (card_map _)
  have h6 := h4 _ h3 rfl
  have h7 := abs_sub_le (∑ x ∈ (b.B L).map τ, f x) (∑ x ∈ C, f x) (∑ x ∈ b.B L, f x)
  rw [abs_sub_comm (∑ x ∈ C, f x)] at h7
  linarith

theorem inv_mean : b.mean.Inv := by
  have h0 : ∀ (t : κ → ℕ) {f : (κ → ℤ) → ℝ}, Bd f →
      b.lim (fun x => f (x + fun j => (t j : ℤ))) = b.lim f := by
    rintro t f ⟨K, hK⟩
    have h1 := (b.tendsto_lim (Bd.comp ⟨K, hK⟩ fun x => x + fun j => (t j : ℤ))).sub
      (b.tendsto_lim ⟨K, hK⟩)
    have h2 : Tendsto (fun L => 2 * K * (1 - (#(zbox (fun j => b.a L j + t j)
        fun j => b.n L j - t j) : ℝ) / #(b.B L))) (hyperfilter ℕ) (𝓝 0) := by
      have := (((b.tendsto_core t).const_sub 1).const_mul (2 * K)).mono_left Nat.hyperfilter_le_atTop
      simpa using this
    have h3 := tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h2.neg) h2
      (fun L => (abs_le.1 (b.abs_avg_shift_le t L hK)).1)
      fun L => (abs_le.1 (b.abs_avg_shift_le t L hK)).2
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h3)
  intro a f hf
  change b.lim _ = b.lim _
  let t : κ → ℕ := fun j => (a j).toNat
  let s : κ → ℕ := fun j => (-a j).toNat
  have hts : ∀ x : κ → ℤ, x + a = x + (fun j => (t j : ℤ)) - fun j => (s j : ℤ) := fun x => by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, t, s]
    omega
  have h1 := h0 t (hf.comp fun x => x - fun j => (s j : ℤ))
  have h2 := h0 s (hf.comp fun x => x - fun j => (s j : ℤ))
  simp only [add_sub_cancel_right] at h2
  simp only [hts]
  exact h1.trans h2.symm

end Boxes

/-- The mean is concentrated on vectors with large entries. -/
def Far (M : Mean (κ → ℤ)) : Prop := ∀ K : ℤ, M.mass {x | ∀ j, K < x j} = 1

theorem Boxes.far_mean (b : Boxes κ) (h : ∀ L j, 0 ≤ b.a L j) : Far b.mean := by
  intro K
  refine le_antisymm (Mean.mass_le_one _ _) ?_
  let t : κ → ℕ := fun _ => (K + 1).toNat
  refine le_of_tendsto_of_tendsto' ((b.tendsto_core t).mono_left Nat.hyperfilter_le_atTop)
    (b.tendsto_lim (Bd.ind _)) fun L => ?_
  unfold avg
  gcongr
  rw [← nsmul_one, ← sum_const]
  calc _ = ∑ x ∈ zbox (fun j => b.a L j + t j) (fun j => b.n L j - t j),
        ind {x : κ → ℤ | ∀ j, K < x j} x := sum_congr rfl fun x hx => by
          rw [mem_zbox] at hx
          refine (ind_of_mem (A := {x : κ → ℤ | ∀ j, K < x j}) fun j => ?_).symm
          have h1 := hx j
          have h2 := h L j
          simp only [t] at h1
          omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (b.core_subset t L) fun x _ _ => ind_nonneg _ _

theorem Boxes.le_mass (b : Boxes κ) {A : Set (κ → ℤ)} {c : ℝ}
    (h : ∀ L : ℕ, c - 1 / ((L : ℝ) + 1) ≤ proportion A (b.B L)) : c ≤ b.mean.mass A := by
  have h1 : Tendsto (fun L : ℕ => c - 1 / ((L : ℝ) + 1)) atTop (𝓝 c) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub c
  refine le_of_tendsto_of_tendsto' (h1.mono_left Nat.hyperfilter_le_atTop)
    (b.tendsto_lim (Bd.ind A)) fun L => (h L).trans (le_of_eq (proportion_eq _ _))

/-- The integer vector of a vector of positive integers. -/
def toZ (x : κ → ℕ+) : κ → ℤ := fun j => ((x j : ℕ) : ℤ)

omit [Fintype κ] in
theorem toZ_injective : Function.Injective (toZ (κ := κ)) := fun x y h => funext fun j => by
  have := congrFun h j
  simp only [toZ, Nat.cast_inj] at this
  exact PNat.coe_injective this

omit [Fintype κ] in
theorem exists_toZ {x : κ → ℤ} (h : ∀ j, 0 < x j) : ∃ y, toZ y = x :=
  ⟨fun j => ⟨(x j).toNat, by have := h j; omega⟩, funext fun j => by
    have := h j
    simp only [toZ, PNat.mk_coe]
    omega⟩

theorem image_box (a n : κ → ℕ+) :
    (box a n).image toZ = zbox (toZ a) fun j => (n j : ℕ) := by
  ext x
  rw [mem_image, mem_zbox]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hy j)
    have h1 : (a j : ℕ) ≤ y j := this.1
    have h2 : (y j : ℕ) < a j + n j := by exact_mod_cast this.2
    simp only [toZ]
    omega
  · intro h
    obtain ⟨y, rfl⟩ := exists_toZ (x := x) fun j => by
      have h1 := (h j).1
      have := (a j).pos
      simp only [toZ] at h1
      omega
    refine ⟨y, Fintype.mem_piFinset.2 fun j => Finset.mem_Ico.2 ?_, rfl⟩
    have h1 := h j
    simp only [toZ] at h1
    refine ⟨?_, ?_⟩
    · have : (a j : ℕ) ≤ y j := by omega
      exact_mod_cast this
    · have : (y j : ℕ) < a j + n j := by omega
      exact_mod_cast this

theorem proportion_image {X Y : Type*} [DecidableEq Y] {φ : X → Y} (hφ : Function.Injective φ) (U : Set X)
    (B : Finset X) : proportion (φ '' U) (B.image φ) = proportion U B := by
  unfold proportion
  rw [card_image_of_injective _ hφ, filter_image, card_image_of_injective _ hφ]
  simp only [hφ.mem_set_image]

theorem box_nonempty (a n : κ → ℕ+) : (box a n).Nonempty :=
  ⟨a, Fintype.mem_piFinset.2 fun _ => Finset.mem_Ico.2 ⟨le_rfl, PNat.lt_add_right _ _⟩⟩

theorem bddAbove_proportion (U : Set (κ → ℕ+)) (L : ℕ+) : BddAbove (Set.range
    fun p : {p : (κ → ℕ+) × (κ → ℕ+) // ∀ j, L ≤ p.2 j} => proportion U (box p.1.1 p.1.2)) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact proportion_le_one _ _⟩

theorem bddBelow_sup (U : Set (κ → ℕ+)) : BddBelow (Set.range fun L : ℕ+ =>
    ⨆ p : {p : (κ → ℕ+) × (κ → ℕ+) // ∀ j, L ≤ p.2 j}, proportion U (box p.1.1 p.1.2)) :=
  ⟨0, by rintro _ ⟨L, rfl⟩; exact Real.iSup_nonneg fun p => proportion_nonneg _ _⟩

/-- A set of upper Banach density at least `c` has mass at least `c` for some invariant mean. -/
theorem exists_mean_of_le {U : Set (κ → ℕ+)} {c : ℝ} (h : c ≤ upperBanachDensity U) :
    ∃ M : Mean (κ → ℤ), M.Inv ∧ Far M ∧ c ≤ M.mass (toZ '' U) := by
  have h1 : ∀ L : ℕ, ∃ a n : κ → ℕ+, (∀ j, L + 1 ≤ (n j : ℕ)) ∧
      c - 1 / ((L : ℝ) + 1) < proportion U (box a n) := by
    intro L
    have h2 : c - 1 / ((L : ℝ) + 1) <
        ⨆ p : {p : (κ → ℕ+) × (κ → ℕ+) // ∀ j, L.succPNat ≤ p.2 j},
          proportion U (box p.1.1 p.1.2) := by
      refine lt_of_lt_of_le ?_ (h.trans (ciInf_le (bddBelow_sup U) L.succPNat))
      have : (0 : ℝ) < 1 / ((L : ℝ) + 1) := by positivity
      linarith
    have : Nonempty {p : (κ → ℕ+) × (κ → ℕ+) // ∀ j, L.succPNat ≤ p.2 j} :=
      ⟨⟨(fun _ => 1, fun _ => L.succPNat), fun _ => le_rfl⟩⟩
    obtain ⟨⟨⟨a, n⟩, hn⟩, hp⟩ := exists_lt_of_lt_ciSup h2
    exact ⟨a, n, fun j => hn j, hp⟩
  choose a n hn hp using h1
  let b : Boxes κ := ⟨fun L => toZ (a L), fun L j => n L j, hn⟩
  refine ⟨b.mean, b.inv_mean, b.far_mean fun L j => Int.natCast_nonneg _, b.le_mass fun L => ?_⟩
  have h3 : b.B L = (box (a L) (n L)).image toZ := (image_box _ _).symm
  rw [h3, proportion_image toZ_injective]
  exact (hp L).le

/-- A set that has mass at least `c` for some invariant mean has upper Banach density at least
`c`. -/
theorem le_of_mean {U : Set (κ → ℕ+)} {c : ℝ} {M : Mean (κ → ℤ)} (hM : M.Inv) (hF : Far M)
    (h : c ≤ M.mass (toZ '' U)) : c ≤ upperBanachDensity U := by
  refine le_ciInf fun L => le_of_forall_lt fun c' hc' => ?_
  let B : Finset (κ → ℕ+) := box (fun _ => 1) fun _ => L
  have hB : (0 : ℝ) < #B := by exact_mod_cast card_pos.2 (box_nonempty _ _)
  let g : (κ → ℤ) → ℝ := fun x => (∑ y ∈ B, ind (toZ '' U) (x + toZ y)) * (1 / #B)
  have hgb : Bd g := (Bd.sum fun y _ => (Bd.ind _).comp fun x => x + toZ y).mul (Bd.const _)
  have hg : M.val g = M.mass (toZ '' U) := by
    have h1 : ∀ y : κ → ℕ+, Bd fun x : κ → ℤ => ind (toZ '' U) (x + toZ y) :=
      fun y => (Bd.ind _).comp fun x => x + toZ y
    have h2 : g = fun x => (1 / #B : ℝ) * ∑ y ∈ B, ind (toZ '' U) (x + toZ y) :=
      funext fun x => mul_comm _ _
    rw [h2, M.smul _ (Bd.sum fun y _ => h1 y), M.sum _ h1, sum_congr rfl fun y _ =>
      hM (toZ y) (Bd.ind _), sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hB.ne',
      one_mul]
    rfl
  -- some large point gives a good box
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (sum_nonneg fun y _ => ind_nonneg _ _) (by positivity)
  obtain ⟨x, hx⟩ : ∃ x, c' < g x - (ind {x : κ → ℤ | ∀ j, 0 < x j}ᶜ x) * (|c'| + 1 + #B) := by
    refine M.exists_ge (hgb.sub ((Bd.ind _).mul (Bd.const _))) ?_
    have h1 : M.val (fun x => ind {x : κ → ℤ | ∀ j, 0 < x j}ᶜ x * (|c'| + 1 + #B)) = 0 := by
      have h2 := M.smul (|c'| + 1 + #B) (Bd.ind {x : κ → ℤ | ∀ j, 0 < x j}ᶜ)
      have h3 : M.val (ind {x : κ → ℤ | ∀ j, 0 < x j}ᶜ) = 0 := by
        have := M.mass_compl {x : κ → ℤ | ∀ j, 0 < x j}
        rw [hF 0, sub_self] at this
        exact this
      rw [h3, mul_zero] at h2
      rw [← h2]
      exact congrArg _ (funext fun x => mul_comm _ _)
    rw [M.sub hgb ((Bd.ind _).mul (Bd.const _)), h1, sub_zero, hg]
    exact lt_of_lt_of_le hc' h
  have hx0 : ∀ j, 0 < x j := by
    by_contra hcon
    rw [ind_of_mem (A := {x : κ → ℤ | ∀ j, 0 < x j}ᶜ) hcon, one_mul] at hx
    have h1 : g x ≤ 1 := by
      simp only [g]
      rw [mul_one_div, div_le_one hB]
      exact (sum_le_sum fun y _ => ind_le_one _ _).trans (by simp)
    have := neg_abs_le c'
    linarith
  rw [ind_of_notMem fun h : x ∈ {x : κ → ℤ | ∀ j, 0 < x j}ᶜ => h hx0, zero_mul, sub_zero] at hx
  obtain ⟨u, rfl⟩ := exists_toZ hx0
  refine lt_of_lt_of_le hx (le_ciSup_of_le (bddAbove_proportion U L)
    ⟨(u + fun _ => 1, fun _ => L), fun _ => le_rfl⟩ (le_of_eq ?_))
  have h1 : box (u + fun _ => 1) (fun _ => L) = B.map (addLeftEmbedding u) := by
    ext y
    simp only [Finset.mem_map, box, B, Fintype.mem_piFinset, Finset.mem_Ico, Pi.add_apply]
    constructor
    · intro hy
      have h2 : ∀ j, u j < y j := fun j => lt_of_lt_of_le (PNat.lt_add_right _ _) (hy j).1
      refine ⟨fun j => y j - u j, fun j => ⟨one_le, ?_⟩, funext fun j => ?_⟩
      · have h3 := (hy j).2
        rw [← PNat.add_sub_of_lt (h2 j), add_assoc] at h3
        exact lt_of_add_lt_add_left h3
      · exact PNat.add_sub_of_lt (h2 j)
    · rintro ⟨z, hz, rfl⟩ j
      refine ⟨add_le_add_right (hz j).1 _, ?_⟩
      change u j + z j < _
      rw [add_assoc]
      exact add_lt_add_right (hz j).2 _
  rw [proportion_eq, h1, card_map, sum_map]
  simp only [g]
  rw [mul_one_div]
  congr 1
  refine sum_congr rfl fun y _ => ind_congr ?_
  have h2 : toZ u + toZ y = toZ (addLeftEmbedding u y) := funext fun j => by simp [toZ]
  rw [h2, toZ_injective.mem_set_image]

theorem density_pos_iff {U : Set (κ → ℕ+)} : 0 < upperBanachDensity U ↔
    ∃ M : Mean (κ → ℤ), M.Inv ∧ Far M ∧ 0 < M.mass (toZ '' U) := by
  constructor
  · intro h
    obtain ⟨M, h1, h2, h3⟩ := exists_mean_of_le (le_refl (upperBanachDensity U))
    exact ⟨M, h1, h2, h.trans_le h3⟩
  · rintro ⟨M, h1, h2, h3⟩
    exact h3.trans_le (le_of_mean h1 h2 le_rfl)

end HindmanStraussDensityJ
