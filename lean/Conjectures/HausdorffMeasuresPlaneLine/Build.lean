import Conjectures.HausdorffMeasuresPlaneLine.Choice

/-!
# Existence of the construction

The data of the construction are chosen level by level. The families of blocks are supplied by an
oracle that provides suitable families with arbitrarily small blocks.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

/-- The data of one level. -/
structure Stage (i : ℕ) where
  /-- order of the squares -/
  n : ℕ
  /-- family of blocks -/
  F : Fam
  /-- mass of a node -/
  w : ℝ
  /-- bound for the next scale -/
  b : ℝ
  valid : F.Valid n ((1 / 2) ^ i * (1 / 4) ^ n)
  w_pos : 0 < w
  w_le : w ≤ F.m
  le_w : (1 - (1 / 2) ^ i) * F.m ≤ w
  b_pos : 0 < b

/-- The first level: the unit square without blocks. -/
def stage0 : Stage 0 where
  n := 0
  F := ⟨0, fun _ => ∅, 1⟩
  w := 1
  b := 1
  valid := by
    have h : ∀ c, ar (cell 0 c \ ⋃ p ∈ Finset.range 0, (∅ : Set ℂ)) = 1 := fun c => by
      simp [ar_cell]
    exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), one_pos,
      fun c _ => by rw [h]; norm_num, fun c _ => by rw [h]; linarith [Real.pi_lt_four]⟩
  w_pos := one_pos
  w_le := le_rfl
  le_w := by norm_num
  b_pos := one_pos

/-- The relations between two consecutive levels. -/
structure Link {ι : Type*} (T : ι → Test) (i : ℕ) (s : Stage i) (s' : Stage (i + 1)) where
  /-- increment of the order -/
  d : ℕ
  /-- labelling -/
  sh : ℕ × ℕ → ℕ → ℕ
  /-- branching number -/
  N : ℕ
  /-- scale -/
  θ : ℝ
  /-- error -/
  γ : ℝ
  d_pos : 0 < d
  n_succ : s'.n = s.n + d
  bal : Balanced s.F s.n d sh ((1 / 4) ^ (i + 1))
  N_pos : 0 < N
  w_succ : s'.w * N = s.w
  m_succ_le : s'.F.m ≤ (1 / 2) ^ (i + 1) * s.w
  θ_pos : 0 < θ
  θ_le_b : θ ≤ s.b
  b_eq : s'.b = θ
  θ_le : θ ≤ (1 / 2) ^ i
  θ_small : ∀ t, (T t).C * (2 * θ) ^ (T t).α ≤ (1 / 4) ^ i * (Real.pi / 4 * s.F.m ^ 2)
  γ_pos : 0 < γ
  γ_le : ∀ t, γ ≤ (1 / 2) ^ i * θ ^ (T t).α
  w_small : 2 ^ 4 ^ s'.n * s'.w ≤ (1 / 2) ^ i * γ ^ 2
  split : ∑ st ∈ cells s.n ×ˢ Finset.range (s.F.K + 1), defect s'.n (s.F.pc s.n st) ≤ (1 / 2) ^ i
  approx : ∀ t, ∃ B, MeasurableSet B ∧ ar (unitSq ∩ B) ≤ (1 / 2) ^ i * γ ∧
    ∀ V : Set ℂ, ∃ J ⊆ cells s'.n,
      (T t).f ⁻¹' V ∩ (T t).Y ⊆ (⋃ c ∈ J, cell s'.n c) ∪ B ∧
      ∀ x ∈ ⋃ c ∈ J, cell s'.n c, x ∈ B ∨
        (x ∈ (T t).Y ∧ ∃ v ∈ V, dist ((T t).f x) v ≤ (1 / 2) ^ i * θ)

/-- One step of the construction. -/
theorem exists_link {ι : Type*} [Finite ι] (T : ι → Test) (Good : ℕ → ℕ → Fam → Prop) (n₀ : ℕ)
    (oracle : ∀ i ≥ 1, ∀ n ≥ n₀, ∀ δ > 0, ∃ F : Fam, F.Valid n ((1 / 2) ^ i * (1 / 4) ^ n) ∧
      F.m ≤ δ ∧ Good i n F) (i : ℕ) (s : Stage i) :
    ∃ s' : Stage (i + 1), Nonempty (Link T i s s') ∧ Good (i + 1) s'.n s'.F ∧ n₀ ≤ s'.n := by
  have hm := s.valid.m_pos
  have hp : (0 : ℝ) < (1 / 2) ^ i := by positivity
  -- the scale
  obtain ⟨θ, hθ0, hθb, hθ1, hθs⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ s.b ∧ θ ≤ (1 / 2) ^ i ∧
      ∀ t, (T t).C * (2 * θ) ^ (T t).α ≤ (1 / 4) ^ i * (Real.pi / 4 * s.F.m ^ 2) := by
    have h1 : ∀ t, ∀ᶠ θ in 𝓝[>] (0 : ℝ),
        (T t).C * (2 * θ) ^ (T t).α ≤ (1 / 4) ^ i * (Real.pi / 4 * s.F.m ^ 2) := by
      intro t
      have h2 : Tendsto (fun θ : ℝ => (T t).C * (2 * θ) ^ (T t).α) (𝓝 0) (𝓝 0) := by
        have h3 : Continuous fun θ : ℝ => (T t).C * (2 * θ) ^ (T t).α :=
          continuous_const.mul ((Real.continuous_rpow_const (T t).α_pos.le).comp
            (continuous_const.mul continuous_id))
        have := h3.tendsto 0
        simpa [Real.zero_rpow (T t).α_pos.ne'] using this
      have h4 : 0 < (1 / 4 : ℝ) ^ i * (Real.pi / 4 * s.F.m ^ 2) := by positivity
      exact ((h2.eventually (gt_mem_nhds h4)).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
    have h5 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioc 0 (min s.b ((1 / 2) ^ i)) :=
      Ioc_mem_nhdsGT (lt_min s.b_pos hp)
    obtain ⟨θ, h6, h7⟩ := (h5.and (eventually_all.2 h1)).exists
    exact ⟨θ, h6.1, h6.2.trans (min_le_left _ _), h6.2.trans (min_le_right _ _), h7⟩
  -- the error
  obtain ⟨γ, hγ0, hγ⟩ : ∃ γ : ℝ, 0 < γ ∧ ∀ t, γ ≤ (1 / 2) ^ i * θ ^ (T t).α := by
    have h1 : ∀ t, ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ≤ (1 / 2) ^ i * θ ^ (T t).α := fun t =>
      ((gt_mem_nhds (mul_pos hp (Real.rpow_pos_of_pos hθ0 _))).filter_mono
        nhdsWithin_le_nhds).mono fun _ h => h.le
    obtain ⟨γ, h2, h3⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (eventually_all.2 h1)).exists
    exact ⟨γ, h2, h3⟩
  -- the order
  have hadd : Tendsto (fun d => s.n + d) atTop atTop :=
    tendsto_atTop_mono (fun d => Nat.le_add_left d s.n) tendsto_id
  obtain ⟨d, ⟨sh, hsh⟩, hsplit, happ, hd1, hd2⟩ :=
    ((eventually_balanced s.valid (by positivity : (0 : ℝ) < (1 / 4) ^ (i + 1))).and
      ((hadd.eventually (eventually_split s.valid hp)).and
        ((hadd.eventually (eventually_all.2 fun t => eventually_approx (T t) (mul_pos hp hθ0)
          (mul_pos hp hγ0))).and ((eventually_ge_atTop 1).and (eventually_ge_atTop n₀))))).exists
  -- the family
  set δ : ℝ := min ((1 / 2) ^ (i + 1) * s.w) ((1 / 2) ^ i * γ ^ 2 / 2 ^ 4 ^ (s.n + d))
  have hδ : 0 < δ := lt_min (mul_pos (by positivity) s.w_pos) (by positivity)
  obtain ⟨F', hF', hFδ, hG⟩ := oracle (i + 1) (by omega) (s.n + d) (by omega) δ hδ
  have hm' := hF'.m_pos
  have hq : 1 ≤ s.w / F'.m := by
    rw [le_div_iff₀ hm', one_mul]
    refine (hFδ.trans (min_le_left _ _)).trans (mul_le_of_le_one_left s.w_pos.le ?_)
    exact pow_le_one₀ (by norm_num) (by norm_num)
  set N := ⌈s.w / F'.m⌉₊
  have hN1 : s.w / F'.m ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < s.w / F'.m + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN0 : (0 : ℝ) < N := by linarith
  have hw' : s.w / N ≤ F'.m := by
    rw [div_le_iff₀ hN0]; rw [div_le_iff₀ hm'] at hN1; linarith
  have hle : (1 - (1 / 2) ^ (i + 1)) * F'.m ≤ s.w / N := by
    rw [le_div_iff₀ hN0]
    set e : ℝ := (1 / 2) ^ (i + 1)
    have he : 0 < e := by positivity
    have he1 : e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : F'.m ≤ e * s.w := hFδ.trans (min_le_left _ _)
    have h2 : F'.m * N ≤ s.w + F'.m := by
      have := mul_le_mul_of_nonneg_left hN2.le hm'.le
      rwa [mul_add, mul_div_cancel₀ _ hm'.ne', mul_one] at this
    have h3 : 0 ≤ 1 - e := by linarith
    calc (1 - e) * F'.m * N = (1 - e) * (F'.m * N) := by ring
      _ ≤ (1 - e) * (s.w + e * s.w) := mul_le_mul_of_nonneg_left (by linarith) h3
      _ = (1 - e ^ 2) * s.w := by ring
      _ ≤ s.w := mul_le_of_le_one_left s.w_pos.le (by nlinarith)
  refine ⟨⟨s.n + d, F', s.w / N, θ, hF', div_pos s.w_pos hN0, hw', hle, hθ0⟩, ⟨?_⟩, hG,
    hd2.trans (Nat.le_add_left d s.n)⟩
  exact
    { d := d, sh := sh, N := N, θ := θ, γ := γ
      d_pos := hd1
      n_succ := rfl
      bal := hsh
      N_pos := by exact_mod_cast hN0
      w_succ := div_mul_cancel₀ _ hN0.ne'
      m_succ_le := hFδ.trans (min_le_left _ _)
      θ_pos := hθ0
      θ_le_b := hθb
      b_eq := rfl
      θ_le := hθ1
      θ_small := hθs
      γ_pos := hγ0
      γ_le := hγ
      w_small := by
        have h1 : s.w / N ≤ (1 / 2) ^ i * γ ^ 2 / 2 ^ 4 ^ (s.n + d) :=
          (hw'.trans hFδ).trans (min_le_right _ _)
        rwa [le_div_iff₀ (by positivity), mul_comm] at h1
      split := hsplit
      approx := happ }

/-- The construction exists for every oracle of families. -/
theorem exists_sys {ι : Type*} [Finite ι] (T : ι → Test) (Good : ℕ → ℕ → Fam → Prop) (n₀ : ℕ)
    (oracle : ∀ i ≥ 1, ∀ n ≥ n₀, ∀ δ > 0, ∃ F : Fam, F.Valid n ((1 / 2) ^ i * (1 / 4) ^ n) ∧
      F.m ≤ δ ∧ Good i n F) :
    ∃ S : Sys T, ∀ i ≥ 1, Good i (S.n i) (S.F i) ∧ n₀ ≤ S.n i := by
  choose nxt hL hG using fun i (s : Stage i) => exists_link T Good n₀ oracle i s
  let q : ∀ i, Stage i := fun i => Nat.rec stage0 (fun i s => nxt i s) i
  let L : ∀ i, Link T i (q i) (q (i + 1)) := fun i => (hL i (q i)).some
  let C : Core :=
    { n := fun i => (q i).n
      d := fun i => (L i).d
      F := fun i => (q i).F
      sh := fun i => (L i).sh
      n_zero := rfl
      n_succ := fun i => (L i).n_succ
      d_pos := fun i => (L i).d_pos
      valid := fun i => (q i).valid
      K_zero := rfl
      bal := fun i => (L i).bal }
  refine ⟨{ toCore := C
            N := fun i => (L i).N
            w := fun i => (q i).w
            θ := fun i => (L i).θ
            γ := fun i => (L i).γ
            w_zero := rfl
            m_zero := rfl
            N_pos := fun i => (L i).N_pos
            w_succ := fun i => (L i).w_succ
            w_le := fun i => (q i).w_le
            le_w := fun i => (q i).le_w
            m_succ_le := fun i => (L i).m_succ_le
            θ_pos := fun i => (L i).θ_pos
            θ_anti := antitone_nat_of_succ_le fun i =>
              ((L (i + 1)).θ_le_b).trans_eq (L i).b_eq
            θ_le := fun i => (L i).θ_le
            θ_small := fun t i => (L i).θ_small t
            γ_pos := fun i => (L i).γ_pos
            γ_le := fun t i => (L i).γ_le t
            w_small := fun i => (L i).w_small
            split := fun i => (L i).split
            approx := fun t i => (L i).approx t }, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact hG j (q j)

end HausdorffMeasuresPlaneLine
