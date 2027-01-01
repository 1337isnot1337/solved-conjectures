import Conjectures.PythagoreanAverages.PrimeCount
import Mathlib.Data.Pi.Interval

/-!
# Pythagorean averages: the lemma on prime counts

The moving boxes, the good event and the local bound for the joint law of the prime counts.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter Topology

variable {κ : Type*} [DecidableEq κ]

theorem card_Icc_le {ι : Type*} [Fintype ι] [DecidableEq ι] {lo hi : ι → ℤ} {g : ι → ℝ}
    (h0 : ∀ i, lo i ≤ hi i) (h : ∀ i, ((hi i - lo i + 1 : ℤ) : ℝ) ≤ g i) :
    0 < ((Icc lo hi).card : ℝ) ∧ ((Icc lo hi).card : ℝ) ≤ ∏ i, g i := by
  refine ⟨by exact_mod_cast card_pos.mpr (nonempty_Icc.mpr h0), ?_⟩
  rw [Pi.card_Icc, Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => le_trans (le_of_eq ?_) (h i)
  rw [Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by linarith [h0 i])]
  push_cast; ring

/-- The ends of the box around a center. -/
def boxLo (m r : ℝ) (E : ℕ) : ℤ := ⌊m - r⌋ - E

/-- The upper end of the box around a center. -/
def boxHi (m r : ℝ) (E : ℕ) : ℤ := ⌈m + r⌉ + E

theorem box_length_ge (m r : ℝ) (E : ℕ) : 2 * r ≤ ((boxHi m r E - boxLo m r E : ℤ) : ℝ) := by
  unfold boxHi boxLo
  push_cast
  linarith [Int.floor_le (m - r), Int.le_ceil (m + r), (Nat.cast_nonneg E : (0 : ℝ) ≤ E)]

theorem box_length_le (m r : ℝ) (E : ℕ) :
    ((boxHi m r E - boxLo m r E + 1 : ℤ) : ℝ) ≤ 2 * r + (2 * E + 3) := by
  unfold boxHi boxLo
  push_cast
  linarith [Int.sub_one_lt_floor (m - r), Int.ceil_lt_add_one (m + r)]

theorem mem_box_of_near {m r : ℝ} {E : ℕ} {a l : ℤ} (h1 : |a - l| ≤ E) (h2 : |(l : ℝ) - m| ≤ r) :
    boxLo m r E ≤ a ∧ a ≤ boxHi m r E := by
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  have h5 : ⌊m - r⌋ ≤ l := by
    have h : ((⌊m - r⌋ : ℤ) : ℝ) ≤ l := (Int.floor_le (m - r)).trans (by linarith)
    exact_mod_cast h
  have h6 : l ≤ ⌈m + r⌉ := by
    have h : (l : ℝ) ≤ ((⌈m + r⌉ : ℤ) : ℝ) :=
      (show (l : ℝ) ≤ m + r by linarith).trans (Int.le_ceil (m + r))
    exact_mod_cast h
  unfold boxLo boxHi
  constructor <;> omega

open scoped Classical in
/-- **The lemma on prime counts.**  The primes are divided into finitely many classes by `cls`.
For either row, and for every `ε > 0`, there are integer boxes for the differences `a` and `b` of
the counts in the classes of divergent reciprocal sum, all of whose side lengths tend to infinity,
a finite set `D` for the differences in the remaining classes, and a constant `C`, such that for
all large `N` there is a set `G` of points of the triangle, of proportion at least `1 - ε`, on
which the counts lie in these sets, and every joint value of `(a, b)` is taken on `G` by a
proportion of at most `C / (|U_N| |V_N|)` of the points. -/
theorem prime_count_bound [Fintype κ] (cls : ℕ → κ) {q : Fin 3 → Quad} {c : ℕ} (hq : IsRow q c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (lo hi lo' hi' : ℕ → {i // Divergent cls i} → ℤ)
      (D : Finset ({i // ¬ Divergent cls i} → ℤ)) (C : ℝ),
      (∀ i, Tendsto (fun N => hi N i - lo N i) atTop atTop) ∧
      (∀ i, Tendsto (fun N => hi' N i - lo' N i) atTop atTop) ∧
      ∀ᶠ N in atTop, ∃ G ⊆ tri c N,
        1 - ε ≤ (G.card : ℝ) / (tri c N).card ∧
        (∀ x ∈ G, (fun i => countDiff q cls 0 x i.1) ∈ Icc (lo N) (hi N) ∧
          (fun i => countDiff q cls 1 x i.1) ∈ Icc (lo' N) (hi' N) ∧
          (fun i => countDiff q cls 0 x i.1) ∈ D ∧ (fun i => countDiff q cls 1 x i.1) ∈ D) ∧
        ∀ u v : {i // Divergent cls i} → ℤ,
          ((G.filter fun x => (∀ i, countDiff q cls 0 x i.1 = u i) ∧
            ∀ i, countDiff q cls 1 x i.1 = v i).card : ℝ) / (tri c N).card ≤
              C / ((Icc (lo N) (hi N)).card * (Icc (lo' N) (hi' N)).card) := by
  have hinj := hq.injective
  have hc := hq.slope_le
  have hc2 := hq.le_two
  have h0 : q 0 ≠ .add := hq.ne_add (by decide)
  have h1 : q 1 ≠ .add := hq.ne_add (by decide)
  set ε₁ := ε / 64 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  -- the constants
  obtain ⟨M, hM28, hM13⟩ : ∃ M : ℕ, 28 ≤ M ∧ 13 / (M : ℝ) ≤ ε₁ := by
    obtain ⟨M, hM⟩ := exists_nat_ge (13 / ε₁)
    refine ⟨max M 28, le_max_right _ _, ?_⟩
    have h2 : (0 : ℝ) < (max M 28 : ℕ) := by exact_mod_cast (by omega : 0 < max M 28)
    rw [div_le_iff₀ h2]
    have h3 : 13 / ε₁ ≤ ((max M 28 : ℕ) : ℝ) := hM.trans (by exact_mod_cast le_max_left _ _)
    rw [div_le_iff₀ hε₁0] at h3
    linarith
  obtain ⟨θ, hθ0, hθ, hscale⟩ := exists_scale hinj (M := M) (by omega) hε₁0
  obtain ⟨k, hk⟩ := exists_valuation_bound q hc M hε₁0
  obtain ⟨E, hE⟩ := exists_nat_ge (((M + 1) * (2 * k) : ℕ) + 6 / θ)
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set K := Real.sqrt (480 * (n + 1) / ε₁) with hK
  have hK0 : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hK2 : n * (2 * (240 / K ^ 2)) ≤ ε₁ := by
    rw [hK, Real.sq_sqrt (by positivity)]
    have : n * (2 * (240 / (480 * (n + 1) / ε₁))) = ε₁ * (n / (n + 1)) := by field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right hε₁0.le (by rw [div_le_one (by positivity)]; linarith)
  let S : ℕ → Finset ℕ := fun N => primesIn M (scale θ N)
  let lam : ℕ → κ → ℝ := fun N i => mass cls (S N) i
  have hlam0 : ∀ N i, 0 ≤ lam N i := fun N i => mass_nonneg cls _ i
  let rad : ℕ → κ → ℝ := fun N i => K * Real.sqrt (lam N i + 1)
  let ctr : ℕ → (Fin 4 → ℤ) → κ → ℝ := fun N e i => center q cls (S N) e i
  have hlamI : ∀ i : {i // Divergent cls i}, Tendsto (fun N => lam N i.1) atTop atTop := fun i =>
    (tendsto_mass i.2 M).comp (tendsto_scale hθ0)
  have hradI : ∀ i : {i // Divergent cls i}, Tendsto (fun N => 2 * rad N i.1) atTop atTop :=
    fun i => ((Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1
      (hlamI i))).const_mul_atTop hK0).const_mul_atTop two_pos
  have hlen : ∀ (e : Fin 4 → ℤ) (i : {i // Divergent cls i}), Tendsto (fun N =>
      boxHi (ctr N e i.1) (rad N i.1) E - boxLo (ctr N e i.1) (rad N i.1) E) atTop atTop :=
    fun e i => tendsto_intCast_atTop_iff.mp
      (tendsto_atTop_mono (fun N => box_length_ge _ _ E) (hradI i))
  -- the bound for the classes of finite reciprocal sum
  obtain ⟨Λ, hΛ0, hΛ⟩ : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ N, ∀ i : {i // ¬ Divergent cls i}, lam N i.1 ≤ Λ := by
    have hnn : ∀ i : κ, 0 ≤ ∑' p : Nat.Primes, if cls p = i then 1 / ((p : ℕ) : ℝ) else 0 :=
      fun i => tsum_nonneg fun p => by split_ifs <;> positivity
    refine ⟨∑ i : κ, ∑' p : Nat.Primes, if cls p = i then 1 / ((p : ℕ) : ℝ) else 0,
      sum_nonneg fun i _ => hnn i, fun N i => ?_⟩
    exact (mass_le_tsum (not_not.mp i.2) M _).trans
      (single_le_sum (f := fun i : κ => ∑' p : Nat.Primes,
        if cls p = i then 1 / ((p : ℕ) : ℝ) else 0) (fun i _ => hnn i) (mem_univ i.1))
  obtain ⟨B, hB⟩ := exists_nat_ge (E + (12 * Λ + K * Real.sqrt (Λ + 1)))
  set W : ℝ := ((Icc (fun _ : {i // Divergent cls i} => -(E : ℤ)) fun _ => (E : ℤ)).card : ℝ)
    with hW
  set C₀ : ℝ := 2 * K + (2 * E + 3) with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  refine ⟨fun N i => boxLo (ctr N aexp i.1) (rad N i.1) E,
    fun N i => boxHi (ctr N aexp i.1) (rad N i.1) E,
    fun N i => boxLo (ctr N bexp i.1) (rad N i.1) E,
    fun N i => boxHi (ctr N bexp i.1) (rad N i.1) E,
    Icc (fun _ => -(B : ℤ)) fun _ => (B : ℤ),
    64 * W ^ 2 * (4 * C₀ ^ 2) ^ Fintype.card {i // Divergent cls i}, hlen aexp, hlen bexp, ?_⟩
  have hlam1 : ∀ᶠ N in atTop, ∀ i : {i // Divergent cls i}, 1 ≤ lam N i.1 :=
    eventually_all.mpr fun i => (hlamI i).eventually_ge_atTop 1
  filter_upwards [hscale, hk, hlam1, large_factors_le hθ0,
    (tendsto_scale hθ0).eventually_ge_atTop M, eventually_ge_atTop 6]
    with N hN1 hN2 hN3 hN4 hN5 hN6
  obtain ⟨R, hR2, hR5, hRlog, hRcnt⟩ := hN1
  have hYN : scale θ N ^ 4 ≤ N := scale_pow_le 4 (by push_cast; linarith) (by omega)
  have hYN1 : scale θ N ≤ N := by
    have := scale_pow_le (θ := θ) 1 (by push_cast; linarith) (show 1 ≤ N by omega)
    simpa using this
  have hYN2 : scale θ N ^ 2 ≤ N :=
    scale_pow_le 2 (by push_cast; linarith) (by omega)
  have hYX : scale θ N ≤ 2 * N ^ 2 := hYN1.trans (by nlinarith)
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have htri : (N : ℝ) ^ 2 ≤ 16 * (tri c N).card := by exact_mod_cast card_tri_ge hc2 hN6
  have htri0 : (0 : ℝ) < (tri c N).card := by linarith
  have ha1 : ∀ j, |aexp j| ≤ 1 := by decide
  have hb1 : ∀ j, |bexp j| ≤ 1 := by decide
  let Dev : (Fin 4 → ℤ) → κ → ℕ × ℕ → Prop := fun e i x => rad N i <
    |(labelSum cls (S N) e i (pat q (S N) x) : ℝ) - ctr N e i|
  have hdev : ∀ e : Fin 4 → ℤ, (∀ j, |e j| ≤ 1) → e 0 = 0 → ∀ i,
      cnt (box N) (Dev e i) ≤ 240 / K ^ 2 * (N : ℝ) ^ 2 := fun e he he0 i =>
    cnt_deviation_le hinj cls (by omega) hYN he he0 i hK0
  let Bad : ℕ × ℕ → Prop := fun x => SieveBad q M (scale θ N) x ∨ R < labelled q (S N) x ∨
    SmallBad q M k x ∨ ∃ i ∈ (univ : Finset κ), Dev aexp i x ∨ Dev bexp i x
  have hBad : cnt (tri c N) Bad ≤ 4 * ε₁ * (N : ℝ) ^ 2 := by
    have hsub := tri_subset_box c N
    have s1 : cnt (tri c N) (SieveBad q M (scale θ N)) ≤ ε₁ * (N : ℝ) ^ 2 := by
      refine (cnt_mono hsub fun _ _ h => h).trans ((cnt_bad_le q (by omega) hYN2).trans ?_)
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hM13 hNpos.le
    have s2 : cnt (tri c N) (fun x => R < labelled q (S N) x) ≤ ε₁ * (N : ℝ) ^ 2 :=
      (cnt_mono hsub fun _ _ h => h).trans hRcnt
    have s4 : cnt (tri c N) (fun x => ∃ i ∈ (univ : Finset κ), Dev aexp i x ∨ Dev bexp i x) ≤
        ε₁ * (N : ℝ) ^ 2 := by
      refine (cnt_exists_le _ _ _).trans ((sum_le_sum fun i _ => (cnt_or_le _ _ _).trans
        (add_le_add ((cnt_mono hsub fun _ _ h => h).trans (hdev aexp ha1 rfl i))
          ((cnt_mono hsub fun _ _ h => h).trans (hdev bexp hb1 rfl i)))).trans ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hK2 hNpos.le)
      ring
    have t1 := cnt_or_le (tri c N) (SieveBad q M (scale θ N)) fun x => R < labelled q (S N) x ∨
      SmallBad q M k x ∨ ∃ i ∈ (univ : Finset κ), Dev aexp i x ∨ Dev bexp i x
    have t2 := cnt_or_le (tri c N) (fun x => R < labelled q (S N) x) fun x =>
      SmallBad q M k x ∨ ∃ i ∈ (univ : Finset κ), Dev aexp i x ∨ Dev bexp i x
    have t3 := cnt_or_le (tri c N) (SmallBad q M k) fun x =>
      ∃ i ∈ (univ : Finset κ), Dev aexp i x ∨ Dev bexp i x
    change cnt (tri c N) (fun x => SieveBad q M (scale θ N) x ∨ R < labelled q (S N) x ∨
      SmallBad q M k x ∨ ∃ i ∈ (univ : Finset κ), Dev aexp i x ∨ Dev bexp i x) ≤ _
    linarith
  set G := (tri c N).filter fun x => ¬ Bad x with hG
  have hnear : ∀ x ∈ G, ∀ i, |countDiff q cls 0 x i - labelSum cls (S N) aexp i (pat q (S N) x)| ≤ E ∧
      |countDiff q cls 1 x i - labelSum cls (S N) bexp i (pat q (S N) x)| ≤ E := by
    intro x hx i
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    have hx3 : ¬ SieveBad q M (scale θ N) x := fun h => hx2 (Or.inl h)
    have hx4 : ¬ SmallBad q M k x := fun h => hx2 (Or.inr (Or.inr (Or.inl h)))
    exact ⟨countDiff_near hinj cls hc (by omega) hN5 hYX hx1 hx3 hx4 (fun a => hN4 a _) hE i aexp_eq,
      countDiff_near hinj cls hc (by omega) hN5 hYX hx1 hx3 hx4 (fun a => hN4 a _) hE i bexp_eq⟩
  have hnodev : ∀ x ∈ G, ∀ i, |(labelSum cls (S N) aexp i (pat q (S N) x) : ℝ) - ctr N aexp i| ≤
      rad N i ∧ |(labelSum cls (S N) bexp i (pat q (S N) x) : ℝ) - ctr N bexp i| ≤ rad N i := by
    intro x hx i
    have hx2 := (mem_filter.mp hx).2
    exact ⟨not_lt.mp fun h => hx2 (Or.inr (Or.inr (Or.inr ⟨i, mem_univ _, Or.inl h⟩))),
      not_lt.mp fun h => hx2 (Or.inr (Or.inr (Or.inr ⟨i, mem_univ _, Or.inr h⟩)))⟩
  refine ⟨G, filter_subset _ _, ?_, fun x hx => ⟨?_, ?_, ?_, ?_⟩, fun u v => ?_⟩
  · rw [le_div_iff₀ htri0]
    have h2 : (G.card : ℝ) + cnt (tri c N) Bad = (tri c N).card := by
      unfold cnt
      rw [hG, add_comm]
      exact_mod_cast card_filter_add_card_filter_not (s := tri c N) Bad
    have h3 : 4 * ε₁ * (N : ℝ) ^ 2 ≤ 4 * ε₁ * (16 * (tri c N).card) := by gcongr
    have h4 : 4 * ε₁ * (16 * (tri c N).card) = ε * (tri c N).card := by rw [hε₁]; ring
    linarith
  · exact mem_Icc.mpr ⟨fun i => (mem_box_of_near (hnear x hx i.1).1 (hnodev x hx i.1).1).1,
      fun i => (mem_box_of_near (hnear x hx i.1).1 (hnodev x hx i.1).1).2⟩
  · exact mem_Icc.mpr ⟨fun i => (mem_box_of_near (hnear x hx i.1).2 (hnodev x hx i.1).2).1,
      fun i => (mem_box_of_near (hnear x hx i.1).2 (hnodev x hx i.1).2).2⟩
  all_goals try
    have key : ∀ (e : Fin 4 → ℤ), (∀ j, |e j| ≤ 1) → e 0 = 0 → ∀ (a : ℤ)
        (i : {i // ¬ Divergent cls i}),
        |a - labelSum cls (S N) e i.1 (pat q (S N) x)| ≤ E →
        |(labelSum cls (S N) e i.1 (pat q (S N) x) : ℝ) - ctr N e i.1| ≤ rad N i.1 →
        -(B : ℤ) ≤ a ∧ a ≤ B := by
      intro e he he0 a i h2 h3
      have h4 := abs_center_le hinj cls (M := M) (Y := scale θ N) (by omega) he he0 i.1
      have h5 := hΛ N i
      have h6 : rad N i.1 ≤ K * Real.sqrt (Λ + 1) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hK0.le
      have h7 : |(a : ℝ) - labelSum cls (S N) e i.1 (pat q (S N) x)| ≤ E := by exact_mod_cast h2
      have h8 : |ctr N e i.1| ≤ 12 * Λ := h4.trans (by linarith)
      have h9 : |(a : ℝ)| ≤ B := by
        rw [abs_le] at h3 h7 h8 ⊢
        constructor <;> linarith
      have h10 : |a| ≤ (B : ℤ) := by exact_mod_cast h9
      exact abs_le.mp h10
  · exact mem_Icc.mpr ⟨fun i => (key aexp ha1 rfl _ i (hnear x hx i.1).1 (hnodev x hx i.1).1).1,
      fun i => (key aexp ha1 rfl _ i (hnear x hx i.1).1 (hnodev x hx i.1).1).2⟩
  · exact mem_Icc.mpr ⟨fun i => (key bexp hb1 rfl _ i (hnear x hx i.1).2 (hnodev x hx i.1).2).1,
      fun i => (key bexp hb1 rfl _ i (hnear x hx i.1).2 (hnodev x hx i.1).2).2⟩
  · -- the local bound
    set P := Icc (fun _ : {i // Divergent cls i} => -(E : ℤ)) fun _ => (E : ℤ) with hP
    let Ev : ({i // Divergent cls i} → ℤ) × ({i // Divergent cls i} → ℤ) → (S N → Fin 4) → Prop :=
      fun d z => (∀ i : {i // Divergent cls i}, labelSum cls (S N) aexp i.1 z = u i - d.1 i) ∧
        ∀ i : {i // Divergent cls i}, labelSum cls (S N) bexp i.1 z = v i - d.2 i
    set Q := ∏ i : {i // Divergent cls i}, (Real.pi / (2 * lam N i.1)) with hQ
    have hS : ∀ p ∈ S N, p.Prime ∧ 29 ≤ p := fun p hp => by
      have := mem_primesIn.mp hp; exact ⟨this.1, by omega⟩
    have h2 : ∀ d, cnt ((box N).filter fun x => labelled q (S N) x ≤ R)
        (fun x => Ev d (pat q (S N) x)) ≤ 4 * (N : ℝ) ^ 2 * Q := by
      intro d
      have h3 := sum_pattern_le hinj (fun p hp => (hS p hp).1) (fun p hp => (hS p hp).2) hR2 hR5
        hRlog (Φ := fun z => if Ev d z then 1 else 0) (fun z => by split_ifs <;> norm_num)
      rw [sum_boole] at h3
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact atom_le hinj h0 h1 hS cls Subtype.val_injective
        (fun i => lt_of_lt_of_le one_pos (hN3 i)) _ _
    have h3 : ((G.filter fun x => (∀ i : {i // Divergent cls i}, countDiff q cls 0 x i.1 = u i) ∧
        ∀ i : {i // Divergent cls i}, countDiff q cls 1 x i.1 = v i).card : ℝ) ≤
        W ^ 2 * (4 * (N : ℝ) ^ 2 * Q) := by
      have h4 : cnt G (fun x => (∀ i : {i // Divergent cls i}, countDiff q cls 0 x i.1 = u i) ∧
          ∀ i : {i // Divergent cls i}, countDiff q cls 1 x i.1 = v i) ≤
          cnt ((box N).filter fun x => labelled q (S N) x ≤ R)
            fun x => ∃ d ∈ P ×ˢ P, Ev d (pat q (S N) x) := by
        refine cnt_mono (fun x hx => ?_) fun x hx h => ?_
        · obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨tri_subset_box c N hx1,
            not_lt.mp fun h => hx2 (Or.inr (Or.inl h))⟩
        · have h5 := hnear x hx
          refine ⟨(fun i => countDiff q cls 0 x i.1 - labelSum cls (S N) aexp i.1 (pat q (S N) x),
            fun i => countDiff q cls 1 x i.1 - labelSum cls (S N) bexp i.1 (pat q (S N) x)),
            mem_product.mpr ⟨mem_Icc.mpr ⟨fun i => (abs_le.mp (h5 i.1).1).1,
              fun i => (abs_le.mp (h5 i.1).1).2⟩, mem_Icc.mpr ⟨fun i => (abs_le.mp (h5 i.1).2).1,
              fun i => (abs_le.mp (h5 i.1).2).2⟩⟩, fun i => ?_, fun i => ?_⟩
          · dsimp only; rw [h.1 i]; ring
          · dsimp only; rw [h.2 i]; ring
      refine h4.trans ((cnt_exists_le _ _ _).trans ((sum_le_sum fun d _ => h2 d).trans ?_))
      rw [sum_const, card_product, nsmul_eq_mul]
      push_cast
      rw [hW]
      exact le_of_eq (by ring)
    have hg : ∀ (e : Fin 4 → ℤ) (i : {i // Divergent cls i}),
        ((boxHi (ctr N e i.1) (rad N i.1) E - boxLo (ctr N e i.1) (rad N i.1) E + 1 : ℤ) : ℝ) ≤
          C₀ * Real.sqrt (lam N i.1 + 1) := by
      intro e i
      refine (box_length_le _ _ E).trans ?_
      have h5 : 1 ≤ Real.sqrt (lam N i.1 + 1) := by
        rw [Real.one_le_sqrt]; linarith [hlam0 N i.1]
      have h6 : (2 * (E : ℝ) + 3) * 1 ≤ (2 * E + 3) * Real.sqrt (lam N i.1 + 1) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      have h7 : rad N i.1 = K * Real.sqrt (lam N i.1 + 1) := rfl
      rw [h7, hC₀]; linarith
    have hle : ∀ (e : Fin 4 → ℤ) (i : {i // Divergent cls i}),
        boxLo (ctr N e i.1) (rad N i.1) E ≤ boxHi (ctr N e i.1) (rad N i.1) E := by
      intro e i
      have h5 := box_length_ge (ctr N e i.1) (rad N i.1) E
      have h6 : 0 ≤ rad N i.1 := by positivity
      have h7 : (0 : ℝ) ≤ ((boxHi (ctr N e i.1) (rad N i.1) E -
        boxLo (ctr N e i.1) (rad N i.1) E : ℤ) : ℝ) := by linarith
      have h8 : (0 : ℤ) ≤ boxHi (ctr N e i.1) (rad N i.1) E -
        boxLo (ctr N e i.1) (rad N i.1) E := by exact_mod_cast h7
      linarith
    obtain ⟨u0, u1⟩ := card_Icc_le (hle aexp) (hg aexp)
    obtain ⟨v0, v1⟩ := card_Icc_le (hle bexp) (hg bexp)
    rw [div_le_div_iff₀ htri0 (mul_pos u0 v0)]
    have hQ0 : 0 ≤ Q := prod_nonneg fun i _ => by have := hlam0 N i.1; positivity
    have h5 : Q * (((Icc (fun i : {i // Divergent cls i} => boxLo (ctr N aexp i.1) (rad N i.1) E)
        fun i => boxHi (ctr N aexp i.1) (rad N i.1) E).card : ℝ) *
        (Icc (fun i : {i // Divergent cls i} => boxLo (ctr N bexp i.1) (rad N i.1) E)
        fun i => boxHi (ctr N bexp i.1) (rad N i.1) E).card) ≤
        (4 * C₀ ^ 2) ^ Fintype.card {i // Divergent cls i} := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul u1 v1 v0.le
        (prod_nonneg fun _ _ => by positivity)) hQ0).trans ?_
      rw [hQ, ← prod_mul_distrib, ← prod_mul_distrib, ← card_univ, ← prod_const]
      refine prod_le_prod₀ (fun i _ => by have := hlam0 N i.1; positivity) fun i _ => ?_
      have h6 := hN3 i
      have h7 := Real.pi_le_four
      have h8 : C₀ * Real.sqrt (lam N i.1 + 1) * (C₀ * Real.sqrt (lam N i.1 + 1)) =
          C₀ ^ 2 * (lam N i.1 + 1) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (by linarith), sq]
      rw [h8, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have h9 : lam N i.1 + 1 ≤ 2 * lam N i.1 := by linarith
      calc Real.pi * (C₀ ^ 2 * (lam N i.1 + 1)) ≤ 4 * (C₀ ^ 2 * (2 * lam N i.1)) := by gcongr
        _ = _ := by ring
    have h6 := mul_le_mul_of_nonneg_right h3 (mul_pos u0 v0).le
    refine h6.trans ?_
    have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ W ^ 2 * 4 * (N : ℝ) ^ 2 by positivity)
    have h8 := mul_le_mul_of_nonneg_left htri
      (show 0 ≤ 4 * W ^ 2 * (4 * C₀ ^ 2) ^ Fintype.card {i // Divergent cls i} by positivity)
    linarith

end PythagoreanAverages

end
