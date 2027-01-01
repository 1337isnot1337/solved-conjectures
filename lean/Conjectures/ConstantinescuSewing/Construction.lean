import Conjectures.ConstantinescuSewing.Choice
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The choice of the zigzag

This is the inductive construction of Section 4 of the written proof.
-/

open Set Filter Topology MeasureTheory

namespace ConstantinescuSewing

/-- The cells that are present at the stage `n`. -/
def Js (n : ℕ) : Set ℤ := Ico (-(n : ℤ)) n

lemma Js_mono {n m : ℕ} (h : n ≤ m) : Js n ⊆ Js m := fun k hk => by
  simp only [Js, mem_Ico] at hk ⊢; omega

lemma Js_succ {n : ℕ} {k : ℤ} (hk : k ∈ Js (n + 1) \ Js n) : k = n ∨ k = -n - 1 := by
  simp only [Js, Set.mem_sdiff, mem_Ico, Nat.cast_add, Nat.cast_one] at hk; omega

namespace Data

variable {d d' : Data} {c : ℝ} {J J' : Set ℤ}

/-- The total length of the two gaps with the index `k` in the harmonic measure `θ`. -/
def gl (d : Data) (θ : ℝ → ℝ) (k : ℤ) : ℝ :=
  (θ (d.u (k + 1)) - θ (d.u (k + 1) - d.g k)) + (θ (-1 - d.v k) - θ (-1 - (d.v k + d.g k)))

lemma volume_gap (h : d.Zig) {θ : ℝ → ℝ} (hθ : StrictMono θ) (k : ℤ) :
    volume (θ '' d.gap k) ≤ ENNReal.ofReal (d.gl θ k) := by
  have hg := h.hg k
  have h1 : 0 ≤ θ (d.u (k + 1)) - θ (d.u (k + 1) - d.g k) :=
    sub_nonneg.2 (hθ.monotone (by linarith))
  have h2 : 0 ≤ θ (-1 - d.v k) - θ (-1 - (d.v k + d.g k)) :=
    sub_nonneg.2 (hθ.monotone (by linarith))
  have h3 : ∀ a b, volume (θ '' Ioo a b) ≤ ENNReal.ofReal (θ b - θ a) := fun a b => by
    rw [← Real.volume_Ioo]
    refine measure_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hθ hx.1, hθ hx.2⟩
  rw [gl, ENNReal.ofReal_add h1 h2, gap, image_union]
  exact (measure_union_le _ _).trans (add_le_add (h3 _ _) (h3 _ _))

lemma gap_disj (h : d.Zig) {i k : ℤ} {τ : ℝ} (hi : τ ∈ d.gap i) (hk : τ ∈ d.gap k) : i = k := by
  have key : ∀ {a : ℤ → ℝ}, StrictMono a → ∀ {i k : ℤ} {t : ℝ}, a i < t → t < a (i + 1) →
      a k < t → t < a (k + 1) → i = k := by
    intro a ha i k t h1 h2 h3 h4
    have e1 := ha.lt_iff_lt.1 (h1.trans h4)
    have e2 := ha.lt_iff_lt.1 (h3.trans h2)
    omega
  have hu : ∀ k, d.u k < d.u (k + 1) - d.g k := fun k => by linarith [h.hug k]
  have hv := h.hvg
  have pu : ∀ k, 0 < d.u (k + 1) - d.g k := fun k => (h.hu.pos k).trans (hu k)
  have pv := h.hv.pos
  rcases hi with hi | hi <;> rcases hk with hk | hk
  · exact key h.hu.mono ((hu i).trans hi.1) hi.2 ((hu k).trans hk.1) hk.2
  · linarith [hi.1, pu i, hk.2, pv k]
  · linarith [hk.1, pu k, hi.2, pv i]
  · refine key h.hv.mono (t := -1 - τ) ?_ ?_ ?_ ?_
    · linarith [hi.2]
    · linarith [hi.1, hv i]
    · linarith [hk.2]
    · linarith [hk.1, hv k]

/-- The harmonic measure of a gap that is not yet opened increases with the domain. -/
lemma gl_grow (hc : 0 ≤ c) (h : d.Zig) (hJ : J ⊆ J') {k : ℤ} (hk : k ∉ J') :
    d.gl (ang (d.bX c J)) k ≤ d.gl (ang (d.bX c J')) k := by
  have hg := h.hg k
  refine add_le_add (bX_grow hc h hJ (by linarith) fun i hi τ hτ hτ' => ?_)
    (bX_grow hc h hJ (by linarith) fun i hi τ hτ hτ' => ?_)
  · exact hk (gap_disj h hτ' (Or.inl hτ) ▸ hi.1)
  · exact hk (gap_disj h hτ' (Or.inr hτ) ▸ hi.1)

end Data

open Data

/-- The state of the construction after `n` steps. -/
structure Stage (c : ℝ) (l r l' r' : ℤ → ℝ) (n : ℕ) (x : Data × ℝ) : Prop where
  zig : x.1.Zig
  pos : 0 < x.2
  wu : ∀ k : ℤ, k.natAbs ≤ n + 1 → ∀ a b e, |a - ang (x.1.bX c (Js n)) (x.1.u k)| ≤ x.2 →
    |b - ang (x.1.bX c (Js n)) 0| ≤ x.2 → |e - ang (x.1.bX c (Js n)) (-1)| ≤ x.2 →
    nn a b e ∈ Ioo (l k) (r k)
  wv : ∀ k : ℤ, k.natAbs ≤ n + 1 → ∀ a b e, |a - ang (rf (x.1.bX c (Js n))) (x.1.v k)| ≤ x.2 →
    |b - ang (rf (x.1.bX c (Js n))) 0| ≤ x.2 → |e - ang (rf (x.1.bX c (Js n))) (-1)| ≤ x.2 →
    nn a b e ∈ Ioo (l' k) (r' k)
  safe₀ : ang (x.1.bX c (Js n)) 0 + x.2 < Real.pi / 2
  safe₁ : -(Real.pi / 2) < ang (x.1.bX c (Js n)) (-1) - x.2

/-- The relation between two stages. -/
structure Next (c : ℝ) (n : ℕ) (x y : Data × ℝ) : Prop where
  vert : ∀ k : ℤ, k.natAbs ≤ n + 1 → y.1.u k = x.1.u k ∧ y.1.v k = x.1.v k
  gaps : ∀ k ∈ Js n, y.1.g k = x.1.g k
  half : y.2 ≤ x.2 / 2
  small : y.1.gl (ang (x.1.bX c (Js n))) n + y.1.gl (ang (x.1.bX c (Js n))) (-n - 1) ≤ x.2 / 8
  close : ∀ τ, |ang (y.1.bX c (Js (n + 1))) τ - ang (x.1.bX c (Js n)) τ| ≤ x.2 / 4

variable {c : ℝ} {ξ l r η l' r' : ℤ → ℝ}

/-- All tolerances of finitely many vertices together. -/
lemma exists_tol_fin {X : ℝ → ℝ} (h : StrictMono X) {a : ℤ → ℝ}
    (hw : ∀ k, N X (a k) ∈ Ioo (l k) (r k)) (n : ℕ) :
    ∃ ε > 0, ∀ k : ℤ, k.natAbs ≤ n → ∀ x y z, |x - ang X (a k)| ≤ ε → |y - ang X 0| ≤ ε →
      |z - ang X (-1)| ≤ ε → nn x y z ∈ Ioo (l k) (r k) := by
  choose E hE hE2 using fun k => exists_tol h (hw k)
  have hne : (Finset.Icc (-(n : ℤ)) n).Nonempty := ⟨0, by simp⟩
  refine ⟨(Finset.Icc (-(n : ℤ)) n).inf' hne E, (Finset.lt_inf'_iff _).2 fun k _ => hE k,
    fun k hk x y z hx hy hz => ?_⟩
  have h1 := Finset.inf'_le E (Finset.mem_Icc.2 (by omega) : k ∈ Finset.Icc (-(n : ℤ)) n)
  exact hE2 k x y z (hx.trans h1) (hy.trans h1) (hz.trans h1)

/-- A stage exists if all windows are satisfied. -/
lemma exists_stage (hc : 0 ≤ c) {d : Data} (hd : d.Zig) (n : ℕ)
    (hu : ∀ k, N (d.bX c (Js n)) (d.u k) ∈ Ioo (l k) (r k))
    (hv : ∀ k, N (rf (d.bX c (Js n))) (d.v k) ∈ Ioo (l' k) (r' k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' ≤ ε, Stage c l r l' r' n (d, ε') := by
  have hm := bX_mono (J := Js n) hc hd
  obtain ⟨ε₁, h1, h2⟩ := exists_tol_fin hm hu (n + 1)
  obtain ⟨ε₂, h3, h4⟩ := exists_tol_fin (rf_mono hm) hv (n + 1)
  have s0 := ang_lt (d.bX c (Js n)) 0
  have s1 := lt_ang (d.bX c (Js n)) (-1)
  set A := (Real.pi / 2 - ang (d.bX c (Js n)) 0) / 2
  set B := (ang (d.bX c (Js n)) (-1) + Real.pi / 2) / 2
  have hA : 0 < A := by simp only [A]; linarith
  have hB : 0 < B := by simp only [B]; linarith
  set m := min ε (min (min ε₁ ε₂) (min A B))
  have m0 : m ≤ ε := min_le_left _ _
  have m' : m ≤ min (min ε₁ ε₂) (min A B) := min_le_right _ _
  have m1 : m ≤ ε₁ := (m'.trans (min_le_left _ _)).trans (min_le_left _ _)
  have m2 : m ≤ ε₂ := (m'.trans (min_le_left _ _)).trans (min_le_right _ _)
  have m3 : m ≤ A := (m'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have m4 : m ≤ B := (m'.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨m, m0, hd, lt_min hε (lt_min (lt_min h1 h3) (lt_min hA hB)),
    fun k hk a b e x y z => h2 k hk a b e (x.trans m1) (y.trans m1) (z.trans m1),
    fun k hk a b e x y z => h4 k hk a b e (x.trans m2) (y.trans m2) (z.trans m2), ?_, ?_⟩
  · simp only [A] at m3 hA ⊢; linarith
  · simp only [B] at m4 hB ⊢; linarith

lemma stage_zero (hc : 0 ≤ c) (hT : Tgt ξ l r) (hT' : Tgt η l' r') :
    ∃ x, Stage c l r l' r' 0 x := by
  obtain ⟨d, hd⟩ := exists_zig
  obtain ⟨d', hd', -, -, h1, h2⟩ := rechoose (J := ∅) (A := ∅) hc hT hT' hd
    (by simp) (by simp) (by simp)
  have e : d.bX c ∅ = d'.bX c (Js 0) := by
    have : Js 0 = ∅ := by simp [Js]
    rw [this]; exact bX_congr hd hd' (fun k hk => absurd hk (notMem_empty k))
  rw [e] at h1 h2
  obtain ⟨ε, -, h⟩ := exists_stage hc hd' 0 h1 h2 one_pos
  exact ⟨_, h⟩

lemma stage_succ (hc : 0 ≤ c) (hT : Tgt ξ l r) (hT' : Tgt η l' r') (n : ℕ) (x : Data × ℝ)
    (hx : Stage c l r l' r' n x) : ∃ y, Stage c l r l' r' (n + 1) y ∧ Next c n x y := by
  obtain ⟨d, ε⟩ := x
  obtain ⟨hd, hε, wu, wv, -, -⟩ := hx
  simp only at hd hε wu wv
  set θ := ang (d.bX c (Js n)) with hθ
  have θc : Continuous θ := Real.continuous_arctan.comp (bX_cont hc hd)
  -- the width of the new gaps
  have hsm : ∀ U V, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      θ U - θ (U - γ) + (θ (-1 - V) - θ (-1 - (V + γ))) < ε / 16 := by
    intro U V
    have h1 : Continuous fun γ => θ U - θ (U - γ) + (θ (-1 - V) - θ (-1 - (V + γ))) := by fun_prop
    refine nhdsWithin_le_nhds (h1.continuousAt.eventually (gt_mem_nhds ?_))
    simp only [sub_zero, add_zero, sub_self]; positivity
  have hsg : ∀ k, ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ < d.g k := fun k =>
    nhdsWithin_le_nhds (gt_mem_nhds (hd.hg k))
  have hpos : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < γ := self_mem_nhdsWithin
  obtain ⟨γ, s1, s2, s3, s4, hγ0⟩ := ((hsm (d.u (n + 1)) (d.v n)).and
    ((hsm (d.u (-n - 1 + 1)) (d.v (-n - 1))).and ((hsg n).and ((hsg (-n - 1)).and hpos)))).exists
  set g₁ : ℤ → ℝ := fun k => if k = n ∨ k = -n - 1 then γ else d.g k with hg₁
  have gle : ∀ k, g₁ k ≤ d.g k := by
    intro k
    simp only [hg₁]; split_ifs with hk
    · rcases hk with rfl | rfl
      · exact s3.le
      · exact s4.le
    · exact le_rfl
  have ga : g₁ n = γ := by simp [hg₁]
  have gb : g₁ (-n - 1) = γ := by simp [hg₁]
  set d₁ : Data := ⟨d.u, d.v, g₁⟩
  have hd₁ : d₁.Zig := by
    refine ⟨hd.hu, hd.hv, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · simp only [d₁, hg₁]; split_ifs
      · exact hγ0
      · exact hd.hg k
    · have := gle k; have := hd.hug k; simp only [d₁]; linarith
    · have := gle k; have := hd.hvg k; simp only [d₁]; linarith
  have gn : ∀ k ∈ Js n, g₁ k = d.g k := by
    intro k hk
    simp only [Js, mem_Ico] at hk
    simp only [hg₁]; rw [ite_eq_right]; omega
  have a1 : Agree d₁ d (Js n) := fun k hk => ⟨rfl, rfl, rfl, rfl, gn k hk⟩
  have e1 : d₁.bX c (Js n) = d.bX c (Js n) := bX_congr hd₁ hd a1
  have hgl : d₁.gl θ n + d₁.gl θ (-n - 1) ≤ ε / 8 := by
    simp only [gl, d₁, ga, gb]; linarith
  have hcl : ∀ τ, |ang (d₁.bX c (Js (n + 1))) τ - θ τ| ≤ ε / 4 := by
    intro τ
    have := bX_close hc hd₁ (Js_mono (Nat.le_succ n)) (δ := ε / 4) (by positivity) ?_ τ
    · rwa [e1] at this
    · rw [e1]
      have θm : StrictMono θ := Real.arctan_strictMono.comp (bX_mono hc hd)
      have n1 : ∀ k, 0 ≤ d₁.gl θ k := fun k => by
        have := hd₁.hg k
        exact add_nonneg (sub_nonneg.2 (θm.monotone (by linarith)))
          (sub_nonneg.2 (θm.monotone (by linarith)))
      calc volume (θ '' ⋃ k ∈ Js (n + 1) \ Js n, d₁.gap k)
          ≤ volume (θ '' d₁.gap n ∪ θ '' d₁.gap (-n - 1)) := by
            refine measure_mono ?_
            rw [← image_union]
            refine image_mono (iUnion₂_subset fun k hk => ?_)
            rcases Js_succ hk with rfl | rfl
            · exact subset_union_left
            · exact subset_union_right
        _ ≤ ENNReal.ofReal (d₁.gl θ n) + ENNReal.ofReal (d₁.gl θ (-n - 1)) :=
            (measure_union_le _ _).trans (add_le_add (volume_gap hd₁ θm _) (volume_gap hd₁ θm _))
        _ ≤ ENNReal.ofReal (ε / 4) := by
            rw [← ENNReal.ofReal_add (n1 _) (n1 _)]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcl' : ∀ τ, |ang (rf (d₁.bX c (Js (n + 1)))) τ - ang (rf (d.bX c (Js n))) τ| ≤ ε / 4 := by
    intro τ
    rw [ang_rf, ang_rf, neg_sub_neg, abs_sub_comm]; exact hcl _
  have le4 : ε / 4 ≤ ε := by linarith
  obtain ⟨d', hd', v1, v2, w1, w2⟩ := rechoose (J := Js (n + 1)) (A := {k | k.natAbs ≤ n + 1})
    hc hT hT' hd₁ (by
      intro k hk
      simp only [Js, mem_Ico, Nat.cast_add, Nat.cast_one] at hk
      simp only [mem_ofPred_eq]; omega)
    (fun k hk => by
      rw [N_eq]
      exact wu k hk _ _ _ ((hcl _).trans le4) ((hcl _).trans le4) ((hcl _).trans le4))
    (fun k hk => by
      rw [N_eq]
      exact wv k hk _ _ _ ((hcl' _).trans le4) ((hcl' _).trans le4) ((hcl' _).trans le4))
  have a2 : Agree d₁ d' (Js (n + 1)) := by
    intro k hk
    have h1 : k.natAbs ≤ n + 1 ∧ (k + 1).natAbs ≤ n + 1 := by
      simp only [Js, mem_Ico, Nat.cast_add, Nat.cast_one] at hk; omega
    exact ⟨(v1 k h1.1).1.symm, (v1 _ h1.2).1.symm, (v1 k h1.1).2.symm, (v1 _ h1.2).2.symm,
      (v2 k hk).symm⟩
  have e2 : d₁.bX c (Js (n + 1)) = d'.bX c (Js (n + 1)) := bX_congr hd₁ hd' a2
  rw [e2] at w1 w2 hcl
  obtain ⟨ε', hε', hS⟩ := exists_stage hc hd' (n + 1) w1 w2 (half_pos hε)
  refine ⟨(d', ε'), hS, ⟨fun k hk => v1 k hk, fun k hk => ?_, hε', ?_, hcl⟩⟩
  · rw [v2 k (Js_mono (Nat.le_succ n) hk)]; exact gn k hk
  · have k1 : (n : ℤ) ∈ Js (n + 1) := by simp only [Js, mem_Ico]; push_cast; omega
    have k2 : (-n - 1 : ℤ) ∈ Js (n + 1) := by simp only [Js, mem_Ico]; push_cast; omega
    obtain ⟨-, b1, b2, -, b3⟩ := a2 _ k1
    obtain ⟨-, b4, b5, -, b6⟩ := a2 _ k2
    have h1 : d'.gl θ n = d₁.gl θ n := by simp only [gl, b1, b2, b3]
    have h2 : d'.gl θ (-n - 1) = d₁.gl θ (-n - 1) := by simp only [gl, b4, b5, b6]
    change d'.gl θ n + d'.gl θ (-n - 1) ≤ ε / 8
    rw [h1, h2]; exact hgl

/-- **The zigzag.** The normalized boundary values of the two sides at the vertices lie in
prescribed windows. -/
theorem exists_zigzag (hc : 0 ≤ c) (hT : Tgt ξ l r) (hT' : Tgt η l' r') :
    ∃ d : Data, d.Zig ∧ ∀ k, N (d.bX c univ) (d.u k) ∈ Ioo (l k) (r k) ∧
      N (rf (d.bX c univ)) (d.v k + d.g k / 3) ∈ Ioo (l' k) (r' k) := by
  obtain ⟨S, hS⟩ := exists_dep_seq (Stage c l r l' r') (Next c) (stage_zero hc hT hT')
    (stage_succ hc hT hT')
  have st := fun n => (hS n).1
  have nx := fun n => (hS n).2
  set θ : ℕ → ℝ → ℝ := fun n => ang ((S n).1.bX c (Js n)) with hθ
  set ε : ℕ → ℝ := fun n => (S n).2 with hε
  have εp : ∀ n, 0 < ε n := fun n => (st n).pos
  have εh : ∀ n, ε (n + 1) ≤ ε n / 2 := fun n => (nx n).half
  -- stabilization
  have su : ∀ (k : ℤ) n j, k.natAbs ≤ n + 1 →
      (S (n + j)).1.u k = (S n).1.u k ∧ (S (n + j)).1.v k = (S n).1.v k := by
    intro k n j hk
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      have := (nx (n + j)).vert k (by omega)
      exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩
  have sg : ∀ (k : ℤ) n j, k ∈ Js n → (S (n + j)).1.g k = (S n).1.g k := by
    intro k n j hk
    induction j with
    | zero => rfl
    | succ j ih => exact ((nx (n + j)).gaps k (Js_mono (Nat.le_add_right n j) hk)).trans ih
  set d : Data := ⟨fun k => (S (k.natAbs + 1)).1.u k, fun k => (S (k.natAbs + 1)).1.v k,
    fun k => (S (k.natAbs + 1)).1.g k⟩ with hd
  have hJ : ∀ k : ℤ, k ∈ Js (k.natAbs + 1) := fun k => by
    simp only [Js, mem_Ico, Nat.cast_add, Nat.cast_one]; omega
  have du : ∀ (k : ℤ) n, k.natAbs ≤ n + 1 → (S n).1.u k = d.u k ∧ (S n).1.v k = d.v k := by
    intro k n hk
    have h1 := su k n (k.natAbs + 1) hk
    have h2 := su k (k.natAbs + 1) n (by omega)
    rw [add_comm] at h2
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  have dg : ∀ (k : ℤ) n, k ∈ Js n → (S n).1.g k = d.g k := by
    intro k n hk
    have h1 := sg k n (k.natAbs + 1) hk
    have h2 := sg k (k.natAbs + 1) n (hJ k)
    rw [add_comm] at h2
    exact h1.symm.trans h2
  have ag : ∀ n, Agree (S n).1 d (Js n) := by
    intro n k hk
    have h1 : k.natAbs ≤ n + 1 ∧ (k + 1).natAbs ≤ n + 1 := by
      simp only [Js, mem_Ico] at hk; omega
    exact ⟨(du k n h1.1).1, (du _ n h1.2).1, (du k n h1.1).2, (du _ n h1.2).2, dg k n hk⟩
  -- the first inequalities
  have gp : ∀ k, 0 < d.g k := fun k => (st (k.natAbs + 1)).zig.hg k
  have ug : ∀ k, d.u k + d.g k < d.u (k + 1) ∧ d.v k + d.g k < d.v (k + 1) := by
    intro k
    have h1 := ag (k.natAbs + 1) k (hJ k)
    rw [← h1.1, ← h1.2.1, ← h1.2.2.1, ← h1.2.2.2.1, ← h1.2.2.2.2]
    exact ⟨(st _).zig.hug k, (st _).zig.hvg k⟩
  have mu : StrictMono d.u := strictMono_int_of_lt_succ fun k => by linarith [gp k, (ug k).1]
  have mv : StrictMono d.v := strictMono_int_of_lt_succ fun k => by linarith [gp k, (ug k).2]
  have pu : ∀ k, 0 < d.u k := fun k => (st (k.natAbs + 1)).zig.hu.pos k
  have pv : ∀ k, 0 < d.v k := fun k => (st (k.natAbs + 1)).zig.hv.pos k
  -- all harmonic measures are close to the first ones
  have c0 : ∀ n τ, |θ n τ - θ 0 τ| ≤ (ε 0 - ε n) / 2 := by
    intro n τ
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (nx n).close τ
      have h2 := abs_sub_le (θ (n + 1) τ) (θ n τ) (θ 0 τ)
      have h3 := εh n
      change |θ (n + 1) τ - θ n τ| ≤ ε n / 4 at h1
      linarith
  have c1 : ∀ n τ, |θ n τ - θ 0 τ| ≤ ε 0 := fun n τ => (c0 n τ).trans (by linarith [εp n, εp 0])
  have J0 : Js 0 = ∅ := by simp [Js]
  have e0 : ∀ n, (S n).1.bX c (Js 0) = (S 0).1.bX c (Js 0) := fun n => by
    rw [J0]; exact bX_congr (st n).zig (st 0).zig fun k hk => absurd hk (notMem_empty k)
  have grow : ∀ n {a b : ℝ}, a ≤ b → (∀ k ∈ Js n, ∀ τ ∈ Ioo a b, τ ∉ (S n).1.gap k) →
      θ 0 b - θ 0 a ≤ θ n b - θ n a := by
    intro n a b hab h
    have := bX_grow hc (st n).zig (J := Js 0) (J' := Js n) (Js_mono (Nat.zero_le n)) hab
      fun k hk => h k hk.1
    rwa [e0] at this
  -- bounds
  have tl : ∀ {a b : ℝ}, -(Real.pi / 2) < a → b < Real.pi / 2 → a ≤ b → Real.tan a ≤ Real.tan b :=
    fun ha hb hab => Real.strictMonoOn_tan.monotoneOn ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans_le hab, hb⟩ hab
  have tX : ∀ n τ, (S n).1.bX c (Js n) τ = Real.tan (θ n τ) := fun n τ =>
    (Real.tan_arctan _).symm
  have θl : ∀ n τ, -(Real.pi / 2) < θ n τ := fun n τ => lt_ang _ τ
  have θu : ∀ n τ, θ n τ < Real.pi / 2 := fun n τ => ang_lt _ τ
  have hm : ∀ n, StrictMono ((S n).1.bX c (Js n)) := fun n => bX_mono hc (st n).zig
  have θm : ∀ n, StrictMono (θ n) := fun n => Real.arctan_strictMono.comp (hm n)
  have sf0 : θ 0 0 + ε 0 < Real.pi / 2 := (st 0).safe₀
  have sf1 : -(Real.pi / 2) < θ 0 (-1) - ε 0 := (st 0).safe₁
  set M := max (Real.tan (θ 0 0 + ε 0)) (-Real.tan (θ 0 (-1) - ε 0))
  have b0 : ∀ n, |(S n).1.bX c (Js n) 0| ≤ M ∧ |(S n).1.bX c (Js n) (-1)| ≤ M := by
    intro n
    have h1 := abs_le.1 (c1 n 0)
    have h2 := abs_le.1 (c1 n (-1))
    have h3 := θm n (by norm_num : (-1 : ℝ) < 0)
    have up : ∀ τ, θ n τ ≤ θ n 0 → (S n).1.bX c (Js n) τ ≤ M := fun τ hτ => by
      rw [tX]; exact (tl (θl n τ) sf0 (by linarith)).trans (le_max_left _ _)
    have dn : ∀ τ, θ n (-1) ≤ θ n τ → -M ≤ (S n).1.bX c (Js n) τ := fun τ hτ => by
      have h4 := tl sf1 (θu n τ) (by linarith)
      have h5 := le_max_right (Real.tan (θ 0 0 + ε 0)) (-Real.tan (θ 0 (-1) - ε 0))
      rw [tX]; linarith
    exact ⟨abs_le.2 ⟨dn 0 h3.le, up 0 le_rfl⟩, abs_le.2 ⟨dn (-1) le_rfl, up (-1) h3.le⟩⟩
  have diff : ∀ n {a b : ℝ}, a ≤ b →
      θ n b - θ n a ≤ (S n).1.bX c (Js n) b - (S n).1.bX c (Js n) a :=
    fun n a b hab => sub_arctan_mono ((hm n).monotone hab)
  have wpos : 0 < θ 0 0 - θ 0 (-1) := sub_pos.2 (θm 0 (by norm_num))
  have hwd : ∀ n, θ 0 0 - θ 0 (-1) ≤ (S n).1.bX c (Js n) 0 - (S n).1.bX c (Js n) (-1) := by
    intro n
    refine (grow n (by norm_num) fun k _ τ hτ hτ' => ?_).trans (diff n (by norm_num))
    have h1 := (st n).zig.hug k
    have h2 := (st n).zig.hu.pos k
    have h3 := (st n).zig.hv.pos k
    rcases hτ' with h4 | h4
    · linarith [h4.1, hτ.2]
    · linarith [h4.2, hτ.1]
  -- the windows at the stage `n`
  have wn : ∀ n (k : ℤ), k.natAbs ≤ n + 1 → N ((S n).1.bX c (Js n)) (d.u k) ∈ Ioo (l k) (r k) ∧
      N (rf ((S n).1.bX c (Js n))) (d.v k) ∈ Ioo (l' k) (r' k) := by
    intro n k hk
    have h0 : ∀ x : ℝ, |x - x| ≤ ε n := fun x => by simp [(εp n).le]
    rw [N_eq, N_eq, ← (du k n hk).1, ← (du k n hk).2]
    exact ⟨(st n).wu k hk _ _ _ (h0 _) (h0 _) (h0 _), (st n).wv k hk _ _ _ (h0 _) (h0 _) (h0 _)⟩
  have gu : ∀ n, ∀ k ∈ Js n, (S n).1.gap k = d.gap k := by
    intro n k hk
    obtain ⟨-, h2, h3, -, h5⟩ := ag n k hk
    simp only [gap, h2, h3, h5]
  have hu : Exh d.u := by
    refine hT.exh_limit hm wpos (fun n => (b0 n).1) (fun n => (b0 n).2) hwd mu pu
      (fun n => (wn n _ (by omega)).1.1) (fun n => (wn n _ (by omega)).1.2) ?_ ?_
    · intro t ht
      refine ⟨Real.tan (θ 0 t), fun n => ?_⟩
      rw [tX]
      refine tl (θl n t) (θu 0 t) ?_
      have key : ∀ b, t ≤ b → θ 0 b - θ 0 t ≤ Real.pi / 2 - θ n t := by
        intro b hb
        refine (grow n hb fun k hk τ hτ hτ' => ?_).trans (by linarith [θu n b])
        rw [gu n k hk] at hτ'
        rcases hτ' with h4 | h4
        · linarith [h4.2, hτ.1, ht (k + 1)]
        · linarith [h4.2, hτ.1, pv k, pu 0, ht 0]
      have top : Tendsto (θ 0) atTop (𝓝 (Real.pi / 2)) := by
        obtain ⟨Q, Φ, F, -, hX⟩ := bX_spec (J := Js 0) hc (st 0).zig
        exact hX.ang_top
      have := le_of_tendsto (top.sub_const _) ((eventually_ge_atTop t).mono key)
      linarith
    · intro t h0 ht
      refine ⟨θ 0 t - θ 0 0, sub_pos.2 (θm 0 h0), fun n => ?_⟩
      refine (grow n h0.le fun k hk τ hτ hτ' => ?_).trans (diff n h0.le)
      rw [gu n k hk] at hτ'
      rcases hτ' with h4 | h4
      · linarith [h4.1, hτ.2, ht k, (ug k).1]
      · linarith [h4.2, hτ.1, pv k]
  have hv : Exh d.v := by
    have r0 : ∀ X : ℝ → ℝ, rf X 0 = -X (-1) := fun X => by simp [rf]
    have r1 : ∀ X : ℝ → ℝ, rf X (-1) = -X 0 := fun X => by simp [rf]
    refine hT'.exh_limit (X := fun n => rf ((S n).1.bX c (Js n))) (fun n => rf_mono (hm n)) wpos
      (fun n => by rw [r0, abs_neg]; exact (b0 n).2) (fun n => by rw [r1, abs_neg]; exact (b0 n).1)
      (fun n => by rw [r0, r1]; linarith [hwd n]) mv pv
      (fun n => (wn n _ (by omega)).2.1) (fun n => (wn n _ (by omega)).2.2) ?_ ?_
    · intro t ht
      refine ⟨-Real.tan (θ 0 (-1 - t)), fun n => ?_⟩
      simp only [rf]
      rw [tX, neg_le_neg_iff]
      refine tl (θl 0 _) (θu n _) ?_
      have key : ∀ b, b ≤ -1 - t → θ 0 (-1 - t) - θ 0 b ≤ θ n (-1 - t) + Real.pi / 2 := by
        intro b hb
        refine (grow n hb fun k hk τ hτ hτ' => ?_).trans (by linarith [θl n b])
        rw [gu n k hk] at hτ'
        rcases hτ' with h4 | h4
        · linarith [h4.1, hτ.2, pu k, (ug k).1, pv 0, ht 0]
        · linarith [h4.1, hτ.2, ht (k + 1), (ug k).2]
      have bot : Tendsto (θ 0) atBot (𝓝 (-(Real.pi / 2))) := by
        obtain ⟨Q, Φ, F, -, hX⟩ := bX_spec (J := Js 0) hc (st 0).zig
        exact hX.ang_bot
      have := le_of_tendsto (bot.const_sub _) ((eventually_le_atBot (-1 - t)).mono key)
      linarith
    · intro t h0 ht
      refine ⟨θ 0 (-1) - θ 0 (-1 - t), sub_pos.2 (θm 0 (by linarith)), fun n => ?_⟩
      have h5 : rf ((S n).1.bX c (Js n)) t - rf ((S n).1.bX c (Js n)) 0 =
          (S n).1.bX c (Js n) (-1) - (S n).1.bX c (Js n) (-1 - t) := by
        rw [r0, rf]; ring
      rw [h5]
      refine (grow n (by linarith) fun k hk τ hτ hτ' => ?_).trans (diff n (by linarith))
      rw [gu n k hk] at hτ'
      rcases hτ' with h4 | h4
      · linarith [h4.1, hτ.2, pu k, (ug k).1]
      · linarith [h4.2, hτ.1, ht k]
  have hz : d.Zig := ⟨hu, hv, gp, fun k => (ug k).1, fun k => (ug k).2⟩
  have eX : ∀ n, (S n).1.bX c (Js n) = d.bX c (Js n) := fun n => bX_congr (st n).zig hz (ag n)
  have gln : ∀ (n : ℕ) (k : ℤ), (k = n ∨ k = -n - 1) → d.gl (θ n) k ≤ ε n / 8 := by
    intro n k hk
    have h1 := (nx n).small
    have h2 := ag (n + 1)
    have k1 : (n : ℤ) ∈ Js (n + 1) := by simp only [Js, mem_Ico]; push_cast; omega
    have k2 : (-n - 1 : ℤ) ∈ Js (n + 1) := by simp only [Js, mem_Ico]; push_cast; omega
    obtain ⟨-, a1, a2, -, a3⟩ := h2 _ k1
    obtain ⟨-, a4, a5, -, a6⟩ := h2 _ k2
    simp only [gl, a1, a2, a3, a4, a5, a6] at h1
    have n1 : ∀ k, 0 ≤ d.gl (θ n) k := fun k => by
      have := gp k
      exact add_nonneg (sub_nonneg.2 ((θm n).monotone (by linarith)))
        (sub_nonneg.2 ((θm n).monotone (by linarith)))
    have n2 := n1 n
    have n3 := n1 (-n - 1)
    simp only [gl] at n2 n3
    rcases hk with hk | hk <;> · rw [hk]; simp only [gl]; linarith
  have εdec : ∀ n j, ε (n + j) ≤ ε n / 2 ^ j := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih =>
      have := εh (n + j)
      rw [pow_succ, ← div_div]
      exact this.trans (by gcongr)
  have gls : ∀ (n j : ℕ) (k : ℤ), (k = (n + j : ℕ) ∨ k = -(n + j : ℕ) - 1) →
      d.gl (θ n) k ≤ ε n / 8 / 2 ^ j := by
    intro n j k hk
    have h1 : k ∉ Js (n + j) := by simp only [Js, mem_Ico]; omega
    have h2 := gl_grow hc hz (Js_mono (Nat.le_add_right n j)) h1
    rw [← eX, ← eX] at h2
    calc _ ≤ _ := h2
      _ ≤ ε (n + j) / 8 := gln _ k hk
      _ ≤ ε n / 2 ^ j / 8 := by gcongr; exact εdec n j
      _ = _ := by ring
  have cl : ∀ n τ, |ang (d.bX c univ) τ - θ n τ| ≤ ε n / 2 := by
    intro n τ
    have := bX_close hc hz (subset_univ (Js n)) (half_pos (εp n)).le ?_ τ
    · rwa [← eX] at this
    rw [← eX]
    calc volume (θ n '' ⋃ k ∈ univ \ Js n, d.gap k)
        ≤ volume (⋃ j : ℕ, (θ n '' d.gap (n + j : ℕ) ∪ θ n '' d.gap (-(n + j : ℕ) - 1))) := by
          refine measure_mono ?_
          rintro _ ⟨x, hx, rfl⟩
          obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hx
          simp only [Js, Set.mem_sdiff, mem_univ, true_and, mem_Ico, not_and_or, not_le, not_lt] at hk
          rcases hk with hk | hk
          · refine mem_iUnion.2 ⟨(-k - 1 - n).toNat, Or.inr ?_⟩
            have : (-((n + (-k - 1 - n).toNat : ℕ) : ℤ) - 1) = k := by push_cast; omega
            rw [this]; exact mem_image_of_mem _ hx
          · refine mem_iUnion.2 ⟨(k - n).toNat, Or.inl ?_⟩
            have : ((n + (k - n).toNat : ℕ) : ℤ) = k := by push_cast; omega
            rw [this]; exact mem_image_of_mem _ hx
      _ ≤ ∑' j : ℕ, volume (θ n '' d.gap (n + j : ℕ) ∪ θ n '' d.gap (-(n + j : ℕ) - 1)) :=
          measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (ε n / 8 * (1 / 2) ^ j + ε n / 8 * (1 / 2) ^ j) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          have hnn : 0 ≤ ε n / 8 * (1 / 2) ^ j := by have := εp n; positivity
          have e : ε n / 8 / 2 ^ j = ε n / 8 * (1 / 2) ^ j := by
            rw [one_div, inv_pow, div_eq_mul_inv]
          rw [ENNReal.ofReal_add hnn hnn]
          refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
          · refine (volume_gap hz (θm n) _).trans (ENNReal.ofReal_le_ofReal ?_)
            rw [← e]; exact gls n j _ (Or.inl rfl)
          · refine (volume_gap hz (θm n) _).trans (ENNReal.ofReal_le_ofReal ?_)
            rw [← e]; exact gls n j _ (Or.inr rfl)
      _ = ENNReal.ofReal (ε n / 2) := by
          have h1 : HasSum (fun j : ℕ => ε n / 8 * (1 / 2) ^ j + ε n / 8 * (1 / 2) ^ j)
              (ε n / 8 * 2 + ε n / 8 * 2) :=
            (hasSum_geometric_two.mul_left _).add (hasSum_geometric_two.mul_left _)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by have := εp n; positivity) h1.summable,
            h1.tsum_eq]
          congr 1; ring
  refine ⟨d, hz, fun k => ?_⟩
  -- the stage at which the vertices with the index `k` were chosen
  set n := k.natAbs - 1 with hn
  have hk : k.natAbs ≤ n + 1 := by omega
  have half : ∀ τ, |ang (d.bX c univ) τ - θ n τ| ≤ ε n := fun τ =>
    (cl n τ).trans (by linarith [εp n])
  have hrf : ∀ τ, |ang (rf (d.bX c univ)) τ - ang (rf ((S n).1.bX c (Js n))) τ| ≤ ε n := fun τ => by
    rw [ang_rf, ang_rf, neg_sub_neg, abs_sub_comm]; exact half _
  constructor
  · rw [N_eq]
    refine (st n).wu k hk _ _ _ ?_ (half _) (half _)
    rw [(du k n hk).1]; exact half _
  · rw [N_eq]
    refine (st n).wv k hk _ _ _ ?_ (hrf _) (hrf _)
    rw [(du k n hk).2, ang_rf, ang_rf, neg_sub_neg]
    have hg := gp k
    have h1 : d.gl (θ n) k ≤ ε n / 8 := by
      by_cases h0 : k = n ∨ k = -n - 1
      · exact gln n k h0
      · have h2 := gls n 1 k (by push_cast; omega)
        have := εp n
        linarith
    have h3 := θm n (by linarith : d.u (k + 1) - d.g k < d.u (k + 1))
    have h4 := θm n (by linarith : -1 - (d.v k + d.g k) < -1 - (d.v k + d.g k / 3))
    have h5 := θm n (by linarith : -1 - (d.v k + d.g k / 3) < -1 - d.v k)
    have h6 := abs_le.1 (cl n (-1 - (d.v k + d.g k / 3)))
    simp only [gl] at h1
    change |θ n (-1 - d.v k) - _| ≤ ε n
    have := εp n
    rw [abs_le]; constructor <;> linarith

end ConstantinescuSewing
