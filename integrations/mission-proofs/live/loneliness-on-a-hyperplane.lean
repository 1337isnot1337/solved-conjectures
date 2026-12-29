import Mathlib
import Definitions.Def_Prove2MeLonelinessHyperplane
/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b, the
21 modules in the import closure of lean/Conjectures/LonelinessHyperplaneProbability.lean and
lean/Conjectures/LonelinessHyperplane.lean (Loneliness* files), curated by OpenAI Codex and Cinna
Davis (results/loneliness-on-a-hyperplane). The question is from M. Beck and M. Everett, arXiv:2609.06259v2, Section 4.
Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: imports removed and each module wrapped in a `section`; `ite_eq_left` /
`ite_eq_right` (with a condition argument) renamed `if_pos` / `if_neg` (4 uses) for this Mathlib.
New for this port: the section `LonelinessHyperplaneBridge` (the platform's box, `shifted`, `upper`,
`PrimitiveNormal`, `Admissible` and `failureFraction` identified with the repository's
`positiveBoxAdmissible`, `shiftedVelocityValue`, `predictedValue`, `PrimitiveNormal`,
`RealAdmissible` and `uniformFailureProbability`) and the final theorem `solution`.
This file imports only `Mathlib` and `Definitions.Def_Prove2MeLonelinessHyperplane`.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedVariables false

-- ===== from lean/Conjectures/Loneliness.lean =====
section
/-!
# Exact real-time loneliness certificates

The distance is the distance to the nearest integer. `clearance` takes the
minimum over a finite speed list; its value on an empty list is one half.
`value` is the supremum over the real unit interval.

The upper certificate consists of rational intervals, each with a speed and
an integer that is close throughout the interval. A checked overlapping
chain covers every real time in the unit interval. The lower certificate is
one rational time, with exact bounds between consecutive integers. Thus a
certificate proves the actual real-time maximum, not a sampled maximum.
-/

namespace Loneliness

noncomputable section

def distance (x : ℝ) : ℝ := |x - (round x : ℝ)|

def clearance : List ℕ → ℝ → ℝ
  | [], _ => 1 / 2
  | d :: ds, t => min (distance (d * t)) (clearance ds t)

def value (ds : List ℕ) : ℝ :=
  sSup (clearance ds '' Set.Icc (0 : ℝ) 1)

theorem distance_nonneg (x : ℝ) : 0 ≤ distance x := abs_nonneg _

theorem distance_le_half (x : ℝ) : distance x ≤ 1 / 2 := abs_sub_round x

theorem distance_le_int (x : ℝ) (k : ℤ) : distance x ≤ |x - k| := round_le x k

theorem clearance_nonneg (ds : List ℕ) (t : ℝ) : 0 ≤ clearance ds t := by
  induction ds with
  | nil => norm_num [clearance]
  | cons d ds ih => exact le_min (distance_nonneg _) ih

theorem clearance_le_half (ds : List ℕ) (t : ℝ) : clearance ds t ≤ 1 / 2 := by
  cases ds with
  | nil => exact le_rfl
  | cons d ds => exact (min_le_left _ _).trans (distance_le_half _)

theorem clearance_le_of_mem {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) (t : ℝ) :
    clearance ds t ≤ distance (d * t) := by
  induction ds with
  | nil => simp at hd
  | cons e es ih =>
    rcases List.mem_cons.mp hd with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem le_clearance {ds : List ℕ} {t r : ℝ} (hr : r ≤ 1 / 2)
    (h : ∀ d ∈ ds, r ≤ distance (d * t)) : r ≤ clearance ds t := by
  induction ds with
  | nil => exact hr
  | cons d ds ih =>
    exact le_min (h d (by simp)) (ih (fun e he => h e (by simp [he])))

theorem image_nonempty (ds : List ℕ) :
    (clearance ds '' Set.Icc (0 : ℝ) 1).Nonempty := by
  exact ⟨clearance ds 0, 0, by norm_num, rfl⟩

theorem image_bddAbove (ds : List ℕ) :
    BddAbove (clearance ds '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨1 / 2, ?_⟩
  rintro y ⟨t, _, rfl⟩
  exact clearance_le_half ds t

theorem value_le {ds : List ℕ} {r : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, clearance ds t ≤ r) : value ds ≤ r := by
  apply csSup_le (image_nonempty ds)
  rintro y ⟨t, ht, rfl⟩
  exact h t ht

theorem le_value {ds : List ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    clearance ds t ≤ value ds :=
  le_csSup (image_bddAbove ds) ⟨t, ht, rfl⟩

theorem distance_lower_of_cell {x r : ℝ} {k : ℤ}
    (hl : r ≤ x - k) (hu : x - k ≤ 1 - r) : r ≤ distance x := by
  rcases le_or_gt (round x) k with hk | hk
  · have hk' : (round x : ℝ) ≤ k := by exact_mod_cast hk
    exact le_trans (by linarith : r ≤ x - round x) (le_abs_self _)
  · have hki : k + 1 ≤ round x := by omega
    have hk' : (k : ℝ) + 1 ≤ round x := by exact_mod_cast hki
    exact le_trans (by linarith : r ≤ -(x - round x)) (neg_le_abs _)

end

structure Segment where
  left : ℚ
  right : ℚ
  speed : ℕ
  shift : ℤ
  deriving DecidableEq, Repr

def Segment.Valid (ds : List ℕ) (r : ℚ) (c : Segment) : Prop :=
  c.speed ∈ ds ∧
    -r ≤ (c.speed : ℚ) * c.left - c.shift ∧
    (c.speed : ℚ) * c.right - c.shift ≤ r

instance (ds : List ℕ) (r : ℚ) (c : Segment) : Decidable (c.Valid ds r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def coversFrom : ℚ → List Segment → Prop
  | x, [] => 1 ≤ x
  | x, c :: cs => c.left ≤ x ∧ x ≤ c.right ∧ coversFrom c.right cs

instance (x : ℚ) (cs : List Segment) : Decidable (coversFrom x cs) := by
  induction cs generalizing x with
  | nil => exact inferInstanceAs (Decidable (1 ≤ x))
  | cons c cs ih =>
    unfold coversFrom
    exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (ih _))

def LowerCertificate : List ℕ → ℚ → ℚ → List ℤ → Prop
  | [], _, _, [] => True
  | d :: ds, r, t, k :: ks =>
    r ≤ (d : ℚ) * t - k ∧ (d : ℚ) * t - k ≤ 1 - r ∧ LowerCertificate ds r t ks
  | _, _, _, _ => False

instance (ds : List ℕ) (r t : ℚ) (ks : List ℤ) :
    Decidable (LowerCertificate ds r t ks) := by
  induction ds generalizing ks with
  | nil => cases ks <;> simp only [LowerCertificate] <;> infer_instance
  | cons d ds ih =>
    cases ks with
    | nil => exact isFalse id
    | cons k ks =>
      unfold LowerCertificate
      exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (ih ks))

theorem segment_upper {ds : List ℕ} {r : ℚ} {c : Segment}
    (hc : c.Valid ds r) {t : ℝ} (hl : (c.left : ℝ) ≤ t) (hu : t ≤ c.right) :
    clearance ds t ≤ (r : ℝ) := by
  rcases hc with ⟨hm, h₁, h₂⟩
  have h₁' : -(r : ℝ) ≤ (c.speed : ℝ) * c.left - c.shift := by exact_mod_cast h₁
  have h₂' : (c.speed : ℝ) * c.right - c.shift ≤ (r : ℝ) := by exact_mod_cast h₂
  have hs : (0 : ℝ) ≤ c.speed := Nat.cast_nonneg _
  have hx₁ := mul_le_mul_of_nonneg_left hl hs
  have hx₂ := mul_le_mul_of_nonneg_left hu hs
  apply (clearance_le_of_mem hm t).trans
  apply (distance_le_int _ c.shift).trans
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem coversFrom_upper {ds : List ℕ} {r x : ℚ} {cs : List Segment}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom x cs)
    {t : ℝ} (hl : (x : ℝ) < t) (hu : t ≤ 1) : clearance ds t ≤ (r : ℝ) := by
  induction cs generalizing x with
  | nil =>
    have hx : (1 : ℝ) ≤ x := by exact_mod_cast hcover
    linarith
  | cons c cs ih =>
    rcases hcover with ⟨hc₁, hc₂, htail⟩
    by_cases htc : t ≤ (c.right : ℝ)
    · have hc₁' : (c.left : ℝ) ≤ x := by exact_mod_cast hc₁
      exact segment_upper (hvalid c (by simp)) (hc₁'.trans hl.le) htc
    · exact ih (fun a ha => hvalid a (by simp [ha])) htail (lt_of_not_ge htc)

theorem cover_upper {ds : List ℕ} {r : ℚ} {cs : List Segment}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom 0 cs)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clearance ds t ≤ (r : ℝ) := by
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · cases cs with
    | nil => norm_num [coversFrom] at hcover
    | cons c cs =>
      rcases hcover with ⟨hl, hu, _⟩
      apply segment_upper (hvalid c (by simp))
      · rw [← ht0]
        exact_mod_cast hl
      · rw [← ht0]
        exact_mod_cast hu
  · exact coversFrom_upper hvalid hcover (by simpa using ht0) ht.2

theorem lowerCertificate_sound {ds : List ℕ} {r t : ℚ} {ks : List ℤ}
    (h : LowerCertificate ds r t ks) :
    ∀ d ∈ ds, (r : ℝ) ≤ distance (d * (t : ℝ)) := by
  induction ds generalizing ks with
  | nil => simp
  | cons d ds ih =>
    cases ks with
    | nil => exact False.elim h
    | cons k ks =>
      rcases h with ⟨hl, hu, htail⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · apply distance_lower_of_cell (k := k)
        · exact_mod_cast hl
        · exact_mod_cast hu
      · exact ih htail e he

theorem certified_value {ds : List ℕ} {r t : ℚ} {cs : List Segment} {ks : List ℤ}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom 0 cs)
    (hlower : LowerCertificate ds r t ks) (hr : r ≤ 1 / 2)
    (ht : 0 ≤ t ∧ t ≤ 1) : value ds = (r : ℝ) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact_mod_cast ht.1
    · exact_mod_cast ht.2
  have hr' : (r : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hr
    norm_num at h ⊢
    exact h
  apply le_antisymm
  · exact value_le (fun u hu => cover_upper hvalid hcover hu)
  · exact (le_clearance hr' (lowerCertificate_sound hlower)).trans
      (le_value ht')

theorem certified_maximum {ds : List ℕ} {r t : ℚ} {cs : List Segment} {ks : List ℤ}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom 0 cs)
    (hlower : LowerCertificate ds r t ks) (hr : r ≤ 1 / 2)
    (ht : 0 ≤ t ∧ t ≤ 1) :
    clearance ds (t : ℝ) = (r : ℝ) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, clearance ds u ≤ clearance ds (t : ℝ) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact_mod_cast ht.1
    · exact_mod_cast ht.2
  have hr' : (r : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hr
    norm_num at h ⊢
    exact h
  have heq : clearance ds (t : ℝ) = (r : ℝ) := le_antisymm
    (cover_upper hvalid hcover ht')
    (le_clearance hr' (lowerCertificate_sound hlower))
  refine ⟨heq, fun u hu => ?_⟩
  rw [heq]
  exact cover_upper hvalid hcover hu

end Loneliness
end

-- ===== from lean/Conjectures/LonelinessContinuity.lean =====
section
/-! Continuity, attainment, and rational approximation for the loneliness
functional. These statements apply to every finite natural speed list. -/

namespace Loneliness

theorem distance_le_add (x y : ℝ) : distance x ≤ |x - y| + distance y := by
  calc
    distance x ≤ |x - (round y : ℝ)| := distance_le_int x (round y)
    _ = |(x - y) + (y - (round y : ℝ))| := by congr 1; ring
    _ ≤ |x - y| + |y - (round y : ℝ)| := abs_add_le _ _

theorem lipschitz_distance : LipschitzWith 1 distance := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have hxy := distance_le_add x y
  have hyx := distance_le_add y x
  rw [abs_sub_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem continuous_distance : Continuous distance := lipschitz_distance.continuous

theorem continuous_clearance (ds : List ℕ) : Continuous (clearance ds) := by
  induction ds with
  | nil => exact continuous_const
  | cons d ds ih =>
    exact (continuous_distance.comp (continuous_const.mul continuous_id)).min ih

theorem clearance_le_of_rat {ds : List ℕ} {r : ℝ}
    (h : ∀ q : ℚ, clearance ds (q : ℝ) ≤ r) (t : ℝ) : clearance ds t ≤ r := by
  apply (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).induction
    (P := fun x => clearance ds x ≤ r) ?_ ?_ t
  · rintro x ⟨q, rfl⟩
    exact h q
  · exact isClosed_le (continuous_clearance ds) continuous_const

theorem value_le_of_rat {ds : List ℕ} {r : ℝ}
    (h : ∀ q : ℚ, clearance ds (q : ℝ) ≤ r) : value ds ≤ r :=
  value_le (fun t _ => clearance_le_of_rat h t)

theorem value_max (ds : List ℕ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, clearance ds t = value ds := by
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩)
    (continuous_clearance ds).continuousOn
  exact ⟨t, ht, le_antisymm (le_value ht) (value_le hm)⟩

theorem value_nonneg (ds : List ℕ) : 0 ≤ value ds :=
  (clearance_nonneg ds 0).trans (le_value (by norm_num))

theorem value_le_half (ds : List ℕ) : value ds ≤ 1 / 2 :=
  value_le (fun t _ => clearance_le_half ds t)

end Loneliness
end

-- ===== from lean/Conjectures/LonelinessFiveFamily.lean =====
section
/-! An unconditional realization of every proposed five-speed spectrum value.
For every positive integer `s`, the speeds `1,2,3,4,5*s` have loneliness
exactly `s/(5*s+1)`. The proof bounds all real times by six explicit intervals
on the half-period and reflection. -/

namespace Loneliness

theorem distance_int_sub (n : ℤ) (x : ℝ) : distance ((n : ℝ) - x) = distance x := by
  have bound (n : ℤ) (x : ℝ) : distance ((n : ℝ) - x) ≤ distance x := by
    calc
      distance ((n : ℝ) - x) ≤ |(n : ℝ) - x - ((n - round x : ℤ) : ℝ)| :=
        distance_le_int _ _
      _ = |-(x - (round x : ℝ))| := by congr 1; push_cast; ring
      _ = distance x := by rw [abs_neg]; rfl
  apply le_antisymm (bound n x)
  have h := bound n ((n : ℝ) - x)
  have heq : (n : ℝ) - ((n : ℝ) - x) = x := by ring
  rw [heq] at h
  exact h

theorem clearance_reflection (ds : List ℕ) (t : ℝ) :
    clearance ds (1 - t) = clearance ds t := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [clearance, ih]
    congr 1
    have heq : (d : ℝ) * (1 - t) = (d : ℝ) - d * t := by ring
    rw [heq]
    exact distance_int_sub (d : ℤ) ((d : ℝ) * t)

theorem clearance_le_if_near {ds : List ℕ} {d : ℕ} (hd : d ∈ ds)
    {t r : ℝ} {k : ℤ} (hl : (k : ℝ) - r ≤ (d : ℝ) * t)
    (hu : (d : ℝ) * t ≤ (k : ℝ) + r) : clearance ds t ≤ r := by
  apply (clearance_le_of_mem hd t).trans
  apply (distance_le_int _ k).trans
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem five_family_upper_half (s : ℕ) (hs : 1 ≤ s) (r : ℝ)
    (hr : (5 * (s : ℝ) + 1) * r = s)
    (hlo : 1 / 6 ≤ r) (_hhi : r ≤ 1 / 5)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    clearance [1, 2, 3, 4, 5 * s] t ≤ r := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsn : 0 ≤ 5 * (s : ℝ) := by positivity
  have hrn : 0 ≤ r := by linarith
  by_cases h₁ : t ≤ r
  · apply clearance_le_if_near (d := 1) (by simp) (k := 0) <;> norm_num <;> linarith
  by_cases h₂ : t ≤ (1 - r) / 4
  · have htl := mul_le_mul_of_nonneg_left (le_of_not_ge h₁) hsn
    have htu := mul_le_mul_of_nonneg_left h₂ hsn
    apply clearance_le_if_near (d := 5 * s) (by simp) (k := (s : ℤ))
    · push_cast; nlinarith
    · push_cast; nlinarith
  by_cases h₃ : t ≤ (1 + r) / 4
  · apply clearance_le_if_near (d := 4) (by simp) (k := 1) <;>
      norm_num <;> linarith
  by_cases h₄ : t ≤ (1 + r) / 3
  · apply clearance_le_if_near (d := 3) (by simp) (k := 1) <;>
      norm_num <;> linarith
  by_cases h₅ : t ≤ (1 - r) / 2
  · have htl := mul_le_mul_of_nonneg_left (le_of_not_ge h₄) hsn
    have htu := mul_le_mul_of_nonneg_left h₅ hsn
    apply clearance_le_if_near (d := 5 * s) (by simp) (k := 2 * (s : ℤ))
    · push_cast; nlinarith
    · push_cast; nlinarith
  · apply clearance_le_if_near (d := 2) (by simp) (k := 1) <;>
      norm_num <;> linarith

theorem five_family_value (s : ℕ) (hs : 1 ≤ s) :
    value [1, 2, 3, 4, 5 * s] = (s : ℝ) / (5 * (s : ℝ) + 1) := by
  let r : ℝ := (s : ℝ) / (5 * (s : ℝ) + 1)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hd : 0 < 5 * (s : ℝ) + 1 := by positivity
  have hr : (5 * (s : ℝ) + 1) * r = s := by dsimp [r]; field_simp
  have hlo : 1 / 6 ≤ r := by dsimp [r]; apply (le_div_iff₀ hd).mpr; linarith
  have hhi : r ≤ 1 / 5 := by dsimp [r]; apply (div_le_iff₀ hd).mpr; linarith
  have hrn : 0 ≤ r := by linarith
  have ht : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hrn, by linarith⟩
  have hlower : r ≤ clearance [1, 2, 3, 4, 5 * s] r := by
    apply le_clearance (by linarith)
    intro d hdmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
    rcases hdmem with rfl | rfl | rfl | rfl | rfl
    · apply distance_lower_of_cell (k := 0)
      · norm_num
      · norm_num; linarith
    · apply distance_lower_of_cell (k := 0) <;> norm_num <;> linarith
    · apply distance_lower_of_cell (k := 0) <;> norm_num <;> linarith
    · apply distance_lower_of_cell (k := 0) <;> norm_num <;> linarith
    · apply distance_lower_of_cell (k := (s : ℤ) - 1) <;> push_cast <;> nlinarith
  apply le_antisymm
  · apply value_le
    intro t ht
    by_cases hth : t ≤ 1 / 2
    · exact five_family_upper_half s hs r hr hlo hhi ht.1 hth
    · rw [← clearance_reflection _ t]
      apply five_family_upper_half s hs r hr hlo hhi <;> linarith [ht.2]
  · exact hlower.trans (le_value ht)

theorem five_family_below_threshold (s : ℕ) (hs : 1 ≤ s) :
    value [1, 2, 3, 4, 5 * s] < 1 / 5 := by
  rw [five_family_value s hs]
  have hd : 0 < 5 * (s : ℝ) + 1 := by positivity
  apply (div_lt_iff₀ hd).mpr
  linarith

theorem five_family_distinct (s : ℕ) (_hs : 1 ≤ s) :
    ([1, 2, 3, 4, 5 * s] : List ℕ).Nodup := by
  simp [List.nodup_cons]
  omega

theorem five_family_positive (s : ℕ) (hs : 1 ≤ s) :
    ∀ d ∈ ([1, 2, 3, 4, 5 * s] : List ℕ), 0 < d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega

theorem five_family_primitive (s : ℕ) :
    ([1, 2, 3, 4, 5 * s] : List ℕ).foldr Nat.gcd 0 = 1 := by simp

/-- Every proposed spectrum value is attained by a primitive set of exactly
five distinct positive integer speeds. Exhaustion is a separate theorem. -/
theorem five_family_realizes (s : ℕ) (hs : 1 ≤ s) :
    ∃ ds : List ℕ, ds.length = 5 ∧ ds.Nodup ∧
      (∀ d ∈ ds, 0 < d) ∧ ds.foldr Nat.gcd 0 = 1 ∧
      value ds = (s : ℝ) / (5 * (s : ℝ) + 1) ∧ value ds < 1 / 5 := by
  exact ⟨[1, 2, 3, 4, 5 * s], rfl, five_family_distinct s hs,
    five_family_positive s hs, five_family_primitive s, five_family_value s hs,
    five_family_below_threshold s hs⟩

end Loneliness
end

-- ===== from lean/Conjectures/LonelinessCriticalBase.lean =====
section
/-! Periodicity, permutation invariance, and modular witnesses used to classify
five-speed lists containing a dilation of a critical four-speed list. -/

namespace Loneliness.CriticalFamilies

theorem distance_neg (x : ℝ) : distance (-x) = distance x := by
  simpa using distance_int_sub 0 x

theorem distance_add_int (x : ℝ) (n : ℤ) : distance (x + n) = distance x := by
  calc
    distance (x + n) = distance ((n : ℝ) - (-x)) := by congr 1; ring
    _ = distance (-x) := distance_int_sub n (-x)
    _ = distance x := distance_neg x

theorem clearance_add_int (ds : List ℕ) (t : ℝ) (n : ℤ) :
    clearance ds (t + n) = clearance ds t := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [clearance, ih]
    congr 1
    have heq : (d : ℝ) * (t + n) = (d : ℝ) * t + ((d : ℤ) * n : ℤ) := by
      push_cast
      ring
    rw [heq, distance_add_int]

theorem le_value_any (ds : List ℕ) (t : ℝ) : clearance ds t ≤ value ds := by
  have ht₀ := Int.floor_le t
  have ht₁ := Int.lt_floor_add_one t
  have ht : t - (⌊t⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith
  have heq := clearance_add_int ds (t - (⌊t⌋ : ℝ)) ⌊t⌋
  have ht' : t - (⌊t⌋ : ℝ) + (⌊t⌋ : ℝ) = t := by ring
  rw [ht'] at heq
  rw [heq]
  exact le_value ht

theorem clearance_eq_of_mem {ds es : List ℕ}
    (hmem : ∀ d, d ∈ ds ↔ d ∈ es) (t : ℝ) : clearance ds t = clearance es t := by
  apply le_antisymm
  · exact le_clearance (clearance_le_half ds t)
      (fun d hd => clearance_le_of_mem ((hmem d).mpr hd) t)
  · exact le_clearance (clearance_le_half es t)
      (fun d hd => clearance_le_of_mem ((hmem d).mp hd) t)

theorem value_eq_of_mem {ds es : List ℕ}
    (hmem : ∀ d, d ∈ ds ↔ d ∈ es) : value ds = value es := by
  unfold value
  congr 2
  funext t
  exact clearance_eq_of_mem hmem t

theorem value_perm {ds es : List ℕ} (h : ds.Perm es) : value ds = value es :=
  value_eq_of_mem (fun _ => h.mem_iff)

theorem fifth_distance (m : ℕ) (hm : m % 5 ≠ 0) (j : ℤ) :
    (1 / 5 : ℝ) ≤ distance ((m : ℝ) * ((j : ℝ) + 1 / 5)) := by
  have hmodlt : m % 5 < 5 := Nat.mod_lt m (by decide)
  have hmodlo : 1 ≤ m % 5 := by omega
  have hdecomp : (m : ℝ) = (m % 5 : ℕ) + 5 * (m / 5 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div m 5).symm
  have hmodlo' : (1 : ℝ) ≤ (m % 5 : ℕ) := by exact_mod_cast hmodlo
  have hmodhi' : ((m % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show m % 5 ≤ 4 by omega)
  have hcell : (m : ℝ) * ((j : ℝ) + 1 / 5) -
      (((m : ℤ) * j + (m / 5 : ℕ) : ℤ) : ℝ) = (m % 5 : ℕ) / 5 := by
    norm_num only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    nlinarith
  apply distance_lower_of_cell (k := (m : ℤ) * j + (m / 5 : ℕ))
  · rw [hcell]; linarith
  · rw [hcell]; linarith

theorem fifth_of_all_nonzero_residues (ds : List ℕ)
    (hres : ∀ m ∈ ds, m % 5 ≠ 0) : (1 / 5 : ℝ) ≤ value ds := by
  apply le_trans (b := clearance ds (1 / 5))
  · apply le_clearance (by norm_num)
    intro m hm
    simpa using fifth_distance m (hres m hm) 0
  · exact le_value (by norm_num)

theorem modular_witness (a d : ℕ) (hd : 2 ≤ d) (hcop : Nat.Coprime a d) :
    ∃ (t : ℝ) (j : ℤ), (d : ℝ) * t = (j : ℝ) + 1 / 5 ∧
      (1 / 5 : ℝ) ≤ distance ((a : ℝ) * t) := by
  let δ : ℤ := ((d : ℤ) - (a : ℤ) + 4) / 5
  let n : ℤ := (a : ℤ) + 5 * δ
  let j : ℤ := δ * Nat.gcdA a d
  let k : ℤ := -δ * Nat.gcdB a d
  have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have hnlo : (d : ℤ) ≤ n := by dsimp [n, δ]; omega
  have hnhi : n ≤ 4 * (d : ℤ) := by dsimp [n, δ]; omega
  have hbezout : (1 : ℤ) = (a : ℤ) * Nat.gcdA a d + (d : ℤ) * Nat.gcdB a d := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab a d
  have hmul : (a : ℤ) * j = δ + (d : ℤ) * k := by
    dsimp [j, k]
    nlinarith [congrArg (fun z : ℤ => δ * z) hbezout]
  have hmul' : (a : ℝ) * (j : ℝ) = (δ : ℝ) + (d : ℝ) * (k : ℝ) := by
    exact_mod_cast hmul
  have hn' : (n : ℝ) = (a : ℝ) + 5 * (δ : ℝ) := by dsimp [n]; push_cast; rfl
  have hnlo' : (d : ℝ) ≤ n := by exact_mod_cast hnlo
  have hnhi' : (n : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast hnhi
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let t : ℝ := (5 * (j : ℝ) + 1) / (5 * (d : ℝ))
  have hdt : (d : ℝ) * t = (j : ℝ) + 1 / 5 := by
    dsimp [t]
    field_simp
  have hat : (a : ℝ) * t - (k : ℝ) = (n : ℝ) / (5 * (d : ℝ)) := by
    dsimp [t]
    apply (eq_div_iff (by positivity : (5 * (d : ℝ)) ≠ 0)).mpr
    field_simp
    nlinarith
  refine ⟨t, j, hdt, ?_⟩
  apply distance_lower_of_cell (k := k)
  · rw [hat]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  · rw [hat]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith

theorem fifth_of_dilation (base : List ℕ)
    (hbase : ∀ m ∈ base, m % 5 ≠ 0)
    (a d : ℕ) (hd : 2 ≤ d) (hcop : Nat.Coprime a d) :
    (1 / 5 : ℝ) ≤ value ((base.map (fun m => d * m)) ++ [a]) := by
  obtain ⟨t, j, hdt, hat⟩ := modular_witness a d hd hcop
  apply le_trans (b := clearance ((base.map (fun m => d * m)) ++ [a]) t)
  · apply le_clearance (by norm_num)
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
      have heq : ((d * b : ℕ) : ℝ) * t = (b : ℝ) * ((j : ℝ) + 1 / 5) := by
        push_cast
        rw [mul_comm (d : ℝ), mul_assoc, hdt]
      rw [heq]
      exact fifth_distance b (hbase b hb) j
    · have hma : m = a := List.mem_singleton.mp hm
      subst m
      exact hat
  · exact le_value_any _ t

theorem subset_four_completion {base ds : List ℕ}
    (hbase : base.Nodup) (hlen : base.length = 4)
    (hds : ds.length = 5) (hsub : base ⊆ ds) :
    ∃ a : ℕ, ds.Perm (base ++ [a]) := by
  obtain ⟨xs, hperm, hlist⟩ := List.subperm_iff.mp (hbase.subperm hsub)
  obtain ⟨rest, hr⟩ := hlist.exists_perm_append
  have hp := hperm.symm.trans hr
  have hrl : rest.length = 1 := by
    have hl := hp.length_eq
    simp only [List.length_append] at hl
    omega
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hrl
  exact ⟨a, hp⟩

theorem dvd_gcd_fold {g : ℕ} (ds : List ℕ) (hdiv : ∀ m ∈ ds, g ∣ m) :
    g ∣ ds.foldr Nat.gcd 0 := by
  induction ds with
  | nil => simp
  | cons m ds ih =>
    apply Nat.dvd_gcd (hdiv m (by simp))
    exact ih (fun n hn => hdiv n (by simp [hn]))

theorem primitive_coprime {ds base : List ℕ} {a d : ℕ}
    (hperm : ds.Perm ((base.map (fun m => d * m)) ++ [a]))
    (hprim : ds.foldr Nat.gcd 0 = 1) : Nat.Coprime a d := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.dvd_one.mp
  rw [← hprim]
  apply dvd_gcd_fold
  intro m hm
  have hm' := hperm.mem_iff.mp hm
  rcases List.mem_append.mp hm' with hm' | hm'
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm'
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right a d) b
  · have hma : m = a := List.mem_singleton.mp hm'
    subst m
    exact Nat.gcd_dvd_left a d

end Loneliness.CriticalFamilies
end

-- ===== from lean/Conjectures/LonelinessSubspaceDensity.lean =====
section
/-! Coefficient-rounding density for real subspaces modulo integer vectors.
The theorem proves the density-transfer part of the lattice argument. No
successive-minima product or cube-section-volume estimate is assumed here. -/

namespace Loneliness.SubspaceDensity

open scoped BigOperators

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]

def pointClearance (x : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => distance (x i))

theorem point_le_distance (x : ι → ℝ) (i : ι) :
    pointClearance x ≤ distance (x i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem le_point {r : ℝ} {x : ι → ℝ} (h : ∀ i, r ≤ distance (x i)) :
    r ≤ pointClearance x :=
  Finset.le_inf' _ _ (fun i _ => h i)

theorem point_nonneg (x : ι → ℝ) : 0 ≤ pointClearance x :=
  le_point (fun i => distance_nonneg (x i))

theorem point_le_half (x : ι → ℝ) : pointClearance x ≤ 1 / 2 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (point_le_distance x i).trans (distance_le_half (x i))

theorem point_transfer {x y : ι → ℝ} (z : ι → ℤ) {ε : ℝ}
    (h : ∀ i, |x i - (z i : ℝ) - y i| ≤ ε) :
    pointClearance x ≤ pointClearance y + ε := by
  have hlow : pointClearance x - ε ≤ pointClearance y := by
    apply le_point
    intro i
    have hp := point_le_distance x i
    have hperiod : distance (x i - (z i : ℝ)) = distance (x i) := by
      have ht := CriticalFamilies.distance_add_int (x i - (z i : ℝ)) (z i)
      simpa using ht.symm
    have hd := distance_le_add (x i - (z i : ℝ)) (y i)
    rw [hperiod] at hd
    linarith [h i]
  linarith

def spaceValue (E : Submodule ℝ (ι → ℝ)) : ℝ :=
  sSup (pointClearance '' (E : Set (ι → ℝ)))

theorem space_image_nonempty (E : Submodule ℝ (ι → ℝ)) :
    (pointClearance '' (E : Set (ι → ℝ))).Nonempty :=
  ⟨pointClearance 0, 0, E.zero_mem, rfl⟩

theorem space_image_bddAbove (E : Submodule ℝ (ι → ℝ)) :
    BddAbove (pointClearance '' (E : Set (ι → ℝ))) := by
  refine ⟨1 / 2, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact point_le_half x

theorem point_le_spaceValue {E : Submodule ℝ (ι → ℝ)} {x : ι → ℝ} (hx : x ∈ E) :
    pointClearance x ≤ spaceValue E :=
  le_csSup (space_image_bddAbove E) ⟨x, hx, rfl⟩

theorem spaceValue_le {E : Submodule ℝ (ι → ℝ)} {r : ℝ}
    (h : ∀ x ∈ E, pointClearance x ≤ r) : spaceValue E ≤ r := by
  apply csSup_le (space_image_nonempty E)
  rintro y ⟨x, hx, rfl⟩
  exact h x hx

theorem spaceValue_mono {E F : Submodule ℝ (ι → ℝ)} (h : E ≤ F) :
    spaceValue E ≤ spaceValue F :=
  spaceValue_le (fun _ hx => point_le_spaceValue (h hx))

def integerVector (z : ι → ℤ) : ι → ℝ := fun i => (z i : ℝ)

omit [Fintype ι] [Nonempty ι] in
theorem coefficient_rounding
    (E : Submodule ℝ (ι → ℝ))
    (w : κ → ι → ℤ) (v : κ → ι → ℝ) (hv : ∀ i, v i ∈ E)
    (r : κ → ℝ) (hr : ∀ i a, |(w i a : ℝ) - v i a| ≤ r i)
    (e : ι → ℝ) (he : e ∈ E) (b : κ → ℝ) :
    ∃ y ∈ E, ∃ z : ι → ℤ, ∀ a,
      |(e + ∑ i, b i • integerVector (w i)) a - (z a : ℝ) - y a| ≤
        (1 / 2 : ℝ) * ∑ i, r i := by
  classical
  let y : ι → ℝ := e + ∑ i, (b i - (round (b i) : ℝ)) • v i
  let z : ι → ℤ := fun a => ∑ i, round (b i) * w i a
  have hy : y ∈ E := by
    apply E.add_mem he
    apply Submodule.sum_mem
    intro i hi
    exact E.smul_mem _ (hv i)
  refine ⟨y, hy, z, ?_⟩
  intro a
  have hcoord : (e + ∑ i, b i • integerVector (w i)) a - (z a : ℝ) - y a =
      ∑ i, (b i - (round (b i) : ℝ)) * ((w i a : ℝ) - v i a) := by
    calc
      _ = (∑ i, b i * (w i a : ℝ)) -
          (∑ i, (round (b i) : ℝ) * (w i a : ℝ)) -
          (∑ i, (b i - (round (b i) : ℝ)) * v i a) := by
        simp only [y, z, integerVector, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
        ring
      _ = _ := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  rw [hcoord]
  calc
    _ ≤ ∑ i, |(b i - (round (b i) : ℝ)) * ((w i a : ℝ) - v i a)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (1 / 2 : ℝ) * r i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (abs_sub_round (b i)) (hr i a) (abs_nonneg _) (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ i, r i := (Finset.mul_sum _ _ _).symm

omit [Fintype ι] [Nonempty ι] in
theorem extension_density
    (E : Submodule ℝ (ι → ℝ))
    (w : κ → ι → ℤ) (v : κ → ι → ℝ) (hv : ∀ i, v i ∈ E)
    (r : κ → ℝ) (hr : ∀ i a, |(w i a : ℝ) - v i a| ≤ r i)
    {x : ι → ℝ}
    (hx : x ∈ E ⊔ Submodule.span ℝ (Set.range (fun i => integerVector (w i)))) :
    ∃ y ∈ E, ∃ z : ι → ℤ, ∀ a,
      |x a - (z a : ℝ) - y a| ≤ (1 / 2 : ℝ) * ∑ i, r i := by
  obtain ⟨e, he, u, hu, hxu⟩ := Submodule.mem_sup.mp hx
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  rw [← hb] at hxu
  rw [← hxu]
  exact coefficient_rounding E w v hv r hr e he b

theorem extension_value_bound
    (E : Submodule ℝ (ι → ℝ))
    (w : κ → ι → ℤ) (v : κ → ι → ℝ) (hv : ∀ i, v i ∈ E)
    (r : κ → ℝ) (hr : ∀ i a, |(w i a : ℝ) - v i a| ≤ r i) :
    spaceValue (E ⊔ Submodule.span ℝ (Set.range (fun i => integerVector (w i)))) ≤
      spaceValue E + (1 / 2 : ℝ) * ∑ i, r i := by
  apply spaceValue_le
  intro x hx
  obtain ⟨y, hy, z, hdist⟩ := extension_density E w v hv r hr hx
  exact (point_transfer z hdist).trans
    (add_le_add (point_le_spaceValue hy) le_rfl)

theorem extension_value_lower
    (E : Submodule ℝ (ι → ℝ))
    (w : κ → ι → ℤ) (v : κ → ι → ℝ) (hv : ∀ i, v i ∈ E)
    (r : κ → ℝ) (hr : ∀ i a, |(w i a : ℝ) - v i a| ≤ r i) :
    spaceValue (E ⊔ Submodule.span ℝ (Set.range (fun i => integerVector (w i)))) -
        (1 / 2 : ℝ) * ∑ i, r i ≤ spaceValue E := by
  linarith [extension_value_bound E w v hv r hr]

theorem extension_value_bound_norm
    (E : Submodule ℝ (ι → ℝ))
    (w : κ → ι → ℤ) (v : κ → ι → ℝ) (hv : ∀ i, v i ∈ E) :
    spaceValue (E ⊔ Submodule.span ℝ (Set.range (fun i => integerVector (w i)))) ≤
      spaceValue E + (1 / 2 : ℝ) * ∑ i, ‖integerVector (w i) - v i‖ := by
  apply extension_value_bound E w v hv
  intro i a
  simpa only [Pi.sub_apply, integerVector, Real.norm_eq_abs] using
    norm_le_pi_norm (integerVector (w i) - v i) a

theorem pointClearance_speeds {n : ℕ} (v : Fin (n + 1) → ℕ) (t : ℝ) :
    pointClearance (t • (fun i => (v i : ℝ))) = clearance (List.ofFn v) t := by
  apply le_antisymm
  · apply le_clearance (point_le_half _)
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using
      point_le_distance (t • (fun i => (v i : ℝ))) i
  · apply le_point
    intro i
    have hmem : v i ∈ List.ofFn v := List.mem_ofFn.mpr ⟨i, rfl⟩
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using clearance_le_of_mem hmem t

theorem spaceValue_speed_line {n : ℕ} (v : Fin (n + 1) → ℕ) :
    spaceValue (Submodule.span ℝ {fun i => (v i : ℝ)}) = value (List.ofFn v) := by
  apply le_antisymm
  · apply spaceValue_le
    intro x hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [pointClearance_speeds]
    exact CriticalFamilies.le_value_any _ t
  · apply value_le
    intro t ht
    rw [← pointClearance_speeds]
    apply point_le_spaceValue
    exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)

end

end Loneliness.SubspaceDensity
end

-- ===== from lean/Conjectures/LonelinessHyperplaneArithmetic.lean =====
section
/-! Integer normals and explicit finite Bézout coefficients. Primitivity is
the literal gcd-one condition on the absolute integer coordinates. -/

namespace Loneliness.Hyperplane

open scoped BigOperators
open Loneliness.SubspaceDensity

noncomputable section

variable {ι : Type*}

/-- The gcd of finitely many integer coordinates is an integer linear
combination of those coordinates, including negative and zero entries. -/
theorem finset_bezout (s : Finset ι) (m : ι → ℤ) :
    ∃ e : ι → ℤ, ∑ i ∈ s, m i * e i =
      ((s.gcd (fun i => (m i).natAbs) : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨e, he⟩ := ih
    let d : ℕ := s.gcd (fun i => (m i).natAbs)
    let ca : ℤ := Int.gcdA (m a) (d : ℤ)
    let cb : ℤ := Int.gcdB (m a) (d : ℤ)
    refine ⟨fun i => if i = a then ca else cb * e i, ?_⟩
    rw [Finset.sum_insert ha, Finset.gcd_insert]
    dsimp only
    rw [if_pos rfl]
    change m a * ca + (∑ i ∈ s, m i * (if i = a then ca else cb * e i)) =
      (Nat.gcd (m a).natAbs d : ℤ)
    calc
      _ = m a * ca + cb * (∑ i ∈ s, m i * e i) := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hia : i ≠ a := by
          intro h
          subst i
          exact ha hi
        rw [if_neg hia]
        ring
      _ = m a * ca + cb * (d : ℤ) := by rw [he]
      _ = m a * Int.gcdA (m a) (d : ℤ) +
          (d : ℤ) * Int.gcdB (m a) (d : ℤ) := by
        dsimp only [ca, cb]
        ring
      _ = (Int.gcd (m a) (d : ℤ) : ℤ) :=
        (Int.gcd_eq_gcd_ab (m a) (d : ℤ)).symm
      _ = (Nat.gcd (m a).natAbs d : ℤ) := by
        rw [Int.gcd_def, Int.natAbs_natCast]

variable [Fintype ι]

def PrimitiveNormal (m : ι → ℤ) : Prop :=
  Finset.univ.gcd (fun i => (m i).natAbs) = 1

def pairing (m : ι → ℤ) (x : ι → ℝ) : ℝ :=
  ∑ i, (m i : ℝ) * x i

def normalMass (m : ι → ℤ) : ℝ :=
  ∑ i, |(m i : ℝ)|

theorem primitive_bezout (m : ι → ℤ) (hm : PrimitiveNormal m) :
    ∃ e : ι → ℤ, ∑ i, m i * e i = 1 := by
  obtain ⟨e, he⟩ := finset_bezout Finset.univ m
  change Finset.univ.gcd (fun i => (m i).natAbs) = 1 at hm
  rw [hm] at he
  exact ⟨e, he⟩

theorem primitive_exists_nonzero (m : ι → ℤ) (hm : PrimitiveNormal m) :
    ∃ i, m i ≠ 0 := by
  obtain ⟨e, he⟩ := primitive_bezout m hm
  by_contra h
  have hz : ∀ i, m i = 0 := fun i => not_not.mp (fun hi => h ⟨i, hi⟩)
  simp [hz] at he

theorem one_le_normalMass (m : ι → ℤ) (hm : PrimitiveNormal m) :
    1 ≤ normalMass m := by
  obtain ⟨i, hi⟩ := primitive_exists_nonzero m hm
  have hiN : 1 ≤ (m i).natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hi)
  have hiR : (1 : ℝ) ≤ |(m i : ℝ)| := by
    have h : (1 : ℝ) ≤ ((m i).natAbs : ℝ) := by exact_mod_cast hiN
    simpa only [Nat.cast_natAbs, Int.cast_abs] using h
  exact hiR.trans (Finset.single_le_sum
    (fun j _ => abs_nonneg (m j : ℝ)) (Finset.mem_univ i))

theorem normalMass_pos (m : ι → ℤ) (hm : PrimitiveNormal m) :
    0 < normalMass m := lt_of_lt_of_le (by norm_num) (one_le_normalMass m hm)

@[simp] theorem pairing_zero (m : ι → ℤ) : pairing m 0 = 0 := by
  simp [pairing]

theorem pairing_add (m : ι → ℤ) (x y : ι → ℝ) :
    pairing m (x + y) = pairing m x + pairing m y := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

theorem pairing_sub (m : ι → ℤ) (x y : ι → ℝ) :
    pairing m (x - y) = pairing m x - pairing m y := by
  simp [pairing, mul_sub, Finset.sum_sub_distrib]

theorem pairing_smul (m : ι → ℤ) (r : ℝ) (x : ι → ℝ) :
    pairing m (r • x) = r * pairing m x := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pairing_integerVector (m e : ι → ℤ) :
    pairing m (integerVector e) = (∑ i, m i * e i : ℤ) := by
  simp [pairing, integerVector]

/-- At a zero coordinate either sign is available; this definition chooses
one. Every coordinate therefore has absolute value one. -/
def signChoice (m : ι → ℤ) : ι → ℝ :=
  fun i => if 0 ≤ (m i : ℝ) then 1 else -1

omit [Fintype ι] in
theorem abs_signChoice (m : ι → ℤ) (i : ι) : |signChoice m i| = 1 := by
  unfold signChoice
  split_ifs <;> norm_num

theorem pairing_signChoice (m : ι → ℤ) :
    pairing m (signChoice m) = normalMass m := by
  unfold pairing normalMass
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 ≤ (m i : ℝ)
  · simp [signChoice, hi, abs_of_nonneg hi]
  · simp [signChoice, hi, abs_of_neg (lt_of_not_ge hi)]

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneBasic.lean =====
section
/-! Circular distance identities and actual shifted real-space and
integer-velocity suprema. The velocity supremum is attained. -/

namespace Loneliness.Hyperplane

open scoped BigOperators
open Loneliness.SubspaceDensity

noncomputable section

theorem distance_half_sub_of_abs_le_half (x : ℝ) (hx : |x| ≤ 1 / 2) :
    distance (1 / 2 - x) = 1 / 2 - |x| := by
  have hlow : 1 / 2 - |x| ≤ distance (1 / 2 - x) := by
    apply distance_lower_of_cell (k := 0)
    · norm_num only [Int.cast_zero, sub_zero]
      linarith [le_abs_self x]
    · norm_num only [Int.cast_zero, sub_zero]
      linarith [neg_le_abs x]
  apply le_antisymm ?_ hlow
  by_cases hsign : 0 ≤ x
  · have hx' : x ≤ 1 / 2 := (le_abs_self x).trans hx
    have h := distance_le_int (1 / 2 - x) 0
    rw [Int.cast_zero, sub_zero, abs_of_nonneg (by linarith : 0 ≤ 1 / 2 - x)] at h
    simpa only [abs_of_nonneg hsign] using h
  · have hx' : -(1 / 2 : ℝ) ≤ x := by linarith [neg_le_abs x]
    have h := distance_le_int (1 / 2 - x) 1
    rw [Int.cast_one, abs_of_nonpos (by linarith : 1 / 2 - x - 1 ≤ 0)] at h
    rw [abs_of_nonpos (le_of_lt (lt_of_not_ge hsign))]
    linarith

theorem distance_half_sub (x : ℝ) :
    distance (1 / 2 - x) = 1 / 2 - distance x := by
  have h := distance_half_sub_of_abs_le_half
    (x - (round x : ℝ)) (abs_sub_round x)
  have he : 1 / 2 - (x - (round x : ℝ)) =
      (1 / 2 - x) + (round x : ℝ) := by ring
  rw [he, CriticalFamilies.distance_add_int] at h
  exact h

variable {ι : Type*} [Fintype ι]

theorem distance_pairing_le (m : ι → ℤ) (x : ι → ℝ) :
    distance (pairing m x) ≤ ∑ i, |(m i : ℝ)| * distance (x i) := by
  let z : ℤ := ∑ i, m i * round (x i)
  have he : pairing m x - (z : ℝ) =
      ∑ i, (m i : ℝ) * (x i - (round (x i) : ℝ)) := by
    simp only [pairing, z, Int.cast_sum, Int.cast_mul,
      mul_sub, Finset.sum_sub_distrib]
  calc
    distance (pairing m x) ≤ |pairing m x - (z : ℝ)| := distance_le_int _ z
    _ = |∑ i, (m i : ℝ) * (x i - (round (x i) : ℝ))| := congrArg abs he
    _ ≤ ∑ i, |(m i : ℝ) * (x i - (round (x i) : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |(m i : ℝ)| * distance (x i) := by simp only [abs_mul, distance]

def relationSpace (m : ι → ℤ) : Submodule ℝ (ι → ℝ) where
  carrier := {x | pairing m x = 0}
  zero_mem' := pairing_zero m
  add_mem' := by
    intro x y hx hy
    change pairing m (x + y) = 0
    rw [pairing_add, hx, hy, add_zero]
  smul_mem' := by
    intro r x hx
    change pairing m (r • x) = 0
    rw [pairing_smul, hx, mul_zero]

@[simp] theorem mem_relationSpace (m : ι → ℤ) (x : ι → ℝ) :
    x ∈ relationSpace m ↔ pairing m x = 0 := Iff.rfl

def centerMinus (s : ι → ℝ) : ι → ℝ := fun i => 1 / 2 - s i

def predictedValue (m : ι → ℤ) (s : ι → ℝ) : ℝ :=
  1 / 2 - distance (pairing m (centerMinus s)) / normalMass m

variable [Nonempty ι]

def shiftedSpaceValue (E : Submodule ℝ (ι → ℝ)) (s : ι → ℝ) : ℝ :=
  sSup ((fun x => pointClearance (s + x)) '' (E : Set (ι → ℝ)))

theorem shifted_space_image_nonempty (E : Submodule ℝ (ι → ℝ)) (s : ι → ℝ) :
    ((fun x => pointClearance (s + x)) '' (E : Set (ι → ℝ))).Nonempty :=
  ⟨pointClearance (s + 0), 0, E.zero_mem, rfl⟩

theorem shifted_space_image_bddAbove (E : Submodule ℝ (ι → ℝ)) (s : ι → ℝ) :
    BddAbove ((fun x => pointClearance (s + x)) '' (E : Set (ι → ℝ))) := by
  refine ⟨1 / 2, ?_⟩
  rintro y ⟨x, _, rfl⟩
  exact point_le_half (s + x)

theorem point_le_shiftedSpaceValue {E : Submodule ℝ (ι → ℝ)} (s : ι → ℝ)
    {x : ι → ℝ} (hx : x ∈ E) :
    pointClearance (s + x) ≤ shiftedSpaceValue E s :=
  le_csSup (shifted_space_image_bddAbove E s) ⟨x, hx, rfl⟩

theorem shiftedSpaceValue_le {E : Submodule ℝ (ι → ℝ)} {s : ι → ℝ} {r : ℝ}
    (h : ∀ x ∈ E, pointClearance (s + x) ≤ r) : shiftedSpaceValue E s ≤ r := by
  apply csSup_le (shifted_space_image_nonempty E s)
  rintro y ⟨x, hx, rfl⟩
  exact h x hx

def shiftedVelocityValue (v : ι → ℤ) (s : ι → ℝ) : ℝ :=
  sSup ((fun t : ℝ => pointClearance (s + t • integerVector v)) '' Set.Icc 0 1)

theorem shifted_velocity_image_nonempty (v : ι → ℤ) (s : ι → ℝ) :
    ((fun t : ℝ => pointClearance (s + t • integerVector v)) '' Set.Icc 0 1).Nonempty :=
  ⟨pointClearance (s + 0 • integerVector v), 0, by norm_num, rfl⟩

theorem shifted_velocity_image_bddAbove (v : ι → ℤ) (s : ι → ℝ) :
    BddAbove ((fun t : ℝ => pointClearance (s + t • integerVector v)) '' Set.Icc 0 1) := by
  refine ⟨1 / 2, ?_⟩
  rintro y ⟨t, _, rfl⟩
  exact point_le_half (s + t • integerVector v)

theorem le_shiftedVelocityValue (v : ι → ℤ) (s : ι → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pointClearance (s + t • integerVector v) ≤ shiftedVelocityValue v s :=
  le_csSup (shifted_velocity_image_bddAbove v s) ⟨t, ht, rfl⟩

theorem shiftedVelocityValue_le {v : ι → ℤ} {s : ι → ℝ} {r : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, pointClearance (s + t • integerVector v) ≤ r) :
    shiftedVelocityValue v s ≤ r := by
  apply csSup_le (shifted_velocity_image_nonempty v s)
  rintro y ⟨t, ht, rfl⟩
  exact h t ht

theorem continuous_shifted_velocity_clearance (v : ι → ℤ) (s : ι → ℝ) :
    Continuous (fun t : ℝ => pointClearance (s + t • integerVector v)) := by
  unfold pointClearance
  apply Continuous.finset_inf'_apply Finset.univ_nonempty
  intro i _
  change Continuous (fun t : ℝ => distance (s i + t * (v i : ℝ)))
  exact continuous_distance.comp (continuous_const.add (continuous_id.mul continuous_const))

theorem shiftedVelocityValue_max (v : ι → ℤ) (s : ι → ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      pointClearance (s + t • integerVector v) = shiftedVelocityValue v s := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩)
    (continuous_shifted_velocity_clearance v s).continuousOn
  exact ⟨t, ht, le_antisymm (le_shiftedVelocityValue v s ht)
    (shiftedVelocityValue_le hmax)⟩

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneLattice.lean =====
section
/-! Elementary integer linear algebra for the hyperplane counting
argument. Primitivity turns a rational dependence of integer normals into
an integer multiple. Two independent normals determine two coordinates
once the other coordinates are fixed. -/

namespace Loneliness.Hyperplane

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def integerPairing (m v : ι → ℤ) : ℤ := ∑ i, m i * v i

@[simp] theorem integerPairing_zero (m : ι → ℤ) : integerPairing m 0 = 0 := by
  simp [integerPairing]

theorem integerPairing_comm (m v : ι → ℤ) : integerPairing m v = integerPairing v m := by
  simp only [integerPairing, mul_comm]

theorem integerPairing_add (m x y : ι → ℤ) :
    integerPairing m (x + y) = integerPairing m x + integerPairing m y := by
  simp [integerPairing, mul_add, Finset.sum_add_distrib]

theorem integerPairing_sub (m x y : ι → ℤ) :
    integerPairing m (x - y) = integerPairing m x - integerPairing m y := by
  simp [integerPairing, mul_sub, Finset.sum_sub_distrib]

theorem integerPairing_smul (m : ι → ℤ) (c : ℤ) (x : ι → ℤ) :
    integerPairing m (c • x) = c * integerPairing m x := by
  simp only [integerPairing, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem integerPairing_single [DecidableEq ι] (m : ι → ℤ) (j : ι) (a : ℤ) :
    integerPairing m (Pi.single j a) = m j * a := by
  simp [integerPairing, Pi.single_apply, mul_ite]

/-- The projection of a coordinate vector to the integer kernel using
an explicit Bézout vector. -/
def kernelDirection (m e : ι → ℤ) (j : ι) : ι → ℤ := by
  classical
  exact Pi.single j 1 - m j • e

theorem integerPairing_kernelDirection (m e b : ι → ℤ) (j : ι) :
    integerPairing b (kernelDirection m e j) = b j - m j * integerPairing b e := by
  classical
  rw [kernelDirection, integerPairing_sub, integerPairing_single, integerPairing_smul,
    mul_one]

theorem kernelDirection_mem (m e : ι → ℤ) (he : integerPairing m e = 1) (j : ι) :
    integerPairing m (kernelDirection m e j) = 0 := by
  rw [integerPairing_kernelDirection, he, mul_one, sub_self]

/-- Every integer frequency outside the normal's integer span is detected
by an integer vector in the kernel. -/
theorem exists_integer_kernel_separator
    (m : ι → ℤ) (hm : PrimitiveNormal m) (b : ι → ℤ)
    (hb : ¬ ∃ c : ℤ, b = c • m) :
    ∃ z : ι → ℤ, integerPairing m z = 0 ∧ integerPairing b z ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := primitive_bezout m hm
  change integerPairing m e = 1 at he
  let c := integerPairing b e
  have hj : ∃ j, b j ≠ c * m j := by
    by_contra h
    apply hb
    refine ⟨c, ?_⟩
    ext j
    change b j = c * m j
    exact not_not.mp (fun hne => h ⟨j, hne⟩)
  obtain ⟨j, hj⟩ := hj
  refine ⟨kernelDirection m e j, kernelDirection_mem m e he j, ?_⟩
  rw [integerPairing_kernelDirection]
  apply sub_ne_zero.mpr
  simpa only [mul_comm] using hj

theorem integer_annihilator_iff
    (m : ι → ℤ) (hm : PrimitiveNormal m) (b : ι → ℤ) :
    (∀ z : ι → ℤ, integerPairing m z = 0 → integerPairing b z = 0) ↔
      ∃ c : ℤ, b = c • m := by
  constructor
  · intro h
    by_contra hb
    obtain ⟨z, hmz, hbz⟩ := exists_integer_kernel_separator m hm b hb
    exact hbz (h z hmz)
  · rintro ⟨c, rfl⟩ z hz
    rw [integerPairing_comm (c • m) z, integerPairing_smul,
      integerPairing_comm z m, hz, mul_zero]

/-- A primitive normal and an integer frequency outside its integer span
have a nonzero two-by-two minor. -/
theorem exists_nonzero_minor
    (m : ι → ℤ) (hm : PrimitiveNormal m) (b : ι → ℤ)
    (hb : ¬ ∃ c : ℤ, b = c • m) :
    ∃ p q : ι, p ≠ q ∧ m p * b q - m q * b p ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := primitive_bezout m hm
  change integerPairing m e = 1 at he
  by_contra h
  have hdet : ∀ p q : ι, m p * b q = m q * b p := by
    intro p q
    by_cases hpq : p = q
    · subst q
      rfl
    · apply sub_eq_zero.mp
      exact not_not.mp (fun hn => h ⟨p, q, hpq, hn⟩)
  apply hb
  refine ⟨integerPairing b e, ?_⟩
  ext q
  change b q = integerPairing b e * m q
  calc
    b q = integerPairing m e * b q := by rw [he, one_mul]
    _ = ∑ p, (m p * e p) * b q := by rw [integerPairing, Finset.sum_mul]
    _ = ∑ p, (b p * e p) * m q := by
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = (m p * b q) * e p := by ring
        _ = (m q * b p) * e p := by rw [hdet p q]
        _ = _ := by ring
    _ = integerPairing b e * m q := by rw [integerPairing, Finset.sum_mul]

private theorem integerPairing_eq_two_terms
    (m z : ι → ℤ) (p q : ι) (hpq : p ≠ q)
    (hz : ∀ i, i ≠ p → i ≠ q → z i = 0) :
    integerPairing m z = m p * z p + m q * z q := by
  classical
  calc
    integerPairing m z =
        ∑ i, ((if i = p then m p * z p else 0) +
          (if i = q then m q * z q else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hip : i = p
      · subst i
        simp [hpq]
      · by_cases hiq : i = q
        · subst i
          simp [hpq.symm]
        · simp [hip, hiq, hz i hip hiq]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Two independent integer linear equations determine their two pivot
coordinates from all remaining coordinates. -/
theorem eq_of_pairings_eq_of_eq_off
    (m b : ι → ℤ) (p q : ι) (hpq : p ≠ q)
    (hdet : m p * b q - m q * b p ≠ 0)
    (x y : ι → ℤ)
    (hm : integerPairing m x = integerPairing m y)
    (hb : integerPairing b x = integerPairing b y)
    (hxy : ∀ i, i ≠ p → i ≠ q → x i = y i) : x = y := by
  let z := x - y
  have hz : ∀ i, i ≠ p → i ≠ q → z i = 0 := by
    intro i hip hiq
    change x i - y i = 0
    exact sub_eq_zero.mpr (hxy i hip hiq)
  have hmz : m p * z p + m q * z q = 0 := by
    rw [← integerPairing_eq_two_terms m z p q hpq hz]
    change integerPairing m (x - y) = 0
    rw [integerPairing_sub, hm, sub_self]
  have hbz : b p * z p + b q * z q = 0 := by
    rw [← integerPairing_eq_two_terms b z p q hpq hz]
    change integerPairing b (x - y) = 0
    rw [integerPairing_sub, hb, sub_self]
  have hzp : z p = 0 := by
    have h : (m p * b q - m q * b p) * z p = 0 := by
      calc
        _ = b q * (m p * z p + m q * z q) -
            m q * (b p * z p + b q * z q) := by ring
        _ = 0 := by rw [hmz, hbz]; ring
    exact (mul_eq_zero.mp h).resolve_left hdet
  have hzq : z q = 0 := by
    have h : (m p * b q - m q * b p) * z q = 0 := by
      calc
        _ = m p * (b p * z p + b q * z q) -
            b p * (m p * z p + m q * z q) := by ring
        _ = 0 := by rw [hmz, hbz]; ring
    exact (mul_eq_zero.mp h).resolve_left hdet
  ext i
  by_cases hip : i = p
  · subst i
    exact sub_eq_zero.mp hzp
  · by_cases hiq : i = q
    · subst i
      exact sub_eq_zero.mp hzq
    · exact hxy i hip hiq

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneCounting.lean =====
section
/-! Exact upper counts for the exceptional velocities in a finite box.
The proof uses coordinate restriction, not lattice asymptotics. Each
additional independent integer relation costs one power of the box size. -/

namespace Loneliness.Hyperplane

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_away_from_pair (p q : ι) (hpq : p ≠ q) :
    Fintype.card {i : ι // i ≠ p ∧ i ≠ q} = Fintype.card ι - 2 := by
  have hq : q ∈ (Finset.univ : Finset ι).erase p := by simp [hpq.symm]
  calc
    _ = (((Finset.univ : Finset ι).erase p).erase q).card := by
      apply Fintype.card_of_subtype
      intro i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact and_comm
    _ = (Fintype.card ι - 1) - 1 := by
      rw [Finset.card_erase_of_mem hq,
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
    _ = _ := by omega

/-- Two independent linear equations leave at most one choice of the
two pivot coordinates for each assignment of the other coordinates. -/
theorem two_relation_fiber_card_le
    {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℤ) (ha : Function.Injective a)
    (m b : ι → ℤ) (p q : ι) (hpq : p ≠ q)
    (hdet : m p * b q - m q * b p ≠ 0) (r s : ℤ) :
    (Finset.univ.filter (fun v : ι → α =>
      integerPairing m (fun i => a (v i)) = r ∧
        integerPairing b (fun i => a (v i)) = s)).card ≤
      Fintype.card α ^ (Fintype.card ι - 2) := by
  classical
  let X := {v : ι → α //
    integerPairing m (fun i => a (v i)) = r ∧
      integerPairing b (fun i => a (v i)) = s}
  let R : X → ({i : ι // i ≠ p ∧ i ≠ q} → α) := fun v i => v.1 i.1
  have hR : Function.Injective R := by
    intro x y hxy
    have heq : (fun i => a (x.1 i)) = fun i => a (y.1 i) := by
      apply eq_of_pairings_eq_of_eq_off m b p q hpq hdet
      · exact x.2.1.trans y.2.1.symm
      · exact x.2.2.trans y.2.2.symm
      · intro i hip hiq
        exact congrArg a (congrFun hxy ⟨i, hip, hiq⟩)
    apply Subtype.ext
    funext i
    exact ha (congrFun heq i)
  have hcard : Fintype.card X ≤ Fintype.card α ^ (Fintype.card ι - 2) := by
    calc
      _ ≤ Fintype.card ({i : ι // i ≠ p ∧ i ≠ q} → α) :=
        Fintype.card_le_of_injective R hR
      _ = _ := by simp [Fintype.card_pi, card_away_from_pair p q hpq]
  simpa only [X, Fintype.card_subtype] using hcard

/-- `Fin N` labels precisely the positive integers from one through `N`. -/
def positiveBoxEntry {N : ℕ} (x : Fin N) : ℤ := ((x : ℕ) : ℤ) + 1

theorem positiveBoxEntry_injective (N : ℕ) :
    Function.Injective (positiveBoxEntry (N := N)) := by
  intro x y h
  apply Fin.ext
  change ((x : ℕ) : ℤ) + 1 = ((y : ℕ) : ℤ) + 1 at h
  exact_mod_cast (add_right_cancel h)

def positiveBoxCoordinates {N : ℕ} (v : ι → Fin N) : ι → ℤ :=
  fun i => positiveBoxEntry (v i)

omit [Fintype ι] [DecidableEq ι] in
theorem positiveBoxCoordinates_bounds {N : ℕ} (v : ι → Fin N) (i : ι) :
    1 ≤ positiveBoxCoordinates v i ∧ positiveBoxCoordinates v i ≤ (N : ℤ) := by
  have hi := (v i).isLt
  change 1 ≤ ((v i : ℕ) : ℤ) + 1 ∧ ((v i : ℕ) : ℤ) + 1 ≤ (N : ℤ)
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem positiveBoxCoordinates_injective (N : ℕ) :
    Function.Injective (positiveBoxCoordinates (ι := ι) (N := N)) := by
  intro x y h
  funext i
  exact positiveBoxEntry_injective N (congrFun h i)

omit [Fintype ι] [DecidableEq ι] in
theorem exists_positiveBoxCoordinates {N : ℕ} (w : ι → ℤ)
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ (N : ℤ)) :
    ∃ v : ι → Fin N, positiveBoxCoordinates v = w := by
  let v : ι → Fin N := fun i => ⟨(w i - 1).toNat, by
    have hi := hw i
    omega⟩
  refine ⟨v, ?_⟩
  funext i
  change (((w i - 1).toNat : ℕ) : ℤ) + 1 = w i
  rw [Int.toNat_of_nonneg (by have hi := (hw i).1; omega)]
  omega

def positiveBoxTwoRelations (m b : ι → ℤ) (N : ℕ) : Finset (ι → Fin N) :=
  Finset.univ.filter (fun v =>
    integerPairing m (positiveBoxCoordinates v) = 0 ∧
      integerPairing b (positiveBoxCoordinates v) = 0)

/-- Exact exceptional-count bound for a primitive normal and one extra
frequency outside its integer span. Distinctness conditions can only
decrease this count. -/
theorem positiveBoxTwoRelations_card_le
    (m : ι → ℤ) (hm : PrimitiveNormal m) (b : ι → ℤ)
    (hb : ¬ ∃ c : ℤ, b = c • m) (N : ℕ) :
    (positiveBoxTwoRelations m b N).card ≤ N ^ (Fintype.card ι - 2) := by
  obtain ⟨p, q, hpq, hdet⟩ := exists_nonzero_minor m hm b hb
  unfold positiveBoxTwoRelations positiveBoxCoordinates
  simpa only [Fintype.card_fin] using
    two_relation_fiber_card_le (positiveBoxEntry (N := N))
      (positiveBoxEntry_injective N) m b p q hpq hdet 0 0

def positiveBoxExceptional (m : ι → ℤ) (B : Finset (ι → ℤ)) (N : ℕ) :
    Finset (ι → Fin N) :=
  Finset.univ.filter (fun v =>
    integerPairing m (positiveBoxCoordinates v) = 0 ∧
      ∃ b ∈ B, integerPairing b (positiveBoxCoordinates v) = 0)

/-- A finite set of nonparallel frequencies gives at most its cardinality
times `N^(k-2)` exceptional positive box vectors. -/
theorem positiveBoxExceptional_card_le
    (m : ι → ℤ) (hm : PrimitiveNormal m) (B : Finset (ι → ℤ))
    (hB : ∀ b ∈ B, ¬ ∃ c : ℤ, b = c • m) (N : ℕ) :
    (positiveBoxExceptional m B N).card ≤ B.card * N ^ (Fintype.card ι - 2) := by
  classical
  have hset : positiveBoxExceptional m B N =
      B.biUnion (fun b => positiveBoxTwoRelations m b N) := by
    ext v
    simp only [positiveBoxExceptional, positiveBoxTwoRelations, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hmv, b, hb, hbv⟩
      exact ⟨b, hb, hmv, hbv⟩
    · rintro ⟨b, hb, hmv, hbv⟩
      exact ⟨hmv, b, hb, hbv⟩
  rw [hset]
  calc
    _ ≤ ∑ b ∈ B, (positiveBoxTwoRelations m b N).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B, N ^ (Fintype.card ι - 2) := by
      apply Finset.sum_le_sum
      intro b hb
      exact positiveBoxTwoRelations_card_le m hm b (hB b hb) N
    _ = _ := by simp

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneDenominator.lean =====
section
/-! An explicit lower count for positive, pairwise distinct integer
velocities on a relation hyperplane. The input is one such integer
velocity. A parameter grid in independent pivot directions then gives
the required power of the box size without an Ehrhart theorem. -/

namespace Loneliness.Hyperplane

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def normalSize (m : ι → ℤ) : ℕ := ∑ i, (m i).natAbs

omit [DecidableEq ι] in
theorem cast_normalSize (m : ι → ℤ) :
    (normalSize m : ℤ) = ∑ i, |m i| := by
  simp [normalSize]

omit [DecidableEq ι] in
theorem abs_le_normalSize (m : ι → ℤ) (i : ι) : |m i| ≤ (normalSize m : ℤ) := by
  rw [cast_normalSize]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (m j)) (Finset.mem_univ i)

omit [DecidableEq ι] in
theorem integerPairing_abs_le (m r : ι → ℤ) (M : ℕ)
    (hr : ∀ i, |r i| ≤ (M : ℤ)) :
    |integerPairing m r| ≤ (normalSize m : ℤ) * (M : ℤ) := by
  calc
    _ ≤ ∑ i, |m i * r i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |m i| * |r i| := by simp only [abs_mul]
    _ ≤ ∑ i, |m i| * (M : ℤ) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hr i) (abs_nonneg (m i)))
    _ = _ := by rw [← Finset.sum_mul, ← cast_normalSize]

def parameterCoordinates (p : ι) {M : ℕ} (r : {i : ι // i ≠ p} → Fin M) : ι → ℤ :=
  fun i => if hi : i = p then 0 else ((r ⟨i, hi⟩ : ℕ) : ℤ)

omit [Fintype ι] in
@[simp] theorem parameterCoordinates_pivot
    (p : ι) {M : ℕ} (r : {i : ι // i ≠ p} → Fin M) :
    parameterCoordinates p r p = 0 := by simp [parameterCoordinates]

omit [Fintype ι] in
theorem parameterCoordinates_off
    (p : ι) {M : ℕ} (r : {i : ι // i ≠ p} → Fin M) (i : {i : ι // i ≠ p}) :
    parameterCoordinates p r i = ((r i : ℕ) : ℤ) := by
  simp [parameterCoordinates, i.2]

omit [Fintype ι] in
theorem parameterCoordinates_abs_le
    (p : ι) {M : ℕ} (r : {i : ι // i ≠ p} → Fin M) (i : ι) :
    |parameterCoordinates p r i| ≤ (M : ℤ) := by
  by_cases hip : i = p
  · subst i
    simp
  · simp [parameterCoordinates, hip]

def boxPerturbation (m : ι → ℤ) (p : ι) {M : ℕ}
    (r : {i : ι // i ≠ p} → Fin M) : ι → ℤ :=
  m p • parameterCoordinates p r -
    Pi.single p (integerPairing m (parameterCoordinates p r))

theorem boxPerturbation_kernel (m : ι → ℤ) (p : ι) {M : ℕ}
    (r : {i : ι // i ≠ p} → Fin M) : integerPairing m (boxPerturbation m p r) = 0 := by
  rw [boxPerturbation, integerPairing_sub, integerPairing_smul, integerPairing_single,
    sub_self]

theorem boxPerturbation_pivot (m : ι → ℤ) (p : ι) {M : ℕ}
    (r : {i : ι // i ≠ p} → Fin M) :
    boxPerturbation m p r p = -integerPairing m (parameterCoordinates p r) := by
  simp [boxPerturbation, zsmul_eq_mul]

theorem boxPerturbation_off (m : ι → ℤ) (p : ι) {M : ℕ}
    (r : {i : ι // i ≠ p} → Fin M) (i : {i : ι // i ≠ p}) :
    boxPerturbation m p r i = m p * ((r i : ℕ) : ℤ) := by
  simp [boxPerturbation, parameterCoordinates, i.2, zsmul_eq_mul,
    Pi.single_eq_of_ne]

theorem boxPerturbation_abs_le (m : ι → ℤ) (p : ι) {M : ℕ}
    (r : {i : ι // i ≠ p} → Fin M) (i : ι) :
    |boxPerturbation m p r i| ≤ (normalSize m : ℤ) * (M : ℤ) := by
  by_cases hip : i = p
  · subst i
    rw [boxPerturbation_pivot, abs_neg]
    exact integerPairing_abs_le m _ M (parameterCoordinates_abs_le p r)
  · rw [boxPerturbation_off m p r ⟨i, hip⟩, abs_mul]
    have hr : |(((r ⟨i, hip⟩ : Fin M) : ℕ) : ℤ)| ≤ (M : ℤ) := by
      have h := parameterCoordinates_abs_le p r i
      rw [parameterCoordinates_off p r ⟨i, hip⟩] at h
      exact h
    exact mul_le_mul (abs_le_normalSize m p) hr (abs_nonneg _) (by positivity)

def gridScale (m : ι → ℤ) (M : ℕ) : ℤ := (2 * (normalSize m : ℤ) + 1) * (M : ℤ)

def gridBoxConstant (m : ι → ℤ) (U : ℕ) : ℕ :=
  (2 * normalSize m + 1) * (U + 1) + normalSize m

omit [DecidableEq ι] in
theorem gridBoxConstant_pos (m : ι → ℤ) (U : ℕ) : 0 < gridBoxConstant m U := by
  unfold gridBoxConstant
  positivity

def gridVector (m u : ι → ℤ) (p : ι) {M : ℕ}
    (r : {i : ι // i ≠ p} → Fin M) : ι → ℤ :=
  gridScale m M • u + boxPerturbation m p r

theorem gridVector_apply (m u : ι → ℤ) (p : ι) {M : ℕ}
    (r : {i : ι // i ≠ p} → Fin M) (i : ι) :
    gridVector m u p r i = gridScale m M * u i + boxPerturbation m p r i := by
  simp [gridVector, zsmul_eq_mul]

theorem gridVector_kernel (m u : ι → ℤ) (hu : integerPairing m u = 0)
    (p : ι) {M : ℕ} (r : {i : ι // i ≠ p} → Fin M) :
    integerPairing m (gridVector m u p r) = 0 := by
  rw [gridVector, integerPairing_add, integerPairing_smul, hu, mul_zero,
    boxPerturbation_kernel, add_zero]

theorem gridVector_bounds (m u : ι → ℤ) (p : ι) (U : ℕ)
    (hu : ∀ i, 0 < u i) (hU : ∀ i, u i ≤ (U : ℤ))
    {M : ℕ} (hM : 1 ≤ M) (r : {i : ι // i ≠ p} → Fin M) (i : ι) :
    1 ≤ gridVector m u p r i ∧
      gridVector m u p r i ≤ (gridBoxConstant m U * M : ℕ) := by
  have hT : 0 ≤ gridScale m M := by unfold gridScale; positivity
  have hUi : (1 : ℤ) ≤ u i := by have hi := hu i; omega
  have hlo := mul_le_mul_of_nonneg_left hUi hT
  have hhi := mul_le_mul_of_nonneg_left (hU i) hT
  have hp := abs_le.mp (boxPerturbation_abs_le m p r i)
  have hMR : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hAR : 0 ≤ (normalSize m : ℤ) := by positivity
  rw [gridVector_apply]
  constructor
  · dsimp only [gridScale] at hlo ⊢
    nlinarith [hp.1, mul_nonneg hAR (le_trans (by norm_num) hMR)]
  · have hstep : gridScale m M * u i + boxPerturbation m p r i ≤
        gridScale m M * ((U : ℤ) + 1) + (normalSize m : ℤ) * (M : ℤ) := by
      nlinarith
    calc
      _ ≤ _ := hstep
      _ = _ := by simp only [gridScale, gridBoxConstant, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one, Nat.cast_ofNat]; ring

theorem gridVector_distinct (m u : ι → ℤ) (p : ι) (hu : Function.Injective u)
    {M : ℕ} (hM : 1 ≤ M) (r : {i : ι // i ≠ p} → Fin M) :
    Function.Injective (gridVector m u p r) := by
  intro i j hij
  by_contra hne
  have huij : u i ≠ u j := fun h => hne (hu h)
  have hdu : (1 : ℤ) ≤ |u i - u j| := by
    have hd : u i - u j ≠ 0 := sub_ne_zero.mpr huij
    have habs : 0 < |u i - u j| := abs_pos.mpr hd
    omega
  have hT : 0 ≤ gridScale m M := by unfold gridScale; positivity
  have hprod : gridScale m M ≤ |gridScale m M * (u i - u j)| := by
    rw [abs_mul, abs_of_nonneg hT]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hdu hT
  have heq : gridScale m M * (u i - u j) =
      boxPerturbation m p r j - boxPerturbation m p r i := by
    rw [gridVector_apply, gridVector_apply] at hij
    nlinarith
  have habs : |boxPerturbation m p r j - boxPerturbation m p r i| ≤
      2 * ((normalSize m : ℤ) * (M : ℤ)) := by
    calc
      _ ≤ |boxPerturbation m p r j| + |boxPerturbation m p r i| := by
        simpa using abs_sub_le (boxPerturbation m p r j) 0 (boxPerturbation m p r i)
      _ ≤ _ := by linarith [boxPerturbation_abs_le m p r j, boxPerturbation_abs_le m p r i]
  rw [heq] at hprod
  have hbad := hprod.trans habs
  have hMR : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  dsimp only [gridScale] at hbad
  nlinarith

theorem gridVector_parameters_injective (m u : ι → ℤ) (p : ι) (hp : m p ≠ 0)
    (M : ℕ) : Function.Injective (gridVector m u p (M := M)) := by
  intro r s hrs
  funext i
  apply Fin.ext
  have hi := congrFun hrs i.1
  rw [gridVector_apply, gridVector_apply, boxPerturbation_off m p r i,
    boxPerturbation_off m p s i] at hi
  have hmul := add_left_cancel hi
  have hcast := (mul_left_cancel₀ hp) hmul
  exact_mod_cast hcast

def positiveBoxAdmissible (m : ι → ℤ) (N : ℕ) : Finset (ι → Fin N) :=
  Finset.univ.filter (fun v =>
    integerPairing m (positiveBoxCoordinates v) = 0 ∧ Function.Injective v)

private theorem card_away_from_one (p : ι) :
    Fintype.card {i : ι // i ≠ p} = Fintype.card ι - 1 := by
  calc
    _ = ((Finset.univ : Finset ι).erase p).card := by
      apply Fintype.card_of_subtype
      intro i
      simp
    _ = _ := by simp

/-- The explicit parameter grid gives `M^(k-1)` admissible velocities in
every box with side at least `gridBoxConstant m U * M`. -/
theorem positiveBoxAdmissible_card_lower_grid
    (m u : ι → ℤ) (p : ι) (hp : m p ≠ 0)
    (hkernel : integerPairing m u = 0) (hpositive : ∀ i, 0 < u i)
    (hdistinct : Function.Injective u) (U : ℕ) (hU : ∀ i, u i ≤ (U : ℤ))
    (M : ℕ) (hM : 1 ≤ M) (N : ℕ) (hN : gridBoxConstant m U * M ≤ N) :
    M ^ (Fintype.card ι - 1) ≤ (positiveBoxAdmissible m N).card := by
  classical
  have hb : ∀ r : {i : ι // i ≠ p} → Fin M, ∀ i,
      1 ≤ gridVector m u p r i ∧ gridVector m u p r i ≤ (N : ℤ) := by
    intro r i
    have hi := gridVector_bounds m u p U hpositive hU hM r i
    refine ⟨hi.1, hi.2.trans ?_⟩
    exact_mod_cast hN
  choose F hF using fun r : {i : ι // i ≠ p} → Fin M =>
    exists_positiveBoxCoordinates (gridVector m u p r) (hb r)
  have hmem : ∀ r, F r ∈ positiveBoxAdmissible m N := by
    intro r
    simp only [positiveBoxAdmissible, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rw [hF r]
      exact gridVector_kernel m u hkernel p r
    · intro i j hij
      have hc : positiveBoxCoordinates (F r) i = positiveBoxCoordinates (F r) j :=
        congrArg positiveBoxEntry hij
      rw [hF r] at hc
      exact gridVector_distinct m u p hdistinct hM r hc
  let G : ({i : ι // i ≠ p} → Fin M) → positiveBoxAdmissible m N :=
    fun r => ⟨F r, hmem r⟩
  have hG : Function.Injective G := by
    intro r s hrs
    apply gridVector_parameters_injective m u p hp M
    calc
      gridVector m u p r = positiveBoxCoordinates (F r) := (hF r).symm
      _ = positiveBoxCoordinates (F s) :=
        congrArg positiveBoxCoordinates (congrArg Subtype.val hrs)
      _ = gridVector m u p s := hF s
  have hcard := Fintype.card_le_of_injective G hG
  simpa only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    card_away_from_one p, Fintype.card_coe] using hcard

theorem positiveBoxAdmissible_card_lower
    (m u : ι → ℤ) (p : ι) (hp : m p ≠ 0)
    (hkernel : integerPairing m u = 0) (hpositive : ∀ i, 0 < u i)
    (hdistinct : Function.Injective u) (U : ℕ) (hU : ∀ i, u i ≤ (U : ℤ))
    (N : ℕ) (hN : gridBoxConstant m U ≤ N) :
    (N / gridBoxConstant m U) ^ (Fintype.card ι - 1) ≤
      (positiveBoxAdmissible m N).card := by
  apply positiveBoxAdmissible_card_lower_grid m u p hp hkernel hpositive hdistinct U hU
  · exact Nat.div_pos hN (gridBoxConstant_pos m U)
  · simpa only [Nat.mul_comm] using Nat.div_mul_le_self N (gridBoxConstant m U)

/-- A single positive, distinct integer kernel point supplies a fixed
positive denominator constant for every sufficiently large box. -/
theorem exists_positiveBoxAdmissible_card_lower
    (m : ι → ℤ) (hm : PrimitiveNormal m) (u : ι → ℤ)
    (hkernel : integerPairing m u = 0) (hpositive : ∀ i, 0 < u i)
    (hdistinct : Function.Injective u) :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, C ≤ N →
      (N / C) ^ (Fintype.card ι - 1) ≤ (positiveBoxAdmissible m N).card := by
  obtain ⟨p, hp⟩ := primitive_exists_nonzero m hm
  have hU : ∀ i, u i ≤ (normalSize u : ℤ) :=
    fun i => (le_abs_self (u i)).trans (abs_le_normalSize u i)
  refine ⟨gridBoxConstant m (normalSize u), gridBoxConstant_pos m (normalSize u), ?_⟩
  intro N hN
  exact positiveBoxAdmissible_card_lower m u p hp hkernel hpositive hdistinct
    (normalSize u) hU N hN

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneAdmissibility.lean =====
section
/-! Real admissibility supplies a positive, distinct integer kernel
point. A rational projection along an integer Bézout vector preserves
the relation. Rational density and a finite common denominator then
discharge the witness hypothesis in the box-count lower bound. -/

namespace Loneliness.Hyperplane

open scoped BigOperators
open Loneliness.SubspaceDensity

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The original admissibility condition uses real coordinates. -/
def RealAdmissible (m : ι → ℤ) : Prop :=
  ∃ x : ι → ℝ, pairing m x = 0 ∧ (∀ i, 0 < x i) ∧ Function.Injective x

def positiveDistinctReal : Set (ι → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ Function.Injective x}

theorem isOpen_positiveDistinctReal : IsOpen (positiveDistinctReal (ι := ι)) := by
  have hpos : IsOpen {x : ι → ℝ | ∀ i, 0 < x i} := by
    simpa only [Set.ofPred_forall] using
      isOpen_iInter_of_finite (fun i : ι =>
        isOpen_lt (continuous_const : Continuous (fun _ : ι → ℝ => (0 : ℝ)))
          (continuous_apply i))
  have hne : IsOpen {x : ι → ℝ | ∀ i, ∀ j : {j : ι // j ≠ i}, x i ≠ x j} := by
    simpa only [Set.ofPred_forall] using
      isOpen_iInter_of_finite (fun i : ι =>
        isOpen_iInter_of_finite (fun j : {j : ι // j ≠ i} =>
          isOpen_ne_fun (continuous_apply i) (continuous_apply j.1)))
  have heq : {x : ι → ℝ | ∀ i, ∀ j : {j : ι // j ≠ i}, x i ≠ x j} =
      {x : ι → ℝ | Function.Injective x} := by
    ext x
    constructor
    · intro hx i j hij
      by_contra h
      exact hx i ⟨j, Ne.symm h⟩ hij
    · intro hx i j hij
      exact j.2 (hx hij).symm
  rw [heq] at hne
  exact hpos.inter hne

def relationProjection (m e : ι → ℤ) (x : ι → ℝ) : ι → ℝ :=
  x - pairing m x • integerVector e

omit [DecidableEq ι] in
theorem continuous_pairing (m : ι → ℤ) : Continuous (pairing m) := by
  unfold pairing
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (continuous_apply i)

omit [DecidableEq ι] in
theorem continuous_relationProjection (m e : ι → ℤ) :
    Continuous (relationProjection m e) :=
  continuous_id.sub ((continuous_pairing m).smul continuous_const)

omit [DecidableEq ι] in
theorem relationProjection_mem (m e : ι → ℤ) (he : integerPairing m e = 1)
    (x : ι → ℝ) : pairing m (relationProjection m e x) = 0 := by
  have heR : pairing m (integerVector e) = 1 := by
    rw [pairing_integerVector]
    exact_mod_cast he
  rw [relationProjection, pairing_sub, pairing_smul, heR, mul_one, sub_self]

omit [DecidableEq ι] in
theorem relationProjection_eq (m e : ι → ℤ) {x : ι → ℝ}
    (hx : pairing m x = 0) : relationProjection m e x = x := by
  simp [relationProjection, hx]

def rationalVector (q : ι → ℚ) : ι → ℝ := fun i => (q i : ℝ)

def rationalRelationProjection (m e : ι → ℤ) (q : ι → ℚ) : ι → ℚ :=
  fun i => q i - (∑ j, (m j : ℚ) * q j) * (e i : ℚ)

omit [DecidableEq ι] in
theorem rationalVector_projection (m e : ι → ℤ) (q : ι → ℚ) :
    rationalVector (rationalRelationProjection m e q) =
      relationProjection m e (rationalVector q) := by
  funext i
  simp [rationalVector, rationalRelationProjection, relationProjection,
    pairing, integerVector]

omit [Fintype ι] [DecidableEq ι] in
theorem denseRange_rationalVector : DenseRange (rationalVector (ι := ι)) :=
  DenseRange.piMap (fun _ : ι => Rat.denseRange_cast)

theorem exists_positive_distinct_rational_kernel
    (m : ι → ℤ) (hm : PrimitiveNormal m) (hreal : RealAdmissible m) :
    ∃ q : ι → ℚ, pairing m (rationalVector q) = 0 ∧
      (∀ i, 0 < q i) ∧ Function.Injective q := by
  obtain ⟨e, he⟩ := primitive_bezout m hm
  change integerPairing m e = 1 at he
  obtain ⟨x, hx, hpos, hinj⟩ := hreal
  let U : Set (ι → ℝ) := (relationProjection m e) ⁻¹' positiveDistinctReal
  have hU : IsOpen U :=
    isOpen_positiveDistinctReal.preimage (continuous_relationProjection m e)
  have hxU : x ∈ U := by
    change (∀ i, 0 < relationProjection m e x i) ∧
      Function.Injective (relationProjection m e x)
    rw [relationProjection_eq m e hx]
    exact ⟨hpos, hinj⟩
  obtain ⟨q, hq⟩ := denseRange_rationalVector.exists_mem_open hU ⟨x, hxU⟩
  let r := rationalRelationProjection m e q
  have hr : rationalVector r = relationProjection m e (rationalVector q) :=
    rationalVector_projection m e q
  have hgood : (∀ i, 0 < rationalVector r i) ∧
      Function.Injective (rationalVector r) := by
    rw [hr]
    exact hq
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [hr]
    exact relationProjection_mem m e he _
  · intro i
    have hi := hgood.1 i
    change (0 : ℝ) < (r i : ℝ) at hi
    exact_mod_cast hi
  · intro i j hij
    apply hgood.2
    exact congrArg (fun z : ℚ => (z : ℝ)) hij

def rationalCommonDenominator (q : ι → ℚ) : ℕ := ∏ i, (q i).den

omit [DecidableEq ι] in
theorem rationalCommonDenominator_pos (q : ι → ℚ) :
    0 < rationalCommonDenominator q := by
  exact Finset.prod_pos (fun i _ => (q i).den_pos)

omit [DecidableEq ι] in
theorem den_dvd_rationalCommonDenominator (q : ι → ℚ) (i : ι) :
    (q i).den ∣ rationalCommonDenominator q :=
  Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)

def clearedRationalVector (q : ι → ℚ) : ι → ℤ :=
  fun i => ((rationalCommonDenominator q / (q i).den : ℕ) : ℤ) * (q i).num

omit [DecidableEq ι] in
theorem cast_clearedRationalVector (q : ι → ℚ) (i : ι) :
    (clearedRationalVector q i : ℚ) = (rationalCommonDenominator q : ℚ) * q i := by
  have hd := Nat.div_mul_cancel (den_dvd_rationalCommonDenominator q i)
  simp only [clearedRationalVector, Int.cast_mul, Int.cast_natCast]
  calc
    ((rationalCommonDenominator q / (q i).den : ℕ) : ℚ) * ((q i).num : ℚ) =
        ((rationalCommonDenominator q / (q i).den : ℕ) : ℚ) *
          (((q i).den : ℚ) * q i) := by rw [Rat.den_mul_eq_num]
    _ = (((rationalCommonDenominator q / (q i).den) * (q i).den : ℕ) : ℚ) * q i := by
      push_cast
      ring
    _ = _ := by rw [hd]

omit [DecidableEq ι] in
theorem integerVector_clearedRationalVector (q : ι → ℚ) :
    integerVector (clearedRationalVector q) =
      (rationalCommonDenominator q : ℝ) • rationalVector q := by
  funext i
  have h := cast_clearedRationalVector q i
  change (clearedRationalVector q i : ℝ) = (rationalCommonDenominator q : ℝ) * (q i : ℝ)
  exact_mod_cast h

/-- The witness is in the literal integer kernel and retains strict
positivity and pairwise distinct coordinates. -/
theorem exists_positive_distinct_integer_kernel
    (m : ι → ℤ) (hm : PrimitiveNormal m) (hreal : RealAdmissible m) :
    ∃ u : ι → ℤ, integerPairing m u = 0 ∧
      (∀ i, 0 < u i) ∧ Function.Injective u := by
  obtain ⟨q, hq, hpos, hinj⟩ := exists_positive_distinct_rational_kernel m hm hreal
  refine ⟨clearedRationalVector q, ?_, ?_, ?_⟩
  · have hz : pairing m (integerVector (clearedRationalVector q)) = 0 := by
      rw [integerVector_clearedRationalVector, pairing_smul, hq, mul_zero]
    rw [pairing_integerVector] at hz
    exact_mod_cast hz
  · intro i
    have hD : (0 : ℚ) < (rationalCommonDenominator q : ℚ) := by
      exact_mod_cast rationalCommonDenominator_pos q
    have hi : (0 : ℚ) < (clearedRationalVector q i : ℚ) := by
      rw [cast_clearedRationalVector]
      exact mul_pos hD (hpos i)
    exact_mod_cast hi
  · intro i j hij
    apply hinj
    have hcast := congrArg (fun z : ℤ => (z : ℚ)) hij
    rw [cast_clearedRationalVector, cast_clearedRationalVector] at hcast
    have hD : (rationalCommonDenominator q : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (rationalCommonDenominator_pos q))
    exact (mul_left_cancel₀ hD) hcast

theorem realAdmissible_iff_integer_witness
    (m : ι → ℤ) (hm : PrimitiveNormal m) :
    RealAdmissible m ↔ ∃ u : ι → ℤ, integerPairing m u = 0 ∧
      (∀ i, 0 < u i) ∧ Function.Injective u := by
  refine ⟨exists_positive_distinct_integer_kernel m hm, ?_⟩
  rintro ⟨u, hu, hpos, hinj⟩
  refine ⟨integerVector u, ?_, ?_, ?_⟩
  · rw [pairing_integerVector]
    exact_mod_cast hu
  · intro i
    change (0 : ℝ) < (u i : ℝ)
    exact_mod_cast hpos i
  · intro i j hij
    apply hinj
    change (u i : ℝ) = (u j : ℝ) at hij
    exact_mod_cast hij

/-- Real admissibility gives the sampling denominator bound with a
fixed positive constant. No lattice-volume asymptotic is assumed. -/
theorem exists_admissible_box_denominator
    (m : ι → ℤ) (hm : PrimitiveNormal m) (hreal : RealAdmissible m) :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, C ≤ N →
      (N / C) ^ (Fintype.card ι - 1) ≤ (positiveBoxAdmissible m N).card := by
  obtain ⟨u, hu, hpos, hinj⟩ := exists_positive_distinct_integer_kernel m hm hreal
  exact exists_positiveBoxAdmissible_card_lower m hm u hu hpos hinj

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneFourierDensity.lean =====
section
/-! Finite integer-frequency approximation on compact subsets of a torus.
Mathlib supplies the global Fourier density theorem and complex Tietze
extension. Their combination applies to every compact subgroup as well. -/

namespace Loneliness.Hyperplane

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def characterSum (c : (ι → ℤ) →₀ ℂ) : C(UnitAddTorus ι, ℂ) :=
  c.sum (fun n a => a • UnitAddTorus.mFourier n)

theorem characterSum_apply (c : (ι → ℤ) →₀ ℂ) (x : UnitAddTorus ι) :
    characterSum c x = ∑ n ∈ c.support, c n * UnitAddTorus.mFourier n x := by
  simp [characterSum, Finsupp.sum, smul_eq_mul]

theorem exists_characterSum_approx (f : C(UnitAddTorus ι, ℂ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : (ι → ℤ) →₀ ℂ, ‖characterSum c - f‖ < ε := by
  have hf : f ∈ (Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := ι)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  change f ∈ closure ((Submodule.span ℂ
    (Set.range (UnitAddTorus.mFourier (d := ι)))) : Set C(UnitAddTorus ι, ℂ)) at hf
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hf ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  refine ⟨c, ?_⟩
  change ‖(c.sum (fun n a => a • UnitAddTorus.mFourier n)) - f‖ < ε
  rw [hc]
  simpa only [dist_eq_norm, norm_sub_rev] using hdist

theorem exists_characterSum_approx_on (K : Set (UnitAddTorus ι)) (hK : IsCompact K)
    (f : C(K, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : (ι → ℤ) →₀ ℂ, ∀ x : K, ‖characterSum c (x : UnitAddTorus ι) - f x‖ < ε := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed f
  obtain ⟨c, hc⟩ := exists_characterSum_approx g ε hε
  refine ⟨c, ?_⟩
  intro x
  have hpoint := ((characterSum c - g).norm_coe_le_norm (x : UnitAddTorus ι)).trans_lt hc
  change ‖characterSum c (x : UnitAddTorus ι) - g (x : UnitAddTorus ι)‖ < ε at hpoint
  have hgx : g (x : UnitAddTorus ι) = f x :=
    congrArg (fun h : C(K, ℂ) => h x) hg
  rw [hgx] at hpoint
  exact hpoint

/-- Every continuous function on a compact subset admits uniform
approximation by an explicit finite set of integer frequencies. -/
theorem exists_finite_character_approx_on
    (K : Set (UnitAddTorus ι)) (hK : IsCompact K) (f : C(K, ℂ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset (ι → ℤ), ∃ a : (ι → ℤ) → ℂ,
      ∀ x : K, ‖(∑ n ∈ S, a n * UnitAddTorus.mFourier n (x : UnitAddTorus ι)) - f x‖ < ε := by
  obtain ⟨c, hc⟩ := exists_characterSum_approx_on K hK f ε hε
  refine ⟨c.support, c, ?_⟩
  intro x
  simpa only [characterSum_apply] using hc x

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneFourier.lean =====
section
/-! Character averages for translation-invariant measures and integer
velocity circles. All circle integrals use the standard volume on the
unit additive circle. -/

namespace Loneliness.Hyperplane

open MeasureTheory
open scoped BigOperators

noncomputable section

section AdditiveCharacters

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
variable (μ : Measure G) [Measure.IsAddLeftInvariant μ]

/-- A nontrivial character has zero average under a translation-invariant
measure. The Bochner convention also makes this true without a separate
integrability assumption. -/
theorem addChar_integral_eq_zero (χ : AddChar G ℂ) {g : G} (hg : χ g ≠ 1) :
    (∫ x, χ x ∂μ) = 0 := by
  have hmul : χ g * (∫ x, χ x ∂μ) = ∫ x, χ x ∂μ := by
    calc
      _ = ∫ x, χ g * χ x ∂μ := (integral_const_mul _ _).symm
      _ = ∫ x, χ (g + x) ∂μ := by
        congr 1
        funext x
        exact (χ.map_add_eq_mul g x).symm
      _ = _ := integral_add_left_eq_self (fun x => χ x) g
  have hz : (χ g - 1) * (∫ x, χ x ∂μ) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hg)

omit [MeasurableAdd G] [μ.IsAddLeftInvariant] in
theorem addChar_integral_eq_one [IsProbabilityMeasure μ]
    (χ : AddChar G ℂ) (hχ : ∀ x, χ x = 1) :
    (∫ x, χ x ∂μ) = 1 := by
  simp [hχ]

end AdditiveCharacters

variable {ι : Type*} [Fintype ι]

/-- The usual multivariate Fourier function as an additive character. -/
def mFourierChar (n : ι → ℤ) : AddChar (UnitAddTorus ι) ℂ where
  toFun := UnitAddTorus.mFourier n
  map_zero_eq_one' := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.zero_apply,
      fourier_eval_zero, Finset.prod_const_one]
  map_add_eq_mul' := by
    intro x y
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply,
      fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
      Finset.prod_mul_distrib]

theorem mFourier_apply_add (n : ι → ℤ) (x y : UnitAddTorus ι) :
    UnitAddTorus.mFourier n (x + y) =
      UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y :=
  (mFourierChar n).map_add_eq_mul x y

def subgroupFourierChar (H : AddSubgroup (UnitAddTorus ι)) (n : ι → ℤ) :
    AddChar H ℂ where
  toFun x := UnitAddTorus.mFourier n (x : UnitAddTorus ι)
  map_zero_eq_one' := (mFourierChar n).map_zero_eq_one
  map_add_eq_mul' x y := (mFourierChar n).map_add_eq_mul x y

/-- Orthogonality on a subgroup requires only its actual invariant
measure and a point that detects the character. -/
theorem integral_subgroup_mFourier_eq_zero
    (H : AddSubgroup (UnitAddTorus ι)) (μ : Measure H)
    [Measure.IsAddLeftInvariant μ] (n : ι → ℤ)
    (h : ∃ x : H, UnitAddTorus.mFourier n (x : UnitAddTorus ι) ≠ 1) :
    (∫ x : H, UnitAddTorus.mFourier n (x : UnitAddTorus ι) ∂μ) = 0 := by
  obtain ⟨x, hx⟩ := h
  exact addChar_integral_eq_zero μ (subgroupFourierChar H n) hx

theorem integral_subgroup_mFourier_eq_one
    (H : AddSubgroup (UnitAddTorus ι)) (μ : Measure H)
    [Measure.IsAddLeftInvariant μ] [IsProbabilityMeasure μ] (n : ι → ℤ)
    (h : ∀ x : H, UnitAddTorus.mFourier n (x : UnitAddTorus ι) = 1) :
    (∫ x : H, UnitAddTorus.mFourier n (x : UnitAddTorus ι) ∂μ) = 1 :=
  addChar_integral_eq_one μ (subgroupFourierChar H n) h

theorem fourier_zsmul (n v : ℤ) (t : UnitAddCircle) :
    fourier n (v • t) = fourier (n * v) t := by
  simp only [fourier_apply, mul_smul]

omit [Fintype ι] in
private theorem prod_fourier (S : Finset ι) (n : ι → ℤ) (t : UnitAddCircle) :
    (∏ i ∈ S, fourier (n i) t) = fourier (∑ i ∈ S, n i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, fourier_zero]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, fourier_add]

/-- Restricting a multivariate character to an integer velocity circle
replaces its frequency by the integer dot product. -/
theorem mFourier_velocity (n v : ι → ℤ) (t : UnitAddCircle) :
    UnitAddTorus.mFourier n (fun i => v i • t) =
      fourier (∑ i, n i * v i) t := by
  change (∏ i, fourier (n i) (v i • t)) = _
  simp only [fourier_zsmul]
  exact prod_fourier Finset.univ (fun i => n i * v i) t

theorem integral_fourier (n : ℤ) :
    (∫ t : UnitAddCircle, fourier n t) = if n = 0 then (1 : ℂ) else 0 := by
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  by_cases hn : n = 0
  · subst n
    simp
  · rw [if_neg hn]
    exact integral_eq_zero_of_add_right_eq_neg
      (μ := (volume : Measure UnitAddCircle))
      (g := (((1 : ℝ) / 2 / (n : ℝ) : ℝ) : UnitAddCircle))
      (fourier_add_half_inv_index hn (by norm_num))

theorem integral_mFourier_velocity (n v : ι → ℤ) :
    (∫ t : UnitAddCircle, UnitAddTorus.mFourier n (fun i => v i • t)) =
      if ∑ i, n i * v i = 0 then (1 : ℂ) else 0 := by
  simp only [mFourier_velocity]
  exact integral_fourier _

theorem integral_mFourier_shifted_velocity
    (n v : ι → ℤ) (s : UnitAddTorus ι) :
    (∫ t : UnitAddCircle, UnitAddTorus.mFourier n (s + fun i => v i • t)) =
      UnitAddTorus.mFourier n s *
        (if ∑ i, n i * v i = 0 then (1 : ℂ) else 0) := by
  simp_rw [mFourier_apply_add]
  rw [integral_const_mul, integral_mFourier_velocity]

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplane.lean =====
section
/-! Exact shifted loneliness on the real hyperplane of a primitive integer
normal. The attaining point is constructed from proved Bézout coefficients.
The orthogonal integer-velocity bound holds at every real time.

This module proves the deterministic part of the fixed-relation note. It
does not claim the probabilistic limit, a rate, or an endpoint frequency. -/

namespace Loneliness.Hyperplane

open scoped BigOperators
open Loneliness.SubspaceDensity

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem hyperplane_point_upper (m : ι → ℤ) (hA : 0 < normalMass m)
    (s x : ι → ℝ) (hx : pairing m x = 0) :
    pointClearance (s + x) ≤ predictedValue m s := by
  let p : ℝ := pointClearance (s + x)
  have hpair : pairing m (centerMinus s - x) = pairing m (centerMinus s) := by
    rw [pairing_sub, hx, sub_zero]
  have hdist := distance_pairing_le m (centerMinus s - x)
  rw [hpair] at hdist
  have hsum : (∑ i, |(m i : ℝ)| * distance ((centerMinus s - x) i)) ≤
      normalMass m * (1 / 2 - p) := by
    rw [normalMass, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left ?_ (abs_nonneg (m i : ℝ))
    have hc := point_le_distance (s + x) i
    have he : (centerMinus s - x) i = 1 / 2 - (s + x) i := by
      simp only [centerMinus, Pi.sub_apply, Pi.add_apply]
      ring
    rw [he, distance_half_sub]
    dsimp only [p]
    linarith
  have hbound := hdist.trans hsum
  have hdiv : distance (pairing m (centerMinus s)) / normalMass m ≤ 1 / 2 - p := by
    apply (div_le_iff₀ hA).2
    simpa only [mul_comm] using hbound
  dsimp only [predictedValue]
  dsimp only [p] at hdiv
  linarith

/-- A maximum is attained in the actual real kernel of the normal, for
every shift. No density theorem or distribution assumption is used. -/
theorem shifted_hyperplane_attainment (m : ι → ℤ) (hm : PrimitiveNormal m)
    (s : ι → ℝ) :
    ∃ x ∈ relationSpace m, pointClearance (s + x) = predictedValue m s := by
  classical
  obtain ⟨e, he⟩ := primitive_bezout m hm
  have hA1 := one_le_normalMass m hm
  have hA := normalMass_pos m hm
  let y : ℝ := pairing m (centerMinus s)
  let q : ℤ := round y
  let b : ℝ := y - (q : ℝ)
  let x : ι → ℝ := centerMinus s - (b / normalMass m) • signChoice m -
    (q : ℝ) • integerVector e
  have heR : pairing m (integerVector e) = 1 := by
    rw [pairing_integerVector, he, Int.cast_one]
  have hx : pairing m x = 0 := by
    dsimp only [x]
    rw [pairing_sub, pairing_sub, pairing_smul, pairing_smul,
      pairing_signChoice, heR]
    change y - (b / normalMass m) * normalMass m - (q : ℝ) * 1 = 0
    rw [div_mul_cancel₀ _ (ne_of_gt hA)]
    dsimp only [b]
    ring
  have hsmall : distance y / normalMass m ≤ 1 / 2 := by
    apply (div_le_iff₀ hA).2
    have hy := distance_le_half y
    nlinarith
  have hcoordinate (i : ι) : distance ((s + x) i) = predictedValue m s := by
    have hperiod : (s + x) i =
        (1 / 2 - (b / normalMass m) * signChoice m i) + ((-q * e i : ℤ) : ℝ) := by
      dsimp only [x, centerMinus, integerVector]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        centerMinus, integerVector,
        Int.cast_mul, Int.cast_neg]
      ring
    have habs : |(b / normalMass m) * signChoice m i| =
        distance y / normalMass m := by
      rw [abs_mul, abs_signChoice, mul_one, abs_div, abs_of_pos hA]
      rfl
    rw [hperiod, CriticalFamilies.distance_add_int,
      distance_half_sub_of_abs_le_half _ (by rw [habs]; exact hsmall), habs]
    rfl
  refine ⟨x, hx, le_antisymm (hyperplane_point_upper m hA s x hx) ?_⟩
  exact le_point (fun i => (hcoordinate i).ge)

theorem shifted_hyperplane_value (m : ι → ℤ) (hm : PrimitiveNormal m)
    (s : ι → ℝ) :
    shiftedSpaceValue (relationSpace m) s = predictedValue m s := by
  apply le_antisymm
  · apply shiftedSpaceValue_le
    intro x hx
    exact hyperplane_point_upper m (normalMass_pos m hm) s x hx
  · obtain ⟨x, hx, he⟩ := shifted_hyperplane_attainment m hm s
    rw [← he]
    exact point_le_shiftedSpaceValue s hx

/-- The formula is the exact all-point maximum, stated without a supremum
definition in its conclusion. This includes all zero and mixed-sign normal
coordinates permitted by primitivity. -/
theorem shifted_hyperplane_maximum (m : ι → ℤ) (hm : PrimitiveNormal m)
    (s : ι → ℝ) :
    ∃ x : ι → ℝ, pairing m x = 0 ∧
      pointClearance (s + x) =
        1 / 2 - distance (∑ i, (m i : ℝ) * (1 / 2 - s i)) / (∑ i, |(m i : ℝ)|) ∧
      ∀ z : ι → ℝ, pairing m z = 0 →
        pointClearance (s + z) ≤ pointClearance (s + x) := by
  obtain ⟨x, hx, he⟩ := shifted_hyperplane_attainment m hm s
  refine ⟨x, hx, he, ?_⟩
  intro z hz
  rw [he]
  exact hyperplane_point_upper m (normalMass_pos m hm) s z hz

theorem orthogonal_velocity_bound (m : ι → ℤ) (hm : PrimitiveNormal m)
    (v : ι → ℤ) (horth : ∑ i, m i * v i = 0) (s : ι → ℝ) (t : ℝ) :
    pointClearance (s + t • integerVector v) ≤ predictedValue m s := by
  apply hyperplane_point_upper m (normalMass_pos m hm)
  rw [pairing_smul, pairing_integerVector, horth, Int.cast_zero, mul_zero]

theorem orthogonal_velocity_value_le (m : ι → ℤ) (hm : PrimitiveNormal m)
    (v : ι → ℤ) (horth : ∑ i, m i * v i = 0) (s : ι → ℝ) :
    shiftedVelocityValue v s ≤ predictedValue m s :=
  shiftedVelocityValue_le (fun t _ => orthogonal_velocity_bound m hm v horth s t)

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneHaar.lean =====
section
/-! The primitive integer normal map sends product Haar probability on the
torus to Haar probability on the unit circle. The exact hyperplane profile
therefore has the uniform law on its stated interval.

These are distribution statements for the containing-hyperplane profile.
The random-velocity convergence and exceptional-point counts are separate. -/

namespace Loneliness.Hyperplane

open scoped BigOperators ENNReal
open MeasureTheory

noncomputable section

variable {ι : Type*} [Fintype ι]

section AdditiveGroup

variable {G : Type*} [AddCommGroup G]

def normalHom (m : ι → ℤ) : (ι → G) →+ G where
  toFun x := ∑ i, m i • x i
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem normalHom_surjective (m : ι → ℤ) (hm : PrimitiveNormal m) :
    Function.Surjective (normalHom (G := G) m) := by
  obtain ⟨e, he⟩ := primitive_bezout m hm
  intro y
  refine ⟨fun i => e i • y, ?_⟩
  change (∑ i, m i • (e i • y)) = y
  simp only [smul_smul, ← Finset.sum_smul, he, one_smul]

variable [TopologicalSpace G] [IsTopologicalAddGroup G]

theorem continuous_normalHom (m : ι → ℤ) :
    Continuous (normalHom (G := G) m) := by
  change Continuous (fun x : ι → G => ∑ i, m i • x i)
  exact continuous_finsetSum _
    (fun i _ => (continuous_zsmul (m i)).comp (continuous_apply i))

end AdditiveGroup

theorem normalHom_coe (m : ι → ℤ) (x : ι → ℝ) :
    normalHom m (fun i => (x i : UnitAddCircle)) =
      ((pairing m x : ℝ) : UnitAddCircle) := by
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change (∑ i, m i • q (x i)) = q (pairing m x)
  rw [pairing, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← zsmul_eq_mul, map_zsmul]

/-- The measures are the actual standard circle measure and its finite
product. Both have total mass one. -/
theorem normalHom_measurePreserving (m : ι → ℤ) (hm : PrimitiveNormal m) :
    MeasurePreserving (normalHom (G := UnitAddCircle) m)
      (volume : Measure (ι → UnitAddCircle)) volume := by
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  exact (normalHom (G := UnitAddCircle) m).measurePreserving
    (continuous_normalHom m) (normalHom_surjective m hm) (by simp)

def normalPhase (m : ι → ℤ) (c s : ι → UnitAddCircle) : UnitAddCircle :=
  normalHom m (c - s)

theorem normalPhase_measurePreserving (m : ι → ℤ) (hm : PrimitiveNormal m)
    (c : ι → UnitAddCircle) :
    MeasurePreserving (normalPhase m c)
      (volume : Measure (ι → UnitAddCircle)) volume := by
  change MeasurePreserving (fun s : ι → UnitAddCircle => normalHom m (c - s)) _ _
  simpa only [map_sub, Function.comp_def] using
    (Measure.measurePreserving_sub_left (volume : Measure UnitAddCircle) (normalHom m c)).comp
      (normalHom_measurePreserving m hm)

theorem normalPhase_map_volume (m : ι → ℤ) (hm : PrimitiveNormal m)
    (c : ι → UnitAddCircle) :
    Measure.map (normalPhase m c) (volume : Measure (ι → UnitAddCircle)) = volume :=
  (normalPhase_measurePreserving m hm c).map_eq

/-- The norm of a uniform circle phase has the exact uniform law on
`[0, 1/2]`, including every real threshold through `ENNReal.ofReal`. -/
theorem normalPhase_norm_distribution (m : ι → ℤ) (hm : PrimitiveNormal m)
    (c : ι → UnitAddCircle) (r : ℝ) :
    (volume : Measure (ι → UnitAddCircle)) {s | ‖normalPhase m c s‖ ≤ r} =
      ENNReal.ofReal (min 1 (2 * r)) := by
  have hp := normalPhase_measurePreserving m hm c
  have he := congrArg
    (fun μ : Measure UnitAddCircle => μ (Metric.closedBall 0 r)) hp.map_eq
  rw [Measure.map_apply hp.measurable measurableSet_closedBall] at he
  have hs : {s : ι → UnitAddCircle | ‖normalPhase m c s‖ ≤ r} =
      normalPhase m c ⁻¹' Metric.closedBall 0 r := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  rw [hs, he]
  exact AddCircle.volume_closedBall (T := (1 : ℝ)) (x := 0) r

def torusCenter : ι → UnitAddCircle := fun _ => ((1 / 2 : ℝ) : UnitAddCircle)

def torusPredictedValue (m : ι → ℤ) (s : ι → UnitAddCircle) : ℝ :=
  1 / 2 - ‖normalPhase m torusCenter s‖ / normalMass m

/-- The torus profile is precisely the already checked real-coordinate
formula, for every choice of real representatives of the shifts. -/
theorem torusPredictedValue_coe (m : ι → ℤ) (s : ι → ℝ) :
    torusPredictedValue m (fun i => (s i : UnitAddCircle)) = predictedValue m s := by
  have hphase : normalPhase m torusCenter (fun i => (s i : UnitAddCircle)) =
      ((pairing m (centerMinus s) : ℝ) : UnitAddCircle) := by
    calc
      _ = normalHom m (fun i => (centerMinus s i : UnitAddCircle)) := by
        unfold normalPhase
        congr 1
      _ = _ := normalHom_coe m (centerMinus s)
  unfold torusPredictedValue
  rw [hphase, UnitAddCircle.norm_eq]
  rfl

theorem shifted_hyperplane_value_eq_torus [Nonempty ι]
    (m : ι → ℤ) (hm : PrimitiveNormal m) (s : ι → ℝ) :
    shiftedSpaceValue (relationSpace m) s =
      torusPredictedValue m (fun i => (s i : UnitAddCircle)) :=
  (shifted_hyperplane_value m hm s).trans (torusPredictedValue_coe m s).symm

/-- Exact upper-tail formula for the uniform law on
`[1/2 - 1/(2 * normalMass m), 1/2]`. This is the distribution of the
containing-hyperplane value, with no random-velocity convergence premise. -/
theorem haar_predictedValue_tail (m : ι → ℤ) (hm : PrimitiveNormal m) (u : ℝ) :
    (volume : Measure (ι → UnitAddCircle)) {s | u ≤ torusPredictedValue m s} =
      ENNReal.ofReal (min 1 (normalMass m * (1 - 2 * u))) := by
  have hA := normalMass_pos m hm
  have hs : {s : ι → UnitAddCircle | u ≤ torusPredictedValue m s} =
      {s | ‖normalPhase m torusCenter s‖ ≤ normalMass m * (1 / 2 - u)} := by
    ext s
    change u ≤ 1 / 2 - ‖normalPhase m torusCenter s‖ / normalMass m ↔
      ‖normalPhase m torusCenter s‖ ≤ normalMass m * (1 / 2 - u)
    constructor
    · intro h
      have hd : ‖normalPhase m torusCenter s‖ / normalMass m ≤ 1 / 2 - u := by
        linarith
      have hmul := (div_le_iff₀ hA).mp hd
      simpa only [mul_comm] using hmul
    · intro h
      have hd : ‖normalPhase m torusCenter s‖ / normalMass m ≤ 1 / 2 - u := by
        apply (div_le_iff₀ hA).2
        simpa only [mul_comm] using h
      linarith
  rw [hs, normalPhase_norm_distribution m hm torusCenter]
  have he : 2 * (normalMass m * (1 / 2 - u)) = normalMass m * (1 - 2 * u) := by ring
  rw [he]

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneFourierKernel.lean =====
section
/-! Haar probability on the actual closed torus kernel, and the exact
character averages on that kernel. Primitivity is used to identify its
annihilator with the integer span of the given normal. -/

namespace Loneliness.Hyperplane

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def torusRelationGroup (m : ι → ℤ) : AddSubgroup (UnitAddTorus ι) :=
  (normalHom (G := UnitAddCircle) m).ker

theorem mem_torusRelationGroup (m : ι → ℤ) (x : UnitAddTorus ι) :
    x ∈ torusRelationGroup m ↔ normalHom m x = 0 := Iff.rfl

theorem torusRelationGroup_isClosed (m : ι → ℤ) :
    IsClosed (torusRelationGroup m : Set (UnitAddTorus ι)) := by
  change IsClosed {x : UnitAddTorus ι | normalHom m x = 0}
  exact isClosed_eq (continuous_normalHom m) continuous_const

instance torusRelationGroup_compactSpace (m : ι → ℤ) :
    CompactSpace (torusRelationGroup m) :=
  isCompact_iff_compactSpace.mp (torusRelationGroup_isClosed m).isCompact

private def relationUniverse (m : ι → ℤ) :
    TopologicalSpace.PositiveCompacts (torusRelationGroup m) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Haar measure normalized on the whole compact subgroup. -/
def relationHaar (m : ι → ℤ) : Measure (torusRelationGroup m) :=
  Measure.addHaarMeasure (relationUniverse m)

instance relationHaar_isAddHaarMeasure (m : ι → ℤ) :
    Measure.IsAddHaarMeasure (relationHaar m) :=
  inferInstanceAs (Measure.IsAddHaarMeasure (Measure.addHaarMeasure (relationUniverse m)))

instance relationHaar_isProbabilityMeasure (m : ι → ℤ) :
    IsProbabilityMeasure (relationHaar m) :=
  ⟨Measure.addHaarMeasure_self⟩

omit [Fintype ι] in
private theorem toCircle_finset_sum (S : Finset ι) (x : ι → UnitAddCircle) :
    (AddCircle.toCircle (∑ i ∈ S, x i) : ℂ) =
      ∏ i ∈ S, (AddCircle.toCircle (x i) : ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddCircle.toCircle_add,
      Circle.coe_mul, ih]

theorem mFourier_eq_normalHom (n : ι → ℤ) (x : UnitAddTorus ι) :
    UnitAddTorus.mFourier n x = (AddCircle.toCircle (normalHom n x) : ℂ) := by
  change (∏ i, fourier (n i) (x i)) =
    (AddCircle.toCircle (∑ i, n i • x i) : ℂ)
  simp only [fourier_apply]
  exact (toCircle_finset_sum Finset.univ (fun i => n i • x i)).symm

theorem normalHom_frequency_smul (m : ι → ℤ) (c : ℤ) (x : UnitAddTorus ι) :
    normalHom (c • m) x = c • normalHom m x := by
  change (∑ i, (c * m i) • x i) = c • (∑ i, m i • x i)
  simp only [mul_smul, Finset.smul_sum]

theorem normalHom_velocity (m v : ι → ℤ) (t : UnitAddCircle) :
    normalHom m (fun i => v i • t) = integerPairing m v • t := by
  change (∑ i, m i • (v i • t)) = (∑ i, m i * v i) • t
  simp only [mul_smul, Finset.sum_smul]

theorem torusRelation_character_of_multiple
    (m n : ι → ℤ) (h : ∃ c : ℤ, n = c • m) :
    ∀ x : torusRelationGroup m,
      UnitAddTorus.mFourier n (x : UnitAddTorus ι) = 1 := by
  obtain ⟨c, rfl⟩ := h
  intro x
  rw [mFourier_eq_normalHom, normalHom_frequency_smul]
  have hx : normalHom m (x : UnitAddTorus ι) = 0 := x.2
  rw [hx, smul_zero, AddCircle.toCircle_zero, Circle.coe_one]

/-- A nonparallel integer frequency takes the value minus one at an
explicit point of the actual torus kernel. -/
theorem exists_torusRelation_character_ne_one
    (m : ι → ℤ) (hm : PrimitiveNormal m) (n : ι → ℤ)
    (hn : ¬ ∃ c : ℤ, n = c • m) :
    ∃ x : torusRelationGroup m,
      UnitAddTorus.mFourier n (x : UnitAddTorus ι) ≠ 1 := by
  obtain ⟨z, hmz, hnz⟩ := exists_integer_kernel_separator m hm n hn
  let t : UnitAddCircle := (((1 : ℝ) / 2 / (integerPairing n z : ℝ) : ℝ) : UnitAddCircle)
  have hx : (fun i => z i • t) ∈ torusRelationGroup m := by
    rw [mem_torusRelationGroup, normalHom_velocity, hmz, zero_smul]
  refine ⟨⟨fun i => z i • t, hx⟩, ?_⟩
  change UnitAddTorus.mFourier n (fun i => z i • t) ≠ 1
  rw [mFourier_velocity]
  have hphase : fourier (integerPairing n z) t = (-1 : ℂ) := by
    simpa only [zero_add, fourier_eval_zero] using
      (fourier_add_half_inv_index hnz (by norm_num : (0 : ℝ) < 1)
        (0 : UnitAddCircle))
  change fourier (integerPairing n z) t ≠ 1
  rw [hphase]
  norm_num

theorem torusRelation_character_trivial_iff
    (m : ι → ℤ) (hm : PrimitiveNormal m) (n : ι → ℤ) :
    (∀ x : torusRelationGroup m,
      UnitAddTorus.mFourier n (x : UnitAddTorus ι) = 1) ↔
      ∃ c : ℤ, n = c • m := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨x, hx⟩ := exists_torusRelation_character_ne_one m hm n hn
    exact hx (h x)
  · exact torusRelation_character_of_multiple m n

theorem integral_relation_mFourier_of_multiple
    (m n : ι → ℤ) (hn : ∃ c : ℤ, n = c • m) :
    (∫ x : torusRelationGroup m,
      UnitAddTorus.mFourier n (x : UnitAddTorus ι) ∂relationHaar m) = 1 :=
  integral_subgroup_mFourier_eq_one (torusRelationGroup m) (relationHaar m) n
    (torusRelation_character_of_multiple m n hn)

theorem integral_relation_mFourier_of_not_multiple
    (m : ι → ℤ) (hm : PrimitiveNormal m) (n : ι → ℤ)
    (hn : ¬ ∃ c : ℤ, n = c • m) :
    (∫ x : torusRelationGroup m,
      UnitAddTorus.mFourier n (x : UnitAddTorus ι) ∂relationHaar m) = 0 :=
  integral_subgroup_mFourier_eq_zero (torusRelationGroup m) (relationHaar m) n
    (exists_torusRelation_character_ne_one m hm n hn)

/-- A velocity whose only annihilating frequency here is a multiple of
the prescribed normal has the same character average as the whole kernel. -/
theorem integral_mFourier_velocity_eq_relation
    (m : ι → ℤ) (hm : PrimitiveNormal m) (v : ι → ℤ)
    (hv : integerPairing m v = 0) (n : ι → ℤ)
    (hn : (¬ ∃ c : ℤ, n = c • m) → integerPairing n v ≠ 0) :
    (∫ t : UnitAddCircle, UnitAddTorus.mFourier n (fun i => v i • t)) =
      ∫ x : torusRelationGroup m,
        UnitAddTorus.mFourier n (x : UnitAddTorus ι) ∂relationHaar m := by
  classical
  rw [integral_mFourier_velocity]
  change (if integerPairing n v = 0 then (1 : ℂ) else 0) = _
  by_cases hnm : ∃ c : ℤ, n = c • m
  · have hnv : integerPairing n v = 0 := by
      obtain ⟨c, rfl⟩ := hnm
      rw [integerPairing_comm (c • m) v, integerPairing_smul,
        integerPairing_comm v m, hv, mul_zero]
    rw [if_pos hnv,
      integral_relation_mFourier_of_multiple m n hnm]
  · rw [if_neg (hn hnm),
      integral_relation_mFourier_of_not_multiple m hm n hnm]

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneFourierAverage.lean =====
section
/-! A finite list of integer frequencies controls every translate of a
continuous function averaged along a velocity circle. The list is
independent of the translation. -/

namespace Loneliness.Hyperplane

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def finiteCharacterPolynomial (S : Finset (ι → ℤ)) (a : (ι → ℤ) → ℂ) :
    C(UnitAddTorus ι, ℂ) := ∑ n ∈ S, a n • UnitAddTorus.mFourier n

theorem finiteCharacterPolynomial_apply
    (S : Finset (ι → ℤ)) (a : (ι → ℤ) → ℂ) (x : UnitAddTorus ι) :
    finiteCharacterPolynomial S a x = ∑ n ∈ S, a n * UnitAddTorus.mFourier n x := by
  simp [finiteCharacterPolynomial, smul_eq_mul]

def integerVelocityInRelation (m v : ι → ℤ) (hv : integerPairing m v = 0) :
    C(UnitAddCircle, torusRelationGroup m) where
  toFun t := ⟨fun i => v i • t, by
    rw [mem_torusRelationGroup, normalHom_velocity, hv, zero_smul]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi (fun i => continuous_zsmul (v i))

private theorem compact_continuous_integrable
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Continuous f) : Integrable f μ := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    (ContinuousOn.integrableOn_compact (μ := μ) isCompact_univ hf.continuousOn)

private theorem norm_integral_sub_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f g : X → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (δ : ℝ) (h : ∀ x, ‖f x - g x‖ ≤ δ) :
    ‖(∫ x, f x ∂μ) - ∫ x, g x ∂μ‖ ≤ δ := by
  rw [← integral_sub hf hg]
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => f x - g x) (C := δ) (Filter.Eventually.of_forall h)

theorem integral_finiteCharacterPolynomial_velocity_eq_relation
    (m : ι → ℤ) (hm : PrimitiveNormal m) (v : ι → ℤ)
    (hv : integerPairing m v = 0)
    (S : Finset (ι → ℤ)) (a : (ι → ℤ) → ℂ)
    (hS : ∀ n ∈ S, (¬ ∃ c : ℤ, n = c • m) → integerPairing n v ≠ 0)
    (s : UnitAddTorus ι) :
    (∫ t : UnitAddCircle,
      finiteCharacterPolynomial S a (s + fun i => v i • t)) =
      ∫ x : torusRelationGroup m,
        finiteCharacterPolynomial S a (s + (x : UnitAddTorus ι)) ∂relationHaar m := by
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have hV : ∀ n ∈ S, Integrable (fun t : UnitAddCircle =>
      a n * UnitAddTorus.mFourier n (s + fun i => v i • t)) volume := by
    intro n _
    apply compact_continuous_integrable
    exact continuous_const.mul ((UnitAddTorus.mFourier n).continuous.comp
      (continuous_const.add (continuous_pi (fun i => continuous_zsmul (v i)))))
  have hH : ∀ n ∈ S, Integrable (fun x : torusRelationGroup m =>
      a n * UnitAddTorus.mFourier n (s + (x : UnitAddTorus ι))) (relationHaar m) := by
    intro n _
    apply compact_continuous_integrable
    exact continuous_const.mul ((UnitAddTorus.mFourier n).continuous.comp
      (continuous_const.add continuous_subtype_val))
  simp only [finiteCharacterPolynomial_apply]
  rw [integral_finsetSum S hV, integral_finsetSum S hH]
  apply Finset.sum_congr rfl
  intro n hn
  simp_rw [mFourier_apply_add, integral_const_mul]
  rw [integral_mFourier_velocity_eq_relation m hm v hv n (hS n hn)]

/-- One finite set of proper frequency relations controls all translates
of a continuous function. The estimate compares actual circle averages
with normalized Haar probability on the actual torus kernel. -/
theorem exists_finite_frequency_average_control
    (m : ι → ℤ) (hm : PrimitiveNormal m)
    (f : C(torusRelationGroup m, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : Finset (ι → ℤ),
      (∀ n ∈ B, ¬ ∃ c : ℤ, n = c • m) ∧
      ∀ (v : ι → ℤ) (hv : integerPairing m v = 0),
        (∀ n ∈ B, integerPairing n v ≠ 0) →
        ∀ s : torusRelationGroup m,
          ‖(∫ t : UnitAddCircle, f (s + integerVelocityInRelation m v hv t)) -
            ∫ x : torusRelationGroup m, f x ∂relationHaar m‖ < ε := by
  classical
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  obtain ⟨S, a, happ⟩ := exists_finite_character_approx_on
    (torusRelationGroup m : Set (UnitAddTorus ι))
    (torusRelationGroup_isClosed m).isCompact f (ε / 3) (by linarith)
  refine ⟨S.filter (fun n => ¬ ∃ c : ℤ, n = c • m), ?_, ?_⟩
  · intro n hn
    exact (Finset.mem_filter.mp hn).2
  · intro v hv havoid s
    let V := integerVelocityInRelation m v hv
    let P := finiteCharacterPolynomial S a
    have hS : ∀ n ∈ S, (¬ ∃ c : ℤ, n = c • m) → integerPairing n v ≠ 0 := by
      intro n hn hnm
      exact havoid n (Finset.mem_filter.mpr ⟨hn, hnm⟩)
    have heq :
        (∫ t : UnitAddCircle, P ((s + V t : torusRelationGroup m) : UnitAddTorus ι)) =
          ∫ x : torusRelationGroup m,
            P ((s + x : torusRelationGroup m) : UnitAddTorus ι) ∂relationHaar m :=
      integral_finiteCharacterPolynomial_velocity_eq_relation m hm v hv S a hS
        (s : UnitAddTorus ι)
    have hfV : Integrable (fun t : UnitAddCircle => f (s + V t)) volume :=
      compact_continuous_integrable volume
        (f.continuous.comp (continuous_const.add V.continuous))
    have hPV : Integrable (fun t : UnitAddCircle =>
        P ((s + V t : torusRelationGroup m) : UnitAddTorus ι)) volume :=
      compact_continuous_integrable volume (P.continuous.comp
        (continuous_subtype_val.comp (continuous_const.add V.continuous)))
    have hfH : Integrable (fun x : torusRelationGroup m => f (s + x)) (relationHaar m) :=
      compact_continuous_integrable (relationHaar m)
        (f.continuous.comp (continuous_const.add continuous_id))
    have hPH : Integrable (fun x : torusRelationGroup m =>
        P ((s + x : torusRelationGroup m) : UnitAddTorus ι)) (relationHaar m) :=
      compact_continuous_integrable (relationHaar m) (P.continuous.comp
        (continuous_subtype_val.comp (continuous_const.add continuous_id)))
    have hleft :
        ‖(∫ t : UnitAddCircle, f (s + V t)) -
          ∫ t : UnitAddCircle, P ((s + V t : torusRelationGroup m) : UnitAddTorus ι)‖ ≤
            ε / 3 := by
      apply norm_integral_sub_le volume hfV hPV
      intro t
      rw [norm_sub_rev]
      simpa only [P, finiteCharacterPolynomial_apply] using (happ (s + V t)).le
    have hright :
        ‖(∫ x : torusRelationGroup m,
            P ((s + x : torusRelationGroup m) : UnitAddTorus ι) ∂relationHaar m) -
          ∫ x : torusRelationGroup m, f (s + x) ∂relationHaar m‖ ≤ ε / 3 := by
      apply norm_integral_sub_le (relationHaar m) hPH hfH
      intro x
      simpa only [P, finiteCharacterPolynomial_apply] using (happ (s + x)).le
    have htranslate : (∫ x : torusRelationGroup m, f (s + x) ∂relationHaar m) =
        ∫ x : torusRelationGroup m, f x ∂relationHaar m :=
      integral_add_left_eq_self f s
    calc
      _ = ‖((∫ t : UnitAddCircle, f (s + V t)) -
          ∫ t : UnitAddCircle, P ((s + V t : torusRelationGroup m) : UnitAddTorus ι)) +
          ((∫ x : torusRelationGroup m,
              P ((s + x : torusRelationGroup m) : UnitAddTorus ι) ∂relationHaar m) -
            ∫ x : torusRelationGroup m, f (s + x) ∂relationHaar m)‖ := by
        rw [heq, htranslate]
        congr 1
        ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add hleft hright
      _ < ε := by linarith

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneFiniteExceptions.lean =====
section
/-! A finite list of proper integer frequency relations contains every
velocity circle that fails to be uniformly dense in the torus kernel.
One continuous bump and all its translates give the uniform statement. -/

namespace Loneliness.Hyperplane

open MeasureTheory

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Outside finitely many additional rational hyperplanes, an integer
velocity circle comes within `ε` of every point in the actual torus kernel.
The same finite list works for every target point. -/
theorem exists_finite_frequency_dense_velocity
    (m : ι → ℤ) (hm : PrimitiveNormal m) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : Finset (ι → ℤ),
      (∀ n ∈ B, ¬ ∃ c : ℤ, n = c • m) ∧
      ∀ (v : ι → ℤ) (hv : integerPairing m v = 0),
        (∀ n ∈ B, integerPairing n v ≠ 0) →
        ∀ x : torusRelationGroup m,
          ∃ t : UnitAddCircle, dist (integerVelocityInRelation m v hv t) x < ε := by
  classical
  let g : torusRelationGroup m → ℝ := fun x => max 0 (ε - ‖x‖)
  have hgcont : Continuous g :=
    continuous_const.max (continuous_const.sub continuous_norm)
  have hgint : Integrable g (relationHaar m) := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (ContinuousOn.integrableOn_compact (μ := relationHaar m)
        isCompact_univ hgcont.continuousOn)
  have hgnonneg : 0 ≤ g := fun x => le_max_left _ _
  have hgzero : g 0 ≠ 0 := by
    simp only [g, norm_zero, sub_zero, max_eq_right hε.le]
    exact hε.ne'
  let a : ℝ := ∫ x : torusRelationGroup m, g x ∂relationHaar m
  have ha : 0 < a :=
    integral_pos_of_integrable_nonneg_nonzero hgcont hgint hgnonneg hgzero
  let f : C(torusRelationGroup m, ℂ) :=
    ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp hgcont⟩
  have hfint : (∫ x : torusRelationGroup m, f x ∂relationHaar m) = (a : ℂ) :=
    integral_ofReal
  obtain ⟨B, hB, havg⟩ :=
    exists_finite_frequency_average_control m hm f (a / 2) (by linarith)
  refine ⟨B, hB, ?_⟩
  intro v hv havoid x
  by_contra h
  have hdist : ∀ t : UnitAddCircle, ε ≤ dist (integerVelocityInRelation m v hv t) x := by
    intro t
    exact le_of_not_gt (fun ht => h ⟨t, ht⟩)
  have hzero : ∀ t : UnitAddCircle, f (-x + integerVelocityInRelation m v hv t) = 0 := by
    intro t
    have hnorm : ε ≤ ‖-x + integerVelocityInRelation m v hv t‖ := by
      simpa only [dist_eq_norm, sub_eq_add_neg, add_comm] using hdist t
    change ((max 0 (ε - ‖-x + integerVelocityInRelation m v hv t‖) : ℝ) : ℂ) = 0
    rw [max_eq_left (by linarith), Complex.ofReal_zero]
  have hmean := havg v hv havoid (-x)
  have hvint : (∫ t : UnitAddCircle, f (-x + integerVelocityInRelation m v hv t)) = 0 := by
    simp only [hzero, integral_zero]
  rw [hvint, hfint] at hmean
  have hnorm : ‖(0 : ℂ) - (a : ℂ)‖ = a := by
    simp only [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [hnorm] at hmean
  linarith

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneApproximation.lean =====
section
/-! The finite frequency cover controls the actual maximum along every
shifted real velocity circle. The loss bound is uniform in the shift;
using half the requested tolerance also controls the strict supremum
event without an unproved attainment claim for the shift supremum. -/

namespace Loneliness.Hyperplane

open Loneliness.SubspaceDensity

noncomputable section

variable {ι : Type*} [Fintype ι]

def realPointInTorusRelation (m : ι → ℤ) (x : ι → ℝ)
    (hx : pairing m x = 0) : torusRelationGroup m :=
  ⟨fun i => (x i : UnitAddCircle), by
    rw [mem_torusRelationGroup, normalHom_coe, hx]
    rfl⟩

theorem unitCircle_dist_coe (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = distance (x - y) := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  rfl

/-- A circle point has a representative in the interval used in the
definition of the real-time velocity maximum. -/
theorem exists_unitCircle_representative (t : UnitAddCircle) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, (r : UnitAddCircle) = t := by
  refine ⟨(AddCircle.equivIco (1 : ℝ) 0 t : ℝ), ?_, AddCircle.coe_equivIco⟩
  have h := (AddCircle.equivIco (1 : ℝ) 0 t).2
  exact ⟨h.1, by simpa only [zero_add] using h.2.le⟩

omit [Fintype ι] in
theorem coe_real_velocity (v : ι → ℤ) (r : ℝ) (i : ι) :
    ((r * (v i : ℝ) : ℝ) : UnitAddCircle) = v i • (r : UnitAddCircle) := by
  rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul]

variable [Nonempty ι]

def uniformShiftGap (m v : ι → ℤ) : ℝ :=
  sSup (Set.range (fun s : ι → ℝ => predictedValue m s - shiftedVelocityValue v s))

theorem shiftedVelocityValue_nonneg (v : ι → ℤ) (s : ι → ℝ) :
    0 ≤ shiftedVelocityValue v s :=
  (point_nonneg (s + (0 : ℝ) • integerVector v)).trans
    (le_shiftedVelocityValue v s (by norm_num))

omit [Nonempty ι] in
theorem predictedValue_le_half (m : ι → ℤ) (s : ι → ℝ) :
    predictedValue m s ≤ 1 / 2 := by
  have hA : 0 ≤ normalMass m := Finset.sum_nonneg (fun i _ => abs_nonneg (m i : ℝ))
  have hd := div_nonneg (distance_nonneg (pairing m (centerMinus s))) hA
  unfold predictedValue
  linarith

theorem shiftGap_nonneg (m : ι → ℤ) (hm : PrimitiveNormal m)
    (v : ι → ℤ) (hv : integerPairing m v = 0) (s : ι → ℝ) :
    0 ≤ predictedValue m s - shiftedVelocityValue v s := by
  exact sub_nonneg.mpr (orthogonal_velocity_value_le m hm v hv s)

theorem shiftGap_range_bddAbove (m v : ι → ℤ) :
    BddAbove (Set.range (fun s : ι → ℝ =>
      predictedValue m s - shiftedVelocityValue v s)) := by
  refine ⟨1 / 2, ?_⟩
  rintro _ ⟨s, rfl⟩
  linarith [predictedValue_le_half m s, shiftedVelocityValue_nonneg v s]

theorem shiftGap_le_uniformShiftGap (m v : ι → ℤ) (s : ι → ℝ) :
    predictedValue m s - shiftedVelocityValue v s ≤ uniformShiftGap m v :=
  le_csSup (shiftGap_range_bddAbove m v) (Set.mem_range_self s)

theorem uniformShiftGap_nonneg (m : ι → ℤ) (hm : PrimitiveNormal m)
    (v : ι → ℤ) (hv : integerPairing m v = 0) : 0 ≤ uniformShiftGap m v :=
  (shiftGap_nonneg m hm v hv 0).trans (shiftGap_le_uniformShiftGap m v 0)

omit [Nonempty ι] in
/-- Approximate a real kernel point by a real time in `[0,1]`, modulo
integer translations in every coordinate. -/
theorem exists_real_time_close_of_torus_dense
    (m v : ι → ℤ) (hv : integerPairing m v = 0)
    (δ : ℝ) (hδ : 0 < δ)
    (hdense : ∀ x : torusRelationGroup m,
      ∃ t : UnitAddCircle, dist (integerVelocityInRelation m v hv t) x < δ)
    (x : ι → ℝ) (hx : pairing m x = 0) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ z : ι → ℤ,
      ∀ i, |x i - (z i : ℝ) - r * (v i : ℝ)| ≤ δ := by
  obtain ⟨t, ht⟩ := hdense (realPointInTorusRelation m x hx)
  obtain ⟨r, hr, hrt⟩ := exists_unitCircle_representative t
  change dist (fun i => v i • t) (fun i => (x i : UnitAddCircle)) < δ at ht
  have hcoord := (dist_pi_lt_iff hδ).mp ht
  refine ⟨r, hr, fun i => round (x i - r * (v i : ℝ)), ?_⟩
  intro i
  have hd : distance (x i - r * (v i : ℝ)) < δ := by
    rw [← unitCircle_dist_coe, coe_real_velocity, hrt, dist_comm]
    exact hcoord i
  have he : x i - (round (x i - r * (v i : ℝ)) : ℝ) - r * (v i : ℝ) =
      (x i - r * (v i : ℝ)) - (round (x i - r * (v i : ℝ)) : ℝ) := by ring
  rw [he]
  exact hd.le

theorem shiftGap_le_of_torus_dense
    (m : ι → ℤ) (hm : PrimitiveNormal m) (v : ι → ℤ)
    (hv : integerPairing m v = 0) (δ : ℝ) (hδ : 0 < δ)
    (hdense : ∀ x : torusRelationGroup m,
      ∃ t : UnitAddCircle, dist (integerVelocityInRelation m v hv t) x < δ)
    (s : ι → ℝ) : predictedValue m s - shiftedVelocityValue v s ≤ δ := by
  obtain ⟨x, hx, hmax⟩ := shifted_hyperplane_attainment m hm s
  obtain ⟨r, hr, z, hz⟩ := exists_real_time_close_of_torus_dense m v hv δ hδ hdense x hx
  have htransfer : pointClearance (s + x) ≤
      pointClearance (s + r • integerVector v) + δ := by
    apply point_transfer z
    intro i
    have he : (s + x) i - (z i : ℝ) - (s + r • integerVector v) i =
        x i - (z i : ℝ) - r * (v i : ℝ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, integerVector]
      ring
    rw [he]
    exact hz i
  rw [hmax] at htransfer
  have htime := le_shiftedVelocityValue v s hr
  linarith

theorem uniformShiftGap_le_of_torus_dense
    (m : ι → ℤ) (hm : PrimitiveNormal m) (v : ι → ℤ)
    (hv : integerPairing m v = 0) (δ : ℝ) (hδ : 0 < δ)
    (hdense : ∀ x : torusRelationGroup m,
      ∃ t : UnitAddCircle, dist (integerVelocityInRelation m v hv t) x < δ) :
    uniformShiftGap m v ≤ δ := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨s, rfl⟩
  exact shiftGap_le_of_torus_dense m hm v hv δ hδ hdense s

/-- One finite set of proper integer relations controls the supremum
over all real shifts, with a strict bound at the requested tolerance. -/
theorem exists_finite_frequency_uniform_gap
    (m : ι → ℤ) (hm : PrimitiveNormal m) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : Finset (ι → ℤ),
      (∀ n ∈ B, ¬ ∃ c : ℤ, n = c • m) ∧
      ∀ (v : ι → ℤ) (_hv : integerPairing m v = 0),
        (∀ n ∈ B, integerPairing n v ≠ 0) → uniformShiftGap m v < ε := by
  obtain ⟨B, hB, hdense⟩ :=
    exists_finite_frequency_dense_velocity m hm (ε / 2) (by linarith)
  refine ⟨B, hB, ?_⟩
  intro v hv havoid
  have hgap := uniformShiftGap_le_of_torus_dense m hm v hv (ε / 2)
    (by linarith) (hdense v hv havoid)
  linarith

theorem exists_finite_frequency_uniform_gap_cover
    (m : ι → ℤ) (hm : PrimitiveNormal m) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : Finset (ι → ℤ),
      (∀ n ∈ B, ¬ ∃ c : ℤ, n = c • m) ∧
      ∀ (v : ι → ℤ), integerPairing m v = 0 → ε ≤ uniformShiftGap m v →
        ∃ n ∈ B, integerPairing n v = 0 := by
  classical
  obtain ⟨B, hB, hgap⟩ := exists_finite_frequency_uniform_gap m hm ε hε
  refine ⟨B, hB, ?_⟩
  intro v hv hbad
  by_contra h
  have havoid : ∀ n ∈ B, integerPairing n v ≠ 0 := by
    intro n hn hz
    exact h ⟨n, hn, hz⟩
  exact (not_lt_of_ge hbad) (hgap v hv havoid)

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneTorusValue.lean =====
section
/-! Identification of the real-time and torus formulations of shifted
loneliness, including the supremum over shifts. Both sides use their
actual parameter spaces; no density assumption is part of the bridge. -/

namespace Loneliness.Hyperplane

open Loneliness.SubspaceDensity

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def torusPointClearance (x : ι → UnitAddCircle) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => ‖x i‖)

theorem torusPointClearance_coe (x : ι → ℝ) :
    torusPointClearance (fun i => (x i : UnitAddCircle)) = pointClearance x := by
  simp only [torusPointClearance, pointClearance, UnitAddCircle.norm_eq, distance]

theorem torus_velocity_clearance_coe (v : ι → ℤ) (s : ι → ℝ) (r : ℝ) :
    torusPointClearance ((fun i => (s i : UnitAddCircle)) +
      (fun i => v i • (r : UnitAddCircle))) =
        pointClearance (s + r • integerVector v) := by
  have he : (fun i => (((s + r • integerVector v) i : ℝ) : UnitAddCircle)) =
      (fun i => (s i : UnitAddCircle)) + (fun i => v i • (r : UnitAddCircle)) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, integerVector,
      AddCircle.coe_add, coe_real_velocity]
  rw [← he, torusPointClearance_coe]

def torusVelocityValue (v : ι → ℤ) (s : ι → UnitAddCircle) : ℝ :=
  sSup (Set.range (fun t : UnitAddCircle =>
    torusPointClearance (s + fun i => v i • t)))

theorem torusVelocityValue_coe (v : ι → ℤ) (s : ι → ℝ) :
    torusVelocityValue v (fun i => (s i : UnitAddCircle)) = shiftedVelocityValue v s := by
  unfold torusVelocityValue shiftedVelocityValue
  apply congrArg sSup
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨r, hr, hrt⟩ := exists_unitCircle_representative t
    refine ⟨r, hr, ?_⟩
    dsimp only
    rw [← hrt, torus_velocity_clearance_coe]
  · rintro ⟨r, _, rfl⟩
    exact ⟨(r : UnitAddCircle), torus_velocity_clearance_coe v s r⟩

omit [Fintype ι] [Nonempty ι] in
theorem real_shift_surjective :
    Function.Surjective (fun s : ι → ℝ => fun i => (s i : UnitAddCircle)) := by
  intro s
  choose r _ hr using fun i => exists_unitCircle_representative (s i)
  exact ⟨r, funext hr⟩

theorem torusVelocityValue_max (v : ι → ℤ) (s : ι → UnitAddCircle) :
    ∃ t : UnitAddCircle,
      torusPointClearance (s + fun i => v i • t) = torusVelocityValue v s := by
  obtain ⟨r, rfl⟩ := real_shift_surjective s
  obtain ⟨t, _, ht⟩ := shiftedVelocityValue_max v r
  refine ⟨(t : UnitAddCircle), ?_⟩
  rw [torus_velocity_clearance_coe, torusVelocityValue_coe]
  exact ht

theorem torusVelocityValue_le_profile
    (m : ι → ℤ) (hm : PrimitiveNormal m) (v : ι → ℤ)
    (hv : integerPairing m v = 0) (s : ι → UnitAddCircle) :
    torusVelocityValue v s ≤ torusPredictedValue m s := by
  obtain ⟨r, rfl⟩ := real_shift_surjective s
  rw [torusVelocityValue_coe, torusPredictedValue_coe]
  exact orthogonal_velocity_value_le m hm v hv r

def torusUniformShiftGap (m v : ι → ℤ) : ℝ :=
  sSup (Set.range (fun s : ι → UnitAddCircle =>
    torusPredictedValue m s - torusVelocityValue v s))

theorem torusUniformShiftGap_eq_real (m v : ι → ℤ) :
    torusUniformShiftGap m v = uniformShiftGap m v := by
  unfold torusUniformShiftGap uniformShiftGap
  apply congrArg sSup
  ext y
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨r, rfl⟩ := real_shift_surjective s
    exact ⟨r, by simpa only [torusPredictedValue_coe, torusVelocityValue_coe] using hs⟩
  · rintro ⟨r, hr⟩
    refine ⟨fun i => (r i : UnitAddCircle), ?_⟩
    simpa only [torusPredictedValue_coe, torusVelocityValue_coe] using hr

end

end Loneliness.Hyperplane
end

-- ===== from lean/Conjectures/LonelinessHyperplaneProbability.lean =====
section
/-! Uniform sampling of ordered positive, pairwise distinct integer
velocities in the relation hyperplane. Probabilities are literal ratios
of finite event counts to sample counts. The denominator is eventually
positive, and the uniform-in-shift failure probability is at most a
fixed constant divided by the box size. -/

namespace Loneliness.Hyperplane

open Filter
open scoped Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def positiveBoxUniformBad (m : ι → ℤ) (ε : ℝ) (N : ℕ) : Finset (ι → Fin N) :=
  (positiveBoxAdmissible m N).filter
    (fun v => ε ≤ uniformShiftGap m (positiveBoxCoordinates v))

def positiveBoxUniformGood (m : ι → ℤ) (ε : ℝ) (N : ℕ) : Finset (ι → Fin N) :=
  (positiveBoxAdmissible m N).filter
    (fun v => uniformShiftGap m (positiveBoxCoordinates v) < ε)

def uniformFailureProbability (m : ι → ℤ) (ε : ℝ) (N : ℕ) : ℝ :=
  ((positiveBoxUniformBad m ε N).card : ℝ) / (positiveBoxAdmissible m N).card

def uniformSuccessProbability (m : ι → ℤ) (ε : ℝ) (N : ℕ) : ℝ :=
  ((positiveBoxUniformGood m ε N).card : ℝ) / (positiveBoxAdmissible m N).card

theorem positiveBoxUniform_partition (m : ι → ℤ) (ε : ℝ) (N : ℕ) :
    (positiveBoxUniformBad m ε N).card + (positiveBoxUniformGood m ε N).card =
      (positiveBoxAdmissible m N).card := by
  classical
  simpa only [positiveBoxUniformBad, positiveBoxUniformGood, not_le] using
    Finset.card_filter_add_card_filter_not (s := positiveBoxAdmissible m N)
      (fun v => ε ≤ uniformShiftGap m (positiveBoxCoordinates v))

theorem uniformSuccessProbability_eq_one_sub
    (m : ι → ℤ) (ε : ℝ) (N : ℕ) (hN : 0 < (positiveBoxAdmissible m N).card) :
    uniformSuccessProbability m ε N = 1 - uniformFailureProbability m ε N := by
  have hc : ((positiveBoxUniformBad m ε N).card : ℝ) +
      ((positiveBoxUniformGood m ε N).card : ℝ) =
        ((positiveBoxAdmissible m N).card : ℝ) := by
    exact_mod_cast positiveBoxUniform_partition m ε N
  have hden : ((positiveBoxAdmissible m N).card : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold uniformSuccessProbability uniformFailureProbability
  calc
    _ = (((positiveBoxAdmissible m N).card : ℝ) -
        ((positiveBoxUniformBad m ε N).card : ℝ)) / (positiveBoxAdmissible m N).card := by
      congr 1
      linarith
    _ = _ := by rw [sub_div, div_self hden]

theorem uniformFailureProbability_nonneg (m : ι → ℤ) (ε : ℝ) (N : ℕ) :
    0 ≤ uniformFailureProbability m ε N := by
  unfold uniformFailureProbability
  positivity

/-- The exceptional count is uniform in the box size, including boxes
whose admissible sample is empty. -/
theorem exists_uniform_bad_count_bound
    (m : ι → ℤ) (hm : PrimitiveNormal m) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ N : ℕ,
      (positiveBoxUniformBad m ε N).card ≤ R * N ^ (Fintype.card ι - 2) := by
  classical
  obtain ⟨B, hB, hcover⟩ := exists_finite_frequency_uniform_gap_cover m hm ε hε
  refine ⟨B.card, ?_⟩
  intro N
  have hsub : positiveBoxUniformBad m ε N ⊆ positiveBoxExceptional m B N := by
    intro v hv
    obtain ⟨hvA, hbad⟩ := Finset.mem_filter.mp hv
    have hkernel := (Finset.mem_filter.mp hvA).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkernel,
      hcover (positiveBoxCoordinates v) hkernel hbad⟩
  exact (Finset.card_le_card hsub).trans (positiveBoxExceptional_card_le m hm B hB N)

private theorem boxSize_le_twice_mul_floor {N C : ℕ} (hC : 0 < C) (hN : C ≤ N) :
    N ≤ (2 * C) * (N / C) := by
  have hq : 1 ≤ N / C := Nat.div_pos hN hC
  have hCq : C ≤ C * (N / C) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left C hq
  have hmod : N % C ≤ C := (Nat.mod_lt N hC).le
  have hdiv := Nat.mod_add_div N C
  nlinarith

/-- An exact natural-number inequality turns the two counting exponents
into a reciprocal-box-size probability bound. -/
theorem exceptional_count_mul_box_le
    (k C R N E D : ℕ) (hk : 2 ≤ k) (hC : 0 < C) (hN : C ≤ N)
    (hE : E ≤ R * N ^ (k - 2)) (hD : (N / C) ^ (k - 1) ≤ D) :
    E * N ≤ (R * (2 * C) ^ (k - 1)) * D := by
  have hexp : k - 2 + 1 = k - 1 := by omega
  have hpower : N ^ (k - 1) ≤ (2 * C) ^ (k - 1) * D := by
    calc
      _ ≤ ((2 * C) * (N / C)) ^ (k - 1) :=
        Nat.pow_le_pow_left (boxSize_le_twice_mul_floor hC hN) _
      _ = (2 * C) ^ (k - 1) * (N / C) ^ (k - 1) := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  calc
    E * N ≤ (R * N ^ (k - 2)) * N := Nat.mul_le_mul_right N hE
    _ = R * N ^ (k - 1) := by rw [Nat.mul_assoc, ← pow_succ, hexp]
    _ ≤ R * ((2 * C) ^ (k - 1) * D) := Nat.mul_le_mul_left R hpower
    _ = _ := by ring

/-- Every sufficiently large sample is nonempty, and the probability of
a failure at any shift is at most `K/N`. Constants may depend on the
normal and tolerance; they do not depend on the box size. -/
theorem exists_uniform_probability_rate
    (m : ι → ℤ) (hm : PrimitiveNormal m) (hreal : RealAdmissible m)
    (hdim : 2 ≤ Fintype.card ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ C K : ℕ, 0 < C ∧ ∀ N : ℕ, C ≤ N →
      0 < (positiveBoxAdmissible m N).card ∧
        uniformFailureProbability m ε N ≤ (K : ℝ) / (N : ℝ) := by
  obtain ⟨C, hC, hD⟩ := exists_admissible_box_denominator m hm hreal
  obtain ⟨R, hE⟩ := exists_uniform_bad_count_bound m hm ε hε
  refine ⟨C, R * (2 * C) ^ (Fintype.card ι - 1), hC, ?_⟩
  intro N hN
  have hq : 0 < N / C := Nat.div_pos hN hC
  have hsample : 0 < (positiveBoxAdmissible m N).card :=
    (pow_pos hq _).trans_le (hD N hN)
  refine ⟨hsample, ?_⟩
  have hcross := exceptional_count_mul_box_le
    (Fintype.card ι) C R N (positiveBoxUniformBad m ε N).card
    (positiveBoxAdmissible m N).card hdim hC hN (hE N) (hD N hN)
  have hsampleR : (0 : ℝ) < (positiveBoxAdmissible m N).card := by exact_mod_cast hsample
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le hC hN)
  apply (div_le_div_iff₀ hsampleR hNR).mpr
  exact_mod_cast hcross

theorem uniformFailureProbability_tendsto_zero
    (m : ι → ℤ) (hm : PrimitiveNormal m) (hreal : RealAdmissible m)
    (hdim : 2 ≤ Fintype.card ι) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (uniformFailureProbability m ε) atTop (𝓝 0) := by
  obtain ⟨C, K, _, hrate⟩ := exists_uniform_probability_rate m hm hreal hdim ε hε
  apply squeeze_zero' (Eventually.of_forall (uniformFailureProbability_nonneg m ε))
    (g := fun N : ℕ => (K : ℝ) / (N : ℝ))
  · filter_upwards [eventually_ge_atTop C] with N hN
    exact (hrate N hN).2
  · exact tendsto_const_div_atTop_nhds_zero_nat (K : ℝ)

/-- The same rate, written with the literal supremum over torus shifts
and maximum over torus time from the original statement. -/
theorem exists_torus_uniform_probability_rate
    (m : ι → ℤ) (hm : PrimitiveNormal m) (hreal : RealAdmissible m)
    (hdim : 2 ≤ Fintype.card ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ C K : ℕ, 0 < C ∧ ∀ N : ℕ, C ≤ N →
      0 < (positiveBoxAdmissible m N).card ∧
        (((positiveBoxAdmissible m N).filter (fun v =>
          ε ≤ torusUniformShiftGap m (positiveBoxCoordinates v))).card : ℝ) /
            (positiveBoxAdmissible m N).card ≤ (K : ℝ) / (N : ℝ) := by
  simpa only [torusUniformShiftGap_eq_real, uniformFailureProbability,
    positiveBoxUniformBad] using exists_uniform_probability_rate m hm hreal hdim ε hε

/-- The strict uniform approximation event has limiting probability one
under sampling of all ordered positive distinct integer velocities. -/
theorem uniformSuccessProbability_tendsto_one
    (m : ι → ℤ) (hm : PrimitiveNormal m) (hreal : RealAdmissible m)
    (hdim : 2 ≤ Fintype.card ι) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (uniformSuccessProbability m ε) atTop (𝓝 1) := by
  obtain ⟨C, _, _, hrate⟩ := exists_uniform_probability_rate m hm hreal hdim ε hε
  have hlim : Tendsto (fun N => 1 - uniformFailureProbability m ε N) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (uniformFailureProbability_tendsto_zero m hm hreal hdim ε hε)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop C] with N hN
  exact (uniformSuccessProbability_eq_one_sub m ε N (hrate N hN).1).symm

def positiveBoxBelow (m : ι → ℤ) (s : ι → ℝ) (u : ℝ) (N : ℕ) :
    Finset (ι → Fin N) :=
  (positiveBoxAdmissible m N).filter
    (fun v => shiftedVelocityValue (positiveBoxCoordinates v) s ≤ u)

/-- A fixed closed subthreshold event has the lower-dimensional count
bound. This does not assert that its exact count is a quasipolynomial. -/
theorem exists_subthreshold_count_bound
    (m : ι → ℤ) (hm : PrimitiveNormal m) (s : ι → ℝ)
    (u : ℝ) (hu : u < predictedValue m s) :
    ∃ R : ℕ, ∀ N : ℕ,
      (positiveBoxBelow m s u N).card ≤ R * N ^ (Fintype.card ι - 2) := by
  classical
  obtain ⟨R, hR⟩ := exists_uniform_bad_count_bound m hm
    (predictedValue m s - u) (sub_pos.mpr hu)
  refine ⟨R, ?_⟩
  intro N
  have hsub : positiveBoxBelow m s u N ⊆
      positiveBoxUniformBad m (predictedValue m s - u) N := by
    intro v hv
    obtain ⟨hvA, hbelow⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hvA, ?_⟩
    calc
      predictedValue m s - u ≤
          predictedValue m s - shiftedVelocityValue (positiveBoxCoordinates v) s :=
        sub_le_sub_left hbelow _
      _ ≤ _ := shiftGap_le_uniformShiftGap m (positiveBoxCoordinates v) s
  exact (Finset.card_le_card hsub).trans (hR N)

end

end Loneliness.Hyperplane
end

open Prove2MeLonelinessHyperplane

open scoped BigOperators

/-! ## Bridge to the platform's definitions (new for this port)

The platform codes the positive box as functions `Fin k → ℕ` with values in `[1, N]`, its
`shifted` and `upper` values with `sSup`/`sInf` and `phaseDistance`, and the failure frequency
with an `sSup` over all shifts. The repository uses `Fin k → Fin N` (entries shifted by one),
`pointClearance` (a finite infimum of `distance x = |x - round x|`), `predictedValue` and
`uniformShiftGap`. The lemmas below identify the two encodings. -/

namespace LonelinessHyperplaneBridge

open Loneliness Loneliness.SubspaceDensity

theorem distance_eq (x : ℝ) : Loneliness.distance x = Prove2MeLonelinessHyperplane.phaseDistance x := by
  unfold Loneliness.distance Prove2MeLonelinessHyperplane.phaseDistance
  exact abs_sub_round_eq_min x

theorem primitive {k : ℕ} (m : Fin k → ℤ) (h : Prove2MeLonelinessHyperplane.PrimitiveNormal m) :
    Loneliness.Hyperplane.PrimitiveNormal m := by
  unfold Loneliness.Hyperplane.PrimitiveNormal
  exact h.2 _ (fun i => Finset.gcd_dvd (Finset.mem_univ i))

theorem admissible {k : ℕ} (m : Fin k → ℤ) (h : Prove2MeLonelinessHyperplane.Admissible m) :
    Loneliness.Hyperplane.RealAdmissible m := by
  obtain ⟨x, hx, hpos, hsum⟩ := h
  exact ⟨x, hsum, hpos, hx⟩

theorem pointClearance_eq {k : ℕ} [Nonempty (Fin k)] (x : Fin k → ℝ) :
    pointClearance x = sInf (Set.range fun i => Prove2MeLonelinessHyperplane.phaseDistance (x i)) := by
  unfold pointClearance
  rw [Finset.inf'_eq_csInf_image, Finset.coe_univ, Set.image_univ]
  congr 1
  ext y
  simp only [Set.mem_range, distance_eq]

theorem shifted_eq {k : ℕ} [Nonempty (Fin k)] (v : Fin k → ℕ) (s : Fin k → ℝ) :
    Prove2MeLonelinessHyperplane.shifted v s =
      Loneliness.Hyperplane.shiftedVelocityValue (fun i => ((v i : ℕ) : ℤ)) s := by
  unfold Prove2MeLonelinessHyperplane.shifted Loneliness.Hyperplane.shiftedVelocityValue
  congr 1
  apply Set.image_congr
  intro t _
  rw [pointClearance_eq]
  congr 1
  ext y
  simp only [Set.mem_range, Pi.add_apply, Pi.smul_apply, smul_eq_mul, integerVector,
    Int.cast_natCast]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, by rw [mul_comm]⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, by rw [mul_comm]⟩

theorem upper_eq {k : ℕ} (m : Fin k → ℤ) (s : Fin k → ℝ) :
    Prove2MeLonelinessHyperplane.upper m s = Loneliness.Hyperplane.predictedValue m s := by
  unfold Prove2MeLonelinessHyperplane.upper Loneliness.Hyperplane.predictedValue
    Loneliness.Hyperplane.normalMass Loneliness.Hyperplane.pairing Loneliness.Hyperplane.centerMinus
  rw [distance_eq]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem mem_box {k : ℕ} (m : Fin k → ℤ) (N : ℕ) (v : Fin k → ℕ) :
    v ∈ Prove2MeLonelinessHyperplane.box m N ↔
      (∀ i, 1 ≤ v i ∧ v i ≤ N) ∧ Function.Injective v ∧ ∑ i, m i * (v i : ℤ) = 0 := by
  classical
  unfold Prove2MeLonelinessHyperplane.box
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, h1, h2⟩
    refine ⟨fun i => ?_, h1, h2⟩
    exact Finset.mem_Icc.mp (Finset.mem_pi.mp hg i (Finset.mem_univ i))
  · rintro ⟨hb, h1, h2⟩
    refine ⟨⟨fun i _ => v i, Finset.mem_pi.mpr fun i _ => Finset.mem_Icc.mpr (hb i), rfl⟩, h1, h2⟩

/-- Entries shifted by one: the repository's box point `w` is the platform's `fun i => w i + 1`. -/
def lift {k N : ℕ} (w : Fin k → Fin N) : Fin k → ℕ := fun i => (w i : ℕ) + 1

theorem coords_lift {k N : ℕ} (w : Fin k → Fin N) :
    Loneliness.Hyperplane.positiveBoxCoordinates w = fun i => ((lift w i : ℕ) : ℤ) := by
  funext i
  simp [Loneliness.Hyperplane.positiveBoxCoordinates, Loneliness.Hyperplane.positiveBoxEntry, lift]

theorem lift_injective {k N : ℕ} : Function.Injective (lift (k := k) (N := N)) := by
  intro a b h
  funext i
  have := congrFun h i
  simp only [lift] at this
  exact Fin.ext (by omega)

theorem lift_mem {k N : ℕ} (m : Fin k → ℤ) (w : Fin k → Fin N)
    (hw : w ∈ Loneliness.Hyperplane.positiveBoxAdmissible m N) :
    lift w ∈ Prove2MeLonelinessHyperplane.box m N := by
  rw [Loneliness.Hyperplane.positiveBoxAdmissible, Finset.mem_filter] at hw
  obtain ⟨-, hpair, hinj⟩ := hw
  rw [mem_box]
  refine ⟨fun i => ⟨by simp [lift], by have := (w i).isLt; simp only [lift]; omega⟩, ?_, ?_⟩
  · intro a b h
    apply hinj
    simp only [lift] at h
    exact Fin.ext (by omega)
  · rw [coords_lift] at hpair
    simpa [Loneliness.Hyperplane.integerPairing] using hpair

theorem lift_surj {k N : ℕ} (m : Fin k → ℤ) (v : Fin k → ℕ)
    (hv : v ∈ Prove2MeLonelinessHyperplane.box m N) :
    ∃ w ∈ Loneliness.Hyperplane.positiveBoxAdmissible m N, lift w = v := by
  rw [mem_box] at hv
  obtain ⟨hb, hinj, hsum⟩ := hv
  let w : Fin k → Fin N := fun i => ⟨v i - 1, by have := hb i; omega⟩
  have hw : lift w = v := by
    funext i; simp only [lift, w]; have := hb i; omega
  refine ⟨w, ?_, hw⟩
  rw [Loneliness.Hyperplane.positiveBoxAdmissible, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [coords_lift, hw]
    simpa [Loneliness.Hyperplane.integerPairing] using hsum
  · intro a b h
    apply hinj
    have h' := congrArg Fin.val h
    simp only [w] at h'
    have := hb a; have := hb b; omega

theorem card_box {k N : ℕ} (m : Fin k → ℤ) :
    (Prove2MeLonelinessHyperplane.box m N).card =
      (Loneliness.Hyperplane.positiveBoxAdmissible m N).card := by
  symm
  refine Finset.card_bij (fun w _ => lift w) (fun w hw => lift_mem m w hw)
    (fun a _ b _ h => lift_injective h) ?_
  intro v hv
  obtain ⟨w, hw, rfl⟩ := lift_surj m v hv
  exact ⟨w, hw, rfl⟩

theorem gap_eq {k N : ℕ} [Nonempty (Fin k)] (m : Fin k → ℤ) (w : Fin k → Fin N) :
    Loneliness.Hyperplane.uniformShiftGap m (Loneliness.Hyperplane.positiveBoxCoordinates w) =
      sSup (Set.range fun s : Fin k → ℝ =>
        Prove2MeLonelinessHyperplane.upper m s - Prove2MeLonelinessHyperplane.shifted (lift w) s) := by
  unfold Loneliness.Hyperplane.uniformShiftGap
  rw [coords_lift]
  have hf : (fun s : Fin k → ℝ =>
      Prove2MeLonelinessHyperplane.upper m s - Prove2MeLonelinessHyperplane.shifted (lift w) s) =
      fun s => Loneliness.Hyperplane.predictedValue m s -
        Loneliness.Hyperplane.shiftedVelocityValue (fun i => ((lift w i : ℕ) : ℤ)) s := by
    funext s
    rw [upper_eq, shifted_eq]
  rw [hf]

theorem card_bad {k N : ℕ} [Nonempty (Fin k)] (m : Fin k → ℤ) (ε : ℝ) :
    ((Prove2MeLonelinessHyperplane.box m N).filter (fun v =>
      ε ≤ sSup (Set.range fun s : Fin k → ℝ =>
        Prove2MeLonelinessHyperplane.upper m s - Prove2MeLonelinessHyperplane.shifted v s))).card =
      (Loneliness.Hyperplane.positiveBoxUniformBad m ε N).card := by
  symm
  refine Finset.card_bij (fun w _ => lift w) ?_ (fun a _ b _ h => lift_injective h) ?_
  · intro w hw
    rw [Loneliness.Hyperplane.positiveBoxUniformBad, Finset.mem_filter] at hw
    rw [Finset.mem_filter]
    exact ⟨lift_mem m w hw.1, by rw [← gap_eq]; exact hw.2⟩
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨w, hw, rfl⟩ := lift_surj m v hv.1
    refine ⟨w, ?_, rfl⟩
    rw [Loneliness.Hyperplane.positiveBoxUniformBad, Finset.mem_filter]
    exact ⟨hw, by rw [gap_eq]; exact hv.2⟩

theorem failure_eq {k N : ℕ} [Nonempty (Fin k)] (m : Fin k → ℤ) (ε : ℝ) :
    Prove2MeLonelinessHyperplane.failureFraction m N ε =
      Loneliness.Hyperplane.uniformFailureProbability m ε N := by
  classical
  unfold Prove2MeLonelinessHyperplane.failureFraction Loneliness.Hyperplane.uniformFailureProbability
  rw [card_box, ← card_bad]

end LonelinessHyperplaneBridge

open Loneliness.SubspaceDensity in
theorem solution (k : ℕ) (_hk : 2 ≤ k) (m : Fin k → ℤ) (_hm : PrimitiveNormal m)
    (_hadm : Admissible m) :
    (∀ N : ℕ, ∀ v ∈ box m N, ∀ s : Fin k → ℝ, shifted v s ≤ upper m s) ∧
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (box m N).Nonempty ∧ failureFraction m N ε ≤ C/(N : ℝ) := by
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hm := LonelinessHyperplaneBridge.primitive m _hm
  have hreal := LonelinessHyperplaneBridge.admissible m _hadm
  refine ⟨?_, ?_⟩
  · intro N v hv s
    rw [LonelinessHyperplaneBridge.mem_box] at hv
    obtain ⟨-, -, hsum⟩ := hv
    rw [LonelinessHyperplaneBridge.shifted_eq, LonelinessHyperplaneBridge.upper_eq]
    unfold Loneliness.Hyperplane.shiftedVelocityValue
    apply csSup_le (Loneliness.Hyperplane.shifted_velocity_image_nonempty _ s)
    rintro _ ⟨t, -, rfl⟩
    apply Loneliness.Hyperplane.hyperplane_point_upper m (Loneliness.Hyperplane.normalMass_pos m hm)
    have hR : (∑ i, (m i : ℝ) * ((v i : ℕ) : ℝ)) = 0 := by exact_mod_cast hsum
    unfold Loneliness.Hyperplane.pairing
    simp only [Pi.smul_apply, smul_eq_mul, integerVector, Int.cast_natCast]
    calc (∑ i, (m i : ℝ) * (t * (v i : ℝ))) = t * ∑ i, (m i : ℝ) * (v i : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := by rw [hR, mul_zero]
  · intro ε hε
    have hdim : 2 ≤ Fintype.card (Fin k) := by simpa using _hk
    obtain ⟨C, K, hC, hrate⟩ :=
      Loneliness.Hyperplane.exists_uniform_probability_rate m hm hreal hdim ε hε
    refine ⟨(K : ℝ) + 1, by positivity, C, fun N hN => ?_⟩
    obtain ⟨hcard, hbound⟩ := hrate N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hC hN)
    refine ⟨?_, ?_⟩
    · rw [← Finset.card_pos, LonelinessHyperplaneBridge.card_box]; exact hcard
    · rw [LonelinessHyperplaneBridge.failure_eq]
      exact hbound.trans (div_le_div_of_nonneg_right (by linarith) hNpos.le)

