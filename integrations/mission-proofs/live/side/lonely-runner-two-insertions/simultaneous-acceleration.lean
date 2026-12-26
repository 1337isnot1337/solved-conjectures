import Mathlib
import Definitions.Def_Prove2MeTwoLonelyRunnerInsertions

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
the 26 modules lean/Conjectures/Loneliness*.lean in the import closure of
LonelinessTwoInsertionsAccelerations.lean (https://github.com/1337isnot1337/solved-conjectures),
curated by OpenAI Codex and Cinna Davis. The tight base family and its gcd criterion are due to
Goddyn and Wong ("Tight instances of the lonely runner", Theorems 2.3 and 3.1). Used under the MIT License:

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

Changes for Prove2Me: the modules merged into one file in dependency order (imports removed, each
module wrapped in its own `section`); `set_option autoImplicit false` added; binary-operator
spacing `0<m` -> `0 < m` and `≤m` -> `≤ m` in ten places, because with `import Mathlib` the tokens
`<m`, `≤m` and `≤s` are Matroid/Graph notations. New: the bridge `phaseDistance_eq` (the platform's
`min f (1-f)` equals the source's `|x - round x|`, by Mathlib's `abs_sub_round_eq_min`) and the
final `solution`, which combines the source's `two_speed_window` with `accelerated_speed_good` for
each accelerated speed. The source's sixteen `decide +kernel` checks are unchanged (no
`native_decide`).
-/

set_option autoImplicit false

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

-- ===== from lean/Conjectures/LonelinessRational.lean =====
section
namespace Loneliness

theorem clearance_eq_member {ds : List ℕ} (hne : ds ≠ []) (t : ℝ) :
    ∃ d ∈ ds, clearance ds t = distance (d * t) := by
  induction ds with
  | nil => exact False.elim (hne rfl)
  | cons d ds ih =>
    by_cases he : ds = []
    · subst ds
      exact ⟨d, by simp, min_eq_left (distance_le_half _)⟩
    · obtain ⟨e, he, heq⟩ := ih he
      by_cases hd : distance (d * t) ≤ clearance ds t
      · exact ⟨d, by simp, min_eq_left hd⟩
      · exact ⟨e, by simp [he], (min_eq_right (le_of_not_ge hd)).trans heq⟩

theorem distance_int_div (p n : ℤ) (hn : 0 < n) :
    distance ((p : ℝ) / n) =
      ((min (p % n) (n - p % n) : ℤ) : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfract : Int.fract ((p : ℝ) / n) = ((p % n : ℤ) : ℝ) / n := by
    have hnN : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.le
    have hnC : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast hnN
    have h := (Int.fract_div_intCast_eq_div_intCast_mod (m := p) (n := n.toNat) :
      Int.fract ((p : ℝ) / n.toNat) = ((p % (n.toNat : ℤ) : ℤ) : ℝ) / n.toNat)
    simpa only [hnN, hnC] using h
  rw [distance, abs_sub_round_eq_min, hfract]
  have hsub : (1 : ℝ) - ((p % n : ℤ) : ℝ) / n =
      ((n - p % n : ℤ) : ℝ) / n := by
    push_cast
    rw [sub_div, div_self hnR.ne']
  rw [hsub, Int.cast_min]
  exact min_div_div_right hnR.le _ _

end Loneliness
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsInterval.lean =====
section
/-! Literal interval certificates for two unrestricted added speeds.
The second speed is unbounded: an interval of width at least `2*δ/v`
always contains a point whose `v`-phase has distance at least `δ`.
No sampled-time maximum is used. -/

namespace Loneliness.TwoInsertions

noncomputable section

def window (p : ℕ) : Set ℝ := Set.Icc (1 / (p + 2 : ℝ)) (1 / (p : ℝ))

def TwoSpeedWindow (p b c : ℕ) : Prop :=
  ∃ t ∈ window p,
    1 / (p + 2 : ℝ) ≤ distance ((b : ℝ) * t) ∧
    1 / (p + 2 : ℝ) ≤ distance ((c : ℝ) * t)

theorem exists_good_on_interval (v a b δ : ℝ) (hv : 0 < v)
    (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2) (hwidth : 2*δ/v ≤ b-a) :
    ∃ t ∈ Set.Icc a b, δ ≤ distance (v*t) := by
  have hab : a ≤ b := by
    have hn : 0 ≤ 2*δ/v := by positivity
    linarith
  by_cases hgood : δ ≤ distance (v*a)
  · exact ⟨a, ⟨le_rfl, hab⟩, hgood⟩
  · have hbad : |v*a - (round (v*a) : ℝ)| < δ := lt_of_not_ge hgood
    obtain ⟨hl, hu⟩ := abs_lt.mp hbad
    let z : ℤ := round (v*a)
    let t : ℝ := ((z : ℝ)+δ)/v
    have hscaled : 2*δ ≤ (b-a)*v := (div_le_iff₀ hv).mp hwidth
    have hvt : v*t = (z : ℝ)+δ := by
      dsimp [t]
      field_simp [ne_of_gt hv]
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · apply (le_div_iff₀ hv).mpr
      dsimp [z]
      nlinarith
    · apply (div_le_iff₀ hv).mpr
      dsimp [z]
      nlinarith
    · apply distance_lower_of_cell (k := z)
      · rw [hvt]
        linarith
      · rw [hvt]
        linarith

theorem twoSpeedWindow_symm {p b c : ℕ} (h : TwoSpeedWindow p b c) :
    TwoSpeedWindow p c b := by
  obtain ⟨t, ht, hb, hc⟩ := h
  exact ⟨t, ht, hc, hb⟩

end

structure IntervalCertificate where
  left : ℚ
  right : ℚ
  shift : ℤ
  cutoff : ℕ
  deriving DecidableEq, Repr

def IntervalCertificate.Valid (p b : ℕ) (a : IntervalCertificate) : Prop :=
  1 / (p + 2 : ℚ) ≤ a.left ∧ a.left ≤ a.right ∧
  a.right ≤ 1 / (p : ℚ) ∧
  1 / (p + 2 : ℚ) ≤ (b : ℚ)*a.left-a.shift ∧
  (b : ℚ)*a.right-a.shift ≤ 1-1/(p+2 : ℚ) ∧
  0 < a.cutoff ∧ 2 ≤ (p+2 : ℚ)*a.cutoff*(a.right-a.left)

instance (p b : ℕ) (a : IntervalCertificate) : Decidable (a.Valid p b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem IntervalCertificate.good {p b : ℕ} {a : IntervalCertificate}
    (h : a.Valid p b) {t : ℝ} (ht : t ∈ Set.Icc (a.left : ℝ) a.right) :
    1/(p+2 : ℝ) ≤ distance ((b : ℝ)*t) := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hl : 1/(p+2 : ℝ) ≤ (b : ℝ)*(a.left : ℝ)-a.shift := by
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast] using
      (Rat.cast_le (K := ℝ)).mpr h.2.2.2.1
  have hu : (b : ℝ)*(a.right : ℝ)-a.shift ≤ 1-1/(p+2 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast] using
      (Rat.cast_le (K := ℝ)).mpr h.2.2.2.2.1
  apply distance_lower_of_cell (k := a.shift)
  · nlinarith [mul_le_mul_of_nonneg_left ht.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left ht.2 hb]

theorem IntervalCertificate.unbounded_second {p b c : ℕ} {a : IntervalCertificate}
    (hp : 3 ≤ p) (h : a.Valid p b) (hc : a.cutoff ≤ c) : TwoSpeedWindow p b c := by
  have hcpos : 0 < c := lt_of_lt_of_le h.2.2.2.2.2.1 hc
  have hcr : (0 : ℝ) < c := by exact_mod_cast hcpos
  have hq : (0 : ℝ) < p+2 := by positivity
  have hq2 : (2 : ℝ) ≤ p+2 := by
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hwidth : 2*(1/(p+2 : ℝ))/(c : ℝ) ≤ (a.right : ℝ)-a.left := by
    have hscale : (2 : ℝ) ≤ (p+2 : ℝ)*(a.cutoff : ℝ)*
        ((a.right : ℝ)-(a.left : ℝ)) := by exact_mod_cast h.2.2.2.2.2.2
    have hnonneg : (0 : ℝ) ≤ (a.right : ℝ)-a.left := by
      exact_mod_cast sub_nonneg.mpr h.2.1
    have hcut : (a.cutoff : ℝ) ≤ c := by exact_mod_cast hc
    have hbound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcut hq.le) hnonneg
    apply (div_le_iff₀ hcr).mpr
    have hdiv : 2/(p+2 : ℝ) ≤ ((a.right : ℝ)-a.left)*(c : ℝ) :=
      (div_le_iff₀ hq).mpr (by nlinarith)
    simpa only [one_div, div_eq_mul_inv, one_mul] using hdiv
  obtain ⟨t, ht, hct⟩ := exists_good_on_interval (c : ℝ) a.left a.right
    (1/(p+2 : ℝ)) hcr (by positivity)
    ((one_div_le_one_div_of_le (by norm_num) hq2)) hwidth
  refine ⟨t, ⟨?_, ?_⟩, IntervalCertificate.good h ht, hct⟩
  · have hl : 1/(p+2 : ℝ) ≤ (a.left : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
        Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr h.1
    exact hl.trans ht.1
  · have hu : (a.right : ℝ) ≤ 1/(p : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).mpr h.2.2.1
    exact ht.2.trans hu

structure PairCertificate where
  time : ℚ
  firstShift : ℤ
  secondShift : ℤ
  deriving DecidableEq, Repr

def PairCertificate.Valid (p b c : ℕ) (a : PairCertificate) : Prop :=
  1/(p+2 : ℚ) ≤ a.time ∧ a.time ≤ 1/(p : ℚ) ∧
  LowerCertificate [b,c] (1/(p+2 : ℚ)) a.time [a.firstShift,a.secondShift]

instance (p b c : ℕ) (a : PairCertificate) : Decidable (a.Valid p b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem PairCertificate.sound {p b c : ℕ} {a : PairCertificate}
    (h : a.Valid p b c) : TwoSpeedWindow p b c := by
  refine ⟨a.time, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr h.1
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).mpr h.2.1
  · have hgood := lowerCertificate_sound h.2.2 b (by simp)
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_natCast] using hgood
  · have hgood := lowerCertificate_sound h.2.2 c (by simp)
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_natCast] using hgood

end Loneliness.TwoInsertions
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

-- ===== from lean/Conjectures/LonelinessTwoInsertionsMeasure.lean =====
section
/-! Exact periodic bad-length bounds on arbitrary real intervals.
The last theorem supplies the analytic cutoff used by the finite rows. -/

namespace Loneliness.TwoInsertions

open MeasureTheory Set
open scoped Interval

noncomputable section

theorem periodic_integral_upper (f : ℝ → ℝ) (T M a b : ℝ)
    (hT : 0 < T) (hf : Function.Periodic f T) (hnonneg : ∀ x, 0 ≤ f x)
    (hInt : ∀ x y, IntervalIntegrable f volume x y)
    (hM : (∫ x in 0..T, f x) = M) :
    (∫ x in a..b, f x) ≤ (b-a)*M/T+M := by
  let g : ℝ → ℝ := fun x => f (x+a)
  have hg : Function.Periodic g T := by
    intro x
    dsimp [g]
    rw [show x+T+a = (x+a)+T by ring]
    exact hf (x+a)
  have hgInt (x y : ℝ) : IntervalIntegrable g volume x y := by
    simpa only [g, add_sub_cancel_right] using (hInt (x+a) (y+a)).comp_add_right a
  have hgM : (∫ x in 0..T, g x) = M := by
    have hper : (∫ x in a..a+T, f x) = M := by
      simpa only [zero_add, hM] using hf.intervalIntegral_add_eq a 0
    dsimp [g]
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm T a] using hper
  have hMnonneg : 0 ≤ M := by
    rw [← hM]
    exact intervalIntegral.integral_nonneg_of_forall hT.le hnonneg
  have hSup : sSup ((fun t : ℝ => ∫ x in 0..t, g x) '' Icc 0 T) ≤ M := by
    apply csSup_le
    · exact ⟨0, 0, ⟨le_rfl, hT.le⟩, by simp⟩
    · rintro y ⟨t, ht, rfl⟩
      rw [← hgM]
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall (fun x => hnonneg (x+a))) (hgInt 0 T)
  have h := hg.integral_le_sSup_add_zsmul_of_pos (hgInt 0 T) hT (b-a)
  rw [hgM] at h
  have hfloor := mul_le_mul_of_nonneg_right (Int.floor_le ((b-a)/T)) hMnonneg
  have hshift : (∫ x in 0..b-a, g x) = ∫ x in a..b, f x := by
    dsimp [g]
    rw [intervalIntegral.integral_comp_add_right]
    simp only [zero_add, sub_add_cancel]
  rw [hshift] at h
  simp only [zsmul_eq_mul] at h
  calc
    (∫ x in a..b, f x) ≤ M + ((b-a)/T)*M := by linarith
    _ = (b-a)*M/T+M := by ring

def badIndicator (δ : ℝ) : ℝ → ℝ := by
  classical
  exact {x | distance x ≤ δ}.indicator (fun _ => 1)

theorem badIndicator_nonneg (δ x : ℝ) : 0 ≤ badIndicator δ x := by
  classical
  by_cases h : distance x ≤ δ <;> simp [badIndicator, h]

theorem badIndicator_eq_one {δ x : ℝ} (h : distance x ≤ δ) :
    badIndicator δ x = 1 := by
  classical
  simp [badIndicator, h]

theorem badIndicator_measurableSet (δ : ℝ) : MeasurableSet {x | distance x ≤ δ} :=
  (isClosed_le continuous_distance continuous_const).measurableSet

theorem badIndicator_intervalIntegrable (δ a b : ℝ) :
    IntervalIntegrable (badIndicator δ) volume a b := by
  have h : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
    intervalIntegrable_const
  exact ⟨h.1.indicator (badIndicator_measurableSet δ),
    h.2.indicator (badIndicator_measurableSet δ)⟩

theorem badIndicator_periodic (δ : ℝ) : Function.Periodic (badIndicator δ) 1 := by
  classical
  intro x
  have hd : distance (x+1) = distance x := by
    simpa using CriticalFamilies.distance_add_int x 1
  simp only [badIndicator, Set.indicator_apply, mem_ofPred_eq, hd]

theorem distance_on_unit (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    distance x = min x (1-x) := by
  rcases lt_or_eq_of_le hx.2 with hx1 | rfl
  · unfold distance
    rw [abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨hx.1, hx1⟩]
  · norm_num [distance]

theorem badIndicator_integral_one (δ : ℝ) (hδ : 0 ≤ δ) (hhalf : δ < 1/2) :
    (∫ x in 0..1, badIndicator δ x) = 2*δ := by
  classical
  have hset : {x : ℝ | distance x ≤ δ} ∩ Ioc 0 1 = Ioc 0 δ ∪ Icc (1-δ) 1 := by
    ext x
    constructor
    · rintro ⟨hbad, hx0, hx1⟩
      change distance x ≤ δ at hbad
      rw [distance_on_unit x ⟨hx0.le, hx1⟩] at hbad
      rcases min_le_iff.mp hbad with hleft | hright
      · exact Or.inl ⟨hx0, hleft⟩
      · exact Or.inr ⟨by linarith, hx1⟩
    · rintro (hx | hx)
      · have hx1 : x ≤ 1 := by linarith [hx.2]
        refine ⟨?_, hx.1, hx1⟩
        change distance x ≤ δ
        rw [distance_on_unit x ⟨hx.1.le, hx1⟩]
        exact (min_le_left _ _).trans hx.2
      · have hx0 : 0 < x := by linarith [hx.1]
        refine ⟨?_, hx0, hx.2⟩
        change distance x ≤ δ
        rw [distance_on_unit x ⟨hx0.le, hx.2⟩]
        exact (min_le_right _ _).trans (by linarith [hx.1])
  have hd : Disjoint (Ioc (0 : ℝ) δ) (Icc (1-δ) 1) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    linarith [hx.2, hy.1]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change (∫ x in Ioc (0 : ℝ) 1,
    ({x : ℝ | distance x ≤ δ}.indicator (fun _ => (1 : ℝ))) x) = _
  rw [integral_indicator_const (1 : ℝ) (badIndicator_measurableSet δ),
    measureReal_restrict_apply (badIndicator_measurableSet δ), hset,
    measureReal_union hd measurableSet_Icc measure_Ioc_lt_top.ne measure_Icc_lt_top.ne,
    Real.volume_real_Ioc_of_le hδ,
    Real.volume_real_Icc_of_le (by linarith : 1-δ ≤ (1 : ℝ))]
  simp only [smul_eq_mul, mul_one]
  ring

theorem speed_bad_integral_bound (v δ a b : ℝ) (hv : 0 < v)
    (hδ : 0 ≤ δ) (hhalf : δ < 1/2) :
    (∫ t in a..b, badIndicator δ (v*t)) ≤ 2*δ*(b-a)+2*δ/v := by
  have h := periodic_integral_upper (badIndicator δ) 1 (2*δ) (v*a) (v*b)
    (by norm_num) (badIndicator_periodic δ) (badIndicator_nonneg δ)
    (badIndicator_intervalIntegrable δ) (badIndicator_integral_one δ hδ hhalf)
  rw [intervalIntegral.integral_comp_mul_left (badIndicator δ) hv.ne']
  simp only [smul_eq_mul]
  calc
    v⁻¹*(∫ x in v*a..v*b, badIndicator δ x) ≤
        v⁻¹*((v*b-v*a)*(2*δ)/1+2*δ) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hv.le)
    _ = 2*δ*(b-a)+2*δ/v := by field_simp [hv.ne']

theorem two_speed_interval_of_length (v w δ a b : ℝ)
    (hv : 0 < v) (hw : 0 < w) (hδ : 0 ≤ δ) (hhalf : δ < 1/2)
    (hab : a ≤ b) (hbound : 4*δ*(b-a)+2*δ/v+2*δ/w < b-a) :
    ∃ t ∈ Icc a b, δ ≤ distance (v*t) ∧ δ ≤ distance (w*t) := by
  classical
  by_contra hn
  have hcover : ∀ t ∈ Icc a b, (1 : ℝ) ≤ badIndicator δ (v*t)+badIndicator δ (w*t) := by
    intro t ht
    by_cases hbad : distance (v*t) ≤ δ
    · rw [badIndicator_eq_one hbad]
      linarith [badIndicator_nonneg δ (w*t)]
    · have hbad' : distance (w*t) ≤ δ := by
        by_contra hw'
        exact hn ⟨t, ht, (lt_of_not_ge hbad).le, (lt_of_not_ge hw').le⟩
      rw [badIndicator_eq_one hbad']
      linarith [badIndicator_nonneg δ (v*t)]
  have hi (u : ℝ) (hu : 0 < u) :
      IntervalIntegrable (fun t => badIndicator δ (u*t)) volume a b := by
    simpa only [mul_div_cancel_left₀ _ hu.ne'] using
      (badIndicator_intervalIntegrable δ (u*a) (u*b)).comp_mul_left (c := u)
  have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    ((hi v hv).add (hi w hw)) hcover
  rw [intervalIntegral.integral_add (hi v hv) (hi w hw)] at h
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  linarith [speed_bad_integral_bound v δ a b hv hδ hhalf,
    speed_bad_integral_bound w δ a b hw hδ hhalf]

theorem window_of_measure (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c)
    (hbound : 4/(p+2 : ℝ)+(p : ℝ)/b+(p : ℝ)/c < 1) :
    TwoSpeedWindow p b c := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hq : (0 : ℝ) < p+2 := by positivity
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hwidth : 1/(p : ℝ)-1/(p+2 : ℝ) = 2/((p : ℝ)*(p+2)) := by
    field_simp [hpR.ne', hq.ne']
    ring
  have hpos : (0 : ℝ) < 1/(p : ℝ)-1/(p+2 : ℝ) := by rw [hwidth]; positivity
  have heq : 4*(1/(p+2 : ℝ))*(1/(p : ℝ)-1/(p+2 : ℝ))+
        2*(1/(p+2 : ℝ))/(b : ℝ)+2*(1/(p+2 : ℝ))/(c : ℝ) =
      (4/(p+2 : ℝ)+(p : ℝ)/b+(p : ℝ)/c)*
        (1/(p : ℝ)-1/(p+2 : ℝ)) := by
    rw [hwidth]
    field_simp [hpR.ne', hq.ne', hbR.ne', hcR.ne']
  apply two_speed_interval_of_length (b : ℝ) (c : ℝ) (1/(p+2 : ℝ))
    (1/(p+2 : ℝ)) (1/(p : ℝ)) hbR hcR (by positivity)
  · apply (div_lt_iff₀ hq).mpr
    linarith
  · linarith
  · rw [heq]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hbound hpos

end

end Loneliness.TwoInsertions
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsRows.lean =====
section
/-! A finite row proves an unbounded second-speed statement. It stores one
good interval for the first speed and exact witnesses only below the
proved interval cutoff. -/

namespace Loneliness.TwoInsertions

structure BaseRow where
  interval : IntervalCertificate
  witnesses : List PairCertificate
  deriving DecidableEq, Repr

def BaseRow.Valid (p b : ℕ) (r : BaseRow) : Prop :=
  r.interval.Valid p b ∧ r.interval.cutoff ≤ b+r.witnesses.length ∧
    ∀ i : Fin r.witnesses.length, (r.witnesses.get i).Valid p b (b+i.val)

instance (p b : ℕ) (r : BaseRow) : Decidable (r.Valid p b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem BaseRow.sound {p b c : ℕ} {r : BaseRow}
    (hp : 3 ≤ p) (h : r.Valid p b) (hbc : b ≤ c) : TwoSpeedWindow p b c := by
  by_cases hc : r.interval.cutoff ≤ c
  · exact IntervalCertificate.unbounded_second hp h.1 hc
  · have hi : c-b < r.witnesses.length := by
      have hlength := h.2.1
      omega
    let i : Fin r.witnesses.length := ⟨c-b, hi⟩
    have hgood := PairCertificate.sound (h.2.2 i)
    have he : b+i.val = c := by dsimp [i]; omega
    rwa [he] at hgood

def smallBound (p : ℕ) : ℕ := 2*p*(p+2)/(p-2)

theorem checked_rows_sound (p : ℕ) (rows : List BaseRow)
    (hp : 3 ≤ p) (hsize : rows.length = smallBound p)
    (hvalid : ∀ i : Fin rows.length, (rows.get i).Valid p (i.val+1))
    (b c : ℕ) (hb : 1 ≤ b) (hbound : b ≤ smallBound p) (hbc : b ≤ c) :
    TwoSpeedWindow p b c := by
  have hi : b-1 < rows.length := by omega
  let i : Fin rows.length := ⟨b-1, hi⟩
  have hindex : i.val+1 = b := by dsimp [i]; omega
  have hrow := hvalid i
  rw [hindex] at hrow
  exact BaseRow.sound hp hrow hbc

end Loneliness.TwoInsertions
end

-- ===== from lean/Conjectures/LonelinessModularWitness.lean =====
section
/-! Sound modular witnesses for the actual real-time loneliness value.
All finite checks use natural-number residues. -/

namespace Loneliness.Modular

def folded (m a : ℕ) : ℕ := min (a % m) (m - a % m)

def Witness (k m t : ℕ) (ds : List ℕ) : Prop :=
  ∀ d ∈ ds, m ≤ k * folded m (t * d)

instance (k m t : ℕ) (ds : List ℕ) : Decidable (Witness k m t ds) :=
  inferInstanceAs (Decidable (∀ d ∈ ds, m ≤ k * folded m (t*d)))

def HasWitness (k m : ℕ) (ds : List ℕ) : Prop := ∃ t, Witness k m t ds

@[simp] theorem folded_mod (m a : ℕ) : folded m (a % m) = folded m a := by
  simp [folded]

theorem folded_eq_of_mod_eq {m a b : ℕ} (h : a % m = b % m) :
    folded m a = folded m b := by simp only [folded,h]

theorem folded_le_half (m a : ℕ) : 2 * folded m a ≤ m := by
  by_cases hm : m=0
  · subst m
    simp [folded]
  · have h := Nat.mod_lt a (Nat.pos_of_ne_zero hm)
    have h₁ := min_le_left (a%m) (m-a%m)
    have h₂ := min_le_right (a%m) (m-a%m)
    unfold folded
    omega

theorem distance_nat_div (a m : ℕ) (hm : 0 < m) :
    distance ((a : ℝ) / m) = (folded m a : ℝ) / m := by
  have h := distance_int_div (a : ℤ) (m : ℤ) (by exact_mod_cast hm)
  have hmod : a % m ≤ m := (Nat.mod_lt a hm).le
  simpa only [← Int.natCast_emod, Nat.cast_min, Nat.cast_sub hmod,
    Int.cast_natCast, Int.cast_min, Int.cast_sub, folded] using h

theorem witness_clearance_lower {k m t : ℕ} {ds : List ℕ}
    (hk : 2 ≤ k) (hm : 0 < m) (hw : Witness k m t ds) :
    (1 : ℝ) / k ≤ clearance ds ((t : ℝ) / m) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  apply le_clearance
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  · intro d hd
    have h := hw d hd
    have hR : (m : ℝ) ≤ (k : ℝ) * (folded m (t*d) : ℝ) := by exact_mod_cast h
    have he : (d : ℝ) * ((t : ℝ) / m) = ((t*d : ℕ) : ℝ) / m := by
      push_cast
      ring
    rw [he,distance_nat_div _ _ hm]
    apply (div_le_div_iff₀ hkR hmR).mpr
    simpa only [one_mul,mul_one,mul_comm] using hR

/-- A modular witness proves the actual real supremum is at least `1/k`.
The multiplier need not be reduced and the speed list may have repeats. -/
theorem witness_value_lower {k m t : ℕ} {ds : List ℕ}
    (hk : 2 ≤ k) (hm : 0 < m) (hw : Witness k m t ds) :
    (1 : ℝ) / k ≤ value ds :=
  (witness_clearance_lower hk hm hw).trans
    (CriticalFamilies.le_value_any ds ((t : ℝ)/m))

theorem hasWitness_value_lower {k m : ℕ} {ds : List ℕ}
    (hk : 2 ≤ k) (hm : 0 < m) (hw : HasWitness k m ds) :
    (1 : ℝ) / k ≤ value ds := by
  obtain ⟨t,ht⟩ := hw
  exact witness_value_lower hk hm ht

theorem no_witness_of_value_lt {k m : ℕ} {ds : List ℕ}
    (hk : 2 ≤ k) (hm : 0 < m) (hv : value ds < (1 : ℝ)/k) :
    ¬ HasWitness k m ds :=
  fun hw => (not_le_of_gt hv) (hasWitness_value_lower hk hm hw)

theorem witness_mod_time (k m t : ℕ) (ds : List ℕ) :
    Witness k m (t % m) ds ↔ Witness k m t ds := by
  have he (d : ℕ) : folded m ((t%m)*d) = folded m (t*d) :=
    folded_eq_of_mod_eq (by simp [Nat.mul_mod])
  simp only [Witness,he]

theorem witness_mod_speeds (k m t : ℕ) (ds : List ℕ) :
    Witness k m t (ds.map (· % m)) ↔ Witness k m t ds := by
  have he (d : ℕ) : folded m (t*(d%m)) = folded m (t*d) :=
    folded_eq_of_mod_eq (by simp [Nat.mul_mod])
  simp only [Witness,List.forall_mem_map,he]

theorem witness_perm {k m t : ℕ} {ds es : List ℕ} (h : ds.Perm es) :
    Witness k m t ds ↔ Witness k m t es := by
  constructor
  · intro hw d hd
    exact hw d (h.mem_iff.mpr hd)
  · intro hw d hd
    exact hw d (h.mem_iff.mp hd)

theorem hasWitness_perm {k m : ℕ} {ds es : List ℕ} (h : ds.Perm es) :
    HasWitness k m ds ↔ HasWitness k m es :=
  exists_congr (fun _ => witness_perm h)

theorem folded_eq_of_add_mod_zero {m a b : ℕ} (hm : 0< m)
    (h : (a+b)%m=0) : folded m a = folded m b := by
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  have hab : (a%m+b%m)%m=0 := (Nat.add_mod a b m).symm.trans h
  have hs : a%m+b%m=0 ∨ a%m+b%m=m := by
    by_cases hlt : a%m+b%m< m
    · left
      simpa only [Nat.mod_eq_of_lt hlt] using hab
    · right
      have hsub : a%m+b%m-m< m := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hab
      omega
  unfold folded
  rcases hs with hs | hs
  · have haz : a%m=0 := by omega
    have hbz : b%m=0 := by omega
    simp [haz,hbz]
  · have h₁ : m-a%m=b%m := by omega
    have h₂ : m-b%m=a%m := by omega
    simp only [h₁,h₂,min_comm]

theorem folded_mul_negResidue (m a t : ℕ) (hm : 0< m) :
    folded m (t*(m-a%m)) = folded m (t*a) := by
  have ham : a%m≤ m := (Nat.mod_lt a hm).le
  have hsum : a%m+(m-a%m)=m := by omega
  have hz : (a+(m-a%m))%m=0 := by
    calc
      (a+(m-a%m))%m = (a%m+(m-a%m))%m := by simp [Nat.add_mod]
      _ = 0 := by rw [hsum]; simp
  apply (folded_eq_of_add_mod_zero hm ?_).symm
  rw [←Nat.mul_add,Nat.mul_mod,hz]
  simp

/-- Folding each residue chooses one of its two signs. It leaves every
modular witness unchanged, even when the coordinates are folded independently. -/
theorem folded_mul_folded (m a t : ℕ) (hm : 0< m) :
    folded m (t*folded m a) = folded m (t*a) := by
  by_cases ha : a%m≤ m-a%m
  · have he : folded m a = a%m := min_eq_left ha
    rw [he]
    exact folded_eq_of_mod_eq (by simp [Nat.mul_mod])
  · have he : folded m a = m-a%m := min_eq_right (by omega)
    rw [he]
    exact folded_mul_negResidue m a t hm

theorem witness_folded_speeds (k m t : ℕ) (ds : List ℕ) (hm : 0< m) :
    Witness k m t (ds.map (folded m)) ↔ Witness k m t ds := by
  simp only [Witness,List.forall_mem_map,folded_mul_folded m _ t hm]

theorem witness_negated_speeds (k m t : ℕ) (ds : List ℕ) (hm : 0< m) :
    Witness k m t (ds.map (fun d => m-d%m)) ↔ Witness k m t ds := by
  simp only [Witness,List.forall_mem_map,folded_mul_negResidue m _ t hm]

theorem witness_scaled_speeds (k m t u : ℕ) (ds : List ℕ) :
    Witness k m t (ds.map (u*·)) ↔ Witness k m (t*u) ds := by
  simp only [Witness,List.forall_mem_map,Nat.mul_assoc]

theorem folded_unit_cancel {m u v : ℕ} (h : (u*v)%m=1%m) (a : ℕ) :
    folded m (v*(u*a)) = folded m a := by
  apply folded_eq_of_mod_eq
  calc
    (v*(u*a))%m = ((u*v)*a)%m := by congr 1; ring
    _ = ((u*v)%m*(a%m))%m := Nat.mul_mod _ _ _
    _ = ((1%m)*(a%m))%m := by rw [h]
    _ = a%m := by rw [←Nat.mul_mod]; simp

/-- Common multiplication by a unit preserves existence of a witness. The
inverse is supplied as a finite modular equation, which is directly decidable. -/
theorem hasWitness_unit {k m u v : ℕ} (h : (u*v)%m=1%m) (ds : List ℕ) :
    HasWitness k m (ds.map (u*·)) ↔ HasWitness k m ds := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t*u,(witness_scaled_speeds k m t u ds).mp ht⟩
  · rintro ⟨t,ht⟩
    refine ⟨t*v,?_⟩
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have he : (t*v)*(u*a)=v*(u*(t*a)) := by ring
    rw [he,folded_unit_cancel h]
    exact ht a ha

theorem hasWitness_folded_unit {k m u v : ℕ} (hm : 0< m)
    (h : (u*v)%m=1%m) (ds : List ℕ) :
    HasWitness k m (ds.map (fun d => folded m (u*d))) ↔ HasWitness k m ds := by
  have hh : ds.map (fun d => folded m (u*d)) = (ds.map (u*·)).map (folded m) := by
    simp only [List.map_map,Function.comp_def]
  rw [hh]
  exact (exists_congr (fun t => witness_folded_speeds k m t _ hm)).trans
    (hasWitness_unit h ds)

end Loneliness.Modular
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsDivisibility.lean =====
section
/-! The elementary residue and divisor reductions for the prescribed
two-speed interval. The two extra speeds have no imposed upper bound. -/

namespace Loneliness.TwoInsertions

theorem reciprocal_residue_lower (v d : ℕ) (hd : 0 < d) (hnot : ¬ d ∣ v) :
    1/(d : ℝ) ≤ distance ((v : ℝ)/(d : ℝ)) := by
  have hmod : v%d < d := Nat.mod_lt v hd
  have hnonzero : v%d ≠ 0 := fun h => hnot (Nat.dvd_of_mod_eq_zero h)
  have hfold : 1 ≤ Modular.folded d v := by
    unfold Modular.folded
    omega
  have hfoldR : (1 : ℝ) ≤ (Modular.folded d v : ℝ) := by exact_mod_cast hfold
  rw [Modular.distance_nat_div v d hd]
  exact div_le_div_of_nonneg_right hfoldR (Nat.cast_nonneg d)

theorem failed_endpoints_divisibility (p b c : ℕ) (hp : 3 ≤ p)
    (hfail : ¬ TwoSpeedWindow p b c) :
    ∀ d : ℕ, p ≤ d → d ≤ p+2 → d ∣ b ∨ d ∣ c := by
  intro d hpd hdq
  by_cases hb : d ∣ b
  · exact Or.inl hb
  right
  by_contra hc
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hd : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo : 1/(p+2 : ℝ) ≤ 1/(d : ℝ) :=
    one_div_le_one_div_of_le hdR (by exact_mod_cast hdq)
  have hhi : 1/(d : ℝ) ≤ 1/(p : ℝ) :=
    one_div_le_one_div_of_le hpR (by exact_mod_cast hpd)
  apply hfail
  refine ⟨1/(d : ℝ), ⟨hlo, hhi⟩, ?_, ?_⟩
  · simpa only [div_eq_mul_inv, one_mul] using hlo.trans (reciprocal_residue_lower b d hd hb)
  · simpa only [div_eq_mul_inv, one_mul] using hlo.trans (reciprocal_residue_lower c d hd hc)

theorem common_divisors_product_bound (a d v : ℕ) (hv : 0 < v)
    (ha : a ∣ v) (hd : d ∣ v) : a*d ≤ Nat.gcd a d*v := by
  have hl : Nat.lcm a d ≤ v := Nat.le_of_dvd hv (Nat.lcm_dvd ha hd)
  have h := Nat.mul_le_mul_left (Nat.gcd a d) hl
  rwa [Nat.gcd_mul_lcm] at h

theorem consecutive_divisors_product_le (p v : ℕ) (hv : 0 < v)
    (h₀ : p ∣ v) (h₁ : p+1 ∣ v) : p*(p+1) ≤ v := by
  have h := common_divisors_product_bound p (p+1) v hv h₀ h₁
  have hg : Nat.gcd p (p+1) = 1 := by
    rw [Nat.add_comm p 1, Nat.gcd_add_self_right]
    simp
  simpa only [hg, one_mul] using h

theorem two_apart_divisors_product_le (p v : ℕ) (hv : 0 < v)
    (h₀ : p ∣ v) (h₂ : p+2 ∣ v) : p*(p+2) ≤ 2*v := by
  have h := common_divisors_product_bound p (p+2) v hv h₀ h₂
  have hg : Nat.gcd p (p+2) ≤ 2 := by
    rw [Nat.add_comm p 2, Nat.gcd_add_self_right]
    exact Nat.gcd_le_right p (by decide)
  exact h.trans (Nat.mul_le_mul_right v hg)

theorem failed_endpoints_large_second (p b c : ℕ) (hp : 3 ≤ p)
    (hb : 0 < b) (hbc : b ≤ c) (hfail : ¬ TwoSpeedWindow p b c) :
    p*(p+2) ≤ 2*c := by
  have hc : 0 < c := hb.trans_le hbc
  have hdiv := failed_endpoints_divisibility p b c hp hfail
  have h₀ := hdiv p le_rfl (by omega)
  have h₁ := hdiv (p+1) (by omega) (by omega)
  have h₂ := hdiv (p+2) (by omega) le_rfl
  have hpair (v : ℕ) (hv : 0 < v)
      (h : (p ∣ v ∧ p+1 ∣ v) ∨ (p ∣ v ∧ p+2 ∣ v) ∨
        (p+1 ∣ v ∧ p+2 ∣ v)) : p*(p+2) ≤ 2*v := by
    rcases h with h | h | h
    · have hbound := consecutive_divisors_product_le p v hv h.1 h.2
      nlinarith
    · exact two_apart_divisors_product_le p v hv h.1 h.2
    · have hbound := consecutive_divisors_product_le (p+1) v hv h.1
        (by simpa only [Nat.add_assoc] using h.2)
      nlinarith
  by_cases hbp : (p ∣ b ∧ p+1 ∣ b) ∨ (p ∣ b ∧ p+2 ∣ b) ∨
      (p+1 ∣ b ∧ p+2 ∣ b)
  · exact (hpair b hb hbp).trans (Nat.mul_le_mul_left 2 hbc)
  · apply hpair c hc
    tauto

theorem divisor_eq_below_twice (d b : ℕ) (_hd : 0 < d) (hb : 0 < b)
    (hsmall : b < 2*d) (hdiv : d ∣ b) : b = d := by
  obtain ⟨k, rfl⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra h
    have hk : k = 0 := by omega
    simp [hk] at hb
  have hk2 : k < 2 := by nlinarith
  have hk : k = 1 := by omega
  simp [hk]

theorem large_first_measure_bound (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b)
    (hbc : b ≤ c) (hlarge : smallBound p < b) :
    4/(p+2 : ℝ)+(p : ℝ)/b+(p : ℝ)/c < 1 := by
  have hd : 0 < p-2 := by omega
  have hprod : 2*p*(p+2) < b*(p-2) :=
    (Nat.div_lt_iff_lt_mul hd).mp hlarge
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcR : (0 : ℝ) < c := by exact_mod_cast (hb.trans_le hbc)
  have hq : (0 : ℝ) < p+2 := by positivity
  have hprodR : (2 : ℝ)*p*(p+2) < (b : ℝ)*((p : ℝ)-2) := by
    have hcast : (2 : ℝ)*p*(p+2) < (b : ℝ)*((p-2 : ℕ) : ℝ) := by
      exact_mod_cast hprod
    simpa only [Nat.cast_sub (show 2 ≤ p by omega), Nat.cast_ofNat] using hcast
  have hsmall : 4/(p+2 : ℝ)+2*(p : ℝ)/b < 1 := by
    have heq : 4/(p+2 : ℝ)+2*(p : ℝ)/b =
        (4*(b : ℝ)+2*(p : ℝ)*(p+2))/((p+2 : ℝ)*(b : ℝ)) := by
      field_simp [hbR.ne', hq.ne']
    rw [heq]
    apply (div_lt_iff₀ (mul_pos hq hbR)).mpr
    nlinarith
  have hterm : (p : ℝ)/c ≤ (p : ℝ)/b :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg p) hbR (by exact_mod_cast hbc)
  rw [mul_div_assoc] at hsmall
  linarith

theorem window_above_small_bound (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b)
    (hbc : b ≤ c) (hlarge : smallBound p < b) : TwoSpeedWindow p b c :=
  window_of_measure p b c hp hb (hb.trans_le hbc)
    (large_first_measure_bound p b c hp hb hbc hlarge)

end Loneliness.TwoInsertions
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsShift.lean =====
section
/-! Explicit perturbed reciprocal times finish the unbounded-speed argument
when the first speed is below twice the old runner count. -/

namespace Loneliness.TwoInsertions

theorem central_speed_window (p c : ℕ) (hp : 3 ≤ p) (hc : 0 < c)
    (hdiv : p+1 ∣ c) (hbound : p*(p+1) ≤ c) : TwoSpeedWindow p p c := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hr : (0 : ℝ) < p+1 := by positivity
  have hq : (0 : ℝ) < p+2 := by positivity
  have hboundR : (p : ℝ)*(p+1) ≤ c := by exact_mod_cast hbound
  have hhalf : 1/(p+2 : ℝ) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hbase : 1/(p+1 : ℝ) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hshift : (p : ℝ)/((p+2 : ℝ)*(c : ℝ)) ≤
      1/((p+1 : ℝ)*(p+2 : ℝ)) := by
    apply (div_le_div_iff₀ (mul_pos hq hcR) (mul_pos hr hq)).mpr
    have hm := mul_le_mul_of_nonneg_left hboundR hq.le
    nlinarith
  have hgap : 1/(p+1 : ℝ)-1/(p+2 : ℝ) =
      1/((p+1 : ℝ)*(p+2 : ℝ)) := by
    field_simp [hr.ne', hq.ne']; ring
  let t : ℝ := 1/(p+1 : ℝ)+1/((p+2 : ℝ)*(c : ℝ))
  have hbt : (p : ℝ)*t = 1-1/(p+1 : ℝ)+
      (p : ℝ)/((p+2 : ℝ)*(c : ℝ)) := by
    dsimp [t]
    field_simp [hr.ne', hq.ne', hcR.ne']; ring
  have hblo : 1/(p+2 : ℝ) ≤ (p : ℝ)*t := by
    have hn : (0 : ℝ) ≤ (p : ℝ)/((p+2 : ℝ)*(c : ℝ)) := by positivity
    linarith
  have hbhi : (p : ℝ)*t ≤ 1-1/(p+2 : ℝ) := by linarith
  obtain ⟨k, hk⟩ := hdiv
  have hkR : (c : ℝ) = (p+1 : ℝ)*(k : ℝ) := by exact_mod_cast hk
  have hck : (c : ℝ)/(p+1 : ℝ) = k := by
    apply (div_eq_iff hr.ne').mpr
    nlinarith
  have hct : (c : ℝ)*t = (k : ℝ)+1/(p+2 : ℝ) := by
    calc
      (c : ℝ)*t = (c : ℝ)/(p+1 : ℝ)+1/(p+2 : ℝ) := by
        dsimp [t]
        field_simp [hr.ne', hq.ne', hcR.ne']
      _ = _ := by rw [hck]
  refine ⟨t, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hrecip : 1/(p+2 : ℝ) ≤ 1/(p+1 : ℝ) :=
      one_div_le_one_div_of_le hr (by linarith)
    dsimp [t]
    have hn : (0 : ℝ) ≤ 1/((p+2 : ℝ)*(c : ℝ)) := by positivity
    linarith
  · apply (le_div_iff₀ hpR).mpr
    have hδ : (0 : ℝ) ≤ 1/(p+2 : ℝ) := by positivity
    nlinarith
  · apply distance_lower_of_cell (k := 0)
    · simpa using hblo
    · simpa using hbhi
  · apply distance_lower_of_cell (k := (k : ℤ))
    · norm_num only [Int.cast_natCast]
      linarith
    · norm_num only [Int.cast_natCast]
      linarith

theorem shifted_left_window (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b)
    (hc : 0 < c) (hdiv : p ∣ c) (hnot : ¬ p ∣ b) (hbound : p*b ≤ 2*c) :
    TwoSpeedWindow p b c := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hq : (0 : ℝ) < p+2 := by positivity
  have hboundR : (p : ℝ)*(b : ℝ) ≤ 2*(c : ℝ) := by exact_mod_cast hbound
  have hpc : p ≤ 2*c := by nlinarith
  have hpcR : (p : ℝ) ≤ 2*(c : ℝ) := by exact_mod_cast hpc
  have hgap : 1/(p : ℝ)-1/(p+2 : ℝ) = 2/((p : ℝ)*(p+2)) := by
    field_simp [hpR.ne', hq.ne']; ring
  have hstep : 1/((p+2 : ℝ)*(c : ℝ)) ≤ 2/((p : ℝ)*(p+2)) := by
    apply (div_le_div_iff₀ (mul_pos hq hcR) (mul_pos hpR hq)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hpcR hq.le]
  have hmove : (b : ℝ)/((p+2 : ℝ)*(c : ℝ)) ≤
      2/((p : ℝ)*(p+2)) := by
    apply (div_le_div_iff₀ (mul_pos hq hcR) (mul_pos hpR hq)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hboundR hq.le]
  let t : ℝ := 1/(p : ℝ)-1/((p+2 : ℝ)*(c : ℝ))
  have hdiff : (b : ℝ)/(p : ℝ)-(b : ℝ)*t =
      (b : ℝ)/((p+2 : ℝ)*(c : ℝ)) := by
    dsimp [t]
    ring
  have hdist : 1/(p : ℝ) ≤ distance ((b : ℝ)/(p : ℝ)) :=
    reciprocal_residue_lower b p (by omega) hnot
  have hclose := distance_le_add ((b : ℝ)/(p : ℝ)) ((b : ℝ)*t)
  rw [hdiff, abs_of_nonneg (by positivity)] at hclose
  obtain ⟨k, hk⟩ := hdiv
  have hkR : (c : ℝ) = (p : ℝ)*(k : ℝ) := by exact_mod_cast hk
  have hck : (c : ℝ)/(p : ℝ) = k := by
    apply (div_eq_iff hpR.ne').mpr
    nlinarith
  have hct : (c : ℝ)*t = (k : ℝ)-1/(p+2 : ℝ) := by
    calc
      (c : ℝ)*t = (c : ℝ)/(p : ℝ)-1/(p+2 : ℝ) := by
        dsimp [t]
        field_simp [hpR.ne', hq.ne', hcR.ne']
      _ = _ := by rw [hck]
  refine ⟨t, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp [t]
    linarith
  · dsimp [t]
    have hn : (0 : ℝ) ≤ 1/((p+2 : ℝ)*(c : ℝ)) := by positivity
    linarith
  · linarith
  · rw [hct]
    have heq : distance ((k : ℝ)-1/(p+2 : ℝ)) = distance (1/(p+2 : ℝ)) := by
      simpa only [Int.cast_natCast] using distance_int_sub (k : ℤ) (1/(p+2 : ℝ))
    rw [heq]
    apply distance_lower_of_cell (k := 0)
    · simp
    · have hhalf : 1/(p+2 : ℝ) ≤ 1/2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      norm_num only [Int.cast_zero, sub_zero]
      linarith

theorem noncentral_divisibility_bound (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b)
    (hbc : b ≤ c) (hsmall : b < 2*p) (hne : b ≠ p)
    (hfail : ¬ TwoSpeedWindow p b c) : ¬ p ∣ b ∧ p ∣ c ∧ p*b ≤ 2*c := by
  have hp0 : 0 < p := by omega
  have hc : 0 < c := hb.trans_le hbc
  have hnot : ¬ p ∣ b := fun hd => hne (divisor_eq_below_twice p b hp0 hb hsmall hd)
  have hdiv := failed_endpoints_divisibility p b c hp hfail
  have hpc : p ∣ c := (hdiv p le_rfl (by omega)).resolve_left hnot
  refine ⟨hnot, hpc, ?_⟩
  by_cases hnext : b = p+1
  · have hbound := failed_endpoints_large_second p b c hp hb hbc hfail
    subst b
    nlinarith
  · have hnotnext : ¬ p+1 ∣ b := by
      intro hd
      exact hnext (divisor_eq_below_twice (p+1) b (by omega) hb (by omega) hd)
    have hnextc : p+1 ∣ c := (hdiv (p+1) (by omega) (by omega)).resolve_left hnotnext
    have hbound := consecutive_divisors_product_le p c hc hpc hnextc
    nlinarith

theorem large_parameter_window (p b c : ℕ) (hp : 11 ≤ p) (hb : 0 < b)
    (hbc : b ≤ c) : TwoSpeedWindow p b c := by
  by_contra hfail
  have hp3 : 3 ≤ p := by omega
  have hc : 0 < c := hb.trans_le hbc
  have hpR : (11 : ℝ) ≤ p := by exact_mod_cast hp
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hq : (0 : ℝ) < p+2 := by positivity
  by_cases hbig : 2*p ≤ b
  · have hbp : (p : ℝ)/(b : ℝ) ≤ 1/2 := by
      apply (div_le_iff₀ hbR).mpr
      have hbigR : (2 : ℝ)*p ≤ b := by exact_mod_cast hbig
      linarith
    have hbound := failed_endpoints_large_second p b c hp3 hb hbc hfail
    have hcp : (p : ℝ)/(c : ℝ) ≤ 2/(p+2 : ℝ) := by
      apply (div_le_div_iff₀ hcR hq).mpr
      exact_mod_cast hbound
    have hstrict : 6/(p+2 : ℝ) < 1/2 := by
      apply (div_lt_iff₀ hq).mpr
      linarith
    apply hfail (window_of_measure p b c hp3 hb hc ?_)
    have heq : 4/(p+2 : ℝ)+2/(p+2 : ℝ) = 6/(p+2 : ℝ) := by ring
    linarith
  · have hsmall : b < 2*p := by omega
    by_cases hcentral : b = p
    · subst b
      have hdiv := failed_endpoints_divisibility p p c hp3 hfail
      have h₁ : p+1 ∣ c := (hdiv (p+1) (by omega) (by omega)).resolve_left (by
        intro hd
        have hle := Nat.le_of_dvd (show 0 < p by omega) hd
        omega)
      have h₂ : p+2 ∣ c := (hdiv (p+2) (by omega) le_rfl).resolve_left (by
        intro hd
        have hle := Nat.le_of_dvd (show 0 < p by omega) hd
        omega)
      have hbound := consecutive_divisors_product_le (p+1) c hc h₁
        (by simpa only [Nat.add_assoc] using h₂)
      exact hfail (central_speed_window p c hp3 hc h₁ (by nlinarith))
    · obtain ⟨hnot, hpc, hbound⟩ :=
        noncentral_divisibility_bound p b c hp3 hb hbc hsmall hcentral hfail
      exact hfail (shifted_left_window p b c hp3 hb hc hpc hnot hbound)

end Loneliness.TwoInsertions
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsSmall3.lean =====
section
namespace Loneliness.TwoInsertions.Small3

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def rows : List BaseRow := [
  ⟨⟨(1/5), (1/3), 0, 3⟩, [⟨(1/5), 0, 0⟩, ⟨(1/5), 0, 0⟩]⟩,
  ⟨⟨(1/5), (1/3), 0, 3⟩, [⟨(1/5), 0, 0⟩]⟩,
  ⟨⟨(1/5), (4/15), 0, 6⟩, [⟨(1/5), 0, 0⟩, ⟨(1/5), 0, 0⟩, ⟨(6/25), 0, 1⟩]⟩,
  ⟨⟨(3/10), (1/3), 1, 12⟩, [⟨(1/5), 0, 0⟩, ⟨(3/10), 1, 1⟩, ⟨(1/5), 0, 1⟩, ⟨(1/5), 0, 1⟩, ⟨(1/5), 0, 1⟩, ⟨(1/5), 0, 1⟩, ⟨(8/25), 1, 3⟩, ⟨(1/5), 0, 2⟩]⟩,
  ⟨⟨(6/25), (1/3), 1, 5⟩, []⟩,
  ⟨⟨(1/5), (3/10), 1, 4⟩, []⟩,
  ⟨⟨(1/5), (9/35), 1, 7⟩, []⟩,
  ⟨⟨(11/40), (1/3), 2, 7⟩, []⟩,
  ⟨⟨(11/45), (14/45), 2, 6⟩, []⟩,
  ⟨⟨(11/50), (7/25), 2, 7⟩, []⟩,
  ⟨⟨(1/5), (14/55), 2, 8⟩, []⟩,
  ⟨⟨(4/15), (19/60), 3, 8⟩, []⟩,
  ⟨⟨(16/65), (19/65), 3, 9⟩, []⟩,
  ⟨⟨(8/35), (19/70), 3, 10⟩, []⟩,
  ⟨⟨(16/75), (19/75), 3, 10⟩, []⟩,
  ⟨⟨(1/5), (19/80), 3, 11⟩, []⟩,
  ⟨⟨(21/85), (24/85), 4, 12⟩, []⟩,
  ⟨⟨(7/30), (4/15), 4, 12⟩, []⟩,
  ⟨⟨(21/95), (24/95), 4, 13⟩, []⟩,
  ⟨⟨(21/100), (6/25), 4, 14⟩, []⟩,
  ⟨⟨(1/5), (8/35), 4, 14⟩, []⟩,
  ⟨⟨(13/55), (29/110), 5, 15⟩, []⟩,
  ⟨⟨(26/115), (29/115), 5, 16⟩, []⟩,
  ⟨⟨(13/60), (29/120), 5, 16⟩, []⟩,
  ⟨⟨(26/125), (29/125), 5, 17⟩, []⟩,
  ⟨⟨(1/5), (29/130), 5, 18⟩, []⟩,
  ⟨⟨(31/135), (34/135), 6, 18⟩, []⟩,
  ⟨⟨(31/140), (17/70), 6, 19⟩, []⟩,
  ⟨⟨(31/145), (34/145), 6, 20⟩, []⟩,
  ⟨⟨(31/150), (17/75), 6, 20⟩, []⟩]

theorem size_checked : rows.length = smallBound 3 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 3 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 3) (hbc : b ≤ c) : TwoSpeedWindow 3 b c :=
  checked_rows_sound 3 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small3
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsSmall4.lean =====
section
namespace Loneliness.TwoInsertions.Small4

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def rows : List BaseRow := [
  ⟨⟨(1/6), (1/4), 0, 4⟩, [⟨(1/6), 0, 0⟩, ⟨(1/6), 0, 0⟩, ⟨(1/6), 0, 0⟩]⟩,
  ⟨⟨(1/6), (1/4), 0, 4⟩, [⟨(1/6), 0, 0⟩, ⟨(1/6), 0, 0⟩]⟩,
  ⟨⟨(1/6), (1/4), 0, 4⟩, [⟨(1/6), 0, 0⟩]⟩,
  ⟨⟨(1/6), (5/24), 0, 8⟩, [⟨(1/6), 0, 0⟩, ⟨(1/6), 0, 0⟩, ⟨(7/36), 0, 1⟩, ⟨(1/6), 0, 1⟩]⟩,
  ⟨⟨(7/30), (1/4), 1, 20⟩, [⟨(1/6), 0, 0⟩, ⟨(7/30), 1, 1⟩, ⟨(1/6), 0, 1⟩, ⟨(1/6), 0, 1⟩, ⟨(1/6), 0, 1⟩, ⟨(1/6), 0, 1⟩, ⟨(1/6), 0, 1⟩, ⟨(7/30), 1, 2⟩, ⟨(1/6), 0, 2⟩, ⟨(1/6), 0, 2⟩, ⟨(1/6), 0, 2⟩, ⟨(1/6), 0, 2⟩, ⟨(1/6), 0, 2⟩, ⟨(7/30), 1, 4⟩, ⟨(1/6), 0, 3⟩]⟩,
  ⟨⟨(7/36), (1/4), 1, 6⟩, []⟩,
  ⟨⟨(1/6), (1/4), 1, 4⟩, []⟩,
  ⟨⟨(1/6), (11/48), 1, 6⟩, []⟩,
  ⟨⟨(1/6), (11/54), 1, 9⟩, []⟩,
  ⟨⟨(13/60), (1/4), 2, 10⟩, []⟩,
  ⟨⟨(13/66), (1/4), 2, 7⟩, []⟩,
  ⟨⟨(13/72), (17/72), 2, 6⟩, []⟩,
  ⟨⟨(1/6), (17/78), 2, 7⟩, []⟩,
  ⟨⟨(1/6), (17/84), 2, 10⟩, []⟩,
  ⟨⟨(19/90), (1/4), 3, 9⟩, []⟩,
  ⟨⟨(19/96), (23/96), 3, 8⟩, []⟩,
  ⟨⟨(19/102), (23/102), 3, 9⟩, []⟩,
  ⟨⟨(19/108), (23/108), 3, 9⟩, []⟩,
  ⟨⟨(1/6), (23/114), 3, 10⟩, []⟩,
  ⟨⟨(5/24), (29/120), 4, 10⟩, []⟩,
  ⟨⟨(25/126), (29/126), 4, 11⟩, []⟩,
  ⟨⟨(25/132), (29/132), 4, 11⟩, []⟩,
  ⟨⟨(25/138), (29/138), 4, 12⟩, []⟩,
  ⟨⟨(25/144), (29/144), 4, 12⟩, []⟩]

theorem size_checked : rows.length = smallBound 4 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 4 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 4) (hbc : b ≤ c) : TwoSpeedWindow 4 b c :=
  checked_rows_sound 4 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small4
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsSmall5.lean =====
section
namespace Loneliness.TwoInsertions.Small5

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def rows : List BaseRow := [
  ⟨⟨(1/7), (1/5), 0, 5⟩, [⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩]⟩,
  ⟨⟨(1/7), (1/5), 0, 5⟩, [⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩]⟩,
  ⟨⟨(1/7), (1/5), 0, 5⟩, [⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩]⟩,
  ⟨⟨(1/7), (1/5), 0, 5⟩, [⟨(1/7), 0, 0⟩]⟩,
  ⟨⟨(1/7), (6/35), 0, 10⟩, [⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩, ⟨(8/49), 0, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(1/7), 0, 1⟩]⟩,
  ⟨⟨(4/21), (1/5), 1, 30⟩, [⟨(1/7), 0, 0⟩, ⟨(4/21), 1, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(4/21), 1, 2⟩, ⟨(1/7), 0, 2⟩, ⟨(1/7), 0, 2⟩, ⟨(1/7), 0, 2⟩, ⟨(1/7), 0, 2⟩, ⟨(1/7), 0, 2⟩, ⟨(1/7), 0, 2⟩, ⟨(29/147), 1, 4⟩, ⟨(1/7), 0, 3⟩, ⟨(1/7), 0, 3⟩, ⟨(1/7), 0, 3⟩, ⟨(1/7), 0, 3⟩, ⟨(1/7), 0, 3⟩, ⟨(1/7), 0, 3⟩, ⟨(4/21), 1, 5⟩, ⟨(1/7), 0, 4⟩]⟩,
  ⟨⟨(8/49), (1/5), 1, 8⟩, [⟨(8/49), 1, 1⟩]⟩,
  ⟨⟨(1/7), (1/5), 1, 5⟩, []⟩,
  ⟨⟨(1/7), (1/5), 1, 5⟩, []⟩,
  ⟨⟨(1/7), (13/70), 1, 7⟩, []⟩,
  ⟨⟨(1/7), (13/77), 1, 11⟩, []⟩,
  ⟨⟨(5/28), (1/5), 2, 14⟩, [⟨(1/7), 1, 1⟩, ⟨(1/7), 1, 1⟩]⟩,
  ⟨⟨(15/91), (1/5), 2, 9⟩, []⟩,
  ⟨⟨(15/98), (1/5), 2, 7⟩, []⟩,
  ⟨⟨(1/7), (4/21), 2, 6⟩, []⟩,
  ⟨⟨(1/7), (5/28), 2, 8⟩, []⟩,
  ⟨⟨(1/7), (20/119), 2, 12⟩, []⟩,
  ⟨⟨(11/63), (1/5), 3, 12⟩, []⟩,
  ⟨⟨(22/133), (1/5), 3, 9⟩, []⟩,
  ⟨⟨(11/70), (27/140), 3, 8⟩, []⟩,
  ⟨⟨(22/147), (9/49), 3, 9⟩, []⟩,
  ⟨⟨(1/7), (27/154), 3, 9⟩, []⟩,
  ⟨⟨(1/7), (27/161), 3, 12⟩, []⟩]

theorem size_checked : rows.length = smallBound 5 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 5 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 5) (hbc : b ≤ c) : TwoSpeedWindow 5 b c :=
  checked_rows_sound 5 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small5
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsSmall6.lean =====
section
namespace Loneliness.TwoInsertions.Small6

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def rows : List BaseRow := [
  ⟨⟨(1/8), (1/6), 0, 6⟩, [⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩]⟩,
  ⟨⟨(1/8), (1/6), 0, 6⟩, [⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩]⟩,
  ⟨⟨(1/8), (1/6), 0, 6⟩, [⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩]⟩,
  ⟨⟨(1/8), (1/6), 0, 6⟩, [⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩]⟩,
  ⟨⟨(1/8), (1/6), 0, 6⟩, [⟨(1/8), 0, 0⟩]⟩,
  ⟨⟨(1/8), (7/48), 0, 12⟩, [⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(9/64), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩]⟩,
  ⟨⟨(9/56), (1/6), 1, 42⟩, [⟨(1/8), 0, 0⟩, ⟨(9/56), 1, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(9/56), 1, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(9/56), 1, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(9/56), 1, 5⟩, ⟨(1/8), 0, 4⟩, ⟨(1/8), 0, 4⟩, ⟨(1/8), 0, 4⟩, ⟨(1/8), 0, 4⟩, ⟨(1/8), 0, 4⟩, ⟨(1/8), 0, 4⟩, ⟨(1/8), 0, 4⟩, ⟨(9/56), 1, 6⟩, ⟨(1/8), 0, 5⟩]⟩,
  ⟨⟨(9/64), (1/6), 1, 10⟩, [⟨(9/64), 1, 1⟩, ⟨(9/64), 1, 1⟩]⟩,
  ⟨⟨(1/8), (1/6), 1, 6⟩, []⟩,
  ⟨⟨(1/8), (1/6), 1, 6⟩, []⟩,
  ⟨⟨(1/8), (1/6), 1, 6⟩, []⟩,
  ⟨⟨(1/8), (5/32), 1, 8⟩, []⟩,
  ⟨⟨(1/8), (15/104), 1, 13⟩, []⟩,
  ⟨⟨(17/112), (1/6), 2, 17⟩, [⟨(1/8), 1, 1⟩, ⟨(1/8), 1, 1⟩, ⟨(17/128), 1, 2⟩]⟩,
  ⟨⟨(17/120), (1/6), 2, 10⟩, []⟩,
  ⟨⟨(17/128), (1/6), 2, 8⟩, []⟩,
  ⟨⟨(1/8), (1/6), 2, 6⟩, []⟩,
  ⟨⟨(1/8), (23/144), 2, 8⟩, []⟩,
  ⟨⟨(1/8), (23/152), 2, 10⟩, []⟩,
  ⟨⟨(1/8), (23/160), 2, 14⟩, []⟩,
  ⟨⟨(25/168), (1/6), 3, 14⟩, []⟩,
  ⟨⟨(25/176), (1/6), 3, 11⟩, []⟩,
  ⟨⟨(25/184), (1/6), 3, 9⟩, []⟩,
  ⟨⟨(25/192), (31/192), 3, 8⟩, []⟩]

theorem size_checked : rows.length = smallBound 6 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 6 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 6) (hbc : b ≤ c) : TwoSpeedWindow 6 b c :=
  checked_rows_sound 6 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small6
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsSmall7.lean =====
section
namespace Loneliness.TwoInsertions.Small7

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def rows : List BaseRow := [
  ⟨⟨(1/9), (1/7), 0, 7⟩, [⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩]⟩,
  ⟨⟨(1/9), (1/7), 0, 7⟩, [⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩]⟩,
  ⟨⟨(1/9), (1/7), 0, 7⟩, [⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩]⟩,
  ⟨⟨(1/9), (1/7), 0, 7⟩, [⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩]⟩,
  ⟨⟨(1/9), (1/7), 0, 7⟩, [⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩]⟩,
  ⟨⟨(1/9), (1/7), 0, 7⟩, [⟨(1/9), 0, 0⟩]⟩,
  ⟨⟨(1/9), (8/63), 0, 14⟩, [⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(10/81), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩]⟩,
  ⟨⟨(5/36), (1/7), 1, 56⟩, [⟨(1/9), 0, 0⟩, ⟨(5/36), 1, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(5/36), 1, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(5/36), 1, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(23/162), 1, 5⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(5/36), 1, 6⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(5/36), 1, 7⟩, ⟨(1/9), 0, 6⟩]⟩,
  ⟨⟨(10/81), (1/7), 1, 12⟩, [⟨(10/81), 1, 1⟩, ⟨(10/81), 1, 1⟩, ⟨(10/81), 1, 1⟩]⟩,
  ⟨⟨(1/9), (1/7), 1, 7⟩, []⟩,
  ⟨⟨(1/9), (1/7), 1, 7⟩, []⟩,
  ⟨⟨(1/9), (1/7), 1, 7⟩, []⟩,
  ⟨⟨(1/9), (1/7), 1, 7⟩, []⟩,
  ⟨⟨(1/9), (17/126), 1, 10⟩, []⟩,
  ⟨⟨(1/9), (17/135), 1, 15⟩, []⟩,
  ⟨⟨(19/144), (1/7), 2, 21⟩, [⟨(1/9), 1, 1⟩, ⟨(1/9), 1, 1⟩, ⟨(19/162), 1, 2⟩, ⟨(1/9), 1, 2⟩, ⟨(1/9), 1, 2⟩]⟩,
  ⟨⟨(19/153), (1/7), 2, 12⟩, []⟩,
  ⟨⟨(19/162), (1/7), 2, 9⟩, []⟩,
  ⟨⟨(1/9), (1/7), 2, 7⟩, []⟩,
  ⟨⟨(1/9), (1/7), 2, 7⟩, []⟩,
  ⟨⟨(1/9), (26/189), 2, 9⟩, []⟩,
  ⟨⟨(1/9), (13/99), 2, 11⟩, []⟩,
  ⟨⟨(1/9), (26/207), 2, 16⟩, []⟩,
  ⟨⟨(7/54), (1/7), 3, 17⟩, []⟩,
  ⟨⟨(28/225), (1/7), 3, 13⟩, []⟩]

theorem size_checked : rows.length = smallBound 7 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 7 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 7) (hbc : b ≤ c) : TwoSpeedWindow 7 b c :=
  checked_rows_sound 7 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small7
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsSmall8.lean =====
section
namespace Loneliness.TwoInsertions.Small8

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def rows : List BaseRow := [
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (9/80), 0, 16⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(11/100), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩]⟩,
  ⟨⟨(11/90), (1/8), 1, 72⟩, [⟨(1/10), 0, 0⟩, ⟨(11/90), 1, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(11/90), 1, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(11/90), 1, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(11/90), 1, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(11/90), 1, 6⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(11/90), 1, 7⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(11/90), 1, 8⟩, ⟨(1/10), 0, 7⟩]⟩,
  ⟨⟨(11/100), (1/8), 1, 14⟩, [⟨(11/100), 1, 1⟩, ⟨(11/100), 1, 1⟩, ⟨(11/100), 1, 1⟩, ⟨(11/100), 1, 1⟩]⟩,
  ⟨⟨(1/10), (1/8), 1, 8⟩, []⟩,
  ⟨⟨(1/10), (1/8), 1, 8⟩, []⟩,
  ⟨⟨(1/10), (1/8), 1, 8⟩, []⟩,
  ⟨⟨(1/10), (1/8), 1, 8⟩, []⟩,
  ⟨⟨(1/10), (1/8), 1, 8⟩, []⟩,
  ⟨⟨(1/10), (19/160), 1, 11⟩, []⟩,
  ⟨⟨(1/10), (19/170), 1, 17⟩, []⟩,
  ⟨⟨(7/60), (1/8), 2, 24⟩, [⟨(1/10), 1, 1⟩, ⟨(1/10), 1, 1⟩, ⟨(21/200), 1, 2⟩, ⟨(1/10), 1, 2⟩, ⟨(1/10), 1, 2⟩, ⟨(1/10), 1, 2⟩]⟩,
  ⟨⟨(21/190), (1/8), 2, 14⟩, []⟩,
  ⟨⟨(21/200), (1/8), 2, 10⟩, []⟩,
  ⟨⟨(1/10), (1/8), 2, 8⟩, []⟩,
  ⟨⟨(1/10), (1/8), 2, 8⟩, []⟩,
  ⟨⟨(1/10), (1/8), 2, 8⟩, []⟩,
  ⟨⟨(1/10), (29/240), 2, 10⟩, []⟩,
  ⟨⟨(1/10), (29/250), 2, 13⟩, []⟩,
  ⟨⟨(1/10), (29/260), 2, 18⟩, []⟩]

theorem size_checked : rows.length = smallBound 8 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 8 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 8) (hbc : b ≤ c) : TwoSpeedWindow 8 b c :=
  checked_rows_sound 8 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small8
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsSmall9.lean =====
section
namespace Loneliness.TwoInsertions.Small9

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def rows : List BaseRow := [
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (10/99), 0, 18⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(12/121), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩]⟩,
  ⟨⟨(6/55), (1/9), 1, 90⟩, [⟨(1/11), 0, 0⟩, ⟨(6/55), 1, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(6/55), 1, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(6/55), 1, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(6/55), 1, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(67/605), 1, 6⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(6/55), 1, 7⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(6/55), 1, 8⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(6/55), 1, 9⟩, ⟨(1/11), 0, 8⟩]⟩,
  ⟨⟨(12/121), (1/9), 1, 16⟩, [⟨(12/121), 1, 1⟩, ⟨(12/121), 1, 1⟩, ⟨(12/121), 1, 1⟩, ⟨(12/121), 1, 1⟩, ⟨(12/121), 1, 1⟩]⟩,
  ⟨⟨(1/11), (1/9), 1, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 1, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 1, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 1, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 1, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 1, 9⟩, []⟩,
  ⟨⟨(1/11), (7/66), 1, 12⟩, []⟩,
  ⟨⟨(1/11), (21/209), 1, 19⟩, []⟩,
  ⟨⟨(23/220), (1/9), 2, 28⟩, [⟨(1/11), 1, 1⟩, ⟨(1/11), 1, 1⟩, ⟨(23/242), 1, 2⟩, ⟨(1/11), 1, 2⟩, ⟨(1/11), 1, 2⟩, ⟨(1/11), 1, 2⟩, ⟨(1/11), 1, 2⟩, ⟨(1/11), 1, 2⟩]⟩,
  ⟨⟨(23/231), (1/9), 2, 16⟩, []⟩,
  ⟨⟨(23/242), (1/9), 2, 12⟩, []⟩,
  ⟨⟨(1/11), (1/9), 2, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 2, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 2, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 2, 9⟩, []⟩,
  ⟨⟨(1/11), (32/297), 2, 11⟩, []⟩,
  ⟨⟨(1/11), (8/77), 2, 14⟩, []⟩]

theorem size_checked : rows.length = smallBound 9 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 9 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 9) (hbc : b ≤ c) : TwoSpeedWindow 9 b c :=
  checked_rows_sound 9 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small9
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsSmall10.lean =====
section
namespace Loneliness.TwoInsertions.Small10

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def rows : List BaseRow := [
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (11/120), 0, 20⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(13/144), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩]⟩,
  ⟨⟨(13/132), (1/10), 1, 110⟩, [⟨(1/12), 0, 0⟩, ⟨(13/132), 1, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(13/132), 1, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(13/132), 1, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(13/132), 1, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(13/132), 1, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(13/132), 1, 7⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(13/132), 1, 8⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(13/132), 1, 9⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(13/132), 1, 10⟩, ⟨(1/12), 0, 9⟩]⟩,
  ⟨⟨(13/144), (1/10), 1, 18⟩, [⟨(13/144), 1, 1⟩, ⟨(13/144), 1, 1⟩, ⟨(13/144), 1, 1⟩, ⟨(13/144), 1, 1⟩, ⟨(13/144), 1, 1⟩, ⟨(13/144), 1, 1⟩]⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (23/240), 1, 14⟩, []⟩,
  ⟨⟨(1/12), (23/252), 1, 21⟩, []⟩,
  ⟨⟨(25/264), (1/10), 2, 32⟩, [⟨(1/12), 1, 1⟩, ⟨(1/12), 1, 1⟩, ⟨(25/288), 1, 2⟩, ⟨(1/12), 1, 2⟩, ⟨(1/12), 1, 2⟩, ⟨(1/12), 1, 2⟩, ⟨(1/12), 1, 2⟩, ⟨(1/12), 1, 2⟩, ⟨(1/12), 1, 2⟩, ⟨(1/12), 1, 2⟩]⟩,
  ⟨⟨(25/276), (1/10), 2, 18⟩, []⟩,
  ⟨⟨(25/288), (1/10), 2, 13⟩, []⟩,
  ⟨⟨(1/12), (1/10), 2, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 2, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 2, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 2, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 2, 10⟩, []⟩,
  ⟨⟨(1/12), (7/72), 2, 12⟩, []⟩]

theorem size_checked : rows.length = smallBound 10 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 10 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 10) (hbc : b ≤ c) : TwoSpeedWindow 10 b c :=
  checked_rows_sound 10 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small10
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsSmall.lean =====
section
namespace Loneliness.TwoInsertions

theorem small_bounded_window (p b c : ℕ) (hp : 3 ≤ p) (hp' : p ≤ 10)
    (hb : 1 ≤ b) (hbound : b ≤ smallBound p) (hbc : b ≤ c) :
    TwoSpeedWindow p b c := by
  interval_cases p
  · exact Small3.bounded_first b c hb hbound hbc
  · exact Small4.bounded_first b c hb hbound hbc
  · exact Small5.bounded_first b c hb hbound hbc
  · exact Small6.bounded_first b c hb hbound hbc
  · exact Small7.bounded_first b c hb hbound hbc
  · exact Small8.bounded_first b c hb hbound hbc
  · exact Small9.bounded_first b c hb hbound hbc
  · exact Small10.bounded_first b c hb hbound hbc

end Loneliness.TwoInsertions
end

-- ===== from lean/Conjectures/LonelinessTwoInsertions.lean =====
section
/-! The full two-speed interval theorem. Both added positive integer speeds
are unrestricted, and the time is a real number in the prescribed interval. -/

namespace Loneliness.TwoInsertions

theorem two_speed_window_sorted (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b)
    (hbc : b ≤ c) : TwoSpeedWindow p b c := by
  by_cases hsmallp : p ≤ 10
  · by_cases hsmallb : b ≤ smallBound p
    · exact small_bounded_window p b c hp hsmallp hb hsmallb hbc
    · exact window_above_small_bound p b c hp hb hbc (by omega)
  · exact large_parameter_window p b c (by omega) hb hbc

theorem two_speed_window (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c) :
    ∃ t ∈ Set.Icc (1/(p+2 : ℝ)) (1/(p : ℝ)),
      1/(p+2 : ℝ) ≤ distance ((b : ℝ)*t) ∧
      1/(p+2 : ℝ) ≤ distance ((c : ℝ)*t) := by
  rcases le_total b c with hbc | hcb
  · exact two_speed_window_sorted p b c hp hb hbc
  · exact twoSpeedWindow_symm (two_speed_window_sorted p c b hp hc hcb)

theorem insertion_for_interval_base (p b c : ℕ) (ds : List ℕ)
    (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c)
    (hbase : ∀ d ∈ ds, ∀ t ∈ window p, 1/(p+2 : ℝ) ≤ distance ((d : ℝ)*t)) :
    ∃ t ∈ window p, 1/(p+2 : ℝ) ≤ clearance (b::c::ds) t := by
  obtain ⟨t, ht, hbt, hct⟩ := two_speed_window p b c hp hb hc
  refine ⟨t, ht, le_clearance ?_ ?_⟩
  · apply one_div_le_one_div_of_le (by norm_num)
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hbt
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hct
    · exact hbase d hd t ht

theorem insertion_value_lower (p b c : ℕ) (ds : List ℕ)
    (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c)
    (hbase : ∀ d ∈ ds, ∀ t ∈ window p, 1/(p+2 : ℝ) ≤ distance ((d : ℝ)*t)) :
    1/(p+2 : ℝ) ≤ value (b::c::ds) := by
  obtain ⟨t, _, ht⟩ := insertion_for_interval_base p b c ds hp hb hc hbase
  exact ht.trans (CriticalFamilies.le_value_any _ t)

end Loneliness.TwoInsertions
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsAccelerationArithmetic.lean =====
section
/-! The unbounded arithmetic behind the Goddyn--Wong acceleration criterion.
The criterion excludes every integer coprime to r from [s,m*s). -/

namespace Loneliness.TwoInsertions

def AccelerationGap (r s m : ℕ) : Prop :=
  ∀ k : ℕ, s ≤ k → k < m*s → 1 < Nat.gcd r k

theorem AccelerationGap.excludes {r s m : ℕ} (h : AccelerationGap r s m)
    {k : ℕ} (hk : Nat.Coprime r k) (hs : s ≤ k) : m*s ≤ k := by
  by_contra hn
  have hg := h k hs (by omega)
  rw [hk.gcd_eq_one] at hg
  omega

theorem exists_coprime_in_block (r s : ℕ) (hr : 0 < r) :
    ∃ k : ℕ, s ≤ k ∧ k < s+r ∧ Nat.Coprime r k := by
  let k := r*(s/r+1)-1
  have hrem : s%r < r := Nat.mod_lt s hr
  have hdecomp := Nat.mod_add_div s r
  have hmul : r*(s/r+1) = r*(s/r)+r := by ring
  have hpos : 1 ≤ r*(s/r+1) := by nlinarith
  refine ⟨k, ?_, ?_, ?_⟩
  · dsimp [k]
    omega
  · dsimp [k]
    omega
  · change Nat.gcd r (r*(s/r+1)-1) = 1
    rw [Nat.gcd_mul_left_sub_right hpos]
    simp

theorem AccelerationGap.sandwich {r s m : ℕ} (h : AccelerationGap r s m)
    (hr : 0 < r) (hs : 0 < s) (hm : 2 ≤ m) :
    2 ≤ s ∧ s < r ∧ m*s < r := by
  have hs2 : 2 ≤ s := by
    by_contra hn
    have he : s = 1 := by omega
    have hg := h 1 (by omega) (by nlinarith)
    simp at hg
  have hsr : s < r := by
    by_contra hn
    obtain ⟨k, hklo, hkhi, hkcop⟩ := exists_coprime_in_block r s hr
    have hex := h.excludes hkcop hklo
    have hmul := Nat.mul_le_mul_right s hm
    nlinarith
  have hcop : Nat.Coprime r (r-1) := by
    exact (Nat.coprime_self_sub_right (show 1 ≤ r by omega)).mpr (by simp)
  have hlast := h.excludes hcop (by omega)
  exact ⟨hs2, hsr, by omega⟩

theorem exists_coprime_near_half (r : ℕ) (hr : 4 ≤ r) :
    ∃ k : ℕ, 2*k ≤ r ∧ r ≤ 2*k+4 ∧ Nat.Coprime r k := by
  by_cases hodd : r%2 = 1
  · let k := r/2
    have he : r = 2*k+1 := by dsimp [k]; omega
    refine ⟨k, by omega, by omega, ?_⟩
    rw [he]
    exact (Nat.coprime_mul_right_add_left 1 k 2).mpr (by simp)
  · let n := r/4
    by_cases hfour : r%4 = 0
    · have he : r = 4*n := by dsimp [n]; omega
      have hn : 1 ≤ n := by omega
      let k := 2*n-1
      have hk : k+1 = 2*n := by dsimp [k]; omega
      have hcop2 : Nat.Coprime 2 k := by
        change Nat.gcd 2 (2*n-1) = 1
        rw [Nat.gcd_mul_left_sub_right (show 1 ≤ 2*n by omega)]
        norm_num
      have hrk : r = 2+2*k := by omega
      refine ⟨k, by omega, by omega, ?_⟩
      rw [hrk]
      exact (Nat.coprime_add_mul_right_left 2 k 2).mpr hcop2
    · have he : r = 4*n+2 := by dsimp [n]; omega
      have hn : 1 ≤ n := by omega
      let k := 2*n-1
      have hk : k+1 = 2*n := by dsimp [k]; omega
      have hcop2 : Nat.Coprime 2 k := by
        change Nat.gcd 2 (2*n-1) = 1
        rw [Nat.gcd_mul_left_sub_right (show 1 ≤ 2*n by omega)]
        norm_num
      have hcop4 : Nat.Coprime 4 k := by
        simpa using hcop2.pow_left 2
      have hrk : r = 4+2*k := by omega
      refine ⟨k, by omega, by omega, ?_⟩
      rw [hrk]
      exact (Nat.coprime_add_mul_right_left 4 k 2).mpr hcop4

theorem AccelerationGap.twice_mul_le {r s m : ℕ} (h : AccelerationGap r s m)
    (hr : 0 < r) (hs : 0 < s) (hm : 3 ≤ m) : 2*(m*s) ≤ r := by
  obtain ⟨hs2, _, hms⟩ := h.sandwich hr hs (by omega)
  have hfour : 2*s+4 ≤ r := by
    by_cases hs3 : 3 ≤ s
    · have hmul := Nat.mul_le_mul_right s hm
      nlinarith
    · have hsEq : s = 2 := by omega
      subst s
      by_cases hm4 : 4 ≤ m
      · nlinarith
      · have hmEq : m = 3 := by omega
        subst m
        by_contra hn
        have hrEq : r = 7 := by omega
        subst r
        have hbad := h 2 (by decide) (by decide)
        norm_num at hbad
  obtain ⟨k, hkhi, hklo, hcop⟩ := exists_coprime_near_half r (by omega)
  have hsk : s ≤ k := by omega
  have hmk := h.excludes hcop hsk
  omega

theorem AccelerationGap.accelerated_cell {r s m : ℕ} (h : AccelerationGap r s m)
    (hr : 0 < r) (hs : 0 < s) (hm : 2 ≤ m) :
    (m-1)*(r+s+2) < m*r := by
  obtain ⟨hs2, _, hms⟩ := h.sandwich hr hs hm
  have hm1 : 1 ≤ m := by omega
  have hsub : m-1+1 = m := by omega
  have hgap : m*s+2*(m-1) < r+s := by
    by_cases hm2 : m = 2
    · subst m
      norm_num only [Nat.reduceSub, Nat.reduceMul]
      nlinarith
    · have hhalf := h.twice_mul_le hr hs (by omega)
      have hmul := Nat.mul_le_mul_left m hs2
      nlinarith
  have hidentity : (m-1)*(r+s+2)+(r+s+2) = m*(r+s+2) := by
    calc
      (m-1)*(r+s+2)+(r+s+2) = (m-1+1)*(r+s+2) := by ring
      _ = m*(r+s+2) := by rw [hsub]
  nlinarith

theorem acceleration_cell_bounds (p r m : ℕ) (hr : 0 < r) (hrp : r < p)
    (hm : 0 < m) (hgap : AccelerationGap r (p-r) m) :
    (m-1)*(p+2) < m*r ∧ m*r < m*p := by
  constructor
  · by_cases hm1 : m = 1
    · subst m
      simpa using hr
    · have hp : p = r+(p-r) := by omega
      have h := hgap.accelerated_cell hr (by omega) (by omega)
      simpa only [← hp] using h
  · exact Nat.mul_lt_mul_of_pos_left hrp hm

end Loneliness.TwoInsertions
end

-- ===== from lean/Conjectures/LonelinessCriticalSecond.lean =====
section
/-! Exact values for the second critical four-speed family with a fifth speed
divisible by five. The uniform proof uses seven intervals on a half-period. -/

namespace Loneliness

theorem second_family_upper_half (s : ℕ) (hs : 2 ≤ s) (r : ℝ)
    (hr : (5 * (s : ℝ) + 1) * r = s)
    (hlo : 2 / 11 ≤ r) (_hhi : r ≤ 1 / 5)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    clearance [1, 3, 4, 7, 5 * s] t ≤ r := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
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
  by_cases h₅ : t ≤ (3 - r) / 7
  · have htl := mul_le_mul_of_nonneg_left (le_of_not_ge h₄) hsn
    have htu := mul_le_mul_of_nonneg_left h₅ hsn
    apply clearance_le_if_near (d := 5 * s) (by simp) (k := 2 * (s : ℤ))
    · push_cast; nlinarith
    · push_cast; nlinarith
  by_cases h₆ : t ≤ (3 + r) / 7
  · apply clearance_le_if_near (d := 7) (by simp) (k := 3) <;>
      norm_num <;> linarith
  · apply clearance_le_if_near (d := 4) (by simp) (k := 2) <;>
      norm_num <;> linarith

theorem second_family_value (s : ℕ) (hs : 2 ≤ s) :
    value [1, 3, 4, 7, 5 * s] = (s : ℝ) / (5 * (s : ℝ) + 1) := by
  let r : ℝ := (s : ℝ) / (5 * (s : ℝ) + 1)
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hd : 0 < 5 * (s : ℝ) + 1 := by positivity
  have hr : (5 * (s : ℝ) + 1) * r = s := by dsimp [r]; field_simp
  have hlo : 2 / 11 ≤ r := by dsimp [r]; apply (le_div_iff₀ hd).mpr; linarith
  have hhi : r ≤ 1 / 5 := by dsimp [r]; apply (div_le_iff₀ hd).mpr; linarith
  have hrn : 0 ≤ r := by linarith
  have ht : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hrn, by linarith⟩
  have hlower : r ≤ clearance [1, 3, 4, 7, 5 * s] r := by
    apply le_clearance (by linarith)
    intro d hdmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
    rcases hdmem with rfl | rfl | rfl | rfl | rfl
    · apply distance_lower_of_cell (k := 0)
      · norm_num
      · norm_num; linarith
    · apply distance_lower_of_cell (k := 0) <;> norm_num <;> linarith
    · apply distance_lower_of_cell (k := 0) <;> norm_num <;> linarith
    · apply distance_lower_of_cell (k := 1) <;> norm_num <;> linarith
    · apply distance_lower_of_cell (k := (s : ℤ) - 1) <;> push_cast <;> nlinarith
  apply le_antisymm
  · apply value_le
    intro t ht
    by_cases hth : t ≤ 1 / 2
    · exact second_family_upper_half s hs r hr hlo hhi ht.1 hth
    · rw [← clearance_reflection _ t]
      apply second_family_upper_half s hs r hr hlo hhi <;> linarith [ht.2]
  · exact hlower.trans (le_value ht)

def second_family_one_cover : List Segment := [
  ⟨-2 / 11, 2 / 11, 1, 0⟩,
  ⟨9 / 55, 13 / 55, 5, 1⟩,
  ⟨9 / 44, 13 / 44, 4, 1⟩,
  ⟨3 / 11, 13 / 33, 3, 1⟩,
  ⟨4 / 11, 24 / 55, 5, 2⟩,
  ⟨31 / 77, 5 / 11, 7, 3⟩,
  ⟨5 / 11, 6 / 11, 4, 2⟩,
  ⟨6 / 11, 46 / 77, 7, 4⟩,
  ⟨31 / 55, 7 / 11, 5, 3⟩,
  ⟨20 / 33, 8 / 11, 3, 2⟩,
  ⟨31 / 44, 35 / 44, 4, 3⟩,
  ⟨42 / 55, 46 / 55, 5, 4⟩,
  ⟨9 / 11, 13 / 11, 1, 1⟩]

theorem second_family_one_value : value [1, 3, 4, 7, 5] = (2 / 11 : ℝ) := by
  have h := certified_value (ds := [1, 3, 4, 7, 5]) (r := 2 / 11)
    (cs := second_family_one_cover) (t := 5 / 11) (ks := [0, 1, 1, 3, 2])
    (by norm_num [second_family_one_cover, Segment.Valid])
    (by norm_num [second_family_one_cover, coversFrom])
    (by norm_num [LowerCertificate]) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem second_family_spectrum (s : ℕ) (hs : 1 ≤ s) :
    ∃ k : ℕ, 1 ≤ k ∧ value [1, 3, 4, 7, 5 * s] =
      (k : ℝ) / (5 * (k : ℝ) + 1) := by
  by_cases hs₁ : s = 1
  · subst s
    refine ⟨2, by omega, ?_⟩
    norm_num [second_family_one_value]
  · exact ⟨s, hs, second_family_value s (by omega)⟩

end Loneliness
end

-- ===== from lean/Conjectures/LonelinessCriticalFamilies.lean =====
section
/-! Classification of both critical families of primitive five-speed lists.
Every such list either has loneliness at least one fifth, or has exactly
`s/(5*s+1)` for a positive integer `s`. No external classification result is
assumed. -/

namespace Loneliness.CriticalFamilies

def SpectrumForm (ds : List ℕ) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ value ds = (s : ℝ) / (5 * (s : ℝ) + 1)

def ContainsCriticalQuadruple (ds : List ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧
    (([1, 2, 3, 4].map (fun m => d * m)) ⊆ ds ∨
      ([1, 3, 4, 7].map (fun m => d * m)) ⊆ ds)

theorem append_classification (base : List ℕ)
    (hbase : ∀ m ∈ base, m % 5 ≠ 0)
    (hspec : ∀ s : ℕ, 1 ≤ s → SpectrumForm (base ++ [5 * s]))
    (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (hcop : Nat.Coprime a d) :
    (1 / 5 : ℝ) ≤ value ((base.map (fun m => d * m)) ++ [a]) ∨
      SpectrumForm ((base.map (fun m => d * m)) ++ [a]) := by
  by_cases hd₁ : d = 1
  · subst d
    have hmap : base.map (fun m => 1 * m) = base := by simp
    rw [hmap]
    by_cases hres : a % 5 = 0
    · have haseq : a = 5 * (a / 5) := by omega
      have has : 1 ≤ a / 5 := by omega
      rw [haseq]
      exact Or.inr (hspec (a / 5) has)
    · apply Or.inl
      apply fifth_of_all_nonzero_residues
      intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hbase m hm
      · have hma : m = a := List.mem_singleton.mp hm
        simpa [hma] using hres
  · exact Or.inl (fifth_of_dilation base hbase a d (by omega) hcop)

theorem classification_of_base {base ds : List ℕ}
    (hbase : base.Nodup) (hbase_len : base.length = 4)
    (hres : ∀ m ∈ base, m % 5 ≠ 0)
    (hspec : ∀ s : ℕ, 1 ≤ s → SpectrumForm (base ++ [5 * s]))
    (hlen : ds.length = 5) (hpos : ∀ m ∈ ds, 0 < m)
    (hprim : ds.foldr Nat.gcd 0 = 1)
    (d : ℕ) (hd : 0 < d) (hsub : (base.map (fun m => d * m)) ⊆ ds) :
    (1 / 5 : ℝ) ≤ value ds ∨ SpectrumForm ds := by
  have hscaled : (base.map (fun m => d * m)).Nodup :=
    List.Nodup.map (mul_right_injective₀ (ne_of_gt hd)) hbase
  obtain ⟨a, hperm⟩ := subset_four_completion hscaled (by simpa using hbase_len) hlen hsub
  have ha : 0 < a := hpos a (hperm.mem_iff.mpr (by simp))
  have hcop : Nat.Coprime a d := primitive_coprime hperm hprim
  have hv := value_perm hperm
  simp only [SpectrumForm, hv]
  exact append_classification base hres hspec a d ha hd hcop

theorem critical_family_classification {ds : List ℕ}
    (hlen : ds.length = 5) (hpos : ∀ m ∈ ds, 0 < m)
    (hprim : ds.foldr Nat.gcd 0 = 1) (hcrit : ContainsCriticalQuadruple ds) :
    (1 / 5 : ℝ) ≤ value ds ∨ SpectrumForm ds := by
  obtain ⟨d, hd, hsub | hsub⟩ := hcrit
  · apply classification_of_base (base := [1, 2, 3, 4])
      (by decide) (by rfl) ?_ ?_ hlen hpos hprim d hd hsub
    · norm_num
    · intro s hs
      exact ⟨s, hs, five_family_value s hs⟩
  · apply classification_of_base (base := [1, 3, 4, 7])
      (by decide) (by rfl) ?_ ?_ hlen hpos hprim d hd hsub
    · norm_num
    · intro s hs
      exact second_family_spectrum s hs

theorem critical_family_below_threshold {ds : List ℕ}
    (hlen : ds.length = 5) (hpos : ∀ m ∈ ds, 0 < m)
    (hprim : ds.foldr Nat.gcd 0 = 1) (hcrit : ContainsCriticalQuadruple ds)
    (hbelow : value ds < 1 / 5) :
    ∃ s : ℕ, 1 ≤ s ∧ value ds = (s : ℝ) / (5 * (s : ℝ) + 1) := by
  rcases critical_family_classification hlen hpos hprim hcrit with hge | hspec
  · exact False.elim (not_lt_of_ge hge hbelow)
  · exact hspec

end Loneliness.CriticalFamilies
end

-- ===== from lean/Conjectures/LonelinessNormalization.lean =====
section
/-! Dilation invariance and gcd normalization of finite integer-speed lists. -/

namespace Loneliness.Normalization

def gcd (ds : List ℕ) : ℕ := ds.foldr Nat.gcd 0

def normalize (ds : List ℕ) : List ℕ := ds.map (fun a => a / gcd ds)

theorem clearance_scale (ds : List ℕ) (d : ℕ) (t : ℝ) :
    clearance (ds.map (fun a => d * a)) t = clearance ds ((d : ℝ) * t) := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [List.map_cons, clearance, ih]
    congr 1
    congr 1
    push_cast
    ring

theorem value_scale (ds : List ℕ) (d : ℕ) (hd : 0 < d) :
    value (ds.map (fun a => d * a)) = value ds := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  apply le_antisymm
  · apply value_le
    intro t ht
    rw [clearance_scale]
    exact CriticalFamilies.le_value_any ds ((d : ℝ) * t)
  · apply value_le
    intro t ht
    have htu : t / (d : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg ht.1 hd'.le, ?_⟩
      apply (div_le_one hd').mpr
      exact ht.2.trans hd₁
    have hdu : (d : ℝ) * (t / d) = t := by field_simp
    have heq := clearance_scale ds d (t / (d : ℝ))
    rw [hdu] at heq
    rw [← heq]
    exact le_value htu

theorem gcd_dvd_mem {ds : List ℕ} {a : ℕ} (ha : a ∈ ds) : gcd ds ∣ a := by
  induction ds with
  | nil => simp at ha
  | cons b ds ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right b (gcd ds)).trans (ih ha)

theorem gcd_pos {ds : List ℕ} (hne : ds ≠ []) (hpos : ∀ a ∈ ds, 0 < a) :
    0 < gcd ds := by
  cases ds with
  | nil => exact False.elim (hne rfl)
  | cons a ds => exact Nat.gcd_pos_of_pos_left (gcd ds) (hpos a (by simp))

theorem gcd_scale (ds : List ℕ) (d : ℕ) :
    gcd (ds.map (fun a => d * a)) = d * gcd ds := by
  induction ds with
  | nil => simp [gcd]
  | cons a ds ih =>
    change Nat.gcd (d * a) (gcd (ds.map (fun a => d * a))) = d * Nat.gcd a (gcd ds)
    rw [ih, Nat.gcd_mul_left]

theorem rescale_normalize (ds : List ℕ) :
    (normalize ds).map (fun a => gcd ds * a) = ds := by
  unfold normalize
  rw [List.map_map]
  calc
    _ = ds.map id := by
      apply List.map_congr_left
      intro a ha
      exact Nat.mul_div_cancel' (gcd_dvd_mem ha)
    _ = ds := List.map_id ds

theorem value_normalize (ds : List ℕ) (hne : ds ≠ [])
    (hpos : ∀ a ∈ ds, 0 < a) : value (normalize ds) = value ds := by
  have h := value_scale (normalize ds) (gcd ds) (gcd_pos hne hpos)
  rw [rescale_normalize] at h
  exact h.symm

theorem normalize_primitive (ds : List ℕ) (hne : ds ≠ [])
    (hpos : ∀ a ∈ ds, 0 < a) : gcd (normalize ds) = 1 := by
  have hg := gcd_pos hne hpos
  have h := gcd_scale (normalize ds) (gcd ds)
  rw [rescale_normalize] at h
  apply (mul_right_injective₀ (ne_of_gt hg))
  simpa using h.symm

@[simp] theorem normalize_length (ds : List ℕ) : (normalize ds).length = ds.length := by
  simp [normalize]

theorem normalize_positive (ds : List ℕ) (hpos : ∀ a ∈ ds, 0 < a) :
    ∀ a ∈ normalize ds, 0 < a := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hcancel := Nat.mul_div_cancel' (gcd_dvd_mem hb)
  have hbpos := hpos b hb
  by_contra hn
  have hz : b / gcd ds = 0 := Nat.eq_zero_of_not_pos hn
  rw [hz, Nat.mul_zero] at hcancel
  omega

theorem normalize_nodup {ds : List ℕ} (hdistinct : ds.Nodup) :
    (normalize ds).Nodup := by
  apply List.Nodup.map_on ?_ hdistinct
  intro a ha b hb hab
  calc
    a = gcd ds * (a / gcd ds) := (Nat.mul_div_cancel' (gcd_dvd_mem ha)).symm
    _ = gcd ds * (b / gcd ds) := congrArg (fun n => gcd ds * n) hab
    _ = b := Nat.mul_div_cancel' (gcd_dvd_mem hb)

theorem primitive_representative (ds : List ℕ) (hne : ds ≠ [])
    (hpos : ∀ a ∈ ds, 0 < a) (hdistinct : ds.Nodup) :
    ∃ ns : List ℕ, ns.length = ds.length ∧ ns.Nodup ∧
      (∀ a ∈ ns, 0 < a) ∧ ns.foldr Nat.gcd 0 = 1 ∧ value ns = value ds := by
  exact ⟨normalize ds, normalize_length ds, normalize_nodup hdistinct,
    normalize_positive ds hpos, normalize_primitive ds hne hpos,
    value_normalize ds hne hpos⟩

theorem normalize_dilation_subset {base ds : List ℕ} (h₁ : 1 ∈ base)
    (hpos : ∀ a ∈ ds, 0 < a) (d : ℕ)
    (hsub : base.map (fun m => d * m) ⊆ ds) :
    base.map (fun m => (d / gcd ds) * m) ⊆ normalize ds := by
  have hdmem : d ∈ ds := hsub (List.mem_map.mpr ⟨1, h₁, by simp⟩)
  have hgne : 0 < gcd ds := gcd_pos (by intro h; simp [h] at hdmem) hpos
  have hgdd := gcd_dvd_mem hdmem
  intro a ha
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  apply List.mem_map.mpr
  refine ⟨d * m, hsub (List.mem_map.mpr ⟨m, hm, rfl⟩), ?_⟩
  apply (mul_right_injective₀ (ne_of_gt hgne))
  calc
    gcd ds * (d * m / gcd ds) = d * m :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_left hgdd m)
    _ = (gcd ds * (d / gcd ds)) * m := by rw [Nat.mul_div_cancel' hgdd]
    _ = gcd ds * (d / gcd ds * m) := by ring

theorem normalize_critical {ds : List ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    (hcrit : CriticalFamilies.ContainsCriticalQuadruple ds) :
    CriticalFamilies.ContainsCriticalQuadruple (normalize ds) := by
  obtain ⟨d, hd, hsub | hsub⟩ := hcrit
  · have hdmem : d ∈ ds := hsub (by simp)
    have hnd : 0 < d / gcd ds :=
      normalize_positive ds hpos _ (List.mem_map.mpr ⟨d, hdmem, rfl⟩)
    exact ⟨d / gcd ds, hnd, Or.inl (normalize_dilation_subset (by simp) hpos d hsub)⟩
  · have hdmem : d ∈ ds := hsub (by simp)
    have hnd : 0 < d / gcd ds :=
      normalize_positive ds hpos _ (List.mem_map.mpr ⟨d, hdmem, rfl⟩)
    exact ⟨d / gcd ds, hnd, Or.inr (normalize_dilation_subset (by simp) hpos d hsub)⟩

theorem critical_family_below_threshold {ds : List ℕ}
    (hlen : ds.length = 5) (hpos : ∀ a ∈ ds, 0 < a)
    (hcrit : CriticalFamilies.ContainsCriticalQuadruple ds)
    (hbelow : value ds < 1 / 5) :
    ∃ s : ℕ, 1 ≤ s ∧ value ds = (s : ℝ) / (5 * (s : ℝ) + 1) := by
  have hne : ds ≠ [] := by intro h; simp [h] at hlen
  have hv := value_normalize ds hne hpos
  have h := CriticalFamilies.critical_family_below_threshold
    (ds := normalize ds) (by simpa using hlen) (normalize_positive ds hpos)
    (normalize_primitive ds hne hpos) (normalize_critical hpos hcrit)
    (by simpa [hv] using hbelow)
  simpa only [hv] using h

end Loneliness.Normalization
end

-- ===== from lean/Conjectures/LonelinessTwoInsertionsAccelerations.lean =====
section
/-! The prescribed-interval insertion theorem for every simultaneous
acceleration satisfying the literal Goddyn--Wong gcd criterion. -/

namespace Loneliness.TwoInsertions

def GoddynWongCriterion (p : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < p → 0 < m r ∧ AccelerationGap r (p-r) (m r)

def acceleratedBase (p : ℕ) (m : ℕ → ℕ) : List ℕ :=
  (List.range' 1 (p-1)).map (fun r => m r*r)

theorem acceleratedBase_length (p : ℕ) (m : ℕ → ℕ) :
    (acceleratedBase p m).length = p-1 := by
  simp [acceleratedBase]

theorem accelerated_speed_good (p r m : ℕ) (hp : 3 ≤ p)
    (hr : 0 < r) (hrp : r < p) (hm : 0 < m)
    (hgap : AccelerationGap r (p-r) m) (t : ℝ) (ht : t ∈ window p) :
    1/(p+2 : ℝ) ≤ distance (((m*r : ℕ) : ℝ)*t) := by
  obtain ⟨hlo, hhi⟩ := acceleration_cell_bounds p r m hr hrp hm hgap
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hq : (0 : ℝ) < p+2 := by positivity
  have hlowNat : (m-1)*(p+2)+1 ≤ m*r := by omega
  have hhighNat : m*r+1 ≤ m*p := by omega
  have hlowR : ((m : ℝ)-1)*(p+2 : ℝ)+1 ≤ ((m*r : ℕ) : ℝ) := by
    have hh : ((m-1 : ℕ) : ℝ)*(p+2 : ℝ)+1 ≤ ((m*r : ℕ) : ℝ) := by
      exact_mod_cast hlowNat
    simpa only [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] using hh
  have hhighR : ((m*r : ℕ) : ℝ)+1 ≤ (m : ℝ)*(p : ℝ) := by
    exact_mod_cast hhighNat
  have hlowPhase : (m : ℝ)-1+1/(p+2 : ℝ) ≤ ((m*r : ℕ) : ℝ)/(p+2 : ℝ) := by
    apply (le_div_iff₀ hq).mpr
    have heq : ((m : ℝ)-1+1/(p+2 : ℝ))*(p+2 : ℝ) =
        ((m : ℝ)-1)*(p+2 : ℝ)+1 := by
      field_simp [hq.ne']
    rwa [heq]
  have hhighPhase : ((m*r : ℕ) : ℝ)/(p : ℝ) ≤ (m : ℝ)-1/(p : ℝ) := by
    apply (div_le_iff₀ hpR).mpr
    have heq : ((m : ℝ)-1/(p : ℝ))*(p : ℝ) = (m : ℝ)*(p : ℝ)-1 := by
      field_simp [hpR.ne']
    rw [heq]
    linarith
  have hnonneg : (0 : ℝ) ≤ (m*r : ℕ) := Nat.cast_nonneg _
  have hleft : ((m*r : ℕ) : ℝ)/(p+2 : ℝ) ≤ ((m*r : ℕ) : ℝ)*t := by
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left ht.1 hnonneg
  have hright : ((m*r : ℕ) : ℝ)*t ≤ ((m*r : ℕ) : ℝ)/(p : ℝ) := by
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left ht.2 hnonneg
  have hrecip : 1/(p+2 : ℝ) ≤ 1/(p : ℝ) :=
    one_div_le_one_div_of_le hpR (by linarith)
  apply distance_lower_of_cell (k := (m : ℤ)-1)
  · norm_num only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    linarith
  · norm_num only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    linarith

theorem acceleratedBase_good (p : ℕ) (m : ℕ → ℕ) (hp : 3 ≤ p)
    (h : GoddynWongCriterion p m) :
    ∀ d ∈ acceleratedBase p m, ∀ t ∈ window p,
      1/(p+2 : ℝ) ≤ distance ((d : ℝ)*t) := by
  intro d hd t ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
  obtain ⟨hr1, hrp⟩ := List.mem_range'_1.mp hr
  have hrlt : r < p := by omega
  obtain ⟨hm, hgap⟩ := h r hr1 hrlt
  exact accelerated_speed_good p r (m r) hp (by omega) hrlt hm hgap t ht

theorem goddyn_wong_two_insertions (p b c : ℕ) (m : ℕ → ℕ)
    (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c) (h : GoddynWongCriterion p m) :
    ∃ t ∈ Set.Icc (1/(p+2 : ℝ)) (1/(p : ℝ)),
      1/(p+2 : ℝ) ≤ clearance (b::c::acceleratedBase p m) t :=
  insertion_for_interval_base p b c (acceleratedBase p m) hp hb hc
    (acceleratedBase_good p m hp h)

theorem goddyn_wong_insertion_value (p b c : ℕ) (m : ℕ → ℕ)
    (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c) (h : GoddynWongCriterion p m) :
    1/(p+2 : ℝ) ≤ value (b::c::acceleratedBase p m) :=
  insertion_value_lower p b c (acceleratedBase p m) hp hb hc
    (acceleratedBase_good p m hp h)

theorem dilated_goddyn_wong_insertion_value (p b c a : ℕ) (m : ℕ → ℕ)
    (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c) (ha : 0 < a)
    (h : GoddynWongCriterion p m) :
    1/(p+2 : ℝ) ≤ value ((b::c::acceleratedBase p m).map (fun d => a*d)) := by
  rw [Normalization.value_scale _ a ha]
  exact goddyn_wong_insertion_value p b c m hp hb hc h

end Loneliness.TwoInsertions
end

namespace LonelyRunnerBridge

lemma phaseDistance_eq (x : ℝ) :
    Prove2MeTwoLonelyRunnerInsertions.phaseDistance x = Loneliness.distance x := by
  unfold Prove2MeTwoLonelyRunnerInsertions.phaseDistance Loneliness.distance
  simp only [Int.self_sub_floor]
  exact (abs_sub_round_eq_min x).symm

end LonelyRunnerBridge

open Prove2MeTwoLonelyRunnerInsertions

open scoped BigOperators

theorem solution (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c)
    (m : Fin (p-1) → ℕ) (hm : ValidAcceleration p m) :
    ∃ t ∈ window p, delay p ≤ phaseDistance ((b : ℝ)*t) ∧
      delay p ≤ phaseDistance ((c : ℝ)*t) ∧
      ∀ i, delay p ≤ phaseDistance (((i.val+1)*m i : ℕ)*t) := by
  obtain ⟨t, ht, hbt, hct⟩ := Loneliness.TwoInsertions.two_speed_window p b c hp hb hc
  have hwin : t ∈ window p := by
    simpa [window, delay] using ht
  refine ⟨t, hwin, ?_, ?_, ?_⟩
  · rw [LonelyRunnerBridge.phaseDistance_eq]; simpa [delay] using hbt
  · rw [LonelyRunnerBridge.phaseDistance_eq]; simpa [delay] using hct
  · intro i
    obtain ⟨hm0, hgap⟩ := hm i
    have hrp : i.val + 1 < p := by have := i.isLt; omega
    have h := Loneliness.TwoInsertions.accelerated_speed_good p (i.val + 1) (m i) hp
      (by omega) hrp hm0 hgap t ht
    rw [LonelyRunnerBridge.phaseDistance_eq, Nat.mul_comm]
    simpa [delay] using h
