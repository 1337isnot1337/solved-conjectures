import Mathlib
import Definitions.Def_Prove2MeOravcovaSotakConditional

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b, the
modules in the import closure of lean/Conjectures/OravcovaSotakClassification.lean, curated by
OpenAI Codex and Cinna Davis. Theorem A (relative to the spectrum classifications R5-R8), its
proof and certificates were contributed by @aadrianvv (PR #144). The conjecture is Conjecture 2.7 of
J. Oravcova and R. Sotak, arXiv:2401.12347. Used under the MIT License:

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

Changes for Prove2Me: imports removed and each module wrapped in a `section`. Backport edits for
Mathlib 0df444a with `import Mathlib`: binary operators such as `0<m` and `a%m≤m` respaced (with
all of Mathlib imported, `<m`, `≤m` and similar parse as other notations); `ite_eq_left/right`
written `if_pos/if_neg`; after one `convert` an instance-equality side goal is closed by `rfl`; one
`simp [gcd]` written `simp [Normalization.gcd]` (the short name is ambiguous). No other change. The
namespace `OSBridge` and the final theorem `solution` are new: they show that the platform's
hypotheses R5-R8 imply the repository's R5-R8 (the platform's `loneliness` is the repository's
`value` for nonempty lists, its `TwoParameterForm` gives the repository's, and its sporadic tables
equal the repository's), and apply `theorem_A_relative`.
-/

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

-- ===== from lean/Conjectures/LonelinessCoalescence.lean =====
section
/-! Coordinate coalescence for finite families of nonzero linear forms.
Two separating functionals replace the cyclic-order argument: two adjacent
normalized scalar values yield a signed sum outside every original line. -/

namespace Loneliness.Coalescence

noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def orientation (x : K) : K := if 0 < x then 1 else -1

omit [IsStrictOrderedRing K] in
theorem orientation_cases (x : K) : orientation x = 1 ∨ orientation x = -1 := by
  unfold orientation
  split_ifs <;> simp

theorem orientation_mul_pos {x : K} (hx : x ≠ 0) : 0 < orientation x * x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have hn : ¬0 < x := by linarith
    simp only [orientation, if_neg hn, neg_one_mul]
    linarith
  · exact False.elim (hx h)
  · simp [orientation, h]

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module K V]

theorem exists_signed_sum_avoiding_lines [Infinite K] (v : ι → V) (hv : ∀ i, v i ≠ 0)
    (hpair : ∃ p q, v p ∉ Submodule.span K {v q}) :
    ∃ (a b : ι) (σ τ : K), a ≠ b ∧
      (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      ∀ (k : ι) (c : K), σ • v a + τ • v b ≠ c • v k := by
  classical
  obtain ⟨p, q, hpq⟩ := hpair
  let : Nonempty ι := ⟨p⟩
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) v hv
  let u : ι → V := fun i => (f (v i))⁻¹ • v i
  have hrecover (i : ι) : f (v i) • u i = v i := by
    simp [u, smul_smul, hf i]
  have hupq : u p ≠ u q := by
    intro heq
    apply hpq
    apply Submodule.mem_span_singleton.mpr
    refine ⟨f (v p) / f (v q), ?_⟩
    calc
      (f (v p) / f (v q)) • v q = f (v p) • u q := by
        simp [u, div_eq_mul_inv, smul_smul]
      _ = f (v p) • u p := by rw [heq]
      _ = v p := hrecover p
  let P := {ij : ι × ι // u ij.1 ≠ u ij.2}
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := K)
    (fun ij : P => u ij.1.1 - u ij.1.2) (fun ij => sub_ne_zero.mpr ij.2)
  have hsep (i j : ι) (heq : g (u i) = g (u j)) : u i = u j := by
    by_contra hne
    apply hg ⟨(i, j), hne⟩
    simp only [map_sub, heq, sub_self]
  let r : ι → K := fun i => g (u i)
  have hrpq : r p ≠ r q := fun h => hupq (hsep p q h)
  obtain ⟨a, ha⟩ := Finite.exists_min r
  have hgreater : ∃ b, r a < r b := by
    by_contra hn
    have hle (i : ι) : r i ≤ r a := le_of_not_gt (fun h => hn ⟨i, h⟩)
    apply hrpq
    exact (le_antisymm (hle p) (ha p)).trans (le_antisymm (hle q) (ha q)).symm
  let P' := {i : ι // r a < r i}
  obtain ⟨c, hc⟩ := hgreater
  let : Nonempty P' := ⟨⟨c, hc⟩⟩
  obtain ⟨b, hb⟩ := Finite.exists_min (fun i : P' => r i.1)
  have hab : r a < r b.1 := b.2
  have hgap (i : ι) : r i ≤ r a ∨ r b.1 ≤ r i := by
    by_cases hi : r a < r i
    · exact Or.inr (hb ⟨i, hi⟩)
    · exact Or.inl (le_of_not_gt hi)
  let σ := orientation (f (v a))
  let τ := orientation (f (v b.1))
  let A := σ * f (v a)
  let B := τ * f (v b.1)
  let w := σ • v a + τ • v b.1
  have hA : 0 < A := orientation_mul_pos (hf a)
  have hB : 0 < B := orientation_mul_pos (hf b.1)
  have hgr (i : ι) : g (v i) = f (v i) * r i := by
    have h := congrArg g (hrecover i)
    simpa only [map_smul, smul_eq_mul] using h.symm
  have hfw : f w = A + B := by simp [w, A, B]
  have hgw : g w = A * r a + B * r b.1 := by
    simp only [w, map_add, map_smul, smul_eq_mul, hgr]
    dsimp [A, B]
    ring
  have hfwpos : 0 < f w := by rw [hfw]; positivity
  have hlo : f w * r a < g w := by
    rw [hfw, hgw]
    nlinarith [mul_pos hB (sub_pos.mpr hab)]
  have hhi : g w < f w * r b.1 := by
    rw [hfw, hgw]
    nlinarith [mul_pos hA (sub_pos.mpr hab)]
  have havoid (k : ι) (s : K) : w ≠ s • v k := by
    intro heq
    have hfeq : f w = s * f (v k) := by simp [heq]
    have hgeq : g w = s * g (v k) := by simp [heq]
    have hratio : g w = f w * r k := by rw [hgeq, hfeq, hgr]; ring
    rcases hgap k with hk | hk
    · have h := mul_le_mul_of_nonneg_left hk hfwpos.le
      linarith
    · have h := mul_le_mul_of_nonneg_left hk hfwpos.le
      linarith
  refine ⟨a, b.1, σ, τ, ?_, orientation_cases _, orientation_cases _, havoid⟩
  intro heq
  have h := congrArg r heq
  linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem exists_nonparallel_pair [Nonempty ι]
    (v : ι → V) (hv : ∀ i, v i ≠ 0)
    (hdim : 2 ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ p q, v p ∉ Submodule.span K {v q} := by
  classical
  obtain ⟨q⟩ := ‹Nonempty ι›
  by_contra hn
  have hsub : Submodule.span K (Set.range v) ≤ Submodule.span K {v q} := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    by_contra h
    exact hn ⟨i, q, h⟩
  have hle := Submodule.finrank_mono hsub
  rw [finrank_span_singleton (hv q)] at hle
  omega

theorem coalescing_hyperplane [Infinite K] [Nonempty ι] [FiniteDimensional K V]
    (f : ι → Module.Dual K V) (hf : ∀ i, f i ≠ 0)
    (hdim : 2 ≤ Module.finrank K (Submodule.span K (Set.range f))) :
    ∃ (a b : ι) (ε : K) (H : Submodule K V), a ≠ b ∧
      f a ∉ Submodule.span K {f b} ∧
      (ε = 1 ∨ ε = -1) ∧
      Module.finrank K H + 1 = Module.finrank K V ∧
      (∀ x ∈ H, f a x = ε * f b x) ∧
      (∀ k, ∃ x ∈ H, f k x ≠ 0) ∧ H = (f a - ε • f b).ker := by
  classical
  obtain ⟨a, b, σ, τ, hab, hσ, hτ, havoid⟩ :=
    exists_signed_sum_avoiding_lines f hf (exists_nonparallel_pair f hf hdim)
  let φ : Module.Dual K V := σ • f a + τ • f b
  have hφ : φ ≠ 0 := by
    intro hz
    apply havoid a 0
    simpa [φ] using hz
  let ε : K := -σ * τ
  have hε : ε = 1 ∨ ε = -1 := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num [ε]
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hnonparallel : f a ∉ Submodule.span K {f b} := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    apply havoid b (σ * c + τ)
    rw [← hc]
    simp [smul_smul, add_smul]
  refine ⟨a, b, ε, φ.ker, hab, hnonparallel, hε,
    Module.Dual.finrank_ker_add_one_of_ne_zero hφ, ?_, ?_, ?_⟩
  · intro x hx
    have hzero : σ * f a x + τ * f b x = 0 := by simpa [φ] using hx
    calc
      f a x = (σ * σ) * f a x := by rw [hσσ]; ring
      _ = σ * (σ * f a x + τ * f b x) - σ * τ * f b x := by ring
      _ = ε * f b x := by rw [hzero]; dsimp [ε]; ring
  · intro k
    by_contra hn
    have hker : φ.ker ≤ (f k).ker := by
      intro x hx
      change f k x = 0
      by_contra hzero
      exact hn ⟨x, hx, hzero⟩
    have hmem : f k ∈ Submodule.span K {φ} := by
      have h := mem_span_of_iInf_ker_le_ker (L := fun _ : Unit => φ) (K := f k)
        (by simpa using hker)
      simpa only [Set.range_const] using h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hcne : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hc
      exact hf k hc.symm
    apply havoid k c⁻¹
    change φ = c⁻¹ • f k
    rw [← hc, smul_smul, inv_mul_cancel₀ hcne, one_smul]
  · ext x
    simp only [φ, ε, LinearMap.mem_ker, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      norm_num <;> constructor <;> intro h <;> linarith

end

end Loneliness.Coalescence
end

-- ===== from lean/Conjectures/LonelinessCoordinateSubspace.lean =====
section
/-! Coordinate coalescence inside an ambient finite coordinate space.
The result applies over both the rationals and the reals, and identifies the
smaller space by an explicit equation with coefficients `1` and `±1`. -/

namespace Loneliness.CoordinateSubspace

variable {K ι : Type*} [Field K] [Fintype ι]

def CoordinateFree (E : Submodule K (ι → K)) : Prop :=
  ∀ i, ∃ x ∈ E, x i ≠ 0

def coordinateForm (E : Submodule K (ι → K)) (i : ι) : Module.Dual K E :=
  (LinearMap.proj i).comp E.subtype

omit [Fintype ι] in
@[simp] theorem coordinateForm_apply (E : Submodule K (ι → K)) (i : ι) (x : E) :
    coordinateForm E i x = (x : ι → K) i := rfl

omit [Fintype ι] in
theorem coordinateForm_ne_zero {E : Submodule K (ι → K)}
    (hfree : CoordinateFree E) (i : ι) : coordinateForm E i ≠ 0 := by
  obtain ⟨x, hx, hxi⟩ := hfree i
  intro hz
  have h := congrArg (fun f : Module.Dual K E => f ⟨x, hx⟩) hz
  exact hxi h

theorem coordinateForm_span_top (E : Submodule K (ι → K)) :
    Submodule.span K (Set.range (coordinateForm E)) = ⊤ := by
  apply top_le_iff.mp
  intro f hf
  apply mem_span_of_iInf_ker_le_ker
  intro x hx
  have hxzero : x = 0 := by
    apply Subtype.ext
    funext i
    have hi := (Submodule.mem_iInf _).mp hx i
    exact hi
  rw [hxzero]
  exact (f.map_zero)

theorem coordinate_coalescence [LinearOrder K] [IsStrictOrderedRing K] [Infinite K]
    [Nonempty ι] (E : Submodule K (ι → K))
    (hfree : CoordinateFree E) (hdim : 2 ≤ Module.finrank K E) :
    ∃ (a b : ι) (ε : K) (F : Submodule K (ι → K)), a ≠ b ∧
      coordinateForm E a ∉ Submodule.span K {coordinateForm E b} ∧
      (ε = 1 ∨ ε = -1) ∧ F ≤ E ∧
      Module.finrank K F + 1 = Module.finrank K E ∧ CoordinateFree F ∧
      F = E ⊓ LinearMap.ker ((LinearMap.proj a : (ι → K) →ₗ[K] K) - ε • LinearMap.proj b) := by
  classical
  have hrank : 2 ≤ Module.finrank K (Submodule.span K (Set.range (coordinateForm E))) := by
    rw [coordinateForm_span_top, finrank_top, Subspace.dual_finrank_eq]
    exact hdim
  obtain ⟨a, b, ε, H, hab, hnonparallel, hε, hHdim, hrel, hHfree, hHeq⟩ :=
    Coalescence.coalescing_hyperplane (coordinateForm E) (coordinateForm_ne_zero hfree) hrank
  let F : Submodule K (ι → K) := H.map E.subtype
  have hFdim : Module.finrank K F = Module.finrank K H :=
    (Submodule.equivMapOfInjective E.subtype E.subtype_injective H).finrank_eq.symm
  refine ⟨a, b, ε, F, hab, hnonparallel, hε, ?_, by omega, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact y.property
  · intro i
    obtain ⟨y, hy, hiy⟩ := hHfree i
    exact ⟨y, Submodule.mem_map.mpr ⟨y, hy, rfl⟩, hiy⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      refine ⟨y.property, ?_⟩
      change (y : ι → K) a - ε * (y : ι → K) b = 0
      exact sub_eq_zero.mpr (hrel y hy)
    · rintro ⟨hxE, hxrel⟩
      refine Submodule.mem_map.mpr ⟨⟨x, hxE⟩, ?_, rfl⟩
      rw [hHeq]
      exact hxrel

end Loneliness.CoordinateSubspace
end

-- ===== from lean/Conjectures/LonelinessCoordinateClasses.lean =====
section
/-! Iterated coordinate coalescence. A coordinate-free subspace of dimension
`d` in `K^n` contains a coordinate-free line with at most `n-d+1` distinct
coordinate functions up to sign. The theorem is valid over `ℚ` and `ℝ`. -/

namespace Loneliness.CoordinateSubspace

noncomputable section

variable {K ι : Type*} [Field K] [Fintype ι]

def SameCoordinate (E : Submodule K (ι → K)) (i j : ι) : Prop :=
  (∀ x ∈ E, x i = x j) ∨ (∀ x ∈ E, x i = -x j)

def coordinateSetoid (E : Submodule K (ι → K)) : Setoid ι where
  r := SameCoordinate E
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact Or.inl (fun _ _ => rfl)
    · intro i j h
      rcases h with h | h
      · exact Or.inl (fun x hx => (h x hx).symm)
      · apply Or.inr
        intro x hx
        simpa only [neg_neg] using congrArg Neg.neg (h x hx).symm
    · intro i j k hij hjk
      rcases hij with hij | hij <;> rcases hjk with hjk | hjk
      · exact Or.inl (fun x hx => (hij x hx).trans (hjk x hx))
      · exact Or.inr (fun x hx => (hij x hx).trans (hjk x hx))
      · apply Or.inr
        intro x hx
        simpa only [hjk x hx] using hij x hx
      · apply Or.inl
        intro x hx
        simpa only [hjk x hx, neg_neg] using hij x hx

def classCount (E : Submodule K (ι → K)) : ℕ := Nat.card (Quotient (coordinateSetoid E))

omit [Fintype ι] in
theorem sameCoordinate_mono {E F : Submodule K (ι → K)} (hFE : F ≤ E)
    {i j : ι} (h : SameCoordinate E i j) : SameCoordinate F i j := by
  rcases h with h | h
  · exact Or.inl (fun x hx => h x (hFE hx))
  · exact Or.inr (fun x hx => h x (hFE hx))

def restrictClasses {E F : Submodule K (ι → K)} (hFE : F ≤ E) :
    Quotient (coordinateSetoid E) → Quotient (coordinateSetoid F) :=
  Quotient.map id (fun _ _ h => sameCoordinate_mono hFE h)

omit [Fintype ι] in
theorem restrictClasses_surjective {E F : Submodule K (ι → K)} (hFE : F ≤ E) :
    Function.Surjective (restrictClasses hFE) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro i
  exact ⟨Quotient.mk _ i, rfl⟩

theorem classCount_mono {E F : Submodule K (ι → K)} (hFE : F ≤ E) :
    classCount F ≤ classCount E :=
  Nat.card_le_card_of_surjective _ (restrictClasses_surjective hFE)

theorem classCount_lt_of_merge {E F : Submodule K (ι → K)} (hFE : F ≤ E)
    {i j : ι} (hbefore : ¬SameCoordinate E i j) (hafter : SameCoordinate F i j) :
    classCount F < classCount E := by
  by_contra h
  have hcard : classCount E ≤ classCount F := le_of_not_gt h
  have hinj := (restrictClasses_surjective hFE).bijective_of_nat_card_le hcard
  have heq : restrictClasses hFE (Quotient.mk (coordinateSetoid E) i) =
      restrictClasses hFE (Quotient.mk (coordinateSetoid E) j) :=
    Quotient.sound hafter
  exact hbefore (Quotient.exact (hinj.1 heq))

theorem classCount_le_card (E : Submodule K (ι → K)) : classCount E ≤ Fintype.card ι := by
  have h := Nat.card_le_card_of_surjective (Quotient.mk (coordinateSetoid E))
    Quotient.mk_surjective
  simpa only [classCount, Nat.card_eq_fintype_card] using h

theorem classCount_pos [Nonempty ι] (E : Submodule K (ι → K)) : 0 < classCount E := by
  let : Nonempty (Quotient (coordinateSetoid E)) :=
    ⟨Quotient.mk _ (Classical.choice ‹Nonempty ι›)⟩
  exact Nat.card_pos

omit [Fintype ι] in
theorem sameCoordinate_mem_span {E : Submodule K (ι → K)} {i j : ι}
    (h : SameCoordinate E i j) : coordinateForm E i ∈ Submodule.span K {coordinateForm E j} := by
  rcases h with h | h
  · apply Submodule.mem_span_singleton.mpr
    refine ⟨1, ?_⟩
    ext x
    simpa using (h x x.property).symm
  · apply Submodule.mem_span_singleton.mpr
    refine ⟨-1, ?_⟩
    ext x
    simpa using (h x x.property).symm

theorem coalescence_decreases_classes [LinearOrder K] [IsStrictOrderedRing K]
    [Infinite K] [Nonempty ι] (E : Submodule K (ι → K))
    (hfree : CoordinateFree E) (hdim : 2 ≤ Module.finrank K E) :
    ∃ F : Submodule K (ι → K), F ≤ E ∧
      Module.finrank K F + 1 = Module.finrank K E ∧ CoordinateFree F ∧
      classCount F < classCount E := by
  obtain ⟨a, b, ε, F, hab, hnonparallel, hε, hFE, hdimF, hfreeF, hFeq⟩ :=
    coordinate_coalescence E hfree hdim
  refine ⟨F, hFE, hdimF, hfreeF, classCount_lt_of_merge hFE (i := a) (j := b) ?_ ?_⟩
  · exact fun h => hnonparallel (sameCoordinate_mem_span h)
  · have hrel (x : ι → K) (hx : x ∈ F) : x a = ε * x b := by
      rw [hFeq] at hx
      exact sub_eq_zero.mp hx.2
    rcases hε with rfl | rfl
    · exact Or.inl (by simpa using hrel)
    · exact Or.inr (by simpa using hrel)

theorem coordinateFree_finrank_pos [Nonempty ι] {E : Submodule K (ι → K)}
    (hfree : CoordinateFree E) : 0 < Module.finrank K E := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨x, hx, hxi⟩ := hfree i
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨x, hx⟩, ?_⟩
  intro hz
  apply hxi
  exact congrArg (fun y : E => (y : ι → K) i) hz

theorem exists_coordinate_free_line [LinearOrder K] [IsStrictOrderedRing K]
    [Infinite K] [Nonempty ι] (E : Submodule K (ι → K)) (hfree : CoordinateFree E) :
    ∃ F : Submodule K (ι → K), F ≤ E ∧ Module.finrank K F = 1 ∧ CoordinateFree F ∧
      classCount F + Module.finrank K E ≤ classCount E + 1 := by
  have main : ∀ n : ℕ, ∀ E : Submodule K (ι → K), Module.finrank K E = n →
      CoordinateFree E →
      ∃ F : Submodule K (ι → K), F ≤ E ∧ Module.finrank K F = 1 ∧ CoordinateFree F ∧
        classCount F + Module.finrank K E ≤ classCount E + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro E hn hfree
      have hnpos : 0 < n := by rw [← hn]; exact coordinateFree_finrank_pos hfree
      by_cases hn₁ : n = 1
      · exact ⟨E, le_rfl, by omega, hfree, by omega⟩
      · have hn₂ : 2 ≤ Module.finrank K E := by omega
        obtain ⟨F, hFE, hFdim, hFfree, hFcount⟩ := coalescence_decreases_classes E hfree hn₂
        have hlt : Module.finrank K F < n := by omega
        obtain ⟨G, hGF, hGdim, hGfree, hGcount⟩ := ih (Module.finrank K F) hlt F rfl hFfree
        exact ⟨G, hGF.trans hFE, hGdim, hGfree, by omega⟩
  exact main (Module.finrank K E) E rfl hfree

theorem exists_coordinate_free_line_card [LinearOrder K] [IsStrictOrderedRing K]
    [Infinite K] [Nonempty ι] (E : Submodule K (ι → K)) (hfree : CoordinateFree E) :
    ∃ F : Submodule K (ι → K), F ≤ E ∧ Module.finrank K F = 1 ∧ CoordinateFree F ∧
      classCount F ≤ Fintype.card ι - Module.finrank K E + 1 := by
  obtain ⟨F, hFE, hFdim, hFfree, hcount⟩ := exists_coordinate_free_line E hfree
  have hEcount := classCount_le_card E
  have hFpos := classCount_pos F
  exact ⟨F, hFE, hFdim, hFfree, by omega⟩

theorem absolute_values_card_le_classCount [LinearOrder K] [IsStrictOrderedRing K]
    {E : Submodule K (ι → K)} {v : ι → K} (hv : v ∈ E) :
    Nat.card (Set.range (fun i => |v i|)) ≤ classCount E := by
  let f : ι → Set.range (fun i => |v i|) := fun i => ⟨|v i|, ⟨i, rfl⟩⟩
  have hf (i j : ι) (h : SameCoordinate E i j) : f i = f j := by
    apply Subtype.ext
    rcases h with h | h
    · exact congrArg abs (h v hv)
    · simpa only [abs_neg] using congrArg abs (h v hv)
  let qf : Quotient (coordinateSetoid E) → Set.range (fun i => |v i|) := Quotient.lift f hf
  have hsurj : Function.Surjective qf := by
    rintro ⟨a, i, rfl⟩
    exact ⟨Quotient.mk _ i, rfl⟩
  exact Nat.card_le_card_of_surjective qf hsurj

theorem exists_vector_few_absolute_values [LinearOrder K] [IsStrictOrderedRing K]
    [Infinite K] [Nonempty ι] (E : Submodule K (ι → K)) (hfree : CoordinateFree E) :
    ∃ v ∈ E, (∀ i, v i ≠ 0) ∧
      Nat.card (Set.range (fun i => |v i|)) ≤ Fintype.card ι - Module.finrank K E + 1 := by
  obtain ⟨F, hFE, hFdim, hFfree, hcount⟩ := exists_coordinate_free_line_card E hfree
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (coordinateForm F)
    (fun i => by
      obtain ⟨x, hx, hxi⟩ := hFfree i
      exact ⟨⟨x, hx⟩, hxi⟩)
  exact ⟨v, hFE v.property, hv, (absolute_values_card_le_classCount v.property).trans hcount⟩

end

end Loneliness.CoordinateSubspace
end

-- ===== from lean/Conjectures/LonelinessIntegerDirection.lean =====
section
/-! An integer direction with few distinct absolute speeds inside every
coordinate-free rational subspace. Denominators are cleared with a positive
common integer multiplier. -/

namespace Loneliness.CoordinateSubspace

open scoped nonZeroDivisors

variable {ι : Type*} [Fintype ι]

theorem clear_rational_denominators (v : ι → ℚ) :
    ∃ (d : ℤ) (w : ι → ℤ), 0 < d ∧ ∀ i, (w i : ℚ) = (d : ℚ) * v i := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) v
  choose w hw using hd
  refine ⟨d, w, d.property, ?_⟩
  intro i
  simpa only [Algebra.smul_def, algebraMap_int_eq, Int.coe_castRingHom] using hw i

theorem natAbs_values_card_le_rational_abs (w : ι → ℤ) :
    Nat.card (Set.range (fun i => (w i).natAbs)) ≤
      Nat.card (Set.range (fun i => |(w i : ℚ)|)) := by
  let f : Set.range (fun i => (w i).natAbs) → Set.range (fun i => |(w i : ℚ)|) :=
    fun x => ⟨((x : ℕ) : ℚ), by
      obtain ⟨i, hi⟩ := x.property
      refine ⟨i, ?_⟩
      rw [← hi]
      simp [Nat.cast_natAbs, Int.cast_abs]⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have h' : ((x : ℕ) : ℚ) = ((y : ℕ) : ℚ) := congrArg Subtype.val h
    exact_mod_cast h'
  exact Nat.card_le_card_of_injective f hf

theorem exists_integer_direction [Nonempty ι]
    (E : Submodule ℚ (ι → ℚ)) (hfree : CoordinateFree E) :
    ∃ w : ι → ℤ, (fun i => (w i : ℚ)) ∈ E ∧ (∀ i, w i ≠ 0) ∧
      Nat.card (Set.range (fun i => (w i).natAbs)) ≤
        Fintype.card ι - Module.finrank ℚ E + 1 := by
  classical
  obtain ⟨F, hFE, hFdim, hFfree, hcount⟩ := exists_coordinate_free_line_card E hfree
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (coordinateForm F)
    (fun i => by
      obtain ⟨x, hx, hxi⟩ := hFfree i
      exact ⟨⟨x, hx⟩, hxi⟩)
  obtain ⟨d, w, hd, hw⟩ := clear_rational_denominators (v : ι → ℚ)
  have hweq : (fun i => (w i : ℚ)) = (d : ℚ) • (v : ι → ℚ) := by
    funext i
    exact hw i
  have hwF : (fun i => (w i : ℚ)) ∈ F := by
    rw [hweq]
    exact F.smul_mem _ v.property
  have hdne : (d : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  refine ⟨w, hFE hwF, ?_, ?_⟩
  · intro i hzero
    have h := hw i
    rw [hzero, Int.cast_zero] at h
    exact mul_ne_zero hdne (hv i) h.symm
  · exact (natAbs_values_card_le_rational_abs w).trans
      ((absolute_values_card_le_classCount hwF).trans hcount)

end Loneliness.CoordinateSubspace
end

-- ===== from lean/Conjectures/LonelinessRationalSubspace.lean =====
section
/-! Rational coordinate subspaces and their real spans. Extending scalars
preserves dimension and coordinate-freeness, so the integer direction from
coordinate coalescence has the expected bound in the real ambient space. -/

namespace Loneliness.CoordinateSubspace

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def rationalVector : (ι → ℚ) →ₗ[ℚ] (ι → ℝ) where
  toFun x i := (x i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp [Algebra.smul_def]

omit [Fintype ι] in
@[simp] theorem rationalVector_apply (v : ι → ℚ) (i : ι) :
    rationalVector v i = (v i : ℝ) := rfl

def realSpan (E : Submodule ℚ (ι → ℚ)) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ (rationalVector '' (E : Set (ι → ℚ)))

omit [Fintype ι] in
theorem rationalVector_mem_realSpan {E : Submodule ℚ (ι → ℚ)} {v : ι → ℚ}
    (hv : v ∈ E) : rationalVector v ∈ realSpan E :=
  Submodule.subset_span ⟨v, hv, rfl⟩

omit [Fintype ι] in
theorem realSpan_eq_span_basis {κ : Type*} [Fintype κ]
    (E : Submodule ℚ (ι → ℚ)) (b : Module.Basis κ ℚ E) :
    realSpan E = Submodule.span ℝ (Set.range (fun i : κ => rationalVector (b i : ι → ℚ))) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    let u : E := ⟨v, hv⟩
    have hrepr : rationalVector v =
        ∑ i, (b.repr u i : ℝ) • rationalVector (b i : ι → ℚ) := by
      ext j
      have h := congrArg (fun x : E => (x : ι → ℚ) j) (b.sum_repr u)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h
      simp only [rationalVector_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h.symm
    rw [hrepr]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact rationalVector_mem_realSpan (b i).property

theorem finrank_realSpan (E : Submodule ℚ (ι → ℚ)) :
    Module.finrank ℝ (realSpan E) = Module.finrank ℚ E := by
  classical
  let b := Module.finBasis ℚ E
  have hQ : LinearIndependent ℚ (fun i => (b i : ι → ℚ)) :=
    b.linearIndependent.map' E.subtype (LinearMap.ker_eq_bot.mpr E.subtype_injective)
  have hR : LinearIndependent ℝ (fun i => rationalVector (b i : ι → ℚ)) := by
    have h := (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ)).mpr hQ
    convert h using 1
    funext i j
    simp [rationalVector_apply]
    all_goals try rfl
  rw [realSpan_eq_span_basis E b, finrank_span_eq_card hR]
  exact Fintype.card_fin _

omit [Fintype ι] in
theorem coordinateFree_realSpan {E : Submodule ℚ (ι → ℚ)}
    (hfree : CoordinateFree E) : CoordinateFree (realSpan E) := by
  intro i
  obtain ⟨x, hx, hxi⟩ := hfree i
  refine ⟨rationalVector x, rationalVector_mem_realSpan hx, ?_⟩
  simpa only [rationalVector_apply, ne_eq, Rat.cast_eq_zero] using hxi

omit [Fintype ι] in
theorem coordinateFree_of_realSpan {E : Submodule ℚ (ι → ℚ)}
    (hfree : CoordinateFree (realSpan E)) : CoordinateFree E := by
  intro i
  by_contra hn
  have hzero : ∀ x ∈ E, x i = 0 := by
    intro x hx
    by_contra hxi
    exact hn ⟨x, hx, hxi⟩
  have hker : realSpan E ≤ (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change (x i : ℝ) = 0
    rw [hzero x hx, Rat.cast_zero]
  obtain ⟨x, hx, hxi⟩ := hfree i
  exact hxi (hker hx)

omit [Fintype ι] in
theorem coordinateFree_realSpan_iff (E : Submodule ℚ (ι → ℚ)) :
    CoordinateFree (realSpan E) ↔ CoordinateFree E :=
  ⟨coordinateFree_of_realSpan, coordinateFree_realSpan⟩

omit [Fintype ι] in
theorem realSpan_mono {E F : Submodule ℚ (ι → ℚ)} (hEF : E ≤ F) :
    realSpan E ≤ realSpan F := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact rationalVector_mem_realSpan (hEF hx)

omit [Fintype ι] in
theorem realSpan_sup (E F : Submodule ℚ (ι → ℚ)) :
    realSpan (E ⊔ F) = realSpan E ⊔ realSpan F := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    exact Submodule.add_mem _
      ((le_sup_left : realSpan E ≤ realSpan E ⊔ realSpan F) (rationalVector_mem_realSpan hx))
      ((le_sup_right : realSpan F ≤ realSpan E ⊔ realSpan F) (rationalVector_mem_realSpan hy))
  · exact sup_le (realSpan_mono le_sup_left) (realSpan_mono le_sup_right)

omit [Fintype ι] in
theorem realSpan_span (s : Set (ι → ℚ)) :
    realSpan (Submodule.span ℚ s) = Submodule.span ℝ (rationalVector '' s) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hsub : Submodule.span ℚ s ≤
        ((Submodule.span ℝ (rationalVector '' s)).restrictScalars ℚ).comap rationalVector := by
      apply Submodule.span_le.mpr
      intro v hv
      exact Submodule.subset_span ⟨v, hv, rfl⟩
    exact hsub hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact rationalVector_mem_realSpan (Submodule.subset_span hx)

omit [Fintype ι] in
theorem realSpan_span_integer {κ : Type*} (w : κ → ι → ℤ) :
    realSpan (Submodule.span ℚ (Set.range (fun k i => (w k i : ℚ)))) =
      Submodule.span ℝ (Set.range (fun k i => (w k i : ℝ))) := by
  rw [realSpan_span, ← Set.range_comp]
  congr 2

theorem exists_integer_direction_real [Nonempty ι]
    (E : Submodule ℚ (ι → ℚ)) (hfree : CoordinateFree (realSpan E)) :
    ∃ w : ι → ℤ, (fun i => (w i : ℝ)) ∈ realSpan E ∧ (∀ i, w i ≠ 0) ∧
      Nat.card (Set.range (fun i => (w i).natAbs)) ≤
        Fintype.card ι - Module.finrank ℝ (realSpan E) + 1 := by
  obtain ⟨w, hw, hwzero, hwcard⟩ := exists_integer_direction E (coordinateFree_of_realSpan hfree)
  refine ⟨w, ?_, hwzero, ?_⟩
  · have heq : rationalVector (fun i => (w i : ℚ)) = fun i => (w i : ℝ) := by
      ext i
      simp only [rationalVector_apply, Rat.cast_intCast]
    rw [← heq]
    exact rationalVector_mem_realSpan hw
  · rwa [finrank_realSpan]

end

end Loneliness.CoordinateSubspace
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

-- ===== from lean/Conjectures/LonelinessCoalescenceValue.lean =====
section
/-! The value consequence of coordinate coalescence. The input lower bound
for lists of at most `m` distinct positive integer speeds stays explicit. -/

namespace Loneliness.CoordinateSubspace

noncomputable section

open SubspaceDensity

variable {ι : Type*} [Fintype ι]

def integerSpeeds (w : ι → ℤ) : List ℕ := by
  classical
  exact (Finset.univ.image (fun i => (w i).natAbs)).toList

theorem mem_integerSpeeds (w : ι → ℤ) (a : ℕ) :
    a ∈ integerSpeeds w ↔ ∃ i, (w i).natAbs = a := by
  classical
  simp [integerSpeeds]

theorem integerSpeeds_nodup (w : ι → ℤ) : (integerSpeeds w).Nodup := by
  classical
  exact Finset.nodup_toList _

theorem integerSpeeds_length (w : ι → ℤ) :
    (integerSpeeds w).length = Nat.card (Set.range (fun i => (w i).natAbs)) := by
  classical
  simp only [integerSpeeds, Finset.length_toList]
  exact (Nat.subtype_card _ (by simp)).symm

theorem integerSpeeds_nonempty [Nonempty ι] (w : ι → ℤ) : integerSpeeds w ≠ [] := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h
  have hi := (mem_integerSpeeds w ((w i).natAbs)).mpr ⟨i, rfl⟩
  rw [h] at hi
  exact List.not_mem_nil hi

theorem integerSpeeds_positive (w : ι → ℤ) (hw : ∀ i, w i ≠ 0) :
    ∀ a ∈ integerSpeeds w, 0 < a := by
  intro a ha
  obtain ⟨i, rfl⟩ := (mem_integerSpeeds w a).mp ha
  exact Int.natAbs_pos.mpr (hw i)

theorem distance_natAbs_mul (w : ℤ) (t : ℝ) :
    distance ((w.natAbs : ℝ) * t) = distance ((w : ℝ) * t) := by
  have habs : (w.natAbs : ℝ) = |(w : ℝ)| := by
    simp only [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  rcases le_total 0 (w : ℝ) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_mul, CriticalFamilies.distance_neg]

theorem pointClearance_integerSpeeds [Nonempty ι] (w : ι → ℤ) (t : ℝ) :
    pointClearance (t • (fun i => (w i : ℝ))) = clearance (integerSpeeds w) t := by
  apply le_antisymm
  · apply le_clearance (point_le_half _)
    intro a ha
    obtain ⟨i, rfl⟩ := (mem_integerSpeeds w a).mp ha
    rw [distance_natAbs_mul]
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using
      point_le_distance (t • (fun i => (w i : ℝ))) i
  · apply le_point
    intro i
    have hmem := (mem_integerSpeeds w ((w i).natAbs)).mpr ⟨i, rfl⟩
    have h := clearance_le_of_mem hmem t
    rw [distance_natAbs_mul] at h
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using h

theorem spaceValue_integer_line [Nonempty ι] (w : ι → ℤ) :
    spaceValue (Submodule.span ℝ {fun i => (w i : ℝ)}) = value (integerSpeeds w) := by
  apply le_antisymm
  · apply spaceValue_le
    intro x hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [pointClearance_integerSpeeds]
    exact CriticalFamilies.le_value_any _ t
  · apply value_le
    intro t ht
    rw [← pointClearance_integerSpeeds]
    apply point_le_spaceValue
    exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)

theorem spaceValue_lower_of_runner_bound [Nonempty ι]
    (E : Submodule ℚ (ι → ℚ)) (hfree : CoordinateFree (realSpan E))
    (m : ℕ) (r : ℝ)
    (hrunners : ∀ ds : List ℕ, ds ≠ [] → ds.Nodup →
      ds.length ≤ m → (∀ a ∈ ds, 0 < a) → r ≤ value ds)
    (hcard : Fintype.card ι - Module.finrank ℝ (realSpan E) + 1 ≤ m) :
    r ≤ spaceValue (realSpan E) := by
  obtain ⟨w, hw, hwzero, hwcard⟩ := exists_integer_direction_real E hfree
  have hbound := hrunners (integerSpeeds w) (integerSpeeds_nonempty w)
    (integerSpeeds_nodup w)
    (by rw [integerSpeeds_length]; exact hwcard.trans hcard)
    (integerSpeeds_positive w hwzero)
  rw [← spaceValue_integer_line] at hbound
  apply hbound.trans
  apply spaceValue_mono
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)

def LonelyRunnerBound (m : ℕ) : Prop :=
  ∀ ds : List ℕ, ds ≠ [] → ds.Nodup →
    ds.length ≤ m → (∀ a ∈ ds, 0 < a) → (1 : ℝ) / (m + 1) ≤ value ds

theorem coalescence_value_lower [Nonempty ι]
    (E : Submodule ℚ (ι → ℚ)) (hfree : CoordinateFree (realSpan E))
    (hLRC : LonelyRunnerBound (Fintype.card ι - Module.finrank ℝ (realSpan E) + 1)) :
    (1 : ℝ) / ((Fintype.card ι - Module.finrank ℝ (realSpan E) + 1 : ℕ) + 1) ≤
      spaceValue (realSpan E) :=
  spaceValue_lower_of_runner_bound E hfree _ _ hLRC le_rfl

end

end Loneliness.CoordinateSubspace
end

-- ===== from lean/Conjectures/LonelinessDistanceColoring.lean =====
section
/-! A circle character with clearance at least `1/q` gives an actual
proper `q`-coloring of the integer distance graph. -/

namespace Loneliness.DistanceColoring

def graph (ds : List ℕ) : SimpleGraph ℤ where
  Adj m n := m ≠ n ∧ (m - n).natAbs ∈ ds
  symm := ⟨by
    intro m n h
    refine ⟨h.1.symm, ?_⟩
    rw [show n - m = -(m - n) by omega, Int.natAbs_neg]
    exact h.2⟩
  loopless := ⟨by
    intro m h
    exact h.1 rfl⟩

@[simp] theorem graph_adj (ds : List ℕ) (m n : ℤ) :
    (graph ds).Adj m n ↔ m ≠ n ∧ (m - n).natAbs ∈ ds := Iff.rfl

noncomputable def phaseIndex (q : ℕ) (t : ℝ) (m : ℤ) : ℕ :=
  ⌊(q : ℝ) * Int.fract ((m : ℝ) * t)⌋₊

theorem phaseIndex_lt (q : ℕ) (hq : 0 < q) (t : ℝ) (m : ℤ) :
    phaseIndex q t m < q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply (Nat.floor_lt (mul_nonneg hqR.le (Int.fract_nonneg _))).mpr
  simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one ((m : ℝ) * t)) hqR

noncomputable def phaseColor (q : ℕ) (hq : 0 < q) (t : ℝ) (m : ℤ) : Fin q :=
  ⟨phaseIndex q t m, phaseIndex_lt q hq t m⟩

theorem same_phase_bin (q : ℕ) (hq : 0 < q) (x y : ℝ)
    (hbin : ⌊(q : ℝ) * Int.fract x⌋₊ = ⌊(q : ℝ) * Int.fract y⌋₊) :
    |Int.fract x - Int.fract y| < (1 : ℝ) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hx0 : 0 ≤ (q : ℝ) * Int.fract x := mul_nonneg hqR.le (Int.fract_nonneg x)
  have hy0 : 0 ≤ (q : ℝ) * Int.fract y := mul_nonneg hqR.le (Int.fract_nonneg y)
  have hxl := Nat.floor_le hx0
  have hyl := Nat.floor_le hy0
  have hxu := Nat.lt_floor_add_one ((q : ℝ) * Int.fract x)
  have hyu := Nat.lt_floor_add_one ((q : ℝ) * Int.fract y)
  rw [hbin] at hxl hxu
  have hxy : Int.fract x - Int.fract y < (1 : ℝ) / q := by
    apply (lt_div_iff₀ hqR).mpr
    nlinarith only [hxu, hyl]
  have hyx : Int.fract y - Int.fract x < (1 : ℝ) / q := by
    apply (lt_div_iff₀ hqR).mpr
    nlinarith only [hyu, hxl]
  exact abs_lt.mpr ⟨by linarith, hxy⟩

theorem distance_sub_le_fract (x y : ℝ) :
    distance (x - y) ≤ |Int.fract x - Int.fract y| := by
  calc
    _ ≤ |(x - y) - ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ)| := distance_le_int _ _
    _ = _ := by
      rw [Int.cast_sub]
      simp only [Int.fract]
      congr 1
      ring

noncomputable def coloring_of_clearance (ds : List ℕ) (q : ℕ) (hq : 0 < q)
    (t : ℝ) (hclearance : (1 : ℝ) / q ≤ clearance ds t) :
    (graph ds).Coloring (Fin q) :=
  SimpleGraph.Coloring.mk (phaseColor q hq t) (by
    intro m n hadj heq
    have hbin : phaseIndex q t m = phaseIndex q t n := congrArg Fin.val heq
    have hsmall := same_phase_bin q hq ((m : ℝ) * t) ((n : ℝ) * t) hbin
    have hlower := hclearance.trans (clearance_le_of_mem hadj.2 t)
    have hdist : distance (((m - n).natAbs : ℝ) * t) =
        distance ((m : ℝ) * t - (n : ℝ) * t) := by
      simpa only [Int.cast_sub, sub_mul] using
        CoordinateSubspace.distance_natAbs_mul (m - n) t
    rw [hdist] at hlower
    exact (not_lt_of_ge hlower)
      ((distance_sub_le_fract ((m : ℝ) * t) ((n : ℝ) * t)).trans_lt hsmall))

theorem colorable_of_value (ds : List ℕ) (q : ℕ) (hq : 0 < q)
    (hvalue : (1 : ℝ) / q ≤ value ds) : (graph ds).Colorable q := by
  obtain ⟨t, _, ht⟩ := value_max ds
  exact ⟨coloring_of_clearance ds q hq t (by rw [ht]; exact hvalue)⟩

theorem not_triangleFree_of_additive (ds : List ℕ) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hamem : a ∈ ds) (hbmem : b ∈ ds)
    (habmem : a + b ∈ ds) : ¬(graph ds).CliqueFree 3 := by
  have h0a : (graph ds).Adj 0 (a : ℤ) := by
    refine ⟨by omega, ?_⟩
    simpa only [zero_sub, Int.natAbs_neg, Int.natAbs_natCast] using hamem
  have h0ab : (graph ds).Adj 0 ((a + b : ℕ) : ℤ) := by
    refine ⟨by omega, ?_⟩
    simpa only [zero_sub, Int.natAbs_neg, Int.natAbs_natCast] using habmem
  have haab : (graph ds).Adj (a : ℤ) ((a + b : ℕ) : ℤ) := by
    refine ⟨by omega, ?_⟩
    rw [show (a : ℤ) - ((a + b : ℕ) : ℤ) = -(b : ℤ) by omega,
      Int.natAbs_neg, Int.natAbs_natCast]
    exact hbmem
  intro hfree
  apply hfree {0, (a : ℤ), ((a + b : ℕ) : ℤ)}
  exact SimpleGraph.is3Clique_triple_iff.mpr ⟨h0a, h0ab, haab⟩

theorem triangleFree_no_additive (ds : List ℕ) (hpositive : ∀ a ∈ ds, 0 < a)
    (hfree : (graph ds).CliqueFree 3) : ¬∃ a ∈ ds, ∃ b ∈ ds, a + b ∈ ds := by
  rintro ⟨a, ha, b, hb, hab⟩
  exact not_triangleFree_of_additive ds a b (hpositive a ha) (hpositive b hb) ha hb hab hfree

end Loneliness.DistanceColoring
end

-- ===== from lean/Conjectures/OravcovaSotakBasic.lean =====
section
/-!
# Integer distance colorings and periodic certificates

These lemmas use the actual integer distance graph already defined in
`Loneliness.DistanceColoring`. They formalize the periodic-coloring and
distance-transport parts of aadrianvv's Oravcova--Sotak proof.
-/

namespace OravcovaSotak

abbrev graph := Loneliness.DistanceColoring.graph

instance (D : List ℕ) : DecidableRel (graph D).Adj := fun m n =>
  inferInstanceAs (Decidable (m ≠ n ∧ (m-n).natAbs ∈ D))

/-- A proper coloring with a specified integer period. -/
def HasPeriod (D : List ℕ) (k p : ℕ) : Prop :=
  ∃ C : (graph D).Coloring (Fin k), Function.Periodic C (p : ℤ)

theorem graph_eq_of_mem_iff (D E : List ℕ) (h : ∀ d, d ∈ D ↔ d ∈ E) :
    graph D = graph E := by
  ext m n
  simp only [Loneliness.DistanceColoring.graph_adj, h]

theorem graph_eq_of_perm {D E : List ℕ} (h : D.Perm E) : graph D = graph E :=
  graph_eq_of_mem_iff D E (fun _ => h.mem_iff)

theorem hasPeriod_perm {D E : List ℕ} {k p : ℕ} (h : D.Perm E)
    (hp : HasPeriod D k p) : HasPeriod E k p := by
  unfold HasPeriod at *
  rwa [← graph_eq_of_perm h]

theorem colorable_perm {D E : List ℕ} {k : ℕ} (h : D.Perm E)
    (hc : (graph D).Colorable k) : (graph E).Colorable k := by
  rwa [← graph_eq_of_perm h]

theorem coloring_shift {D : List ℕ} {k : ℕ} (C : (graph D).Coloring (Fin k))
    (n d : ℤ) (hd : d.natAbs ∈ D) (hd0 : d ≠ 0) : C n ≠ C (n+d) := by
  apply C.valid
  refine ⟨by omega, ?_⟩
  simpa only [show n - (n+d) = -d by omega, Int.natAbs_neg] using hd

/-- Checking every positive forward displacement suffices for the
undirected distance graph. -/
def coloringOfForward (D : List ℕ) (k : ℕ) (c : ℤ → Fin k)
    (hc : ∀ n : ℤ, ∀ d ∈ D, 0 < d → c n ≠ c (n+(d : ℤ))) :
    (graph D).Coloring (Fin k) :=
  SimpleGraph.Coloring.mk c (by
    intro m n hadj
    let d := (m-n).natAbs
    have hd : d ∈ D := hadj.2
    have hd0 : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hadj.1)
    have habs : (d : ℤ) = |m-n| := Int.natCast_natAbs (m-n)
    by_cases hmn : m ≤ n
    · have he : n = m+(d : ℤ) := by
        rw [abs_of_nonpos (by omega)] at habs
        omega
      simpa only [← he] using hc m d hd hd0
    · have he : m = n+(d : ℤ) := by
        rw [abs_of_nonneg (by omega)] at habs
        omega
      have hh : c n ≠ c m := by simpa only [← he] using hc n d hd hd0
      exact hh.symm)

theorem hasPeriod_colorable {D : List ℕ} {k p : ℕ} (h : HasPeriod D k p) :
    (graph D).Colorable k := by
  obtain ⟨C, _⟩ := h
  exact ⟨C⟩

theorem periodic_eq_of_dvd {α : Type*} (f : ℤ → α) (p : ℤ)
    (hp : Function.Periodic f p) (a b : ℤ) (hab : p ∣ b-a) : f b = f a := by
  obtain ⟨j, hj⟩ := hab
  have he : b = a+j*p := by nlinarith only [hj]
  rw [he]
  exact (hp.int_mul j) a

/-- Replacing one positive distance by a congruent distance, up to sign,
preserves a proper periodic coloring. -/
theorem transport_extra_distance (W : List ℕ) (k p r x : ℕ)
    (hr : 0 < r) (h : HasPeriod (r :: W) k p)
    (hcong : (p : ℤ) ∣ (x : ℤ)-r ∨ (p : ℤ) ∣ (x : ℤ)+r) :
    HasPeriod (x :: W) k p := by
  obtain ⟨C, hperiod⟩ := h
  let C' : (graph (x :: W)).Coloring (Fin k) := coloringOfForward (x :: W) k C (by
    intro n d hd hdpos
    rcases List.mem_cons.mp hd with hdx | hdW
    · subst d
      rcases hcong with hpos | hneg
      · have he := periodic_eq_of_dvd C p hperiod (n+(r : ℤ)) (n+(x : ℤ))
          (by simpa using hpos)
        rw [he]
        exact coloring_shift C n r (by simp) (by omega)
      · have he := periodic_eq_of_dvd C p hperiod (n-(r : ℤ)) (n+(x : ℤ))
          (by convert hneg using 1; ring)
        rw [he]
        simpa only [sub_eq_add_neg] using coloring_shift C n (-(r : ℤ))
          (by simp) (by omega)
    · exact coloring_shift C n d (by simpa using List.mem_cons_of_mem r hdW) (by omega))
  exact ⟨C', hperiod⟩

/-- The nonnegative representative of an integer modulo a positive period. -/
def residue (p : ℕ) (x : ℤ) : ℕ := (x % (p : ℤ)).toNat

theorem residue_cast (p : ℕ) (hp : 0 < p) (x : ℤ) :
    (residue p x : ℤ) = x % (p : ℤ) := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by omega)

theorem residue_lt (p : ℕ) (hp : 0 < p) (x : ℤ) : residue p x < p := by
  have h := Int.emod_lt_of_pos x (by exact_mod_cast hp : (0 : ℤ) < p)
  rw [← residue_cast p hp x] at h
  exact_mod_cast h

theorem residue_add_nat (p : ℕ) (hp : 0 < p) (x : ℤ) (d : ℕ) :
    residue p (x+(d : ℤ)) = (residue p x+d)%p := by
  apply Int.natCast_inj.mp
  rw [residue_cast p hp, Int.natCast_emod, Nat.cast_add, residue_cast p hp]
  simp only [Int.add_emod, Int.emod_emod]

theorem residue_periodic (p : ℕ) : Function.Periodic (residue p) (p : ℤ) := by
  intro x
  simp [residue]

/-- A finite periodic word certificate. Every quantifier ranges over
the finite word or the supplied finite distance list. -/
def WordCertificate (D : List ℕ) (k p : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i : Fin p, f i.val < k) ∧
  ∀ d ∈ D, ∀ i : Fin p, f i.val ≠ f ((i.val+d)%p)

instance (D : List ℕ) (k p : ℕ) (f : ℕ → ℕ) : Decidable (WordCertificate D k p f) :=
  inferInstanceAs (Decidable ((∀ i : Fin p, f i.val < k) ∧
    ∀ d ∈ D, ∀ i : Fin p, f i.val ≠ f ((i.val+d)%p)))

theorem wordCertificate_hasPeriod (D : List ℕ) (k p : ℕ) (f : ℕ → ℕ)
    (hp : 0 < p) (hf : WordCertificate D k p f) : HasPeriod D k p := by
  let c : ℤ → Fin k := fun x => ⟨f (residue p x), hf.1 ⟨_, residue_lt p hp x⟩⟩
  let C := coloringOfForward D k c (by
    intro n d hd _hdpos he
    have he' := congrArg Fin.val he
    change f (residue p n) = f (residue p (n+(d : ℤ))) at he'
    rw [residue_add_nat p hp] at he'
    exact hf.2 d hd ⟨_, residue_lt p hp n⟩ he')
  refine ⟨C, ?_⟩
  intro x
  apply Fin.ext
  change f (residue p (x+(p : ℤ))) = f (residue p x)
  rw [residue_periodic p x]

end OravcovaSotak
end

-- ===== from lean/Conjectures/OravcovaSotakBaseChange.lean =====
section
/-! An explicit Bezout formula for the two-parameter coloring transfer.
No choice of representations of an integer is left as a hypothesis. -/

namespace OravcovaSotak

def linearValue (s t : ℤ) (f : ℤ × ℤ) : ℤ := f.1*s+f.2*t

def formDistances (F : List (ℤ × ℤ)) (s t : ℤ) : List ℕ :=
  F.map (fun f => (linearValue s t f).natAbs)

def coloringOfForms (F : List (ℤ × ℤ)) (s t : ℤ) (k : ℕ) (c : ℤ → Fin k)
    (hc : ∀ f ∈ F, ∀ n : ℤ, c n ≠ c (n+linearValue s t f)) :
    (graph (formDistances F s t)).Coloring (Fin k) :=
  SimpleGraph.Coloring.mk c (by
    intro m n hadj
    obtain ⟨f,hf,he⟩ := List.mem_map.mp hadj.2
    change (linearValue s t f).natAbs = (m-n).natAbs at he
    rcases Int.natAbs_eq_natAbs_iff.mp he.symm with hpos | hneg
    · have hm : m = n+linearValue s t f := by omega
      have hh : c n ≠ c m := by simpa only [← hm] using hc f hf n
      exact hh.symm
    · have hn : n = m+linearValue s t f := by omega
      simpa only [← hn] using hc f hf m)

theorem bezout_form_difference (s t s0 t0 a b : ℤ)
    (hbez : a*s+b*t = 1) (f : ℤ × ℤ) :
    s*t0-t*s0 ∣ (a*s0+b*t0)*linearValue s t f-linearValue s0 t0 f := by
  refine ⟨b*f.1-a*f.2, ?_⟩
  calc
    (a*s0+b*t0)*linearValue s t f-linearValue s0 t0 f =
        (a*s0+b*t0)*linearValue s t f-linearValue s0 t0 f*(a*s+b*t) := by rw [hbez, mul_one]
    _ = (s*t0-t*s0)*(b*f.1-a*f.2) := by unfold linearValue; ring

/-- A periodic coloring of the base vector transfers to any primitive
integer parameter vector at the determinant period. -/
theorem base_change (F : List (ℤ × ℤ)) (s t s0 t0 : ℤ) (k : ℕ)
    (hcop : Int.gcd s t = 1)
    (hbase : ∀ f ∈ F, linearValue s0 t0 f ≠ 0)
    (hcolor : HasPeriod (formDistances F s0 t0) k (s*t0-t*s0).natAbs) :
    HasPeriod (formDistances F s t) k (s*t0-t*s0).natAbs := by
  obtain ⟨C,hperiod⟩ := hcolor
  let a := Int.gcdA s t
  let b := Int.gcdB s t
  let h := a*s0+b*t0
  have hbez : a*s+b*t = 1 := by
    have hb := Int.gcd_eq_gcd_ab s t
    rw [hcop] at hb
    dsimp [a,b]
    simpa only [Nat.cast_one, mul_comm] using hb.symm
  let c : ℤ → Fin k := fun n => C (n*h)
  let C' := coloringOfForms F s t k c (by
    intro f hf n
    have hd := bezout_form_difference s t s0 t0 a b hbez f
    have hN : ((s*t0-t*s0).natAbs : ℤ) ∣
        h*linearValue s t f-linearValue s0 t0 f :=
      Int.natAbs_dvd_self.trans hd
    have he : C ((n+linearValue s t f)*h) = C (n*h+linearValue s0 t0 f) := by
      apply periodic_eq_of_dvd C (s*t0-t*s0).natAbs hperiod
      convert hN using 1; ring
    change C (n*h) ≠ C ((n+linearValue s t f)*h)
    rw [he]
    apply coloring_shift C (n*h) (linearValue s0 t0 f)
    · exact List.mem_map.mpr ⟨f,hf,rfl⟩
    · exact hbase f hf)
  refine ⟨C', ?_⟩
  intro n
  change C ((n+((s*t0-t*s0).natAbs : ℤ))*h) = C (n*h)
  rw [show (n+((s*t0-t*s0).natAbs : ℤ))*h =
      n*h+h*((s*t0-t*s0).natAbs : ℤ) by ring]
  exact (hperiod.int_mul h) (n*h)

end OravcovaSotak
end

-- ===== from lean/Conjectures/OravcovaSotakLoops.lean =====
section
/-! Finite words with a common boundary state concatenate, and every such
loop gives an actual periodic coloring of the integer distance graph. -/

namespace OravcovaSotak

/-- A word of length `p+w`, with equal initial and final windows of
length `w`, and all required color inequalities in that word. -/
def IsLoop (D : List ℕ) (k w p : ℕ) (u f : ℕ → ℕ) : Prop :=
  0 < p ∧
  (∀ i : Fin (p+w), f i.val < k) ∧
  (∀ d ∈ D, ∀ i : Fin (p+w), i.val+d < p+w → f i.val ≠ f (i.val+d)) ∧
  (∀ j : Fin w, f j.val = u j.val) ∧
  (∀ j : Fin w, f (p+j.val) = u j.val)

instance (D : List ℕ) (k w p : ℕ) (u f : ℕ → ℕ) : Decidable (IsLoop D k w p u f) :=
  inferInstanceAs (Decidable (0 < p ∧
    (∀ i : Fin (p+w), f i.val < k) ∧
    (∀ d ∈ D, ∀ i : Fin (p+w), i.val+d < p+w → f i.val ≠ f (i.val+d)) ∧
    (∀ j : Fin w, f j.val = u j.val) ∧
    (∀ j : Fin w, f (p+j.val) = u j.val)))

def LoopExists (D : List ℕ) (k w : ℕ) (u : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, IsLoop D k w p u f

theorem loop_step {D : List ℕ} {k w p : ℕ} {u f : ℕ → ℕ}
    (h : IsLoop D k w p u f) (j : ℕ) (hj : j < w) : f (p+j) = f j :=
  (h.2.2.2.2 ⟨j,hj⟩).trans (h.2.2.2.1 ⟨j,hj⟩).symm

theorem loop_reduce {D : List ℕ} {k w p : ℕ} {u f : ℕ → ℕ}
    (h : IsLoop D k w p u f) (i : ℕ) (hi : i < p+w) : f i = f (i%p) := by
  have hp := h.1
  induction i using Nat.strong_induction_on with
  | h i ih =>
      by_cases hip : i < p
      · rw [Nat.mod_eq_of_lt hip]
      · have hpi : p ≤ i := by omega
        have hmod : (i-p)%p = i%p := by
          conv_rhs => rw [← Nat.sub_add_cancel hpi]
          simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
        calc
          f i = f (p+(i-p)) := by congr 1; omega
          _ = f (i-p) := loop_step h (i-p) (by omega)
          _ = f ((i-p)%p) := ih (i-p) (by omega) (by omega)
          _ = f (i%p) := congrArg f hmod

theorem loop_wordCertificate {D : List ℕ} {k w p : ℕ} {u f : ℕ → ℕ}
    (hwidth : ∀ d ∈ D, d ≤ w) (h : IsLoop D k w p u f) :
    WordCertificate D k p f := by
  constructor
  · intro i
    exact h.2.1 ⟨i.val, by have := i.isLt; omega⟩
  · intro d hd i
    have hdw := hwidth d hd
    have hi := i.isLt
    have hproper := h.2.2.1 d hd ⟨i.val, by omega⟩
      (by change i.val+d < p+w; omega)
    rwa [loop_reduce h (i.val+d) (by omega)] at hproper

theorem loop_hasPeriod {D : List ℕ} {k w p : ℕ} {u f : ℕ → ℕ}
    (hwidth : ∀ d ∈ D, d ≤ w) (h : IsLoop D k w p u f) : HasPeriod D k p :=
  wordCertificate_hasPeriod D k p f h.1 (loop_wordCertificate hwidth h)

theorem loopExists_hasPeriod {D : List ℕ} {k w p : ℕ} {u : ℕ → ℕ}
    (hwidth : ∀ d ∈ D, d ≤ w) (h : LoopExists D k w u p) : HasPeriod D k p := by
  obtain ⟨f,hf⟩ := h
  exact loop_hasPeriod hwidth hf

def concatenate (p : ℕ) (f g : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < p then f i else g (i-p)

theorem concatenate_left {D : List ℕ} {k w p q : ℕ} {u f g : ℕ → ℕ}
    (hf : IsLoop D k w p u f) (hg : IsLoop D k w q u g)
    (i : ℕ) (hi : i < p+w) : concatenate p f g i = f i := by
  by_cases hip : i < p
  · simp only [concatenate, if_pos hip]
  · have hj : i-p < w := by omega
    calc
      concatenate p f g i = g (i-p) := by simp only [concatenate, if_neg hip]
      _ = u (i-p) := hg.2.2.2.1 ⟨i-p,hj⟩
      _ = f (p+(i-p)) := (hf.2.2.2.2 ⟨i-p,hj⟩).symm
      _ = f i := by congr 1; omega

theorem concatenate_right (p : ℕ) (f g : ℕ → ℕ) (i : ℕ) (hi : p ≤ i) :
    concatenate p f g i = g (i-p) := by
  simp only [concatenate, if_neg (by omega : ¬i < p)]

theorem loop_concatenate {D : List ℕ} {k w p q : ℕ} {u f g : ℕ → ℕ}
    (hwidth : ∀ d ∈ D, d ≤ w)
    (hf : IsLoop D k w p u f) (hg : IsLoop D k w q u g) :
    IsLoop D k w (p+q) u (concatenate p f g) := by
  have hp := hf.1
  have hq := hg.1
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := i.isLt
    by_cases hip : i.val < p
    · rw [concatenate_left hf hg i.val (by omega)]
      exact hf.2.1 ⟨i.val,by omega⟩
    · rw [concatenate_right p f g i.val (by omega)]
      exact hg.2.1 ⟨i.val-p,by omega⟩
  · intro d hd i hid
    have hi := i.isLt
    have hdw := hwidth d hd
    by_cases hip : i.val < p
    · rw [concatenate_left hf hg i.val (by omega),
        concatenate_left hf hg (i.val+d) (by omega)]
      exact hf.2.2.1 d hd ⟨i.val,by omega⟩
        (by change i.val+d < p+w; omega)
    · rw [concatenate_right p f g i.val (by omega),
        concatenate_right p f g (i.val+d) (by omega)]
      rw [show i.val+d-p = (i.val-p)+d by omega]
      exact hg.2.2.1 d hd ⟨i.val-p,by omega⟩
        (by change i.val-p+d < q+w; omega)
  · intro j
    rw [concatenate_left hf hg j.val (by have := j.isLt; omega)]
    exact hf.2.2.2.1 j
  · intro j
    rw [concatenate_right p f g (p+q+j.val) (by omega)]
    rw [show p+q+j.val-p = q+j.val by omega]
    exact hg.2.2.2.2 j

theorem loopExists_add {D : List ℕ} {k w p q : ℕ} {u : ℕ → ℕ}
    (hwidth : ∀ d ∈ D, d ≤ w)
    (hp : LoopExists D k w u p) (hq : LoopExists D k w u q) :
    LoopExists D k w u (p+q) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  exact ⟨concatenate p f g, loop_concatenate hwidth hf hg⟩

/-- A run of `q` consecutive available loop lengths, together with an
available loop of length `q`, supplies every subsequent period. -/
theorem loopExists_all_ge {D : List ℕ} {k w q B : ℕ} {u : ℕ → ℕ}
    (hwidth : ∀ d ∈ D, d ≤ w) (hq : 0 < q)
    (hstep : LoopExists D k w u q)
    (hbase : ∀ r : Fin q, LoopExists D k w u (B+r.val)) :
    ∀ p : ℕ, B ≤ p → LoopExists D k w u p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      intro hp
      by_cases hsmall : p < B+q
      · have hr : p-B < q := by omega
        have hh := hbase ⟨p-B,hr⟩
        simpa only [show B+(p-B) = p by omega] using hh
      · have hh := ih (p-q) (by omega) (by omega)
        have hsum := loopExists_add hwidth hh hstep
        simpa only [Nat.sub_add_cancel (by omega : q ≤ p)] using hsum

/-- All sufficiently large periods for the auxiliary distance `r` give
a coloring for every sufficiently large added distance. -/
theorem extra_distance_of_large_periods (W : List ℕ) (k r g x : ℕ)
    (hr : 0 < r) (hx : g+r < x)
    (hperiods : ∀ p : ℕ, g < p → HasPeriod (r :: W) k p) :
    (graph (x :: W)).Colorable k := by
  have hp : g < x-r := by omega
  apply hasPeriod_colorable (transport_extra_distance W k (x-r) r x hr
    (hperiods (x-r) hp) ?_)
  left
  refine ⟨1, ?_⟩
  rw [mul_one]
  exact (Int.natCast_sub (by omega : r ≤ x)).symm

end OravcovaSotak
end

-- ===== from lean/Conjectures/OravcovaSotakCertificates.lean =====
section
/-! Exact finite certificates from `results/oravcova-sotak/certificates.json`.
All finite checks are reduced by the kernel. The loop induction proves
unbounded period coverage; there is no finite cutoff in the family results. -/

namespace OravcovaSotak

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def readWord (xs : List ℕ) (i : ℕ) : ℕ := xs[i]?.getD 0

structure ColorCertificate where
  k : ℕ
  D : List ℕ
  word : List ℕ

def ColorCertificate.Valid (c : ColorCertificate) : Prop :=
  0 < c.word.length ∧ WordCertificate c.D c.k c.word.length (readWord c.word)

instance (c : ColorCertificate) : Decidable c.Valid :=
  inferInstanceAs (Decidable (0 < c.word.length ∧
    WordCertificate c.D c.k c.word.length (readWord c.word)))

theorem ColorCertificate.hasPeriod (c : ColorCertificate) (hc : c.Valid) :
    HasPeriod c.D c.k c.word.length :=
  wordCertificate_hasPeriod c.D c.k c.word.length (readWord c.word) hc.1 hc.2

def sporadicCertificates : List ColorCertificate := [
  ⟨5, [1, 3, 4, 5, 9], [0, 4, 3, 4, 3, 2, 1, 2]⟩,
  ⟨5, [1, 3, 4, 5, 18], [0, 3, 1, 2, 1, 4, 0, 3, 0, 2, 1, 2, 4, 3]⟩,
  ⟨5, [1, 3, 4, 5, 11], [0, 4, 3, 4, 3, 2, 1, 2]⟩,
  ⟨5, [1, 7, 8, 9, 15], [0, 3, 4, 3, 1, 3, 1, 2, 1, 2, 0, 2, 0, 4]⟩,
  ⟨5, [2, 5, 7, 8, 9], [0, 4, 4, 3, 3, 4, 2, 3, 1, 2, 2, 1, 1, 0]⟩,
  ⟨5, [2, 3, 5, 8, 19], [0, 0, 2, 3, 1, 4, 2, 0, 1, 3, 3, 0, 2, 2, 1, 1, 3]⟩,
  ⟨5, [3, 5, 8, 9, 13], [0, 2, 4, 3, 4, 3, 4, 3, 2, 1, 0, 1, 0, 1]⟩,
  ⟨5, [3, 5, 8, 11, 13], [0, 2, 4, 3, 4, 3, 4, 3, 2, 1, 0, 1, 0, 1]⟩,
  ⟨5, [1, 3, 4, 5, 27], [0, 4, 3, 4, 3, 2, 1, 2]⟩,
  ⟨5, [1, 4, 5, 6, 27], [0, 4, 3, 4, 3, 2, 1, 2, 1, 0, 4, 3, 4, 3, 2, 1, 2, 1, 0, 4, 3, 4, 3, 2, 1, 2, 0, 1]⟩,
  ⟨6, [1, 2, 5, 6, 7, 8], [0, 5, 4, 3, 5, 4, 3, 2, 1, 0, 2, 1]⟩,
  ⟨6, [2, 5, 6, 8, 10, 11], [0, 5, 4, 3, 5, 4, 3, 2, 1, 0, 2, 1]⟩,
  ⟨6, [1, 4, 5, 6, 7, 22], [0, 5, 4, 3, 5, 4, 3, 2, 1, 0, 2, 1]⟩,
  ⟨6, [1, 2, 3, 5, 8, 18], [0, 5, 4, 3, 2, 5, 4, 3, 2, 1]⟩,
  ⟨6, [2, 3, 5, 6, 8, 11], [0, 0, 1, 3, 3, 2, 5, 5, 4, 2, 0, 1, 4, 3, 0, 1, 5, 3, 2, 2, 5, 4, 4]⟩,
  ⟨6, [2, 5, 6, 7, 8, 11], [0, 5, 4, 3, 5, 4, 3, 2, 1, 0, 2, 1]⟩,
  ⟨6, [1, 3, 4, 5, 18, 46], [0, 5, 4, 5, 4, 3, 2, 3, 2, 5, 4, 1, 0, 3]⟩,
  ⟨6, [1, 3, 4, 5, 7, 24], [0, 5, 4, 5, 4, 3, 2, 3, 2, 1]⟩,
  ⟨6, [1, 4, 5, 6, 7, 33], [0, 5, 4, 5, 4, 3, 2, 3, 2, 1]⟩,
  ⟨7, [1, 2, 3, 4, 5, 7, 18], [0, 1, 2, 3, 4, 6, 0, 1, 2, 5, 4, 3, 0, 6, 2, 1, 4, 3, 5, 6]⟩,
  ⟨7, [1, 2, 3, 4, 5, 7, 24], [0, 1, 2, 3, 4, 6, 0, 1, 2, 5, 4, 3, 0, 6, 2, 1, 4, 3, 5, 6]⟩,
  ⟨7, [1, 2, 5, 6, 7, 8, 39], [0, 6, 5, 4, 6, 5, 4, 3, 2, 1, 3, 2, 1, 6, 5, 4, 6, 5, 4, 3, 2, 1, 3, 2, 1]⟩,
  ⟨7, [1, 3, 4, 5, 6, 7, 11], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2]⟩,
  ⟨7, [1, 3, 4, 5, 6, 9, 28], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2, 1, 2]⟩,
  ⟨7, [1, 3, 4, 5, 7, 11, 12], [0, 6, 5, 6, 5, 4, 3, 4]⟩,
  ⟨7, [1, 3, 4, 5, 7, 11, 18], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2, 1, 2]⟩,
  ⟨7, [1, 3, 4, 5, 7, 11, 24], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2]⟩,
  ⟨7, [1, 3, 4, 5, 7, 11, 30], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2, 1, 2]⟩,
  ⟨7, [1, 3, 4, 5, 7, 11, 36], [0, 6, 5, 6, 5, 4, 3, 4]⟩,
  ⟨7, [1, 3, 4, 5, 7, 13, 18], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2, 1, 2]⟩,
  ⟨7, [1, 3, 4, 5, 7, 24, 71], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2]⟩,
  ⟨7, [1, 3, 4, 5, 13, 14, 18], [0, 6, 5, 6, 5, 4, 3, 4, 3, 6, 5, 6, 5, 4, 3, 4, 3]⟩,
  ⟨7, [1, 4, 5, 6, 7, 10, 11], [0, 6, 5, 4, 6, 5, 4, 3, 2, 1, 3, 2]⟩,
  ⟨7, [1, 4, 5, 6, 7, 11, 13], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2]⟩,
  ⟨7, [1, 4, 5, 6, 7, 11, 16], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2]⟩,
  ⟨7, [1, 4, 5, 6, 7, 11, 23], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2]⟩,
  ⟨7, [1, 4, 5, 6, 7, 11, 26], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2]⟩,
  ⟨7, [1, 4, 5, 6, 7, 11, 29], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2]⟩,
  ⟨7, [1, 4, 5, 6, 7, 11, 39], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2]⟩,
  ⟨7, [1, 4, 5, 6, 7, 11, 52], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2, 1, 2]⟩,
  ⟨7, [1, 4, 5, 6, 7, 11, 65], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2]⟩,
  ⟨7, [1, 5, 6, 11, 16, 17, 112], [0, 6, 5, 6, 5, 4, 3, 4, 3, 2, 1, 2]⟩,
  ⟨7, [2, 6, 7, 8, 10, 13, 14], [0, 6, 5, 4, 6, 5, 4, 3, 2, 1, 3, 2]⟩,
  ⟨7, [2, 7, 9, 11, 12, 13, 20], [0, 6, 6, 5, 5, 6, 4, 5, 3, 4, 4, 3, 3, 2, 2, 1, 1, 2]⟩,
  ⟨7, [2, 7, 9, 11, 13, 20, 54], [0, 6, 6, 5, 5, 6, 6, 5, 5, 4, 4, 3, 3, 4, 4, 3, 3, 2, 2, 1, 1, 2]⟩,
  ⟨8, [1, 2, 3, 4, 5, 7, 18, 40], [0, 7, 6, 5, 4, 3, 2, 7, 6, 5, 4, 3, 2, 1]⟩,
  ⟨8, [1, 2, 3, 4, 5, 7, 18, 80], [0, 7, 6, 5, 4, 3, 2, 7, 6, 5, 4, 3, 2, 1]⟩,
  ⟨8, [1, 2, 5, 6, 7, 8, 11, 13], [0, 7, 6, 5, 7, 6, 5, 4, 3, 2, 4, 3]⟩,
  ⟨8, [1, 3, 4, 5, 6, 7, 11, 32], [0, 7, 6, 7, 6, 5, 4, 5, 4, 3, 2, 3]⟩,
  ⟨8, [1, 3, 4, 5, 7, 11, 12, 32], [0, 7, 6, 5, 4, 3, 2, 7, 6, 5, 4, 3, 2, 1]⟩,
  ⟨8, [1, 3, 4, 5, 7, 11, 13, 24], [0, 7, 6, 7, 6, 5, 4, 5, 4, 3]⟩,
  ⟨8, [1, 3, 4, 5, 7, 11, 18, 32], [0, 7, 6, 7, 6, 5, 4, 5, 4, 3, 2, 3]⟩,
  ⟨8, [1, 3, 4, 5, 7, 11, 24, 62], [0, 7, 6, 7, 6, 5, 4, 5, 4, 3, 2, 3, 2, 1]⟩,
  ⟨8, [1, 3, 4, 5, 7, 11, 30, 56], [0, 7, 6, 7, 6, 5, 4, 5, 4, 3, 2, 3]⟩,
  ⟨8, [1, 3, 4, 5, 7, 13, 18, 40], [0, 7, 6, 7, 6, 5, 4, 5, 4, 3, 2, 3]⟩,
  ⟨8, [1, 3, 4, 5, 7, 13, 24, 29], [0, 7, 6, 7, 6, 5, 4, 5, 4, 3]⟩,
  ⟨8, [1, 4, 5, 6, 7, 10, 11, 32], [0, 7, 6, 5, 7, 6, 5, 4, 3, 2, 4, 3]⟩,
  ⟨8, [1, 4, 5, 6, 7, 11, 23, 32], [0, 7, 6, 7, 6, 5, 4, 5, 4, 3, 2, 3]⟩,
  ⟨8, [1, 4, 5, 6, 7, 11, 26, 32], [0, 7, 6, 5, 7, 6, 5, 4, 3, 2, 4, 3]⟩,
  ⟨8, [1, 4, 5, 6, 7, 11, 32, 36], [0, 7, 6, 7, 6, 5, 4, 5, 4, 3, 2, 3, 2, 1]⟩,
  ⟨8, [1, 5, 6, 7, 8, 11, 13, 19], [0, 7, 6, 7, 6, 5, 4, 5, 4, 3, 2, 3]⟩,
  ⟨8, [1, 5, 6, 7, 8, 11, 13, 21], [0, 7, 6, 7, 6, 5, 4, 5, 4, 3, 2, 3]⟩]

theorem sporadicCertificates_valid : ∀ c ∈ sporadicCertificates, c.Valid := by
  decide +kernel

def sporadic5 : List (List ℕ) := [
  [1, 3, 4, 5, 9],
  [1, 2, 3, 5, 8],
  [1, 3, 4, 5, 18],
  [1, 4, 5, 6, 7],
  [1, 3, 4, 5, 11],
  [1, 7, 8, 9, 15],
  [2, 5, 7, 8, 9],
  [2, 3, 5, 8, 19],
  [3, 5, 8, 9, 13],
  [3, 5, 8, 11, 13],
  [1, 3, 4, 5, 27],
  [1, 4, 5, 6, 27]]

def sporadic6 : List (List ℕ) := [
  [1, 2, 5, 6, 7, 8],
  [2, 5, 6, 8, 10, 11],
  [1, 4, 5, 6, 7, 22],
  [1, 2, 3, 5, 8, 18],
  [2, 3, 5, 6, 8, 11],
  [2, 5, 6, 7, 8, 11],
  [1, 3, 4, 5, 18, 46],
  [1, 3, 4, 5, 7, 24],
  [1, 4, 5, 6, 7, 33]]

def sporadic7 : List (List ℕ) := [
  [1, 2, 3, 4, 5, 7, 12],
  [1, 2, 3, 4, 5, 7, 18],
  [1, 2, 3, 4, 5, 7, 24],
  [1, 2, 5, 6, 7, 8, 39],
  [1, 3, 4, 5, 6, 7, 11],
  [1, 3, 4, 5, 6, 9, 28],
  [1, 3, 4, 5, 7, 11, 12],
  [1, 3, 4, 5, 7, 11, 18],
  [1, 3, 4, 5, 7, 11, 24],
  [1, 3, 4, 5, 7, 11, 30],
  [1, 3, 4, 5, 7, 11, 36],
  [1, 3, 4, 5, 7, 13, 18],
  [1, 3, 4, 5, 7, 24, 71],
  [1, 3, 4, 5, 13, 14, 18],
  [1, 4, 5, 6, 7, 10, 11],
  [1, 4, 5, 6, 7, 11, 13],
  [1, 4, 5, 6, 7, 11, 16],
  [1, 4, 5, 6, 7, 11, 23],
  [1, 4, 5, 6, 7, 11, 26],
  [1, 4, 5, 6, 7, 11, 29],
  [1, 4, 5, 6, 7, 11, 39],
  [1, 4, 5, 6, 7, 11, 52],
  [1, 4, 5, 6, 7, 11, 65],
  [1, 5, 6, 11, 16, 17, 112],
  [2, 6, 7, 8, 10, 13, 14],
  [2, 7, 9, 11, 12, 13, 20],
  [2, 7, 9, 11, 13, 20, 54]]

def sporadic8 : List (List ℕ) := [
  [1, 2, 3, 4, 5, 7, 18, 40],
  [1, 2, 3, 4, 5, 7, 18, 80],
  [1, 2, 5, 6, 7, 8, 11, 13],
  [1, 3, 4, 5, 6, 7, 11, 32],
  [1, 3, 4, 5, 7, 11, 12, 32],
  [1, 3, 4, 5, 7, 11, 13, 24],
  [1, 3, 4, 5, 7, 11, 18, 32],
  [1, 3, 4, 5, 7, 11, 24, 62],
  [1, 3, 4, 5, 7, 11, 30, 56],
  [1, 3, 4, 5, 7, 13, 18, 40],
  [1, 3, 4, 5, 7, 13, 24, 29],
  [1, 4, 5, 6, 7, 10, 11, 32],
  [1, 4, 5, 6, 7, 11, 23, 32],
  [1, 4, 5, 6, 7, 11, 26, 32],
  [1, 4, 5, 6, 7, 11, 32, 36],
  [1, 5, 6, 7, 8, 11, 13, 19],
  [1, 5, 6, 7, 8, 11, 13, 21]]


def sporadicSets (k : ℕ) : List (List ℕ) :=
  match k with
  | 5 => sporadic5
  | 6 => sporadic6
  | 7 => sporadic7
  | 8 => sporadic8
  | _ => []

def Exceptional (k : ℕ) (D : List ℕ) : Prop :=
  (k = 5 ∧ (D = [1,2,3,5,8] ∨ D = [1,4,5,6,7])) ∨
  (k = 7 ∧ D = [1,2,3,4,5,7,12])

instance (k : ℕ) (D : List ℕ) : Decidable (Exceptional k D) :=
  inferInstanceAs (Decidable ((k = 5 ∧ (D = [1,2,3,5,8] ∨ D = [1,4,5,6,7])) ∨
    (k = 7 ∧ D = [1,2,3,4,5,7,12])))

theorem sporadic_covered : ∀ k ∈ [5,6,7,8], ∀ D ∈ sporadicSets k,
    Exceptional k D ∨ ∃ c ∈ sporadicCertificates, c.k = k ∧ c.D = D := by
  decide +kernel

theorem sporadic_colorable (k : ℕ) (hk : k ∈ [5,6,7,8]) (D : List ℕ)
    (hD : D ∈ sporadicSets k) (h : ¬Exceptional k D) :
    (graph D).Colorable k := by
  rcases sporadic_covered k hk D hD with he | ⟨c,hc,hk',hD'⟩
  · exact False.elim (h he)
  · have hp := c.hasPeriod (sporadicCertificates_valid c hc)
    rw [hk',hD'] at hp
    exact hasPeriod_colorable hp

def A5_distances : List ℕ := [15, 1, 3, 4, 7]
def A5_state : ℕ → ℕ := readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4]
theorem A5_width : ∀ d ∈ A5_distances, d ≤ 15 := by decide +kernel

theorem A5_loop_16 : LoopExists A5_distances 5 15 A5_state 16 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_19 : LoopExists A5_distances 5 15 A5_state 19 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 3, 1, 0, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_24 : LoopExists A5_distances 5 15 A5_state 24 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 1, 0, 2, 0, 2, 4, 1, 4, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_27 : LoopExists A5_distances 5 15 A5_state 27 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 3, 1, 2, 1, 2, 4, 3, 4, 3, 1, 0, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_30 : LoopExists A5_distances 5 15 A5_state 30 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 3, 1, 2, 1, 2, 4, 3, 0, 3, 0, 2, 4, 1, 4, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_33 : LoopExists A5_distances 5 15 A5_state 33 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 3, 1, 0, 1, 0, 2, 3, 2, 3, 1, 0, 4, 0, 2, 3, 1, 4, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_34 : LoopExists A5_distances 5 15 A5_state 34 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 1, 0, 2, 0, 2, 4, 1, 4, 1, 0, 3, 0, 2, 4, 2, 3, 1, 0, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_36 : LoopExists A5_distances 5 15 A5_state 36 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 3, 0, 2, 0, 1, 4, 1, 4, 2, 3, 2, 0, 1, 0, 1, 4, 2, 4, 3, 0, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_37 : LoopExists A5_distances 5 15 A5_state 37 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 3, 1, 2, 1, 0, 4, 0, 2, 3, 1, 3, 1, 0, 2, 0, 4, 3, 4, 3, 1, 0, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_41 : LoopExists A5_distances 5 15 A5_state 41 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 3, 1, 2, 1, 2, 4, 3, 4, 3, 1, 2, 1, 0, 4, 3, 2, 3, 1, 0, 4, 0, 2, 3, 1, 4, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_42 : LoopExists A5_distances 5 15 A5_state 42 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 1, 0, 2, 0, 2, 4, 1, 4, 1, 0, 2, 0, 2, 4, 1, 3, 1, 0, 2, 4, 2, 3, 0, 3, 1, 4, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_44 : LoopExists A5_distances 5 15 A5_state 44 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 1, 0, 2, 0, 2, 4, 1, 4, 3, 0, 2, 0, 1, 4, 1, 4, 2, 3, 2, 0, 1, 0, 1, 4, 2, 4, 3, 0, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_45 : LoopExists A5_distances 5 15 A5_state 45 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 3, 1, 0, 1, 0, 2, 3, 4, 3, 4, 0, 1, 0, 1, 3, 2, 3, 2, 4, 1, 4, 1, 0, 2, 0, 2, 4, 3, 4, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_loop_47 : LoopExists A5_distances 5 15 A5_state 47 := by
  refine ⟨readWord [0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4, 3, 1, 2, 1, 0, 4, 0, 2, 3, 1, 3, 4, 0, 2, 0, 1, 4, 1, 3, 2, 3, 2, 4, 1, 0, 1, 0, 2, 4, 3, 4, 1, 0, 2, 3, 2, 4, 1, 4, 3, 0, 2, 1, 2, 4, 3, 4], ?_⟩
  decide +kernel

theorem A5_all_large_loops : ∀ p : ℕ, 40 ≤ p →
    LoopExists A5_distances 5 15 A5_state p := by
  apply loopExists_all_ge A5_width (by decide : 0 < 16) A5_loop_16
  intro r
  fin_cases r
  · exact (loopExists_add (p := 24) (q := 16) A5_width A5_loop_24 A5_loop_16)
  · exact A5_loop_41
  · exact A5_loop_42
  · exact (loopExists_add (p := 27) (q := 16) A5_width A5_loop_27 A5_loop_16)
  · exact A5_loop_44
  · exact A5_loop_45
  · exact (loopExists_add (p := 30) (q := 16) A5_width A5_loop_30 A5_loop_16)
  · exact A5_loop_47
  · exact (loopExists_add (p := 32) (q := 16) A5_width (loopExists_add (p := 16) (q := 16) A5_width A5_loop_16 A5_loop_16) A5_loop_16)
  · exact (loopExists_add (p := 33) (q := 16) A5_width A5_loop_33 A5_loop_16)
  · exact (loopExists_add (p := 34) (q := 16) A5_width A5_loop_34 A5_loop_16)
  · exact (loopExists_add (p := 35) (q := 16) A5_width (loopExists_add (p := 19) (q := 16) A5_width A5_loop_19 A5_loop_16) A5_loop_16)
  · exact (loopExists_add (p := 36) (q := 16) A5_width A5_loop_36 A5_loop_16)
  · exact (loopExists_add (p := 37) (q := 16) A5_width A5_loop_37 A5_loop_16)
  · exact (loopExists_add (p := 38) (q := 16) A5_width (loopExists_add (p := 19) (q := 19) A5_width A5_loop_19 A5_loop_19) A5_loop_16)
  · exact (loopExists_add (p := 36) (q := 19) A5_width A5_loop_36 A5_loop_19)

theorem A5_all_large_periods (p : ℕ) (hp : 40 ≤ p) :
    HasPeriod A5_distances 5 p :=
  loopExists_hasPeriod A5_width (A5_all_large_loops p hp)

theorem A5_direct_5 : HasPeriod [5, 1, 3, 4, 7] 5 8 := by
  apply wordCertificate_hasPeriod [5, 1, 3, 4, 7] 5 8 (readWord [0, 4, 3, 4, 3, 2, 1, 2]) (by decide)
  decide +kernel

theorem A5_direct_10 : HasPeriod [10, 1, 3, 4, 7] 5 14 := by
  apply wordCertificate_hasPeriod [10, 1, 3, 4, 7] 5 14 (readWord [0, 3, 0, 2, 4, 1, 3, 1, 0, 2, 4, 2, 4, 1]) (by decide)
  decide +kernel

theorem A5_small (s : Fin 11) (hs : 0 < s.val) :
    (graph (5*s.val :: [1, 3, 4, 7])).Colorable 5 := by
  fin_cases s
  · exact (Nat.lt_irrefl 0 hs).elim
  · exact hasPeriod_colorable A5_direct_5
  · exact hasPeriod_colorable A5_direct_10
  · exact hasPeriod_colorable (transport_extra_distance [1, 3, 4, 7] 5 30 15 15
      (by decide) (loopExists_hasPeriod A5_width A5_loop_30) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 3, 4, 7] 5 35 15 20
      (by decide) (loopExists_hasPeriod A5_width (loopExists_add (p := 19) (q := 16) A5_width A5_loop_19 A5_loop_16)) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 3, 4, 7] 5 40 15 25
      (by decide) (loopExists_hasPeriod A5_width (loopExists_add (p := 24) (q := 16) A5_width A5_loop_24 A5_loop_16)) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 3, 4, 7] 5 45 15 30
      (by decide) (loopExists_hasPeriod A5_width A5_loop_45) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 3, 4, 7] 5 50 15 35
      (by decide) (loopExists_hasPeriod A5_width (loopExists_add (p := 34) (q := 16) A5_width A5_loop_34 A5_loop_16)) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 3, 4, 7] 5 55 15 40
      (by decide) (loopExists_hasPeriod A5_width (loopExists_add (p := 36) (q := 19) A5_width A5_loop_36 A5_loop_19)) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 3, 4, 7] 5 30 15 45
      (by decide) (loopExists_hasPeriod A5_width A5_loop_30) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 3, 4, 7] 5 35 15 50
      (by decide) (loopExists_hasPeriod A5_width (loopExists_add (p := 19) (q := 16) A5_width A5_loop_19 A5_loop_16)) (by decide +kernel))

theorem A5_family (s : ℕ) (hs : 0 < s) :
    (graph (5*s :: [1, 3, 4, 7])).Colorable 5 := by
  by_cases h : 54 < 5*s
  · apply extra_distance_of_large_periods [1, 3, 4, 7] 5 15 39 (5*s) (by decide) h
    intro p hp
    exact A5_all_large_periods p (by omega)
  · exact A5_small ⟨s,by omega⟩ hs

def A6_distances : List ℕ := [7, 1, 3, 4, 5, 9]
def A6_state : ℕ → ℕ := readWord [0, 3, 2, 3, 4, 5, 4, 5, 0]
theorem A6_width : ∀ d ∈ A6_distances, d ≤ 9 := by decide +kernel

theorem A6_loop_8 : LoopExists A6_distances 6 9 A6_state 8 := by
  refine ⟨readWord [0, 3, 2, 3, 4, 5, 4, 5, 0, 3, 2, 3, 4, 5, 4, 5, 0], ?_⟩
  decide +kernel

theorem A6_loop_10 : LoopExists A6_distances 6 9 A6_state 10 := by
  refine ⟨readWord [0, 3, 2, 3, 4, 5, 4, 5, 0, 1, 0, 3, 2, 3, 4, 5, 4, 5, 0], ?_⟩
  decide +kernel

theorem A6_loop_14 : LoopExists A6_distances 6 9 A6_state 14 := by
  refine ⟨readWord [0, 3, 2, 3, 4, 5, 4, 5, 0, 1, 2, 1, 4, 5, 0, 3, 2, 3, 4, 5, 4, 5, 0], ?_⟩
  decide +kernel

theorem A6_loop_21 : LoopExists A6_distances 6 9 A6_state 21 := by
  refine ⟨readWord [0, 3, 2, 3, 4, 5, 4, 5, 0, 1, 0, 1, 4, 2, 3, 2, 3, 1, 5, 1, 5, 0, 3, 2, 3, 4, 5, 4, 5, 0], ?_⟩
  decide +kernel

theorem A6_loop_23 : LoopExists A6_distances 6 9 A6_state 23 := by
  refine ⟨readWord [0, 3, 2, 3, 4, 5, 4, 5, 0, 1, 0, 1, 4, 2, 4, 2, 3, 1, 3, 1, 5, 0, 5, 0, 3, 2, 3, 4, 5, 4, 5, 0], ?_⟩
  decide +kernel

theorem A6_loop_27 : LoopExists A6_distances 6 9 A6_state 27 := by
  refine ⟨readWord [0, 3, 2, 3, 4, 5, 4, 5, 0, 1, 0, 1, 4, 2, 3, 2, 0, 1, 5, 1, 3, 2, 3, 4, 5, 4, 5, 0, 3, 2, 3, 4, 5, 4, 5, 0], ?_⟩
  decide +kernel

theorem A6_all_large_loops : ∀ p : ℕ, 26 ≤ p →
    LoopExists A6_distances 6 9 A6_state p := by
  apply loopExists_all_ge A6_width (by decide : 0 < 8) A6_loop_8
  intro r
  fin_cases r
  · exact (loopExists_add (p := 18) (q := 8) A6_width (loopExists_add (p := 10) (q := 8) A6_width A6_loop_10 A6_loop_8) A6_loop_8)
  · exact A6_loop_27
  · exact (loopExists_add (p := 20) (q := 8) A6_width (loopExists_add (p := 10) (q := 10) A6_width A6_loop_10 A6_loop_10) A6_loop_8)
  · exact (loopExists_add (p := 21) (q := 8) A6_width A6_loop_21 A6_loop_8)
  · exact (loopExists_add (p := 22) (q := 8) A6_width (loopExists_add (p := 14) (q := 8) A6_width A6_loop_14 A6_loop_8) A6_loop_8)
  · exact (loopExists_add (p := 23) (q := 8) A6_width A6_loop_23 A6_loop_8)
  · exact (loopExists_add (p := 24) (q := 8) A6_width (loopExists_add (p := 16) (q := 8) A6_width (loopExists_add (p := 8) (q := 8) A6_width A6_loop_8 A6_loop_8) A6_loop_8) A6_loop_8)
  · exact (loopExists_add (p := 23) (q := 10) A6_width A6_loop_23 A6_loop_10)

theorem A6_all_large_periods (p : ℕ) (hp : 26 ≤ p) :
    HasPeriod A6_distances 6 p :=
  loopExists_hasPeriod A6_width (A6_all_large_loops p hp)

theorem A6_direct_6 : HasPeriod [6, 1, 3, 4, 5, 9] 6 10 := by
  apply wordCertificate_hasPeriod [6, 1, 3, 4, 5, 9] 6 10 (readWord [0, 5, 4, 5, 4, 3, 2, 3, 2, 1]) (by decide)
  decide +kernel

theorem A6_direct_12 : HasPeriod [12, 1, 3, 4, 5, 9] 6 8 := by
  apply wordCertificate_hasPeriod [12, 1, 3, 4, 5, 9] 6 8 (readWord [0, 5, 4, 5, 4, 3, 2, 3]) (by decide)
  decide +kernel

theorem A6_direct_18 : HasPeriod [18, 1, 3, 4, 5, 9] 6 12 := by
  apply wordCertificate_hasPeriod [18, 1, 3, 4, 5, 9] 6 12 (readWord [0, 5, 4, 5, 4, 3, 2, 3, 2, 1, 0, 1]) (by decide)
  decide +kernel

theorem A6_small (s : Fin 6) (hs : 0 < s.val) :
    (graph (6*s.val :: [1, 3, 4, 5, 9])).Colorable 6 := by
  fin_cases s
  · exact (Nat.lt_irrefl 0 hs).elim
  · exact hasPeriod_colorable A6_direct_6
  · exact hasPeriod_colorable A6_direct_12
  · exact hasPeriod_colorable A6_direct_18
  · exact hasPeriod_colorable (transport_extra_distance [1, 3, 4, 5, 9] 6 31 7 24
      (by decide) (loopExists_hasPeriod A6_width (loopExists_add (p := 23) (q := 8) A6_width A6_loop_23 A6_loop_8)) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 3, 4, 5, 9] 6 23 7 30
      (by decide) (loopExists_hasPeriod A6_width A6_loop_23) (by decide +kernel))

theorem A6_family (s : ℕ) (hs : 0 < s) :
    (graph (6*s :: [1, 3, 4, 5, 9])).Colorable 6 := by
  by_cases h : 32 < 6*s
  · apply extra_distance_of_large_periods [1, 3, 4, 5, 9] 6 7 25 (6*s) (by decide) h
    intro p hp
    exact A6_all_large_periods p (by omega)
  · exact A6_small ⟨s,by omega⟩ hs

def W2_distances : List ℕ := [10, 1, 2, 3, 4, 5, 7, 12]
def W2_state : ℕ → ℕ := readWord [0, 5, 6, 7, 1, 2, 3, 4, 0, 5, 6, 7]
theorem W2_width : ∀ d ∈ W2_distances, d ≤ 12 := by decide +kernel

theorem W2_loop_8 : LoopExists W2_distances 8 12 W2_state 8 := by
  refine ⟨readWord [0, 5, 6, 7, 1, 2, 3, 4, 0, 5, 6, 7, 1, 2, 3, 4, 0, 5, 6, 7], ?_⟩
  decide +kernel

theorem W2_loop_14 : LoopExists W2_distances 8 12 W2_state 14 := by
  refine ⟨readWord [0, 5, 6, 7, 1, 2, 3, 4, 0, 5, 6, 7, 1, 2, 0, 5, 6, 7, 1, 2, 3, 4, 0, 5, 6, 7], ?_⟩
  decide +kernel

theorem W2_loop_23 : LoopExists W2_distances 8 12 W2_state 23 := by
  refine ⟨readWord [0, 5, 6, 7, 1, 2, 3, 4, 0, 5, 6, 7, 3, 1, 2, 4, 6, 0, 5, 1, 7, 4, 2, 0, 5, 6, 7, 1, 2, 3, 4, 0, 5, 6, 7], ?_⟩
  decide +kernel

theorem W2_loop_43 : LoopExists W2_distances 8 12 W2_state 43 := by
  refine ⟨readWord [0, 5, 6, 7, 1, 2, 3, 4, 0, 5, 6, 7, 1, 4, 2, 5, 6, 7, 1, 0, 2, 3, 4, 5, 6, 0, 7, 1, 4, 5, 6, 2, 7, 1, 0, 3, 4, 2, 5, 6, 7, 3, 4, 0, 5, 6, 7, 1, 2, 3, 4, 0, 5, 6, 7], ?_⟩
  decide +kernel

theorem W2_all_large_loops : ∀ p : ℕ, 50 ≤ p →
    LoopExists W2_distances 8 12 W2_state p := by
  apply loopExists_all_ge W2_width (by decide : 0 < 8) W2_loop_8
  intro r
  fin_cases r
  · exact (loopExists_add (p := 42) (q := 8) W2_width (loopExists_add (p := 28) (q := 14) W2_width (loopExists_add (p := 14) (q := 14) W2_width W2_loop_14 W2_loop_14) W2_loop_14) W2_loop_8)
  · exact (loopExists_add (p := 43) (q := 8) W2_width W2_loop_43 W2_loop_8)
  · exact (loopExists_add (p := 44) (q := 8) W2_width (loopExists_add (p := 36) (q := 8) W2_width (loopExists_add (p := 28) (q := 8) W2_width (loopExists_add (p := 14) (q := 14) W2_width W2_loop_14 W2_loop_14) W2_loop_8) W2_loop_8) W2_loop_8)
  · exact (loopExists_add (p := 45) (q := 8) W2_width (loopExists_add (p := 37) (q := 8) W2_width (loopExists_add (p := 23) (q := 14) W2_width W2_loop_23 W2_loop_14) W2_loop_8) W2_loop_8)
  · exact (loopExists_add (p := 46) (q := 8) W2_width (loopExists_add (p := 38) (q := 8) W2_width (loopExists_add (p := 30) (q := 8) W2_width (loopExists_add (p := 22) (q := 8) W2_width (loopExists_add (p := 14) (q := 8) W2_width W2_loop_14 W2_loop_8) W2_loop_8) W2_loop_8) W2_loop_8) W2_loop_8)
  · exact (loopExists_add (p := 47) (q := 8) W2_width (loopExists_add (p := 39) (q := 8) W2_width (loopExists_add (p := 31) (q := 8) W2_width (loopExists_add (p := 23) (q := 8) W2_width W2_loop_23 W2_loop_8) W2_loop_8) W2_loop_8) W2_loop_8)
  · exact (loopExists_add (p := 48) (q := 8) W2_width (loopExists_add (p := 40) (q := 8) W2_width (loopExists_add (p := 32) (q := 8) W2_width (loopExists_add (p := 24) (q := 8) W2_width (loopExists_add (p := 16) (q := 8) W2_width (loopExists_add (p := 8) (q := 8) W2_width W2_loop_8 W2_loop_8) W2_loop_8) W2_loop_8) W2_loop_8) W2_loop_8) W2_loop_8)
  · exact (loopExists_add (p := 43) (q := 14) W2_width W2_loop_43 W2_loop_14)

theorem W2_all_large_periods (p : ℕ) (hp : 50 ≤ p) :
    HasPeriod W2_distances 8 p :=
  loopExists_hasPeriod W2_width (W2_all_large_loops p hp)

theorem W2_direct_8 : HasPeriod [8, 1, 2, 3, 4, 5, 7, 12] 8 16 := by
  apply wordCertificate_hasPeriod [8, 1, 2, 3, 4, 5, 7, 12] 8 16 (readWord [0, 2, 5, 1, 6, 3, 0, 2, 4, 7, 6, 3, 5, 1, 4, 7]) (by decide)
  decide +kernel

theorem W2_direct_16 : HasPeriod [16, 1, 2, 3, 4, 5, 7, 12] 8 14 := by
  apply wordCertificate_hasPeriod [16, 1, 2, 3, 4, 5, 7, 12] 8 14 (readWord [0, 7, 6, 5, 4, 3, 2, 7, 6, 5, 4, 3, 2, 1]) (by decide)
  decide +kernel

theorem W2_small (s : Fin 8) (hs : 0 < s.val) :
    (graph (8*s.val :: [1, 2, 3, 4, 5, 7, 12])).Colorable 8 := by
  fin_cases s
  · exact (Nat.lt_irrefl 0 hs).elim
  · exact hasPeriod_colorable W2_direct_8
  · exact hasPeriod_colorable W2_direct_16
  · exact hasPeriod_colorable (transport_extra_distance [1, 2, 3, 4, 5, 7, 12] 8 14 10 24
      (by decide) (loopExists_hasPeriod W2_width W2_loop_14) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 2, 3, 4, 5, 7, 12] 8 22 10 32
      (by decide) (loopExists_hasPeriod W2_width (loopExists_add (p := 14) (q := 8) W2_width W2_loop_14 W2_loop_8)) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 2, 3, 4, 5, 7, 12] 8 30 10 40
      (by decide) (loopExists_hasPeriod W2_width (loopExists_add (p := 22) (q := 8) W2_width (loopExists_add (p := 14) (q := 8) W2_width W2_loop_14 W2_loop_8) W2_loop_8)) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 2, 3, 4, 5, 7, 12] 8 38 10 48
      (by decide) (loopExists_hasPeriod W2_width (loopExists_add (p := 30) (q := 8) W2_width (loopExists_add (p := 22) (q := 8) W2_width (loopExists_add (p := 14) (q := 8) W2_width W2_loop_14 W2_loop_8) W2_loop_8) W2_loop_8)) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 2, 3, 4, 5, 7, 12] 8 46 10 56
      (by decide) (loopExists_hasPeriod W2_width (loopExists_add (p := 38) (q := 8) W2_width (loopExists_add (p := 30) (q := 8) W2_width (loopExists_add (p := 22) (q := 8) W2_width (loopExists_add (p := 14) (q := 8) W2_width W2_loop_14 W2_loop_8) W2_loop_8) W2_loop_8) W2_loop_8)) (by decide +kernel))

theorem W2_family (s : ℕ) (hs : 0 < s) :
    (graph (8*s :: [1, 2, 3, 4, 5, 7, 12])).Colorable 8 := by
  by_cases h : 59 < 8*s
  · apply extra_distance_of_large_periods [1, 2, 3, 4, 5, 7, 12] 8 10 49 (8*s) (by decide) h
    intro p hp
    exact W2_all_large_periods p (by omega)
  · exact W2_small ⟨s,by omega⟩ hs

def W3_distances : List ℕ := [8, 1, 4, 5, 6, 7, 11, 13]
def W3_state : ℕ → ℕ := readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4]
theorem W3_width : ∀ d ∈ W3_distances, d ≤ 13 := by decide +kernel

theorem W3_loop_21 : LoopExists W3_distances 8 13 W3_state 21 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 1, 7, 4, 1, 7, 0, 3, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_loop_24 : LoopExists W3_distances 8 13 W3_state 24 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 1, 0, 4, 1, 7, 5, 6, 5, 6, 3, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_loop_26 : LoopExists W3_distances 8 13 W3_state 26 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 1, 0, 4, 1, 0, 5, 7, 5, 6, 7, 6, 3, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_loop_30 : LoopExists W3_distances 8 13 W3_state 30 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 1, 2, 0, 1, 7, 0, 3, 5, 4, 5, 6, 4, 1, 7, 0, 3, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_loop_33 : LoopExists W3_distances 8 13 W3_state 33 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 1, 0, 4, 0, 7, 5, 3, 2, 6, 3, 2, 4, 1, 7, 4, 1, 7, 0, 3, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_loop_36 : LoopExists W3_distances 8 13 W3_state 36 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 1, 0, 4, 0, 7, 5, 3, 2, 6, 1, 2, 4, 1, 0, 4, 5, 7, 5, 6, 7, 6, 3, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_loop_38 : LoopExists W3_distances 8 13 W3_state 38 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 3, 7, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 3, 0, 4, 1, 7, 1, 7, 5, 6, 5, 6, 0, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_loop_39 : LoopExists W3_distances 8 13 W3_state 39 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 1, 2, 0, 1, 0, 5, 6, 3, 4, 3, 7, 4, 1, 2, 0, 1, 2, 5, 6, 7, 4, 6, 7, 0, 3, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_loop_40 : LoopExists W3_distances 8 13 W3_state 40 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 1, 0, 4, 0, 7, 5, 3, 2, 6, 1, 2, 4, 1, 0, 4, 0, 3, 5, 3, 5, 7, 1, 6, 7, 6, 0, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_loop_41 : LoopExists W3_distances 8 13 W3_state 41 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 3, 1, 4, 1, 7, 5, 0, 7, 2, 0, 2, 6, 3, 6, 3, 1, 4, 1, 0, 4, 5, 7, 5, 6, 7, 6, 3, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_loop_43 : LoopExists W3_distances 8 13 W3_state 43 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 1, 2, 0, 1, 0, 5, 3, 5, 7, 4, 6, 7, 1, 6, 0, 1, 0, 2, 4, 5, 2, 4, 5, 7, 1, 6, 7, 6, 0, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_loop_44 : LoopExists W3_distances 8 13 W3_state 44 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 3, 2, 4, 1, 0, 1, 7, 0, 6, 7, 6, 5, 3, 5, 3, 1, 0, 1, 2, 0, 4, 2, 4, 5, 7, 5, 6, 7, 6, 3, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_loop_46 : LoopExists W3_distances 8 13 W3_state 46 := by
  refine ⟨readWord [0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4, 3, 2, 7, 1, 0, 1, 6, 0, 4, 3, 5, 7, 3, 5, 7, 1, 6, 1, 6, 0, 2, 0, 4, 2, 4, 5, 7, 5, 6, 7, 6, 3, 2, 0, 3, 2, 4, 1, 7, 5, 6, 5, 6, 3, 2, 4], ?_⟩
  decide +kernel

theorem W3_all_large_loops : ∀ p : ℕ, 59 ≤ p →
    LoopExists W3_distances 8 13 W3_state p := by
  apply loopExists_all_ge W3_width (by decide : 0 < 21) W3_loop_21
  intro r
  fin_cases r
  · exact (loopExists_add (p := 38) (q := 21) W3_width W3_loop_38 W3_loop_21)
  · exact (loopExists_add (p := 39) (q := 21) W3_width W3_loop_39 W3_loop_21)
  · exact (loopExists_add (p := 40) (q := 21) W3_width W3_loop_40 W3_loop_21)
  · exact (loopExists_add (p := 41) (q := 21) W3_width W3_loop_41 W3_loop_21)
  · exact (loopExists_add (p := 42) (q := 21) W3_width (loopExists_add (p := 21) (q := 21) W3_width W3_loop_21 W3_loop_21) W3_loop_21)
  · exact (loopExists_add (p := 43) (q := 21) W3_width W3_loop_43 W3_loop_21)
  · exact (loopExists_add (p := 44) (q := 21) W3_width W3_loop_44 W3_loop_21)
  · exact (loopExists_add (p := 45) (q := 21) W3_width (loopExists_add (p := 24) (q := 21) W3_width W3_loop_24 W3_loop_21) W3_loop_21)
  · exact (loopExists_add (p := 46) (q := 21) W3_width W3_loop_46 W3_loop_21)
  · exact (loopExists_add (p := 47) (q := 21) W3_width (loopExists_add (p := 26) (q := 21) W3_width W3_loop_26 W3_loop_21) W3_loop_21)
  · exact (loopExists_add (p := 48) (q := 21) W3_width (loopExists_add (p := 24) (q := 24) W3_width W3_loop_24 W3_loop_24) W3_loop_21)
  · exact (loopExists_add (p := 46) (q := 24) W3_width W3_loop_46 W3_loop_24)
  · exact (loopExists_add (p := 50) (q := 21) W3_width (loopExists_add (p := 26) (q := 24) W3_width W3_loop_26 W3_loop_24) W3_loop_21)
  · exact (loopExists_add (p := 51) (q := 21) W3_width (loopExists_add (p := 30) (q := 21) W3_width W3_loop_30 W3_loop_21) W3_loop_21)
  · exact (loopExists_add (p := 52) (q := 21) W3_width (loopExists_add (p := 26) (q := 26) W3_width W3_loop_26 W3_loop_26) W3_loop_21)
  · exact (loopExists_add (p := 50) (q := 24) W3_width (loopExists_add (p := 26) (q := 24) W3_width W3_loop_26 W3_loop_24) W3_loop_24)
  · exact (loopExists_add (p := 54) (q := 21) W3_width (loopExists_add (p := 33) (q := 21) W3_width W3_loop_33 W3_loop_21) W3_loop_21)
  · exact (loopExists_add (p := 52) (q := 24) W3_width (loopExists_add (p := 26) (q := 26) W3_width W3_loop_26 W3_loop_26) W3_loop_24)
  · exact (loopExists_add (p := 56) (q := 21) W3_width (loopExists_add (p := 30) (q := 26) W3_width W3_loop_30 W3_loop_26) W3_loop_21)
  · exact (loopExists_add (p := 57) (q := 21) W3_width (loopExists_add (p := 36) (q := 21) W3_width W3_loop_36 W3_loop_21) W3_loop_21)
  · exact (loopExists_add (p := 46) (q := 33) W3_width W3_loop_46 W3_loop_33)

theorem W3_all_large_periods (p : ℕ) (hp : 59 ≤ p) :
    HasPeriod W3_distances 8 p :=
  loopExists_hasPeriod W3_width (W3_all_large_loops p hp)

theorem W3_direct_8 : HasPeriod [8, 1, 4, 5, 6, 7, 11, 13] 8 12 := by
  apply wordCertificate_hasPeriod [8, 1, 4, 5, 6, 7, 11, 13] 8 12 (readWord [0, 7, 6, 7, 6, 5, 4, 5, 4, 3, 2, 3]) (by decide)
  decide +kernel

theorem W3_direct_24 : HasPeriod [24, 1, 4, 5, 6, 7, 11, 13] 8 10 := by
  apply wordCertificate_hasPeriod [24, 1, 4, 5, 6, 7, 11, 13] 8 10 (readWord [0, 7, 6, 7, 6, 5, 4, 5, 4, 3]) (by decide)
  decide +kernel

theorem W3_small (s : Fin 9) (hs : 0 < s.val) :
    (graph (8*s.val :: [1, 4, 5, 6, 7, 11, 13])).Colorable 8 := by
  fin_cases s
  · exact (Nat.lt_irrefl 0 hs).elim
  · exact hasPeriod_colorable W3_direct_8
  · exact hasPeriod_colorable (transport_extra_distance [1, 4, 5, 6, 7, 11, 13] 8 24 8 16
      (by decide) (loopExists_hasPeriod W3_width W3_loop_24) (by decide +kernel))
  · exact hasPeriod_colorable W3_direct_24
  · exact hasPeriod_colorable (transport_extra_distance [1, 4, 5, 6, 7, 11, 13] 8 24 8 32
      (by decide) (loopExists_hasPeriod W3_width W3_loop_24) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 4, 5, 6, 7, 11, 13] 8 48 8 40
      (by decide) (loopExists_hasPeriod W3_width (loopExists_add (p := 24) (q := 24) W3_width W3_loop_24 W3_loop_24)) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 4, 5, 6, 7, 11, 13] 8 40 8 48
      (by decide) (loopExists_hasPeriod W3_width W3_loop_40) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 4, 5, 6, 7, 11, 13] 8 48 8 56
      (by decide) (loopExists_hasPeriod W3_width (loopExists_add (p := 24) (q := 24) W3_width W3_loop_24 W3_loop_24)) (by decide +kernel))
  · exact hasPeriod_colorable (transport_extra_distance [1, 4, 5, 6, 7, 11, 13] 8 56 8 64
      (by decide) (loopExists_hasPeriod W3_width (loopExists_add (p := 30) (q := 26) W3_width W3_loop_30 W3_loop_26)) (by decide +kernel))

theorem W3_family (s : ℕ) (hs : 0 < s) :
    (graph (8*s :: [1, 4, 5, 6, 7, 11, 13])).Colorable 8 := by
  by_cases h : 66 < 8*s
  · apply extra_distance_of_large_periods [1, 4, 5, 6, 7, 11, 13] 8 8 58 (8*s) (by decide) h
    intro p hp
    exact W3_all_large_periods p (by omega)
  · exact W3_small ⟨s,by omega⟩ hs

def base_distances : List ℕ := [1, 2, 3, 5, 7, 8]
def base_state : ℕ → ℕ := readWord [0, 5, 1, 2, 3, 4, 0, 5]
theorem base_width : ∀ d ∈ base_distances, d ≤ 8 := by decide +kernel

theorem base_loop_6 : LoopExists base_distances 6 8 base_state 6 := by
  refine ⟨readWord [0, 5, 1, 2, 3, 4, 0, 5, 1, 2, 3, 4, 0, 5], ?_⟩
  decide +kernel

theorem base_loop_10 : LoopExists base_distances 6 8 base_state 10 := by
  refine ⟨readWord [0, 5, 1, 2, 3, 4, 0, 5, 1, 2, 0, 5, 1, 2, 3, 4, 0, 5], ?_⟩
  decide +kernel

theorem base_loop_29 : LoopExists base_distances 6 8 base_state 29 := by
  refine ⟨readWord [0, 5, 1, 2, 3, 4, 0, 5, 3, 4, 0, 5, 2, 1, 3, 4, 2, 1, 3, 0, 5, 4, 2, 0, 3, 4, 5, 1, 2, 0, 5, 1, 2, 3, 4, 0, 5], ?_⟩
  decide +kernel

theorem base_loop_43 : LoopExists base_distances 6 8 base_state 43 := by
  refine ⟨readWord [0, 5, 1, 2, 3, 4, 0, 5, 1, 4, 0, 5, 2, 3, 1, 4, 0, 3, 1, 4, 0, 5, 2, 3, 1, 5, 2, 3, 4, 0, 1, 5, 4, 0, 1, 5, 2, 3, 4, 0, 2, 3, 4, 0, 5, 1, 2, 3, 4, 0, 5], ?_⟩
  decide +kernel

theorem base_all_large_loops : ∀ p : ℕ, 38 ≤ p →
    LoopExists base_distances 6 8 base_state p := by
  apply loopExists_all_ge base_width (by decide : 0 < 6) base_loop_6
  intro r
  fin_cases r
  · exact (loopExists_add (p := 32) (q := 6) base_width (loopExists_add (p := 26) (q := 6) base_width (loopExists_add (p := 20) (q := 6) base_width (loopExists_add (p := 10) (q := 10) base_width base_loop_10 base_loop_10) base_loop_6) base_loop_6) base_loop_6)
  · exact (loopExists_add (p := 29) (q := 10) base_width base_loop_29 base_loop_10)
  · exact (loopExists_add (p := 34) (q := 6) base_width (loopExists_add (p := 28) (q := 6) base_width (loopExists_add (p := 22) (q := 6) base_width (loopExists_add (p := 16) (q := 6) base_width (loopExists_add (p := 10) (q := 6) base_width base_loop_10 base_loop_6) base_loop_6) base_loop_6) base_loop_6) base_loop_6)
  · exact (loopExists_add (p := 35) (q := 6) base_width (loopExists_add (p := 29) (q := 6) base_width base_loop_29 base_loop_6) base_loop_6)
  · exact (loopExists_add (p := 36) (q := 6) base_width (loopExists_add (p := 30) (q := 6) base_width (loopExists_add (p := 24) (q := 6) base_width (loopExists_add (p := 18) (q := 6) base_width (loopExists_add (p := 12) (q := 6) base_width (loopExists_add (p := 6) (q := 6) base_width base_loop_6 base_loop_6) base_loop_6) base_loop_6) base_loop_6) base_loop_6) base_loop_6)
  · exact base_loop_43

theorem base_all_large_periods (p : ℕ) (hp : 38 ≤ p) :
    HasPeriod base_distances 6 p :=
  loopExists_hasPeriod base_width (base_all_large_loops p hp)

end OravcovaSotak
end

-- ===== from lean/Conjectures/OravcovaSotakTwoParameter.lean =====
section
/-! The six-speed two-parameter family. The finite certificate covers the
whole bounded region left by the two determinant inequalities. -/

namespace OravcovaSotak

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def sixForms : List (ℤ × ℤ) := [(1,0),(0,1),(1,1),(2,1),(3,1),(3,2)]

def baseVectors : List (ℤ × ℤ) := [(2,1),(3,-1),(5,-7),(5,-8),(3,-8),(2,-7)]

def GoodPeriod (p : ℕ) : Prop := 38 ≤ p ∨ p ∈ [6, 10, 12, 16, 18, 20, 22, 24, 26, 28, 29, 30, 32, 34, 35, 36]

instance (p : ℕ) : Decidable (GoodPeriod p) :=
  inferInstanceAs (Decidable (38 ≤ p ∨ p ∈ [6, 10, 12, 16, 18, 20, 22, 24, 26, 28, 29, 30, 32, 34, 35, 36]))

theorem goodPeriod_hasPeriod (p : ℕ) (hp : GoodPeriod p) :
    HasPeriod base_distances 6 p := by
  rcases hp with hp | hp
  · exact base_all_large_periods p hp
  · simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact loopExists_hasPeriod base_width base_loop_6
    · exact loopExists_hasPeriod base_width base_loop_10
    · exact loopExists_hasPeriod base_width (loopExists_add base_width base_loop_6 base_loop_6)
    · exact loopExists_hasPeriod base_width (loopExists_add base_width base_loop_10 base_loop_6)
    · exact loopExists_hasPeriod base_width (loopExists_add base_width (loopExists_add base_width base_loop_6 base_loop_6) base_loop_6)
    · exact loopExists_hasPeriod base_width (loopExists_add base_width base_loop_10 base_loop_10)
    · exact loopExists_hasPeriod base_width (loopExists_add base_width (loopExists_add base_width base_loop_10 base_loop_6) base_loop_6)
    · exact loopExists_hasPeriod base_width (loopExists_add base_width (loopExists_add base_width (loopExists_add base_width base_loop_6 base_loop_6) base_loop_6) base_loop_6)
    · exact loopExists_hasPeriod base_width (loopExists_add base_width (loopExists_add base_width base_loop_10 base_loop_10) base_loop_6)
    · exact loopExists_hasPeriod base_width (loopExists_add base_width (loopExists_add base_width (loopExists_add base_width base_loop_10 base_loop_6) base_loop_6) base_loop_6)
    · exact loopExists_hasPeriod base_width base_loop_29
    · exact loopExists_hasPeriod base_width (loopExists_add base_width (loopExists_add base_width (loopExists_add base_width (loopExists_add base_width base_loop_6 base_loop_6) base_loop_6) base_loop_6) base_loop_6)
    · exact loopExists_hasPeriod base_width (loopExists_add base_width (loopExists_add base_width (loopExists_add base_width base_loop_10 base_loop_10) base_loop_6) base_loop_6)
    · exact loopExists_hasPeriod base_width (loopExists_add base_width (loopExists_add base_width (loopExists_add base_width (loopExists_add base_width base_loop_10 base_loop_6) base_loop_6) base_loop_6) base_loop_6)
    · exact loopExists_hasPeriod base_width (loopExists_add base_width base_loop_29 base_loop_6)
    · exact loopExists_hasPeriod base_width (loopExists_add base_width (loopExists_add base_width (loopExists_add base_width (loopExists_add base_width (loopExists_add base_width base_loop_6 base_loop_6) base_loop_6) base_loop_6) base_loop_6) base_loop_6)

theorem baseVectors_distances : ∀ v ∈ baseVectors,
    (formDistances sixForms v.1 v.2).Perm base_distances := by
  decide +kernel

theorem baseVectors_nonzero : ∀ v ∈ baseVectors,
    ∀ f ∈ sixForms, linearValue v.1 v.2 f ≠ 0 := by
  decide +kernel

theorem finite_region_row_0 : ∀ b : Fin 29,
    let s : ℤ := -37
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_1 : ∀ b : Fin 29,
    let s : ℤ := -36
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_2 : ∀ b : Fin 29,
    let s : ℤ := -35
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_3 : ∀ b : Fin 29,
    let s : ℤ := -34
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_4 : ∀ b : Fin 29,
    let s : ℤ := -33
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_5 : ∀ b : Fin 29,
    let s : ℤ := -32
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_6 : ∀ b : Fin 29,
    let s : ℤ := -31
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_7 : ∀ b : Fin 29,
    let s : ℤ := -30
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_8 : ∀ b : Fin 29,
    let s : ℤ := -29
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_9 : ∀ b : Fin 29,
    let s : ℤ := -28
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_10 : ∀ b : Fin 29,
    let s : ℤ := -27
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_11 : ∀ b : Fin 29,
    let s : ℤ := -26
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_12 : ∀ b : Fin 29,
    let s : ℤ := -25
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_13 : ∀ b : Fin 29,
    let s : ℤ := -24
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_14 : ∀ b : Fin 29,
    let s : ℤ := -23
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_15 : ∀ b : Fin 29,
    let s : ℤ := -22
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_16 : ∀ b : Fin 29,
    let s : ℤ := -21
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_17 : ∀ b : Fin 29,
    let s : ℤ := -20
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_18 : ∀ b : Fin 29,
    let s : ℤ := -19
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_19 : ∀ b : Fin 29,
    let s : ℤ := -18
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_20 : ∀ b : Fin 29,
    let s : ℤ := -17
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_21 : ∀ b : Fin 29,
    let s : ℤ := -16
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_22 : ∀ b : Fin 29,
    let s : ℤ := -15
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_23 : ∀ b : Fin 29,
    let s : ℤ := -14
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_24 : ∀ b : Fin 29,
    let s : ℤ := -13
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_25 : ∀ b : Fin 29,
    let s : ℤ := -12
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_26 : ∀ b : Fin 29,
    let s : ℤ := -11
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_27 : ∀ b : Fin 29,
    let s : ℤ := -10
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_28 : ∀ b : Fin 29,
    let s : ℤ := -9
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_29 : ∀ b : Fin 29,
    let s : ℤ := -8
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_30 : ∀ b : Fin 29,
    let s : ℤ := -7
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_31 : ∀ b : Fin 29,
    let s : ℤ := -6
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_32 : ∀ b : Fin 29,
    let s : ℤ := -5
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_33 : ∀ b : Fin 29,
    let s : ℤ := -4
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_34 : ∀ b : Fin 29,
    let s : ℤ := -3
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_35 : ∀ b : Fin 29,
    let s : ℤ := -2
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_36 : ∀ b : Fin 29,
    let s : ℤ := -1
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_37 : ∀ b : Fin 29,
    let s : ℤ := 0
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_38 : ∀ b : Fin 29,
    let s : ℤ := 1
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_39 : ∀ b : Fin 29,
    let s : ℤ := 2
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_40 : ∀ b : Fin 29,
    let s : ℤ := 3
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_41 : ∀ b : Fin 29,
    let s : ℤ := 4
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_42 : ∀ b : Fin 29,
    let s : ℤ := 5
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_43 : ∀ b : Fin 29,
    let s : ℤ := 6
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_44 : ∀ b : Fin 29,
    let s : ℤ := 7
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_45 : ∀ b : Fin 29,
    let s : ℤ := 8
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_46 : ∀ b : Fin 29,
    let s : ℤ := 9
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_47 : ∀ b : Fin 29,
    let s : ℤ := 10
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_48 : ∀ b : Fin 29,
    let s : ℤ := 11
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_49 : ∀ b : Fin 29,
    let s : ℤ := 12
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_50 : ∀ b : Fin 29,
    let s : ℤ := 13
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_51 : ∀ b : Fin 29,
    let s : ℤ := 14
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_52 : ∀ b : Fin 29,
    let s : ℤ := 15
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_53 : ∀ b : Fin 29,
    let s : ℤ := 16
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_54 : ∀ b : Fin 29,
    let s : ℤ := 17
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_55 : ∀ b : Fin 29,
    let s : ℤ := 18
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_56 : ∀ b : Fin 29,
    let s : ℤ := 19
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_57 : ∀ b : Fin 29,
    let s : ℤ := 20
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_58 : ∀ b : Fin 29,
    let s : ℤ := 21
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_59 : ∀ b : Fin 29,
    let s : ℤ := 22
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_60 : ∀ b : Fin 29,
    let s : ℤ := 23
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_61 : ∀ b : Fin 29,
    let s : ℤ := 24
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_62 : ∀ b : Fin 29,
    let s : ℤ := 25
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_63 : ∀ b : Fin 29,
    let s : ℤ := 26
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_64 : ∀ b : Fin 29,
    let s : ℤ := 27
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_65 : ∀ b : Fin 29,
    let s : ℤ := 28
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_66 : ∀ b : Fin 29,
    let s : ℤ := 29
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_67 : ∀ b : Fin 29,
    let s : ℤ := 30
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_68 : ∀ b : Fin 29,
    let s : ℤ := 31
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_69 : ∀ b : Fin 29,
    let s : ℤ := 32
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_70 : ∀ b : Fin 29,
    let s : ℤ := 33
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_71 : ∀ b : Fin 29,
    let s : ℤ := 34
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_72 : ∀ b : Fin 29,
    let s : ℤ := 35
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_73 : ∀ b : Fin 29,
    let s : ℤ := 36
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_row_74 : ∀ b : Fin 29,
    let s : ℤ := 37
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  decide +kernel

theorem finite_region_covered : ∀ a : Fin 75, ∀ b : Fin 29,
    let s : ℤ := (a.val : ℤ)-37
    let t : ℤ := (b.val : ℤ)-14
    Int.gcd s t = 1 → (formDistances sixForms s t).Nodup →
    0 ∉ formDistances sixForms s t →
    ∃ v ∈ baseVectors, GoodPeriod (s*v.2-t*v.1).natAbs := by
  intro a
  fin_cases a
  · exact finite_region_row_0
  · exact finite_region_row_1
  · exact finite_region_row_2
  · exact finite_region_row_3
  · exact finite_region_row_4
  · exact finite_region_row_5
  · exact finite_region_row_6
  · exact finite_region_row_7
  · exact finite_region_row_8
  · exact finite_region_row_9
  · exact finite_region_row_10
  · exact finite_region_row_11
  · exact finite_region_row_12
  · exact finite_region_row_13
  · exact finite_region_row_14
  · exact finite_region_row_15
  · exact finite_region_row_16
  · exact finite_region_row_17
  · exact finite_region_row_18
  · exact finite_region_row_19
  · exact finite_region_row_20
  · exact finite_region_row_21
  · exact finite_region_row_22
  · exact finite_region_row_23
  · exact finite_region_row_24
  · exact finite_region_row_25
  · exact finite_region_row_26
  · exact finite_region_row_27
  · exact finite_region_row_28
  · exact finite_region_row_29
  · exact finite_region_row_30
  · exact finite_region_row_31
  · exact finite_region_row_32
  · exact finite_region_row_33
  · exact finite_region_row_34
  · exact finite_region_row_35
  · exact finite_region_row_36
  · exact finite_region_row_37
  · exact finite_region_row_38
  · exact finite_region_row_39
  · exact finite_region_row_40
  · exact finite_region_row_41
  · exact finite_region_row_42
  · exact finite_region_row_43
  · exact finite_region_row_44
  · exact finite_region_row_45
  · exact finite_region_row_46
  · exact finite_region_row_47
  · exact finite_region_row_48
  · exact finite_region_row_49
  · exact finite_region_row_50
  · exact finite_region_row_51
  · exact finite_region_row_52
  · exact finite_region_row_53
  · exact finite_region_row_54
  · exact finite_region_row_55
  · exact finite_region_row_56
  · exact finite_region_row_57
  · exact finite_region_row_58
  · exact finite_region_row_59
  · exact finite_region_row_60
  · exact finite_region_row_61
  · exact finite_region_row_62
  · exact finite_region_row_63
  · exact finite_region_row_64
  · exact finite_region_row_65
  · exact finite_region_row_66
  · exact finite_region_row_67
  · exact finite_region_row_68
  · exact finite_region_row_69
  · exact finite_region_row_70
  · exact finite_region_row_71
  · exact finite_region_row_72
  · exact finite_region_row_73
  · exact finite_region_row_74

theorem colorable_of_good_determinant (s t : ℤ) (hcop : Int.gcd s t = 1)
    (v : ℤ × ℤ) (hv : v ∈ baseVectors)
    (hperiod : GoodPeriod (s*v.2-t*v.1).natAbs) :
    (graph (formDistances sixForms s t)).Colorable 6 := by
  apply hasPeriod_colorable (base_change sixForms s t v.1 v.2 6 hcop
    (baseVectors_nonzero v hv) ?_)
  exact hasPeriod_perm (baseVectors_distances v hv).symm
    (goodPeriod_hasPeriod _ hperiod)

/-- Every primitive vector in the third six-speed family with six
nonzero distinct distances admits an actual six-coloring. -/
theorem two_parameter_colorable (s t : ℤ) (hcop : Int.gcd s t = 1)
    (hnodup : (formDistances sixForms s t).Nodup)
    (hzero : 0 ∉ formDistances sixForms s t) :
    (graph (formDistances sixForms s t)).Colorable 6 := by
  by_cases hfirst : 38 ≤ (s-2*t).natAbs
  · apply colorable_of_good_determinant s t hcop (2,1) (by decide)
    left
    simpa only [mul_one, mul_comm t 2] using hfirst
  by_cases hsecond : 38 ≤ (s+3*t).natAbs
  · apply colorable_of_good_determinant s t hcop (3,-1) (by decide)
    left
    simpa only [show s*(-1)-t*3 = -(s+3*t) by ring, Int.natAbs_neg] using hsecond
  have hfirst' : -(37 : ℤ) ≤ s-2*t ∧ s-2*t ≤ 37 := by
    have hn : (s-2*t).natAbs ≤ 37 := by omega
    have ha : ((s-2*t).natAbs : ℤ) ≤ (37 : ℤ) := by exact_mod_cast hn
    rw [Int.natCast_natAbs] at ha
    exact abs_le.mp ha
  have hsecond' : -(37 : ℤ) ≤ s+3*t ∧ s+3*t ≤ 37 := by
    have hn : (s+3*t).natAbs ≤ 37 := by omega
    have ha : ((s+3*t).natAbs : ℤ) ≤ (37 : ℤ) := by exact_mod_cast hn
    rw [Int.natCast_natAbs] at ha
    exact abs_le.mp ha
  have hs : -37 ≤ s ∧ s ≤ 37 := by omega
  have ht : -14 ≤ t ∧ t ≤ 14 := by omega
  let a : Fin 75 := ⟨(s+37).toNat, by omega⟩
  let b : Fin 29 := ⟨(t+14).toNat, by omega⟩
  have ha : (a.val : ℤ)-37 = s := by
    dsimp [a]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hb : (b.val : ℤ)-14 = t := by
    dsimp [b]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hcover := finite_region_covered a b
  dsimp only at hcover
  rw [ha,hb] at hcover
  obtain ⟨v,hv,hvperiod⟩ := hcover hcop hnodup hzero
  exact colorable_of_good_determinant s t hcop v hv hvperiod

end OravcovaSotak
end

-- ===== from lean/Conjectures/BabaiPathSpectrum.lean =====
section
/-!
# The Babai spectra of finite paths

The distance graph on `Fin n` has an edge precisely when the absolute
difference of two distinct vertices belongs to the prescribed distance set.
Its chromatic number is mathlib's `SimpleGraph.chromaticNumber`.

This file formalizes the proof in `results/babai-spectrum-paths/PROOF.md`,
contributed by aadrianvv. The independent-set bound supplies the missing
inclusion in Johnson--Kaya--Matzke's Conjecture 2.1. The converse is proved
here from the explicit modular coloring and clique construction, without
assuming the source's realization theorem.
-/

namespace BabaiPathSpectrum

open Finset

/-- The graph defined by the permitted distances on an `n`-vertex path. -/
def distanceGraph (n : ℕ) (D : Finset ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ Nat.dist u.val v.val ∈ D
  symm.symm := by
    intro u v h
    exact ⟨h.1.symm, by simpa [Nat.dist_comm] using h.2⟩
  loopless.irrefl := by simp

/-- Exactly the positive distances smaller than the number of vertices. -/
def ValidDistances (n : ℕ) (D : Finset ℕ) : Prop := D ⊆ Ico 1 n

/-- Babai's `k`-spectrum, using the actual finite graph chromatic number. -/
def spectrum (n k : ℕ) : Set ℕ :=
  {s | ∃ D : Finset ℕ, ValidDistances n D ∧ D.card = k ∧
    (distanceGraph n D).chromaticNumber = (s : ℕ∞)}

/-- Shifting an independent set by its least vertex gives distinct
distances outside `D`, including zero. -/
theorem independent_card_bound (n : ℕ) (D : Finset ℕ)
    (hD : ValidDistances n D) (S : Finset (Fin n))
    (hS : ∀ u ∈ S, ∀ v ∈ S, ¬(distanceGraph n D).Adj u v) :
    S.card + D.card ≤ n := by
  classical
  by_cases hne : S.Nonempty
  · let a := S.min' hne
    have ha : a ∈ S := min'_mem S hne
    have hamin (x : Fin n) (hx : x ∈ S) : a.val ≤ x.val :=
      min'_le S x hx
    let T := S.image (fun x => x.val - a.val)
    have hTcard : T.card = S.card := by
      apply card_image_of_injOn
      intro x hx y hy hxy
      change x.val - a.val = y.val - a.val at hxy
      apply Fin.ext
      have hax := hamin x hx
      have hay := hamin y hy
      omega
    have hTrange : T ⊆ range n := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) x.isLt)
    have hDrange : D ⊆ range n := by
      intro d hd
      exact mem_range.mpr (mem_Ico.mp (hD hd)).2
    have hdisj : Disjoint T D := by
      apply disjoint_left.mpr
      intro d hd hdD
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      have hp := (mem_Ico.mp (hD hdD)).1
      have hax := hamin x hx
      apply hS a ha x hx
      refine ⟨?_, ?_⟩
      · intro he
        subst x
        omega
      · simpa [Nat.dist_eq_sub_of_le hax] using hdD
    have hcard := card_le_card (union_subset hTrange hDrange)
    rw [card_union_of_disjoint hdisj, hTcard, card_range] at hcard
    exact hcard
  · have hS0 : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    rw [hS0]
    simp only [card_empty, zero_add]
    calc
      D.card ≤ (range n).card := card_le_card (by
        intro d hd
        exact mem_range.mpr (mem_Ico.mp (hD hd)).2)
      _ = n := card_range n

/-- Every proper `c`-coloring uses enough colors to cover the vertices. -/
theorem coloring_card_bound (n : ℕ) (D : Finset ℕ)
    (hD : ValidDistances n D) (c : ℕ)
    (C : (distanceGraph n D).Coloring (Fin c)) :
    n ≤ c * (n - D.card) := by
  classical
  have hfiber : ∀ i : Fin c,
      ((univ : Finset (Fin n)).filter (fun v => C v = i)).card ≤ n - D.card := by
    intro i
    have hb := independent_card_bound n D hD
      ((univ : Finset (Fin n)).filter (fun v => C v = i)) (by
        intro u hu v hv hadj
        exact C.valid hadj ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))
    omega
  have hcard := card_eq_sum_card_fiberwise
    (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin c))) (f := C)
    (by intro x hx; exact mem_univ _)
  have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin c))) => hfiber i)
  simpa [← hcard] using hsum

/-- Greedy coloring in the natural order. At each step there are at most
`D.card` already colored neighbors. -/
theorem ordered_coloring_exists (D : Finset ℕ) (n : ℕ) :
    ∃ f : ℕ → Fin (D.card + 1), ∀ u v : ℕ,
      u < v → v < n → v-u ∈ D → f u ≠ f v := by
  classical
  induction n with
  | zero =>
      exact ⟨fun _ => 0, by intros; omega⟩
  | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      let N := (range n).filter (fun u => n-u ∈ D)
      let F := N.image f
      have hNinj : Set.InjOn (fun u => n-u) N := by
        intro u hu v hv huv
        change n-u = n-v at huv
        have hu' := mem_range.mp (mem_filter.mp hu).1
        have hv' := mem_range.mp (mem_filter.mp hv).1
        omega
      have hNsub : N.image (fun u => n-u) ⊆ D := by
        intro d hd
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
        exact (mem_filter.mp hu).2
      have hNcard : N.card ≤ D.card := by
        rw [← card_image_of_injOn hNinj]
        exact card_le_card hNsub
      have hFcard : F.card ≤ D.card := (card_image_le).trans hNcard
      obtain ⟨c, hc⟩ : ∃ c : Fin (D.card + 1), c ∉ F := by
        by_contra! h
        have hu : (univ : Finset (Fin (D.card + 1))) ⊆ F := by
          intro c hc
          exact h c
        have hh := card_le_card hu
        simp only [card_univ, Fintype.card_fin] at hh
        omega
      refine ⟨fun v => if v = n then c else f v, ?_⟩
      intro u v huv hv hd
      have hun : u ≠ n := by omega
      by_cases hvn : v = n
      · subst v
        simp only [if_neg hun]
        intro huc
        apply hc
        exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_range.mpr huv, hd⟩, huc⟩
      · simp only [if_neg hun, if_neg hvn]
        exact hf u v huv (by omega) hd

theorem colorable_card_add_one (n : ℕ) (D : Finset ℕ) :
    (distanceGraph n D).Colorable (D.card + 1) := by
  obtain ⟨f, hf⟩ := ordered_coloring_exists D n
  refine ⟨SimpleGraph.Coloring.mk (fun v => f v.val) ?_⟩
  intro u v huv
  by_cases h : u.val < v.val
  · exact hf u.val v.val h v.isLt (by
      simpa [Nat.dist_eq_sub_of_le h.le] using huv.2)
  · have h' : v.val < u.val := by
      have hne : u.val ≠ v.val := fun he => huv.1 (Fin.ext he)
      omega
    exact (hf v.val u.val h' u.isLt (by
      simpa [Nat.dist_eq_sub_of_le_right h'.le] using huv.2)).symm

/-- Candidate distances for the realization of the value `s`. -/
def nonmultiples (n s : ℕ) : Finset ℕ := (Ico 1 n).filter (fun d => ¬s ∣ d)

theorem nonmultiples_card_lower (n k s : ℕ) (hkn : k < n) (hs : 0 < s)
    (hns : n ≤ s * (n-k)) :
    k ≤ (nonmultiples n s).card := by
  classical
  let M := (Ico 1 n).filter (fun d => s ∣ d)
  have hmap : M.image (fun d => d/s) ⊆ Ico 1 (n-k) := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
    obtain ⟨hdI, hsd⟩ := mem_filter.mp hd
    obtain ⟨hdpos, hdn⟩ := mem_Ico.mp hdI
    have hcancel := Nat.div_mul_cancel hsd
    apply mem_Ico.mpr
    change 1 ≤ d/s ∧ d/s < n-k
    constructor
    · apply Nat.pos_of_ne_zero
      intro hq0
      rw [hq0, zero_mul] at hcancel
      omega
    · apply (Nat.div_lt_iff_lt_mul hs).mpr
      exact hdn.trans_le (by simpa [Nat.mul_comm] using hns)
  have hinj : Set.InjOn (fun d => d/s) M := by
    intro a ha b hb he
    change a/s = b/s at he
    have ha' := Nat.div_mul_cancel (mem_filter.mp ha).2
    have hb' := Nat.div_mul_cancel (mem_filter.mp hb).2
    rw [he] at ha'
    omega
  have hMcard : M.card ≤ n-k-1 := by
    rw [← card_image_of_injOn hinj]
    simpa using card_le_card hmap
  have hpartition := card_filter_add_card_filter_not
    (s := Ico 1 n) (p := fun d => s ∣ d)
  change M.card + (nonmultiples n s).card = (Ico 1 n).card at hpartition
  simp only [Nat.card_Ico] at hpartition
  omega

theorem initial_distances_subset (n s : ℕ) (hsn : s ≤ n) :
    Ico 1 s ⊆ nonmultiples n s := by
  intro d hd
  obtain ⟨hdpos, hds⟩ := mem_Ico.mp hd
  apply mem_filter.mpr
  refine ⟨mem_Ico.mpr ⟨hdpos, hds.trans_le hsn⟩, ?_⟩
  intro hsd
  have := Nat.le_of_dvd (by omega : 0 < d) hsd
  omega

/-- Choose exactly `k` nonmultiples, retaining the first `s-1` distances. -/
theorem realizing_distances (n k s : ℕ) (hkn : k < n) (hs : 0 < s)
    (hsk : s ≤ k+1) (hns : n ≤ s*(n-k)) :
    ∃ D : Finset ℕ, Ico 1 s ⊆ D ∧ D ⊆ nonmultiples n s ∧ D.card = k := by
  classical
  have hsn : s ≤ n := by omega
  have hL := initial_distances_subset n s hsn
  have hsmall : (Ico 1 s).card ≤ k := by simp only [Nat.card_Ico]; omega
  have hlarge := nonmultiples_card_lower n k s hkn hs hns
  exact exists_subsuperset_card_eq hL hsmall hlarge

/-- Reduction modulo `s` colors a graph all of whose distances are
nonmultiples of `s`. -/
theorem modular_colorable (n s : ℕ) (D : Finset ℕ) (hs : 0 < s)
    (hD : D ⊆ nonmultiples n s) : (distanceGraph n D).Colorable s := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % s, Nat.mod_lt _ hs⟩) ?_⟩
  intro u v huv he
  have he' : u.val % s = v.val % s := congrArg Fin.val he
  have hm : u.val ≡ v.val [MOD s] := he'
  have hnodvd := (mem_filter.mp (hD huv.2)).2
  apply hnodvd
  by_cases h : u.val ≤ v.val
  · rw [Nat.dist_eq_sub_of_le h]
    exact hm.dvd'
  · rw [Nat.dist_eq_sub_of_le_right (by omega)]
    exact hm.symm.dvd'

/-- The first `s` vertices form a clique when distances `1,...,s-1`
are all present. -/
theorem clique_lower (n s : ℕ) (D : Finset ℕ) (hsn : s ≤ n)
    (hD : Ico 1 s ⊆ D) : (s : ℕ∞) ≤ (distanceGraph n D).chromaticNumber := by
  apply SimpleGraph.le_chromaticNumber_of_pairwise_adj
    (ι := Fin s) (by simp) (fun i => (⟨i.val, i.isLt.trans_le hsn⟩ : Fin n))
  intro i j hij
  change (⟨i.val, i.isLt.trans_le hsn⟩ : Fin n) ≠
    ⟨j.val, j.isLt.trans_le hsn⟩ ∧ Nat.dist i.val j.val ∈ D
  refine ⟨?_, hD ?_⟩
  · intro he
    apply hij
    exact Fin.ext (congrArg (fun v : Fin n => v.val) he)
  · apply mem_Ico.mpr
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    by_cases h : i.val ≤ j.val
    · rw [Nat.dist_eq_sub_of_le h]
      exact ⟨by omega, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    · rw [Nat.dist_eq_sub_of_le_right (by omega)]
      exact ⟨by omega, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

theorem realize_chromatic_number (n k s : ℕ) (hkn : k < n) (hs : 0 < s)
    (hsk : s ≤ k+1) (hns : n ≤ s*(n-k)) : s ∈ spectrum n k := by
  obtain ⟨D, hLD, hD, hcard⟩ := realizing_distances n k s hkn hs hsk hns
  refine ⟨D, ?_, hcard, ?_⟩
  · intro d hd
    exact (mem_filter.mp (hD hd)).1
  · exact le_antisymm (modular_colorable n s D hs hD).chromaticNumber_le
      (clique_lower n s D (by omega) hLD)

/-- An integer-only form of the full spectrum theorem. -/
theorem mem_spectrum_iff (n k s : ℕ) (hn : 0 < n) (hkn : k < n) :
    s ∈ spectrum n k ↔ n ≤ s*(n-k) ∧ s ≤ k+1 := by
  constructor
  · rintro ⟨D, hD, hcard, hchi⟩
    constructor
    · have hc : (distanceGraph n D).Colorable s :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hchi])
      obtain ⟨C⟩ := hc
      simpa [hcard] using coloring_card_bound n D hD s C
    · have hu := (colorable_card_add_one n D).chromaticNumber_le
      rw [hchi, hcard] at hu
      exact_mod_cast hu
  · rintro ⟨hns, hsk⟩
    have hs : 0 < s := by
      by_contra h
      have hz : s = 0 := by omega
      simp [hz] at hns
      omega
    exact realize_chromatic_number n k s hkn hs hsk hns

/-- The full Johnson--Kaya--Matzke path-spectrum formula, for all
admissible path sizes and cardinalities of the distance set. -/
theorem spectrum_eq_interval (n k : ℕ) (hn : 2 ≤ n) (_hk : 1 ≤ k) (hkn : k < n) :
    spectrum n k = Set.Icc ⌈(n : ℚ) / (n-k : ℕ)⌉₊ (k+1) := by
  ext s
  rw [mem_spectrum_iff n k s (by omega) hkn, Set.mem_Icc,
    Nat.ceil_le, div_le_iff₀ (by exact_mod_cast (show 0 < n-k by omega))]
  norm_cast

end BabaiPathSpectrum
end

-- ===== from lean/Conjectures/OravcovaSotakBounds.lean =====
section
/-! The general distance-graph upper bound and the complete clique family.
Finite interval colorings are joined by Rado's selection theorem. -/

namespace OravcovaSotak

open scoped BigOperators

theorem finite_coloring_exists (D : List ℕ) (S : Finset ℤ) :
    ∃ c : ℤ → Fin (D.toFinset.card+1),
      ∀ m ∈ S, ∀ n ∈ S, (graph D).Adj m n → c m ≠ c n := by
  classical
  let N := ∑ z ∈ S, z.natAbs
  have hbound : ∀ z ∈ S, -(N : ℤ) ≤ z ∧ z ≤ (N : ℤ) := by
    intro z hz
    have ha : z.natAbs ≤ N := Finset.single_le_sum (fun x _ => Nat.zero_le x.natAbs) hz
    have hb := Int.le_natAbs (a := z)
    have hc := Int.le_natAbs (a := -z)
    rw [Int.natAbs_neg] at hc
    omega
  obtain ⟨f,hf⟩ := BabaiPathSpectrum.ordered_coloring_exists D.toFinset (2*N+1)
  refine ⟨fun z => f (z+(N : ℤ)).toNat, ?_⟩
  intro m hm n hn hadj
  have hmB := hbound m hm
  have hnB := hbound n hn
  have hmC := Int.toNat_of_nonneg (by omega : 0 ≤ m+(N : ℤ))
  have hnC := Int.toNat_of_nonneg (by omega : 0 ≤ n+(N : ℤ))
  have hdC := Int.natCast_natAbs (m-n)
  by_cases hmn : m < n
  · rw [abs_of_nonpos (by omega)] at hdC
    apply hf _ _ (by omega) (by omega)
    have he : (n+(N : ℤ)).toNat-(m+(N : ℤ)).toNat = (m-n).natAbs := by omega
    simpa only [he, List.mem_toFinset] using hadj.2
  · rw [abs_of_nonneg (by omega)] at hdC
    apply Ne.symm
    apply hf _ _ (by have := hadj.1; omega) (by omega)
    have he : (m+(N : ℤ)).toNat-(n+(N : ℤ)).toNat = (m-n).natAbs := by omega
    simpa only [he, List.mem_toFinset] using hadj.2

/-- Every integer distance graph with `k` distinct distances has a proper
coloring with `k+1` colors. -/
theorem distance_colorable_card_add_one (D : List ℕ) :
    (graph D).Colorable (D.toFinset.card+1) := by
  classical
  choose c hc using finite_coloring_exists D
  obtain ⟨f,hf⟩ := Finset.rado_selection c
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro m n hadj
  obtain ⟨S,hS,he⟩ := hf {m,n}
  rw [he m (by simp), he n (by simp)]
  exact hc S m (hS (by simp)) n (hS (by simp)) hadj

theorem distance_colorable_length_add_one (D : List ℕ) :
    (graph D).Colorable (D.length+1) :=
  (distance_colorable_card_add_one D).mono (by have := D.toFinset_card_le; omega)

def cliqueFamily (k s : ℕ) : List ℕ := k*s :: List.range' 1 (k-1)

theorem cliqueFamily_mem (k s d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) (hdk : d < k) :
    d ∈ cliqueFamily k s := by
  apply List.mem_cons_of_mem
  apply List.mem_range'.mpr
  exact ⟨d-1, by omega, by omega⟩

theorem cliqueFamily_pairwise (k s : ℕ) (hk : 2 ≤ k) (n : ℤ) :
    Pairwise (fun i j : Fin k =>
      (graph (cliqueFamily k s)).Adj (n+(i.val : ℤ)) (n+(j.val : ℤ))) := by
  intro i j hne
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  refine ⟨by omega, ?_⟩
  apply cliqueFamily_mem k s _ (by omega)
  · exact Int.natAbs_pos.mpr (by omega)
  · have h := Int.natCast_natAbs (n+(i.val : ℤ)-(n+(j.val : ℤ)))
    have hi := i.isLt
    have hj := j.isLt
    have ha : |n+(i.val : ℤ)-(n+(j.val : ℤ))| < (k : ℤ) := by
      apply abs_lt.mpr
      omega
    omega

theorem cliqueFamily_window_injective (k s : ℕ) (hk : 2 ≤ k)
    (C : (graph (cliqueFamily k s)).Coloring (Fin k)) (n : ℤ) :
    Function.Injective (fun i : Fin k => C (n+(i.val : ℤ))) :=
  C.injective_comp_of_pairwise_adj _ (cliqueFamily_pairwise k s hk n)

def cliqueFamilyCopy (k s : ℕ) (hk : 2 ≤ k) :
    SimpleGraph.Copy (SimpleGraph.completeGraph (Fin k)) (graph (cliqueFamily k s)) where
  toHom := ⟨(fun i => (i.val : ℤ)), by
    intro i j hij
    simpa only [zero_add] using cliqueFamily_pairwise k s hk 0 hij⟩
  injective' := by
    intro i j hij
    exact Fin.ext (Int.natCast_inj.mp hij)

theorem cliqueFamily_has_clique (k s : ℕ) (hk : 2 ≤ k) :
    ∃ S : Finset ℤ, (graph (cliqueFamily k s)).IsNClique k S := by
  have h := SimpleGraph.isNClique_map_copy_top (cliqueFamilyCopy k s hk)
  exact ⟨_,by simpa only [Fintype.card_fin] using h⟩

theorem cliqueFamily_periodic (k s : ℕ) (hk : 2 ≤ k)
    (C : (graph (cliqueFamily k s)).Coloring (Fin k)) :
    Function.Periodic C (k : ℤ) := by
  intro n
  have hsurj := Finite.surjective_of_injective (cliqueFamily_window_injective k s hk C n)
  obtain ⟨i,hi⟩ := hsurj (C (n+(k : ℤ)))
  by_cases hz : i.val = 0
  · simpa only [hz, Nat.cast_zero, add_zero] using hi.symm
  · exfalso
    apply C.valid (v := n+(i.val : ℤ)) (w := n+(k : ℤ)) ?_ hi
    refine ⟨by have := i.isLt; omega, ?_⟩
    apply cliqueFamily_mem k s _ (by omega)
    · exact Int.natAbs_pos.mpr (by have := i.isLt; omega)
    · have hi' := i.isLt
      have ha := Int.natCast_natAbs (n+(i.val : ℤ)-(n+(k : ℤ)))
      rw [abs_of_nonpos (by omega)] at ha
      omega

theorem cliqueFamily_not_colorable (k s : ℕ) (hk : 2 ≤ k) (hs : 0 < s) :
    ¬(graph (cliqueFamily k s)).Colorable k := by
  rintro ⟨C⟩
  have hperiod := cliqueFamily_periodic k s hk C
  have he := (hperiod.int_mul (s : ℤ)) 0
  have hne := coloring_shift C 0 ((k*s : ℕ) : ℤ)
    (by change k*s ∈ cliqueFamily k s; exact List.mem_cons_self)
    (by have hpos : 0 < k*s := Nat.mul_pos (by omega) hs; omega)
  apply hne
  simpa [mul_comm] using he.symm

/-- The unbounded clique family has chromatic number exactly `k+1`. -/
theorem cliqueFamily_chromaticNumber (k s : ℕ) (hk : 2 ≤ k) (hs : 0 < s) :
    (graph (cliqueFamily k s)).chromaticNumber = (k : ℕ∞)+1 := by
  apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
  refine ⟨?_, cliqueFamily_not_colorable k s hk hs⟩
  have h := distance_colorable_length_add_one (cliqueFamily k s)
  have hlen : (cliqueFamily k s).length = k := by
    simp only [cliqueFamily, List.length_cons, List.length_range']
    omega
  simpa only [hlen] using h

end OravcovaSotak
end

-- ===== from lean/Conjectures/OravcovaSotakExceptions.lean =====
section
/-! Exhaustive, kernel-reduced obstructions on the three finite intervals.
A proved color permutation fixes an initial clique's colors. Constraints
are then checked as each remaining color is introduced. -/

namespace OravcovaSotak

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 10000

theorem normalize_clique_coloring {D : List ℕ} {k m : ℕ}
    (C : (graph D).Coloring (Fin k)) (v : Fin m → ℤ)
    (hv : Pairwise (fun i j => (graph D).Adj (v i) (v j))) (hm : m ≤ k) :
    ∃ C' : (graph D).Coloring (Fin k),
      ∀ i : Fin m, C' (v i) = ⟨i.val,i.isLt.trans_le hm⟩ := by
  let g : Fin m → Fin k := fun i => ⟨i.val,i.isLt.trans_le hm⟩
  have hg : Function.Injective g := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin k => x.val) h)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (C ∘ v) g
    (C.injective_comp_of_pairwise_adj v hv) hg
  let C' : (graph D).Coloring (Fin k) := SimpleGraph.Coloring.mk (σ ∘ C)
    (by intro a b hab he; exact C.valid hab (σ.injective he))
  exact ⟨C',hσ⟩

theorem exceptional5a_finite :
    (0 : Fin 5) ≠ (1 : Fin 5) →
    (0 : Fin 5) ≠ (2 : Fin 5) →
    (1 : Fin 5) ≠ (2 : Fin 5) →
    (0 : Fin 5) ≠ (3 : Fin 5) →
    (1 : Fin 5) ≠ (3 : Fin 5) →
    (2 : Fin 5) ≠ (3 : Fin 5) →
    ∀ c4 : Fin 5,
    (1 : Fin 5) ≠ c4 →
    (2 : Fin 5) ≠ c4 →
    (3 : Fin 5) ≠ c4 →
    ∀ c5 : Fin 5,
    (0 : Fin 5) ≠ c5 →
    (2 : Fin 5) ≠ c5 →
    (3 : Fin 5) ≠ c5 →
    c4 ≠ c5 →
    ∀ c6 : Fin 5,
    (1 : Fin 5) ≠ c6 →
    (3 : Fin 5) ≠ c6 →
    c4 ≠ c6 →
    c5 ≠ c6 →
    ∀ c7 : Fin 5,
    (2 : Fin 5) ≠ c7 →
    c4 ≠ c7 →
    c5 ≠ c7 →
    c6 ≠ c7 →
    ∀ c8 : Fin 5,
    (0 : Fin 5) ≠ c8 →
    (3 : Fin 5) ≠ c8 →
    c5 ≠ c8 →
    c6 ≠ c8 →
    c7 ≠ c8 →
    ∀ c9 : Fin 5,
    (1 : Fin 5) ≠ c9 →
    c4 ≠ c9 →
    c6 ≠ c9 →
    c7 ≠ c9 →
    c8 ≠ c9 →
    ∀ c10 : Fin 5,
    (2 : Fin 5) ≠ c10 →
    c5 ≠ c10 →
    c7 ≠ c10 →
    c8 ≠ c10 →
    c9 ≠ c10 →
    ∀ c11 : Fin 5,
    (3 : Fin 5) ≠ c11 →
    c6 ≠ c11 →
    c8 ≠ c11 →
    c9 ≠ c11 →
    c10 ≠ c11 →
    ∀ c12 : Fin 5,
    c4 ≠ c12 →
    c7 ≠ c12 →
    c9 ≠ c12 →
    c10 ≠ c12 →
    c11 ≠ c12 →
    False := by
  decide +kernel

theorem exceptional5a_not_colorable : ¬(graph [1,2,3,5,8]).Colorable 5 := by
  rintro ⟨C⟩
  obtain ⟨C',hc⟩ := normalize_clique_coloring C ![0,1,2,3] (by unfold Pairwise; decide +kernel) (by decide)
  have h0 : C' 0 = 0 := hc 0
  have h1 : C' 1 = 1 := hc 1
  have h2 : C' 2 = 2 := hc 2
  have h3 : C' 3 = 3 := hc 3
  exact exceptional5a_finite
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (C' 4)
    (by simpa only [h1] using C'.valid (v := 1) (w := 4) (by decide +kernel))
    (by simpa only [h2] using C'.valid (v := 2) (w := 4) (by decide +kernel))
    (by simpa only [h3] using C'.valid (v := 3) (w := 4) (by decide +kernel))
    (C' 5)
    (by simpa only [h0] using C'.valid (v := 0) (w := 5) (by decide +kernel))
    (by simpa only [h2] using C'.valid (v := 2) (w := 5) (by decide +kernel))
    (by simpa only [h3] using C'.valid (v := 3) (w := 5) (by decide +kernel))
    (C'.valid (v := 4) (w := 5) (by decide +kernel))
    (C' 6)
    (by simpa only [h1] using C'.valid (v := 1) (w := 6) (by decide +kernel))
    (by simpa only [h3] using C'.valid (v := 3) (w := 6) (by decide +kernel))
    (C'.valid (v := 4) (w := 6) (by decide +kernel))
    (C'.valid (v := 5) (w := 6) (by decide +kernel))
    (C' 7)
    (by simpa only [h2] using C'.valid (v := 2) (w := 7) (by decide +kernel))
    (C'.valid (v := 4) (w := 7) (by decide +kernel))
    (C'.valid (v := 5) (w := 7) (by decide +kernel))
    (C'.valid (v := 6) (w := 7) (by decide +kernel))
    (C' 8)
    (by simpa only [h0] using C'.valid (v := 0) (w := 8) (by decide +kernel))
    (by simpa only [h3] using C'.valid (v := 3) (w := 8) (by decide +kernel))
    (C'.valid (v := 5) (w := 8) (by decide +kernel))
    (C'.valid (v := 6) (w := 8) (by decide +kernel))
    (C'.valid (v := 7) (w := 8) (by decide +kernel))
    (C' 9)
    (by simpa only [h1] using C'.valid (v := 1) (w := 9) (by decide +kernel))
    (C'.valid (v := 4) (w := 9) (by decide +kernel))
    (C'.valid (v := 6) (w := 9) (by decide +kernel))
    (C'.valid (v := 7) (w := 9) (by decide +kernel))
    (C'.valid (v := 8) (w := 9) (by decide +kernel))
    (C' 10)
    (by simpa only [h2] using C'.valid (v := 2) (w := 10) (by decide +kernel))
    (C'.valid (v := 5) (w := 10) (by decide +kernel))
    (C'.valid (v := 7) (w := 10) (by decide +kernel))
    (C'.valid (v := 8) (w := 10) (by decide +kernel))
    (C'.valid (v := 9) (w := 10) (by decide +kernel))
    (C' 11)
    (by simpa only [h3] using C'.valid (v := 3) (w := 11) (by decide +kernel))
    (C'.valid (v := 6) (w := 11) (by decide +kernel))
    (C'.valid (v := 8) (w := 11) (by decide +kernel))
    (C'.valid (v := 9) (w := 11) (by decide +kernel))
    (C'.valid (v := 10) (w := 11) (by decide +kernel))
    (C' 12)
    (C'.valid (v := 4) (w := 12) (by decide +kernel))
    (C'.valid (v := 7) (w := 12) (by decide +kernel))
    (C'.valid (v := 9) (w := 12) (by decide +kernel))
    (C'.valid (v := 10) (w := 12) (by decide +kernel))
    (C'.valid (v := 11) (w := 12) (by decide +kernel))

theorem exceptional5a_chromaticNumber : (graph [1,2,3,5,8]).chromaticNumber = 6 := by
  apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
  exact ⟨distance_colorable_length_add_one [1,2,3,5,8], exceptional5a_not_colorable⟩

theorem exceptional5b_finite :
    (0 : Fin 5) ≠ (1 : Fin 5) →
    ∀ c2 : Fin 5,
    (1 : Fin 5) ≠ c2 →
    ∀ c3 : Fin 5,
    c2 ≠ c3 →
    ∀ c4 : Fin 5,
    (0 : Fin 5) ≠ c4 →
    c3 ≠ c4 →
    (0 : Fin 5) ≠ (2 : Fin 5) →
    (1 : Fin 5) ≠ (2 : Fin 5) →
    c4 ≠ (2 : Fin 5) →
    (0 : Fin 5) ≠ (3 : Fin 5) →
    (1 : Fin 5) ≠ (3 : Fin 5) →
    c2 ≠ (3 : Fin 5) →
    (2 : Fin 5) ≠ (3 : Fin 5) →
    ∀ c7 : Fin 5,
    (0 : Fin 5) ≠ c7 →
    (1 : Fin 5) ≠ c7 →
    c2 ≠ c7 →
    c3 ≠ c7 →
    (3 : Fin 5) ≠ c7 →
    ∀ c8 : Fin 5,
    (1 : Fin 5) ≠ c8 →
    c2 ≠ c8 →
    c3 ≠ c8 →
    c4 ≠ c8 →
    c7 ≠ c8 →
    ∀ c9 : Fin 5,
    c2 ≠ c9 →
    c3 ≠ c9 →
    c4 ≠ c9 →
    (2 : Fin 5) ≠ c9 →
    c8 ≠ c9 →
    ∀ c10 : Fin 5,
    c3 ≠ c10 →
    c4 ≠ c10 →
    (2 : Fin 5) ≠ c10 →
    (3 : Fin 5) ≠ c10 →
    c9 ≠ c10 →
    ∀ c11 : Fin 5,
    c4 ≠ c11 →
    (2 : Fin 5) ≠ c11 →
    (3 : Fin 5) ≠ c11 →
    c7 ≠ c11 →
    c10 ≠ c11 →
    ∀ c12 : Fin 5,
    (2 : Fin 5) ≠ c12 →
    (3 : Fin 5) ≠ c12 →
    c7 ≠ c12 →
    c8 ≠ c12 →
    c11 ≠ c12 →
    ∀ c13 : Fin 5,
    (3 : Fin 5) ≠ c13 →
    c7 ≠ c13 →
    c8 ≠ c13 →
    c9 ≠ c13 →
    c12 ≠ c13 →
    ∀ c14 : Fin 5,
    c7 ≠ c14 →
    c8 ≠ c14 →
    c9 ≠ c14 →
    c10 ≠ c14 →
    c13 ≠ c14 →
    ∀ c15 : Fin 5,
    c8 ≠ c15 →
    c9 ≠ c15 →
    c10 ≠ c15 →
    c11 ≠ c15 →
    c14 ≠ c15 →
    ∀ c16 : Fin 5,
    c9 ≠ c16 →
    c10 ≠ c16 →
    c11 ≠ c16 →
    c12 ≠ c16 →
    c15 ≠ c16 →
    False := by
  decide +kernel

theorem exceptional5b_not_colorable : ¬(graph [1,4,5,6,7]).Colorable 5 := by
  rintro ⟨C⟩
  obtain ⟨C',hc⟩ := normalize_clique_coloring C ![0,1,5,6] (by unfold Pairwise; decide +kernel) (by decide)
  have h0 : C' 0 = 0 := hc 0
  have h1 : C' 1 = 1 := hc 1
  have h5 : C' 5 = 2 := hc 2
  have h6 : C' 6 = 3 := hc 3
  exact exceptional5b_finite
    (by decide +kernel)
    (C' 2)
    (by simpa only [h1] using C'.valid (v := 1) (w := 2) (by decide +kernel))
    (C' 3)
    (C'.valid (v := 2) (w := 3) (by decide +kernel))
    (C' 4)
    (by simpa only [h0] using C'.valid (v := 0) (w := 4) (by decide +kernel))
    (C'.valid (v := 3) (w := 4) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by simpa only [h5] using C'.valid (v := 4) (w := 5) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by simpa only [h6] using C'.valid (v := 2) (w := 6) (by decide +kernel))
    (by decide +kernel)
    (C' 7)
    (by simpa only [h0] using C'.valid (v := 0) (w := 7) (by decide +kernel))
    (by simpa only [h1] using C'.valid (v := 1) (w := 7) (by decide +kernel))
    (C'.valid (v := 2) (w := 7) (by decide +kernel))
    (C'.valid (v := 3) (w := 7) (by decide +kernel))
    (by simpa only [h6] using C'.valid (v := 6) (w := 7) (by decide +kernel))
    (C' 8)
    (by simpa only [h1] using C'.valid (v := 1) (w := 8) (by decide +kernel))
    (C'.valid (v := 2) (w := 8) (by decide +kernel))
    (C'.valid (v := 3) (w := 8) (by decide +kernel))
    (C'.valid (v := 4) (w := 8) (by decide +kernel))
    (C'.valid (v := 7) (w := 8) (by decide +kernel))
    (C' 9)
    (C'.valid (v := 2) (w := 9) (by decide +kernel))
    (C'.valid (v := 3) (w := 9) (by decide +kernel))
    (C'.valid (v := 4) (w := 9) (by decide +kernel))
    (by simpa only [h5] using C'.valid (v := 5) (w := 9) (by decide +kernel))
    (C'.valid (v := 8) (w := 9) (by decide +kernel))
    (C' 10)
    (C'.valid (v := 3) (w := 10) (by decide +kernel))
    (C'.valid (v := 4) (w := 10) (by decide +kernel))
    (by simpa only [h5] using C'.valid (v := 5) (w := 10) (by decide +kernel))
    (by simpa only [h6] using C'.valid (v := 6) (w := 10) (by decide +kernel))
    (C'.valid (v := 9) (w := 10) (by decide +kernel))
    (C' 11)
    (C'.valid (v := 4) (w := 11) (by decide +kernel))
    (by simpa only [h5] using C'.valid (v := 5) (w := 11) (by decide +kernel))
    (by simpa only [h6] using C'.valid (v := 6) (w := 11) (by decide +kernel))
    (C'.valid (v := 7) (w := 11) (by decide +kernel))
    (C'.valid (v := 10) (w := 11) (by decide +kernel))
    (C' 12)
    (by simpa only [h5] using C'.valid (v := 5) (w := 12) (by decide +kernel))
    (by simpa only [h6] using C'.valid (v := 6) (w := 12) (by decide +kernel))
    (C'.valid (v := 7) (w := 12) (by decide +kernel))
    (C'.valid (v := 8) (w := 12) (by decide +kernel))
    (C'.valid (v := 11) (w := 12) (by decide +kernel))
    (C' 13)
    (by simpa only [h6] using C'.valid (v := 6) (w := 13) (by decide +kernel))
    (C'.valid (v := 7) (w := 13) (by decide +kernel))
    (C'.valid (v := 8) (w := 13) (by decide +kernel))
    (C'.valid (v := 9) (w := 13) (by decide +kernel))
    (C'.valid (v := 12) (w := 13) (by decide +kernel))
    (C' 14)
    (C'.valid (v := 7) (w := 14) (by decide +kernel))
    (C'.valid (v := 8) (w := 14) (by decide +kernel))
    (C'.valid (v := 9) (w := 14) (by decide +kernel))
    (C'.valid (v := 10) (w := 14) (by decide +kernel))
    (C'.valid (v := 13) (w := 14) (by decide +kernel))
    (C' 15)
    (C'.valid (v := 8) (w := 15) (by decide +kernel))
    (C'.valid (v := 9) (w := 15) (by decide +kernel))
    (C'.valid (v := 10) (w := 15) (by decide +kernel))
    (C'.valid (v := 11) (w := 15) (by decide +kernel))
    (C'.valid (v := 14) (w := 15) (by decide +kernel))
    (C' 16)
    (C'.valid (v := 9) (w := 16) (by decide +kernel))
    (C'.valid (v := 10) (w := 16) (by decide +kernel))
    (C'.valid (v := 11) (w := 16) (by decide +kernel))
    (C'.valid (v := 12) (w := 16) (by decide +kernel))
    (C'.valid (v := 15) (w := 16) (by decide +kernel))

theorem exceptional5b_chromaticNumber : (graph [1,4,5,6,7]).chromaticNumber = 6 := by
  apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
  exact ⟨distance_colorable_length_add_one [1,4,5,6,7], exceptional5b_not_colorable⟩

theorem exceptional7_finite :
    (0 : Fin 7) ≠ (1 : Fin 7) →
    (0 : Fin 7) ≠ (2 : Fin 7) →
    (1 : Fin 7) ≠ (2 : Fin 7) →
    (0 : Fin 7) ≠ (3 : Fin 7) →
    (1 : Fin 7) ≠ (3 : Fin 7) →
    (2 : Fin 7) ≠ (3 : Fin 7) →
    (0 : Fin 7) ≠ (4 : Fin 7) →
    (1 : Fin 7) ≠ (4 : Fin 7) →
    (2 : Fin 7) ≠ (4 : Fin 7) →
    (3 : Fin 7) ≠ (4 : Fin 7) →
    (0 : Fin 7) ≠ (5 : Fin 7) →
    (1 : Fin 7) ≠ (5 : Fin 7) →
    (2 : Fin 7) ≠ (5 : Fin 7) →
    (3 : Fin 7) ≠ (5 : Fin 7) →
    (4 : Fin 7) ≠ (5 : Fin 7) →
    ∀ c6 : Fin 7,
    (1 : Fin 7) ≠ c6 →
    (2 : Fin 7) ≠ c6 →
    (3 : Fin 7) ≠ c6 →
    (4 : Fin 7) ≠ c6 →
    (5 : Fin 7) ≠ c6 →
    ∀ c7 : Fin 7,
    (0 : Fin 7) ≠ c7 →
    (2 : Fin 7) ≠ c7 →
    (3 : Fin 7) ≠ c7 →
    (4 : Fin 7) ≠ c7 →
    (5 : Fin 7) ≠ c7 →
    c6 ≠ c7 →
    ∀ c8 : Fin 7,
    (1 : Fin 7) ≠ c8 →
    (3 : Fin 7) ≠ c8 →
    (4 : Fin 7) ≠ c8 →
    (5 : Fin 7) ≠ c8 →
    c6 ≠ c8 →
    c7 ≠ c8 →
    ∀ c9 : Fin 7,
    (2 : Fin 7) ≠ c9 →
    (4 : Fin 7) ≠ c9 →
    (5 : Fin 7) ≠ c9 →
    c6 ≠ c9 →
    c7 ≠ c9 →
    c8 ≠ c9 →
    ∀ c10 : Fin 7,
    (3 : Fin 7) ≠ c10 →
    (5 : Fin 7) ≠ c10 →
    c6 ≠ c10 →
    c7 ≠ c10 →
    c8 ≠ c10 →
    c9 ≠ c10 →
    ∀ c11 : Fin 7,
    (4 : Fin 7) ≠ c11 →
    c6 ≠ c11 →
    c7 ≠ c11 →
    c8 ≠ c11 →
    c9 ≠ c11 →
    c10 ≠ c11 →
    ∀ c12 : Fin 7,
    (0 : Fin 7) ≠ c12 →
    (5 : Fin 7) ≠ c12 →
    c7 ≠ c12 →
    c8 ≠ c12 →
    c9 ≠ c12 →
    c10 ≠ c12 →
    c11 ≠ c12 →
    ∀ c13 : Fin 7,
    (1 : Fin 7) ≠ c13 →
    c6 ≠ c13 →
    c8 ≠ c13 →
    c9 ≠ c13 →
    c10 ≠ c13 →
    c11 ≠ c13 →
    c12 ≠ c13 →
    ∀ c14 : Fin 7,
    (2 : Fin 7) ≠ c14 →
    c7 ≠ c14 →
    c9 ≠ c14 →
    c10 ≠ c14 →
    c11 ≠ c14 →
    c12 ≠ c14 →
    c13 ≠ c14 →
    ∀ c15 : Fin 7,
    (3 : Fin 7) ≠ c15 →
    c8 ≠ c15 →
    c10 ≠ c15 →
    c11 ≠ c15 →
    c12 ≠ c15 →
    c13 ≠ c15 →
    c14 ≠ c15 →
    ∀ c16 : Fin 7,
    (4 : Fin 7) ≠ c16 →
    c9 ≠ c16 →
    c11 ≠ c16 →
    c12 ≠ c16 →
    c13 ≠ c16 →
    c14 ≠ c16 →
    c15 ≠ c16 →
    ∀ c17 : Fin 7,
    (5 : Fin 7) ≠ c17 →
    c10 ≠ c17 →
    c12 ≠ c17 →
    c13 ≠ c17 →
    c14 ≠ c17 →
    c15 ≠ c17 →
    c16 ≠ c17 →
    ∀ c18 : Fin 7,
    c6 ≠ c18 →
    c11 ≠ c18 →
    c13 ≠ c18 →
    c14 ≠ c18 →
    c15 ≠ c18 →
    c16 ≠ c18 →
    c17 ≠ c18 →
    False := by
  decide +kernel

theorem exceptional7_not_colorable : ¬(graph [1,2,3,4,5,7,12]).Colorable 7 := by
  rintro ⟨C⟩
  obtain ⟨C',hc⟩ := normalize_clique_coloring C ![0,1,2,3,4,5] (by unfold Pairwise; decide +kernel) (by decide)
  have h0 : C' 0 = 0 := hc 0
  have h1 : C' 1 = 1 := hc 1
  have h2 : C' 2 = 2 := hc 2
  have h3 : C' 3 = 3 := hc 3
  have h4 : C' 4 = 4 := hc 4
  have h5 : C' 5 = 5 := hc 5
  exact exceptional7_finite
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (C' 6)
    (by simpa only [h1] using C'.valid (v := 1) (w := 6) (by decide +kernel))
    (by simpa only [h2] using C'.valid (v := 2) (w := 6) (by decide +kernel))
    (by simpa only [h3] using C'.valid (v := 3) (w := 6) (by decide +kernel))
    (by simpa only [h4] using C'.valid (v := 4) (w := 6) (by decide +kernel))
    (by simpa only [h5] using C'.valid (v := 5) (w := 6) (by decide +kernel))
    (C' 7)
    (by simpa only [h0] using C'.valid (v := 0) (w := 7) (by decide +kernel))
    (by simpa only [h2] using C'.valid (v := 2) (w := 7) (by decide +kernel))
    (by simpa only [h3] using C'.valid (v := 3) (w := 7) (by decide +kernel))
    (by simpa only [h4] using C'.valid (v := 4) (w := 7) (by decide +kernel))
    (by simpa only [h5] using C'.valid (v := 5) (w := 7) (by decide +kernel))
    (C'.valid (v := 6) (w := 7) (by decide +kernel))
    (C' 8)
    (by simpa only [h1] using C'.valid (v := 1) (w := 8) (by decide +kernel))
    (by simpa only [h3] using C'.valid (v := 3) (w := 8) (by decide +kernel))
    (by simpa only [h4] using C'.valid (v := 4) (w := 8) (by decide +kernel))
    (by simpa only [h5] using C'.valid (v := 5) (w := 8) (by decide +kernel))
    (C'.valid (v := 6) (w := 8) (by decide +kernel))
    (C'.valid (v := 7) (w := 8) (by decide +kernel))
    (C' 9)
    (by simpa only [h2] using C'.valid (v := 2) (w := 9) (by decide +kernel))
    (by simpa only [h4] using C'.valid (v := 4) (w := 9) (by decide +kernel))
    (by simpa only [h5] using C'.valid (v := 5) (w := 9) (by decide +kernel))
    (C'.valid (v := 6) (w := 9) (by decide +kernel))
    (C'.valid (v := 7) (w := 9) (by decide +kernel))
    (C'.valid (v := 8) (w := 9) (by decide +kernel))
    (C' 10)
    (by simpa only [h3] using C'.valid (v := 3) (w := 10) (by decide +kernel))
    (by simpa only [h5] using C'.valid (v := 5) (w := 10) (by decide +kernel))
    (C'.valid (v := 6) (w := 10) (by decide +kernel))
    (C'.valid (v := 7) (w := 10) (by decide +kernel))
    (C'.valid (v := 8) (w := 10) (by decide +kernel))
    (C'.valid (v := 9) (w := 10) (by decide +kernel))
    (C' 11)
    (by simpa only [h4] using C'.valid (v := 4) (w := 11) (by decide +kernel))
    (C'.valid (v := 6) (w := 11) (by decide +kernel))
    (C'.valid (v := 7) (w := 11) (by decide +kernel))
    (C'.valid (v := 8) (w := 11) (by decide +kernel))
    (C'.valid (v := 9) (w := 11) (by decide +kernel))
    (C'.valid (v := 10) (w := 11) (by decide +kernel))
    (C' 12)
    (by simpa only [h0] using C'.valid (v := 0) (w := 12) (by decide +kernel))
    (by simpa only [h5] using C'.valid (v := 5) (w := 12) (by decide +kernel))
    (C'.valid (v := 7) (w := 12) (by decide +kernel))
    (C'.valid (v := 8) (w := 12) (by decide +kernel))
    (C'.valid (v := 9) (w := 12) (by decide +kernel))
    (C'.valid (v := 10) (w := 12) (by decide +kernel))
    (C'.valid (v := 11) (w := 12) (by decide +kernel))
    (C' 13)
    (by simpa only [h1] using C'.valid (v := 1) (w := 13) (by decide +kernel))
    (C'.valid (v := 6) (w := 13) (by decide +kernel))
    (C'.valid (v := 8) (w := 13) (by decide +kernel))
    (C'.valid (v := 9) (w := 13) (by decide +kernel))
    (C'.valid (v := 10) (w := 13) (by decide +kernel))
    (C'.valid (v := 11) (w := 13) (by decide +kernel))
    (C'.valid (v := 12) (w := 13) (by decide +kernel))
    (C' 14)
    (by simpa only [h2] using C'.valid (v := 2) (w := 14) (by decide +kernel))
    (C'.valid (v := 7) (w := 14) (by decide +kernel))
    (C'.valid (v := 9) (w := 14) (by decide +kernel))
    (C'.valid (v := 10) (w := 14) (by decide +kernel))
    (C'.valid (v := 11) (w := 14) (by decide +kernel))
    (C'.valid (v := 12) (w := 14) (by decide +kernel))
    (C'.valid (v := 13) (w := 14) (by decide +kernel))
    (C' 15)
    (by simpa only [h3] using C'.valid (v := 3) (w := 15) (by decide +kernel))
    (C'.valid (v := 8) (w := 15) (by decide +kernel))
    (C'.valid (v := 10) (w := 15) (by decide +kernel))
    (C'.valid (v := 11) (w := 15) (by decide +kernel))
    (C'.valid (v := 12) (w := 15) (by decide +kernel))
    (C'.valid (v := 13) (w := 15) (by decide +kernel))
    (C'.valid (v := 14) (w := 15) (by decide +kernel))
    (C' 16)
    (by simpa only [h4] using C'.valid (v := 4) (w := 16) (by decide +kernel))
    (C'.valid (v := 9) (w := 16) (by decide +kernel))
    (C'.valid (v := 11) (w := 16) (by decide +kernel))
    (C'.valid (v := 12) (w := 16) (by decide +kernel))
    (C'.valid (v := 13) (w := 16) (by decide +kernel))
    (C'.valid (v := 14) (w := 16) (by decide +kernel))
    (C'.valid (v := 15) (w := 16) (by decide +kernel))
    (C' 17)
    (by simpa only [h5] using C'.valid (v := 5) (w := 17) (by decide +kernel))
    (C'.valid (v := 10) (w := 17) (by decide +kernel))
    (C'.valid (v := 12) (w := 17) (by decide +kernel))
    (C'.valid (v := 13) (w := 17) (by decide +kernel))
    (C'.valid (v := 14) (w := 17) (by decide +kernel))
    (C'.valid (v := 15) (w := 17) (by decide +kernel))
    (C'.valid (v := 16) (w := 17) (by decide +kernel))
    (C' 18)
    (C'.valid (v := 6) (w := 18) (by decide +kernel))
    (C'.valid (v := 11) (w := 18) (by decide +kernel))
    (C'.valid (v := 13) (w := 18) (by decide +kernel))
    (C'.valid (v := 14) (w := 18) (by decide +kernel))
    (C'.valid (v := 15) (w := 18) (by decide +kernel))
    (C'.valid (v := 16) (w := 18) (by decide +kernel))
    (C'.valid (v := 17) (w := 18) (by decide +kernel))

theorem exceptional7_chromaticNumber : (graph [1,2,3,4,5,7,12]).chromaticNumber = 8 := by
  apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
  exact ⟨distance_colorable_length_add_one [1,2,3,4,5,7,12], exceptional7_not_colorable⟩

end OravcovaSotak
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
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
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

theorem folded_eq_of_add_mod_zero {m a b : ℕ} (hm : 0 < m)
    (h : (a+b)%m=0) : folded m a = folded m b := by
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  have hab : (a%m+b%m)%m=0 := (Nat.add_mod a b m).symm.trans h
  have hs : a%m+b%m=0 ∨ a%m+b%m=m := by
    by_cases hlt : a%m+b%m < m
    · left
      simpa only [Nat.mod_eq_of_lt hlt] using hab
    · right
      have hsub : a%m+b%m-m < m := by omega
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

theorem folded_mul_negResidue (m a t : ℕ) (hm : 0 < m) :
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
theorem folded_mul_folded (m a t : ℕ) (hm : 0 < m) :
    folded m (t*folded m a) = folded m (t*a) := by
  by_cases ha : a%m≤ m-a%m
  · have he : folded m a = a%m := min_eq_left ha
    rw [he]
    exact folded_eq_of_mod_eq (by simp [Nat.mul_mod])
  · have he : folded m a = m-a%m := min_eq_right (by omega)
    rw [he]
    exact folded_mul_negResidue m a t hm

theorem witness_folded_speeds (k m t : ℕ) (ds : List ℕ) (hm : 0 < m) :
    Witness k m t (ds.map (folded m)) ↔ Witness k m t ds := by
  simp only [Witness,List.forall_mem_map,folded_mul_folded m _ t hm]

theorem witness_negated_speeds (k m t : ℕ) (ds : List ℕ) (hm : 0 < m) :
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

theorem hasWitness_folded_unit {k m u v : ℕ} (hm : 0 < m)
    (h : (u*v)%m=1%m) (ds : List ℕ) :
    HasWitness k m (ds.map (fun d => folded m (u*d))) ↔ HasWitness k m ds := by
  have hh : ds.map (fun d => folded m (u*d)) = (ds.map (u*·)).map (folded m) := by
    simp only [List.map_map,Function.comp_def]
  rw [hh]
  exact (exists_congr (fun t => witness_folded_speeds k m t _ hm)).trans
    (hasWitness_unit h ds)

end Loneliness.Modular
end

-- ===== from lean/Conjectures/LonelinessProductFamily.lean =====
section
/-! Arithmetic reduction for a primitive list consisting of a scaled base
and one additional speed. A coprime phase grid keeps all base phases fixed
and places the additional phase within `1/(2*A)` of one half. -/

namespace Loneliness.ProductFamily

open CriticalFamilies Normalization

def speeds (W : List ℕ) (A b : ℕ) : List ℕ := W.map (fun w => A*w) ++ [b]

theorem gcd_append_singleton (W : List ℕ) (b : ℕ) :
    gcd (W ++ [b]) = Nat.gcd (gcd W) b := by
  induction W with
  | nil => simp [Normalization.gcd]
  | cons w W ih =>
    change Nat.gcd w (gcd (W ++ [b])) = Nat.gcd (Nat.gcd w (gcd W)) b
    rw [ih, Nat.gcd_assoc]

theorem primitive_product_coprime (W : List ℕ) (hW : gcd W = 1) (A b : ℕ)
    (hprimitive : gcd (speeds W A b) = 1) : Nat.Coprime b A := by
  have h := hprimitive
  rw [speeds, gcd_append_singleton, gcd_scale, hW, Nat.mul_one] at h
  exact (Nat.coprime_iff_gcd_eq_one.mpr h).symm

/-- The integer phase shift need not lie in a fixed interval. The actual
real-time value is periodic, so every resulting time remains valid. -/
theorem phase_grid_witness (A b : ℕ) (hA : 0 < A) (hcop : Nat.Coprime b A)
    (t₀ : ℝ) :
    ∃ (u : ℝ) (j : ℤ), (A : ℝ)*u = t₀ + (j : ℝ) ∧
      (1/2 - 1/(2*(A : ℝ))) ≤ distance ((b : ℝ)*u) := by
  let z : ℤ := round ((A : ℝ)/2 - (b : ℝ)*t₀)
  let j : ℤ := z * Nat.gcdA b A
  let k : ℤ := -z * Nat.gcdB b A
  have hbezout : (1 : ℤ) = (b : ℤ)*Nat.gcdA b A + (A : ℤ)*Nat.gcdB b A := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab b A
  have hmul : (b : ℤ)*j = z + (A : ℤ)*k := by
    dsimp [j,k]
    nlinarith [congrArg (fun q : ℤ => z*q) hbezout]
  have hmulR : (b : ℝ)*(j : ℝ) = (z : ℝ) + (A : ℝ)*(k : ℝ) := by
    exact_mod_cast hmul
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  let u : ℝ := (t₀ + (j : ℝ))/(A : ℝ)
  have hAu : (A : ℝ)*u = t₀ + (j : ℝ) := by
    dsimp [u]
    field_simp
  have hbu : (b : ℝ)*u - (k : ℝ) = ((b : ℝ)*t₀ + (z : ℝ))/(A : ℝ) := by
    dsimp [u]
    field_simp
    nlinarith [hmulR]
  have hround : |(A : ℝ)/2 - (b : ℝ)*t₀ - (z : ℝ)| ≤ 1/2 :=
    abs_sub_round _
  have hlo := (abs_le.mp hround).1
  have hhi := (abs_le.mp hround).2
  have hleft : (1/2 - 1/(2*(A : ℝ)))*(A : ℝ) = (A : ℝ)/2 - 1/2 := by
    field_simp
  have hright : (1 - (1/2 - 1/(2*(A : ℝ))))*(A : ℝ) = (A : ℝ)/2 + 1/2 := by
    field_simp
    ring
  refine ⟨u,j,hAu,distance_lower_of_cell (k := k) ?_ ?_⟩
  · rw [hbu]
    apply (le_div_iff₀ hAR).mpr
    rw [hleft]
    linarith
  · rw [hbu]
    apply (div_le_iff₀ hAR).mpr
    rw [hright]
    linarith

/-- A lower bound for the actual supremum, at every chosen base time. -/
theorem phase_grid_value_lower (W : List ℕ) (A b : ℕ) (hA : 0 < A)
    (hcop : Nat.Coprime b A) (t₀ : ℝ) :
    min (clearance W t₀) (1/2 - 1/(2*(A : ℝ))) ≤ value (speeds W A b) := by
  obtain ⟨u,j,hAu,hbu⟩ := phase_grid_witness A b hA hcop t₀
  apply le_trans (b := clearance (speeds W A b) u)
  · apply le_clearance ((min_le_left _ _).trans (clearance_le_half W t₀))
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
      have he : ((A*w : ℕ) : ℝ)*u = (w : ℝ)*t₀ + (((w : ℤ)*j : ℤ) : ℝ) := by
        calc
          _ = (w : ℝ)*((A : ℝ)*u) := by push_cast; ring
          _ = (w : ℝ)*(t₀ + (j : ℝ)) := by rw [hAu]
          _ = _ := by push_cast; ring
      rw [he, distance_add_int]
      exact (min_le_left _ _).trans (clearance_le_of_mem hw t₀)
    · have hdb : d = b := List.mem_singleton.mp hd
      subst d
      exact (min_le_right _ _).trans hbu
  · exact le_value_any _ u

theorem nonzero_residue_clearance (n : ℕ) (hn : 2 ≤ n) (W : List ℕ)
    (hres : ∀ w ∈ W, w%n ≠ 0) :
    (1 : ℝ)/n ≤ clearance W (1/(n : ℝ)) := by
  have hnpos : 0 < n := by omega
  have hw : Modular.Witness n n 1 W := by
    intro w hw
    have hlt := Nat.mod_lt w hnpos
    have hne := hres w hw
    have hf : 1 ≤ Modular.folded n w := by unfold Modular.folded; omega
    simpa only [Nat.one_mul, Nat.mul_one] using Nat.mul_le_mul_left n hf
  simpa only [Nat.cast_one] using Modular.witness_clearance_lower hn hnpos hw

theorem nonzero_residue_value (n : ℕ) (hn : 2 ≤ n) (W : List ℕ)
    (hres : ∀ w ∈ W, w%n ≠ 0) : (1 : ℝ)/n ≤ value W :=
  (nonzero_residue_clearance n hn W hres).trans (le_value_any W (1/(n : ℝ)))

theorem dilation_value_lower (n : ℕ) (hn : 4 ≤ n) (W : List ℕ)
    (hres : ∀ w ∈ W, w%n ≠ 0) (A b : ℕ) (hA : 2 ≤ A)
    (hcop : Nat.Coprime b A) : (1 : ℝ)/n ≤ value (speeds W A b) := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hAr : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hnquarter : (1 : ℝ)/n ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) hnr
  have hAquarter : (1 : ℝ)/(2*(A : ℝ)) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith : (4 : ℝ) ≤ 2*(A : ℝ))
  apply le_trans (b := min (clearance W (1/(n : ℝ))) (1/2 - 1/(2*(A : ℝ))))
  · exact le_min (nonzero_residue_clearance n (by omega) W hres) (by linarith)
  · exact phase_grid_value_lower W A b (by omega) hcop (1/(n : ℝ))

/-- In a positive primitive product family below `1/n`, the scale factor
is one and the additional speed is divisible by `n`. All parameters are
unbounded; the proof uses no modular search table. -/
theorem below_threshold_reduction (n : ℕ) (hn : 4 ≤ n)
    (W : List ℕ) (hW : gcd W = 1) (hres : ∀ w ∈ W, w%n ≠ 0)
    (A b : ℕ) (hA : 0 < A) (_hb : 0 < b)
    (hprimitive : gcd (speeds W A b) = 1)
    (hbelow : value (speeds W A b) < (1 : ℝ)/n) : A = 1 ∧ n ∣ b := by
  have hcop := primitive_product_coprime W hW A b hprimitive
  have hAone : A = 1 := by
    by_contra hne
    have hbound := dilation_value_lower n hn W hres A b (by omega) hcop
    exact (not_le_of_gt hbelow) hbound
  refine ⟨hAone,?_⟩
  by_contra hdiv
  have hbmod : b%n ≠ 0 := fun hz => hdiv (Nat.dvd_of_mod_eq_zero hz)
  have hspeeds : speeds W A b = W ++ [b] := by simp [speeds,hAone]
  rw [hspeeds] at hbelow
  apply (not_le_of_gt hbelow)
  apply nonzero_residue_value n (by omega) (W ++ [b])
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hres w hw
  · simpa only [List.mem_singleton.mp hw] using hbmod

theorem below_threshold_parameters (n : ℕ) (hn : 4 ≤ n)
    (W : List ℕ) (hW : gcd W = 1) (hres : ∀ w ∈ W, w%n ≠ 0)
    (A b : ℕ) (hA : 0 < A) (hb : 0 < b)
    (hprimitive : gcd (speeds W A b) = 1)
    (hbelow : value (speeds W A b) < (1 : ℝ)/n) :
    A = 1 ∧ ∃ s : ℕ, 1 ≤ s ∧ b = n*s := by
  obtain ⟨hAone,s,hs⟩ := below_threshold_reduction n hn W hW hres A b hA hb hprimitive hbelow
  refine ⟨hAone,s,?_,hs⟩
  by_contra h
  have hz : s = 0 := by omega
  rw [hz,Nat.mul_zero] at hs
  omega

end Loneliness.ProductFamily
end

-- ===== from lean/Conjectures/OravcovaSotakNormalization.lean =====
section
/-! The integer and primitive-parameter reductions used to interpret R5 and R6.
These are proved here rather than folded into the classification hypotheses. -/

namespace OravcovaSotak

/-- A real dilation of an integer set containing 1 has an integer scale
as soon as all its values belong to an integer distance list. -/
theorem real_dilation_integer (W D : List ℕ) (hone : 1 ∈ W)
    (r : ℝ) (hr : 0 < r)
    (hsub : ∀ w ∈ W, ∃ d ∈ D, (d : ℝ) = r*(w : ℝ)) :
    ∃ A : ℕ, 0 < A ∧ W.map (fun w => A*w) ⊆ D := by
  obtain ⟨A,_hA,heA⟩ := hsub 1 hone
  have hAr : (A : ℝ) = r := by simpa only [Nat.cast_one, mul_one] using heA
  refine ⟨A,by exact_mod_cast (hAr.symm ▸ hr),?_⟩
  intro d hd
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
  obtain ⟨e,he,hew⟩ := hsub w hw
  have heq : e = A*w := by
    have hR : (e : ℝ) = (A : ℝ)*(w : ℝ) := by rw [hAr]; exact hew
    exact_mod_cast hR
  simpa only [heq] using he

/-- A contained dilation with one fewer entries leaves exactly one extra
positive distance. -/
theorem complete_scaled_subset (D W : List ℕ) (A : ℕ) (hA : 0 < A)
    (hlen : D.length = W.length+1) (hW : W.Nodup)
    (hpositive : ∀ d ∈ D, 0 < d)
    (hsub : W.map (fun w => A*w) ⊆ D) :
    ∃ b : ℕ, 0 < b ∧ D.Perm (Loneliness.ProductFamily.speeds W A b) := by
  have hinj : Function.Injective (fun w : ℕ => A*w) := mul_right_injective₀ (ne_of_gt hA)
  have hn := List.Nodup.map hinj hW
  obtain ⟨E,hED,hWE⟩ := List.subperm_iff.mp (hn.subperm hsub)
  obtain ⟨rest,hrest⟩ := hWE.exists_perm_append
  have hperm := hED.symm.trans hrest
  have hrestlen : rest.length = 1 := by
    have hL := hperm.length_eq
    simp only [List.length_append, List.length_map] at hL
    omega
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hrestlen
  refine ⟨b,hpositive b (hperm.mem_iff.mpr (by simp)),hperm⟩

theorem dvd_list_gcd (D : List ℕ) (g : ℕ) (h : ∀ d ∈ D, g ∣ d) :
    g ∣ Loneliness.Normalization.gcd D := by
  induction D with
  | nil => exact dvd_zero g
  | cons d D ih =>
      exact Nat.dvd_gcd (h d (by simp)) (ih (fun e he => h e (by simp [he])))

/-- Primitivity of any nonempty list of integer linear forms forces the
parameter gcd to be one. -/
theorem primitive_form_parameters (F : List (ℤ × ℤ)) (s t : ℤ)
    (hprimitive : Loneliness.Normalization.gcd (formDistances F s t) = 1) :
    Int.gcd s t = 1 := by
  apply Nat.dvd_one.mp
  rw [← hprimitive]
  apply dvd_list_gcd
  intro d hd
  obtain ⟨f,_hf,rfl⟩ := List.mem_map.mp hd
  have hs := Int.gcd_dvd_left s t
  have ht := Int.gcd_dvd_right s t
  have hform : ((Int.gcd s t : ℕ) : ℤ) ∣ linearValue s t f :=
    dvd_add (dvd_mul_of_dvd_right hs f.1) (dvd_mul_of_dvd_right ht f.2)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hform

end OravcovaSotak
end

-- ===== from lean/Conjectures/OravcovaSotakClassification.lean =====
section
/-!
# Oravcova--Sotak classification for five through eight distances

This is Theorem A of aadrianvv's `results/oravcova-sotak/PROOF.md`.
The actual graph, unbounded parameters, exact certificates, and both
directions are formalized. The four unformalized spectrum classifications
remain explicitly named hypotheses `R5`, `R6`, `R7`, and `R8`.
They are propositions, never axioms or hidden instances.
-/

namespace OravcovaSotak

open Loneliness

/-- A primitive set of `k` positive distances, represented without repetitions. -/
structure PrimitiveData (k : ℕ) (D : List ℕ) : Prop where
  length : D.length = k
  nodup : D.Nodup
  positive : ∀ d ∈ D, 0 < d
  primitive : Normalization.gcd D = 1

def NearTight (k : ℕ) (D : List ℕ) : Prop := value D < (1 : ℝ)/k

def Listed (k : ℕ) (D : List ℕ) : Prop :=
  ∃ E ∈ sporadicSets k, D.Perm E

def ProductForm (W D : List ℕ) : Prop :=
  ∃ A b : ℕ, 0 < A ∧ 0 < b ∧ D.Perm (ProductFamily.speeds W A b)

def ContainsDilation (W D : List ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ w ∈ W, ∃ d ∈ D, (d : ℝ) = r*(w : ℝ)

def TwoParameterForm (D : List ℕ) : Prop :=
  ∃ (v : Fin 6 → ℤ) (s t : ℝ),
    D.Perm (List.ofFn (fun i => (v i).natAbs)) ∧
    ∀ i, (v i : ℝ) = ![s,t,s+t,2*s+t,3*s+t,3*s+2*t] i

/-- R5, stated as real dilation containment and the literal sporadic table. -/
def R5 : Prop := ∀ D : List ℕ, PrimitiveData 5 D → NearTight 5 D →
  ContainsDilation [1,2,3,4] D ∨ ContainsDilation [1,3,4,7] D ∨ Listed 5 D

/-- The forward containment from R6: two dilation families, the full real
third-family parameterization with signs, and the nine sporadic sets. -/
def R6 : Prop := ∀ D : List ℕ, PrimitiveData 6 D → NearTight 6 D →
  ContainsDilation [1,2,3,4,5] D ∨ ContainsDilation [1,3,4,5,9] D ∨
  TwoParameterForm D ∨ Listed 6 D

/-- Only the forward containment from the stronger R7 classification is used. -/
def R7 : Prop := ∀ D : List ℕ, PrimitiveData 7 D → NearTight 7 D →
  (∃ s : ℕ, 0 < s ∧ D.Perm (cliqueFamily 7 s)) ∨ Listed 7 D

/-- R8, retaining all three unbounded families and all seventeen sporadic sets. -/
def R8 : Prop := ∀ D : List ℕ, PrimitiveData 8 D → NearTight 8 D →
  (∃ s : ℕ, 0 < s ∧ D.Perm (cliqueFamily 8 s)) ∨
  (∃ s : ℕ, 0 < s ∧ D.Perm (8*s :: [1,2,3,4,5,7,12])) ∨
  (∃ s : ℕ, 0 < s ∧ D.Perm (8*s :: [1,4,5,6,7,11,13])) ∨ Listed 8 D

/-- The exact lists in Theorem A, up to their irrelevant ordering. -/
def Classified (k : ℕ) (D : List ℕ) : Prop :=
  (∃ s : ℕ, 0 < s ∧ D.Perm (cliqueFamily k s)) ∨
  (k = 5 ∧ (D.Perm [1,2,3,5,8] ∨ D.Perm [1,4,5,6,7])) ∨
  (k = 7 ∧ D.Perm [1,2,3,4,5,7,12])

theorem gcd_perm {D E : List ℕ} (h : D.Perm E) :
    Normalization.gcd D = Normalization.gcd E := by
  change D.foldr Nat.gcd 0 = E.foldr Nat.gcd 0
  exact h.foldr_eq' (f := Nat.gcd) (fun x _hx y _hy z => Nat.gcd_left_comm y x z) 0

theorem productForm_of_dilation (k : ℕ) (D W : List ℕ)
    (hD : PrimitiveData k D) (hone : 1 ∈ W) (hW : W.Nodup)
    (hlen : W.length+1 = k) (h : ContainsDilation W D) : ProductForm W D := by
  obtain ⟨r,hr,hsub⟩ := h
  obtain ⟨A,hA,hsubA⟩ := real_dilation_integer W D hone r hr hsub
  obtain ⟨b,hb,hperm⟩ := complete_scaled_subset D W A hA
    (hD.length.trans hlen.symm) hW hD.positive hsubA
  exact ⟨A,b,hA,hb,hperm⟩

theorem twoParameterForm_integer (D : List ℕ) (h : TwoParameterForm D) :
    ∃ s t : ℤ, D.Perm (formDistances sixForms s t) := by
  obtain ⟨v,s,t,hperm,he⟩ := h
  have h0 : (v 0 : ℝ) = s := he 0
  have h1 : (v 1 : ℝ) = t := he 1
  have h2 : v 2 = v 0+v 1 := by
    have hR : (v 2 : ℝ) = (v 0 : ℝ)+(v 1 : ℝ) := by rw [h0,h1]; exact he 2
    exact_mod_cast hR
  have h3 : v 3 = 2*v 0+v 1 := by
    have hR : (v 3 : ℝ) = 2*(v 0 : ℝ)+(v 1 : ℝ) := by rw [h0,h1]; exact he 3
    exact_mod_cast hR
  have h4 : v 4 = 3*v 0+v 1 := by
    have hR : (v 4 : ℝ) = 3*(v 0 : ℝ)+(v 1 : ℝ) := by rw [h0,h1]; exact he 4
    exact_mod_cast hR
  have h5 : v 5 = 3*v 0+2*v 1 := by
    have hR : (v 5 : ℝ) = 3*(v 0 : ℝ)+2*(v 1 : ℝ) := by rw [h0,h1]; exact he 5
    exact_mod_cast hR
  have heq : List.ofFn (fun i => (v i).natAbs) = formDistances sixForms (v 0) (v 1) := by
    simp only [formDistances, sixForms, List.map_cons, List.map_nil, linearValue,
      one_mul, zero_mul, add_zero, zero_add]
    change [(v 0).natAbs,(v 1).natAbs,(v 2).natAbs,(v 3).natAbs,(v 4).natAbs,(v 5).natAbs] = _
    rw [h2,h3,h4,h5]
  exact ⟨v 0,v 1,heq ▸ hperm⟩

theorem nearTight_of_not_colorable (k : ℕ) (hk : 0 < k) (D : List ℕ)
    (h : ¬(graph D).Colorable k) : NearTight k D := by
  apply lt_of_not_ge
  intro hv
  exact h (DistanceColoring.colorable_of_value D k hk hv)

/-- The product-family phase-grid bound removes every nontrivial dilation
and forces the extra distance to be divisible by the color count. -/
theorem product_reduced (k : ℕ) (hk : 4 ≤ k) (D W : List ℕ)
    (hD : PrimitiveData k D) (hv : NearTight k D)
    (hW : Normalization.gcd W = 1) (hres : ∀ w ∈ W, w%k ≠ 0)
    (hform : ProductForm W D) :
    ∃ s : ℕ, 0 < s ∧ D.Perm (k*s :: W) := by
  obtain ⟨A,b,hA,hb,hperm⟩ := hform
  have hprim : Normalization.gcd (ProductFamily.speeds W A b) = 1 := by
    rw [← gcd_perm hperm]
    exact hD.primitive
  have hbelow : value (ProductFamily.speeds W A b) < (1 : ℝ)/k := by
    rw [← CriticalFamilies.value_perm hperm]
    exact hv
  obtain ⟨hAone,s,hs,hbs⟩ := ProductFamily.below_threshold_parameters k hk
    W hW hres A b hA hb hprim hbelow
  refine ⟨s,by omega,hperm.trans ?_⟩
  subst A
  subst b
  simp [ProductFamily.speeds]

theorem listed_classified_or_colorable (k : ℕ) (hk : k ∈ [5,6,7,8])
    (D : List ℕ) (hlisted : Listed k D) :
    Classified k D ∨ (graph D).Colorable k := by
  classical
  obtain ⟨E,hE,hperm⟩ := hlisted
  by_cases he : Exceptional k E
  · left
    rcases he with ⟨hk,he | he⟩ | ⟨hk,he⟩
    · exact Or.inr (Or.inl ⟨hk,Or.inl (he ▸ hperm)⟩)
    · exact Or.inr (Or.inl ⟨hk,Or.inr (he ▸ hperm)⟩)
    · exact Or.inr (Or.inr ⟨hk,he ▸ hperm⟩)
  · right
    exact colorable_perm hperm.symm (sporadic_colorable k hk E hE he)

theorem classified_of_not_colorable
    (hR5 : R5) (hR6 : R6) (hR7 : R7) (hR8 : R8)
    (k : ℕ) (hk : k ∈ [5,6,7,8]) (D : List ℕ) (hD : PrimitiveData k D)
    (hnot : ¬(graph D).Colorable k) : Classified k D := by
  have hkpos : 0 < k := by
    simp at hk
    omega
  have hv := nearTight_of_not_colorable k hkpos D hnot
  have hlisted (hl : Listed k D) : Classified k D := by
    rcases listed_classified_or_colorable k hk D hl with h | h
    · exact h
    · exact False.elim (hnot h)
  simp at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rcases hR5 D hD hv with h | h | h
    · have hf := productForm_of_dilation 5 D [1,2,3,4] hD (by decide) (by decide) (by decide) h
      obtain ⟨s,hs,hperm⟩ := product_reduced 5 (by decide) D [1,2,3,4] hD hv
        (by decide) (by decide) hf
      exact Or.inl ⟨s,hs,hperm⟩
    · have hf := productForm_of_dilation 5 D [1,3,4,7] hD (by decide) (by decide) (by decide) h
      obtain ⟨s,hs,hperm⟩ := product_reduced 5 (by decide) D [1,3,4,7] hD hv
        (by decide) (by decide) hf
      exact False.elim (hnot (colorable_perm hperm.symm (A5_family s hs)))
    · exact hlisted h
  · rcases hR6 D hD hv with h | h | h | h
    · have hf := productForm_of_dilation 6 D [1,2,3,4,5] hD (by decide) (by decide) (by decide) h
      obtain ⟨s,hs,hperm⟩ := product_reduced 6 (by decide) D [1,2,3,4,5] hD hv
        (by decide) (by decide) hf
      exact Or.inl ⟨s,hs,hperm⟩
    · have hf := productForm_of_dilation 6 D [1,3,4,5,9] hD (by decide) (by decide) (by decide) h
      obtain ⟨s,hs,hperm⟩ := product_reduced 6 (by decide) D [1,3,4,5,9] hD hv
        (by decide) (by decide) hf
      exact False.elim (hnot (colorable_perm hperm.symm (A6_family s hs)))
    · obtain ⟨s,t,hperm⟩ := twoParameterForm_integer D h
      have hcop : Int.gcd s t = 1 := primitive_form_parameters sixForms s t
        ((gcd_perm hperm).symm.trans hD.primitive)
      have hz : 0 ∉ formDistances sixForms s t := by
        intro hzero
        have hpos := hD.positive 0 (hperm.mem_iff.mpr hzero)
        omega
      exact False.elim (hnot (colorable_perm hperm.symm
        (two_parameter_colorable s t hcop (hperm.nodup hD.nodup) hz)))
    · exact hlisted h
  · rcases hR7 D hD hv with h | h
    · exact Or.inl h
    · exact hlisted h
  · rcases hR8 D hD hv with h | ⟨s,hs,hperm⟩ | ⟨s,hs,hperm⟩ | h
    · exact Or.inl h
    · exact False.elim (hnot (colorable_perm hperm.symm (W2_family s hs)))
    · exact False.elim (hnot (colorable_perm hperm.symm (W3_family s hs)))
    · exact hlisted h

/-- The forward examples, including the entire unbounded clique family,
are unconditional and do not use R5--R8. -/
theorem classified_chromaticNumber (k : ℕ) (hk : 2 ≤ k) (D : List ℕ)
    (h : Classified k D) : (graph D).chromaticNumber = (k : ℕ∞)+1 := by
  rcases h with ⟨s,hs,hperm⟩ | ⟨rfl,hperm | hperm⟩ | ⟨rfl,hperm⟩
  · rw [graph_eq_of_perm hperm]
    exact cliqueFamily_chromaticNumber k s hk hs
  · rw [graph_eq_of_perm hperm]
    exact exceptional5a_chromaticNumber
  · rw [graph_eq_of_perm hperm]
    exact exceptional5b_chromaticNumber
  · rw [graph_eq_of_perm hperm]
    exact exceptional7_chromaticNumber

/-- The full stated equivalence, conditional only on the four explicitly
named spectrum classifications. -/
theorem theorem_A_relative
    (hR5 : R5) (hR6 : R6) (hR7 : R7) (hR8 : R8)
    (k : ℕ) (hk : k ∈ [5,6,7,8]) (D : List ℕ) (hD : PrimitiveData k D) :
    (graph D).chromaticNumber = (k : ℕ∞)+1 ↔ Classified k D := by
  constructor
  · intro h
    have hnot := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp h).2
    exact classified_of_not_colorable hR5 hR6 hR7 hR8 k hk D hD hnot
  · exact classified_chromaticNumber k (by
      simp at hk
      omega) D

/-- Every primitive distance set outside the classified list is
`k`-colorable, with no bound on its largest distance. -/
theorem other_sets_colorable_relative
    (hR5 : R5) (hR6 : R6) (hR7 : R7) (hR8 : R8)
    (k : ℕ) (hk : k ∈ [5,6,7,8]) (D : List ℕ) (hD : PrimitiveData k D)
    (h : ¬Classified k D) : (graph D).Colorable k := by
  by_contra hn
  exact h (classified_of_not_colorable hR5 hR6 hR7 hR8 k hk D hD hn)

/-- The exceptional family in Oravcova--Sotak Conjecture 2.7. -/
def osFamily (m : ℕ) : List ℕ := 4*m :: (2*m+1) :: List.range' 1 (2*m-1)

/-- Conjecture 2.7 follows with an actual clique witness in its third case. -/
theorem oravcova_sotak_relative
    (hR5 : R5) (hR6 : R6) (hR7 : R7) (hR8 : R8)
    (k : ℕ) (hk : k ∈ [5,6,7,8]) (D : List ℕ) (hD : PrimitiveData k D)
    (hchrom : (graph D).chromaticNumber = (k : ℕ∞)+1) :
    D.Perm [1,4,5,6,7] ∨
    (∃ m : ℕ, 0 < m ∧ D.Perm (osFamily m)) ∨
    ∃ S : Finset ℤ, (graph D).IsNClique k S := by
  have hk2 : 2 ≤ k := by
    simp at hk
    omega
  have hc := (theorem_A_relative hR5 hR6 hR7 hR8 k hk D hD).mp hchrom
  rcases hc with ⟨s,_hs,hperm⟩ | ⟨rfl,hperm | hperm⟩ | ⟨rfl,hperm⟩
  · obtain ⟨S,hS⟩ := cliqueFamily_has_clique k s hk2
    exact Or.inr (Or.inr ⟨S,by rwa [graph_eq_of_perm hperm]⟩)
  · exact Or.inr (Or.inl ⟨2,by decide,hperm.trans (by decide +kernel)⟩)
  · exact Or.inl hperm
  · exact Or.inr (Or.inl ⟨3,by decide,hperm.trans (by decide +kernel)⟩)

theorem classified_not_triangleFree (k : ℕ) (hk : 3 ≤ k) (D : List ℕ)
    (h : Classified k D) : ¬(graph D).CliqueFree 3 := by
  rcases h with ⟨s,_hs,hperm⟩ | ⟨rfl,hperm | hperm⟩ | ⟨rfl,hperm⟩
  · rw [graph_eq_of_perm hperm]
    apply DistanceColoring.not_triangleFree_of_additive _ 1 1 (by decide) (by decide)
    · exact cliqueFamily_mem k s 1 (by omega) (by omega) (by omega)
    · exact cliqueFamily_mem k s 1 (by omega) (by omega) (by omega)
    · exact cliqueFamily_mem k s 2 (by omega) (by omega) (by omega)
  · rw [graph_eq_of_perm hperm]
    exact DistanceColoring.not_triangleFree_of_additive _ 1 1
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [graph_eq_of_perm hperm]
    exact DistanceColoring.not_triangleFree_of_additive _ 1 4
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [graph_eq_of_perm hperm]
    exact DistanceColoring.not_triangleFree_of_additive _ 1 1
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Zhu's triangle-free coloring consequence for each of the four sizes. -/
theorem triangle_free_colorable_relative
    (hR5 : R5) (hR6 : R6) (hR7 : R7) (hR8 : R8)
    (k : ℕ) (hk : k ∈ [5,6,7,8]) (D : List ℕ) (hD : PrimitiveData k D)
    (hfree : (graph D).CliqueFree 3) : (graph D).Colorable k := by
  by_contra hnot
  have hc := classified_of_not_colorable hR5 hR6 hR7 hR8 k hk D hD hnot
  apply classified_not_triangleFree k ?_ D hc hfree
  simp at hk
  omega

end OravcovaSotak
end

open Prove2MeOravcovaSotakConditional

open scoped BigOperators

/-! Bridge (new for this port): the platform's `Primitive`, `loneliness`, `NearTight`,
`TwoParameterForm`, `sporadic`, `R5`-`R8`, `graph` and `Classified` against the repository's. -/
namespace OSBridge

theorem phaseDistance_eq (x : ℝ) : phaseDistance x = Loneliness.distance x := by
  unfold phaseDistance Loneliness.distance
  rw [abs_sub_round_eq_min]

theorem clearance_eq : ∀ (D : List ℕ), D ≠ [] → ∀ t : ℝ,
    Loneliness.clearance D t = sInf {y : ℝ | ∃ d ∈ D, y = phaseDistance ((d : ℝ) * t)}
  | [], h, _ => (h rfl).elim
  | [d], _, t => by
    have hs : {y : ℝ | ∃ d' ∈ [d], y = phaseDistance ((d' : ℝ) * t)} =
        {Loneliness.distance ((d : ℝ) * t)} := by
      ext y
      simp [phaseDistance_eq]
    rw [hs, csInf_singleton]
    simp only [Loneliness.clearance]
    exact min_eq_left (Loneliness.distance_le_half _)
  | d :: e :: ds, _, t => by
    have ih := clearance_eq (e :: ds) (List.cons_ne_nil _ _) t
    have hs : {y : ℝ | ∃ d' ∈ d :: e :: ds, y = phaseDistance ((d' : ℝ) * t)} =
        insert (Loneliness.distance ((d : ℝ) * t))
          {y : ℝ | ∃ d' ∈ e :: ds, y = phaseDistance ((d' : ℝ) * t)} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, List.mem_cons, phaseDistance_eq]
      constructor
      · rintro ⟨d', hd', rfl⟩
        rcases hd' with rfl | hd'
        · left; rfl
        · right; exact ⟨d', hd', rfl⟩
      · rintro (rfl | ⟨d', hd', rfl⟩)
        · exact ⟨d, Or.inl rfl, rfl⟩
        · exact ⟨d', Or.inr hd', rfl⟩
    have hne : ({y : ℝ | ∃ d' ∈ e :: ds, y = phaseDistance ((d' : ℝ) * t)}).Nonempty :=
      ⟨_, e, List.mem_cons_self, rfl⟩
    have hbdd : BddBelow {y : ℝ | ∃ d' ∈ e :: ds, y = phaseDistance ((d' : ℝ) * t)} := by
      refine ⟨0, ?_⟩
      rintro y ⟨d', _, rfl⟩
      rw [phaseDistance_eq]
      exact abs_nonneg _
    rw [hs, csInf_insert hbdd hne, ← ih]
    rfl

theorem loneliness_eq (D : List ℕ) (hD : D ≠ []) : loneliness D = Loneliness.value D := by
  unfold loneliness Loneliness.value
  congr 1
  apply Set.image_congr
  intro t _
  exact (clearance_eq D hD t).symm

theorem primitive_data {k : ℕ} (hk : 0 < k) {D : List ℕ} (h : Primitive k D) :
    OravcovaSotak.PrimitiveData k D :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem ne_nil {k : ℕ} (hk : 0 < k) {D : List ℕ} (h : Primitive k D) : D ≠ [] := by
  intro h0
  have := h.1
  rw [h0] at this
  simp at this
  omega

theorem nearTight_iff {k : ℕ} {D : List ℕ} (hD : D ≠ []) :
    NearTight k D ↔ OravcovaSotak.NearTight k D := by
  unfold NearTight OravcovaSotak.NearTight
  rw [loneliness_eq D hD]

theorem primitive_of_data {k : ℕ} {D : List ℕ} (h : OravcovaSotak.PrimitiveData k D) :
    Primitive k D :=
  ⟨h.length, h.nodup, h.positive, h.primitive⟩

theorem twoParameter {D : List ℕ} (h : TwoParameterForm D) : OravcovaSotak.TwoParameterForm D := by
  obtain ⟨s, t, hp⟩ := h
  refine ⟨![s, t, s+t, 2*s+t, 3*s+t, 3*s+2*t], (s : ℝ), (t : ℝ), ?_, ?_⟩
  · have e : (List.ofFn fun i => (![s, t, s+t, 2*s+t, 3*s+t, 3*s+2*t] i).natAbs) =
        [s, t, s+t, 2*s+t, 3*s+t, 3*s+2*t].map Int.natAbs := by
      first | rfl | simp [List.ofFn_succ]
    rw [e]
    exact hp
  · intro i
    fin_cases i <;> simp

theorem listed {k : ℕ} (hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) {D : List ℕ} (h : Listed k D) :
    OravcovaSotak.Listed k D := by
  obtain ⟨E, hE, hp⟩ := h
  refine ⟨E, ?_, hp⟩
  rcases hk with rfl | rfl | rfl | rfl
  · have e : sporadic 5 = OravcovaSotak.sporadicSets 5 := by decide
    rw [← e]; exact hE
  · have e : sporadic 6 = OravcovaSotak.sporadicSets 6 := by decide
    rw [← e]; exact hE
  · have e : sporadic 7 = OravcovaSotak.sporadicSets 7 := by decide
    rw [← e]; exact hE
  · have e : sporadic 8 = OravcovaSotak.sporadicSets 8 := by decide
    rw [← e]; exact hE

theorem r5 (h : R5) : OravcovaSotak.R5 := by
  intro D hD hN
  have hne : D ≠ [] := by
    intro h0; have := hD.length; rw [h0] at this; simp at this
  rcases h D (primitive_of_data hD) ((nearTight_iff hne).2 hN) with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (listed (by omega) h1))

theorem r6 (h : R6) : OravcovaSotak.R6 := by
  intro D hD hN
  have hne : D ≠ [] := by
    intro h0; have := hD.length; rw [h0] at this; simp at this
  rcases h D (primitive_of_data hD) ((nearTight_iff hne).2 hN) with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl (twoParameter h1)))
  · exact Or.inr (Or.inr (Or.inr (listed (by omega) h1)))

theorem r7 (h : R7) : OravcovaSotak.R7 := by
  intro D hD hN
  have hne : D ≠ [] := by
    intro h0; have := hD.length; rw [h0] at this; simp at this
  rcases h D (primitive_of_data hD) ((nearTight_iff hne).2 hN) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (listed (by omega) h1)

theorem r8 (h : R8) : OravcovaSotak.R8 := by
  intro D hD hN
  have hne : D ≠ [] := by
    intro h0; have := hD.length; rw [h0] at this; simp at this
  rcases h D (primitive_of_data hD) ((nearTight_iff hne).2 hN) with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (listed (by omega) h1)))

end OSBridge

theorem solution (_h5 : R5) (_h6 : R6) (_h7 : R7) (_h8 : R8)
    (k : ℕ) (_hk : k ∈ [5,6,7,8]) (D : List ℕ) (_hD : Primitive k D) :
    (graph D).chromaticNumber = (k : ℕ∞)+1 ↔ Classified k D := by
  have hk0 : 0 < k := by simp at _hk; omega
  exact OravcovaSotak.theorem_A_relative (OSBridge.r5 _h5) (OSBridge.r6 _h6) (OSBridge.r7 _h7)
    (OSBridge.r8 _h8) k _hk D (OSBridge.primitive_data hk0 _hD)
