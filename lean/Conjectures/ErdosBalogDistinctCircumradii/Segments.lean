import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Noncrossing segments and sampling

An elementary crossing estimate for nonvertical segments. A family of `F` pairwise noncrossing
segments on `S` points, none of which passes through one of the points, has at most `4 |S|`
members. Random sampling of the points then gives a bound that allows crossings.
-/

namespace ErdosBalogDistinctCircumradii

open Finset

noncomputable section

/-- The part of the line `y = m x + b` over the interval from `l` to `r`. -/
@[ext] structure Seg where
  m : ℝ
  b : ℝ
  l : ℝ
  r : ℝ

namespace Seg

/-- Height of the carrying line. -/
def val (e : Seg) (x : ℝ) : ℝ := e.m * x + e.b
def left (e : Seg) : ℝ × ℝ := (e.l, e.val e.l)
def right (e : Seg) : ℝ × ℝ := (e.r, e.val e.r)

/-- Two segments cross if they share a point interior to both. -/
def Crosses (e f : Seg) : Prop :=
  ∃ x, e.l < x ∧ x < e.r ∧ f.l < x ∧ x < f.r ∧ e.val x = f.val x

theorem Crosses.symm {e f : Seg} (h : e.Crosses f) : f.Crosses e := by
  obtain ⟨x, h1, h2, h3, h4, h5⟩ := h
  exact ⟨x, h3, h4, h1, h2, h5.symm⟩

/-- A strict change of order inside the common interval is a crossing. -/
theorem crosses_of_lt_of_lt {e f : Seg} {s t : ℝ} (hst : s < t)
    (hel : e.l ≤ s) (hfl : f.l ≤ s) (her : t ≤ e.r) (hfr : t ≤ f.r)
    (hs : f.val s < e.val s) (ht : e.val t < f.val t) : e.Crosses f := by
  unfold val at *
  have hd : 0 < (e.m * s + e.b - (f.m * s + f.b)) - (e.m * t + e.b - (f.m * t + f.b)) := by
    linarith
  set A := e.m * s + e.b - (f.m * s + f.b) with hA
  set B := e.m * t + e.b - (f.m * t + f.b) with hB
  have hA0 : 0 < A := by rw [hA]; linarith
  have hB0 : B < 0 := by rw [hB]; linarith
  have hu0 : 0 < A / (A - B) := div_pos hA0 hd
  have hu1 : A / (A - B) < 1 := by rw [div_lt_one hd]; linarith
  refine ⟨s + A / (A - B) * (t - s), ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · unfold val
    have h : (e.m - f.m) * (t - s) = B - A := by rw [hA, hB]; ring
    have h2 : A / (A - B) * (B - A) = -A := by field_simp; ring
    have : (e.m - f.m) * (A / (A - B) * (t - s)) = -A := by rw [← h2, ← h]; ring
    linear_combination this + hA

end Seg

/-- A family of noncrossing segments on the point set `S`. -/
structure PlaneDrawing (S : Finset (ℝ × ℝ)) (F : Finset Seg) : Prop where
  lt : ∀ e ∈ F, e.l < e.r
  left_mem : ∀ e ∈ F, e.left ∈ S
  right_mem : ∀ e ∈ F, e.right ∈ S
  avoid : ∀ e ∈ F, ∀ z ∈ S, e.l < z.1 → z.1 < e.r → z.2 ≠ e.val z.1
  noncross : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ¬ e.Crosses f

/-- `f` is the next segment above `e` with the same left end. -/
def IsNext (F : Finset Seg) (e f : Seg) : Prop :=
  f ∈ F ∧ f.left = e.left ∧ e.m < f.m ∧ ∀ g ∈ F, g.left = e.left → e.m < g.m → f.m ≤ g.m

/-- `q` is a first point of `S` in the closed wedge between `e` and `f`. -/
def IsFirst (S : Finset (ℝ × ℝ)) (e f : Seg) (q : ℝ × ℝ) : Prop :=
  q ∈ S ∧ e.l < q.1 ∧ e.val q.1 ≤ q.2 ∧ q.2 ≤ f.val q.1 ∧
    ∀ z ∈ S, e.l < z.1 → e.val z.1 ≤ z.2 → z.2 ≤ f.val z.1 → q.1 ≤ z.1

theorem val_sub_eq {e f : Seg} (h : f.left = e.left) (x : ℝ) :
    f.val x - e.val x = (f.m - e.m) * (x - e.l) := by
  have h1 : f.l = e.l := congrArg Prod.fst h
  have h2 : f.val f.l = e.val e.l := congrArg Prod.snd h
  rw [h1] at h2
  unfold Seg.val at *
  linear_combination h2

theorem seg_ext_of_ends {S : Finset (ℝ × ℝ)} {F : Finset Seg} (h : PlaneDrawing S F) {e f : Seg}
    (he : e ∈ F) (hf : f ∈ F) (h1 : e.left = f.left) (hm : e.m = f.m) : e = f := by
  have hl : e.l = f.l := congrArg Prod.fst h1
  have h2 : e.val e.l = f.val f.l := congrArg Prod.snd h1
  have hb : e.b = f.b := by unfold Seg.val at h2; rw [hl, hm] at h2; linarith
  by_contra hne
  refine h.noncross e he f hf hne ⟨(e.l + min e.r f.r) / 2, ?_⟩
  have h3 := h.lt e he
  have h4 := h.lt f hf
  have h5 : e.l < min e.r f.r := lt_min h3 (hl ▸ h4)
  have h6 := min_le_left e.r f.r
  have h7 := min_le_right e.r f.r
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  unfold Seg.val; rw [hm, hb]

/-- The basic exclusion. A segment `g` that ends at `q` cannot lie strictly between the two sides
of a wedge whose first point is `q`. -/
theorem no_segment_inside {S : Finset (ℝ × ℝ)} {F : Finset Seg} (h : PlaneDrawing S F)
    {e f g : Seg} {q : ℝ × ℝ} (he : e ∈ F) (hf : f ∈ F) (hg : g ∈ F)
    (hef : f.left = e.left) (hq : IsFirst S e f q) (hqe : q.1 ≤ e.r) (hqf : q.1 ≤ f.r)
    (hgq : g.right = q)
    (h2 : (e.val q.1 < q.2 ∧ ∀ x < q.1, g.val x < f.val x) ∨
      (q.2 < f.val q.1 ∧ ∀ x < q.1, e.val x < g.val x)) : False := by
  have hgr : g.r = q.1 := congrArg Prod.fst hgq
  have hgv : g.val q.1 = q.2 := by rw [← hgr]; exact congrArg Prod.snd hgq
  have hgl : g.l < q.1 := hgr ▸ h.lt g hg
  have hfl : f.l = e.l := congrArg Prod.fst hef
  have hlv : f.val e.l = e.val e.l := by
    have := val_sub_eq hef e.l
    rw [sub_self, mul_zero] at this; linarith
  obtain ⟨-, hq1, -, -, hmin⟩ := hq
  rcases h2 with ⟨hlt, hb⟩ | ⟨hlt, hb⟩
  · by_cases hx : g.l ≤ e.l
    · have h3 := hb e.l hq1
      rw [hlv] at h3
      refine h.noncross e he g hg ?_ (Seg.crosses_of_lt_of_lt hq1 le_rfl hx hqe hgr.ge h3 (hgv ▸ hlt))
      rintro rfl; exact h3.false
    · push Not at hx
      have h3 := hb g.l hgl
      have h4 : g.val g.l < e.val g.l := by
        by_contra hc
        push Not at hc
        exact (hmin g.left (h.left_mem g hg) hx hc h3.le).not_gt hgl
      refine h.noncross e he g hg ?_
        (Seg.crosses_of_lt_of_lt hgl hx.le le_rfl hqe hgr.ge h4 (hgv ▸ hlt))
      rintro rfl; exact h4.false
  · by_cases hx : g.l ≤ e.l
    · have h3 := hb e.l hq1
      rw [← hlv] at h3
      refine h.noncross g hg f hf ?_
        (Seg.crosses_of_lt_of_lt hq1 hx hfl.le hgr.ge hqf h3 (hgv ▸ hlt))
      rintro rfl; exact h3.false
    · push Not at hx
      have h3 := hb g.l hgl
      have h4 : f.val g.l < g.val g.l := by
        by_contra hc
        push Not at hc
        exact (hmin g.left (h.left_mem g hg) hx h3.le hc).not_gt hgl
      refine h.noncross g hg f hf ?_
        (Seg.crosses_of_lt_of_lt hgl le_rfl (hfl ▸ hx.le) hgr.ge hqf h4 (hgv ▸ hlt))
      rintro rfl; exact h4.false

theorem seg_ext_of_right {S : Finset (ℝ × ℝ)} {F : Finset Seg} (h : PlaneDrawing S F) {e f : Seg}
    (he : e ∈ F) (hf : f ∈ F) (h1 : e.right = f.right) (hm : e.m = f.m) : e = f := by
  have hr : e.r = f.r := congrArg Prod.fst h1
  have h2 : e.val e.r = f.val f.r := congrArg Prod.snd h1
  have hb : e.b = f.b := by unfold Seg.val at h2; rw [hr, hm] at h2; linarith
  by_contra hne
  refine h.noncross e he f hf hne ⟨(e.r + max e.l f.l) / 2, ?_⟩
  have h5 : max e.l f.l < e.r := max_lt (h.lt e he) (hr ▸ h.lt f hf)
  have h6 := le_max_left e.l f.l
  have h7 := le_max_right e.l f.l
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  unfold Seg.val; rw [hm, hb]

theorem exists_next {F : Finset Seg} {e : Seg}
    (hne : ∃ g ∈ F, g.left = e.left ∧ e.m < g.m) : ∃ f, IsNext F e f := by
  classical
  obtain ⟨g, hg, h1, h2⟩ := hne
  obtain ⟨f, hf, hmin⟩ := (F.filter fun g => g.left = e.left ∧ e.m < g.m).exists_min_image
    (fun g => g.m) ⟨g, by simp [hg, h1, h2]⟩
  rw [mem_filter] at hf
  exact ⟨f, hf.1, hf.2.1, hf.2.2, fun g hg h1 h2 => hmin g (by simp [hg, h1, h2])⟩

theorem exists_first {S : Finset (ℝ × ℝ)} {F : Finset Seg} (h : PlaneDrawing S F) {e f : Seg}
    (he : e ∈ F) (hf : IsNext F e f) : ∃ q, IsFirst S e f q ∧ q.1 ≤ e.r ∧ q.1 ≤ f.r := by
  classical
  obtain ⟨hfF, hl, hm, -⟩ := hf
  have hfl : f.l = e.l := congrArg Prod.fst hl
  have hgt : ∀ x, e.l < x → e.val x < f.val x := by
    intro x hx
    have := val_sub_eq hl x
    nlinarith [mul_pos (sub_pos.mpr hm) (sub_pos.mpr hx)]
  let W := S.filter fun z => e.l < z.1 ∧ e.val z.1 ≤ z.2 ∧ z.2 ≤ f.val z.1
  have hw : ∃ z ∈ W, z.1 ≤ e.r ∧ z.1 ≤ f.r := by
    have h1 := h.lt e he
    have h2 := h.lt f hfF
    rcases le_total e.r f.r with hr | hr
    · exact ⟨e.right, mem_filter.mpr ⟨h.right_mem e he, h1, le_rfl, (hgt _ h1).le⟩, le_rfl, hr⟩
    · exact ⟨f.right, mem_filter.mpr ⟨h.right_mem f hfF, hfl ▸ h2, (hgt _ (hfl ▸ h2)).le, le_rfl⟩,
        hr, le_rfl⟩
  obtain ⟨z, hz, hz1, hz2⟩ := hw
  obtain ⟨q, hq, hmin⟩ := W.exists_min_image (fun z => z.1) ⟨z, hz⟩
  have hq' := mem_filter.mp hq
  refine ⟨q, ⟨hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2, ?_⟩, (hmin z hz).trans hz1,
    (hmin z hz).trans hz2⟩
  intro w hw h1 h2 h3
  exact hmin w (mem_filter.mpr ⟨hw, h1, h2, h3⟩)

/-- Two different wedges cannot have the same strictly interior first point. The left end of the
first wedge is weakly to the left. -/
theorem wedge_unique {S : Finset (ℝ × ℝ)} {F : Finset Seg} (h : PlaneDrawing S F)
    {e f e' f' : Seg} {q : ℝ × ℝ} (he : e ∈ F) (he' : e' ∈ F) (hf : IsNext F e f)
    (hf' : IsNext F e' f') (hq : IsFirst S e f q) (hq' : IsFirst S e' f' q)
    (h1 : q.1 ≤ e.r) (h2 : q.1 ≤ f.r) (h3 : q.1 ≤ e'.r) (h4 : q.1 ≤ f'.r)
    (g1 : e.val q.1 < q.2) (g2 : q.2 < f.val q.1) (g3 : e'.val q.1 < q.2) (g4 : q.2 < f'.val q.1)
    (hl : e.l ≤ e'.l) : e = e' := by
  have hfl : f.l = e.l := congrArg Prod.fst hf.2.1
  have hfl' : f'.l = e'.l := congrArg Prod.fst hf'.2.1
  have hv' : f'.val e'.l = e'.val e'.l := by
    have := val_sub_eq hf'.2.1 e'.l
    rw [sub_self, mul_zero] at this; linarith
  have hv : f.val e.l = e.val e.l := by
    have := val_sub_eq hf.2.1 e.l
    rw [sub_self, mul_zero] at this; linarith
  have hq1 := hq'.2.1
  -- the left end of `e'` is not outside the wedge of `e`
  have hup : ¬ f.val e'.l < e'.val e'.l := by
    intro hc
    refine h.noncross e' he' f hf.1 ?_
      (Seg.crosses_of_lt_of_lt hq1 le_rfl (hfl ▸ hl) h3 h2 hc (g3.trans g2))
    rintro rfl; exact hc.false
  have hdown : ¬ e'.val e'.l < e.val e'.l := by
    intro hc
    rw [← hv'] at hc
    refine h.noncross e he f' hf'.1 ?_
      (Seg.crosses_of_lt_of_lt hq1 hl hfl'.le h1 h4 hc (g1.trans g4))
    rintro rfl; exact hc.false
  push Not at hup hdown
  rcases hl.lt_or_eq with hl | hl
  · exact absurd (hq.2.2.2.2 e'.left (h.left_mem e' he') hl hdown hup) (not_le.mpr hq1)
  · rw [← hl] at hup hdown
    rw [hv] at hup
    have hleft : e'.left = e.left := by
      apply Prod.ext
      · exact hl.symm
      · change e'.val e'.l = e.val e.l
        rw [← hl]; exact le_antisymm hup hdown
    -- compare slopes at the common left end
    rcases lt_trichotomy e.m e'.m with hm | hm | hm
    · have h5 := hf.2.2.2 e' he' hleft hm
      have h6 := val_sub_eq hf.2.1 q.1
      have h7 := val_sub_eq hleft q.1
      have h8 := sub_pos.mpr hq.2.1
      nlinarith [mul_nonneg (sub_nonneg.mpr h5) h8.le]
    · exact seg_ext_of_ends h he he' hleft.symm hm
    · have h5 := hf'.2.2.2 e he hleft.symm hm
      have h6 := val_sub_eq hf'.2.1 q.1
      have h7 := val_sub_eq hleft.symm q.1
      have h8 := sub_pos.mpr hq'.2.1
      nlinarith [mul_nonneg (sub_nonneg.mpr h5) h8.le]

theorem right_eq_of_on {S : Finset (ℝ × ℝ)} {F : Finset Seg} (h : PlaneDrawing S F) {e : Seg}
    {q : ℝ × ℝ} (he : e ∈ F) (hq : q ∈ S) (h1 : e.l < q.1) (h2 : q.1 ≤ e.r)
    (h3 : q.2 = e.val q.1) : e.right = q := by
  rcases h2.lt_or_eq with h2 | h2
  · exact absurd h3 (h.avoid e he q hq h1 h2)
  · exact Prod.ext h2.symm (by change e.val e.r = q.2; rw [h3, h2])

theorem val_lt_of_right {e g : Seg} {q : ℝ × ℝ} (h1 : e.right = q) (h2 : g.right = q)
    (hm : g.m < e.m) : ∀ x < q.1, e.val x < g.val x := by
  intro x hx
  have e1 : e.val q.1 = q.2 := by rw [← h1]; rfl
  have e2 : g.val q.1 = q.2 := by rw [← h2]; rfl
  unfold Seg.val at *
  nlinarith [mul_pos (sub_pos.mpr hm) (sub_pos.mpr hx)]

/-- A plane drawing on `S` has at most `4 |S|` segments. -/
theorem planeDrawing_card {S : Finset (ℝ × ℝ)} {F : Finset Seg} (h : PlaneDrawing S F) :
    F.card ≤ 4 * S.card := by
  classical
  let N := F.filter fun e => ∃ g ∈ F, g.left = e.left ∧ e.m < g.m
  let T := F.filter fun e => ¬ ∃ g ∈ F, g.left = e.left ∧ e.m < g.m
  have hT : T.card ≤ S.card := by
    refine card_le_card_of_injOn Seg.left (fun e he => h.left_mem e (mem_filter.mp he).1) ?_
    intro e he f hf hef
    obtain ⟨he, h1⟩ := mem_filter.mp he
    obtain ⟨hf, h2⟩ := mem_filter.mp hf
    push Not at h1 h2
    exact seg_ext_of_ends h he hf hef (le_antisymm (h2 e he hef) (h1 f hf hef.symm))
  have hex : ∀ e ∈ N, ∃ p : Seg × (ℝ × ℝ), IsNext F e p.1 ∧ IsFirst S e p.1 p.2 ∧
      p.2.1 ≤ e.r ∧ p.2.1 ≤ p.1.r := by
    intro e he
    obtain ⟨heF, hn⟩ := mem_filter.mp he
    obtain ⟨f, hf⟩ := exists_next hn
    obtain ⟨q, hq⟩ := exists_first h heF hf
    exact ⟨(f, q), hf, hq⟩
  choose! p hp1 hp2 hp3 hp4 using hex
  let ty : Seg → Fin 3 := fun e =>
    if (p e).2.2 = e.val (p e).2.1 then 0 else if (p e).2.2 = (p e).1.val (p e).2.1 then 1 else 2
  have hN : N.card ≤ 3 * S.card := by
    have : N.card ≤ (S ×ˢ (univ : Finset (Fin 3))).card := by
      refine card_le_card_of_injOn (fun e => ((p e).2, ty e))
        (fun e he => by simpa using (hp2 e he).1) ?_
      intro e he e' he' hee
      have hq : (p e).2 = (p e').2 := congrArg Prod.fst hee
      have ht : ty e = ty e' := congrArg Prod.snd hee
      have a1 := hp1 e he; have a2 := hp2 e he; have a3 := hp3 e he; have a4 := hp4 e he
      have b1 := hp1 e' he'; have b2 := hp2 e' he'; have b3 := hp3 e' he'; have b4 := hp4 e' he'
      rw [← hq] at b2 b3 b4
      have heF := (mem_filter.mp he).1
      have heF' := (mem_filter.mp he').1
      simp only [ty] at ht
      rw [← hq] at ht
      set q := (p e).2
      set f := (p e).1
      set f' := (p e').1
      have hef : e.val q.1 < f.val q.1 := by
        have := val_sub_eq a1.2.1 q.1
        nlinarith [mul_pos (sub_pos.mpr a1.2.2.1) (sub_pos.mpr a2.2.1)]
      have hef' : e'.val q.1 < f'.val q.1 := by
        have := val_sub_eq b1.2.1 q.1
        nlinarith [mul_pos (sub_pos.mpr b1.2.2.1) (sub_pos.mpr b2.2.1)]
      by_cases c1 : q.2 = e.val q.1
      · have c1' : q.2 = e'.val q.1 := by
          by_contra hc
          rw [ite_eq_left c1, ite_eq_right hc] at ht
          split_ifs at ht <;> exact absurd ht (by decide)
        have r1 := right_eq_of_on h heF a2.1 a2.2.1 a3 c1
        have r2 := right_eq_of_on h heF' b2.1 b2.2.1 b3 c1'
        rcases lt_trichotomy e.m e'.m with hm | hm | hm
        · exact (no_segment_inside h heF' b1.1 heF b1.2.1 b2 b3 b4 r1
            (Or.inr ⟨c1' ▸ hef', val_lt_of_right r2 r1 hm⟩)).elim
        · exact seg_ext_of_right h heF heF' (r1.trans r2.symm) hm
        · exact (no_segment_inside h heF a1.1 heF' a1.2.1 a2 a3 a4 r2
            (Or.inr ⟨c1 ▸ hef, val_lt_of_right r1 r2 hm⟩)).elim
      · have c1' : q.2 ≠ e'.val q.1 := by
          intro hc
          rw [ite_eq_right c1, ite_eq_left hc] at ht
          split_ifs at ht <;> exact absurd ht (by decide)
        rw [ite_eq_right c1, ite_eq_right c1'] at ht
        have d1 : e.val q.1 < q.2 := lt_of_le_of_ne a2.2.2.1 (Ne.symm c1)
        have d1' : e'.val q.1 < q.2 := lt_of_le_of_ne b2.2.2.1 (Ne.symm c1')
        by_cases c2 : q.2 = f.val q.1
        · have c2' : q.2 = f'.val q.1 := by
            by_contra hc
            rw [ite_eq_left c2, ite_eq_right hc] at ht
            exact absurd ht (by decide)
          have r1 := right_eq_of_on h a1.1 a2.1
            ((show f.l = e.l from congrArg Prod.fst a1.2.1) ▸ a2.2.1) a4 c2
          have r2 := right_eq_of_on h b1.1 b2.1
            ((show f'.l = e'.l from congrArg Prod.fst b1.2.1) ▸ b2.2.1) b4 c2'
          rcases lt_trichotomy f.m f'.m with hm | hm | hm
          · exact (no_segment_inside h heF a1.1 b1.1 a1.2.1 a2 a3 a4 r2
              (Or.inl ⟨d1, val_lt_of_right r2 r1 hm⟩)).elim
          · have hff := seg_ext_of_right h a1.1 b1.1 (r1.trans r2.symm) hm
            have hl : e.left = e'.left := by rw [← a1.2.1, ← b1.2.1, hff]
            rcases lt_trichotomy e.m e'.m with hm' | hm' | hm'
            · exact absurd (a1.2.2.2 e' heF' hl.symm hm') (not_le.mpr (hm ▸ b1.2.2.1))
            · exact seg_ext_of_ends h heF heF' hl hm'
            · exact absurd (b1.2.2.2 e heF hl hm') (not_le.mpr (hm ▸ a1.2.2.1))
          · exact (no_segment_inside h heF' b1.1 a1.1 b1.2.1 b2 b3 b4 r1
              (Or.inl ⟨d1', val_lt_of_right r1 r2 hm⟩)).elim
        · have c2' : q.2 ≠ f'.val q.1 := by
            intro hc
            rw [ite_eq_right c2, ite_eq_left hc] at ht
            exact absurd ht (by decide)
          have d2 : q.2 < f.val q.1 := lt_of_le_of_ne a2.2.2.2.1 c2
          have d2' : q.2 < f'.val q.1 := lt_of_le_of_ne b2.2.2.2.1 c2'
          rcases le_total e.l e'.l with hl | hl
          · exact wedge_unique h heF heF' a1 b1 a2 b2 a3 a4 b3 b4 d1 d2 d1' d2' hl
          · exact (wedge_unique h heF' heF b1 a1 b2 a2 b3 b4 a3 a4 d1' d2' d1 d2 hl).symm
    simpa [mul_comm] using this
  have hsplit : N.card + T.card = F.card := card_filter_add_card_filter_not _
  omega

/-- A drawing in which crossings are allowed. -/
structure Drawing (S : Finset (ℝ × ℝ)) (F : Finset Seg) : Prop where
  lt : ∀ e ∈ F, e.l < e.r
  left_mem : ∀ e ∈ F, e.left ∈ S
  right_mem : ∀ e ∈ F, e.right ∈ S
  avoid : ∀ e ∈ F, ∀ z ∈ S, e.l < z.1 → z.1 < e.r → z.2 ≠ e.val z.1

open Classical in
/-- Ordered pairs of distinct crossing segments. -/
def crossings (F : Finset Seg) : Finset (Seg × Seg) :=
  (F ×ˢ F).filter fun p => p.1 ≠ p.2 ∧ p.1.Crosses p.2

/-- Removing one segment from each crossing. -/
theorem drawing_card {S : Finset (ℝ × ℝ)} {F : Finset Seg} (h : Drawing S F) :
    F.card ≤ 4 * S.card + (crossings F).card := by
  classical
  let A := F.filter fun e => ∀ f ∈ F, e ≠ f → ¬ e.Crosses f
  let B := F.filter fun e => ¬ ∀ f ∈ F, e ≠ f → ¬ e.Crosses f
  have hA : A.card ≤ 4 * S.card := by
    apply planeDrawing_card
    have hF : ∀ e ∈ A, e ∈ F := fun e he => (mem_filter.mp he).1
    exact ⟨fun e he => h.lt e (hF e he), fun e he => h.left_mem e (hF e he),
      fun e he => h.right_mem e (hF e he), fun e he => h.avoid e (hF e he),
      fun e he f hf => (mem_filter.mp he).2 f (hF f hf)⟩
  have hB : B.card ≤ (crossings F).card := by
    refine (card_le_card (t := (crossings F).image Prod.fst) ?_).trans card_image_le
    intro e he
    obtain ⟨he, hc⟩ := mem_filter.mp he
    push Not at hc
    obtain ⟨f, hf, h1, h2⟩ := hc
    exact mem_image.mpr ⟨(e, f), by simp [crossings, he, hf, h1, h2], rfl⟩
  have hsplit : A.card + B.card = F.card := card_filter_add_card_filter_not _
  omega

/-- The vertices that a colouring sends to the first of `c` colours. -/
def sample {V : Type*} [Fintype V] {c : ℕ} [NeZero c] (χ : V → Fin c) : Finset V :=
  univ.filter fun v => χ v = 0

theorem sample_count {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ} [NeZero c] (W : Finset V) :
    c ^ W.card * (univ.filter fun χ : V → Fin c => W ⊆ sample χ).card = c ^ Fintype.card V := by
  have h1 : (univ.filter fun χ : V → Fin c => W ⊆ sample χ) =
      Fintype.piFinset fun v => if v ∈ W then ({0} : Finset (Fin c)) else univ := by
    ext χ
    simp only [mem_filter, mem_univ, true_and, sample, Fintype.mem_piFinset, subset_iff]
    refine forall_congr' fun v => ?_
    by_cases hv : v ∈ W <;> simp [hv]
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ v, (if v ∈ W then ({0} : Finset (Fin c)) else univ).card =
      if v ∈ W then 1 else c := by
    intro v; split_ifs <;> simp
  simp only [h2]
  have h3 : c ^ W.card = ∏ v : V, if v ∈ W then c else 1 := by
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [h3, ← prod_mul_distrib]
  have h4 : ∀ v : V, ((if v ∈ W then c else 1) * if v ∈ W then 1 else c) = c := by
    intro v; split_ifs <;> simp
  simp only [h4, prod_const, card_univ]

theorem sample_total {V α : Type*} [Fintype V] [DecidableEq V] {c : ℕ} [NeZero c] (A : Finset α)
    (W : α → Finset V) (t : ℕ) (ht : ∀ a ∈ A, (W a).card = t) :
    c ^ t * ∑ χ : V → Fin c, (A.filter fun a => W a ⊆ sample χ).card =
      A.card * c ^ Fintype.card V := by
  have swap : ∑ χ : V → Fin c, (A.filter fun a => W a ⊆ sample χ).card =
      ∑ a ∈ A, (univ.filter fun χ : V → Fin c => W a ⊆ sample χ).card := by
    simp only [card_filter]
    exact sum_comm
  rw [swap, mul_sum, sum_congr rfl fun a ha => by rw [← ht a ha, sample_count (W a)], sum_const,
    smul_eq_mul]

/-- Sampling. Suppose every set `S` of vertices satisfies the linear bound
`#{edges in S} ≤ 4 |S| + #{crossings in S}`, where an edge has two vertices and a crossing four.
Averaging over random `S` of density `1 / c` gives the cubic form. -/
theorem sampling {V ι κ : Type*} [Fintype V] [DecidableEq V] (F : Finset ι) (X : Finset κ)
    (T : ι → Finset V) (U : κ → Finset V) (hT : ∀ e ∈ F, (T e).card = 2)
    (hU : ∀ x ∈ X, (U x).card = 4)
    (h : ∀ S : Finset V, (F.filter fun e => T e ⊆ S).card ≤
      4 * S.card + (X.filter fun x => U x ⊆ S).card) (c : ℕ) (hc : 0 < c) :
    c ^ 2 * F.card ≤ 4 * c ^ 3 * Fintype.card V + X.card := by
  have : NeZero c := ⟨hc.ne'⟩
  have e1 := sample_total (c := c) F T 2 hT
  have e2 := sample_total (c := c) X U 4 hU
  have e3 := sample_total (c := c) (univ : Finset V) (fun v => {v}) 1 (fun v _ => card_singleton v)
  have hS : ∀ χ : V → Fin c, ((univ : Finset V).filter fun v => ({v} : Finset V) ⊆ sample χ) = sample χ := by
    intro χ; ext v; simp
  simp only [hS] at e3
  have hsum := sum_le_sum fun (χ : V → Fin c) (_ : χ ∈ univ) => h (sample χ)
  rw [sum_add_distrib, ← mul_sum] at hsum
  set a := ∑ χ : V → Fin c, (F.filter fun a => T a ⊆ sample χ).card
  set b := ∑ χ : V → Fin c, (X.filter fun a => U a ⊆ sample χ).card
  set d := ∑ χ : V → Fin c, (sample χ).card
  have hM : 0 < c ^ Fintype.card V := pow_pos hc _
  refine Nat.le_of_mul_le_mul_right ?_ hM
  calc c ^ 2 * F.card * c ^ Fintype.card V = c ^ 2 * (c ^ 2 * a) := by rw [e1]; ring
    _ = c ^ 4 * a := by ring
    _ ≤ c ^ 4 * (4 * d + b) := Nat.mul_le_mul_left _ hsum
    _ = 4 * c ^ 3 * (c ^ 1 * d) + c ^ 4 * b := by ring
    _ = _ := by rw [e2, e3, card_univ]; ring

end

end ErdosBalogDistinctCircumradii
