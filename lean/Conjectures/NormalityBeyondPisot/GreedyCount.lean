import Conjectures.BugeaudCantorSelfNormal.Cylinders
import Conjectures.PisotRajchmanNormality.FullWords
import Conjectures.PisotRajchmanNormality.Parry

/-!
# Full words and the number of greedy cylinders

Every greedy cylinder of depth `n` is a full cylinder of some depth `n - l` followed by the first
`l` digits of the expansion of `1`. This bounds the number of depth-`n` cylinders that meet a short
interval, with no lower bound on the lengths of the cylinders.
-/

open MeasureTheory Filter Topology Set Real
open PisotRajchmanNormality BugeaudCantorSelfNormal

namespace NormalityBeyondPisot

variable {b : ℝ} (hb : 1 < b)
include hb

lemma greedy_of_digit (d : ℕ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    greedy b (b⁻¹ * (d + y)) = y ∧ ⌊b * (b⁻¹ * (d + y))⌋₊ = d := by
  have hb0 : b ≠ 0 := by linarith
  refine ⟨greedy_digit hb d hy, ?_⟩
  rw [mul_inv_cancel_left₀ hb0]
  exact (Nat.floor_eq_iff (by linarith [hy.1, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)])).2
    ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- The points just below `s` follow the expansion of `s`. -/
lemma tail_follow (l : ℕ) : ∀ {s v : ℝ}, s ∈ Icc (0 : ℝ) 1 → v ∈ Ico 0 ((greedy b)^[l] s) →
    s - (b⁻¹) ^ l * ((greedy b)^[l] s - v) ∈ Ico 0 s ∧
      digs b l (s - (b⁻¹) ^ l * ((greedy b)^[l] s - v)) = digs b l s ∧
      (greedy b)^[l] (s - (b⁻¹) ^ l * ((greedy b)^[l] s - v)) = v := by
  have hb0 : 0 < b := by linarith
  induction l with
  | zero =>
    intro s v hs hv
    have hv : v ∈ Ico 0 s := hv
    refine ⟨by simpa using hv, rfl, by simp⟩
  | succ l ih =>
    intro s v hs hv
    rw [Function.iterate_succ_apply] at hv ⊢
    obtain ⟨h1, h2, h3⟩ := ih (greedy_mem b s) hv
    set w := greedy b s - (b⁻¹) ^ l * ((greedy b)^[l] (greedy b s) - v) with hw
    have hfl : (⌊b * s⌋₊ : ℝ) + greedy b s = b * s := nfloor_add_greedy hb0.le hs.1
    have e : s - (b⁻¹) ^ (l + 1) * ((greedy b)^[l] (greedy b s) - v) = b⁻¹ * (⌊b * s⌋₊ + w) := by
      have h : s = b⁻¹ * (⌊b * s⌋₊ + greedy b s) := by rw [hfl]; field_simp
      rw [hw, pow_succ]; linear_combination h
    have hw1 : w ∈ Ico (0 : ℝ) 1 := ⟨h1.1, h1.2.trans (greedy_lt_one b s)⟩
    obtain ⟨g1, g2⟩ := greedy_of_digit hb ⌊b * s⌋₊ hw1
    rw [e]
    refine ⟨⟨by have := hw1.1; positivity, ?_⟩, ?_, ?_⟩
    · have : s = b⁻¹ * (b * s) := by field_simp
      rw [this, ← hfl]
      refine mul_lt_mul_of_pos_left ?_ (inv_pos.2 hb0)
      have : ⌊b * (b⁻¹ * (⌊b * s⌋₊ + greedy b s))⌋₊ = ⌊b * s⌋₊ := by
        rw [hfl, inv_mul_cancel_left₀ hb0.ne']
      rw [this]; linarith [h1.2]
    · simp only [digs]; rw [g1, g2, h2]
    · rw [Function.iterate_succ_apply, g1]; exact h3

lemma below_of_eq {n : ℕ} {x y u s : ℝ} (h : u < s) (e : u = s - (b⁻¹) ^ n * (x - y)) : y < x := by
  have hb0 : 0 < b := by linarith
  have : 0 < (b⁻¹) ^ n := by positivity
  by_contra hc
  nlinarith

/-- The position of a point relative to the last full prefix, in the interval `[0, s)`. -/
lemma decomp (n : ℕ) : ∀ {s u : ℝ}, s ∈ Icc (0 : ℝ) 1 → u ∈ Ico 0 s →
    (∃ l ≤ n, ∃ p ∈ full b (n - l), p + (b⁻¹) ^ (n - l) ≤ s ∧
      (greedy b)^[n] u < (greedy b)^[l] 1 ∧
      u = p + (b⁻¹) ^ (n - l) * (1 - (b⁻¹) ^ l * ((greedy b)^[l] 1 - (greedy b)^[n] u))) ∨
    u = s - (b⁻¹) ^ n * ((greedy b)^[n] s - (greedy b)^[n] u) := by
  have hb0 : 0 < b := by linarith
  induction n with
  | zero => intro s u _ _; right; simp
  | succ n ih =>
    intro s u hs hu
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, (hu.2.trans_le hs.2).le⟩
    set d := ⌊b * u⌋₊ with hd
    set d' := ⌊b * s⌋₊ with hd'
    have e1 : (d : ℝ) + greedy b u = b * u := nfloor_add_greedy hb0.le hu.1
    have e2 : (d' : ℝ) + greedy b s = b * s := nfloor_add_greedy hb0.le hs.1
    have eu : u = b⁻¹ * (d + greedy b u) := by rw [e1]; field_simp
    have es : s = b⁻¹ * (d' + greedy b s) := by rw [e2]; field_simp
    have hbs : b * s ≤ b := by nlinarith [hs.2]
    have hdd : d ≤ d' := Nat.floor_mono (mul_le_mul_of_nonneg_left hu.2.le hb0.le)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    -- transporting a full word through a first digit
    have lift : ∀ l ≤ n, ∀ p ∈ full b (n - l), d + (p + (b⁻¹) ^ (n - l)) ≤ b * s →
        (greedy b)^[n] (greedy b u) < (greedy b)^[l] 1 →
        greedy b u = p + (b⁻¹) ^ (n - l) * (1 - (b⁻¹) ^ l * ((greedy b)^[l] 1
          - (greedy b)^[n] (greedy b u))) →
        ∃ l ≤ n + 1, ∃ p ∈ full b (n + 1 - l), p + (b⁻¹) ^ (n + 1 - l) ≤ s ∧
          (greedy b)^[n] (greedy b u) < (greedy b)^[l] 1 ∧
          u = p + (b⁻¹) ^ (n + 1 - l) * (1 - (b⁻¹) ^ l * ((greedy b)^[l] 1
            - (greedy b)^[n] (greedy b u))) := by
      intro l hl p hp hps hlt hup
      refine ⟨l, by omega, b⁻¹ * (d + p), ?_, ?_, hlt, ?_⟩
      · rw [show n + 1 - l = n - l + 1 by omega, mem_full_succ hb]
        exact ⟨d, p, hp, by linarith, rfl⟩
      · rw [show n + 1 - l = n - l + 1 by omega, pow_succ]
        have h1 := mul_le_mul_of_nonneg_left hps (inv_pos.2 hb0).le
        rw [inv_mul_cancel_left₀ hb0.ne'] at h1
        linarith
      · rw [show n + 1 - l = n - l + 1 by omega, pow_succ]
        linear_combination eu + b⁻¹ * hup
    rcases hdd.eq_or_lt with h | h
    · have hlt : greedy b u < greedy b s := by
        have := mul_lt_mul_of_pos_left hu.2 hb0
        rw [← e1, ← e2, h] at this; linarith
      rcases ih (greedy_mem b s) ⟨greedy_nonneg b u, hlt⟩ with ⟨l, hl, p, hp, hps, hlt', hup⟩ | h1
      · left; exact lift l hl p hp (by rw [← e2, h]; linarith) hlt' hup
      · right
        rw [h] at eu
        rw [pow_succ]
        linear_combination eu + b⁻¹ * h1 - es
    · have hd1 : (d : ℝ) + 1 ≤ d' := by exact_mod_cast h
      have hle : (d : ℝ) + 1 ≤ b * s := by linarith [greedy_nonneg b s]
      left
      rcases ih (s := 1) one_mem ⟨greedy_nonneg b u, greedy_lt_one b u⟩ with
        ⟨l, hl, p, hp, hps, hlt', hup⟩ | h1
      · exact lift l hl p hp (by linarith) hlt' hup
      · refine lift n le_rfl 0 (by simp [full]) (by simpa using hle) ?_ ?_
        · exact below_of_eq hb (greedy_lt_one b u) h1
        simpa using h1

/-- The digits do not change along a full cylinder. -/
lemma digs_full {n : ℕ} {p : ℝ} (h : IsFull b n p) {z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) :
    digs b n (p + (b⁻¹) ^ n * z) = digs b n p := by
  have hb0 : 0 < b := by linarith
  refine digs_congr n fun i hi => ?_
  have h1 := h.affine i hi.le z hz
  have h2 := h.affine (i + 1) hi z hz
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h2
  have hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ (greedy b)^[i] x := fun x hx => by
    rcases i with - | i
    · exact hx
    · rw [Function.iterate_succ_apply']; exact greedy_nonneg _ _
  have e1 := nfloor_add_greedy hb0.le (hp _ (by have := h.nonneg; have := hz.1; positivity :
    0 ≤ p + (b⁻¹) ^ n * z))
  have e2 := nfloor_add_greedy hb0.le (hp _ h.nonneg)
  have h3 : b * (b⁻¹) ^ (n - i) = (b⁻¹) ^ (n - (i + 1)) := by
    rw [show n - i = n - (i + 1) + 1 by omega, pow_succ]; field_simp
  rw [h2] at e1
  have h4 : b * (greedy b)^[i] (p + (b⁻¹) ^ n * z)
      = b * (greedy b)^[i] p + (b⁻¹) ^ (n - (i + 1)) * z := by rw [h1, ← h3]; ring
  have : (⌊b * (greedy b)^[i] (p + (b⁻¹) ^ n * z)⌋₊ : ℝ) = ⌊b * (greedy b)^[i] p⌋₊ := by linarith
  exact_mod_cast this

/-- `u` lies in the depth-`n` cylinder with the full prefix starting at `p` of length `n - l`,
followed by the first `l` digits of the expansion of `1`. -/
def At (b : ℝ) (n l : ℕ) (p u : ℝ) : Prop :=
  l ≤ n ∧ p ∈ full b (n - l) ∧ (greedy b)^[n] u < (greedy b)^[l] 1 ∧
    u = p + (b⁻¹) ^ (n - l) * (1 - (b⁻¹) ^ l * ((greedy b)^[l] 1 - (greedy b)^[n] u))

lemma exists_at (n : ℕ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : ∃ l p, At b n l p u := by
  rcases decomp hb n one_mem hu with ⟨l, hl, p, hp, -, h', h⟩ | h
  · exact ⟨l, p, hl, hp, h', h⟩
  · exact ⟨n, 0, le_rfl, by simp [full], below_of_eq hb hu.2 h, by simpa using h⟩

omit hb in
lemma pow_split {n l : ℕ} (hl : l ≤ n) : (b⁻¹) ^ (n - l) * (b⁻¹) ^ l = (b⁻¹) ^ n := by
  rw [← pow_add, Nat.sub_add_cancel hl]

lemma At.val_eq {n l : ℕ} {p u : ℝ} (h : At b n l p u) (hu : u ∈ Ico (0 : ℝ) 1) :
    val b (digs b n u) = p + (b⁻¹) ^ (n - l) * (1 - (b⁻¹) ^ l * (greedy b)^[l] 1) := by
  rw [val_digs hb n hu.1]
  linear_combination h.2.2.2 + (greedy b)^[n] u * pow_split (b := b) h.1

omit hb in
lemma digs_prefix {n k : ℕ} (hk : k ≤ n) {x y : ℝ} (h : digs b n x = digs b n y) :
    digs b k x = digs b k y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [digs_add, digs_add] at h
  exact (List.append_inj h (by simp)).1

omit hb in
lemma At.end_eq {n l : ℕ} {p u : ℝ} (h : At b n l p u) :
    u = p + (b⁻¹) ^ (n - l) - (b⁻¹) ^ n * ((greedy b)^[l] 1 - (greedy b)^[n] u) := by
  linear_combination h.2.2.2 - ((greedy b)^[l] 1 - (greedy b)^[n] u) * pow_split (b := b) h.1

/-- The prefix of length `n - l` is the full word. -/
lemma At.digs_eq {n l : ℕ} {p u : ℝ} (h : At b n l p u) (hu : u ∈ Ico (0 : ℝ) 1) :
    digs b (n - l) u = digs b (n - l) p := by
  have hb0 : 0 < b := by linarith
  obtain ⟨hl, hp, hlt, he⟩ := h
  have hu0 : (greedy b)^[l] 1 - (greedy b)^[n] u ≤ 1 := by
    have h1 : (greedy b)^[l] 1 ≤ 1 := (iterate_greedy_mem b one_mem l).2
    have h2 := (iterate_greedy_mem b ⟨hu.1, hu.2.le⟩ n).1
    linarith
  have hl1 : (b⁻¹) ^ l ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb.le)
  have hl0 : 0 < (b⁻¹) ^ l := by positivity
  rw [he]
  exact digs_full hb ((mem_full_iff hb).1 hp) ⟨by nlinarith, by nlinarith⟩

omit hb in
lemma iterate_lt_one {n : ℕ} {x : ℝ} (hx : x < 1) : (greedy b)^[n] x < 1 := by
  rcases n with - | k
  · exact hx
  · rw [Function.iterate_succ_apply']; exact greedy_lt_one _ _

lemma sub_eq_of_digs {n : ℕ} {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (h : digs b n x = digs b n u) :
    x - u = (b⁻¹) ^ n * ((greedy b)^[n] x - (greedy b)^[n] u) := by
  have hb0 : 0 < b := by linarith
  rw [iterate_sub hb hx hu h, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, one_mul]

/-- The whole cylinder has the same position. -/
lemma At.congr {n l : ℕ} {p u x : ℝ} (h : At b n l p u) (hu : u ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ico (0 : ℝ) 1) (hxu : digs b n x = digs b n u) : At b n l p x := by
  have hb0 : 0 < b := by linarith
  have hpf := (mem_full_iff hb).1 h.2.1
  have hpos : 0 < (b⁻¹) ^ (n - l) := by positivity
  have hxe := sub_eq_of_digs hb hx.1 hu.1 hxu
  have hue := h.end_eq
  have hxe' : x = p + (b⁻¹) ^ (n - l) - (b⁻¹) ^ n * ((greedy b)^[l] 1 - (greedy b)^[n] x) := by
    linear_combination hxe + hue
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  swap
  · linear_combination hxe' + ((greedy b)^[l] 1 - (greedy b)^[n] x) * pow_split (b := b) h.1
  by_contra hcon
  push Not at hcon
  have hposn : 0 < (b⁻¹) ^ n := by positivity
  have hex : p + (b⁻¹) ^ (n - l) ≤ x := by nlinarith
  have hd : digs b (n - l) x = digs b (n - l) p :=
    (digs_prefix (Nat.sub_le _ _) hxu).trans (h.digs_eq hb hu)
  have h1 := iterate_sub hb hx.1 hpf.nonneg hd
  rw [hpf.last, sub_zero] at h1
  have h2 : (1 : ℝ) ≤ b ^ (n - l) * (x - p) := by
    have : b ^ (n - l) * (b⁻¹) ^ (n - l) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hb0.ne', one_pow]
    rw [← this]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [iterate_lt_one (b := b) (n := n - l) hx.2]

/-- The point with a given position and a given remainder `v`. -/
lemma point_at {n l : ℕ} {p v : ℝ} (hl : l ≤ n) (hp : p ∈ full b (n - l))
    (hv : v ∈ Ico 0 ((greedy b)^[l] 1)) :
    p + (b⁻¹) ^ (n - l) * (1 - (b⁻¹) ^ l * ((greedy b)^[l] 1 - v)) ∈ Ico (0 : ℝ) 1 ∧
      digs b n (p + (b⁻¹) ^ (n - l) * (1 - (b⁻¹) ^ l * ((greedy b)^[l] 1 - v)))
        = digs b (n - l) p ++ digs b l 1 ∧
      (greedy b)^[n] (p + (b⁻¹) ^ (n - l) * (1 - (b⁻¹) ^ l * ((greedy b)^[l] 1 - v))) = v ∧
      At b n l p (p + (b⁻¹) ^ (n - l) * (1 - (b⁻¹) ^ l * ((greedy b)^[l] 1 - v))) := by
  have hb0 : 0 < b := by linarith
  have hpf := (mem_full_iff hb).1 hp
  obtain ⟨h1, h2, h3⟩ := tail_follow hb l one_mem hv
  set z := 1 - (b⁻¹) ^ l * ((greedy b)^[l] 1 - v) with hzdef
  have hz : (greedy b)^[n - l] (p + (b⁻¹) ^ (n - l) * z) = z := by
    rw [hpf.affine _ le_rfl z h1, hpf.last]; simp
  have hn : n = n - l + l := (Nat.sub_add_cancel hl).symm
  have hpos : 0 < (b⁻¹) ^ (n - l) := by positivity
  have hT : (greedy b)^[n] (p + (b⁻¹) ^ (n - l) * z) = v := by
    rw [show (greedy b)^[n] = (greedy b)^[l + (n - l)] by rw [Nat.add_sub_cancel' hl],
      Function.iterate_add_apply, hz, h3]
  refine ⟨⟨?_, ?_⟩, ?_, hT, hl, hp, ?_, ?_⟩
  · have := hpf.nonneg; have := h1.1; positivity
  · have := hpf.right_le; nlinarith [h1.2]
  · rw [hn, digs_add, ← hn, hz, h2, digs_full hb hpf h1]
  · rw [hT]; exact hv.2
  · rw [hT]

/-- The image of the depth-`n` cylinder of `u` under the `n`-th iterate. -/
theorem At.image {n l : ℕ} {p u : ℝ} (h : At b n l p u) (hu : u ∈ Ico (0 : ℝ) 1) :
    (greedy b)^[n] '' cyl b (digs b n u) = Ico 0 ((greedy b)^[l] 1) := by
  ext v
  simp only [mem_image, cyl, mem_ofPred_eq, length_digs]
  constructor
  · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
    exact ⟨(iterate_greedy_mem b ⟨hx.1, hx.2.le⟩ n).1, (h.congr hb hu hx hd).2.2.1⟩
  · intro hv
    obtain ⟨k1, k2, k3, -⟩ := point_at hb h.1 h.2.1 hv
    refine ⟨_, ⟨k1, ?_⟩, k3⟩
    have hTu : (greedy b)^[n] u ∈ Ico 0 ((greedy b)^[l] 1) :=
      ⟨(iterate_greedy_mem b ⟨hu.1, hu.2.le⟩ n).1, h.2.2.1⟩
    have := (point_at hb h.1 h.2.1 hTu).2.1
    rw [← h.2.2.2] at this
    rw [k2, this]

omit hb in
lemma orbit_one_lt {l : ℕ} (hl : 1 ≤ l) : (greedy b)^[l] 1 < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [Function.iterate_succ_apply']; exact greedy_lt_one _ _

/-- The position is unique. -/
theorem At.unique {n l l' : ℕ} {p p' u : ℝ} (h : At b n l p u) (h' : At b n l' p' u)
    (hu : u ∈ Ico (0 : ℝ) 1) : l = l' ∧ p = p' := by
  have hb0 : 0 < b := by linarith
  have key : ∀ {l l' : ℕ} {p p' : ℝ}, At b n l p u → At b n l' p' u → l < l' → False := by
    intro l l' p p' h h' hlt
    -- compare at depth `n - l`
    have hpf := (mem_full_iff hb).1 h.2.1
    have hpf' := (mem_full_iff hb).1 h'.2.1
    set z' := 1 - (b⁻¹) ^ l' * ((greedy b)^[l'] 1 - (greedy b)^[n] u) with hz'
    have hTu := (iterate_greedy_mem b ⟨hu.1, hu.2.le⟩ n).1
    obtain ⟨t1, t2, t3⟩ := tail_follow hb l' one_mem ⟨hTu, h'.2.2.1⟩
    have hl' := h'.1
    -- the point of `[0, 1)` just below `1` followed for `l' - l` steps
    have e1 : (greedy b)^[n - l'] u = z' := by
      rw [h'.2.2.2, hpf'.affine _ le_rfl z' t1, hpf'.last]; simp
    have hk : n - l = (l' - l) + (n - l') := by omega
    have e2 : (greedy b)^[n - l] u = (greedy b)^[l' - l] z' := by
      rw [hk, Function.iterate_add_apply, e1]
    have e3 : z' - 1 = (b⁻¹) ^ (l' - l) * ((greedy b)^[l' - l] z' - (greedy b)^[l' - l] 1) :=
      sub_eq_of_digs hb t1.1 zero_le_one (digs_prefix (Nat.sub_le _ _) t2)
    have hat : At b (n - l) (l' - l) p' u := by
      have e4 : n - l - (l' - l) = n - l' := by omega
      have hz1 : z' = 1 - (b⁻¹) ^ (l' - l) * ((greedy b)^[l' - l] 1 - (greedy b)^[n - l] u) := by
        rw [e2]; linear_combination e3
      refine ⟨by omega, by rw [e4]; exact h'.2.1, ?_, ?_⟩
      · rw [e2]
        have : 0 < (b⁻¹) ^ (l' - l) := by positivity
        have := t1.2
        nlinarith
      · rw [e4, ← hz1]; exact h'.2.2.2
    have hat0 : At b (n - l) 0 p u := by
      set z := 1 - (b⁻¹) ^ l * ((greedy b)^[l] 1 - (greedy b)^[n] u) with hz
      obtain ⟨s1, -, -⟩ := tail_follow hb l one_mem ⟨hTu, h.2.2.1⟩
      have e5 : (greedy b)^[n - l] u = z := by
        rw [h.2.2.2, hpf.affine _ le_rfl z s1, hpf.last]; simp
      refine ⟨Nat.zero_le _, h.2.1, ?_, ?_⟩
      · rw [e5]; exact s1.2
      · rw [e5]; simp only [Nat.sub_zero, pow_zero, Function.iterate_zero, id]
        rw [one_mul, sub_sub_cancel]; exact h.2.2.2
    have h1 := hat.image hb hu
    have h2 := hat0.image hb hu
    rw [h1] at h2
    have h3 := orbit_one_lt (b := b) (show 1 ≤ l' - l by omega)
    have h4 := (iterate_greedy_mem b one_mem (l' - l)).1
    have : (greedy b)^[l' - l] 1 ∈ Ico 0 ((greedy b)^[0] 1) := ⟨h4, h3⟩
    rw [← h2] at this
    exact lt_irrefl _ this.2
  rcases lt_trichotomy l l' with hl | rfl | hl
  · exact (key h h' hl).elim
  · refine ⟨rfl, ?_⟩
    linear_combination h'.end_eq - h.end_eq
  · exact (key h' h hl).elim

/-! ### Counting -/

omit hb in
/-- Separated points in an interval. -/
lemma card_separated {F : Finset ℝ} {r c D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (hsep : ∀ u ∈ F, ∀ v ∈ F, u < v → u + r ≤ v) (hF : ∀ u ∈ F, u ∈ Icc c (c + D)) :
    (F.card : ℝ) ≤ D / r + 1 := by
  have hinj : Set.InjOn (fun u => ⌊(u - c) / r⌋₊) (F : Set ℝ) := by
    have key : ∀ u ∈ F, ∀ v ∈ F, u < v → ⌊(u - c) / r⌋₊ ≠ ⌊(v - c) / r⌋₊ := by
      intro u hu v hv huv h
      have h1 := hsep u hu v hv huv
      have h2 : 0 ≤ (u - c) / r := div_nonneg (by linarith [(hF u hu).1]) hr.le
      have h3 : (u - c) / r + 1 ≤ (v - c) / r := by
        rw [div_add_one hr.ne']; exact div_le_div_of_nonneg_right (by linarith) hr.le
      have h4 := Nat.floor_mono h3
      rw [Nat.floor_add_one h2] at h4
      omega
    intro u hu v hv h
    rcases lt_trichotomy u v with h1 | h1 | h1
    · exact (key u hu v hv h1 h).elim
    · exact h1
    · exact (key v hv u hu h1 h.symm).elim
  have h1 : F.card ≤ (Finset.range (⌊D / r⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn _ (fun u hu => ?_) hinj
    simp only [Finset.coe_range, mem_Iio]
    refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    exact div_le_div_of_nonneg_right (by linarith [(hF u hu).2]) hr.le
  rw [Finset.card_range] at h1
  have h2 := Nat.floor_le (div_nonneg hD hr.le)
  have h3 : (F.card : ℝ) ≤ ⌊D / r⌋₊ + 1 := by exact_mod_cast h1
  linarith

open Classical in
/-- The possible positions at depth `n` of the points of `[c, c + D]`. -/
noncomputable def positions (b : ℝ) (n : ℕ) (c D : ℝ) : Finset (Σ _ : ℕ, ℝ) :=
  (Finset.range (n + 1)).sigma fun l =>
    (full b (n - l)).filter fun p => p ∈ Icc (c - (b⁻¹) ^ (n - l)) (c - (b⁻¹) ^ (n - l)
      + (D + (b⁻¹) ^ (n - l)))

lemma card_positions (n : ℕ) (c : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ((positions b n c D).card : ℝ) ≤ ∑ l ∈ Finset.range (n + 1), (D * b ^ (n - l) + 2) := by
  classical
  have hb0 : 0 < b := by linarith
  rw [positions, Finset.card_sigma]
  push_cast
  refine Finset.sum_le_sum fun l _ => ?_
  have hr : 0 < (b⁻¹) ^ (n - l) := by positivity
  refine (card_separated (c := c - (b⁻¹) ^ (n - l)) hr (by linarith : 0 ≤ D + (b⁻¹) ^ (n - l))
    ?_ ?_).trans_eq ?_
  · intro u hu v hv huv
    rw [Finset.mem_filter] at hu hv
    exact full_separated hb ((mem_full_iff hb).1 hu.1) ((mem_full_iff hb).1 hv.1) huv
  · intro u hu
    rw [Finset.mem_filter] at hu; exact hu.2
  · rw [add_div, div_self hr.ne', div_eq_mul_inv, ← inv_pow, inv_inv]; ring

lemma At.mem_positions {n l : ℕ} {p u c D x : ℝ} (h : At b n l p u) (hu : u ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ closure (cyl b (digs b n u))) (hxc : x ∈ Icc c (c + D)) :
    (⟨l, p⟩ : Σ _ : ℕ, ℝ) ∈ positions b n c D := by
  classical
  have hb0 : 0 < b := by linarith
  have hsub : closure (cyl b (digs b n u)) ⊆ Icc p (p + (b⁻¹) ^ (n - l)) := by
    refine closure_minimal ?_ isClosed_Icc
    rintro y ⟨hy, hd⟩
    rw [length_digs] at hd
    have h1 := h.congr hb hu hy hd
    have h2 := h1.end_eq
    have h3 := h1.2.2.1
    have h4 := (iterate_greedy_mem b ⟨hy.1, hy.2.le⟩ n).1
    have h5 := (iterate_greedy_mem b one_mem l).2
    have h6 : 0 < (b⁻¹) ^ n := by positivity
    have h7 : (b⁻¹) ^ n ≤ (b⁻¹) ^ (n - l) :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hb.le) (Nat.sub_le _ _)
    constructor <;> nlinarith
  have h1 := hsub hx
  rw [positions, Finset.mem_sigma, Finset.mem_filter]
  refine ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h.1), h.2.1, ?_, ?_⟩
  · linarith [h1.2, hxc.1]
  · simp only; linarith [h1.1, hxc.2]

/-- **At most `3 (m + 1)` closed cylinders of depth `m` meet an interval of length `b ^ (-m)`.** -/
theorem card_cylinders_le (m : ℕ) (c : ℝ) :
    {w : List ℕ | (∃ u ∈ Ico (0 : ℝ) 1, digs b m u = w) ∧
      (closure (cyl b w) ∩ Icc c (c + (b⁻¹) ^ m)).Nonempty}.Finite ∧
    {w : List ℕ | (∃ u ∈ Ico (0 : ℝ) 1, digs b m u = w) ∧
      (closure (cyl b w) ∩ Icc c (c + (b⁻¹) ^ m)).Nonempty}.ncard ≤ 3 * (m + 1) := by
  classical
  have hb0 : 0 < b := by linarith
  set Φ : (Σ _ : ℕ, ℝ) → List ℕ := fun q =>
    digs b m (q.2 + (b⁻¹) ^ (m - q.1) * (1 - (b⁻¹) ^ q.1 * (greedy b)^[q.1] 1)) with hΦ
  have hsub : {w : List ℕ | (∃ u ∈ Ico (0 : ℝ) 1, digs b m u = w) ∧
      (closure (cyl b w) ∩ Icc c (c + (b⁻¹) ^ m)).Nonempty}
      ⊆ ((positions b m c ((b⁻¹) ^ m)).image Φ : Finset (List ℕ)) := by
    rintro w ⟨⟨u, hu, rfl⟩, x, hx, hxc⟩
    obtain ⟨l, p, h⟩ := exists_at hb m hu
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨⟨l, p⟩, h.mem_positions hb hu hx hxc, ?_⟩
    simp only [hΦ]
    rw [← h.val_eq hb hu, digs_val hb m ⟨hu.1, hu.2.le⟩]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have h1 : ((positions b m c ((b⁻¹) ^ m)).card : ℝ) ≤ 3 * (m + 1) := by
    refine (card_positions hb m c (by positivity)).trans ?_
    calc _ ≤ ∑ l ∈ Finset.range (m + 1), (3 : ℝ) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hl : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
          have : (b⁻¹) ^ m * b ^ (m - l) = (b⁻¹) ^ l := by
            rw [← pow_split hl, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, one_mul]
          rw [this]
          linarith [pow_le_one₀ (n := l) (by positivity) (inv_le_one_of_one_le₀ hb.le)]
      _ = 3 * (m + 1) := by simp; ring
  have h2 : (positions b m c ((b⁻¹) ^ m)).card ≤ 3 * (m + 1) := by exact_mod_cast h1
  calc _ ≤ ((positions b m c ((b⁻¹) ^ m)).image Φ : Set (List ℕ)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ _ := by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans h2

/-- The number of preimages under the `n`-th iterate in a short interval. -/
theorem card_preimages_le (n : ℕ) {c D v : ℝ} (hD : 0 ≤ D) {F : Finset ℝ}
    (hF : ∀ u ∈ F, u ∈ Ico (0 : ℝ) 1 ∧ u ∈ Icc c (c + D) ∧ (greedy b)^[n] u = v) :
    (F.card : ℝ) ≤ ∑ l ∈ Finset.range (n + 1), (D * b ^ (n - l) + 2) := by
  classical
  refine le_trans ?_ (card_positions hb n c hD)
  set Ψ : (Σ _ : ℕ, ℝ) → ℝ := fun q =>
    q.2 + (b⁻¹) ^ (n - q.1) * (1 - (b⁻¹) ^ q.1 * ((greedy b)^[q.1] 1 - v)) with hΨ
  have hsub : F ⊆ (positions b n c D).image Ψ := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hF u hu
    obtain ⟨l, p, h⟩ := exists_at hb n h1
    rw [Finset.mem_image]
    refine ⟨⟨l, p⟩, h.mem_positions hb h1 (subset_closure ⟨h1, by rw [length_digs]⟩) h2, ?_⟩
    simp only [hΨ]; rw [← h3]; exact h.2.2.2.symm
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le

/-! ### The partition into return words -/

/-- The left end point of the return word `d₁ … d_l j`. -/
noncomputable def ret (b : ℝ) (l j : ℕ) : ℝ :=
  1 - (b⁻¹) ^ l * ((greedy b)^[l] 1 - b⁻¹ * j)

lemma ret_add (l j : ℕ) {z : ℝ} (hj : j < ⌊b * (greedy b)^[l] 1⌋₊) (hz : z ∈ Ico (0 : ℝ) 1) :
    ret b l j + (b⁻¹) ^ (l + 1) * z ∈ Ico (0 : ℝ) 1 ∧
      digs b (l + 1) (ret b l j + (b⁻¹) ^ (l + 1) * z) = digs b l 1 ++ [j] ∧
      (greedy b)^[l + 1] (ret b l j + (b⁻¹) ^ (l + 1) * z) = z := by
  have hb0 : 0 < b := by linarith
  have h1 : (j : ℝ) + 1 ≤ b * (greedy b)^[l] 1 := by
    have h2 : j + 1 ≤ ⌊b * (greedy b)^[l] 1⌋₊ := hj
    have h3 : ((j + 1 : ℕ) : ℝ) ≤ ⌊b * (greedy b)^[l] 1⌋₊ := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (mul_nonneg hb0.le (iterate_greedy_mem b one_mem l).1))
  have hv : b⁻¹ * (j + z) ∈ Ico 0 ((greedy b)^[l] 1) := by
    refine ⟨by have := hz.1; positivity, ?_⟩
    rw [inv_mul_lt_iff₀ hb0]; linarith [hz.2]
  obtain ⟨t1, t2, t3⟩ := tail_follow hb l one_mem hv
  obtain ⟨g1, g2⟩ := greedy_of_digit hb j hz
  have e : ret b l j + (b⁻¹) ^ (l + 1) * z
      = 1 - (b⁻¹) ^ l * ((greedy b)^[l] 1 - b⁻¹ * (j + z)) := by rw [ret, pow_succ]; ring
  rw [e]
  refine ⟨t1, ?_, ?_⟩
  · rw [digs_add, t2, t3]; simp [digs, g2]
  · rw [Function.iterate_succ_apply', t3, g1]

/-- **Return words are full** and their cylinders are the intervals from `ret b l j` of length
`b ^ (-(l + 1))`. -/
theorem return_full {l j : ℕ} (hj : j < ⌊b * (greedy b)^[l] 1⌋₊) :
    IsFull b (l + 1) (ret b l j) ∧
      cyl b (digs b l 1 ++ [j]) = Ico (ret b l j) (ret b l j + (b⁻¹) ^ (l + 1)) := by
  have hb0 : 0 < b := by linarith
  have hpos : 0 < (b⁻¹) ^ (l + 1) := by positivity
  have h0 := ret_add hb l j hj (z := 0) ⟨le_rfl, zero_lt_one⟩
  rw [mul_zero, add_zero] at h0
  have hlen : (digs b l 1 ++ [j]).length = l + 1 := by simp
  constructor
  · refine ⟨h0.1.1, ?_, fun i hi z hz => ?_, h0.2.2⟩
    · by_contra hc
      push Not at hc
      set z := (1 - ret b l j) * b ^ (l + 1) with hz
      have hp : (b⁻¹) ^ (l + 1) * b ^ (l + 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow]
      have hz1 : z ∈ Ico (0 : ℝ) 1 := by
        refine ⟨mul_nonneg (by linarith [h0.1.2]) (by positivity), ?_⟩
        rw [← hp]; exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
      have := (ret_add hb l j hj hz1).1.2
      have e : (b⁻¹) ^ (l + 1) * z = 1 - ret b l j := by rw [hz]; linear_combination (1 - ret b l j) * hp
      linarith
    · have h1 := ret_add hb l j hj hz
      have h2 := iterate_sub hb h1.1.1 h0.1.1 (digs_prefix hi (h1.2.1.trans h0.2.1.symm))
      have h3 : b ^ i * (b⁻¹) ^ (l + 1) = (b⁻¹) ^ (l + 1 - i) := by
        rw [← pow_split hi, mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, mul_one]
      rw [← h3]; linear_combination h2
  · ext x
    constructor
    · rintro ⟨hx, hd⟩
      rw [hlen] at hd
      have h2 := sub_eq_of_digs hb hx.1 h0.1.1 (hd.trans h0.2.1.symm)
      rw [h0.2.2, sub_zero] at h2
      have h3 := (iterate_greedy_mem b ⟨hx.1, hx.2.le⟩ (l + 1)).1
      have h4 := iterate_lt_one (b := b) (n := l + 1) hx.2
      constructor <;> nlinarith
    · intro hx
      have hp : (b⁻¹) ^ (l + 1) * b ^ (l + 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow]
      have hz1 : (x - ret b l j) * b ^ (l + 1) ∈ Ico (0 : ℝ) 1 := by
        refine ⟨mul_nonneg (by linarith [hx.1]) (by positivity), ?_⟩
        rw [← hp]; exact mul_lt_mul_of_pos_right (by linarith [hx.2]) (by positivity)
      have h1 := ret_add hb l j hj hz1
      have e : ret b l j + (b⁻¹) ^ (l + 1) * ((x - ret b l j) * b ^ (l + 1)) = x := by
        linear_combination (x - ret b l j) * hp
      rw [e] at h1
      exact ⟨h1.1, by rw [hlen]; exact h1.2.1⟩

/-- **The return words partition `[0, 1)`.** -/
theorem existsUnique_return {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ∃! q : ℕ × ℕ, q.2 < ⌊b * (greedy b)^[q.1] 1⌋₊ ∧ u ∈ cyl b (digs b q.1 1 ++ [q.2]) := by
  classical
  have hb0 : 0 < b := by linarith
  have hex : ∃ n, digs b n u ≠ digs b n 1 := by
    by_contra hc
    push Not at hc
    have h1 : Tendsto (fun n : ℕ => (b⁻¹) ^ n) atTop (𝓝 0) := pow_inv_tendsto hb
    obtain ⟨n, hn⟩ := (h1.eventually (Iio_mem_nhds (sub_pos.2 hu.2))).exists
    have hn : (b⁻¹) ^ n < 1 - u := hn
    have h2 := sub_eq_of_digs hb zero_le_one hu.1 (hc n).symm
    have h3 := (iterate_greedy_mem b one_mem n).2
    have h4 := (iterate_greedy_mem b ⟨hu.1, hu.2.le⟩ n).1
    have h5 : 0 < (b⁻¹) ^ n := by positivity
    nlinarith
  set k := Nat.find hex with hk
  have hk1 := Nat.find_spec hex
  obtain ⟨l, hl⟩ : ∃ l, k = l + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [← hk, h] at hk1; exact hk1 rfl
  have hl1 : digs b l u = digs b l 1 := not_not.1 (Nat.find_min hex (m := l) (by omega))
  have hT : (greedy b)^[l] u < (greedy b)^[l] 1 := by
    have h2 := sub_eq_of_digs hb zero_le_one hu.1 hl1.symm
    have h5 : 0 < (b⁻¹) ^ l := by positivity
    have := hu.2
    by_contra hc; nlinarith
  have hsplit : ∀ x n, digs b (n + 1) x = digs b n x ++ [⌊b * (greedy b)^[n] x⌋₊] := fun x n => by
    rw [digs_add]; simp [digs]
  have hlt : ⌊b * (greedy b)^[l] u⌋₊ < ⌊b * (greedy b)^[l] 1⌋₊ := by
    refine lt_of_le_of_ne (Nat.floor_mono (mul_le_mul_of_nonneg_left hT.le hb0.le)) fun h => ?_
    rw [← hk, hl, hsplit, hsplit, hl1, h] at hk1; exact hk1 rfl
  refine ⟨(l, ⌊b * (greedy b)^[l] u⌋₊), ⟨hlt, hu, ?_⟩, ?_⟩
  · simp only [List.length_append, length_digs, List.length_singleton]
    rw [hsplit, hl1]
  · rintro ⟨l', j⟩ ⟨h1, -, h2⟩
    simp only [List.length_append, length_digs, List.length_singleton] at h1 h2
    rw [hsplit] at h2
    obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp)
    have h4 : ⌊b * (greedy b)^[l'] u⌋₊ = j := by simpa using h4
    have hll : l' = l := by
      rcases lt_trichotomy l' l with h | h | h
      · have := digs_prefix (k := l' + 1) h hl1
        rw [hsplit, hsplit] at this
        have := (List.append_inj this (by simp)).2
        simp only [List.cons.injEq, and_true] at this
        omega
      · exact h
      · have := digs_prefix (k := l + 1) h h3
        rw [hsplit, hsplit] at this
        have := (List.append_inj this (by simp)).2
        simp only [List.cons.injEq, and_true] at this
        omega
    subst hll
    rw [h4]

end NormalityBeyondPisot
