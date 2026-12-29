import Conjectures.PlanarFanBlowups.Tree
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite set of linear growth with small Lipschitz images

Iterating the patterns of `PlanarFanBlowups.Tree` gives finite sets of grid points that spread like
a one-dimensional set, but whose images under Lipschitz functions to the integers are small.

* `exists_small_image`: for all `c` and `κ > 0` there is `L ≥ 1` such that for every `m ≥ 1` some
  set `E` of `L * m ^ 2` points in a square of side `L * m` has at most `240 * ρ * m` points in
  every square of side `ρ`, and at most `κ * L * m` values under every `c`-Lipschitz function.

In the written proof this role is played by the theorem of Vituškin, Ivanov and Mel'nikov together
with Frostman's lemma and a compactness argument (Lemma 1).  None of these is used or proved here.
-/

namespace PlanarFanBlowups

/-- `g` is `c`-Lipschitz for the maximum norm on the integer grid. -/
def GridLip (c : ℤ) (g : ℤ × ℤ → ℤ) : Prop :=
  ∀ (p q : ℤ × ℤ) (r : ℤ), |p.1 - q.1| ≤ r → |p.2 - q.2| ≤ r → |g p - g q| ≤ c * r

/-- Multiplication of both coordinates by `s`. -/
def scale (s : ℤ) (u : ℤ × ℤ) : ℤ × ℤ := (s * u.1, s * u.2)

/-- The side of the square that contains `cantor N D m d`. -/
def side (N m d : ℕ) : ℕ := N ^ d * m

lemma side_succ (N m d : ℕ) : side N m (d + 1) = N * side N m d := by unfold side; ring

/-- Start with a full square of side `m`; in each step place one copy of the previous set in every
cell of the pattern `D`. -/
def cantor (N : ℕ) (D : Finset (ℤ × ℤ)) (m : ℕ) : ℕ → Finset (ℤ × ℤ)
  | 0 => sq (0, 0) m
  | d + 1 => D.biUnion fun u => (cantor N D m d).image (· + scale (side N m d) u)

lemma mem_cantor_succ {N : ℕ} {D : Finset (ℤ × ℤ)} {m d : ℕ} {p : ℤ × ℤ} :
    p ∈ cantor N D m (d + 1) ↔ ∃ u ∈ D, p - scale (side N m d) u ∈ cantor N D m d := by
  simp only [cantor, Finset.mem_biUnion, Finset.mem_image]
  refine exists_congr fun u => and_congr Iff.rfl ⟨?_, fun h => ⟨_, h, by simp⟩⟩
  rintro ⟨a, ha, rfl⟩
  simpa using ha

lemma cell_unique {s x a b : ℤ} (h1 : 0 ≤ x - s * a) (h2 : x - s * a < s) (h3 : 0 ≤ x - s * b)
    (h4 : x - s * b < s) : a = b := by
  have hs : 0 < s := by omega
  have h5 : s * a < s * (b + 1) := by rw [mul_add]; omega
  have h6 : s * b < s * (a + 1) := by rw [mul_add]; omega
  have := lt_of_mul_lt_mul_left h5 hs.le
  have := lt_of_mul_lt_mul_left h6 hs.le
  omega

section
variable {N : ℕ} {D : Finset (ℤ × ℤ)} {m : ℕ}

lemma cantor_bounds (hD : ∀ p ∈ D, 0 ≤ p.1 ∧ p.1 < N ∧ 0 ≤ p.2 ∧ p.2 < N) (d : ℕ) :
    ∀ p ∈ cantor N D m d, 0 ≤ p.1 ∧ p.1 < side N m d ∧ 0 ≤ p.2 ∧ p.2 < side N m d := by
  induction d with
  | zero =>
    intro p hp
    have := mem_sq.1 hp
    simp only [side, pow_zero, one_mul]
    simpa using this
  | succ d ih =>
    intro p hp
    obtain ⟨u, hu, h⟩ := mem_cantor_succ.1 hp
    have h1 := ih _ h
    have h2 := hD u hu
    simp only [scale, Prod.fst_sub, Prod.snd_sub] at h1
    rw [side_succ]; push_cast
    have hs : (0 : ℤ) ≤ side N m d := by positivity
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma card_cantor (hD : ∀ p ∈ D, 0 ≤ p.1 ∧ p.1 < N ∧ 0 ≤ p.2 ∧ p.2 < N) (hN : D.card = N)
    (d : ℕ) : (cantor N D m d).card = side N m d * m := by
  induction d with
  | zero => simp [cantor, card_sq, side]
  | succ d ih =>
    rw [cantor, Finset.card_biUnion]
    · simp_rw [Finset.card_image_of_injective _ (add_left_injective _), ih]
      rw [Finset.sum_const, hN, side_succ, smul_eq_mul, mul_assoc]
    · intro u _ v _ huv
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hp'
      have h1 := cantor_bounds hD d a ha
      have h2 := cantor_bounds hD d b hb
      have e1 := congrArg Prod.fst hab
      have e2 := congrArg Prod.snd hab
      simp only [scale, Prod.fst_add, Prod.snd_add] at e1 e2
      apply huv
      refine Prod.ext ?_ ?_
      · exact cell_unique (s := side N m d) (x := a.1 + side N m d * u.1) (by omega) (by omega)
          (by omega) (by omega)
      · exact cell_unique (s := side N m d) (x := a.2 + side N m d * u.2) (by omega) (by omega)
          (by omega) (by omega)

/-- Points of a later stage lie in lattice translates of every earlier stage. -/
lemma cantor_lattice (d j : ℕ) : ∀ p ∈ cantor N D m (d + j),
    ∃ v : ℤ × ℤ, p - scale (side N m d) v ∈ cantor N D m d := by
  induction j with
  | zero => intro p hp; exact ⟨(0, 0), by simpa [scale, Prod.mk_zero_zero] using hp⟩
  | succ j ih =>
    intro p hp
    obtain ⟨u, -, h⟩ := mem_cantor_succ.1 (show p ∈ cantor N D m ((d + j) + 1) from hp)
    obtain ⟨v, hv⟩ := ih _ h
    refine ⟨v + scale ((N : ℤ) ^ j) u, ?_⟩
    convert hv using 1
    refine Prod.ext ?_ ?_ <;>
    · simp only [scale, side, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
      push_cast; ring

/-- One step of the counting: a square with side between two consecutive scales. -/
lemma cantor_box_step (hN0 : 0 < N) (hm : 0 < m)
    (hD : ∀ p ∈ D, 0 ≤ p.1 ∧ p.1 < N ∧ 0 ≤ p.2 ∧ p.2 < N)
    (hN : D.card = N) (hbox : ∀ a ρ, ((sq a ρ).filter fun p => p ∈ D).card ≤ 20 * ρ)
    (d j : ℕ) (a : ℤ × ℤ) (ρ : ℕ) (h1 : side N m d ≤ ρ) (h2 : ρ ≤ side N m (d + 1)) :
    ((sq a ρ).filter fun p => p ∈ cantor N D m (d + 1 + j)).card ≤ 240 * ρ * m := by
  set s := side N m d with hs
  set s' := side N m (d + 1) with hs'
  have hspos : 0 < s := by rw [hs]; unfold side; positivity
  have hs'pos : 0 < s' := by rw [hs']; unfold side; positivity
  have hsZ : (0 : ℤ) < s := by exact_mod_cast hspos
  have hs'Z : (0 : ℤ) < s' := by exact_mod_cast hs'pos
  have h1Z : (s : ℤ) ≤ ρ := by exact_mod_cast h1
  have h2Z : (ρ : ℤ) ≤ s' := by exact_mod_cast h2
  set σ := ρ / s + 2 with hσ
  -- lower left cell of the relevant part of the pattern
  let base : ℤ × ℤ → ℤ × ℤ := fun v => ((a.1 - s' * v.1) / s, (a.2 - s' * v.2) / s)
  let Vs : Finset (ℤ × ℤ) := sq (a.1 / s', a.2 / s') 2
  have hρdiv : (ρ : ℤ) < s * ((ρ / s : ℕ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ ρ hspos
  have hsub : ((sq a ρ).filter fun p => p ∈ cantor N D m (d + 1 + j)) ⊆
      Vs.biUnion fun v => ((sq (base v) σ).filter fun u => u ∈ D).biUnion fun u =>
        (cantor N D m d).image (· + scale s u + scale s' v) := by
    intro p hp
    obtain ⟨hpa, hp⟩ := Finset.mem_filter.1 hp
    rw [mem_sq] at hpa
    obtain ⟨v, hv⟩ := cantor_lattice (d + 1) j p hp
    have hvb := cantor_bounds hD _ _ hv
    obtain ⟨u, hu, h⟩ := mem_cantor_succ.1 hv
    have hub := cantor_bounds hD _ _ h
    rw [← hs'] at hvb h hub
    rw [← hs] at h hub
    simp only [scale, Prod.fst_sub, Prod.snd_sub] at hvb hub
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Vs, mem_sq, base]
    have cellV : ∀ x a v : ℤ, 0 ≤ x - s' * v → x - s' * v < s' → a ≤ x → x < a + ρ →
        a / s' ≤ v ∧ v < a / s' + (2 : ℕ) := by
      intro x a v e1 e2 e3 e4
      have f1 := Int.mul_ediv_add_emod a s'
      have f2 := Int.emod_nonneg a hs'Z.ne'
      have f3 := Int.emod_lt_of_pos a hs'Z
      constructor
      · have : (s' : ℤ) * (a / s') < s' * (v + 1) := by rw [mul_add]; omega
        have := lt_of_mul_lt_mul_left this hs'Z.le; omega
      · have : (s' : ℤ) * v < s' * (a / s' + 2) := by rw [mul_add]; omega
        have := lt_of_mul_lt_mul_left this hs'Z.le; push_cast; omega
    have cellU : ∀ x a u : ℤ, 0 ≤ x - s * u → x - s * u < s → a ≤ x → x < a + ρ →
        a / s ≤ u ∧ u < a / s + (σ : ℕ) := by
      intro x a u e1 e2 e3 e4
      have f1 := Int.mul_ediv_add_emod a s
      have f2 := Int.emod_nonneg a hsZ.ne'
      have f3 := Int.emod_lt_of_pos a hsZ
      constructor
      · have : (s : ℤ) * (a / s) < s * (u + 1) := by rw [mul_add]; omega
        have := lt_of_mul_lt_mul_left this hsZ.le; omega
      · have : (s : ℤ) * u < s * (a / s + σ) := by
          rw [hσ]; push_cast
          rw [mul_add] at hρdiv ⊢
          push_cast at hρdiv
          rw [mul_add]; omega
        exact lt_of_mul_lt_mul_left this hsZ.le
    have v1 := cellV p.1 a.1 v.1 (by omega) (by omega) (by omega) (by omega)
    have v2 := cellV p.2 a.2 v.2 (by omega) (by omega) (by omega) (by omega)
    have u1 := cellU (p.1 - s' * v.1) (a.1 - s' * v.1) u.1 (by omega) (by omega) (by omega)
      (by omega)
    have u2 := cellU (p.2 - s' * v.2) (a.2 - s' * v.2) u.2 (by omega) (by omega) (by omega)
      (by omega)
    refine ⟨v, ⟨v1.1, v1.2, v2.1, v2.2⟩, u, ⟨⟨u1.1, u1.2, u2.1, u2.2⟩, hu⟩, _, h, by simp⟩
  refine (Finset.card_le_card hsub).trans ?_
  have hc : (Vs.biUnion fun v => ((sq (base v) σ).filter fun u => u ∈ D).biUnion fun u =>
      (cantor N D m d).image (· + scale s u + scale s' v)).card ≤ Vs.card * (20 * σ * (s * m)) := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun v _ => ?_
    refine (Finset.card_biUnion_le_card_mul _ _ (s * m) fun u _ => ?_).trans
      (Nat.mul_le_mul_right _ (hbox _ _))
    exact Finset.card_image_le.trans (card_cantor hD hN d).le
  refine hc.trans ?_
  have hsσ : s * σ ≤ 3 * ρ := by
    have := Nat.mul_div_le ρ s
    rw [hσ, mul_add]; omega
  calc Vs.card * (20 * σ * (s * m)) = 80 * (s * σ) * m := by rw [card_sq]; ring
    _ ≤ 80 * (3 * ρ) * m := by gcongr
    _ = 240 * ρ * m := by ring

lemma cantor_box (hN0 : 0 < N) (hm : 0 < m)
    (hD : ∀ p ∈ D, 0 ≤ p.1 ∧ p.1 < N ∧ 0 ≤ p.2 ∧ p.2 < N)
    (hN : D.card = N) (hbox : ∀ a ρ, ((sq a ρ).filter fun p => p ∈ D).card ≤ 20 * ρ)
    (K : ℕ) (a : ℤ × ℤ) (ρ : ℕ) :
    ((sq a ρ).filter fun p => p ∈ cantor N D m K).card ≤ 240 * ρ * m := by
  rcases le_or_gt ρ m with h0 | h0
  · refine (Finset.card_filter_le _ _).trans ?_
    rw [card_sq]
    nlinarith [Nat.mul_le_mul_left ρ h0]
  rcases le_or_gt (side N m K) ρ with h1 | h1
  · have : ((sq a ρ).filter fun p => p ∈ cantor N D m K) ⊆ cantor N D m K := fun p hp =>
      (Finset.mem_filter.1 hp).2
    refine (Finset.card_le_card this).trans ?_
    rw [card_cantor hD hN]
    nlinarith [Nat.mul_le_mul_right m h1]
  -- find consecutive scales around `ρ`
  have key : ∃ d < K, side N m d ≤ ρ ∧ ρ ≤ side N m (d + 1) := by
    by_contra hne
    push Not at hne
    have : ∀ d ≤ K, side N m d ≤ ρ := by
      intro d
      induction d with
      | zero => intro _; simp only [side, pow_zero, one_mul]; exact h0.le
      | succ d ih => intro hd; exact (hne d (by omega) (ih (by omega))).le
    exact absurd (this K le_rfl) (by omega)
  obtain ⟨d, hd, e1, e2⟩ := key
  obtain ⟨j, rfl⟩ : ∃ j, K = d + 1 + j := ⟨K - (d + 1), by omega⟩
  exact cantor_box_step hN0 hm hD hN hbox d j a ρ e1 e2

/-- The number of values of a `c`-Lipschitz function on stage `d`, relative to the side. -/
lemma cantor_image (hN0 : 0 < N) (hm : 0 < m) (hN : D.card = N) {k : ℕ} (hk : 0 < k)
    {c : ℕ} (hc : 0 < c)
    (hmult : ∀ (b : ℤ) (g : ℤ × ℤ → ℤ), Slow b g →
      ∃ (y : ℤ) (S : Finset (ℤ × ℤ)), S ⊆ D ∧ S.card = k ∧ ∀ p ∈ S, |g p - y| ≤ b)
    (hD : ∀ p ∈ D, 0 ≤ p.1 ∧ p.1 < N ∧ 0 ≤ p.2 ∧ p.2 < N) (d : ℕ) :
    ∀ g, GridLip c g → (((cantor N D m d).image g).card : ℝ) ≤
      (5 * c / k + 3 * c * (1 - k / N) ^ d) * side N m d := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  induction d with
  | zero =>
    intro g hg
    have hsub : (cantor N D m 0).image g ⊆
        Finset.Icc (g (0, 0) - c * m) (g (0, 0) + c * m) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      have hp := mem_sq.1 hp
      simp only [zero_add] at hp
      have := abs_le.1 (hg p (0, 0) m (abs_le.2 ⟨by simp only; omega, by simp only; omega⟩)
        (abs_le.2 ⟨by simp only; omega, by simp only; omega⟩))
      rw [Finset.mem_Icc]; omega
    have h1 := Finset.card_le_card hsub
    rw [Int.card_Icc] at h1
    have h2 : (((cantor N D m 0).image g).card : ℤ) ≤ 2 * (c * m) + 1 := by
      have : (0 : ℤ) ≤ c * m := by positivity
      omega
    have h3 : (((cantor N D m 0).image g).card : ℝ) ≤ 2 * (c * m) + 1 := by exact_mod_cast h2
    have h4 : (1 : ℝ) ≤ c * m := one_le_mul_of_one_le_of_one_le hc' hm'
    have h5 : (0 : ℝ) ≤ 5 * c / k * m := by positivity
    simp only [side, pow_zero, one_mul, mul_one]
    nlinarith
  | succ d ih =>
    intro g hg
    set s := side N m d with hs
    have hspos : 0 < s := by rw [hs]; unfold side; positivity
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hspos
    set V : ℝ := 5 * c / k + 3 * c * (1 - k / N) ^ d with hV
    obtain ⟨y, S, hSD, hSc, hS⟩ := hmult (c * s) (fun u => g (scale s u)) (by
      intro u v huv
      refine hg _ _ _ ?_ ?_
      · simp only [scale]
        rw [← mul_sub, abs_mul, Nat.abs_cast]
        nlinarith [huv.1, (Nat.cast_nonneg s : (0 : ℤ) ≤ s)]
      · simp only [scale]
        rw [← mul_sub, abs_mul, Nat.abs_cast]
        nlinarith [huv.2, (Nat.cast_nonneg s : (0 : ℤ) ≤ s)])
    have hkN : k ≤ N := by rw [← hN, ← hSc]; exact Finset.card_le_card hSD
    -- the images of the cells in `S` overlap
    have hsub : (cantor N D m (d + 1)).image g ⊆
        Finset.Icc (y - 2 * (c * s)) (y + 2 * (c * s)) ∪
          (D \ S).biUnion fun u => (cantor N D m d).image fun p => g (p + scale s u) := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨u, hu, h⟩ := mem_cantor_succ.1 hp
      rw [← hs] at h
      rw [Finset.mem_union]
      by_cases huS : u ∈ S
      · left
        have hb := cantor_bounds hD _ _ h
        rw [← hs] at hb
        simp only [Prod.fst_sub, Prod.snd_sub] at hb
        have h1 := abs_le.1 (hg p (scale s u) s (abs_le.2 ⟨by omega, by omega⟩)
          (abs_le.2 ⟨by omega, by omega⟩))
        have h2 := abs_le.1 (hS u huS)
        rw [Finset.mem_Icc]; omega
      · right
        rw [Finset.mem_biUnion]
        exact ⟨u, Finset.mem_sdiff.2 ⟨hu, huS⟩, Finset.mem_image.2 ⟨_, h, by simp⟩⟩
    have h1 : (((cantor N D m (d + 1)).image g).card : ℝ) ≤
        (Finset.Icc (y - 2 * (c * s)) (y + 2 * (c * s))).card +
          ∑ u ∈ D \ S, (((cantor N D m d).image fun p => g (p + scale s u)).card : ℝ) := by
      have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _))
      exact_mod_cast this
    have h2 : ((Finset.Icc (y - 2 * (c * s)) (y + 2 * (c * s))).card : ℝ) ≤ 5 * c * s := by
      have h0 : (1 : ℤ) ≤ c * s := by
        have : 1 ≤ c * s := Nat.mul_pos hc hspos
        exact_mod_cast this
      have : ((Finset.Icc (y - 2 * (c * s : ℤ)) (y + 2 * (c * s))).card : ℤ) ≤ 5 * (c * s) := by
        rw [Int.card_Icc]; omega
      have : ((Finset.Icc (y - 2 * (c * s : ℤ)) (y + 2 * (c * s))).card : ℝ) ≤ 5 * (c * s) := by
        exact_mod_cast this
      linarith
    have h3 : ∑ u ∈ D \ S, (((cantor N D m d).image fun p => g (p + scale s u)).card : ℝ) ≤
        ((N : ℝ) - k) * (V * s) := by
      refine (Finset.sum_le_card_nsmul _ _ (V * s) fun u _ => ?_).trans ?_
      · refine ih _ fun p q r h1 h2 => hg _ _ r ?_ ?_
        · simpa using h1
        · simpa using h2
      · rw [nsmul_eq_mul, Finset.card_sdiff_of_subset hSD, hN, hSc, Nat.cast_sub hkN]
    have h4 : (5 * c / k + 3 * c * (1 - k / N) ^ (d + 1)) * ((side N m (d + 1) : ℕ) : ℝ) =
        5 * c * s + ((N : ℝ) - k) * (V * s) := by
      rw [side_succ, ← hs, hV, pow_succ]
      push_cast
      generalize ((1 : ℝ) - k / N) ^ d = X
      field_simp
      ring
    rw [h4]
    linarith

end

/-- **Finite substitute for the theorem of Vituškin, Ivanov and Mel'nikov.**  The number `L` depends
only on `c` and `κ`, and the constant `240` depends on nothing. -/
theorem exists_small_image (c : ℕ) (hc : 0 < c) (κ : ℝ) (hκ : 0 < κ) :
    ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, 0 < m → ∃ E : Finset (ℤ × ℤ),
      (∀ p ∈ E, 0 ≤ p.1 ∧ p.1 < (L * m : ℕ) ∧ 0 ≤ p.2 ∧ p.2 < (L * m : ℕ)) ∧
      E.card = L * m * m ∧
      (∀ a ρ, ((sq a ρ).filter fun p => p ∈ E).card ≤ 240 * ρ * m) ∧
      ∀ g, GridLip c g → ((E.image g).card : ℝ) ≤ κ * (L * m : ℕ) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  obtain ⟨k, hk⟩ := exists_nat_gt (10 * c / κ)
  have hkR : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hkR
  obtain ⟨N, D, hN0, hN, hD, hbox, hmult⟩ := exists_pattern k
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hkN : k ≤ N := by
    obtain ⟨_, S, hS, hSc, _⟩ := hmult 0 (fun _ => 0) (by intro p q _; simp)
    rw [← hN, ← hSc]; exact Finset.card_le_card hS
  have hx0 : (0 : ℝ) ≤ 1 - k / N := by
    rw [sub_nonneg, div_le_one hNR]; exact_mod_cast hkN
  have hx1 : (1 : ℝ) - k / N < 1 := by
    have : (0 : ℝ) < k / N := by positivity
    linarith
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < κ / (6 * c) by positivity) hx1
  refine ⟨N ^ K, by positivity, fun m hm => ⟨cantor N D m K, cantor_bounds hD K,
    card_cantor hD hN K, cantor_box hN0 hm hD hN hbox K, fun g hg => ?_⟩⟩
  refine (cantor_image hN0 hm hN hk0 hc hmult hD K g hg).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 : (5 : ℝ) * c / k ≤ κ / 2 := by
    rw [div_lt_iff₀ hκ] at hk
    rw [div_le_iff₀ hkR]; linarith
  have h2 : (3 : ℝ) * c * (1 - k / N) ^ K ≤ κ / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hK
    linarith
  linarith

end PlanarFanBlowups
