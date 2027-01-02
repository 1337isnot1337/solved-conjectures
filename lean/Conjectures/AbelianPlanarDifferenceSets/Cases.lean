import Conjectures.AbelianPlanarDifferenceSets.Solutions

/-!
# The three cases for an order with noncyclic Sylow 3-subgroup

Symmetric form of the axis data, the determination of the orientations, and the case division
according to the number of axes that are cyclic at three.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

/-- Three planar orders `a, b, c` with `v n = g fa fb fc` and `v a = g fa`, and so on. -/
structure AxisData (n g a b c fa fb fc : ℕ) : Prop where
  hg : g = 1 ∨ g = 3
  hmod : (g = 1 ∧ n % 3 ≠ 1) ∨ (g = 3 ∧ n % 3 = 1)
  ha : v a = g * fa
  hb : v b = g * fb
  hc : v c = g * fc
  hn : v n = g * (fa * fb * fc)
  hab : fa.Coprime fb
  hac : fa.Coprime fc
  hbc : fb.Coprime fc
  fa1 : 1 < fa
  fb1 : 1 < fb
  fc1 : 1 < fc
  a2 : 2 ≤ a
  b2 : 2 ≤ b
  c2 : 2 ≤ c
  an : a ^ 2 ≤ n
  bn : b ^ 2 ≤ n
  cn : c ^ 2 ≤ n
  am : a % 3 = n % 3
  bm : b % 3 = n % 3
  cm : c % 3 = n % 3

namespace AxisData
variable {n g a b c fa fb fc : ℕ}

theorem swap (h : AxisData n g a b c fa fb fc) : AxisData n g b a c fb fa fc :=
  ⟨h.hg, h.hmod, h.hb, h.ha, h.hc, by rw [h.hn]; ring, h.hab.symm, h.hbc, h.hac, h.fb1, h.fa1,
    h.fc1, h.b2, h.a2, h.c2, h.bn, h.an, h.cn, h.bm, h.am, h.cm⟩

theorem rot (h : AxisData n g a b c fa fb fc) : AxisData n g b c a fb fc fa :=
  ⟨h.hg, h.hmod, h.hb, h.hc, h.ha, by rw [h.hn]; ring, h.hbc, h.hab.symm, h.hac.symm, h.fb1, h.fc1,
    h.fa1, h.b2, h.c2, h.a2, h.bn, h.cn, h.an, h.bm, h.cm, h.am⟩

theorem ne (h : AxisData n g a b c fa fb fc) : a ≠ b := by
  rintro rfl
  have hg0 : 0 < g := by rcases h.hg with h | h <;> omega
  have h1 : fa = fb := Nat.eq_of_mul_eq_mul_left hg0 (h.ha.symm.trans h.hb)
  have h2 := h.hab
  rw [h1, Nat.coprime_self] at h2
  have := h.fb1
  omega

/-- The factors are one modulo three. -/
theorem fa_mod (h : AxisData n g a b c fa fb fc) : fa % 3 = 1 := by
  have h1 := h.ha
  have h2 := h.am
  rcases h.hmod with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
  · rw [one_mul] at h1
    rw [← h1]
    have h4 : a % 3 = 0 ∨ a % 3 = 2 := by omega
    have h5 : (v a) % 3 = (v (a % 3)) % 3 := by
      unfold v; simp [Nat.pow_mod, Nat.add_mod]
    rw [h5]
    rcases h4 with h4 | h4 <;> rw [h4] <;> rfl
  · obtain ⟨x, rfl⟩ : ∃ x, a = 3 * x + 1 := ⟨a / 3, by omega⟩
    have h6 : 3 * fa = 3 * (3 * (x ^ 2 + x) + 1) := by rw [← h1]; unfold v; ring
    have h7 := Nat.eq_of_mul_eq_mul_left (by norm_num) h6
    omega

theorem prod_le (h : AxisData n g a b c fa fb fc) : a * b * c ≤ 6 * n := by
  have hn1 : 1 ≤ n := by have := h.an; have := h.a2; nlinarith
  have h1 : v a * v b * v c = g ^ 2 * v n := by rw [h.ha, h.hb, h.hc, h.hn]; ring
  have h2 : ∀ x : ℕ, x ^ 2 ≤ v x := fun x => by unfold v; omega
  have h3 : v n ≤ 3 * n ^ 2 := by unfold v; nlinarith
  have h4 : g ^ 2 ≤ 9 := by rcases h.hg with h | h <;> rw [h] <;> norm_num
  have h5 : (a * b * c) ^ 2 ≤ (6 * n) ^ 2 := by
    calc (a * b * c) ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by ring
      _ ≤ v a * v b * v c := Nat.mul_le_mul (Nat.mul_le_mul (h2 a) (h2 b)) (h2 c)
      _ = g ^ 2 * v n := h1
      _ ≤ 9 * (3 * n ^ 2) := Nat.mul_le_mul h4 h3
      _ ≤ (6 * n) ^ 2 := by nlinarith
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h5

end AxisData

/-- The orientation formulas: `a b = c (a + b + 1) + 1 - g` and
`g n = v(c) (a + b + 1) - g (c + 1)`. -/
def Oriented (n g a b c : ℕ) : Prop :=
  (a : ℤ) * b = c * (a + b + 1) + 1 - g ∧
    (g : ℤ) * n = (v c : ℕ) * (a + b + 1) - g * (c + 1)

theorem mixed_or_false {n g a b c fa fb fc : ℕ} (h : AxisData n g a b c fa fb fc)
    (s : Bool) {u : Eis} (hu : Eis.nrm u = 1)
    (he : Eis.fac a false * Eis.fac b false * Eis.fac c true = (g : ℤ) * u * Eis.fac n s) :
    s = false ∧ Oriented n g a b c := by
  apply mixed_sign h.hg h.a2 h.b2 h.c2 h.ne h.rot.rot.ne.symm h.rot.ne _ s hu he
  have := h.am
  have := h.bm
  have := h.cm
  rcases h.hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨h1, by omega, by omega, by omega⟩
  · right; exact ⟨h1, by omega, by omega, by omega⟩

/-- If all three axes satisfy the orientation dichotomy, exactly one of them has the opposite
orientation and the two formulas hold. -/
theorem AxisData.oriented {n g a b c fa fb fc : ℕ} (h : AxisData n g a b c fa fb fc)
    (oa : Orient n a) (ob : Orient n b) (oc : Orient n c) :
    Oriented n g a b c ∨ Oriented n g a c b ∨ Oriented n g b c a := by
  obtain ⟨i, da⟩ := Eis.exists_fac_dvd oa
  obtain ⟨j, db⟩ := Eis.exists_fac_dvd ob
  obtain ⟨k, dc⟩ := Eis.exists_fac_dvd oc
  obtain ⟨u, hu, he⟩ := Eis.three_factor h.hg h.ha h.hb h.hc h.hn h.hab h.hac h.hbc da db dc
  have hg3 : g ≤ 3 := by rcases h.hg with h | h <;> omega
  have hconj := congrArg Eis.conj he
  simp only [Eis.conj_mul, Eis.conj_intCast, Eis.conj_fac] at hconj
  have hu' : Eis.nrm (Eis.conj u) = 1 := by rw [Eis.nrm_conj, hu]
  have hacb : AxisData n g a c b fa fc fb := h.swap.rot
  have hbca : AxisData n g b c a fb fc fa := h.rot
  cases i <;> cases j <;> cases k
  · exact (same_sign_false hg3 h.a2 h.b2 h.c2 h.ne h.rot.rot.ne.symm h.rot.ne _ hu he).elim
  · exact Or.inl (mixed_or_false h _ hu he).2
  · exact Or.inr (Or.inl (mixed_or_false hacb _ hu (by rw [← he]; ring)).2)
  · have := (mixed_or_false hbca true hu' (by rw [← Bool.not_false, ← hconj]; simp; ring)).1
    exact absurd this (by simp)
  · exact Or.inr (Or.inr (mixed_or_false hbca _ hu (by rw [← he]; ring)).2)
  · have := (mixed_or_false hacb true hu' (by rw [← Bool.not_false, ← hconj]; simp; ring)).1
    exact absurd this (by simp)
  · have := (mixed_or_false h true hu' (by rw [← Bool.not_false, ← hconj]; simp)).1
    exact absurd this (by simp)
  · exact (same_sign_false hg3 h.a2 h.b2 h.c2 h.ne h.rot.rot.ne.symm h.rot.ne true hu'
      (by rw [← Bool.not_false, ← hconj]; simp)).elim

theorem axisData_of_mem {n : ℕ} (hn : n ∈ ordersNoncyclicThree) :
    ∃ g a b c fa fb fc : ℕ, g = Nat.gcd 3 (v n) ∧ AxisData n g a b c fa fb fc ∧
      (a ∈ ordersNoncyclicThree ∨ Orient n a) ∧ (b ∈ ordersNoncyclicThree ∨ Orient n b) ∧
      (c ∈ ordersNoncyclicThree ∨ Orient n c) := by
  obtain ⟨f, m, h1, h2, h3, h4, h5, h6⟩ := numeric_axes hn
  refine ⟨_, m 0, m 1, m 2, f 0, f 1, f 2, rfl, ⟨gcd_three n, ?_, h1 0, h1 1, h1 2, h2,
    h3 0 1 (by decide), h3 0 2 (by decide), h3 1 2 (by decide), h4 0, h4 1, h4 2, (h5 0).1,
    (h5 1).1, (h5 2).1, (h5 0).2.1, (h5 1).2.1, (h5 2).2.1, (h5 0).2.2, (h5 1).2.2, (h5 2).2.2⟩,
    h6 0, h6 1, h6 2⟩
  by_cases h3 : 3 ∣ v n
  · exact Or.inr ⟨Nat.gcd_eq_left h3, three_dvd_v.1 h3⟩
  · exact Or.inl ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3,
      fun h => h3 (three_dvd_v.2 h)⟩

/-- The case division by the number of axes which are not cyclic at three. -/
theorem three_cases {n : ℕ} (hn : n ∈ ordersNoncyclicThree) :
    (∃ g a b c fa fb fc, AxisData n g a b c fa fb fc ∧ Oriented n g a b c) ∨
    (∃ g t b c ft fb fc, AxisData n g t b c ft fb fc ∧ t ∈ ordersNoncyclicThree ∧
      Orient n b ∧ Orient n c) ∨
    (∃ g p q w fp fq fw, AxisData n g p q w fp fq fw ∧ p ∈ ordersNoncyclicThree ∧
      q ∈ ordersNoncyclicThree) := by
  obtain ⟨g, a, b, c, fa, fb, fc, -, h, ha, hb, hc⟩ := axisData_of_mem hn
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inr (Or.inr ⟨_, _, _, _, _, _, _, h, ha, hb⟩)
  · rcases hc with hc | hc
    · exact Or.inr (Or.inr ⟨_, _, _, _, _, _, _, h.rot.rot, hc, ha⟩)
    · exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _, h, ha, hb, hc⟩)
  · rcases hc with hc | hc
    · exact Or.inr (Or.inr ⟨_, _, _, _, _, _, _, h.rot, hb, hc⟩)
    · exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _, h.rot, hb, hc, ha⟩)
  · rcases hc with hc | hc
    · exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _, h.rot.rot, hc, ha, hb⟩)
    · left
      rcases h.oriented ha hb hc with h1 | h1 | h1
      · exact ⟨_, _, _, _, _, _, _, h, h1⟩
      · exact ⟨_, _, _, _, _, _, _, h.swap.rot, h1⟩
      · exact ⟨_, _, _, _, _, _, _, h.rot, h1⟩

end AbelianPlanarDifferenceSets
