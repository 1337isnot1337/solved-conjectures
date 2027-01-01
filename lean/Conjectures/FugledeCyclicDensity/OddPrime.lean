import Conjectures.FugledeCyclicDensity.OddStep

/-!
# The odd-prime reduction

Uyar, Proposition 7 under his condition (5): for an odd prime `p`, a size `p ^ v * s` in order
`p ^ n * h` with `p` prime to `h * s` and `h < p * s`, the spectrum determines a spectrum of
size `s` in `ZMod h`, and a common complement there lifts. The splitting positions are deleted
one at a time. Once `p` does not divide the size, the partial sums over the children vanish at
rows first differing at the matching position, so the labels alone form an orthogonal pair.
-/

set_option linter.unusedSectionVars false

namespace FugledeCyclicDensity

open Finset

variable {p n h : ℕ} [hp : Fact p.Prime] [NeZero h] {A B : Finset (G p n h)} {v s : ℕ}

/-- `A` and `B` have the same size and the rows indexed by `A` are orthogonal on `B`, in the
cyclic group of order `N`. -/
def PairZ (N : ℕ) [NeZero N] (A B : Finset (ZMod N)) : Prop :=
  A.card = B.card ∧ ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
    ∑ b ∈ B, (ZMod.stdAddChar ((a - a') * b) : ℂ) = 0

/-- `A` and `T` tile the finite group `Γ`, by disjointness of translates and the size. -/
def Tl {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] (A T : Finset Γ) : Prop :=
  (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ t ∈ T, ∀ t' ∈ T, a + t ≠ a' + t') ∧
    A.card * T.card = Fintype.card Γ

lemma isIntegral_hat (B : Finset (G p n h)) (g : G p n h) : IsIntegral ℤ (hat B g) :=
  isIntegral_sum_E B g

/-- The quadratic relation between the partial sums of rows in different blocks. -/
lemma off_block (hph : p.Coprime h) (H : Pair A B) {r : ℕ} (hr : r < n) {β : ℕ}
    (hβ : β < p ^ r) {a a'' : G p n h} (ha : a ∈ A) (ha'' : a'' ∈ A)
    (h1 : pre p (n - 1 - r) a.1.val = pre p (n - 1 - r) a''.1.val ∧
      dig p (n - 1 - r) a.1.val ≠ dig p (n - 1 - r) a''.1.val) :
    ∃ R : Finset (G p n h), (∀ b ∈ R, b ∈ A ∧
        (pre p (n - 1 - r) a.1.val = pre p (n - 1 - r) b.1.val ∧
          dig p (n - 1 - r) a.1.val ≠ dig p (n - 1 - r) b.1.val) ∧
        (pre p (n - 1 - r) b.1.val = pre p (n - 1 - r) a''.1.val ∧
          dig p (n - 1 - r) b.1.val ≠ dig p (n - 1 - r) a''.1.val)) ∧
      (p : ℂ) * ∑ b ∈ R, hat (child B r β 0) (0, a.2 - b.2) *
          hat (child B r β 0) (0, b.2 - a''.2) =
        (p - 2) * (B.card * hat (child B r β 0) (0, a.2 - a''.2)) := by
  classical
  have hsucc : n - 1 - r + 1 = n - r := by omega
  have hnr : n - (n - r) = r := Nat.sub_sub_self hr.le
  have hnr' : n - (n - 1 - r) = r + 1 := by omega
  set R0 := cls A (n - 1 - r) (pre p (n - 1 - r) a.1.val) with hR0
  set R1 := cls A (n - r) (pre p (n - r) a.1.val) with hR1
  set R2 := cls A (n - r) (pre p (n - r) a''.1.val) with hR2
  have h12 : Disjoint R1 R2 := by
    rw [disjoint_left]
    intro b hb hb'
    have h2 := (mem_cls.1 hb).2.symm.trans (mem_cls.1 hb').2
    rw [← hsucc] at h2
    exact h1.2 ((pre_succ_iff _ _ _).1 h2).2
  have hsub : R1 ∪ R2 ⊆ R0 := by
    intro b hb
    rcases mem_union.1 hb with hb | hb
    · obtain ⟨b1, b2⟩ := mem_cls.1 hb
      exact mem_cls.2 ⟨b1, pre_eq_of_le (by omega) b2⟩
    · obtain ⟨b1, b2⟩ := mem_cls.1 hb
      exact mem_cls.2 ⟨b1, (pre_eq_of_le (by omega) b2).trans h1.1.symm⟩
  have hp0 := hp.out.pos
  have hcC := child_eq_cls B r hβ hp0
  have hCsub : cls B (n - (n - 1 - r)) (β + p ^ r * 0) ⊆ cls B (n - (n - r)) β := by
    rw [hnr, hnr', ← hcC]; exact child_subset B r β 0
  -- the two mixed Gram identities
  have mixed : ∀ x y : G p n h, x ∈ A → pre p (n - 1 - r) x.1.val = pre p (n - 1 - r) y.1.val →
      ∑ b ∈ cls A (n - r) (pre p (n - r) x.1.val), hat (cls B r β) (0, x.2 - b.2) *
        hat (child B r β 0) (0, b.2 - y.2) =
      B.card * hat (child B r β 0) (0, x.2 - y.2) := by
    intro x y hx hxy
    have := gram_strip hph H (Nat.sub_le n r) (show n - 1 - r ≤ n - r by omega)
      (pre p (n - r) x.1.val) hCsub (a := x) (a'' := y) (mem_cls.2 ⟨hx, rfl⟩) hxy
    rwa [hnr, hnr', ← hcC] at this
  have diffR : ∀ {x y : G p n h}, pre p (n - 1 - r) x.1.val = pre p (n - 1 - r) y.1.val →
      pre p (n - r) x.1.val ≠ pre p (n - r) y.1.val →
      dig p (n - 1 - r) x.1.val ≠ dig p (n - 1 - r) y.1.val := by
    intro x y hx hxy h2
    apply hxy
    rw [← hsucc]; exact (pre_succ_iff _ _ _).2 ⟨hx, h2⟩
  have hne : pre p (n - r) a.1.val ≠ pre p (n - r) a''.1.val := by
    rw [← hsucc]
    exact fun h2 => h1.2 ((pre_succ_iff _ _ _).1 h2).2
  have constt : ∀ {x y : G p n h}, x ∈ A → y ∈ A →
      pre p (n - 1 - r) x.1.val = pre p (n - 1 - r) y.1.val →
      pre p (n - r) x.1.val ≠ pre p (n - r) y.1.val → ∀ t < p,
      hat (child B r β t) (0, x.2 - y.2) = hat (child B r β 0) (0, x.2 - y.2) :=
    fun hx hy h2 h3 t ht => child_const hph H hr hx hy ⟨h2, diffR h2 h3⟩ β ht hp0
  let Ψ : G p n h → ℂ := fun b => ∑ t ∈ range p,
    hat (child B r β t) (0, a.2 - b.2) * hat (child B r β t) (0, b.2 - a''.2)
  have e0 : ∑ b ∈ R0, Ψ b = p * (B.card * hat (child B r β 0) (0, a.2 - a''.2)) := by
    rw [sum_comm, sum_congr rfl (g := fun _ =>
      (B.card : ℂ) * hat (child B r β 0) (0, a.2 - a''.2))]
    · simp
    · intro t ht
      have := gram_strip hph H (show n - 1 - r ≤ n by omega) le_rfl
        (pre p (n - 1 - r) a.1.val) (β := β + p ^ r * t) (β' := β + p ^ r * t) Subset.rfl
        (a := a) (a'' := a'') (mem_cls.2 ⟨ha, rfl⟩) h1.1
      rw [hnr', ← child_eq_cls B r hβ (mem_range.1 ht),
        constt ha ha'' h1.1 hne t (mem_range.1 ht)] at this
      exact this
  have e1 : ∑ b ∈ R1, Ψ b = B.card * hat (child B r β 0) (0, a.2 - a''.2) := by
    rw [← mixed a a'' ha h1.1]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨hbA, hbp⟩ := mem_cls.1 hb
    rw [← sum_child, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [constt hbA ha'' ((pre_eq_of_le (by omega) hbp).trans h1.1) (by rw [hbp]; exact hne) t
      (mem_range.1 ht)]
  have e2 : ∑ b ∈ R2, Ψ b = B.card * hat (child B r β 0) (0, a.2 - a''.2) := by
    have h2 := congrArg star (mixed a'' a ha'' h1.1.symm)
    rw [star_mul', star_natCast, ← hat_neg, neg_sub, star_sum] at h2
    rw [← h2]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨hbA, hbp⟩ := mem_cls.1 hb
    rw [star_mul', ← hat_neg, ← hat_neg, neg_sub, neg_sub, ← sum_child, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [constt ha hbA (h1.1.trans (pre_eq_of_le (by omega) hbp).symm) (by rw [hbp]; exact hne) t
      (mem_range.1 ht), mul_comm]
  have hmem : ∀ b ∈ R0 \ (R1 ∪ R2), b ∈ A ∧
      (pre p (n - 1 - r) a.1.val = pre p (n - 1 - r) b.1.val ∧
        pre p (n - r) a.1.val ≠ pre p (n - r) b.1.val) ∧
      (pre p (n - 1 - r) b.1.val = pre p (n - 1 - r) a''.1.val ∧
        pre p (n - r) b.1.val ≠ pre p (n - r) a''.1.val) := by
    intro b hb
    obtain ⟨hb0, hb12⟩ := mem_sdiff.1 hb
    obtain ⟨hbA, hbp⟩ := mem_cls.1 hb0
    rw [mem_union, not_or] at hb12
    exact ⟨hbA, ⟨hbp.symm, fun h => hb12.1 (mem_cls.2 ⟨hbA, h.symm⟩)⟩,
      hbp.trans h1.1, fun h => hb12.2 (mem_cls.2 ⟨hbA, h⟩)⟩
  refine ⟨R0 \ (R1 ∪ R2), fun b hb => ?_, ?_⟩
  · obtain ⟨g1, g2, g3⟩ := hmem b hb
    exact ⟨g1, ⟨g2.1, diffR g2.1 g2.2⟩, ⟨g3.1, diffR g3.1 g3.2⟩⟩
  · have e3 : ∑ b ∈ R0 \ (R1 ∪ R2), Ψ b = p * ∑ b ∈ R0 \ (R1 ∪ R2),
        hat (child B r β 0) (0, a.2 - b.2) * hat (child B r β 0) (0, b.2 - a''.2) := by
      rw [mul_sum]
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨g1, g2, g3⟩ := hmem b hb
      change ∑ t ∈ range p, _ = _
      rw [sum_congr rfl fun t ht => by
        rw [constt ha g1 g2.1 g2.2 t (mem_range.1 ht),
          constt g1 ha'' g3.1 g3.2 t (mem_range.1 ht)]]
      simp
    have e4 := sum_sdiff hsub (f := Ψ)
    rw [sum_union h12, e1, e2, e0, e3] at e4
    linear_combination e4

/-- At an odd prime that does not divide the size, the partial sums over the children vanish
for rows first differing at the matching position. -/
lemma child_zero (hph : p.Coprime h) (H : Pair A B) (hp3 : 3 ≤ p) (hB : ¬ p ∣ B.card) {r : ℕ}
    (hr : r < n) {a a' : G p n h} (ha : a ∈ A) (ha' : a' ∈ A)
    (h1 : pre p (n - 1 - r) a.1.val = pre p (n - 1 - r) a'.1.val ∧
      dig p (n - 1 - r) a.1.val ≠ dig p (n - 1 - r) a'.1.val) (β : ℕ) {t : ℕ} (ht : t < p) :
    hat (child B r β t) (0, a.2 - a'.2) = 0 := by
  by_cases hβ : β < p ^ r
  swap
  · have : child B r β t = ∅ := by
      refine filter_eq_empty_iff.2 fun b _ h2 => hβ ?_
      rw [← h2.1]; exact pre_lt _ _
    rw [this]; simp [hat]
  rw [child_const hph H hr ha ha' h1 β ht hp.out.pos]
  have hcop : p.Coprime ((p - 2) * B.card) := by
    refine Nat.Coprime.mul_right ?_ (hp.out.coprime_iff_not_dvd.2 hB)
    refine hp.out.coprime_iff_not_dvd.2 fun h2 => ?_
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have main : ∀ l : ℕ, ∀ a ∈ A, ∀ a' ∈ A,
      (pre p (n - 1 - r) a.1.val = pre p (n - 1 - r) a'.1.val ∧
        dig p (n - 1 - r) a.1.val ≠ dig p (n - 1 - r) a'.1.val) →
      ∃ w : ℂ, IsIntegral ℤ w ∧ hat (child B r β 0) (0, a.2 - a'.2) = (p : ℂ) ^ l * w := by
    intro l
    induction l with
    | zero => exact fun a _ a' _ _ => ⟨_, isIntegral_hat _ _, by rw [pow_zero, one_mul]⟩
    | succ l ih =>
      intro a ha a' ha' h1
      obtain ⟨w, hw, h2⟩ := ih a ha a' ha' h1
      obtain ⟨R, hR, h3⟩ := off_block hph H hr hβ ha ha' h1
      have h4 : ∃ u : ℂ, IsIntegral ℤ u ∧ ∑ b ∈ R, hat (child B r β 0) (0, a.2 - b.2) *
          hat (child B r β 0) (0, b.2 - a'.2) = (p : ℂ) ^ l * u := by
        have h5 : ∀ b ∈ R, ∃ u : ℂ, IsIntegral ℤ u ∧ hat (child B r β 0) (0, a.2 - b.2) *
            hat (child B r β 0) (0, b.2 - a'.2) = (p : ℂ) ^ l * u := by
          intro b hb
          obtain ⟨g1, g2, -⟩ := hR b hb
          obtain ⟨u, hu, h6⟩ := ih a ha b g1 g2
          exact ⟨u * hat (child B r β 0) (0, b.2 - a'.2), hu.mul (isIntegral_hat _ _),
            by rw [h6, mul_assoc]⟩
        choose! f hf1 hf2 using h5
        exact ⟨∑ b ∈ R, f b, IsIntegral.sum _ hf1, by rw [mul_sum]; exact sum_congr rfl hf2⟩
      obtain ⟨u, hu, h5⟩ := h4
      have h6 : Dv p (((p - 2) * B.card : ℕ) * w) := by
        refine ⟨u, hu, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero l hp0)
        rw [h5, h2] at h3
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat]
        linear_combination -h3
      obtain ⟨w', hw', h7⟩ := Dv.cancel hcop hw h6
      exact ⟨w', hw', by rw [h2, h7, pow_succ]; ring⟩
  exact eq_zero_of_dvd_pow fun l => main l a ha a' ha' h1

/-- An odd prime that does not divide the size can be removed from the order. -/
lemma project_zero (hph : p.Coprime h) (H : Pair A B) (hp3 : 3 ≤ p) (hB : ¬ p ∣ B.card)
    {a a' : G p n h} (ha : a ∈ A) (ha' : a' ∈ A) (hne : a ≠ a') :
    hat B (0, a.2 - a'.2) = 0 := by
  by_cases h1 : a.1 = a'.1
  · have := H.2 a ha a' ha' hne
    rwa [show a - a' = (0, a.2 - a'.2) from Prod.ext (by simp [h1]) rfl] at this
  · obtain ⟨i, hi, h2⟩ := exists_first (p := p) (m := n) (w := a.1.val) (w' := a'.1.val)
      (by rw [pre_val, pre_val]; exact fun h => h1 (ZMod.val_injective _ h))
    obtain ⟨r, hr, rfl⟩ : ∃ r < n, i = n - 1 - r := ⟨n - 1 - i, by omega, by omega⟩
    rw [hat, sum_prefix B r]
    exact sum_eq_zero fun β _ => sum_eq_zero fun t ht =>
      child_zero hph H hp3 hB hr ha ha' h2 β (mem_range.1 ht)

lemma project_ne (hph : p.Coprime h) (H : Pair A B) (hp3 : 3 ≤ p) (hB : ¬ p ∣ B.card)
    {a a' : G p n h} (ha : a ∈ A) (ha' : a' ∈ A) (hne : a ≠ a') : a.2 ≠ a'.2 := by
  intro h1
  have h2 := project_zero hph H hp3 hB ha ha' hne
  rw [h1, sub_self] at h2
  have h3 : hat B (0, 0) = B.card := hat_zero B
  rw [h3, Nat.cast_eq_zero] at h2
  exact hB (h2 ▸ dvd_zero _)

/-- The label projections of a pair whose size is prime to the odd prime `p` form a pair. -/
lemma project_pair (hph : p.Coprime h) (H : Pair A B) (hp3 : 3 ≤ p) (hB : ¬ p ∣ B.card) :
    PairZ h (A.image Prod.snd) (B.image Prod.snd) := by
  classical
  have iA : Set.InjOn (Prod.snd : G p n h → ZMod h) A := fun a ha a' ha' h1 => by
    by_contra hne; exact project_ne hph H hp3 hB ha ha' hne h1
  have iB : Set.InjOn (Prod.snd : G p n h → ZMod h) B := fun a ha a' ha' h1 => by
    by_contra hne; exact project_ne hph H.symm hp3 (by rwa [H.1]) ha ha' hne h1
  refine ⟨by rw [card_image_of_injOn iA, card_image_of_injOn iB, H.1], ?_⟩
  intro x hx x' hx' hne
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
  obtain ⟨a', ha', rfl⟩ := mem_image.1 hx'
  rw [sum_image iB, ← project_zero hph H hp3 hB ha ha' fun h => hne (by rw [h])]
  exact sum_congr rfl fun b _ => by simp [E]

/-- The splitting positions after deleting one of them, when none are gained. -/
lemma lev_del_subset (hph : p.Coprime h) {B : Finset (G p n h)} {r : ℕ} (hr : r ∈ lev B)
    {c : ℕ → ℕ} (hc : ∀ β, c β < p) (hcard : (lev (del B r c)).card + 1 = (lev B).card) :
    lev (del B r c) ⊆ lev B := by
  have h1 : (lev B).erase r ⊆ lev (del B r c) := by
    intro l hl
    obtain ⟨hlr, hl⟩ := mem_erase.1 hl
    have hln := (mem_lev.1 hl).1
    rcases lt_or_gt_of_ne hlr with h2 | h2
    · refine mem_lev.2 ⟨hln, not_not.2 ?_⟩
      have h3 : Spl (del B r c) (E (0, 0)) l := by
        rw [E_zero_zero]
        intro β t t' ht ht'
        apply mul_left_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
        have h4 : ∀ t, (p : ℂ) * ∑ b ∈ del B r c with
            pre p l b.1.val = β ∧ dig p l b.1.val = t, (1 : ℂ) =
            ∑ b ∈ B with pre p l b.1.val = β ∧ dig p l b.1.val = t, (1 : ℂ) := by
          intro t
          have h5 := (spl_of_lev hph hr).peel (fun w => pre p l w = β ∧ dig p l w = t) c hc
          simp only [pre_pre h2.le, dig_pre h2] at h5
          rw [← h5, del, filter_filter]
          congr 2
          exact filter_congr fun _ _ => and_comm
        rw [h4, h4]
        exact spl_of_lev hph hl β t t' ht ht'
      simpa using hat_of_spl hln h3 1
    · exact mem_lev.2 ⟨hln, fun h3 => (mem_lev.1 hl).2 (F_del hph h2 hln c h3)⟩
  have h2 : (lev B).erase r = lev (del B r c) :=
    eq_of_subset_of_card_le h1 (by rw [card_erase_of_mem hr]; omega)
  rw [← h2]; exact erase_subset _ _

/-- The reduced spectrum, with a partner containing the labels of any two elements of a given
partner that are not separated by a splitting position. -/
theorem odd_descent (hph : p.Coprime h) (hs : ¬ p ∣ s) (hp3 : 3 ≤ p) (hlt : h < p * s) (v : ℕ) :
    ∀ B : Finset (G p n h), B.card = p ^ v * s → (∃ A, Pair A B) →
    ∃ B0 : Finset (ZMod h), B0.card = s ∧ (∃ A0, PairZ h A0 B0) ∧
      ∀ A, Pair A B → ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
        (∀ i < n, pre p i a.1.val = pre p i a'.1.val ∧ dig p i a.1.val ≠ dig p i a'.1.val →
          n - 1 - i ∉ lev B) →
        ∃ A0, PairZ h A0 B0 ∧ a.2 ∈ A0 ∧ a'.2 ∈ A0 ∧ a.2 ≠ a'.2 := by
  classical
  induction v with
  | zero =>
    rintro B hB ⟨A, hAB⟩
    rw [pow_zero, one_mul] at hB
    have hB' : ¬ p ∣ B.card := by rwa [hB]
    refine ⟨B.image Prod.snd, ?_, ⟨_, project_pair hph hAB hp3 hB'⟩, ?_⟩
    · have := (project_pair hph hAB hp3 hB').1
      rw [← this, card_image_of_injOn, hAB.1, hB]
      intro a ha a' ha' h1
      by_contra hne
      exact project_ne hph hAB hp3 hB' ha ha' hne h1
    · intro A hA a ha a' ha' hne _
      exact ⟨_, project_pair hph hA hp3 hB', mem_image_of_mem _ ha, mem_image_of_mem _ ha',
        project_ne hph hA hp3 hB' ha ha' hne⟩
  | succ v ih =>
    rintro B hB ⟨A, hAB⟩
    have hv := card_lev_eq hph hAB hB hs hlt
    obtain ⟨r, hr⟩ : (lev B).Nonempty := card_pos.1 (by omega)
    have hrn := (mem_lev.1 hr).1
    have h0 : ∀ β : ℕ, (fun _ => 0 : ℕ → ℕ) β < p := fun _ => hp.out.pos
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    -- the deletion works for every partner and every choice of row digits
    have step : ∀ A, Pair A B → ∀ f : ℕ → ℕ, (∀ β, f β < p) →
        Pair (del A (n - 1 - r) f) (del B r fun _ => 0) := by
      intro A hA f hf
      have H : Setup A B (v + 1) s := ⟨hph, hA, hB, hs⟩
      refine hA.del hph hr (by rw [dual_eq_lev H hlt]; exact hr) h0 hf ?_
      intro a ha a' ha' h1 hne
      have hspl : Spl B (E (a - a')) r := by
        intro β t t' ht ht'
        change ∑ b ∈ child B r β t, _ = ∑ b ∈ child B r β t', _
        by_cases hβ : β < p ^ r
        swap
        · have : ∀ t, child B r β t = ∅ := fun t =>
            filter_eq_empty_iff.2 fun b _ h2 => hβ (by rw [← h2.1]; exact pre_lt _ _)
          rw [this, this]
        by_cases hemp : ∃ c0 ∈ B, pre p r c0.1.val = β
        swap
        · have : ∀ t, child B r β t = ∅ := fun t =>
            filter_eq_empty_iff.2 fun b hb h2 => hemp ⟨b, hb, h2.1⟩
          rw [this, this]
        obtain ⟨c0, -, hc0⟩ := hemp
        have h2 : ∀ t, ∑ b ∈ child B r β t, E (a - a') b =
            ZMod.stdAddChar ((a.1 - a'.1) * c0.1) * hat (child B r β t) (0, a.2 - a'.2) := by
          intro t
          rw [hat, mul_sum]
          refine sum_congr rfl fun b hb => ?_
          rw [← sub_mul_congr hrn.le h1 ((mem_child.1 hb).2.1.trans hc0.symm)]
          exact E_split _ _ _
        rw [h2, h2, child_const_diag H hlt hp3 hr ha ha' h1 hβ ht ht']
      have h3 := hspl.peel (fun _ => True) (fun _ => 0) h0
      simp only [true_and, filter_true] at h3
      have h4 : ∑ b ∈ B, E (a - a') b = 0 := hA.2 a ha a' ha' hne
      rw [h4] at h3
      exact (mul_eq_zero.1 h3).resolve_left hpc
    have hB' : (del B r fun _ => 0).card = p ^ v * s := by
      apply Nat.eq_of_mul_eq_mul_left hp.out.pos
      rw [card_del hph hr h0, hB, pow_succ]; ring
    have hA' := step A hAB (fun _ => 0) h0
    have hv' := card_lev_eq hph hA' hB' hs hlt
    have hsub := lev_del_subset hph hr h0 (by rw [hv', hv])
    obtain ⟨B0, h1, h2, h3⟩ := ih _ hB' ⟨_, hA'⟩
    refine ⟨B0, h1, h2, fun A hA a ha a' ha' hne hfirst => ?_⟩
    set i := n - 1 - r with hi
    let f : ℕ → ℕ := fun β => if β = pre p i a.1.val then dig p i a.1.val else dig p i a'.1.val
    have hf : ∀ β, f β < p := by
      intro β; simp only [f]; split_ifs <;> exact dig_lt _ _
    refine h3 _ (step A hA f hf) a (mem_del.2 ⟨ha, by simp [f]⟩) a' (mem_del.2 ⟨ha', ?_⟩) hne
      fun j hj h4 h5 => hfirst j hj h4 (hsub h5)
    simp only [f]
    split_ifs with h4
    · by_contra h5
      refine hfirst i (by omega) ⟨h4.symm, fun h => h5 h.symm⟩ ?_
      rwa [show n - 1 - i = r by omega]
    · rfl

lemma pre_eq_iff {l : ℕ} (hl : l ≤ n) (z z' : ZMod (p ^ n)) :
    pre p l z.val = pre p l z'.val ↔
      ZMod.castHom (pow_dvd_pow p hl) (ZMod (p ^ l)) (z - z') = 0 := by
  have h1 : ∀ z : ZMod (p ^ n), ZMod.castHom (pow_dvd_pow p hl) (ZMod (p ^ l)) z =
      ((z.val : ℕ) : ZMod (p ^ l)) := by
    intro z
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    exact map_natCast _ _
  rw [map_sub, sub_eq_zero, h1, h1, ZMod.natCast_eq_natCast_iff]; rfl

/-- The product of free digits at the positions that do not split with a set of labels. -/
noncomputable def lift (B : Finset (G p n h)) (D : Finset (ZMod h)) : Finset (G p n h) :=
  D.biUnion fun y => sel (col y) (dual B) fun _ _ => 0

lemma mem_lift {B : Finset (G p n h)} {D : Finset (ZMod h)} {t : G p n h} :
    t ∈ lift B D ↔ t.2 ∈ D ∧ ∀ l ∈ dual B, dig p l t.1.val = 0 := by
  simp only [lift, mem_biUnion, mem_sel, col, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl, h1⟩; exact ⟨hy, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, h1, rfl, h2⟩

lemma card_lift (hph : p.Coprime h) (B : Finset (G p n h)) (D : Finset (ZMod h)) :
    (lift B D).card * p ^ (lev B).card = D.card * p ^ n := by
  rw [lift, card_biUnion, sum_mul, sum_congr rfl (g := fun _ => p ^ n)]
  · simp
  · intro y _
    have := sel_all (B := (col y : Finset (G p n h))) (φ := fun _ => 1)
      (c := fun _ _ => 0) (fun _ _ => hp.out.pos) (dual B)
      (fun l hl => spl_col hph _ (mem_dual.1 hl).1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [card_dual, card_col, mul_comm] at this
    exact_mod_cast this
  · intro y _ y' _ hne
    rw [Function.onFun, disjoint_left]
    intro t h1 h2
    exact hne ((mem_filter.1 (mem_sel.1 h1).1).2.symm.trans (mem_filter.1 (mem_sel.1 h2).1).2)

/-- The reduction at an odd prime in product coordinates: a spectrum of size `p ^ v * s`
determines one of size `s` in `ZMod h`, and each common complement there lifts. -/
theorem odd_prime (hph : p.Coprime h) (hs : ¬ p ∣ s) (hp3 : 3 ≤ p) (hlt : h < p * s)
    {B : Finset (G p n h)} (hB : B.card = p ^ v * s) (hA : ∃ A, Pair A B) :
    v ≤ n ∧ ∃ B0 : Finset (ZMod h), B0.card = s ∧ (∃ A0, PairZ h A0 B0) ∧
      ∀ D, (∀ A0, PairZ h A0 B0 → Tl A0 D) → ∀ A, Pair A B → Tl A (lift B D) := by
  obtain ⟨B0, h1, h2, h3⟩ := odd_descent hph hs hp3 hlt v B hB hA
  obtain ⟨A, hA⟩ := hA
  have hv := card_lev_eq hph hA hB hs hlt
  refine ⟨?_, B0, h1, h2, fun D hD A hA => ⟨?_, ?_⟩⟩
  · rw [← hv]
    exact (card_le_card fun l hl => mem_range.2 (mem_lev.1 hl).1).trans (card_range n).le
  · intro a ha a' ha' hne t ht t' ht' he
    obtain ⟨t1, t2⟩ := mem_lift.1 ht
    obtain ⟨t1', t2'⟩ := mem_lift.1 ht'
    have hz : a.1 - a'.1 = t'.1 - t.1 := by
      have := congrArg Prod.fst he
      simp only [Prod.fst_add] at this
      rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
    obtain ⟨A0, g1, g2, g3, g4⟩ := h3 A hA a ha a' ha' hne fun i hi h4 h5 => by
      have h6 : i ∈ dual B := mem_dual.2 ⟨hi, h5⟩
      have h7 : pre p (i + 1) t'.1.val = pre p (i + 1) t.1.val := by
        refine (pre_succ_iff _ _ _).2 ⟨?_, (t2' i h6).trans (t2 i h6).symm⟩
        rw [pre_eq_iff hi.le, ← hz, ← pre_eq_iff hi.le]; exact h4.1
      rw [pre_eq_iff hi, ← hz, ← pre_eq_iff hi] at h7
      exact h4.2 ((pre_succ_iff _ _ _).1 h7).2
    exact (hD A0 g1).1 _ g2 _ g3 g4 _ t1 _ t1' (congrArg Prod.snd he)
  · obtain ⟨A0, hA0⟩ := h2
    have h4 := (hD A0 hA0).2
    rw [hA0.1, h1, ZMod.card] at h4
    have h5 := card_lift hph B D
    rw [hv] at h5
    rw [hA.1, hB, Fintype.card_prod, ZMod.card, ZMod.card]
    calc p ^ v * s * (lift B D).card = s * ((lift B D).card * p ^ v) := by ring
      _ = s * D.card * p ^ n := by rw [h5]; ring
      _ = p ^ n * h := by rw [h4]; ring

end FugledeCyclicDensity
