import Conjectures.FugledeCyclicDensity.OddAux

/-!
# Deleting a position at an odd prime

For an odd prime `p` and `h < p * s` the splitting positions of the two sides match, and the
inner products over the children of a column prefix agree at each of them for rows that agree
through the matching position. The argument adapts Uyar, Lemmas 1 to 6.
-/

set_option linter.unusedSectionVars false

namespace FugledeCyclicDensity

open Finset

variable {p n h : ℕ} [hp : Fact p.Prime] [NeZero h] {A B : Finset (G p n h)} {v s : ℕ}

lemma hat_strip {b : ℕ} (hb : b ≤ n) {β : ℕ} {a a' c0 : G p n h}
    (h1 : pre p b a.1.val = pre p b a'.1.val) (hc0 : c0 ∈ cls B (n - b) β) :
    hat (cls B (n - b) β) (a - a') =
      ZMod.stdAddChar ((a.1 - a'.1) * c0.1) * hat (cls B (n - b) β) (0, a.2 - a'.2) := by
  rw [hat, hat, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have h2 := sub_mul_congr (Nat.sub_le n b) (z := a.1) (z' := a'.1) (w := c.1) (w' := c0.1)
    (by rwa [Nat.sub_sub_self hb]) ((mem_cls.1 hc).2.trans (mem_cls.1 hc0).2.symm)
  rw [← h2]
  exact E_split _ _ _

/-- The Gram identity of complementary prefix classes for the label parts alone. -/
lemma gram_strip (hph : p.Coprime h) (H : Pair A B) {b b' : ℕ} (hb : b ≤ n) (hb' : b' ≤ b)
    (α : ℕ) {β β' : ℕ} (hsub : cls B (n - b') β' ⊆ cls B (n - b) β) {a a'' : G p n h}
    (ha : a ∈ cls A b α) (h2 : pre p b' a.1.val = pre p b' a''.1.val) :
    ∑ a' ∈ cls A b α, hat (cls B (n - b) β) (0, a.2 - a'.2) *
        hat (cls B (n - b') β') (0, a'.2 - a''.2) =
      B.card * hat (cls B (n - b') β') (0, a.2 - a''.2) := by
  rcases (cls B (n - b') β').eq_empty_or_nonempty with h0 | ⟨c0, hc0⟩
  · simp [h0, hat]
  have key := cut_gram_subset hph H hb α β hsub ha a''
  rw [hat_strip (hb'.trans hb) h2 hc0] at key
  have hne : (ZMod.stdAddChar ((a.1 - a''.1) * c0.1) : ℂ) ≠ 0 := by
    have := E_ne_zero (n := n) (h := h) (a.1 - a''.1, 0) c0
    simpa [E] using this
  apply mul_left_cancel₀ hne
  rw [mul_left_comm, ← key, mul_sum]
  refine sum_congr rfl fun a' ha' => ?_
  have h3 : pre p b a.1.val = pre p b a'.1.val := (mem_cls.1 ha).2.trans (mem_cls.1 ha').2.symm
  rw [hat_strip hb h3 (hsub hc0), hat_strip (hb'.trans hb)
    ((pre_eq_of_le hb' h3).symm.trans h2) hc0, mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
  congr 3; ring

/-- The number of elements with a given label in a prefix class. -/
lemma label_le (hph : p.Coprime h) (H : Pair A B) (d α : ℕ) (x : ZMod h) :
    ((cls A d α).filter fun a => a.2 = x).card ≤ p ^ ((dual B).filter (d ≤ ·)).card := by
  refine card_le_digits _ _ fun a ha a' ha' hne => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 ha
  obtain ⟨h1', h2'⟩ := mem_filter.1 ha'
  obtain ⟨h3, h4⟩ := mem_cls.1 h1
  obtain ⟨h3', h4'⟩ := mem_cls.1 h1'
  obtain ⟨l, hl, h5⟩ := ne_first (h2.trans h2'.symm) hne
  refine ⟨l, mem_filter.2 ⟨H.first hph h3 h3' (h2.trans h2'.symm) hl h5, ?_⟩, h5.2⟩
  by_contra h6
  exact h5.2 (dig_eq_of_pre (not_le.1 h6) (h4.trans h4'.symm))

lemma hat_neg (B : Finset (G p n h)) (x : ZMod h) : hat B (0, -x) = star (hat B (0, x)) := by
  rw [hat, hat, star_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← E_neg_left]; simp

lemma card_lev_eq (hph : p.Coprime h) (H : Pair A B) (hB : B.card = p ^ v * s) (hs : ¬ p ∣ s)
    (hlt : h < p * s) : (lev B).card = v := by
  have h1 := card_lev_le hph hB hs
  by_contra hne
  have h3 := (pk_one B).bound hph H hB hs
  have h4 : p ^ 1 ≤ p ^ (v - (lev B).card) := Nat.pow_le_pow_right hp.out.pos (by omega)
  rw [pow_one] at h4
  rw [one_mul] at h3
  exact absurd ((Nat.mul_le_mul_right s h4).trans h3) (not_le.2 hlt)

/-- The norm of a complementary rectangle bounds the size. -/
lemma card_le_norm (hph : p.Coprime h) (H : Pair A B) (hne : 0 < B.card) {d : ℕ} (hd : d ≤ n) :
    B.card ≤ h * (p ^ ((dual A).filter (d ≤ ·)).card * p ^ ((lev B).filter (· < d)).card) := by
  obtain ⟨c0, hc0⟩ := card_pos.1 hne
  obtain ⟨a0, ha0⟩ := card_pos.1 (H.1.symm ▸ hne)
  set C := cls B d (pre p d c0.1.val) with hC
  set R := cls A (n - d) (pre p (n - d) a0.1.val) with hR
  have hRpos : 0 < R.card := card_pos.2 ⟨a0, mem_cls.2 ⟨ha0, rfl⟩⟩
  have hc0C : c0 ∈ C := mem_cls.2 ⟨hc0, rfl⟩
  have h1 := gram_strip hph H.symm hd le_rfl (pre p d c0.1.val) (β := pre p (n - d) a0.1.val)
    Subset.rfl (a'' := c0) hc0C rfl
  rw [sub_self, H.1] at h1
  have h2 := bessel R C (label_le hph H (n - d) _) (label_le hph H.symm d _)
    (fun a : G p n h => star (E (0, a.2) c0))
  have h3 : ∀ c : G p n h, ∑ a ∈ R, star (E (0, a.2) c0) * E (0, a.2) c = hat R (0, c.2 - c0.2) := by
    intro c
    refine sum_congr rfl fun a _ => ?_
    rw [← E_neg_left]
    simp only [E, Prod.neg_mk, neg_zero, zero_mul, AddChar.map_zero_eq_one, one_mul]
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have h4 : ∑ c ∈ C, ‖∑ a ∈ R, star (E (0, a.2) c0) * E (0, a.2) c‖ ^ 2 =
      (B.card : ℝ) * R.card := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    have h5 : hat R (0, 0) = R.card := hat_zero R
    change _ = _ * hat R (0, 0) at h1
    rw [h5] at h1
    push_cast
    rw [← h1]
    refine sum_congr rfl fun c _ => ?_
    rw [h3, ← Complex.ofReal_pow, ofReal_norm_sq, ← hat_neg, neg_sub]
  have h6 : ∑ a ∈ R, ‖star (E (0, a.2) c0)‖ ^ 2 = R.card := by
    have : ∀ a ∈ R, ‖star (E (0, a.2) c0)‖ ^ 2 = 1 := by
      intro a _
      apply Complex.ofReal_injective
      rw [ofReal_norm_sq, star_star, mul_comm, E_star_mul, Complex.ofReal_one]
    rw [sum_congr rfl this]; simp
  rw [h4, h6] at h2
  have h7 := le_of_mul_le_mul_right h2 (by exact_mod_cast hRpos)
  rw [card_dual_filter B, Nat.sub_sub_self hd] at h7
  have h8 : B.card ≤ p ^ ((dual A).filter (d ≤ ·)).card * h *
      p ^ ((lev B).filter (· < d)).card := by exact_mod_cast h7
  calc _ ≤ _ := h8
    _ = _ := by ring

/-- The splitting positions of the two sides agree. -/
lemma dual_eq_lev (H : Setup A B v s) (hlt : h < p * s) : dual A = lev B := by
  have hv := card_lev_eq H.hph H.pair H.card H.hs hlt
  have hs0 : 0 < s := Nat.pos_of_ne_zero (fun h => H.hs (h ▸ dvd_zero _))
  have hpos : 0 < B.card := by rw [H.card]; exact Nat.mul_pos (pow_pos hp.out.pos _) hs0
  have hcount : ∀ d ≤ n, ((dual A).filter (d ≤ ·)).card = ((lev B).filter (d ≤ ·)).card := by
    intro d hd
    have h1 := H.cut d
    have h2 := card_le_norm H.hph H.pair hpos hd
    have h3 := card_filter_add_card_filter_not (s := lev B) (p := (d ≤ ·))
    simp only [not_le] at h3
    rw [H.card, ← pow_add] at h2
    by_contra hne
    have h4 : ((dual A).filter (d ≤ ·)).card + ((lev B).filter (· < d)).card + 1 ≤ v := by omega
    have h5 : p ^ v * s < p ^ v * s :=
      calc p ^ v * s ≤ h * p ^ (((dual A).filter (d ≤ ·)).card + ((lev B).filter (· < d)).card) := h2
        _ < p * s * p ^ (((dual A).filter (d ≤ ·)).card + ((lev B).filter (· < d)).card) :=
            Nat.mul_lt_mul_of_pos_right hlt (pow_pos hp.out.pos _)
        _ = p ^ (((dual A).filter (d ≤ ·)).card + ((lev B).filter (· < d)).card + 1) * s := by
            rw [pow_succ]; ring
        _ ≤ p ^ v * s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.out.pos h4)
    exact lt_irrefl _ h5
  have step : ∀ (X : Finset ℕ) (d : ℕ), (X.filter (d ≤ ·)).card =
      (X.filter (d + 1 ≤ ·)).card + if d ∈ X then 1 else 0 := by
    intro X d
    split_ifs with h1
    · have : X.filter (d ≤ ·) = insert d (X.filter (d + 1 ≤ ·)) := by
        ext l
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨a, b⟩
          rcases b.lt_or_eq with h2 | h2
          · exact Or.inr ⟨a, h2⟩
          · exact Or.inl h2.symm
        · rintro (rfl | ⟨a, b⟩)
          · exact ⟨h1, le_rfl⟩
          · exact ⟨a, by omega⟩
      rw [this, card_insert_of_notMem (by simp)]
    · rw [add_zero]
      congr 1
      refine filter_congr fun l hl => ?_
      have : l ≠ d := fun h => h1 (h ▸ hl)
      omega
  ext d
  by_cases hd : d < n
  · have h1 := hcount d hd.le
    rw [step, step (lev B), hcount (d + 1) hd] at h1
    by_cases h2 : d ∈ dual A <;> by_cases h3 : d ∈ lev B <;> simp [h2, h3] at h1 ⊢
  · exact ⟨fun h1 => absurd (mem_dual.1 h1).1 hd, fun h1 => absurd (mem_lev.1 h1).1 hd⟩

lemma child_eq_cls (B : Finset (G p n h)) (r : ℕ) {β t : ℕ} (hβ : β < p ^ r) (ht : t < p) :
    child B r β t = cls B (r + 1) (β + p ^ r * t) := by
  have e1 : pre p r (β + p ^ r * t) = β := by simp [pre, Nat.mod_eq_of_lt hβ]
  have e2 : dig p r (β + p ^ r * t) = t := by
    rw [dig, Nat.add_mul_div_left _ _ (pow_pos hp.out.pos _), Nat.div_eq_of_lt hβ, zero_add,
      Nat.mod_eq_of_lt ht]
  have e3 : pre p (r + 1) (β + p ^ r * t) = β + p ^ r * t := by rw [pre_succ, e1, e2]
  refine filter_congr fun b _ => ?_
  have h1 := pre_succ_iff (p := p) r b.1.val (β + p ^ r * t)
  rw [e1, e2, e3] at h1
  exact h1.symm

lemma child_subset (B : Finset (G p n h)) (r β t : ℕ) : child B r β t ⊆ cls B r β := by
  intro b hb
  exact mem_cls.2 ⟨(mem_child.1 hb).1, (mem_child.1 hb).2.1⟩

lemma sum_child (B : Finset (G p n h)) (r β : ℕ) (x : ZMod h) :
    ∑ t ∈ range p, hat (child B r β t) (0, x) = hat (cls B r β) (0, x) := by
  rw [hat, ← sum_fiberwise_of_maps_to (g := fun b : G p n h => dig p r b.1.val) (t := range p)
    (fun b _ => mem_range.2 (dig_lt _ _))]
  refine sum_congr rfl fun t _ => sum_congr ?_ fun _ _ => rfl
  rw [cls, filter_filter]; rfl

/-- Partial sums over the children agree for two rows first differing at the matching
position. -/
lemma child_const (hph : p.Coprime h) (H : Pair A B) {r : ℕ} (hr : r < n) {a a' : G p n h}
    (ha : a ∈ A) (ha' : a' ∈ A)
    (h1 : pre p (n - 1 - r) a.1.val = pre p (n - 1 - r) a'.1.val ∧
      dig p (n - 1 - r) a.1.val ≠ dig p (n - 1 - r) a'.1.val)
    (β : ℕ) {t t' : ℕ} (ht : t < p) (ht' : t' < p) :
    hat (child B r β t) (0, a.2 - a'.2) = hat (child B r β t') (0, a.2 - a'.2) := by
  have h2 : hat B (a.1 - a'.1, a.2 - a'.2) = 0 := H.2 a ha a' ha' fun h => h1.2 (by rw [h])
  rw [← not_ne_iff, hat_sub_iff hph (by omega) h1, show n - 1 - (n - 1 - r) = r by omega] at h2
  exact spl_of_not_F hph hr h2 β t t' ht ht'

open Matrix in
/-- Partial sums over the children agree for two rows that agree through the matching
position. -/
lemma child_const_diag (H : Setup A B v s) (hlt : h < p * s) (hp3 : 3 ≤ p) {r : ℕ}
    (hr : r ∈ lev B) {a a' : G p n h} (ha : a ∈ A) (ha' : a' ∈ A)
    (h1 : pre p (n - r) a.1.val = pre p (n - r) a'.1.val) {β : ℕ} (hβ : β < p ^ r) {t t' : ℕ}
    (ht : t < p) (ht' : t' < p) :
    hat (child B r β t) (0, a.2 - a'.2) = hat (child B r β t') (0, a.2 - a'.2) := by
  classical
  have hrn := (mem_lev.1 hr).1
  have hv := card_lev_eq H.hph H.pair H.card H.hs hlt
  have hdual := dual_eq_lev H hlt
  have hs0 : 0 < s := Nat.pos_of_ne_zero (fun h => H.hs (h ▸ dvd_zero _))
  have hpos : 0 < B.card := by rw [H.card]; exact Nat.mul_pos (pow_pos hp.out.pos _) hs0
  set R := cls A (n - r) (pre p (n - r) a.1.val) with hR
  let M : ∀ t, Matrix R (child B r β t) ℂ := fun t a c => E (0, a.1.2) c.1
  let D : ℕ → Matrix R R ℂ := fun t a a' => hat (child B r β t) (0, a.1.2 - a'.1.2)
  have hsub : ∀ x y : ZMod h, ((0, x - y) : G p n h) = (0, x) - (0, y) := fun x y => by simp
  have hD : ∀ t, D t = M t * (M t)ᴴ := by
    intro t
    ext a a'
    rw [mul_apply]
    change hat _ _ = ∑ c : child B r β t, E (0, a.1.2) c.1 * star (E (0, a'.1.2) c.1)
    rw [hat, ← sum_coe_sort]
    exact sum_congr rfl fun c _ => by rw [hsub, E_sub_left]
  have hSapp : ∀ a a' : R, (∑ t ∈ range p, D t) a a' = hat (cls B r β) (0, a.1.2 - a'.1.2) := by
    intro a a'
    rw [Matrix.sum_apply]; exact sum_child B r β _
  have hnr : n - (n - r) = r := Nat.sub_sub_self hrn.le
  have hnr' : n - (n - 1 - r) = r + 1 := by omega
  have hS : (∑ t ∈ range p, D t) * (∑ t ∈ range p, D t) =
      ((B.card : ℝ) : ℂ) • ∑ t ∈ range p, D t := by
    ext a a''
    rw [mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [hSapp]
    have := gram_strip H.hph H.pair (Nat.sub_le n r) le_rfl (pre p (n - r) a'.1.val) (β := β)
      (β' := β) Subset.rfl (a := a.1) (a'' := a''.1) (h1 ▸ a.2)
      ((mem_cls.1 a.2).2.trans (mem_cls.1 a''.2).2.symm)
    rw [hnr, ← h1, ← sum_coe_sort] at this
    exact_mod_cast this
  have hZ : ∀ t < p, ∀ t' < p, ((B.card : ℝ) : ℂ) • D t - D t * D t =
      ((B.card : ℝ) : ℂ) • D t' - D t' * D t' := by
    set R0 := cls A (n - 1 - r) (pre p (n - 1 - r) a.1.val) with hR0
    have hRR0 : R ⊆ R0 := by
      intro b hb
      obtain ⟨b1, b2⟩ := mem_cls.1 hb
      exact mem_cls.2 ⟨b1, pre_eq_of_le (by omega) b2⟩
    have hval : ∀ t < p, ∀ a a'' : R, (((B.card : ℝ) : ℂ) • D t - D t * D t) a a'' =
        ∑ a' ∈ R0 \ R, hat (child B r β t) (0, a.1.2 - a'.2) *
          hat (child B r β t) (0, a'.2 - a''.1.2) := by
      intro t ht a a''
      have h2 := gram_strip H.hph H.pair (show n - 1 - r ≤ n by omega) le_rfl
        (pre p (n - 1 - r) a'.1.val) (β := β + p ^ r * t) (β' := β + p ^ r * t) Subset.rfl
        (a := a.1) (a'' := a''.1)
        (by rw [← pre_eq_of_le (show n - 1 - r ≤ n - r by omega) h1]; exact hRR0 a.2)
        ((mem_cls.1 (hRR0 a.2)).2.trans (mem_cls.1 (hRR0 a''.2)).2.symm)
      rw [← pre_eq_of_le (show n - 1 - r ≤ n - r by omega) h1, hnr', ← child_eq_cls B r hβ ht,
        ← hR0, ← sum_sdiff hRR0] at h2
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_apply]
      change _ * hat _ _ - ∑ b : R, hat _ (0, a.1.2 - b.1.2) * hat _ (0, b.1.2 - a''.1.2) = _
      rw [sum_coe_sort R (fun b => hat (child B r β t) (0, a.1.2 - b.2) *
        hat (child B r β t) (0, b.2 - a''.1.2))]
      rw [sub_eq_iff_eq_add, h2]; simp
    intro t ht t' ht'
    ext a a''
    rw [hval t ht, hval t' ht']
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨hb0, hbR⟩ := mem_sdiff.1 hb
    obtain ⟨hbA, hbp⟩ := mem_cls.1 hb0
    have hdig : ∀ c : R, pre p (n - 1 - r) b.1.val = pre p (n - 1 - r) c.1.1.val ∧
        dig p (n - 1 - r) b.1.val ≠ dig p (n - 1 - r) c.1.1.val := by
      intro c
      have h3 := hbp.trans (mem_cls.1 (hRR0 c.2)).2.symm
      refine ⟨h3, fun h4 => hbR (mem_cls.2 ⟨hbA, ?_⟩)⟩
      have h5 := (pre_succ_iff _ _ _).2 ⟨h3, h4⟩
      rw [show n - 1 - r + 1 = n - r by omega] at h5
      exact h5.trans (mem_cls.1 c.2).2
    have hA : ∀ c : R, c.1 ∈ A := fun c => (mem_cls.1 c.2).1
    congr 1
    · exact child_const H.hph H.pair hrn (hA a) hbA
        ⟨(hdig a).1.symm, (hdig a).2.symm⟩ β ht ht'
    · exact child_const H.hph H.pair hrn hbA (hA a'') (hdig a'') β ht ht'
  have hstr : ∀ t < p, ∀ V : Matrix R R ℂ, D t * V = ((B.card : ℝ) : ℂ) • V → V = 0 := by
    intro t ht V hV
    set MR := p ^ ((lev B).filter (· < r)).card with hMR
    set MC := p ^ ((lev B).filter (r + 1 ≤ ·)).card with hMC
    have hbound : (MC : ℝ) * h * MR < B.card := by
      have h2 : ((lev B).filter (· < r)).card + ((lev B).filter (r + 1 ≤ ·)).card + 1 = v := by
        have h3 := card_filter_add_card_filter_not (s := (lev B).erase r) (p := (· < r))
        rw [card_erase_of_mem hr, hv] at h3
        have h4 : ((lev B).erase r).filter (· < r) = (lev B).filter (· < r) := by
          ext l; simp only [mem_filter, mem_erase]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
        have h5 : ((lev B).erase r).filter (fun l => ¬ l < r) = (lev B).filter (r + 1 ≤ ·) := by
          ext l; simp only [mem_filter, mem_erase]
          exact ⟨fun h => ⟨h.1.2, by omega⟩, fun h => ⟨⟨by omega, h.1⟩, by omega⟩⟩
        have h6 : 0 < (lev B).card := card_pos.2 ⟨r, hr⟩
        rw [h4, h5] at h3
        omega
      have h3 : MC * h * MR < B.card := by
        calc MC * h * MR = h * (MR * MC) := by ring
          _ < p * s * (MR * MC) := Nat.mul_lt_mul_of_pos_right hlt
              (Nat.mul_pos (pow_pos hp.out.pos _) (pow_pos hp.out.pos _))
          _ = B.card := by rw [H.card, ← h2, pow_succ, pow_add, hMR, hMC]; ring
      exact_mod_cast h3
    have hRc : ∀ x, (R.filter fun a => a.2 = x).card ≤ MR := by
      intro x
      have := label_le H.hph H.pair (n - r) (pre p (n - r) a.1.val) x
      rwa [card_dual_filter, hnr] at this
    have hCc : ∀ y, ((child B r β t).filter fun c => c.2 = y).card ≤ MC := by
      intro y
      have := label_le H.hph H.pair.symm (r + 1) (β + p ^ r * t) y
      rwa [hdual, ← child_eq_cls B r hβ ht] at this
    have hcol : ∀ j : R, ∑ i, ‖((M t)ᴴ * V) i j‖ ^ 2 ≤ MC * h * MR * ∑ i, ‖V i j‖ ^ 2 := by
      intro j
      have h2 := bessel R (child B r β t) hRc hCc
        (fun a => if ha : a ∈ R then star (V ⟨a, ha⟩ j) else 0)
      rw [← sum_coe_sort R, ← sum_coe_sort (child B r β t)] at h2
      have h3 : ∀ c : child B r β t, ‖((M t)ᴴ * V) c j‖ =
          ‖∑ a ∈ R, (if ha : a ∈ R then star (V ⟨a, ha⟩ j) else 0) * E (0, a.2) c.1‖ := by
        intro c
        rw [← norm_star (((M t)ᴴ * V) c j), mul_apply, star_sum, ← sum_coe_sort R]
        congr 1
        refine sum_congr rfl fun a _ => ?_
        rw [dite_eq_left a.2, star_mul', conjTranspose_apply, star_star, mul_comm]
      simp only [h3]
      refine h2.trans (le_of_eq ?_)
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [dite_eq_left a.2, norm_star]
    have h4 : (((M t)ᴴ * V)ᴴ * ((M t)ᴴ * V)).trace = (B.card : ℂ) * (Vᴴ * V).trace := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (M t),
        ← hD, hV, Matrix.mul_smul, trace_smul, smul_eq_mul]
      norm_num
    rw [trace_gram, trace_gram] at h4
    have h5 : ∑ j, ∑ i, ‖((M t)ᴴ * V) i j‖ ^ 2 = (B.card : ℝ) * ∑ j, ∑ i, ‖V i j‖ ^ 2 := by
      exact_mod_cast h4
    have h6 := sum_le_sum fun j (_ : j ∈ univ) => hcol j
    rw [h5, ← mul_sum] at h6
    have h7 : 0 ≤ ∑ j, ∑ i, ‖V i j‖ ^ 2 := by positivity
    have h8 : ∑ j, ∑ i, ‖V i j‖ ^ 2 = 0 := by nlinarith
    apply eq_zero_of_trace_gram
    rw [trace_gram, h8, Complex.ofReal_zero]
  have := rigid hp3 (by exact_mod_cast hpos : (0 : ℝ) < B.card) M D hD hS hZ hstr ht ht'
  exact congrFun (congrFun this ⟨a, mem_cls.2 ⟨ha, rfl⟩⟩) ⟨a', mem_cls.2 ⟨ha', h1.symm⟩⟩

end FugledeCyclicDensity
