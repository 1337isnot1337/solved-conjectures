import Conjectures.PureOTypeFive.Kernels

/-!
# A fall followed by a rise

Let `Γ` be a finite order ideal of monomials in three variables whose maximal members all have
degree `e`. If the number of members falls from degree `a` to `a + 1` and rises from degree `i` to
`i + 1`, where `a < i < e`, then with `m = e - i` there is `d ≥ m + 2` such that `i ≥ m + d` and
`Γ` has at least `phi d i + (m + 1)(m + 2)/2` members of degree `i` (`fall_rise_bound`).

This is the case of order ideals of the inequality that the written proof quotes from the theorem on
level algebras of codimension three.
-/

namespace PureOTypeFive

open Module

variable {Γ : Finset Tri} {A : Tri → ℚ} {s : ℕ}

/-- A function in degree `s` that is killed by the differences of all variables. -/
structure Supp (Γ : Finset Tri) (A : Tri → ℚ) (s : ℕ) : Prop where
  lower : Lower Γ
  supp : ∀ v, A v ≠ 0 → v ∈ lev Γ s
  eq : ∀ w ∈ lev Γ (s + 1), dn2 A w = dn1 A w ∧ dn3 A w = dn1 A w

/-- The members of `Γ` that are multiples of a monomial in the support of `A`. -/
def Above (Γ : Finset Tri) (A : Tri → ℚ) (w : Tri) : Prop :=
  w ∈ Γ ∧ ∃ v : Tri, A v ≠ 0 ∧ v.1 ≤ w.1 ∧ v.2.1 ≤ w.2.1 ∧ v.2.2 ≤ w.2.2

theorem dn1_ne {w : Tri} (h : dn1 A w ≠ 0) :
    0 < w.1 ∧ A (w.1 - 1, w.2.1, w.2.2) ≠ 0 := by
  rw [dn1] at h
  split_ifs at h with h0
  · exact (h rfl).elim
  · exact ⟨Nat.pos_of_ne_zero h0, h⟩

theorem dn2_ne {w : Tri} (h : dn2 A w ≠ 0) :
    0 < w.2.1 ∧ A (w.1, w.2.1 - 1, w.2.2) ≠ 0 := by
  rw [dn2] at h
  split_ifs at h with h0
  · exact (h rfl).elim
  · exact ⟨Nat.pos_of_ne_zero h0, h⟩

theorem dn3_ne {w : Tri} (h : dn3 A w ≠ 0) :
    0 < w.2.2 ∧ A (w.1, w.2.1, w.2.2 - 1) ≠ 0 := by
  rw [dn3] at h
  split_ifs at h with h0
  · exact (h rfl).elim
  · exact ⟨Nat.pos_of_ne_zero h0, h⟩

namespace Supp

variable (h : Supp Γ A s)
include h

/-- One step above the support all three quotients are again in the support. -/
theorem step {a b c : ℕ} (hw : (a, b, c) ∈ Γ) (hA : dn1 A (a, b, c) ≠ 0 ∨ dn2 A (a, b, c) ≠ 0 ∨
    dn3 A (a, b, c) ≠ 0) :
    (0 < a ∧ A (a - 1, b, c) ≠ 0) ∧ (0 < b ∧ A (a, b - 1, c) ≠ 0) ∧
      0 < c ∧ A (a, b, c - 1) ≠ 0 := by
  have hd : (a, b, c) ∈ lev Γ (s + 1) := by
    refine mem_lev.2 ⟨hw, ?_⟩
    rcases hA with h1 | h1 | h1
    · obtain ⟨h1, h2⟩ := dn1_ne h1
      have := (mem_lev.1 (h.supp _ h2)).2
      simp only [deg] at this h1 ⊢
      omega
    · obtain ⟨h1, h2⟩ := dn2_ne h1
      have := (mem_lev.1 (h.supp _ h2)).2
      simp only [deg] at this h1 ⊢
      omega
    · obtain ⟨h1, h2⟩ := dn3_ne h1
      have := (mem_lev.1 (h.supp _ h2)).2
      simp only [deg] at this h1 ⊢
      omega
  obtain ⟨h2, h3⟩ := h.eq _ hd
  have h1 : dn1 A (a, b, c) ≠ 0 := by
    rcases hA with h1 | h1 | h1
    · exact h1
    · rwa [h2] at h1
    · rwa [h3] at h1
  exact ⟨dn1_ne h1, dn2_ne (h2 ▸ h1), dn3_ne (h3 ▸ h1)⟩

theorem down {a b c : ℕ} (hw : Above Γ A (a, b, c)) (hs : s < a + b + c) :
    (0 < a ∧ Above Γ A (a - 1, b, c)) ∧ (0 < b ∧ Above Γ A (a, b - 1, c)) ∧
      0 < c ∧ Above Γ A (a, b, c - 1) := by
  obtain ⟨hΓ, ⟨p, q, r⟩, hv, h1, h2, h3⟩ := hw
  have hd := (mem_lev.1 (h.supp _ hv)).2
  simp only [deg] at hd h1 h2 h3
  have hle := h.lower.le _ hΓ
  simp only at hle
  have g1 : (a - 1, b, c) ∈ Γ := hle _ (Nat.sub_le _ _) le_rfl le_rfl
  have g2 : (a, b - 1, c) ∈ Γ := hle _ le_rfl (Nat.sub_le _ _) le_rfl
  have g3 : (a, b, c - 1) ∈ Γ := hle _ le_rfl le_rfl (Nat.sub_le _ _)
  have k1 : p < a → A (p, q + 1 - 1, r + 1 - 1) ≠ 0 ∧ (0 < q ∧ A (p + 1, q - 1, r) ≠ 0) ∧
      0 < r ∧ A (p + 1, q, r - 1) ≠ 0 := fun hp => by
    have := h.step (hle (p + 1, q, r) hp h2 h3) (Or.inl (by simpa [dn1] using hv))
    exact ⟨by simpa using hv, this.2⟩
  have k2 : q < b → (0 < p ∧ A (p - 1, q + 1, r) ≠ 0) ∧ 0 < r ∧ A (p, q + 1, r - 1) ≠ 0 :=
    fun hp => by
    have := h.step (hle (p, q + 1, r) h1 hp h3) (Or.inr (Or.inl (by simpa [dn2] using hv)))
    exact ⟨this.1, this.2.2⟩
  have k3 : r < c → (0 < p ∧ A (p - 1, q, r + 1) ≠ 0) ∧ 0 < q ∧ A (p, q - 1, r + 1) ≠ 0 :=
    fun hp => by
    have := h.step (hle (p, q, r + 1) h1 h2 hp) (Or.inr (Or.inr (by simpa [dn3] using hv)))
    exact ⟨this.1, this.2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · by_cases hp : p < a
    · exact ⟨by omega, g1, _, hv, by simp only; omega, h2, h3⟩
    · by_cases hq : q < b
      · obtain ⟨⟨h4, h5⟩, -⟩ := k2 hq
        exact ⟨by omega, g1, _, h5, by simp only; omega, hq, h3⟩
      · obtain ⟨⟨h4, h5⟩, -⟩ := k3 (by omega)
        exact ⟨by omega, g1, _, h5, by simp only; omega, h2, by simp only; omega⟩
  · by_cases hq : q < b
    · exact ⟨by omega, g2, _, hv, h1, by simp only; omega, h3⟩
    · by_cases hp : p < a
      · obtain ⟨-, ⟨h4, h5⟩, -⟩ := k1 hp
        exact ⟨by omega, g2, _, h5, hp, by simp only; omega, h3⟩
      · obtain ⟨-, h4, h5⟩ := k3 (by omega)
        exact ⟨by omega, g2, _, h5, h1, by simp only; omega, by simp only; omega⟩
  · by_cases hr : r < c
    · exact ⟨by omega, g3, _, hv, h1, h2, by simp only; omega⟩
    · by_cases hp : p < a
      · obtain ⟨-, -, h4, h5⟩ := k1 hp
        exact ⟨by omega, g3, _, h5, hp, h2, by simp only; omega⟩
      · obtain ⟨-, h4, h5⟩ := k2 (by omega)
        exact ⟨by omega, g3, _, h5, h1, by simp only; omega, by simp only; omega⟩

/-- Division by a monomial stays above the support as long as the degree is at least `s`. -/
theorem descend (x y z : ℕ) : ∀ {a b c : ℕ}, Above Γ A (a, b, c) → s + (x + y + z) ≤ a + b + c →
    x ≤ a ∧ y ≤ b ∧ z ≤ c ∧ Above Γ A (a - x, b - y, c - z) := by
  induction x with
  | zero =>
    induction y with
    | zero =>
      induction z with
      | zero => exact fun hw _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hw⟩
      | succ z ih =>
        intro a b c hw hd
        obtain ⟨-, -, h1, h2⟩ := h.down hw (by omega)
        obtain ⟨h3, h4, h5, h6⟩ := ih h2 (by omega)
        exact ⟨h3, h4, by omega, by rwa [Nat.sub_sub, add_comm 1] at h6⟩
    | succ y ih =>
      intro a b c hw hd
      obtain ⟨-, ⟨h1, h2⟩, -⟩ := h.down hw (by omega)
      obtain ⟨h3, h4, h5, h6⟩ := ih h2 (by omega)
      exact ⟨h3, by omega, h5, by rwa [Nat.sub_sub, add_comm 1] at h6⟩
  | succ x ih =>
    intro a b c hw hd
    obtain ⟨⟨h1, h2⟩, -⟩ := h.down hw (by omega)
    obtain ⟨h3, h4, h5, h6⟩ := ih h2 (by omega)
    exact ⟨by omega, h4, h5, by rwa [Nat.sub_sub, add_comm 1] at h6⟩

/-- Balanced functions above degree `s` vanish on the multiples of the support. -/
theorem KS_eq_zero {l : ℕ} (hl : s ≤ l) {F : Tri → ℚ} (hF : F ∈ KS Γ l) :
    ∀ c a b, Above Γ A (a, b, c) → F (a, b, c) = 0 := by
  intro c
  induction c with
  | zero =>
    intro a b hw
    by_contra h0
    have := (mem_lev.1 (hF.1 _ h0)).2
    simp only [deg] at this
    exact absurd (h.down hw (by omega)).2.2.1 (lt_irrefl _)
  | succ c ih =>
    intro a b hw
    by_contra h0
    have hd := (mem_lev.1 (hF.1 _ h0)).2
    simp only [deg] at hd
    obtain ⟨-, -, -, -, v, hv, h1, h2, h3⟩ := h.down hw (by omega)
    simp only [Nat.add_sub_cancel] at h1 h2 h3
    have e1 : F (a + 1, b, c) = 0 := by_contra fun h4 =>
      h4 (ih _ _ ⟨(mem_lev.1 (hF.1 _ h4)).1, v, hv, by simp only; omega, h2, h3⟩)
    have e2 : F (a, b + 1, c) = 0 := by_contra fun h4 =>
      h4 (ih _ _ ⟨(mem_lev.1 (hF.1 _ h4)).1, v, hv, h1, by simp only; omega, h3⟩)
    have := hF.2 (a, b, c)
    simp only [up1, up2, up3, e1, e2] at this
    exact h0 (by linarith)

open Classical in
/-- The dimension of the balanced functions is at least the growth outside the multiples of the
support. -/
theorem card_le_finrank {l : ℕ} :
    ((lev Γ (l + 1)).filter fun w => ¬ Above Γ A w).card ≤
      ((lev Γ l).filter fun w => ¬ Above Γ A w).card + finrank ℚ (KS Γ l) := by
  set B := (lev Γ l).filter fun w => ¬ Above Γ A w
  set B' := (lev Γ (l + 1)).filter fun w => ¬ Above Γ A w
  have h1 := (mat B B').mulVecLin.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range (mat B B').mulVecLin)
  simp only [finrank_fintype_fun_eq_card, Fintype.card_coe] at h1 h2
  have h0 := finrank_map_ex (LinearMap.ker (mat B B').mulVecLin)
  have h3 : (LinearMap.ker (mat B B').mulVecLin).map (ex _) ≤ KS Γ l := by
    rintro _ ⟨f, hf, rfl⟩
    have h0 : ∀ w, w ∉ lev Γ (l + 1) → ex B' f w = 0 := fun w hw =>
      ex_not_mem f fun h1 => hw (Finset.mem_filter.1 h1).1
    refine ⟨fun w hw => by_contra fun h1 => hw (h0 w h1), fun v => ?_⟩
    by_cases hv : v ∈ B
    · have h1 := congrFun (LinearMap.mem_ker.1 hf) ⟨v, hv⟩
      rw [Matrix.mulVecLin_apply, mat_mulVec] at h1
      exact sub_eq_zero.1 h1
    · have h4 : ∀ w, v.1 ≤ w.1 → v.2.1 ≤ w.2.1 → v.2.2 ≤ w.2.2 → deg w = deg v + 1 →
          ex B' f w = 0 := by
        intro w g1 g2 g3 hd
        by_contra hw
        have hw' : w ∈ B' := by_contra fun h1 => hw (ex_not_mem f h1)
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hw'
        obtain ⟨h7, h8⟩ := mem_lev.1 h5
        refine hv (Finset.mem_filter.2 ⟨mem_lev.2 ⟨h.lower.le _ h7 _ g1 g2 g3, by omega⟩, ?_⟩)
        rintro ⟨-, u, hu, g4, g5, g6⟩
        exact h6 ⟨h7, u, hu, g4.trans g1, g5.trans g2, g6.trans g3⟩
      rw [h4 (up1 v) (Nat.le_succ _) le_rfl le_rfl (deg_up1 v),
        h4 (up2 v) le_rfl (Nat.le_succ _) le_rfl (deg_up2 v),
        h4 (up3 v) le_rfl le_rfl (Nat.le_succ _) (deg_up3 v), add_zero, mul_zero]
  have := Submodule.finrank_mono h3
  omega

open Classical in
/-- Among the multiples of the support the numbers fall by at least `m + 1`. -/
theorem card_fall {l m : ℕ} (hl : s ≤ l) (hex : ∃ g, Above Γ A g ∧ deg g = l + m)
    (hpure : ∀ v ∈ Γ, ∃ g ∈ Γ, deg g = l + m ∧ v.1 ≤ g.1 ∧ v.2.1 ≤ g.2.1 ∧ v.2.2 ≤ g.2.2) :
    ((lev Γ (l + 1)).filter (Above Γ A)).card + (m + 1) ≤
      ((lev Γ l).filter (Above Γ A)).card := by
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image (Γ.filter fun g => Above Γ A g ∧ deg g = l + m)
    (fun g => g.2.2) (by
      obtain ⟨g, h1, h2⟩ := hex
      exact ⟨g, Finset.mem_filter.2 ⟨h1.1, h1, h2⟩⟩)
  obtain ⟨-, hgU, hgd⟩ := Finset.mem_filter.1 hg
  obtain ⟨a, b, c⟩ := g
  simp only [deg] at hgd
  set U := (lev Γ l).filter (Above Γ A)
  have h1 : ((lev Γ (l + 1)).filter (Above Γ A)).card ≤ (U.filter fun u => up3 u ∈ Γ).card := by
    refine (Finset.card_le_card (t := (U.filter fun u => up3 u ∈ Γ).image up3) ?_).trans
      Finset.card_image_le
    rintro ⟨p, q, r⟩ hw
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    obtain ⟨h3, h4⟩ := mem_lev.1 h1
    simp only [deg] at h4
    obtain ⟨-, -, h5, h6⟩ := h.down h2 (by omega)
    have h7 : up3 (p, q, r - 1) = (p, q, r) := by simp only [up3, Nat.sub_add_cancel h5]
    refine Finset.mem_image.2 ⟨(p, q, r - 1), Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨mem_lev.2 ⟨h6.1, ?_⟩, h6⟩, h7 ▸ h3⟩, h7⟩
    simp only [deg]
    omega
  have h2 : m + 1 ≤ (U.filter fun u => up3 u ∉ Γ).card := by
    rw [← Finset.card_range (m + 1)]
    refine Finset.card_le_card_of_injOn (fun x => (a - x, b - (m - x), c)) (fun x hx => ?_)
      fun x hx y hy hxy => ?_
    · have hx' : x < m + 1 := by simpa using hx
      obtain ⟨h2, h3, -, h4⟩ := h.descend x (m - x) 0 hgU (by omega)
      rw [Nat.sub_zero] at h4
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨mem_lev.2 ⟨h4.1, by simp only [deg]; omega⟩, h4⟩, fun h5 => ?_⟩)
      obtain ⟨g, h6, h7, h8, h9, h10⟩ := hpure _ h5
      obtain ⟨-, u, hu, g1, g2, g3⟩ := h4
      simp only [up3] at h8 h9 h10 g1 g2 g3
      have := hmax g (Finset.mem_filter.2 ⟨h6, ⟨h6, u, hu, g1.trans h8, g2.trans h9, by omega⟩, h7⟩)
      simp only at this
      omega
    · have hx' : x < m + 1 := by simpa using hx
      have hy' : y < m + 1 := by simpa using hy
      obtain ⟨h2, -⟩ := h.descend x (m - x) 0 hgU (by omega)
      obtain ⟨h3, -⟩ := h.descend y (m - y) 0 hgU (by omega)
      have := (Prod.mk.inj hxy).1
      omega
  have h3 := Finset.card_filter_add_card_filter_not (s := U) (fun u => up3 u ∈ Γ)
  omega

open Classical in
/-- The multiples of the support contain a full triangle in every degree above `s`. -/
theorem triangle_le {l m : ℕ} (hl : s ≤ l) (hex : ∃ g, Above Γ A g ∧ deg g = l + m) :
    phi (m + 1) m ≤ ((lev Γ l).filter (Above Γ A)).card := by
  obtain ⟨⟨a, b, c⟩, hg, hd⟩ := hex
  simp only [deg] at hd
  have h1 : ((Finset.range (m + 1)).sigma fun x => Finset.range (m + 1 - x)).card =
      phi (m + 1) m := by
    rw [Finset.card_sigma]
    simp [phi]
  rw [← h1]
  refine Finset.card_le_card_of_injOn (fun p => (a - p.1, b - p.2, c - (m - p.1 - p.2)))
    (fun p hp => ?_) fun p hp q hq hpq => ?_
  · simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hp
    obtain ⟨h2, h3, h4, h5⟩ := h.descend p.1 p.2 (m - p.1 - p.2) hg (by omega)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_lev.2 ⟨h5.1, ?_⟩, h5⟩)
    simp only [deg]
    omega
  · simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hp hq
    obtain ⟨h2, h3, -⟩ := h.descend p.1 p.2 (m - p.1 - p.2) hg (by omega)
    obtain ⟨h4, h5, -⟩ := h.descend q.1 q.2 (m - q.1 - q.2) hg (by omega)
    obtain ⟨h6, h7⟩ := Prod.mk.inj hpq
    have h8 := (Prod.mk.inj h7).1
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only at *
    obtain rfl : p1 = q1 := by omega
    obtain rfl : p2 = q2 := by omega
    rfl

end Supp

theorem card_lev_le (Γ : Finset Tri) (l : ℕ) : (lev Γ l).card ≤ phi (l + 1) l := by
  have h1 : ((Finset.range (l + 1)).sigma fun x => Finset.range (l + 1 - x)).card =
      phi (l + 1) l := by
    rw [Finset.card_sigma]
    simp [phi]
  rw [← h1]
  refine Finset.card_le_card_of_injOn (fun v => ⟨v.1, v.2.1⟩) (fun v hv => ?_) fun v hv w hw h => ?_
  · have := (mem_lev.1 hv).2
    simp only [deg] at this
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio]
    omega
  · have h1 := (mem_lev.1 hv).2
    have h2 := (mem_lev.1 hw).2
    obtain ⟨a, b, c⟩ := v
    obtain ⟨a', b', c'⟩ := w
    simp only [deg, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h h1 h2 ⊢
    omega

/-- **A fall followed by a rise.** -/
theorem fall_rise_bound {Γ : Finset Tri} (hΓ : Lower Γ) {e a i m : ℕ} (hm : i + m = e) (hm1 : 1 ≤ m)
    (hpure : ∀ v ∈ Γ, ∃ g ∈ Γ, deg g = e ∧ v.1 ≤ g.1 ∧ v.2.1 ≤ g.2.1 ∧ v.2.2 ≤ g.2.2) (hai : a < i)
    (hfall : (lev Γ (a + 1)).card < (lev Γ a).card)
    (hrise : (lev Γ i).card < (lev Γ (i + 1)).card) :
    ∃ d, m + 2 ≤ d ∧ m + d ≤ i ∧ phi d i + phi (m + 1) m ≤ (lev Γ i).card := by
  classical
  have hmiss : ∀ l, a + 1 ≤ l → ∃ w, deg w = l ∧ w ∉ Γ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨l, hl, hall⟩ := hcon
    refine hfall.not_ge (Finset.card_le_card_of_injOn up1 (fun v hv => ?_) ?_)
    · obtain ⟨h1, h2⟩ := mem_lev.1 hv
      refine Finset.mem_coe.2 (mem_lev.2 ⟨?_, by rw [deg_up1, h2]⟩)
      refine hΓ.le (v.1 + 1 + (l - (a + 1)), v.2.1, v.2.2) (hall _ ?_) _ (Nat.le_add_right _ _)
        le_rfl le_rfl
      simp only [deg] at h2 ⊢
      omega
    · rintro ⟨p, q, r⟩ - ⟨p', q', r'⟩ - h
      simp only [up1, Prod.mk.injEq] at h ⊢
      omega
  have hanti : ∀ k, finrank ℚ (KS Γ (a + k)) ≤ finrank ℚ (KS Γ a) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hΓ.finrank_KS_le (a + k) (hmiss _ (by omega))).trans ih
  have h1 := hΓ.card_add_finrank a
  have h2 := hΓ.card_add_finrank i
  have h3 := hanti (i - a)
  rw [Nat.add_sub_cancel' hai.le] at h3
  have h4 : ∃ s, a ≤ s ∧ s < i ∧ finrank ℚ (KT Γ (s + 1)) < finrank ℚ (KT Γ s) := by
    by_contra hcon
    push Not at hcon
    have : ∀ k, a + k ≤ i → finrank ℚ (KT Γ a) ≤ finrank ℚ (KT Γ (a + k)) := by
      intro k
      induction k with
      | zero => exact fun _ => le_rfl
      | succ k ih => exact fun hk => (ih (by omega)).trans (hcon _ (by omega) (by omega))
    have := this (i - a) (by omega)
    rw [Nat.add_sub_cancel' hai.le] at this
    omega
  obtain ⟨s, -, hsi, hs⟩ := h4
  obtain ⟨A, ⟨v, hv⟩, hA1, hA2⟩ := hΓ.exists_support s hs
  have h : Supp Γ A s := ⟨hΓ, hA1, hA2⟩
  have hex : ∃ g, Above Γ A g ∧ deg g = i + m := by
    obtain ⟨g, g1, g2, g3⟩ := hpure v (mem_lev.1 (hA1 v hv)).1
    exact ⟨g, ⟨g1, v, hv, g3⟩, by omega⟩
  have c1 := h.card_fall hsi.le hex (by rwa [hm])
  have c2 := h.triangle_le hsi.le hex
  have c3 := h.card_le_finrank (l := i)
  have c4 := Finset.card_filter_add_card_filter_not (s := lev Γ i) (Above Γ A)
  have c5 := Finset.card_filter_add_card_filter_not (s := lev Γ (i + 1)) (Above Γ A)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨c6, c7⟩ := phi_le_card (j + 1) (KS Γ j) ((lev Γ (j + 1)).filter fun w => ¬ Above Γ A w)
    (fun v hv => (mem_lev.1 (Finset.mem_filter.1 hv).1).2) (fun F hF => hF.2)
    (fun F hF v hv => Finset.mem_filter.2 ⟨hF.1 v hv, fun h0 => hv
      (h.KS_eq_zero (by omega) hF _ _ _ h0)⟩)
  have c8 := hΓ.finrank_KS_le j (hmiss _ (by omega))
  have c9 := card_lev_le Γ (j + 1)
  set d := finrank ℚ (KS Γ j)
  have e1 := two_mul_phi (d := d) (n := j + 1) (by omega)
  have e2 := two_mul_phi (d := m + 1) (n := m) (by omega)
  have e3 := two_mul_phi (d := j + 1 + 1) (n := j + 1) (by omega)
  refine ⟨d, by omega, ?_, by omega⟩
  by_contra hcon
  obtain ⟨k, hk⟩ : ∃ k, j + 1 + 1 = d + k := ⟨j + 1 + 1 - d, by omega⟩
  have hkm : k ≤ m := by omega
  have e4 : phi d (j + 1) + phi (m + 1) m ≤ phi (j + 1 + 1) (j + 1) := by omega
  have hkk : k * (k + 1) ≤ m * (m + 1) := Nat.mul_le_mul hkm (by omega)
  clear_value d
  zify at e1 e2 e3 e4 hk hkk
  have hj' : (j : ℤ) = d + k - 2 := by linarith
  rw [hj'] at e1 e3
  nlinarith

end PureOTypeFive
