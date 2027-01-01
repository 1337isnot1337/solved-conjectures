import Conjectures.MinimalSpanningForests.Tools
import Conjectures.UniquenessThresholdSpanningTrees.Gam
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Tactic.Linarith

/-!
# The Cayley graph and isoperimetry inside the faces

`Ball R` is the ball of radius `R` in `A` for the generators `η`, `η'`, `ζ`, `ζ'`, and `Gr R` is the
Cayley graph of `Γ` for the generating set `Ball R ∖ {1}` together with `ω`. The edges with label in
`A` are the `A`-edges, and the edges `{x, x ω}` are the bridges.

The theorem `card_abd` is the isoperimetric inequality of Section 4 of the written proof, with the
constant `1 / 72`.
-/

open Set
open WiredMinimalSpanningForestEnds (LocallyFinite DegreeLE)
open MinimalSpanningForests (ltr idx len idx_one idx_cons len_cons idx_ltr fp_induction fp_cases
  ltr_eq_one)

namespace UniquenessThresholdSpanningTrees

noncomputable section

open scoped Classical

/-! ## Balls in `A` -/

/-- The letter `u` of type `t`, in `C` or in `C'`. -/
def lt (z t : Bool) (u : Z3) : A := cond z (aC (ltr t u)) (aZ (ltr t u))

/-- The generators `η`, `η'`, `ζ`, `ζ'`, their inverses and `1`. -/
def B1 : Finset A := Finset.univ.image fun q : Bool × Bool × Z3 ↦ lt q.1 q.2.1 q.2.2

/-- The ball of radius `R` in `A`. -/
def Ball : ℕ → Finset A
  | 0 => {1}
  | R + 1 => (Ball R ×ˢ B1).image fun q ↦ q.1 * q.2

lemma lt_mem (z t : Bool) (u : Z3) : lt z t u ∈ B1 :=
  Finset.mem_image.2 ⟨(z, t, u), Finset.mem_univ _, rfl⟩

lemma mem_B1 {a : A} : a ∈ B1 ↔ ∃ z t u, a = lt z t u := by
  rw [B1, Finset.mem_image]
  exact ⟨fun ⟨q, _, h⟩ ↦ ⟨_, _, _, h.symm⟩, fun ⟨z, t, u, h⟩ ↦ ⟨(z, t, u), Finset.mem_univ _, h.symm⟩⟩

lemma lt_one (z t : Bool) : lt z t 1 = 1 := by cases z <;> simp [lt]

lemma lt_inv (z t : Bool) (u : Z3) : (lt z t u)⁻¹ = lt z t u⁻¹ := by cases z <;> simp [lt]

lemma one_mem_B1 : (1 : A) ∈ B1 := by rw [← lt_one true true]; exact lt_mem _ _ _

lemma B1_inv {a : A} (h : a ∈ B1) : a⁻¹ ∈ B1 := by
  obtain ⟨z, t, u, rfl⟩ := mem_B1.1 h; rw [lt_inv]; exact lt_mem _ _ _

lemma card_B1 : B1.card ≤ 9 := by
  have : B1 ⊆ insert 1 ((Finset.univ.filter fun q : Bool × Bool × Z3 ↦ q.2.2 ≠ 1).image
      fun q ↦ lt q.1 q.2.1 q.2.2) := by
    intro a ha
    obtain ⟨z, t, u, rfl⟩ := mem_B1.1 ha
    by_cases hu : u = 1
    · rw [hu, lt_one]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(z, t, u), by simp [hu], rfl⟩)
  refine (Finset.card_le_card this).trans ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ (Finset.card_image_le.trans ?_)
  have : (Finset.univ.filter fun q : Bool × Bool × Z3 ↦ q.2.2 ≠ 1).card = 8 := by decide
  exact this.le

lemma mem_Ball_succ {R : ℕ} {a : A} : a ∈ Ball (R + 1) ↔ ∃ b ∈ Ball R, ∃ s ∈ B1, a = b * s := by
  rw [Ball, Finset.mem_image]
  exact ⟨fun ⟨q, h1, h2⟩ ↦ ⟨_, (Finset.mem_product.1 h1).1, _, (Finset.mem_product.1 h1).2, h2.symm⟩,
    fun ⟨b, hb, s, hs, h⟩ ↦ ⟨(b, s), Finset.mem_product.2 ⟨hb, hs⟩, h.symm⟩⟩

lemma one_mem_Ball (R : ℕ) : (1 : A) ∈ Ball R := by
  induction R with
  | zero => exact Finset.mem_singleton_self _
  | succ R ih => exact mem_Ball_succ.2 ⟨1, ih, 1, one_mem_B1, (mul_one 1).symm⟩

lemma Ball_mul {m n : ℕ} {a b : A} (ha : a ∈ Ball m) (hb : b ∈ Ball n) : a * b ∈ Ball (m + n) := by
  induction n generalizing b with
  | zero => rw [Finset.mem_singleton.1 hb, mul_one]; exact ha
  | succ n ih =>
    obtain ⟨c, hc, s, hs, rfl⟩ := mem_Ball_succ.1 hb
    exact mem_Ball_succ.2 ⟨a * c, ih hc, s, hs, (mul_assoc _ _ _).symm⟩

lemma Ball_mono {m n : ℕ} (h : m ≤ n) : Ball m ⊆ Ball n := fun a ha ↦ by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have := Ball_mul ha (one_mem_Ball k)
  rwa [mul_one] at this

lemma B1_sub {R : ℕ} (hR : 1 ≤ R) : B1 ⊆ Ball R := fun a ha ↦
  Ball_mono hR (mem_Ball_succ.2 ⟨1, one_mem_Ball 0, a, ha, (one_mul a).symm⟩)

lemma Ball_inv {R : ℕ} {a : A} (ha : a ∈ Ball R) : a⁻¹ ∈ Ball R := by
  induction R generalizing a with
  | zero => rw [Finset.mem_singleton.1 ha, inv_one]; exact one_mem_Ball 0
  | succ n ih =>
    obtain ⟨c, hc, s, hs, rfl⟩ := mem_Ball_succ.1 ha
    rw [mul_inv_rev, add_comm]
    exact Ball_mul (B1_sub le_rfl (B1_inv hs)) (ih hc)

lemma card_Ball_succ_le (R : ℕ) : (Ball (R + 1)).card ≤ 9 * (Ball R).card := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, mul_comm]
  exact Nat.mul_le_mul_right _ card_B1

lemma card_Ball_pos (R : ℕ) : 0 < (Ball R).card := Finset.card_pos.2 ⟨1, one_mem_Ball R⟩

/-- The retraction does not increase the length. -/
lemma len_rho_le {R : ℕ} {a : A} (ha : a ∈ Ball R) : len (rho a) ≤ R := by
  induction R generalizing a with
  | zero => rw [Finset.mem_singleton.1 ha, map_one, len_one]
  | succ n ih =>
    obtain ⟨c, hc, s, hs, rfl⟩ := mem_Ball_succ.1 ha
    obtain ⟨z, t, u, rfl⟩ := mem_B1.1 hs
    have h1 : rho (lt z t u) = ltr t u := by cases z <;> simp [lt]
    rw [map_mul, h1]
    have := len_mul_le (rho c) (ltr t u)
    have := len_ltr_le t u
    have := ih hc
    omega

lemma exists_mem_Ball (a : A) : ∃ R, a ∈ Ball R := by
  have h1 : ∀ c, ∃ R, aC c ∈ Ball R := fun c ↦ by
    induction c using c_induction with
    | h1 => exact ⟨0, by rw [map_one]; exact one_mem_Ball 0⟩
    | h2 g t u ih =>
      obtain ⟨R, hR⟩ := ih
      exact ⟨R + 1, by rw [map_mul]; exact mem_Ball_succ.2 ⟨_, hR, _, lt_mem true t u, rfl⟩⟩
  have h2 : ∀ c, ∃ R, aZ c ∈ Ball R := fun c ↦ by
    induction c using c_induction with
    | h1 => exact ⟨0, by rw [map_one]; exact one_mem_Ball 0⟩
    | h2 g t u ih =>
      obtain ⟨R, hR⟩ := ih
      exact ⟨R + 1, by rw [map_mul]; exact mem_Ball_succ.2 ⟨_, hR, _, lt_mem false t u, rfl⟩⟩
  induction a using a_induction with
  | h1 => exact ⟨0, one_mem_Ball 0⟩
  | h2 x c ih =>
    obtain ⟨m, hm⟩ := ih; obtain ⟨n, hn⟩ := h1 c
    exact ⟨_, Ball_mul hm hn⟩
  | h3 x c ih =>
    obtain ⟨m, hm⟩ := ih; obtain ⟨n, hn⟩ := h2 c
    exact ⟨_, Ball_mul hm hn⟩

/-! ## The graph -/

/-- The element `ω` of `Γ`. -/
def wG : G := gL (om 1)

/-- The generating set. -/
def gens (R : ℕ) : Set G := gA '' {a | a ∈ Ball R ∧ a ≠ 1} ∪ {wG}

/-- The Cayley graph of `Γ`. -/
def Gr (R : ℕ) : SimpleGraph G := SimpleGraph.mulCayley (gens R)

/-- The vertices `x` and `y` are joined by an `A`-edge. -/
def ad (R : ℕ) (x y : G) : Prop := ∃ a ∈ Ball R, a ≠ 1 ∧ y = x * gA a

lemma ad_symm {R : ℕ} {x y : G} (h : ad R x y) : ad R y x := by
  obtain ⟨a, h1, h2, rfl⟩ := h
  exact ⟨a⁻¹, Ball_inv h1, inv_ne_one.2 h2, by rw [map_inv, mul_inv_cancel_right]⟩

lemma ad_fc {R : ℕ} {x y : G} (h : ad R x y) : fc x = fc y := by
  obtain ⟨a, -, -, rfl⟩ := h; exact (fc_mul_gA _ _).symm

lemma ad_mul {R : ℕ} (g : G) {x y : G} : ad R (g * x) (g * y) ↔ ad R x y :=
  exists_congr fun a ↦ by rw [mul_assoc, mul_right_inj]

lemma fc_wG_ne (x : G) : fc x ≠ fc (x * wG) := fun h ↦ by
  obtain ⟨a, ha⟩ := fc_eq.1 h
  obtain ⟨c, -, hc⟩ := gA_eq_gL (mul_left_cancel ha).symm
  have := congrArg ix hc
  rw [ix_om, ix_jL] at this
  exact absurd this (by decide)

lemma gr_adj {R : ℕ} {x y : G} : (Gr R).Adj x y ↔ ad R x y ∨ y = x * wG ∨ x = y * wG := by
  rw [Gr, SimpleGraph.mulCayley_adj']
  constructor
  · rintro ⟨hne, g, hg | hg, rfl | rfl⟩
    · obtain ⟨a, ⟨h1, h2⟩, rfl⟩ := hg; exact Or.inl ⟨a, h1, h2, rfl⟩
    · obtain ⟨a, ⟨h1, h2⟩, rfl⟩ := hg; exact Or.inl (ad_symm ⟨a, h1, h2, rfl⟩)
    · right; left; rw [mem_singleton_iff.1 hg]
    · right; right; rw [mem_singleton_iff.1 hg]
  · rintro (⟨a, h1, h2, rfl⟩ | rfl | rfl)
    · refine ⟨fun h ↦ h2 ?_, _, Or.inl ⟨a, ⟨h1, h2⟩, rfl⟩, Or.inl rfl⟩
      exact gA_injective ((left_eq_mul.1 h).trans (map_one _).symm)
    · exact ⟨fun h ↦ fc_wG_ne x (congrArg fc h), _, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨fun h ↦ fc_wG_ne y (congrArg fc h).symm, _, Or.inr rfl, Or.inr rfl⟩

lemma ad_adj {R : ℕ} {x y : G} (h : ad R x y) : (Gr R).Adj x y := gr_adj.2 (Or.inl h)

lemma w_adj (R : ℕ) (x : G) : (Gr R).Adj x (x * wG) := gr_adj.2 (Or.inr (Or.inl rfl))

lemma gr_adj_mul {R : ℕ} (g : G) {x y : G} : (Gr R).Adj (g * x) (g * y) ↔ (Gr R).Adj x y :=
  SimpleGraph.mulCayley_adj_mul_iff_right

/-- The neighbours of a vertex. -/
def nbr (R : ℕ) (x : G) : Finset G :=
  ((Ball R).erase 1).image (fun a ↦ x * gA a) ∪ {x * wG, x * wG⁻¹}

lemma mem_nbr {R : ℕ} {x y : G} : y ∈ nbr R x ↔ (Gr R).Adj x y := by
  rw [gr_adj, nbr, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  refine or_congr ⟨?_, ?_⟩ (or_congr Iff.rfl ?_)
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, (Finset.mem_erase.1 ha).2, (Finset.mem_erase.1 ha).1, rfl⟩
  · rintro ⟨a, h1, h2, rfl⟩; exact ⟨a, Finset.mem_erase.2 ⟨h2, h1⟩, rfl⟩
  · exact eq_mul_inv_iff_mul_eq.trans eq_comm

lemma degreeLE (R : ℕ) : DegreeLE (Gr R) ((Ball R).card + 1) := fun x ↦ by
  have : (Gr R).neighborSet x = nbr R x := by ext y; rw [Finset.mem_coe, mem_nbr]; rfl
  rw [this]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [ncard_coe_finset]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (((Ball R).erase 1).image fun a ↦ x * gA a).card ≤ (Ball R).card - 1 :=
    Finset.card_image_le.trans (Finset.card_erase_of_mem (one_mem_Ball R)).le
  have h2 := card_Ball_pos R
  have h3 := Finset.card_le_two (a := x * wG) (b := x * wG⁻¹)
  omega

lemma locallyFinite (R : ℕ) : LocallyFinite (Gr R) := (degreeLE R).locallyFinite

lemma gr_connected {R : ℕ} (hR : 1 ≤ R) : (Gr R).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun x ↦ ?_⟩
  have hB : ∀ n, ∀ a ∈ Ball n, ∀ x, (Gr R).Reachable x (x * gA a) := by
    intro n
    induction n with
    | zero => intro a ha x; rw [Finset.mem_singleton.1 ha, map_one, mul_one]
    | succ n ih =>
      intro a ha x
      obtain ⟨c, hc, s, hs, rfl⟩ := mem_Ball_succ.1 ha
      rw [map_mul, ← mul_assoc]
      refine (ih c hc x).trans ?_
      by_cases h1 : s = 1
      · rw [h1, map_one, mul_one]
      · exact (ad_adj ⟨s, B1_sub hR hs, h1, rfl⟩).reachable
  have hw : ∀ n : ℕ, ∀ x, (Gr R).Reachable x (x * gL (om n)) := by
    intro n
    induction n with
    | zero => intro x; rw [Nat.cast_zero, om_zero, map_one, mul_one]
    | succ n ih =>
      intro x
      rw [Nat.cast_add, Nat.cast_one, om_add, map_mul, ← mul_assoc]
      exact (ih x).trans (w_adj R _).reachable
  have hA : ∀ x a, (Gr R).Reachable x (x * gA a) := fun x a ↦ by
    obtain ⟨n, hn⟩ := exists_mem_Ball a; exact hB n a hn x
  induction x using g_induction with
  | h1 => rfl
  | h2 x a ih => exact ih.trans (hA x a)
  | h3 x y ih =>
    refine ih.trans ?_
    clear ih
    induction y using lam_induction with
    | h1 => rw [map_one, mul_one]
    | h2 y j ih =>
      rw [map_mul, ← mul_assoc]
      refine ih.trans ?_
      have := hw j.val (x * gL y)
      rwa [ZMod.natCast_zmod_val] at this
    | h3 y u ih =>
      rw [map_mul, ← mul_assoc, ← jL_true, gL_jL]
      exact ih.trans (hA _ _)

/-! ## Nonamenability of `C` -/

/-- The number of elements of `W` that leave `W` under right multiplication by `s`. -/
def lv (W : Finset G) (s : G) : ℕ := (W.filter fun w ↦ w * s ∉ W).card

lemma lv_inv (W : Finset G) (s : G) : lv W s⁻¹ = lv W s := by
  have h1 : ∀ s, lv W s + (W.filter fun w ↦ w * s ∈ W).card = W.card := fun s ↦ by
    rw [lv, add_comm]
    exact Finset.card_filter_add_card_filter_not (s := W) fun w ↦ w * s ∈ W
  have h2 : (W.filter fun w ↦ w * s⁻¹ ∈ W).card = (W.filter fun w ↦ w * s ∈ W).card := by
    refine Finset.card_bij' (fun w _ ↦ w * s⁻¹) (fun w _ ↦ w * s) ?_ ?_ ?_ ?_
    · intro w hw; rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.2, by rw [inv_mul_cancel_right]; exact hw.1⟩
    · intro w hw; rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.2, by rw [mul_inv_cancel_right]; exact hw.1⟩
    · intro w _; exact inv_mul_cancel_right _ _
    · intro w _; exact mul_inv_cancel_right _ _
  have := h1 s; have := h1 s⁻¹; omega

lemma lv_mul_le (W : Finset G) (s t : G) : lv W (s * t) ≤ lv W s + lv W t := by
  have : W.filter (fun w ↦ w * (s * t) ∉ W) ⊆ (W.filter fun w ↦ w * s ∉ W) ∪
      ((W.filter fun w ↦ w * t ∉ W).image fun w ↦ w * s⁻¹) := by
    intro w hw
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    by_cases h : w * s ∈ W
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨w * s, ?_, mul_inv_cancel_right _ _⟩)
      exact Finset.mem_filter.2 ⟨h, by rwa [mul_assoc]⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h⟩)
  refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add_left Finset.card_image_le _

/-- The four letters. -/
def four : Finset (Bool × Z3) := Finset.univ.filter fun q ↦ q.2 ≠ 1

/-- The letter of `C`, as an element of `Γ`. -/
def el (q : Bool × Z3) : G := gA (aC (ltr q.1 q.2))

/-- The coordinate in `C` with respect to a fixed representative of the coset of `C`. -/
private lemma exists_cc : ∃ co : G → C, ∀ x c, co (x * gA (aC c)) = co x * c := by
  let H : Subgroup G := (gA.comp aC).range
  have h : ∀ x : G, ∃ c, x = (QuotientGroup.mk (s := H) x).out * gA (aC c) := fun x ↦ by
    have : (QuotientGroup.mk (s := H) x).out⁻¹ * x ∈ H :=
      QuotientGroup.eq.1 (Quotient.out_eq' (QuotientGroup.mk (s := H) x))
    obtain ⟨c, hc⟩ := this
    exact ⟨c, by rw [show gA (aC c) = _ from hc, mul_inv_cancel_left]⟩
  choose co hco using h
  refine ⟨co, fun x c ↦ ?_⟩
  have h1 := hco (x * gA (aC c))
  have h2 : QuotientGroup.mk (s := H) (x * gA (aC c)) = QuotientGroup.mk (s := H) x :=
    (QuotientGroup.eq.2 (by rw [inv_mul_cancel_left]; exact ⟨c, rfl⟩)).symm
  rw [h2] at h1
  nth_rewrite 1 [hco x] at h1
  rw [mul_assoc, mul_right_inj, ← map_mul, ← map_mul] at h1
  exact (aC_injective (gA_injective h1)).symm

/-- `C` is not amenable. -/
lemma sum_lv_four (W : Finset G) : W.card ≤ ∑ q ∈ four, lv W (el q) := by
  obtain ⟨co, hco⟩ := exists_cc
  -- the letters that make the word longer
  let up : G → Finset (Bool × Z3) := fun x ↦ four.filter fun q ↦ idx (co x)⁻¹ ≠ some q.1
  have hup : ∀ x, 2 ≤ (up x).card := by
    intro x
    have h : ∀ o : Option Bool, 2 ≤ (four.filter fun q ↦ o ≠ some q.1).card := by decide
    exact h _
  have hlast : ∀ x, ∀ q ∈ up x, idx (co (x * el q))⁻¹ = some q.1 ∧ ∃ u : Z3, u ≠ 1 ∧ u = q.2⁻¹ ∧
      pt q.1 (co (x * el q))⁻¹ = u := by
    intro x q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    have h3 : q.2⁻¹ ≠ 1 := inv_ne_one.2 (Finset.mem_filter.1 h1).2
    rw [el, hco, mul_inv_rev, ← map_inv]
    exact ⟨idx_cons h3 h2, _, h3, rfl, by rw [pt_ltr_mul, pt_of_idx h2, mul_one]⟩
  let Q : Finset (G × Bool × Z3) := W.sigma up |>.image fun q ↦ (q.1, q.2)
  have hmem : ∀ q, q ∈ Q ↔ q.1 ∈ W ∧ q.2 ∈ up q.1 := by
    intro q
    simp only [Q, Finset.mem_image, Finset.mem_sigma]
    constructor
    · rintro ⟨a, h, rfl⟩; exact h
    · intro h; exact ⟨⟨q.1, q.2⟩, h, rfl⟩
  have hQ : 2 * W.card ≤ Q.card := by
    rw [Finset.card_image_of_injOn, Finset.card_sigma, mul_comm, ← smul_eq_mul]
    · exact Finset.card_nsmul_le_sum _ _ _ fun x _ ↦ hup x
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      congr 1
  have hin : (Q.filter fun q ↦ q.1 * el q.2 ∈ W).card ≤ W.card := by
    refine Finset.card_le_card_of_injOn (fun q ↦ q.1 * el q.2)
      (fun q hq ↦ (Finset.mem_filter.1 hq).2) ?_
    intro q hq q' hq' h
    have h1 := ((hmem q).1 (Finset.mem_filter.1 hq).1).2
    have h2 := ((hmem q').1 (Finset.mem_filter.1 hq').1).2
    obtain ⟨a1, u, -, a2, a3⟩ := hlast _ _ h1
    obtain ⟨b1, v, -, b2, b3⟩ := hlast _ _ h2
    dsimp only at h
    rw [h] at a1 a3
    have h3 : q.2.1 = q'.2.1 := Option.some.inj (a1.symm.trans b1)
    rw [h3, b3] at a3
    have h4 : q.2 = q'.2 := Prod.ext h3 (inv_injective (a2.symm.trans (a3.symm.trans b2)))
    rw [h4] at h
    exact Prod.ext (mul_right_cancel h) h4
  have hout : (Q.filter fun q ↦ q.1 * el q.2 ∉ W).card ≤ ∑ q ∈ four, lv W (el q) := by
    have : Q.filter (fun q ↦ q.1 * el q.2 ∉ W) ⊆
        four.biUnion fun q ↦ (W.filter fun w ↦ w * el q ∉ W).image fun w ↦ (w, q) := by
      intro q hq
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      obtain ⟨h3, h4⟩ := (hmem q).1 h1
      exact Finset.mem_biUnion.2 ⟨q.2, (Finset.mem_filter.1 h4).1,
        Finset.mem_image.2 ⟨q.1, Finset.mem_filter.2 ⟨h3, h2⟩, rfl⟩⟩
    refine (Finset.card_le_card this).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun q _ ↦ Finset.card_image_le
  have := Finset.card_filter_add_card_filter_not (s := Q) fun q ↦ q.1 * el q.2 ∈ W
  omega

lemma card_four : four.card = 4 := by decide

/-- Isoperimetry for the balls. -/
lemma card_mul_le_sum_lv {R : ℕ} (hR : 1 ≤ R) (W : Finset G) :
    (Ball R).card * W.card ≤ 72 * ∑ s ∈ Ball R, lv W (gA s) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hR
  have h1 : ∀ t ∈ B1, (Ball n).card * lv W (gA t) ≤ 2 * ∑ s ∈ Ball (n + 1), lv W (gA s) := by
    intro t ht
    have h2 : ∀ s ∈ Ball n, lv W (gA t) ≤ lv W (gA s) + lv W (gA (s * t)) := fun s _ ↦ by
      have := lv_mul_le W (gA s)⁻¹ (gA (s * t))
      rwa [map_mul, inv_mul_cancel_left, lv_inv, ← map_mul] at this
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at h3
    have h4 : ∑ s ∈ Ball n, lv W (gA s) ≤ ∑ s ∈ Ball (n + 1), lv W (gA s) :=
      Finset.sum_le_sum_of_subset (Ball_mono (Nat.le_succ n))
    have h5 : ∑ s ∈ Ball n, lv W (gA (s * t)) ≤ ∑ s ∈ Ball (n + 1), lv W (gA s) := by
      rw [← Finset.sum_image (f := fun s ↦ lv W (gA s)) (g := fun s ↦ s * t)
        fun _ _ _ _ h ↦ mul_right_cancel h]
      refine Finset.sum_le_sum_of_subset fun a ha ↦ ?_
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
      exact mem_Ball_succ.2 ⟨s, hs, t, ht, rfl⟩
    omega
  have h6 : (Ball n).card * W.card ≤ 8 * ∑ s ∈ Ball (n + 1), lv W (gA s) := by
    refine (Nat.mul_le_mul_left _ (sum_lv_four W)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (2 * ∑ s ∈ Ball (n + 1), lv W (gA s))
      fun q _ ↦ h1 _ (lt_mem true q.1 q.2)).trans ?_
    rw [card_four, smul_eq_mul]; omega
  have h7 := Nat.mul_le_mul_right W.card (card_Ball_succ_le n)
  nlinarith

/-- The balls grow exponentially. -/
lemma card_Ball_growth (R : ℕ) : 5 * (Ball R).card ≤ 4 * (Ball (R + 1)).card := by
  let W : Finset G := (Ball R).image gA
  have hW : W.card = (Ball R).card := Finset.card_image_of_injective _ gA_injective
  have h1 : ∀ q ∈ four, lv W (el q) ≤ (Ball (R + 1)).card - (Ball R).card := by
    intro q _
    rw [← Finset.card_sdiff_of_subset (Ball_mono (Nat.le_succ R))]
    rw [← Finset.card_image_of_injective _ gA_injective]
    refine Finset.card_le_card_of_injOn (fun w ↦ w * el q) ?_ fun _ _ _ _ h ↦ mul_right_cancel h
    intro w hw
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h2
    have e : gA a * el q = gA (a * lt true q.1 q.2) := (map_mul _ _ _).symm
    dsimp only
    rw [e] at h3 ⊢
    refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2
      ⟨mem_Ball_succ.2 ⟨a, ha, _, lt_mem _ _ _, rfl⟩, fun h ↦ h3 (Finset.mem_image_of_mem _ h)⟩))
  have h2 := (sum_lv_four W).trans (Finset.sum_le_card_nsmul _ _ _ h1)
  rw [card_four, smul_eq_mul, hW] at h2
  omega

/-! ## The boundary of a finite set -/

lemma abd_finite (R : ℕ) (W : Finset G) : {e : (Gr R).edgeSet | ∃ x ∈ W, ∃ y ∉ W, ad R x y ∧
    (e : Sym2 G) = s(x, y)}.Finite := by
  refine (WiredMinimalSpanningForestEnds.finite_touching (locallyFinite R) W).subset ?_
  rintro e ⟨x, hx, y, -, -, h⟩
  exact ⟨x, hx, by rw [h]; exact Sym2.mem_mk_left _ _⟩

/-- The `A`-edges with exactly one endpoint in `W`. -/
def abd (R : ℕ) (W : Finset G) : Finset (Gr R).edgeSet := (abd_finite R W).toFinset

lemma mem_abd {R : ℕ} {W : Finset G} {e : (Gr R).edgeSet} : e ∈ abd R W ↔
    ∃ x ∈ W, ∃ y ∉ W, ad R x y ∧ (e : Sym2 G) = s(x, y) := by
  rw [abd, Finite.mem_toFinset]; rfl

/-- **The isoperimetric inequality.** -/
theorem card_abd {R : ℕ} (hR : 1 ≤ R) (W : Finset G) :
    (Ball R).card * W.card ≤ 72 * (abd R W).card := by
  refine (card_mul_le_sum_lv hR W).trans (Nat.mul_le_mul_left _ ?_)
  let Q : Finset (G × A) := (Ball R).biUnion fun s ↦
    (W.filter fun w ↦ w * gA s ∉ W).image fun w ↦ (w, s)
  have hQ : Q.card = ∑ s ∈ Ball R, lv W (gA s) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h
    · intro x _ y _ hxy
      refine Finset.disjoint_left.2 fun q h1 h2 ↦ hxy ?_
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨_, -, h⟩ := Finset.mem_image.1 h2
      exact (congrArg Prod.snd h).symm
  have hprop : ∀ q ∈ Q, q.1 ∈ W ∧ q.1 * gA q.2 ∉ W ∧ ad R q.1 (q.1 * gA q.2) := by
    intro q hq
    obtain ⟨s, hs, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    refine ⟨h1, h2, s, hs, fun h ↦ h2 ?_, rfl⟩
    rwa [h, map_one, mul_one]
  rw [← hQ]
  refine Finset.card_le_card_of_injOn (fun q ↦ if h : (Gr R).Adj q.1 (q.1 * gA q.2) then
    ⟨s(q.1, q.1 * gA q.2), h⟩ else ⟨s(1, 1 * wG), w_adj R 1⟩) ?_ ?_
  · intro q hq
    obtain ⟨h1, h2, h3⟩ := hprop q hq
    dsimp only
    rw [dite_eq_left (ad_adj h3)]
    exact Finset.mem_coe.2 (mem_abd.2 ⟨_, h1, _, h2, h3, rfl⟩)
  · intro q hq q' hq' he
    obtain ⟨h1, h2, h3⟩ := hprop q hq
    obtain ⟨h1', h2', h3'⟩ := hprop q' hq'
    dsimp only at he
    rw [dite_eq_left (ad_adj h3), dite_eq_left (ad_adj h3')] at he
    rcases Sym2.eq_iff.1 (congrArg Subtype.val he) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1] at e2
      exact Prod.ext e1 (gA_injective (mul_left_cancel e2))
    · rw [e1] at h1; exact (h2' h1).elim

end

end UniquenessThresholdSpanningTrees
