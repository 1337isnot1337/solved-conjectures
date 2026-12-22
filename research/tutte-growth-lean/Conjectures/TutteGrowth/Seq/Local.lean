import Conjectures.TutteGrowth.Hull
import Conjectures.TutteGrowth.Seq.Near
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
# The structure around a root

`wt z a P S` is the weight that is `0` on the pins `P`, `a * z` on the marks `S` and `z` elsewhere.
`Nice` describes a root whose neighbourhood of radius `L` is a tree in which all other vertices have
degree `d`.  Deleting an edge `vu` at the root gives two such structures: one at `v`, where `u` is
marked, and one at `u`, where `v` is pinned.
-/

set_option linter.unusedSectionVars false

namespace TutteGrowth

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {E E' F : Finset (Sym2 V)} {S P X : Finset V}
  {v u x y g : V} {w c z a A η : ℝ} {ζ : V → ℝ} {d h L M : ℕ}

/-- The weight with pins `P` and marks `S`. -/
def wt (z a : ℝ) (P S : Finset V) (x : V) : ℝ := if x ∈ P then 0 else if x ∈ S then a * z else z

theorem wt_pin : wt z a (insert v P) S = Function.update (wt z a P S) v 0 := by
  funext x
  by_cases h : x = v
  · subst h; simp [wt]
  · simp [wt, h]

theorem wt_mark (hP : u ∉ P) (hS : u ∉ S) :
    wt z a P (insert u S) = Function.update (wt z a P S) u (a * wt z a P S u) := by
  funext x
  by_cases h : x = u
  · subst h; simp [wt, hP, hS]
  · simp [wt, h]

theorem abs_mono_wt_le (hz : 0 ≤ z) (hA : 1 ≤ A) (ha : |a| ≤ A) :
    |mono (wt z a P S) X| ≤ z ^ X.card * A ^ (X ∩ S).card := by
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have h₁ : z ^ X.card * A ^ (X ∩ S).card = ∏ x ∈ X, z * (if x ∈ S then A else 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Finset.filter_mem_eq_inter]
  rw [h₁, mono, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun x _ => ?_
  rw [wt]
  split_ifs with h h' h'
  · rw [abs_zero]; positivity
  · rw [abs_zero]; positivity
  · rw [abs_mul, abs_of_nonneg hz, mul_comm]
    exact mul_le_mul_of_nonneg_left ha hz
  · rw [abs_of_nonneg hz, mul_one]

theorem abs_mono_wt_le' (hz : 0 ≤ z) (hz1 : z ≤ 1) (hA : 1 ≤ A) (ha : |a| ≤ A) (hS : S.card ≤ M)
    (hX : L ≤ X.card) : |mono (wt z a P S) X| ≤ z ^ L * A ^ M := by
  refine (abs_mono_wt_le hz hA ha).trans (mul_le_mul (pow_le_pow_of_le_one hz hz1 hX) ?_
    (by positivity) (by positivity))
  exact pow_le_pow_right₀ hA ((Finset.card_le_card Finset.inter_subset_right).trans hS)

theorem mono_mem_Icc (hz : 0 ≤ z) (hz1 : z ≤ 1) (hX : ∀ x ∈ X, x ∉ S) :
    0 ≤ mono (wt z a P S) X ∧ mono (wt z a P S) X ≤ 1 := by
  have h : ∀ x ∈ X, 0 ≤ wt z a P S x ∧ wt z a P S x ≤ 1 := fun x hx => by
    rw [wt, ite_eq_right (hX x hx)]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨hz, hz1⟩
  exact ⟨Finset.prod_nonneg fun x hx => (h x hx).1,
    Finset.prod_le_one₀ (fun x hx => (h x hx).1) fun x hx => (h x hx).2⟩

theorem mono_le_of_mem (hz : 0 ≤ z) (hz1 : z ≤ 1) (hX : ∀ x ∈ X, x ∉ S) (hv : v ∈ X) :
    mono (wt z a P S) X ≤ z := by
  have h₁ := mono_mem_Icc (P := P) (a := a) (X := X.erase v) hz hz1 fun x hx =>
    hX x (Finset.mem_of_mem_erase hx)
  have h₂ : wt z a P S v ≤ z := by
    rw [wt, ite_eq_right (hX v hv)]
    split_ifs
    · exact hz
    · exact le_rfl
  have h₃ : mono (wt z a P S) X = wt z a P S v * mono (wt z a P S) (X.erase v) :=
    (Finset.mul_prod_erase _ _ hv).symm
  rw [h₃]
  calc _ ≤ z * mono (wt z a P S) (X.erase v) := mul_le_mul_of_nonneg_right h₂ h₁.1
    _ ≤ z * 1 := mul_le_mul_of_nonneg_left h₁.2 hz
    _ = z := mul_one z

theorem mono_one_mark (hz : 0 ≤ z) (hz1 : z ≤ 1) (hg : g ∈ X) (hgS : g ∈ S)
    (hX : ∀ x ∈ X, x ∈ S → x = g) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ mono (wt z a P S) X = a * t := by
  have h₁ := mono_mem_Icc (P := P) (S := S) (a := a) (X := X.erase g) hz hz1 fun x hx hS =>
    Finset.ne_of_mem_erase hx (hX x (Finset.mem_of_mem_erase hx) hS)
  have h₃ : mono (wt z a P S) X = wt z a P S g * mono (wt z a P S) (X.erase g) :=
    (Finset.mul_prod_erase _ _ hg).symm
  by_cases hP : g ∈ P
  · exact ⟨0, le_rfl, zero_le_one, by rw [h₃, wt, ite_eq_left hP]; ring⟩
  · refine ⟨z * mono (wt z a P S) (X.erase g), mul_nonneg hz h₁.1, (mul_le_mul hz1 h₁.2 h₁.1 zero_le_one).trans_eq (mul_one 1), ?_⟩
    rw [h₃, wt, ite_eq_right hP, ite_eq_left hgS]
    ring

/-- The number of edges at `x`. -/
def deg (E : Finset (Sym2 V)) (x : V) : ℕ := (E.filter (x ∈ ·)).card

/-- The part of radius `L` around the root `v` is a tree with all other degrees equal to `d`. -/
structure Nice (c : ℝ) (d : ℕ) (E : Finset (Sym2 V)) (P S : Finset V) (v : V) (h L M : ℕ) :
    Prop where
  deg_root : deg E v = h
  root : v ∉ P ∧ v ∉ S
  reg : ∀ x, x ≠ v → Near E L v x → deg E x = d ∧ x ∉ P ∧ x ∉ S
  cyc : ∀ x y, s(x, y) ∈ E → Near E L v x → ¬ Near (E.erase s(x, y)) L x y
  far : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Near E L x y
  card : S.card ≤ M
  conn : 0 < c ∨ ∀ x, join ⊥ E v x ∨ ∃ g, (g ∈ P ∨ g ∈ S) ∧ join ⊥ E g x

theorem deg_erase_of_mem (he : s(x, y) ∈ E) : deg (E.erase s(x, y)) x = deg E x - 1 := by
  rw [deg, deg, Finset.filter_erase, Finset.card_erase_of_mem]
  exact Finset.mem_filter.2 ⟨he, Sym2.mem_mk_left _ _⟩

theorem deg_erase_of_ne (hx : g ≠ x) (hy : g ≠ y) : deg (E.erase s(x, y)) g = deg E g := by
  rw [deg, deg, Finset.filter_erase, Finset.erase_eq_of_notMem]
  intro h
  rcases Sym2.mem_iff.1 (Finset.mem_filter.1 h).2 with h | h
  exacts [hx h, hy h]

theorem Nice.ne (H : Nice c d E P S v h L M) (he : s(v, u) ∈ E) : v ≠ u := by
  rintro rfl
  exact H.cyc v v he (.refl _ _) (.refl _ _)

theorem Nice.not_near (H : Nice c d E P S v h L M) (he : s(v, u) ∈ E) :
    ¬ Near (E.erase s(v, u)) L v u := H.cyc v u he (.refl _ _)

theorem Nice.nbr (H : Nice c d E P S v h (L + 1) M) (he : s(v, u) ∈ E) :
    deg E u = d ∧ u ∉ P ∧ u ∉ S :=
  H.reg u (H.ne he).symm ((near_edge he).le (by omega))

/-- Deleting an edge at the root and marking the other end. -/
theorem Nice.mark (H : Nice c d E P S v h (L + 1) M) (he : s(v, u) ∈ E) :
    Nice c d (E.erase s(v, u)) P (insert u S) v (h - 1) L (M + 1) := by
  have hsub := Finset.erase_subset s(v, u) E
  have hfar : ¬ Near (E.erase s(v, u)) L v u := fun h => H.not_near he (h.le (by omega))
  have hm : ∀ x ∈ S, ¬ Near (E.erase s(v, u)) L u x := fun x hx hn => by
    have h₁ : Near E (L + 1) v x := ((near_edge he).trans (hn.mono hsub)).le (by omega)
    exact (H.reg x (fun h => H.root.2 (h ▸ hx)) h₁).2.2 hx
  refine ⟨by rw [deg_erase_of_mem he, H.deg_root], ⟨H.root.1, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mem_insert, not_or]
    exact ⟨H.ne he, H.root.2⟩
  · intro x hx hn
    have hxu : x ≠ u := fun h => hfar (h ▸ hn)
    obtain ⟨h₁, h₂, h₃⟩ := H.reg x hx ((hn.mono hsub).le (by omega))
    refine ⟨by rw [deg_erase_of_ne hx hxu, h₁], h₂, ?_⟩
    rw [Finset.mem_insert, not_or]
    exact ⟨hxu, h₃⟩
  · intro x y hxy hn hc
    exact H.cyc x y (hsub hxy) ((hn.mono hsub).le (by omega))
      ((hc.mono (Finset.erase_subset_erase _ hsub)).le (by omega))
  · intro x hx y hy hne hn
    rcases Finset.mem_insert.1 hx with hx' | hx' <;> rcases Finset.mem_insert.1 hy with hy' | hy'
    · exact hne (hx'.trans hy'.symm)
    · exact hm y hy' (hx' ▸ hn)
    · exact hm x hx' (hy' ▸ hn.symm)
    · exact H.far x hx' y hy' hne ((hn.mono hsub).le (by omega))
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right H.card 1)
  · refine H.conn.imp_right fun hc x => ?_
    rcases hc x with h | ⟨g, hg, h⟩
    · rcases (join_erase_iff he).1 h with h | ⟨-, h⟩ | ⟨-, h⟩
      · exact .inl h
      · exact .inr ⟨u, .inr (Finset.mem_insert_self _ _), h⟩
      · exact .inl h
    · rcases (join_erase_iff he).1 h with h | ⟨-, h⟩ | ⟨-, h⟩
      · exact .inr ⟨g, hg.imp_right (Finset.mem_insert_of_mem ·), h⟩
      · exact .inr ⟨u, .inr (Finset.mem_insert_self _ _), h⟩
      · exact .inl h

/-- Deleting an edge at the root, pinning the root and moving to the other end. -/
theorem Nice.pin (H : Nice c d E P S v h (L + 1) M) (he : s(v, u) ∈ E) :
    Nice c d (E.erase s(v, u)) (insert v P) S u (d - 1) L M := by
  have hsub := Finset.erase_subset s(v, u) E
  have hfar : ¬ Near (E.erase s(v, u)) L v u := fun h => H.not_near he (h.le (by omega))
  obtain ⟨hdu, huP, huS⟩ := H.nbr he
  have hstep : ∀ x, Near (E.erase s(v, u)) L u x → Near E (L + 1) v x := fun x hn =>
    ((near_edge he).trans (hn.mono hsub)).le (by omega)
  refine ⟨?_, ⟨?_, huS⟩, ?_, ?_, ?_, H.card, ?_⟩
  · rw [Sym2.eq_swap, deg_erase_of_mem (Sym2.eq_swap ▸ he), hdu]
  · rw [Finset.mem_insert, not_or]
    exact ⟨(H.ne he).symm, huP⟩
  · intro x hx hn
    have hxv : x ≠ v := fun h => hfar (h ▸ hn).symm
    obtain ⟨h₁, h₂, h₃⟩ := H.reg x hxv (hstep x hn)
    refine ⟨by rw [deg_erase_of_ne hxv hx, h₁], ?_, h₃⟩
    rw [Finset.mem_insert, not_or]
    exact ⟨hxv, h₂⟩
  · intro x y hxy hn hc
    exact H.cyc x y (hsub hxy) (hstep x hn)
      ((hc.mono (Finset.erase_subset_erase _ hsub)).le (by omega))
  · intro x hx y hy hne hn
    exact H.far x hx y hy hne ((hn.mono hsub).le (by omega))
  · refine H.conn.imp_right fun hc x => ?_
    rcases hc x with h | ⟨g, hg, h⟩
    · rcases (join_erase_iff he).1 h with h | ⟨-, h⟩ | ⟨-, h⟩
      · exact .inr ⟨v, .inl (Finset.mem_insert_self _ _), h⟩
      · exact .inl h
      · exact .inr ⟨v, .inl (Finset.mem_insert_self _ _), h⟩
    · rcases (join_erase_iff he).1 h with h | ⟨-, h⟩ | ⟨-, h⟩
      · exact .inr ⟨g, hg.imp_left (Finset.mem_insert_of_mem ·), h⟩
      · exact .inl h
      · exact .inr ⟨v, .inl (Finset.mem_insert_self _ _), h⟩

/-! ### The parameters -/

/-- The conditions on the parameters: `a = 1 + w / c`, and `A` bounds the marks. -/
structure Par (w c z a A : ℝ) : Prop where
  w_pos : 0 < w
  c_gt : -1 - w < c
  c_ne : c ≠ 0
  z_pos : 0 < z
  z_lt : z < 1
  ca : c * a = c + w
  one_le : 1 ≤ A
  abs_le : |a| ≤ A

/-- The error term at distance `L` is small. -/
def Small (c z A : ℝ) (L M : ℕ) : Prop := 2 * (|c| + 1) * (z ^ L * A ^ M) ≤ 1

theorem Small.le (hs : Small c z A L M) (hz : 0 ≤ z) (hA : 0 ≤ A) : z ^ L * A ^ M ≤ 1 / 2 := by
  have h : 0 ≤ z ^ L * A ^ M := by positivity
  have := abs_nonneg c
  rw [Small] at hs
  nlinarith

theorem far_mono_le (q : Par w c z a A) (hS : S.card ≤ M) (hF : F ⊆ E) (h : join ⊥ F x y)
    (hn : ¬ Near E L x y) : |mono (wt z a P S) (cls (join ⊥ F) x)| ≤ z ^ L * A ^ M :=
  abs_mono_wt_le' q.z_pos.le q.z_lt.le q.one_le q.abs_le hS (by have := lt_card_cls hF h hn; omega)

/-- A class has no mark, one mark or a very small monomial. -/
theorem mark_cases (q : Par w c z a A) (hS : S.card ≤ M) (hF : F ⊆ E)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Near E L x y) (x : V) :
    (∀ y ∈ cls (join ⊥ F) x, y ∉ S) ∨
      (∃ t, 0 ≤ t ∧ t ≤ 1 ∧ mono (wt z a P S) (cls (join ⊥ F) x) = a * t) ∨
      |mono (wt z a P S) (cls (join ⊥ F) x)| ≤ z ^ L * A ^ M := by
  by_cases h : ∀ y ∈ cls (join ⊥ F) x, y ∉ S
  · exact .inl h
  · push Not at h
    obtain ⟨g, hg, hgS⟩ := h
    by_cases h' : ∀ y ∈ cls (join ⊥ F) x, y ∈ S → y = g
    · exact .inr (.inl (mono_one_mark q.z_pos.le q.z_lt.le hg hgS h'))
    · push Not at h'
      obtain ⟨y, hy, hyS, hne⟩ := h'
      refine .inr (.inr ?_)
      rw [cls_eq_iff.2 (mem_cls.1 hg)]
      exact far_mono_le q hS hF ((join ⊥ F).trans' ((join ⊥ F).symm' (mem_cls.1 hg))
        (mem_cls.1 hy)) (hf g hgS y hyS hne.symm)

theorem star_wt (q : Par w c z a A) (hs : Small c z A L M) (hS : S.card ≤ M)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Near E L x y) : Star c ⊥ E (wt z a P S) := by
  have hz := q.z_pos
  rcases lt_or_gt_of_ne q.c_ne with hc | hc
  · refine .inl ⟨hc, fun F hF x => ?_⟩
    rcases mark_cases (P := P) q hS hF hf x with h | ⟨t, h₀, h₁, h⟩ | h
    · exact (mono_mem_Icc hz.le q.z_lt.le h).2
    · rw [h]
      have ha : a ≤ 1 := by
        by_contra ha
        push Not at ha
        have := q.ca
        have := q.w_pos
        nlinarith
      nlinarith
    · have := hs.le hz.le (zero_le_one.trans q.one_le)
      have := le_abs_self (mono (wt z a P S) (cls (join ⊥ F) x))
      linarith
  · refine .inr ⟨hc, fun F _ x => Finset.prod_nonneg fun y _ => ?_⟩
    have ha : 0 ≤ a := by
      by_contra ha
      push Not at ha
      have := q.ca
      have := q.w_pos
      nlinarith
    rw [wt]
    split_ifs <;> positivity

theorem anchor_wt (q : Par w c z a A) (hs : Small c z A L M) (hS : S.card ≤ M)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Near E L x y) (hg : 0 < c ∨ g ∈ P ∨ g ∈ S) :
    Anchor c ⊥ E (wt z a P S) g := by
  rcases lt_or_gt_of_ne q.c_ne with hc | hc
  · rcases hg.resolve_left hc.not_gt with hg | hg
    · refine ⟨0, le_rfl, zero_lt_one, fun F _ => ?_⟩
      have : mono (wt z a P S) (cls (join ⊥ F) g) = 0 :=
        Finset.prod_eq_zero self_mem_cls (by rw [wt, ite_eq_left hg])
      rw [this, mul_zero]
    · refine ⟨max (1 / 2) (-(c + w)), le_max_of_le_left (by norm_num),
        max_lt (by norm_num) (by linarith [q.c_gt]), fun F hF => ?_⟩
      rcases mark_cases (P := P) q hS hF hf g with h | ⟨t, h₀, h₁, h⟩ | h
      · exact absurd hg (h g self_mem_cls)
      · rw [h, show -c * (a * t) = -(c * a) * t by ring, q.ca]
        rcases le_total 0 (c + w) with h | h
        · exact le_max_of_le_left (by nlinarith)
        · exact le_max_of_le_right (by nlinarith)
      · refine le_max_of_le_left ((le_abs_self _).trans ?_)
        rw [abs_mul, abs_neg]
        rw [Small] at hs
        have : 0 ≤ z ^ L * A ^ M := (abs_nonneg _).trans h
        nlinarith [abs_nonneg c, mul_le_mul_of_nonneg_left h (abs_nonneg c)]
  · refine ⟨0, le_rfl, zero_lt_one, fun F hF => ?_⟩
    rcases star_wt (P := P) q hs hS hf with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hc.not_gt
    · nlinarith [h F hF g]

theorem Nice.conn' (H : Nice c d E P S v h L M) (q : Par w c z a A) (hs : Small c z A L M) (x : V) :
    join ⊥ E v x ∨ ∃ g, join ⊥ E g x ∧ Anchor c ⊥ E (wt z a P S) g := by
  rcases H.conn with hc | hc
  · exact .inr ⟨x, (join ⊥ E).refl' x, anchor_wt q hs H.card H.far (.inl hc)⟩
  · exact (hc x).imp_right fun ⟨g, hg, h⟩ => ⟨g, h, anchor_wt q hs H.card H.far (.inr hg)⟩

/-- The ratio of the rooted sums. -/
noncomputable def rho (w c : ℝ) (E : Finset (Sym2 V)) (ζ : V → ℝ) (v : V) : ℝ :=
  W₁ w c ⊥ E ζ v / W₀ w c ⊥ E ζ v

theorem Nice.pos (H : Nice c d E P S v h L M) (q : Par w c z a A) (hs : Small c z A L M) :
    0 < W₀ w c ⊥ E (wt z a P S) v :=
  (hull q.w_pos q.c_gt (star_wt q hs H.card H.far) (H.conn' q hs)).1

/-- The trivial bounds for the ratio. -/
theorem Nice.rho_mem (H : Nice c d E P S v h L M) (q : Par w c z a A) (hs : Small c z A L M) :
    -(z ^ L * A ^ M) ≤ rho w c E (wt z a P S) v ∧
      rho w c E (wt z a P S) v ≤ z + z ^ L * A ^ M := by
  have hη : 0 ≤ z ^ L * A ^ M := by
    have := q.z_pos.le
    have := zero_le_one.trans q.one_le
    positivity
  obtain ⟨h₀, h⟩ := hull (v := v) q.w_pos q.c_gt (star_wt (P := P) q hs H.card H.far) (H.conn' q hs)
  have key : ∀ F ⊆ E, -(z ^ L * A ^ M) ≤ mono (wt z a P S) (cls (join ⊥ F) v) ∧
      mono (wt z a P S) (cls (join ⊥ F) v) ≤ z + z ^ L * A ^ M := by
    intro F hF
    by_cases hX : ∀ y ∈ cls (join ⊥ F) v, y ∉ S
    · have h₁ := (mono_mem_Icc (P := P) (a := a) q.z_pos.le q.z_lt.le hX).1
      have h₂ := mono_le_of_mem (P := P) (a := a) q.z_pos.le q.z_lt.le hX self_mem_cls
      constructor <;> linarith
    · push Not at hX
      obtain ⟨g, hg, hgS⟩ := hX
      have hn : ¬ Near E L v g := fun hn =>
        (H.reg g (fun h => H.root.2 (h ▸ hgS)) hn).2.2 hgS
      have := abs_le.1 (far_mono_le (P := P) q H.card hF (mem_cls.1 hg) hn)
      constructor <;> linarith [q.z_pos]
  rw [rho, le_div_iff₀ h₀, div_le_iff₀ h₀]
  have h₁ := h (-1) _ hη fun F hF => by linarith [(key F hF).1]
  have h₂ := h 1 (z + z ^ L * A ^ M) (by linarith [q.z_pos]) fun F hF => by
    linarith [(key F hF).2]
  constructor <;> linarith

/-- **The recursion at an edge of the root.** -/
theorem Nice.rho_edge (H : Nice c d E P S v h (L + 1) M) (q : Par w c z a A)
    (hs : Small c z A L (M + 1)) (he : s(v, u) ∈ E) :
    ∃ e, |e| ≤ z ^ L * A ^ M ∧
      0 < 1 + w + c * rho w c (E.erase s(v, u)) (wt z a (insert v P) S) u ∧
      rho w c E (wt z a P S) v =
        rho w c (E.erase s(v, u)) (wt z a P (insert u S)) v *
          ((1 + (w + c) * rho w c (E.erase s(v, u)) (wt z a (insert v P) S) u) /
            (1 + w + c * rho w c (E.erase s(v, u)) (wt z a (insert v P) S) u)) +
        w * (1 - 1 / c) * e / (1 + w + c * rho w c (E.erase s(v, u)) (wt z a (insert v P) S) u) := by
  have hz := q.z_pos
  have hA := zero_lt_one.trans_le q.one_le
  have hle : z ^ (L + 1) * A ^ M ≤ z ^ L * A ^ (M + 1) := by
    have h₁ : z ^ (L + 1) ≤ z ^ L := pow_le_pow_of_le_one hz.le q.z_lt.le (Nat.le_succ L)
    have h₂ : A ^ M ≤ A ^ (M + 1) := pow_le_pow_right₀ q.one_le (Nat.le_succ M)
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have hle' : z ^ L * A ^ M ≤ z ^ L * A ^ (M + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q.one_le (Nat.le_succ M)) (by positivity)
  have hc2 : 0 < 2 * (|c| + 1) := by positivity
  have hs₁ : Small c z A (L + 1) M := (mul_le_mul_of_nonneg_left hle hc2.le).trans hs
  have hs₂ : Small c z A L M := (mul_le_mul_of_nonneg_left hle' hc2.le).trans hs
  obtain ⟨-, huP, huS⟩ := H.nbr he
  have p₁ := H.pos q hs₁
  have p₂ := (H.mark he).pos q hs
  have p₃ := (H.pin he).pos q hs₂
  have hsub := Finset.erase_subset s(v, u) E
  set E' := E.erase s(v, u) with hE'
  set ζ := wt z a P S with hζ
  have hfar : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Near E' L x y := (H.pin he).far
  rw [wt_mark huP huS, ← hζ, W₀_mark] at p₂
  rw [wt_pin, ← hζ, W₀_pin'] at p₃
  have hR : ∀ t : ℝ, |t| = 1 → t * pR w c ⊥ E' ζ v u ≤ z ^ L * A ^ M * pP w c ⊥ E' ζ v u := by
    intro t ht
    refine pR_le q.w_pos q.c_gt (star_wt q hs₂ H.card hfar) (fun x => ?_) (by positivity)
      fun F hF h => ?_
    · rcases H.conn with hc | hc
      · exact .inr (.inr ⟨x, (join ⊥ E').refl' x, anchor_wt q hs₂ H.card hfar (.inl hc)⟩)
      · rcases hc x with h | ⟨g, hg, h⟩
        · rcases (join_erase_iff he).1 h with h | ⟨-, h⟩ | ⟨-, h⟩
          exacts [.inl h, .inr (.inl h), .inl h]
        · rcases (join_erase_iff he).1 h with h | ⟨-, h⟩ | ⟨-, h⟩
          exacts [.inr (.inr ⟨g, h, anchor_wt q hs₂ H.card hfar (.inr hg)⟩), .inr (.inl h), .inl h]
    · refine (le_abs_self _).trans ?_
      rw [abs_mul, ht, one_mul]
      exact far_mono_le q H.card hF h fun hn => H.not_near he (hn.le (by omega))
  have e₀ := W₀_edge (w := w) (c := c) (s := ⊥) (ζ := ζ) he
  have e₁ := W₁_edge (w := w) (c := c) (s := ⊥) (ζ := ζ) he
  rw [← hE'] at e₀ e₁
  have hy : rho w c E' (wt z a (insert v P) S) u = pU w c ⊥ E' ζ v u / pP w c ⊥ E' ζ v u := by
    rw [rho, wt_pin, ← hζ, W₀_pin', W₁_pin']
  have hx : rho w c E' (wt z a P (insert u S)) v =
      (a * pR w c ⊥ E' ζ v u + pV w c ⊥ E' ζ v u + (c + w) * pD w c ⊥ E' ζ v u) /
        (pP w c ⊥ E' ζ v u + (c + w) * pU w c ⊥ E' ζ v u) := by
    rw [rho, wt_mark huP huS, ← hζ, W₀_mark, W₁_mark, ← q.ca]
    congr 1 <;> ring
  have p₂' : 0 < pP w c ⊥ E' ζ v u + (c + w) * pU w c ⊥ E' ζ v u := by
    rw [← q.ca]; linarith
  rw [e₀] at p₁
  refine ⟨pR w c ⊥ E' ζ v u / pP w c ⊥ E' ζ v u, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos p₃, div_le_iff₀ p₃, abs_le]
    constructor
    · linarith [hR (-1) (by norm_num)]
    · linarith [hR 1 (by norm_num)]
  · rw [hy, show 1 + w + c * (pU w c ⊥ E' ζ v u / pP w c ⊥ E' ζ v u) =
      ((1 + w) * pP w c ⊥ E' ζ v u + c * pU w c ⊥ E' ζ v u) / pP w c ⊥ E' ζ v u by field_simp]
    exact div_pos p₁ p₃
  · have hca := q.ca
    rw [hy, hx, rho, e₀, e₁]
    generalize pP w c ⊥ E' ζ v u = p at *
    generalize pU w c ⊥ E' ζ v u = U at *
    generalize pV w c ⊥ E' ζ v u = W at *
    generalize pD w c ⊥ E' ζ v u = D at *
    generalize pR w c ⊥ E' ζ v u = R at *
    have ha : a = (c + w) / c := by rw [← hca]; field_simp [q.c_ne]
    have hc := q.c_ne
    have h₁ : (1 + w) * p + c * U ≠ 0 := p₁.ne'
    have h₂ : p + (c + w) * U ≠ 0 := p₂'.ne'
    have h₃ : p ≠ 0 := p₃.ne'
    have h₄ : 1 + w + c * (U / p) ≠ 0 := by
      rw [show 1 + w + c * (U / p) = ((1 + w) * p + c * U) / p by field_simp]
      exact div_ne_zero h₁ h₃
    rw [ha]
    have h₅ : 1 + w + c * (U / p) = ((1 + w) * p + c * U) / p := by field_simp
    have h₆ : 1 + (w + c) * (U / p) = (p + (c + w) * U) / p := by field_simp; ring
    rw [h₅, h₆]
    field_simp
    ring

end TutteGrowth
