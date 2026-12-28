import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Monoid
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Germs of increasing functions

`Germ` is the monoid of strictly increasing functions `ℕ → ℕ` under composition, where functions
that agree at almost all points are identified. The germ `a` divides `b` if `b = a * u` for a germ
`u`. Two germs are compatible (`Compat`) if they have a common right multiple; this means that
their ranges have infinite intersection.
-/

open Set Filter Cardinal

namespace LargeCoarseStructures

/-- The monoid of strictly increasing functions. -/
def increasing : Submonoid (Function.End ℕ) where
  carrier := {f | StrictMono f}
  one_mem' := strictMono_id
  mul_mem' hf hg := StrictMono.comp hf hg

/-- Two increasing functions are identified if they agree at almost all points. -/
def almostEq : Con increasing where
  r f g := (f.1 : ℕ → ℕ) =ᶠ[atTop] g.1
  iseqv := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h h' => h.trans h'⟩
  mul' := by
    rintro f g h k h1 h2
    have h3 : Tendsto (h.1 : ℕ → ℕ) atTop atTop := StrictMono.tendsto_atTop h.2
    filter_upwards [h2, h3.eventually h1] with x h4 h5
    change f.1 (h.1 x) = g.1 (k.1 x)
    rw [h5, h4]

/-- Germs of strictly increasing functions. -/
def Germ : Type := almostEq.Quotient

noncomputable instance : Monoid Germ := inferInstanceAs (Monoid almostEq.Quotient)

/-- The germ of an increasing function. -/
def mk (f : ℕ → ℕ) (hf : StrictMono f) : Germ := almostEq.mk' ⟨f, hf⟩

lemma exists_rep (a : Germ) : ∃ f hf, a = mk f hf := by
  obtain ⟨⟨f, hf⟩, rfl⟩ := almostEq.mk'_surjective a
  exact ⟨f, hf, rfl⟩

lemma mk_eq {f g : ℕ → ℕ} {hf hg} : mk f hf = mk g hg ↔ ∃ N, ∀ x, N ≤ x → f x = g x := by
  rw [← eventually_atTop]
  exact almostEq.eq

lemma mk_mul {f g : ℕ → ℕ} {hf hg} : mk f hf * mk g hg = mk (f ∘ g) (hf.comp hg) := rfl

lemma mk_id : mk id strictMono_id = 1 := rfl

lemma mk_germ_le : #Germ ≤ 𝔠 := by
  refine mk_quotient_le.trans ((mk_subtype_le _).trans ?_)
  change #(ℕ → ℕ) ≤ 𝔠
  simp

/-- `a` and `b` have a common right multiple. -/
def Compat (a b : Germ) : Prop := ∃ u v, a * u = b * v

lemma Compat.symm {a b : Germ} : Compat a b → Compat b a := fun ⟨u, v, h⟩ => ⟨v, u, h.symm⟩

lemma Compat.refl (a : Germ) : Compat a a := ⟨1, 1, rfl⟩

lemma compat_of_dvd {a b c : Germ} (h : a ∣ c) (h' : b ∣ c) : Compat a b := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, hv⟩ := h'
  exact ⟨u, v, hv⟩

lemma Compat.of_mul {a b c d : Germ} (h : Compat (a * c) (b * d)) : Compat a b := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨c * u, d * v, by rw [← mul_assoc, h, mul_assoc]⟩

lemma Compat.of_dvd {a b c d : Germ} (h : Compat c d) (h1 : a ∣ c) (h2 : b ∣ d) : Compat a b := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨v, rfl⟩ := h2
  exact h.of_mul

lemma Compat.mul_left {a b : Germ} (h : Compat a b) (c : Germ) : Compat (c * a) (c * b) := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨u, v, by rw [mul_assoc, h, mul_assoc]⟩

/-- The monoid of germs is left cancellative. -/
lemma germ_cancel {a u v : Germ} (h : a * u = a * v) : u = v := by
  obtain ⟨a, ha, rfl⟩ := exists_rep a
  obtain ⟨u, hu, rfl⟩ := exists_rep u
  obtain ⟨v, hv, rfl⟩ := exists_rep v
  obtain ⟨N, h⟩ := mk_eq.1 h
  exact mk_eq.2 ⟨N, fun x hx => ha.injective (h x hx)⟩

lemma Compat.cancel {a b c : Germ} (h : Compat (c * a) (c * b)) : Compat a b := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨u, v, germ_cancel (a := c) (by rw [← mul_assoc, h, mul_assoc])⟩

/-- An increasing function whose germ is not `1` moves almost all points up. -/
lemma lt_of_ne_one {m : ℕ → ℕ} {hm : StrictMono m} (h : mk m hm ≠ 1) :
    ∃ N, ∀ x, N ≤ x → x < m x := by
  by_contra! hc
  refine h (mk_id ▸ mk_eq.2 ⟨0, fun x _ => ?_⟩)
  obtain ⟨y, hy, h2⟩ := hc x
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hy
  have h3 := hm.add_le_nat k x
  have h4 := hm.id_le x
  simp only [id] at h4 ⊢
  rw [add_comm k x] at h3
  omega

lemma mk_dvd {a z : ℕ → ℕ} {ha : StrictMono a} {hz : StrictMono z}
    (h : ∃ N, ∀ x, N ≤ x → ∃ y, x ≤ y ∧ z x = a y) : mk a ha ∣ mk z hz := by
  classical
  obtain ⟨N, h⟩ := h
  choose! v hv hv' using h
  have hv0 : StrictMono fun x => if x < N then x else v x := by
    intro x y hxy
    dsimp only
    split_ifs with h1 h2 h2
    · exact hxy
    · exact hxy.trans_le (hv y (by omega))
    · omega
    · rw [← ha.lt_iff_lt, ← hv' x (by omega), ← hv' y (by omega)]
      exact hz hxy
  refine ⟨mk _ hv0, mk_eq.2 ⟨N, fun x hx => ?_⟩⟩
  change z x = a (if x < N then x else v x)
  rw [ite_eq_right (show ¬ x < N by omega)]
  exact hv' x hx

/-- Compatible germs are those with infinite intersection of the ranges. -/
lemma compat_mk {a b : ℕ → ℕ} {ha : StrictMono a} {hb : StrictMono b} :
    Compat (mk a ha) (mk b hb) ↔ (range a ∩ range b).Infinite := by
  constructor
  · rintro ⟨u, v, h⟩
    obtain ⟨u, hu, rfl⟩ := exists_rep u
    obtain ⟨v, hv, rfl⟩ := exists_rep v
    obtain ⟨N, h⟩ := mk_eq.1 h
    refine ((Ici_infinite N).image ((ha.comp hu).injective.injOn)).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨u x, rfl⟩, ⟨v x, (h x hx).symm⟩⟩
  · intro h
    have hA : (Set.ofPred fun y => a y ∈ range b).Infinite := by
      intro hfin
      refine h ((hfin.image a).subset ?_)
      rintro _ ⟨⟨y, rfl⟩, h2⟩
      exact ⟨y, h2, rfl⟩
    have hu := Nat.nth_strictMono hA
    have h1 : ∀ x, a (Nat.nth (fun y => a y ∈ range b) x) ∈ range b :=
      fun x => Nat.nth_mem_of_infinite hA x
    choose v hv using h1
    have hv' : StrictMono v := fun x y hxy => by
      rw [← hb.lt_iff_lt, hv, hv]
      exact ha (hu hxy)
    exact ⟨mk _ hu, mk v hv', mk_eq.2 ⟨0, fun x _ => (hv x).symm⟩⟩

/-- A sequence of germs in which each one divides the next has a common multiple. -/
lemma exists_fusion (t : ℕ → Germ) (ht : ∀ n, t n ∣ t (n + 1)) : ∃ w, ∀ n, t n ∣ w := by
  choose u hu using ht
  choose u' hu' hu'' using fun n => exists_rep (u n)
  obtain ⟨t0, ht0, h0⟩ := exists_rep (t 0)
  let T : ℕ → ℕ → ℕ := fun n => Nat.rec t0 (fun n f => f ∘ u' n) n
  have hTs : ∀ n, T (n + 1) = T n ∘ u' n := fun n => rfl
  have hT : ∀ n, StrictMono (T n) := by
    intro n
    induction n with
    | zero => exact ht0
    | succ n ih => rw [hTs]; exact ih.comp (hu' n)
  have hTt : ∀ n, t n = mk (T n) (hT n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hu, ih, hu'' n]; rfl
  have hw : StrictMono fun n => T n n := strictMono_nat_of_lt_succ fun n => by
    rw [hTs]
    exact (hT n) (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) ((hu' n).id_le _))
  have key : ∀ n k x, ∃ y, x ≤ y ∧ T (n + k) x = T n y := by
    intro n k
    induction k with
    | zero => exact fun x => ⟨x, le_rfl, rfl⟩
    | succ k ih =>
      intro x
      obtain ⟨y, h1, h2⟩ := ih (u' (n + k) x)
      exact ⟨y, ((hu' _).id_le x).trans h1, h2⟩
  refine ⟨mk _ hw, fun n => ?_⟩
  rw [hTt n]
  refine mk_dvd ⟨n, fun x hx => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
  exact key n k (n + k)

/-- For each `a` and `z` either `z` has a multiple that is incompatible with `a`, or `a` divides
the germ of `x ↦ z (2 * x)`. -/
lemma exists_double : ∃ d : Germ, ∀ a z : Germ, a ∣ z * d ∨ ∃ u, ¬ Compat (z * u) a := by
  have hd : StrictMono fun x : ℕ => 2 * x := fun x y h => by dsimp only; omega
  refine ⟨mk _ hd, fun a z => ?_⟩
  obtain ⟨a, ha, rfl⟩ := exists_rep a
  obtain ⟨z, hz, rfl⟩ := exists_rep z
  by_cases hS : (Set.ofPred fun x => z x ∉ range a).Infinite
  · right
    refine ⟨mk _ (Nat.nth_strictMono hS), ?_⟩
    rw [mk_mul, compat_mk]
    intro h
    obtain ⟨_, ⟨x, rfl⟩, h2⟩ := h.nonempty
    exact Nat.nth_mem_of_infinite hS x h2
  · left
    rw [not_infinite] at hS
    obtain ⟨N, hN⟩ := hS.bddAbove
    have h1 : ∀ x, N + 1 ≤ x → ∃ y, z x = a y := by
      intro x hx
      by_contra hc
      have : x ≤ N := hN fun ⟨y, hy⟩ => hc ⟨y, hy.symm⟩
      omega
    have h2 : ∀ k y, z (N + 1 + k) = a y → k ≤ y := by
      intro k
      induction k with
      | zero => exact fun _ _ => Nat.zero_le _
      | succ k ih =>
        intro y hy
        obtain ⟨y', hy'⟩ := h1 (N + 1 + k) (by omega)
        have h3 := ih y' hy'
        have h4 : a y' < a y := by rw [← hy, ← hy']; exact hz (by omega)
        have := ha.lt_iff_lt.1 h4
        omega
    refine mk_dvd ⟨N + 1, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := h1 (2 * x) (by omega)
    have := h2 (2 * x - (N + 1)) y (by rw [← hy]; congr 1; omega)
    exact ⟨y, by omega, hy⟩

/-- A germ `m ≠ 1` moves some multiple of each germ `c` away from itself. -/
lemma exists_displaced {m : Germ} (hm : m ≠ 1) (c : Germ) :
    ∃ v, ¬ Compat (m * (c * v)) (c * v) := by
  obtain ⟨m, hm', rfl⟩ := exists_rep m
  obtain ⟨c, hc, rfl⟩ := exists_rep c
  obtain ⟨N, hN⟩ := lt_of_ne_one hm
  let v : ℕ → ℕ := fun n => Nat.rec N (fun _ y => m (c y) + 1) n
  have hvs : ∀ n, v (n + 1) = m (c (v n)) + 1 := fun n => rfl
  have hv : StrictMono v := strictMono_nat_of_lt_succ fun n => by
    have h1 := hc.id_le (v n)
    have h2 := hm'.id_le (c (v n))
    simp only [id] at h1 h2
    rw [hvs]
    omega
  refine ⟨mk v hv, ?_⟩
  rw [mk_mul, mk_mul, compat_mk]
  intro h
  obtain ⟨_, ⟨p, rfl⟩, ⟨q, hq⟩⟩ := h.nonempty
  simp only [Function.comp] at hq
  have h1 : N ≤ c (v p) := (hv.monotone (Nat.zero_le p)).trans (hc.id_le _)
  have h2 := hN _ h1
  rw [← hq] at h2
  have h3 : p + 1 ≤ q := (hc.comp hv).lt_iff_lt.1 h2
  have h4 := (hc.comp hv).monotone h3
  have h5 := hc.id_le (v (p + 1))
  simp only [Function.comp, id] at h4 h5
  rw [hvs] at h4 h5
  omega

/-- No germ is a multiple of all germs. -/
lemma exists_not_dvd (v : Germ) : ∃ u, ¬ u ∣ v := by
  obtain ⟨v, hv, rfl⟩ := exists_rep v
  refine ⟨mk (fun x => v x + 1) fun x y h => Nat.succ_lt_succ (hv h), ?_⟩
  rintro ⟨w, h⟩
  obtain ⟨w, hw, rfl⟩ := exists_rep w
  obtain ⟨N, h⟩ := mk_eq.1 h
  have h1 := h N le_rfl
  have h2 := hv.monotone (hw.id_le N)
  change v N = v (w N) + 1 at h1
  simp only [id] at h2
  omega

end LargeCoarseStructures
