import Conjectures.FullStarMatching.Label
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Cloning and degree estimates

Extremal covered systems, blow-ups with prescribed multiplicities, and the degree estimates that
follow from replacing one noncenter by a copy of another.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

section graph
variable {B : Type*} [Fintype B]

theorem ne_update [DecidableEq B] (G : SimpleGraph B) {x y : B} :
    ne (G.comap (Function.update id x y)) + dg G x + (if G.Adj x y then 1 else 0) =
      ne G + dg G y := by
  have h : G.comap (Function.update id x y) = G.replaceVertex y x := by
    ext v w
    simp only [SimpleGraph.comap_adj, SimpleGraph.replaceVertex, Function.update_apply, id]
    split_ifs <;> simp
  have hd : ∀ v, G.degree v ≤ G.edgeFinset.card := fun v => G.degree_le_card_edgeFinset v
  have hne : ne (G.replaceVertex y x) = (G.replaceVertex y x).edgeFinset.card := by
    unfold ne; congr!
  rw [h, hne, dg_eq, dg_eq]
  by_cases ha : G.Adj y x
  · have h1 := G.card_edgeFinset_replaceVertex_of_adj ha
    have h2 : 0 < G.degree y := (G.degree_pos_iff_exists_adj y).2 ⟨x, ha⟩
    have h3 := hd x
    rw [ite_eq_left ha.symm]
    unfold ne
    convert_to _ + _ + 1 = _ using 1
    rw [h1]; omega
  · have h1 := G.card_edgeFinset_replaceVertex_of_not_adj ha
    have h3 := hd x
    rw [ite_eq_right (fun h => ha h.symm)]
    unfold ne
    rw [h1]; omega

/-- Edge count of a blow-up. -/
theorem two_mul_ne_blow (G : SimpleGraph B) (x : B → ℕ) :
    2 * ne (G.comap (Sigma.fst : (Σ i, Fin (x i)) → B)) =
      ∑ i, ∑ j, x i * x j * if G.Adj i j then 1 else 0 := by
  rw [two_mul_ne_of _ (fun a b : Σ i, Fin (x i) => G.Adj a.1 b.1) fun _ _ => Iff.rfl]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  have h : ∀ _a : Fin (x i), (∑ b : Σ i, Fin (x i), if G.Adj i b.1 then 1 else 0) =
      ∑ j, x j * if G.Adj i j then 1 else 0 := by
    intro _
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    change (∑ _y : Fin (x j), if G.Adj i j then 1 else 0) = _
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [sum_congr rfl fun a _ => h a, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Cloning a vertex `u` more times. -/
theorem clone_bound (G : SimpleGraph B) {q : ℕ} (hG : G.CliqueFree (q + 1)) (x : B) (u : ℕ) :
    ne G + u * dg G x ≤ SimpleGraph.turanNumber (Fintype.card B + u) q := by
  let z : B → ℕ := fun i => 1 + if i = x then u else 0
  have h1 := two_mul_ne_blow G z
  have h2 := ne_le_turan (cliqueFree_comap hG (Sigma.fst : (Σ i, Fin (z i)) → B))
  have h3 : Fintype.card (Σ i, Fin (z i)) = Fintype.card B + u := by
    simp [z, sum_add_distrib]
  rw [h3] at h2
  have h4 : (∑ i, ∑ j, z i * z j * if G.Adj i j then 1 else 0) = 2 * ne G + 2 * (u * dg G x) := by
    have e1 : ∀ i j, (z i * z j * if G.Adj i j then 1 else 0) =
        (if G.Adj i j then 1 else 0) + (if i = x then u * (if G.Adj x j then 1 else 0) else 0) +
        (if j = x then u * (if G.Adj x i then 1 else 0) else 0) := by
      intro i j
      by_cases hi : i = x <;> by_cases hj : j = x
      · subst hi; subst hj; simp
      · subst hi; simp only [z, hj, ite_true, ite_false]; split_ifs <;> ring
      · subst hj; simp only [z, hi, ite_true, ite_false, G.adj_comm]; split_ifs <;> ring
      · simp [z, hi, hj]
    simp_rw [e1, sum_add_distrib]
    rw [← two_mul_ne]
    have e2 : (∑ i, ∑ j, if i = x then u * (if G.Adj x j then 1 else 0) else 0) = u * dg G x := by
      rw [sum_eq_single x (by intro b _ hb; simp [hb]) (by simp)]
      rw [dg, mul_sum]; exact sum_congr rfl fun _ _ => by simp
    have e3 : (∑ i, ∑ j, if j = x then u * (if G.Adj x i then 1 else 0) else 0) = u * dg G x := by
      rw [sum_comm, sum_eq_single x (by intro b _ hb; simp [hb]) (by simp)]
      rw [dg, mul_sum]; exact sum_congr rfl fun _ _ => by simp
    rw [e2, e3]; ring
  omega

theorem ne_le_half {s : ℕ} (T : SimpleGraph (Fin s)) : (ne T : ℝ) ≤ s * (s - 1) / 2 := by
  have h : ne T ≤ s.choose 2 := by
    simpa [ne] using T.card_edgeFinset_le_card_choose_two
  rw [← Nat.cast_choose_two]; exact_mod_cast h

end graph

namespace Sys

/-- The number of triples through the noncenter `x`. -/
noncomputable def dH {s m : ℕ} (S : Sys (Fin s) (Fin m)) (x : Fin m) : ℕ :=
  ∑ a, dg (S.G a) x + ne (S.D x)

/-- The number of triples with exactly two centers. -/
noncomputable def dbl {s m : ℕ} (S : Sys (Fin s) (Fin m)) : ℕ := ∑ x, ne (S.D x)

/-- Blow-up: the noncenter `i` is replaced by `x i` copies. -/
def blow {A B : Type*} (S : Sys A B) (x : B → ℕ) : Sys A (Σ i, Fin (x i)) := S.pull Sigma.fst

theorem free_blow {A B : Type*} {S : Sys A B} {q : ℕ} (hq : 1 ≤ q) (hS : S.Free q) (x : B → ℕ) :
    (S.blow x).Free q := free_pull hq hS _

/-- An extremal covered system. -/
structure Ext {s m : ℕ} (S : Sys (Fin s) (Fin m)) (q : ℕ) : Prop where
  free : S.Free q
  val_eq : S.val = E s q m

theorem Ext.le {s m q : ℕ} {S : Sys (Fin s) (Fin m)} (hS : S.Ext q) (hq : 1 ≤ q)
    {T : Sys (Fin s) (Fin m)} (hT : T.Free q) : T.val ≤ S.val := by
  rw [hS.val_eq]; exact T.val_le_E' hq hT (by simp) (by simp)

theorem val_update {s m : ℕ} (S : Sys (Fin s) (Fin m)) (x y : Fin m) :
    (S.pull (Function.update id x y)).val + S.dH x +
      ∑ a, (if (S.G a).Adj x y then 1 else 0) = S.val + S.dH y := by
  have h1 : ∑ a, (ne ((S.G a).comap (Function.update id x y)) + dg (S.G a) x +
      if (S.G a).Adj x y then 1 else 0) = ∑ a, (ne (S.G a) + dg (S.G a) y) :=
    sum_congr rfl fun a _ => ne_update _
  simp only [sum_add_distrib] at h1
  have h2 : ∑ z, ne (S.D (Function.update id x y z)) + ne (S.D x) =
      ∑ z, ne (S.D z) + ne (S.D y) := by
    rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase (a := x) _ (fun z => ne (S.D z)) (mem_univ x)]
    rw [sum_congr rfl (g := fun z => ne (S.D z)) (fun z hz => by
      rw [Function.update_of_ne (ne_of_mem_erase hz)]; rfl)]
    simp only [Function.update_self]
    ring
  rw [val_pull, val, dH, dH]
  omega

theorem Ext.dH_le {s m q : ℕ} {S : Sys (Fin s) (Fin m)} (hS : S.Ext q) (hq : 1 ≤ q)
    (x y : Fin m) : S.dH y ≤ S.dH x + s := by
  by_cases hxy : x = y
  · subst hxy; omega
  have h1 := S.val_update x y
  have h2 := hS.le hq (free_pull hq hS.free (Function.update id x y))
  have h3 : ∑ a : Fin s, (if (S.G a).Adj x y then 1 else 0) ≤ s := by
    refine (sum_le_sum (g := fun _ => 1) fun a _ => ?_).trans (by simp)
    split_ifs <;> simp
  omega

/-- Defect of the link of `a` from the Turán density. -/
noncomputable def eps {s m : ℕ} (S : Sys (Fin s) (Fin m)) (q : ℕ) (a : Fin s) : ℝ :=
  lam q * m ^ 2 / 2 - ne (S.G a)

/-- The total defect. -/
noncomputable def W {s m : ℕ} (S : Sys (Fin s) (Fin m)) (q : ℕ) : ℝ := ∑ a, S.eps q a

variable {s m q : ℕ} {S : Sys (Fin s) (Fin m)}

theorem eps_nonneg (hq : 1 ≤ q) (hS : S.Free q) (a : Fin s) : 0 ≤ S.eps q a := by
  have h1 := ne_le_turan (free_G hS a)
  rw [Fintype.card_fin] at h1
  have h2 := turanNumber_le_real hq m
  have h3 : (ne (S.G a) : ℝ) ≤ SimpleGraph.turanNumber m q := by exact_mod_cast h1
  rw [eps]; linarith

theorem W_nonneg (hq : 1 ≤ q) (hS : S.Free q) : 0 ≤ S.W q :=
  sum_nonneg fun a _ => eps_nonneg hq hS a

theorem val_real (S : Sys (Fin s) (Fin m)) (q : ℕ) :
    (S.val : ℝ) = s * (lam q * m ^ 2 / 2) - S.W q + S.dbl + S.C.card := by
  have : S.W q = s * (lam q * m ^ 2 / 2) - ∑ a, (ne (S.G a) : ℝ) := by
    simp [W, eps, sum_sub_distrib]
  rw [this, val, dbl]; push_cast; ring

theorem card_C_le (S : Sys (Fin s) (Fin m)) : (S.C.card : ℝ) ≤ s.choose 3 := by
  have : S.C ⊆ powersetCard 3 univ := fun e he => mem_powersetCard.2 ⟨subset_univ _, S.hC e he⟩
  have := card_le_card this
  rw [card_powersetCard, card_univ, Fintype.card_fin] at this
  exact_mod_cast this

theorem choose_three_le (s : ℕ) : ((s.choose 3 : ℕ) : ℝ) ≤ s ^ 3 / 6 := by
  have := Nat.choose_le_pow_div (α := ℝ) 3 s
  simpa [Nat.factorial] using this

theorem dbl_le (S : Sys (Fin s) (Fin m)) : (S.dbl : ℝ) ≤ m * (s * (s - 1) / 2) := by
  rw [dbl]; push_cast
  refine (sum_le_sum fun x _ => ne_le_half (S.D x)).trans ?_
  simp

theorem Ext.W_le_dbl (hS : S.Ext q) (hq : 2 ≤ q) :
    S.W q ≤ S.dbl + S.C.card + s * q / 8 := by
  have h1 : (s * SimpleGraph.turanNumber m q : ℝ) ≤ S.val := by
    rw [hS.val_eq]; exact_mod_cast turan_le_E s m hq
  have h2 := le_turanNumber_real (by omega : 1 ≤ q) m
  have h3 : (s : ℝ) * (lam q * m ^ 2 / 2 - q / 8) ≤ s * SimpleGraph.turanNumber m q :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [val_real S q] at h1
  linarith

/-- Averaging the exchange inequality. -/
theorem Ext.dH_ge (hS : S.Ext q) (hq : 1 ≤ q) (hm : 0 < m) (x : Fin m) :
    s * lam q * m - 2 * S.W q / m - s ≤ S.dH x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∑ y, S.dH y ≤ m * (S.dH x + s) := by
    refine (sum_le_sum fun y _ => hS.dH_le hq x y).trans ?_
    simp
  have h2 : 2 * ∑ a, ne (S.G a) ≤ ∑ y, S.dH y := by
    simp only [dH, sum_add_distrib]
    rw [sum_comm]
    simp_rw [sum_dg]
    rw [mul_sum]; omega
  have h3 : (2 * ∑ a, (ne (S.G a) : ℝ)) ≤ m * (S.dH x + s) := by exact_mod_cast h2.trans h1
  have h4 : S.W q = s * (lam q * m ^ 2 / 2) - ∑ a, (ne (S.G a) : ℝ) := by
    simp [W, eps, sum_sub_distrib]
  have h5 : m * (s * lam q * m - 2 * S.W q / m - s) = 2 * (∑ a, (ne (S.G a) : ℝ)) - m * s := by
    rw [h4]; field_simp; ring
  have h6 : m * (s * lam q * m - 2 * S.W q / m - s) ≤ m * (S.dH x : ℝ) := by rw [h5]; linarith
  exact le_of_mul_le_mul_left h6 hm'

theorem dg_le (hq : 2 ≤ q) (hS : S.Free q) (a : Fin s) (x : Fin m) :
    (dg (S.G a) x : ℝ) ≤ lam q * m + 2 * √(S.eps q a + 1) := by
  have he := eps_nonneg (by omega) hS a
  set r := √(S.eps q a + 1) with hr
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 (by linarith)
  have hr2 : r ^ 2 = S.eps q a + 1 := Real.sq_sqrt (by linarith)
  let u := ⌈r⌉₊
  have hu1 : r ≤ u := Nat.le_ceil r
  have hu2 : (u : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
  have h1 := clone_bound (S.G a) (free_G hS a) x u
  rw [Fintype.card_fin] at h1
  have h2 := turanNumber_le_real (by omega : 1 ≤ q) (m + u)
  have h3 : (ne (S.G a) + u * dg (S.G a) x : ℝ) ≤ lam q * (m + u) ^ 2 / 2 := by
    refine le_trans ?_ (h2.trans (le_of_eq (by push_cast; ring)))
    exact_mod_cast h1
  have h4 : (u : ℝ) * dg (S.G a) x ≤ S.eps q a + lam q * m * u + lam q * u ^ 2 / 2 := by
    rw [eps]; linarith
  have hu0 : (0 : ℝ) < u := by linarith
  have h5 : lam q * (u : ℝ) ^ 2 / 2 ≤ u * r := by
    have := lam_le_one q
    have h6 : (u : ℝ) ^ 2 / 2 ≤ u * r := by nlinarith
    have h7 : lam q * (u : ℝ) ^ 2 ≤ 1 * (u : ℝ) ^ 2 := by gcongr
    linarith
  have h6 : S.eps q a ≤ u * r := by nlinarith
  refine le_of_mul_le_mul_left ?_ hu0
  nlinarith

end Sys

end FullStarMatching
