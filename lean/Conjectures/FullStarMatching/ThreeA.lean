import Conjectures.FullStarMatching.Degree

/-!
# Three leaves: where triples with two centers can occur

Section 4 of the written proof up to the pointwise estimate (16), for `q = 2` and `m ≥ 100 s ^ 3`.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Sys

variable {s m : ℕ} {S : Sys (Fin s) (Fin m)}

/-- The noncenters that form a triple with `a` and `c`. -/
noncomputable def Sac (S : Sys (Fin s) (Fin m)) (a c : Fin s) : Finset (Fin m) :=
  univ.filter fun x => (S.D x).Adj a c

theorem two_mul_dbl (S : Sys (Fin s) (Fin m)) : 2 * S.dbl = ∑ a, ∑ c, (S.Sac a c).card := by
  rw [dbl, mul_sum]
  simp_rw [two_mul_ne, Sac, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

theorem sac_self (a : Fin s) : S.Sac a a = ∅ := by
  ext x; simp [Sac]

theorem no_triangle {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3) {x y z : V}
    (h1 : G.Adj x y) (h2 : G.Adj x z) (h3 : G.Adj y z) : False :=
  hG {x, y, z} (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)

theorem sac_indep (hS : S.Free 2) {a c : Fin s} {x y : Fin m} (hx : x ∈ S.Sac a c)
    (hy : y ∈ S.Sac a c) : ¬ (S.G a).Adj x y := by
  intro h
  have h1 := (mem_filter.1 hx).2
  have h2 := (mem_filter.1 hy).2
  exact no_triangle (hS.1 a) (x := .inl c) (y := .inr x) (z := .inr y) h1 h2 h

theorem sac_disjoint (hS : S.Free 2) {a c : Fin s} {x y : Fin m} (hx : x ∈ S.Sac a c)
    (h1 : (S.G a).Adj x y) (h2 : (S.G c).Adj x y) : False :=
  no_triangle (hS.2 x) (x := .inl a) (y := .inl c) (z := .inr y) (mem_filter.1 hx).2 h1 h2

theorem mem_sac_comm {a c : Fin s} {x : Fin m} (hx : x ∈ S.Sac a c) : x ∈ S.Sac c a :=
  mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.symm⟩

/-- Edge count off an independent set. -/
theorem ne_split {B : Type*} [Fintype B] [DecidableEq B] (G : SimpleGraph B) (T : Finset B)
    (hT : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) :
    ne G = ne (G.comap (Subtype.val : {x // x ∉ T} → B)) + ∑ x ∈ T, dg G x := by
  have h1 := two_mul_ne G
  have h2 := two_mul_ne_of (G.comap (Subtype.val : {x // x ∉ T} → B))
    (fun x y => G.Adj x.1 y.1) fun _ _ => Iff.rfl
  have e : ∀ f : B → ℕ, ∑ x, f x = ∑ x ∈ T, f x + ∑ x : {x // x ∉ T}, f x := by
    intro f
    rw [← sum_add_sum_compl T, ← Finset.sum_subtype Tᶜ (by simp)]
  have h3 : ∑ x ∈ T, dg G x = ∑ x ∈ T, ∑ y : {x // x ∉ T}, if G.Adj x y then 1 else 0 := by
    refine sum_congr rfl fun x hx => ?_
    rw [dg, e]
    rw [sum_eq_zero fun y hy => ite_eq_right (hT x hx y hy), zero_add]
  have h4 : (∑ x : {x // x ∉ T}, ∑ y ∈ T, if G.Adj x.1 y then 1 else 0) = ∑ x ∈ T, dg G x := by
    rw [h3, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm]
  rw [e] at h1
  have h5 : (∑ x : {x // x ∉ T}, ∑ y, if G.Adj x.1 y then 1 else 0) =
      ∑ x ∈ T, dg G x + 2 * ne (G.comap (Subtype.val : {x // x ∉ T} → B)) := by
    rw [sum_congr rfl fun x _ => e _, sum_add_distrib, h4, h2]
  rw [h5] at h1
  change 2 * ne G = ∑ x ∈ T, dg G x + _ at h1
  omega

/-- The key estimate `|S_{ac}|² ≤ 2 (ε_a + ε_c)`. -/
theorem sac_sq_le (hS : S.Free 2) (a c : Fin s) :
    ((S.Sac a c).card : ℝ) ^ 2 ≤ 2 * (S.eps 2 a + S.eps 2 c) := by
  set T := S.Sac a c with hT
  have h1 := ne_split (S.G a) T fun x hx y hy => sac_indep hS hx hy
  have h2 := ne_split (S.G c) T fun x hx y hy =>
    sac_indep hS (mem_sac_comm hx) (mem_sac_comm hy)
  have hcard : Fintype.card {x // x ∉ T} = m - T.card := by
    rw [Fintype.card_subtype_compl]; simp
  have hle : T.card ≤ m := by simpa using card_le_univ T
  have h3 : ∀ a, (ne ((S.G a).comap (Subtype.val : {x // x ∉ T} → Fin m)) : ℝ) ≤
      (m - T.card) ^ 2 / 4 := by
    intro a
    have h := ne_le_turan (cliqueFree_comap (free_G hS a) (Subtype.val : {x // x ∉ T} → Fin m))
    rw [hcard] at h
    have h' := turanNumber_le_real (by norm_num : 1 ≤ 2) (m - T.card)
    have h'' : (ne ((S.G a).comap (Subtype.val : {x // x ∉ T} → Fin m)) : ℝ) ≤
      SimpleGraph.turanNumber (m - T.card) 2 := by exact_mod_cast h
    rw [Nat.cast_sub hle, lam] at h'
    norm_num at h'
    linarith
  have h4 : ∀ x ∈ T, dg (S.G a) x + dg (S.G c) x + T.card ≤ m := by
    intro x hx
    rw [dg, dg, ← sum_add_distrib, card_eq_sum_ones, ← sum_filter_add_sum_filter_not univ (· ∈ T)]
    rw [sum_eq_zero (s := univ.filter (· ∈ T)) (fun y hy => by
      have hy := (mem_filter.1 hy).2
      rw [ite_eq_right (sac_indep hS hx hy),
        ite_eq_right (sac_indep hS (mem_sac_comm hx) (mem_sac_comm hy)), add_zero]), zero_add]
    calc _ ≤ ∑ _x ∈ univ.filter (· ∉ T), 1 + ∑ x ∈ T, 1 := by
          refine Nat.add_le_add_right (sum_le_sum fun y _ => ?_) _
          have := sac_disjoint (y := y) hS hx
          split_ifs <;> simp_all
      _ = (univ : Finset (Fin m)).card := by
          have e1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (· ∈ T)
          have e2 : univ.filter (· ∈ T) = T := by ext; simp
          rw [e2] at e1
          rw [← card_eq_sum_ones, ← card_eq_sum_ones, ← e1, add_comm]
      _ = m := by simp
  have h5 : ((∑ x ∈ T, dg (S.G a) x : ℕ) : ℝ) + (∑ x ∈ T, dg (S.G c) x : ℕ) ≤
      T.card * (m - T.card) := by
    rw [← Nat.cast_add, ← sum_add_distrib, Nat.cast_sum, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    have := h4 x hx
    have h6 : (dg (S.G a) x + dg (S.G c) x + T.card : ℝ) ≤ m := by exact_mod_cast this
    push_cast; linarith
  have h6 := h3 a
  have h7 := h3 c
  have h8 : lam 2 = 1 / 2 := by rw [lam]; norm_num
  have h1' : (ne (S.G a) : ℝ) = ne ((S.G a).comap (Subtype.val : {x // x ∉ T} → Fin m)) +
    (∑ x ∈ T, dg (S.G a) x : ℕ) := by exact_mod_cast h1
  have h2' : (ne (S.G c) : ℝ) = ne ((S.G c).comap (Subtype.val : {x // x ∉ T} → Fin m)) +
    (∑ x ∈ T, dg (S.G c) x : ℕ) := by exact_mod_cast h2
  rw [eps, eps, h1', h2', h8]
  linarith

theorem dbl_le_W (hS : S.Free 2) (hs : 1 ≤ s) : 2 * (S.dbl : ℝ) ≤ s ^ 3 + S.W 2 := by
  have hW := W_nonneg (by norm_num) hS
  rcases Nat.lt_or_ge s 2 with h | h
  · have : s = 1 := by omega
    have h2 := S.dbl_le
    have h3 : (s : ℝ) = 1 := by exact_mod_cast this
    rw [h3] at h2 ⊢
    norm_num at h2 ⊢
    rw [h2]; norm_num; linarith
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast h
  have h1 : ∀ a c, 2 * (s - 1 : ℝ) * ((S.Sac a c).card : ℝ) ≤
      if a = c then 0 else 2 * (s - 1) ^ 2 + S.eps 2 a + S.eps 2 c := by
    intro a c
    split_ifs with hac
    · subst hac; rw [sac_self]; simp
    · have := sac_sq_le hS a c
      nlinarith [sq_nonneg (2 * (s - 1 : ℝ) - (S.Sac a c).card)]
  have h2 : 2 * (s - 1 : ℝ) * (2 * S.dbl) ≤ 2 * (s - 1) ^ 2 * (s * (s - 1)) + 2 * (s - 1) * S.W 2 := by
    have e : (2 * S.dbl : ℝ) = ∑ a, ∑ c, ((S.Sac a c).card : ℝ) := by exact_mod_cast S.two_mul_dbl
    rw [e, mul_sum]
    simp_rw [mul_sum]
    refine (sum_le_sum fun a _ => sum_le_sum fun c _ => h1 a c).trans (le_of_eq ?_)
    have h3 : ∀ a c : Fin s, (if a = c then (0 : ℝ) else 2 * (s - 1) ^ 2 + S.eps 2 a + S.eps 2 c) =
        (2 * (s - 1) ^ 2 + S.eps 2 a + S.eps 2 c) -
          if a = c then 2 * (s - 1 : ℝ) ^ 2 + S.eps 2 a + S.eps 2 c else 0 := by
      intro a c; split_ifs <;> ring
    simp_rw [h3, sum_sub_distrib, sum_ite_eq, sum_add_distrib]
    simp only [mem_univ, ite_true, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum]
    rw [W]; ring
  have h3 : (0 : ℝ) < 2 * (s - 1) := by linarith
  have h4 : 2 * (S.dbl : ℝ) ≤ s * (s - 1) ^ 2 + S.W 2 := by
    refine le_of_mul_le_mul_left ?_ h3
    refine h2.trans (le_of_eq (by ring))
  nlinarith

theorem Ext.W_le_two (hS : S.Ext 2) (hs : 1 ≤ s) : S.W 2 ≤ 2 * s ^ 3 := by
  have h1 := hS.W_le_dbl le_rfl
  have h2 := dbl_le_W hS.free hs
  have h3 := S.card_C_le
  have h4 := choose_three_le s
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h5 : (s : ℝ) ≤ s ^ 3 := by nlinarith [sq_nonneg ((s : ℝ) - 1), pow_pos (by linarith : (0:ℝ) < s) 2]
  push_cast at h1
  linarith

theorem Ext.dbl_le_two (hS : S.Ext 2) (hs : 1 ≤ s) : (S.dbl : ℝ) ≤ 3 / 2 * s ^ 3 := by
  have h1 := hS.W_le_two hs
  have h2 := dbl_le_W hS.free hs
  linarith

theorem Ext.exists_proper_two (hS : S.Ext 2) (hs : 1 ≤ s) (hm : 100 * s ^ 3 ≤ m) :
    ∃ c : Fin s → Fin m → Fin 2, S.Proper c := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hm' : (100 * s ^ 3 : ℝ) ≤ m := by exact_mod_cast hm
  have hs3 : (s : ℝ) ^ 2 ≤ s ^ 3 := by nlinarith [sq_nonneg (s : ℝ)]
  have hs1 : (1 : ℝ) ≤ s ^ 2 := by nlinarith
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hW := hS.W_le_two hs
  have hW0 := W_nonneg (by norm_num) hS.free
  refine exists_proper le_rfl hm0 hS.free fun a x => ?_
  have h1 := hS.dg_ge le_rfl hm0 (by nlinarith) a x
  have h2 : √(s * (S.W 2 + s)) ≤ 2 * s ^ 2 := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : s * (S.W 2 + s) ≤ s * (2 * s ^ 3 + s) := by gcongr
    nlinarith
  rw [show lam 2 = 1 / 2 by rw [lam]; norm_num] at h1
  push_cast
  linarith

/-- The estimate (16). -/
theorem Ext.wx_le_two (hS : S.Ext 2) (hs : 1 ≤ s) (hm : 100 * s ^ 3 ≤ m)
    {c : Fin s → Fin m → Fin 2} (hc : S.Proper c) (x : Fin m) : (S.wx c x : ℝ) ≤ 4 * s ^ 2 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hm' : (100 * s ^ 3 : ℝ) ≤ m := by exact_mod_cast hm
  have hs3 : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ hs'
  have hm1 : (0 : ℝ) < m := by linarith
  have hm0 : 0 < m := by exact_mod_cast hm1
  have hW := hS.W_le_two hs
  have h1 := hS.wx_le (by norm_num) hm0 hc x
  have h2 : 2 * S.W 2 / m ≤ 1 / 10 := by
    rw [div_le_iff₀ hm1]; linarith
  -- both parts deviate by the same amount
  have h3 : ∀ a, dev (c a) (c a x) ^ 2 * 2 = ∑ j, dev (c a) j ^ 2 := by
    intro a
    have := sum_dev (by norm_num : 1 ≤ 2) (c a)
    rw [Fin.sum_univ_two] at this ⊢
    have h0 : dev (c a) 1 = - dev (c a) 0 := by linarith
    generalize c a x = i
    fin_cases i
    · simp [h0]; ring
    · simp [h0]; ring
  have h4 := W_eq (by norm_num) hc
  have h5 : (0 : ℝ) ≤ ∑ x, (S.wx c x : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h6 : -∑ a, dev (c a) (c a x) ≤ 3 / 2 * s ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [neg_sq]
    refine (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin s)))).trans ?_
    rw [card_univ, Fintype.card_fin]
    have : ∑ a, dev (c a) (c a x) ^ 2 = dev2 c / 2 := by
      rw [dev2, div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun a _ => by rw [← h3 a]; ring
    rw [this]
    have : dev2 c / 2 ≤ 2 * s ^ 3 := by linarith
    calc (s : ℝ) * (dev2 c / 2) ≤ s * (2 * s ^ 3) := by gcongr
      _ ≤ _ := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ s) 4]
  have h7 := hS.sum_dg_ge (by norm_num) hm0 x
  rw [wx_eq hc]
  nlinarith

theorem abs_dev_two_le (hS : S.Ext 2) (hs : 1 ≤ s) {c : Fin s → Fin m → Fin 2} (hc : S.Proper c)
    (a : Fin s) (j : Fin 2) : dev (c a) j ^ 2 ≤ 2 * s ^ 3 := by
  have hW := hS.W_le_two hs
  have h4 := W_eq (by norm_num) hc
  have h5 : (0 : ℝ) ≤ ∑ x, (S.wx c x : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h6 : dev (c a) j ^ 2 * 2 = ∑ j, dev (c a) j ^ 2 := by
    have := sum_dev (by norm_num : 1 ≤ 2) (c a)
    rw [Fin.sum_univ_two] at this ⊢
    have h0 : dev (c a) 1 = - dev (c a) 0 := by linarith
    fin_cases j
    · simp [h0]; ring
    · simp [h0]; ring
  have h7 : ∑ j, dev (c a) j ^ 2 ≤ dev2 c :=
    single_le_sum (f := fun a => ∑ j, dev (c a) j ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a)
  linarith

end Sys

end FullStarMatching
