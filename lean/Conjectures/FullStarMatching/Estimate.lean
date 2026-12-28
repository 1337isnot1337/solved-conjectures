import Conjectures.FullStarMatching.WordSys

/-!
# Polynomial error bounds

Section 5 of the written proof through the bound `W ≤ 16 s ^ 5 q ^ 4`: for `m ≥ 400 s ^ 3 q ^ 4`
every center link of an extremal covered system is `q`-partite, few cross pairs are missing, and
the doubles are at most `ρ m` plus a controlled error.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Sys

variable {s m q : ℕ} {S : Sys (Fin s) (Fin m)}

theorem real_facts (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 400 * s ^ 3 * q ^ 4 ≤ m) :
    (1 : ℝ) ≤ s ∧ (2 : ℝ) ≤ q ∧ (400 * s ^ 3 * q ^ 4 : ℝ) ≤ m ∧ (0 : ℝ) < m ∧
      (400 * s ^ 3 : ℝ) ≤ m ∧ (q : ℝ) ≤ m := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hm' : (400 * s ^ 3 * q ^ 4 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ hs'
  have h2 : (1 : ℝ) ≤ q ^ 4 := one_le_pow₀ (by linarith)
  have h3 : (400 * s ^ 3 : ℝ) ≤ m := le_trans (by nlinarith) hm'
  have h4 : (q : ℝ) ≤ q ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have h5 : (q : ℝ) ^ 4 ≤ s ^ 3 * q ^ 4 := by nlinarith
  refine ⟨hs', hq', hm', by linarith, h3, ?_⟩
  nlinarith

theorem Ext.W_le (hS : S.Ext q) (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 400 * s ^ 3 * q ^ 4 ≤ m) :
    S.W q ≤ s ^ 2 * m := by
  obtain ⟨hs', hq', hm', hm0, hm3, hqm⟩ := real_facts hs hq hm
  have h1 := hS.W_le_dbl hq
  have h2 := S.dbl_le
  have h3 := S.card_C_le
  have h4 := choose_three_le s
  have h5 : (s : ℝ) * q ≤ s * m := by gcongr
  have h6 : (s : ℝ) * 1 ≤ s ^ 2 := by nlinarith
  have h7 : (s : ℝ) * m ≤ s ^ 2 * m := by nlinarith
  nlinarith

theorem Ext.partite (hS : S.Ext q) (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 400 * s ^ 3 * q ^ 4 ≤ m) :
    ∃ c : Fin s → Fin m → Fin q, S.Proper c := by
  obtain ⟨hs', hq', hm', hm0, hm3, hqm⟩ := real_facts hs hq hm
  have hm0' : 0 < m := by exact_mod_cast hm0
  have hW := hS.W_le hs hq hm
  have hW0 := W_nonneg (by omega) hS.free
  refine exists_proper hq hm0' hS.free fun a x => ?_
  have h1 := hS.dg_ge hq hm0' hW a x
  -- the error is at most `m / (3 q ^ 2)`
  have h2 : 2 * √(s * (S.W q + s)) ≤ 21 / 10 * (m / (20 * q ^ 2)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 21 / 10 * (m / (20 * q ^ 2)))]
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq]; norm_num, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have h3 : s * (S.W q + s) ≤ 11 / 10 * (s ^ 3 * m) := by
      have : (s : ℝ) * s ≤ 1 / 10 * (s ^ 3 * m) := by
        have e1 : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ hs'
        have e2 : (s : ℝ) ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ hs' (by norm_num)
        have e3 : (s : ℝ) ^ 3 * 400 ≤ s ^ 3 * m := by gcongr; linarith
        linarith [sq (s : ℝ)]
      nlinarith
    have h4 : (s : ℝ) ^ 3 * m ≤ m ^ 2 / (400 * q ^ 4) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h5 : (21 / 10 * ((m : ℝ) / (20 * q ^ 2))) ^ 2 = 441 / 100 * (m ^ 2 / (400 * q ^ 4)) := by
      field_simp; ring
    have h6 : (0 : ℝ) ≤ m ^ 2 / (400 * q ^ 4) := by positivity
    rw [h5]; linarith
  have h3 : 3 * (s : ℝ) ^ 2 ≤ 3 / 20 * (m / (20 * q ^ 2)) := by
    have : (s : ℝ) ^ 2 ≤ 1 / 20 * (m / (20 * q ^ 2)) := by
      rw [show (1 : ℝ) / 20 * (m / (20 * q ^ 2)) = m / (400 * q ^ 2) by field_simp; ring,
        le_div_iff₀ (by positivity)]
      refine le_trans ?_ hm'
      have h5 : (s : ℝ) ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ hs' (by norm_num)
      have h6 : (q : ℝ) ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc (s : ℝ) ^ 2 * (400 * q ^ 2) = 400 * s ^ 2 * q ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith
  have h4 : (m : ℝ) / (20 * q ^ 2) = m / q / (20 * q) := by field_simp
  set u : ℝ := m / q with hu
  have hu0 : 0 < u := by positivity
  have hmu : (m : ℝ) = u * q := by rw [hu]; field_simp
  have h5 : lam q * m = u * q - u := by rw [lam, hmu]; field_simp
  have h6 : (m : ℝ) / (20 * q ^ 2) * (20 * q) = u := by rw [h4]; field_simp
  set e : ℝ := m / (20 * q ^ 2) with he
  have he0 : 0 < e := by positivity
  have h7 : u * q - u - 9 / 4 * e ≤ dg (S.G a) x := by rw [← h5]; linarith
  rw [hmu]
  have h8 : 0 < 3 * (q : ℝ) - 1 := by linarith
  have h9 := mul_le_mul_of_nonneg_right h7 h8.le
  nlinarith

/-- The uniform bound `R` of (20). -/
noncomputable def RR (S : Sys (Fin s) (Fin m)) (q : ℕ) : ℝ := 3 * s ^ 2 + √(2 * s * S.W q)

theorem RR_nonneg (S : Sys (Fin s) (Fin m)) (q : ℕ) : 0 ≤ S.RR q :=
  add_nonneg (by positivity) (Real.sqrt_nonneg _)

theorem dev2_le (hq : 1 ≤ q) {c : Fin s → Fin m → Fin q} (hc : S.Proper c) :
    dev2 c ≤ 2 * S.W q := by
  have h4 := W_eq hq hc
  have h5 : (0 : ℝ) ≤ ∑ x, (S.wx c x : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

theorem sum_wx_le (hq : 1 ≤ q) {c : Fin s → Fin m → Fin q} (hc : S.Proper c) :
    ∑ x, (S.wx c x : ℝ) ≤ 2 * S.W q := by
  have h4 := W_eq hq hc
  have h5 := dev2_nonneg c
  linarith

/-- Equation (20). -/
theorem Ext.wx_le_RR (hS : S.Ext q) (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 400 * s ^ 3 * q ^ 4 ≤ m)
    {c : Fin s → Fin m → Fin q} (hc : S.Proper c) (x : Fin m) : (S.wx c x : ℝ) ≤ S.RR q := by
  obtain ⟨hs', hq', hm', hm0, hm3, hqm⟩ := real_facts hs hq hm
  have h1 := hS.wx_le (by omega) (by exact_mod_cast hm0) hc x
  have h2 : 2 * S.W q / m ≤ 2 * s ^ 2 := by
    rw [div_le_iff₀ hm0]; have := hS.W_le hs hq hm; linarith
  have h3 : √(s * dev2 c) ≤ √(2 * s * S.W q) := by
    apply Real.sqrt_le_sqrt
    have := dev2_le (by omega) hc
    nlinarith
  rw [RR]; nlinarith

theorem dev_le_RR (hq : 1 ≤ q) (hs : 1 ≤ s) {c : Fin s → Fin m → Fin q} (hc : S.Proper c) :
    √(dev2 c) ≤ S.RR q := by
  have h1 := dev2_le hq hc
  have h2 := dev2_nonneg c
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h3 : √(dev2 c) ≤ √(2 * s * S.W q) := Real.sqrt_le_sqrt (by nlinarith)
  rw [RR]; nlinarith [sq_nonneg (s : ℝ)]

/-- Some part at `a` contains few noncenters of `S_{ac}`. -/
theorem exists_letter (hS : S.Free q) {c : Fin s → Fin m → Fin q} (hm : 0 < m)
    {R : ℝ} (hR : 0 ≤ R) (hw : ∀ x, (S.wx c x : ℝ) ≤ R) (a d : Fin s) :
    ∃ j, (((S.Sac a d).filter fun x => c a x = j).card : ℝ) ≤ ((q : ℝ) - 1) * R := by
  by_contra! hno
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨y, hy⟩ := greedy (G := S.G a) (c := c a) hR
    (fun x => le_trans (by exact_mod_cast miss_le_wx c a x) (hw x))
    (fun j => (S.Sac a d).filter fun x => c a x = j) univ
    (fun j _ x hx => (mem_filter.1 hx).2) (fun j _ => hno j)
  have hyc : ∀ j, c a (y j) = j := fun j => (mem_filter.1 (hy j (mem_univ j)).1).2
  have hyS : ∀ j, (S.D (y j)).Adj a d := fun j =>
    (mem_filter.1 (mem_filter.1 (hy j (mem_univ j)).1).1).2
  have hinj : Function.Injective fun j => (Sum.inr (y j) : Fin s ⊕ Fin m) := by
    intro i j h
    have h' : y i = y j := Sum.inr_injective h
    rw [← hyc i, ← hyc j, h']
  refine hS.1 a (insert (.inl d) (univ.image fun j => (Sum.inr (y j) : Fin s ⊕ Fin m))) ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [coe_insert, coe_image, coe_univ, Set.image_univ, Set.mem_insert_iff,
      Set.mem_range] at hu hv
    rcases hu with rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | ⟨j, rfl⟩
    · exact absurd rfl huv
    · exact hyS j
    · exact hyS i
    · exact (hy j (mem_univ j)).2 i (mem_univ i) (fun h => huv (by rw [h]))
  · rw [card_insert_of_notMem (by simp), card_image_of_injective _ hinj]
    simp

/-- The common part of `x` at two centers. -/
noncomputable def inter (c : Fin s → Fin m → Fin q) (a d : Fin s) (x : Fin m) : ℕ :=
  (univ.filter fun y => c a y = c a x ∧ c d y = c d x).card

/-- A `q`-clique of centers at `x` forces small common parts. -/
theorem inter_le_of_clique (hS : S.Free q) (hq : 2 ≤ q) {c : Fin s → Fin m → Fin q}
    {x : Fin m} {K : Finset (Fin s)} (hK : (S.D x).IsNClique q K) {a d : Fin s} (ha : a ∈ K)
    (hd : d ∈ K) (had : a ≠ d) :
    (inter c a d x : ℝ) ≤ S.wx c x + √(s * dev2 c) := by
  -- a noncenter outside all these parts misses `x` at some center of the clique
  have h1 : (univ.filter fun y => ∀ b ∈ K, c b x ≠ c b y).card ≤ S.wx c x := by
    calc _ ≤ (K.biUnion fun b => univ.filter fun y => c b x ≠ c b y ∧ ¬ (S.G b).Adj x y).card := by
          refine card_le_card fun y hy => ?_
          have hy := (mem_filter.1 hy).2
          by_contra hno
          simp only [mem_biUnion, mem_filter, mem_univ, true_and, not_exists, not_and, not_not] at hno
          refine hS.2 x (insert (.inr y) (K.map ⟨Sum.inl, Sum.inl_injective⟩)) ⟨?_, ?_⟩
          · intro u hu v hv huv
            simp only [coe_insert, coe_map, Function.Embedding.coeFn_mk, Set.mem_insert_iff,
              Set.mem_image, mem_coe] at hu hv
            rcases hu with rfl | ⟨b, hb, rfl⟩ <;> rcases hv with rfl | ⟨e, he, rfl⟩
            · exact absurd rfl huv
            · exact hno e he (hy e he)
            · exact hno b hb (hy b hb)
            · exact hK.isClique hb he (fun h => huv (by rw [h]))
          · rw [card_insert_of_notMem (by simp), card_map, hK.card_eq]
      _ ≤ ∑ b ∈ K, miss (S.G b) (c b) x := card_biUnion_le
      _ ≤ S.wx c x := sum_le_sum_of_subset (subset_univ _)
  let P : Fin s → Finset (Fin m) := fun b => univ.filter fun y => c b y = c b x
  have hP : ∀ b, (P b).card = sz (c b) (c b x) := fun b => rfl
  have h2 : m + inter c a d x ≤ S.wx c x + ∑ b ∈ K, sz (c b) (c b x) := by
    have h3 : (univ : Finset (Fin m)) ⊆ (univ.filter fun y => ∀ b ∈ K, c b x ≠ c b y) ∪
        ((P a ∪ P d) ∪ ((K.erase a).erase d).biUnion P) := by
      intro y _
      by_cases h : ∀ b ∈ K, c b x ≠ c b y
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · push Not at h
        obtain ⟨b, hb, hbe⟩ := h
        have hyb : y ∈ P b := mem_filter.2 ⟨mem_univ _, hbe.symm⟩
        refine mem_union_right _ ?_
        by_cases hba : b = a
        · subst hba; exact mem_union_left _ (mem_union_left _ hyb)
        by_cases hbd : b = d
        · subst hbd; exact mem_union_left _ (mem_union_right _ hyb)
        · exact mem_union_right _ (mem_biUnion.2 ⟨b, mem_erase.2 ⟨hbd, mem_erase.2 ⟨hba, hb⟩⟩, hyb⟩)
    have h4 := card_le_card h3
    rw [card_univ, Fintype.card_fin] at h4
    have h5 := h4.trans (card_union_le _ _)
    have h6 := card_union_le (P a ∪ P d) (((K.erase a).erase d).biUnion P)
    have h7 := card_union_add_card_inter (P a) (P d)
    have h8 : (P a ∩ P d).card = inter c a d x := by
      rw [inter]; congr 1; ext y; simp [P]
    have h9 : (((K.erase a).erase d).biUnion P).card ≤ ∑ b ∈ (K.erase a).erase d, (P b).card :=
      card_biUnion_le
    have h10 : ∑ b ∈ K, sz (c b) (c b x) = (P a).card + ((P d).card +
        ∑ b ∈ (K.erase a).erase d, (P b).card) := by
      rw [← add_sum_erase _ _ ha, ← add_sum_erase _ _ (mem_erase.2 ⟨had.symm, hd⟩)]
      rfl
    omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h3 : ∑ b ∈ K, (sz (c b) (c b x) : ℝ) = m + ∑ b ∈ K, dev (c b) (c b x) := by
    simp only [dev, sum_sub_distrib, sum_const, hK.card_eq, nsmul_eq_mul, Fintype.card_fin]
    field_simp; ring
  have h4 : ∑ b ∈ K, dev (c b) (c b x) ≤ √(s * dev2 c) := by
    apply Real.le_sqrt_of_sq_le
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    have h5 : (K.card : ℝ) ≤ s := by
      have := card_le_univ K
      rw [Fintype.card_fin] at this; exact_mod_cast this
    have h6 : ∑ b ∈ K, dev (c b) (c b x) ^ 2 ≤ dev2 c := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ K) fun _ _ _ => sq_nonneg _).trans ?_
      exact sum_le_sum fun b _ =>
        single_le_sum (f := fun j => dev (c b) j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
    exact mul_le_mul h5 h6 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have h5 : (m : ℝ) + inter c a d x ≤ S.wx c x + ∑ b ∈ K, (sz (c b) (c b x) : ℝ) := by
    exact_mod_cast h2
  rw [h3] at h5
  linarith

/-- Few noncenters have a small common part at two given centers. -/
theorem card_small_inter (c : Fin s → Fin m → Fin q) (a d : Fin s) {M : ℝ} (hM : 0 ≤ M) :
    ((univ.filter fun x => (inter c a d x : ℝ) ≤ M).card : ℝ) ≤ q ^ 2 * M := by
  rw [card_eq_sum_card_fiberwise (f := fun x => (c a x, c d x)) (t := univ)
    (fun _ _ => mem_univ _)]
  push_cast
  calc _ ≤ ∑ _p : Fin q × Fin q, M := by
        refine sum_le_sum fun p _ => ?_
        rcases ((univ.filter fun x => (inter c a d x : ℝ) ≤ M).filter
          fun x => (c a x, c d x) = p).eq_empty_or_nonempty with h | ⟨x, hx⟩
        · rw [h]; simpa using hM
        · simp only [mem_filter, mem_univ, true_and] at hx
          refine le_trans ?_ hx.1
          rw [inter]
          norm_cast
          refine card_le_card fun y hy => ?_
          simp only [mem_filter, mem_univ, true_and] at hy ⊢
          have := hy.2.trans hx.2.symm
          simpa using this
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Equation (21). -/
theorem Ext.dbl_le_rho (hS : S.Ext q) (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 400 * s ^ 3 * q ^ 4 ≤ m)
    {c : Fin s → Fin m → Fin q} (hc : S.Proper c) :
    (S.dbl : ℝ) ≤ rho s q * m + 2 * s ^ 2 * q ^ 2 * S.RR q := by
  obtain ⟨hs', hq', hm', hm0, hm3, hqm⟩ := real_facts hs hq hm
  have hm0' : 0 < m := by exact_mod_cast hm0
  set R := S.RR q with hR
  have hR0 : 0 ≤ R := RR_nonneg S q
  have hw := fun x => hS.wx_le_RR hs hq hm hc x
  choose b hb using exists_letter hS.free hm0' hR0 hw
  let T : Fin m → SimpleGraph (Fin s) := fun x =>
    { Adj := fun a d => (S.D x).Adj a d ∧ c a x ≠ b a d ∧ c d x ≠ b d a ∧
        2 * R < inter c a d x
      symm := ⟨fun a d h => ⟨h.1.symm, h.2.2.1, h.2.1, by
        have : inter c d a x = inter c a d x := by simp only [inter, and_comm]
        rw [this]; exact h.2.2.2⟩⟩
      loopless := ⟨fun a h => h.1.ne rfl⟩ }
  have hsq : √(s * dev2 c) ≤ R := by
    have h1 := dev2_le (by omega) hc
    have h2 : √(s * dev2 c) ≤ √(2 * s * S.W q) := Real.sqrt_le_sqrt (by nlinarith)
    rw [hR, RR]; nlinarith [sq_nonneg (s : ℝ)]
  have hT : ∀ x, Allowed b (fun a => c a x) (T x) := by
    intro x
    refine ⟨fun a d h => ⟨h.1.ne, h.2.1, h.2.2.1⟩, fun K hK => ?_⟩
    obtain ⟨a, ha, d, hd, had⟩ := one_lt_card.1 (show 1 < K.card by rw [hK.card_eq]; omega)
    have h1 := (hK.isClique ha hd had).2.2.2
    have h2 := inter_le_of_clique (c := c) hS.free hq
      (hK.mono (fun a d h => h.1 : T x ≤ S.D x)) ha hd had
    have := hw x
    linarith
  -- the trimmed graphs
  have hTsum : ∑ x, (ne (T x) : ℝ) ≤ rho s q * m + s * (s - 1) / 2 * q * R := by
    have h1 := family_le_rho hs hq b (fun _ : Fin m => (1 : ℝ)) (fun _ => zero_le_one)
      (fun x a => c a x) T (fun x _ => hT x) (κ := m / q + √(dev2 c))
      (by have := Real.sqrt_nonneg (dev2 c); positivity) (by
        intro a j
        rw [sum_const, nsmul_eq_mul, mul_one]
        have h2 : dev (c a) j ≤ √(dev2 c) := Real.le_sqrt_of_sq_le (dev_sq_le c a j)
        rw [dev, Fintype.card_fin] at h2
        have h3 : (sz (c a) j : ℝ) = (univ.filter fun x => c a x = j).card := rfl
        rw [← h3]; linarith)
    simp only [one_mul] at h1
    refine h1.trans ?_
    have h2 := rho_le_pairs hs hq
    rw [Nat.cast_choose_two] at h2
    have h3 : rho s q ≤ s * (s - 1) / 2 := by
      have := lam_le_one q
      have h4 : (0 : ℝ) ≤ s * (s - 1) / 2 := by nlinarith
      nlinarith
    have h4 := dev_le_RR (by omega) hs hc
    have h5 : q * ((m : ℝ) / q + √(dev2 c)) = m + q * √(dev2 c) := by field_simp
    rw [h5, mul_add]
    have h6 : rho s q * (q * √(dev2 c)) ≤ s * (s - 1) / 2 * (q * R) := by
      have := rho_nonneg hs hq
      gcongr
    linarith
  -- the deleted pairs
  have hdel : (2 * S.dbl : ℝ) ≤ 2 * ∑ x, (ne (T x) : ℝ) +
      s * (s - 1) * (2 * ((q - 1) * R) + q ^ 2 * (2 * R)) := by
    have h1 : ∀ x, (2 * ne (S.D x) : ℝ) ≤ 2 * ne (T x) + ∑ a, ∑ d, if a = d then 0 else
        ((if (S.D x).Adj a d ∧ c a x = b a d then 1 else 0) +
          (if (S.D x).Adj d a ∧ c d x = b d a then 1 else 0) +
          if (inter c a d x : ℝ) ≤ 2 * R then 1 else 0) := by
      intro x
      have e1 : (2 * ne (S.D x) : ℝ) = ∑ a, ∑ d, if (S.D x).Adj a d then 1 else 0 := by
        exact_mod_cast two_mul_ne (S.D x)
      have e2 : (2 * ne (T x) : ℝ) = ∑ a, ∑ d, if (T x).Adj a d then 1 else 0 := by
        exact_mod_cast two_mul_ne_of (T x) (fun a d => (T x).Adj a d) fun _ _ => Iff.rfl
      rw [e1, e2, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun d _ => ?_
      by_cases h : (S.D x).Adj a d
      swap
      · rw [ite_eq_right h]
        split_ifs <;> norm_num
      have hne : a ≠ d := h.ne
      have h' : (S.D x).Adj d a := h.symm
      by_cases ht : (T x).Adj a d
      · simp only [h, ht, hne, h', true_and, ite_true, ite_false]
        split_ifs <;> norm_num
      · have : c a x = b a d ∨ c d x = b d a ∨ (inter c a d x : ℝ) ≤ 2 * R := by
          by_contra! hno
          exact ht ⟨h, hno.1, hno.2.1, hno.2.2⟩
        simp only [h, ht, hne, h', true_and, ite_true, ite_false]
        rcases this with h1 | h1 | h1 <;> simp only [h1, ite_true] <;> split_ifs <;> norm_num
    have h2 := sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin m))) => h1 x
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at h2
    have h3 : (S.dbl : ℝ) = ∑ x, (ne (S.D x) : ℝ) := by rw [dbl]; push_cast; rfl
    rw [← h3] at h2
    refine h2.trans (add_le_add_right ?_ _)
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (Fin m)))]
    have hbd : ∀ a d, (∑ x, if (S.D x).Adj a d ∧ c a x = b a d then (1 : ℝ) else 0) ≤ (q - 1) * R := by
      intro a d
      refine le_trans (le_of_eq ?_) (hb a d)
      rw [Sac, filter_filter, card_filter]; push_cast; rfl
    calc _ ≤ ∑ a : Fin s, ∑ d : Fin s, if a = d then (0 : ℝ) else
          2 * ((q - 1) * R) + q ^ 2 * (2 * R) := by
          refine sum_le_sum fun a _ => sum_le_sum fun d _ => ?_
          by_cases had : a = d
          · simp [had]
          simp only [had, ite_false, sum_add_distrib]
          have h4 := hbd a d
          have h5 := hbd d a
          have h6 := card_small_inter c a d (M := 2 * R) (by linarith)
          rw [card_filter] at h6
          push_cast at h6
          linarith
      _ = _ := by
          have : ∀ a d : Fin s, (if a = d then (0 : ℝ) else 2 * ((q - 1) * R) + q ^ 2 * (2 * R)) =
              (2 * ((q - 1) * R) + q ^ 2 * (2 * R)) -
                if a = d then 2 * ((q - 1) * R) + q ^ 2 * (2 * R) else 0 := by
            intro a d; split_ifs <;> ring
          simp_rw [this, sum_sub_distrib, sum_ite_eq]
          simp; ring
  have h1 : (0 : ℝ) ≤ s * (s - 1) := by nlinarith
  have h2 : s * (s - 1) * (q / 2 + (q - 1) + q ^ 2 : ℝ) ≤ 2 * s ^ 2 * q ^ 2 := by
    calc _ ≤ s * (s - 1) * (2 * q ^ 2 : ℝ) := by gcongr; nlinarith
      _ ≤ _ := by nlinarith [sq_nonneg (q : ℝ), mul_nonneg (by linarith : (0:ℝ) ≤ s) (sq_nonneg (q : ℝ))]
  have h3 := mul_le_mul_of_nonneg_right h2 hR0
  linarith

/-- Equation (22). -/
theorem Ext.value_le (hS : S.Ext q) (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 400 * s ^ 3 * q ^ 4 ≤ m) :
    (E s q m : ℝ) - (s * (lam q * m ^ 2 / 2) + rho s q * m) ≤
      -S.W q + 6 * s ^ 4 * q ^ 2 + 2 * s ^ 2 * q ^ 2 * √(2 * s * S.W q) + s ^ 3 / 6 := by
  obtain ⟨c, hc⟩ := hS.partite hs hq hm
  have h1 := hS.dbl_le_rho hs hq hm hc
  have h2 := val_real S q
  have h3 := S.card_C_le
  have h4 := choose_three_le s
  rw [hS.val_eq] at h2
  rw [h2]
  rw [RR] at h1
  nlinarith

theorem sqrt_amgm (hq : 1 ≤ q) (hS : S.Free q) (t : ℝ) (ht : 0 < t) :
    2 * s ^ 2 * q ^ 2 * √(2 * s * S.W q) ≤ t * S.W q + 2 * s ^ 5 * q ^ 4 / t := by
  have hW := W_nonneg hq hS
  have h1 : √(2 * s * S.W q) ^ 2 = 2 * s * S.W q := Real.sq_sqrt (by positivity)
  rw [div_eq_mul_inv]
  set y := √(2 * s * S.W q)
  rcases Nat.eq_zero_or_pos s with h | h
  · have hs0 : (s : ℝ) = 0 := by exact_mod_cast h
    simp [hs0]; positivity
  have hs' : (0 : ℝ) < s := by exact_mod_cast h
  have h2 : t * S.W q = t / (2 * s) * y ^ 2 := by rw [h1]; field_simp
  rw [h2]
  have h3 : t / (2 * s) * y ^ 2 + 2 * s ^ 5 * q ^ 4 * t⁻¹ - 2 * s ^ 2 * q ^ 2 * y =
      t / (2 * s) * (y - 2 * s ^ 3 * q ^ 2 / t) ^ 2 := by field_simp; ring
  have h4 : 0 ≤ t / (2 * s) * (y - 2 * s ^ 3 * q ^ 2 / t) ^ 2 := by positivity
  linarith

theorem small_terms (hs : 1 ≤ s) (hq : 2 ≤ q) :
    (6 * s ^ 4 * q ^ 2 + s ^ 3 / 6 : ℝ) ≤ 2 * s ^ 5 * q ^ 4 ∧
      (s ^ 3 * q ^ 3 : ℝ) ≤ s ^ 5 * q ^ 4 / 2 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (s : ℝ) ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs' (by norm_num)
  have h2 : (s : ℝ) ^ 3 ≤ s ^ 5 := pow_le_pow_right₀ hs' (by norm_num)
  have h3 : (4 : ℝ) * q ^ 2 ≤ q ^ 4 := by
    have e : (4 : ℝ) ≤ q ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right e (sq_nonneg (q : ℝ))]
  have h4 : (2 : ℝ) * q ^ 3 ≤ q ^ 4 := by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ q) 3]
  have h5 : (4 : ℝ) ≤ q ^ 2 := by nlinarith
  have h0 : (0 : ℝ) ≤ s ^ 5 := by positivity
  have h8 : (0 : ℝ) ≤ s ^ 5 * q ^ 4 := by positivity
  constructor
  · have h6 : (s : ℝ) ^ 4 * q ^ 2 ≤ s ^ 5 * (q ^ 4 / 4) := by gcongr; linarith
    have h7 : (s : ℝ) ^ 3 ≤ s ^ 5 * (q ^ 4 / 16) := by nlinarith
    linarith
  · have h6 : (s : ℝ) ^ 3 * q ^ 3 ≤ s ^ 5 * (q ^ 4 / 2) := by gcongr; linarith
    linarith

/-- The upper bound in (17). -/
theorem Ext.upper (hS : S.Ext q) (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 400 * s ^ 3 * q ^ 4 ≤ m) :
    (E s q m : ℝ) - (s * (lam q * m ^ 2 / 2) + rho s q * m) ≤ 4 * s ^ 5 * q ^ 4 := by
  have h1 := hS.value_le hs hq hm
  have h2 := sqrt_amgm (by omega) hS.free 1 one_pos
  have h3 := (small_terms hs hq).1
  linarith

/-- The total defect is bounded independently of `m`. -/
theorem Ext.W_bound (hS : S.Ext q) (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 400 * s ^ 3 * q ^ 4 ≤ m) :
    S.W q ≤ 16 * s ^ 5 * q ^ 4 := by
  have h1 := hS.value_le hs hq hm
  have h2 := sqrt_amgm (by omega) hS.free (1 / 2) (by norm_num)
  obtain ⟨h3, h4⟩ := small_terms hs hq
  have h5 := lower_bound hs hq m
  have h6 : (0 : ℝ) ≤ s ^ 5 * q ^ 4 := by positivity
  linarith

end Sys

end FullStarMatching
