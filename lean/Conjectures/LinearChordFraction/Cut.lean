import Conjectures.LinearChordFraction.LemmaB

/-!
# The cutting step and the tail step of the deterministic estimate (Section 2 of PROOF.md)
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

lemma ep_le_of_adj {X Y : SimpleGraph ℕ} {W : Finset ℕ}
    (h : ∀ x ∈ W, ∀ y ∈ W, X.Adj x y → Y.Adj x y) : ep X W ≤ ep Y W := by
  unfold ep
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
  exact ⟨hq.1, h _ hq.1.1 _ hq.1.2 hq.2⟩

lemma ep_ind_self (F : SimpleGraph ℕ) (W : Finset ℕ) : ep (ind F W) W = ep F W := by
  rw [ep_ind, Finset.inter_self]

lemma LinForest.restrict {X Y F : SimpleGraph ℕ} {W W' : Finset ℕ} (hF : LinForest X W F)
    (hW : W' ⊆ W) (hY : ∀ x ∈ W', ∀ y ∈ W', X.Adj x y → Y.Adj x y) :
    LinForest Y W' (ind F W') where
  le := fun x y h => hY x h.2.1 y h.2.2 (hF.le h.1)
  inW := fun x y h => ⟨h.2.1, h.2.2⟩
  deg := by
    intro v
    calc dg (ind F W') W' v ≤ dg F W' v := dg_mono_graph (ind_le F W') W' v
      _ ≤ dg F W v := dg_mono_set F hW v
      _ ≤ 2 := hF.deg v
  forest := by
    intro U hU hne
    have := hF.forest U (hU.trans hW) hne
    have := ep_mono_graph (ind_le F W') U
    omega

lemma LinForest.sum_dg_le {G F : SimpleGraph ℕ} {W : Finset ℕ} (hF : LinForest G W F)
    (S : Finset ℕ) : ∑ v ∈ S, dg F W v ≤ 2 * S.card := by
  calc _ ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum (fun v _ => hF.deg v)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The cutting step at the critical piece. -/
theorem cut_bound {X Hp G F : SimpleGraph ℕ} {VG Bj W : Finset ℕ} {f : ℕ → ℕ}
    {τ' C : ℝ} {N0 : ℝ} {K ρ : ℕ}
    (c1 : ∀ x y, X.Adj x y → x ∉ VG → y ∉ VG → Hp.Adj x y)
    (c2 : ∀ x y, X.Adj x y → x ∈ VG → y ∈ VG → G.Adj x y)
    (c3 : ∀ x y, X.Adj x y → x ∉ VG → y ∈ VG → y ∈ Bj ∧ x = f y)
    (c4 : Set.InjOn f Bj)
    (hLS : ∀ U : Finset ℕ, (U.card : ℝ) ≤ N0 → (ep Hp U : ℝ) ≤ 2 * (1 + τ') * U.card)
    (hP : PP G τ' C) (hC : 0 ≤ C)
    (hsep : Sep Hp (Bj.image f) K) (hρ : 2 * ρ ≤ K)
    (hF : LinForest X W F) (hW : (W.card : ℝ) ≤ N0) :
    ((ρ : ℝ) + 1) * ep X W ≤ ((ρ : ℝ) + 1) * (2 * (1 + τ') * W.card +
      3 * (C + 1) * (2 * W.card - ep F W)) + (4 * C + 6) * W.card := by
  set WG := W.filter (· ∈ VG) with hWG
  set WH := W.filter (· ∉ VG) with hWH
  have hdisj : Disjoint WH WG := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hv').2
  have hunion : WH ∪ WG = W := by
    ext v; simp only [hWG, hWH, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard : WH.card + WG.card = W.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hWHsub : WH ⊆ W := Finset.filter_subset _ _
  have hWGsub : WG ⊆ W := Finset.filter_subset _ _
  -- the two restricted forests
  have hFH : LinForest Hp WH (ind F WH) := hF.restrict hWHsub (by
    intro x hx y hy hxy
    exact c1 x y hxy (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have hFG : LinForest G WG (ind F WG) := hF.restrict hWGsub (by
    intro x hx y hy hxy
    exact c2 x y hxy (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  -- at most one cross neighbour
  have hone : ∀ (Y : SimpleGraph ℕ), Y ≤ X → ∀ x ∈ WH, dg Y WG x ≤ 1 ∧
      (dg Y WG x ≠ 0 → x ∈ Bj.image f) := by
    intro Y hY x hx
    constructor
    · unfold dg
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      have h1 := c3 x a (hY ha.2) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp ha.1).2
      have h2 := c3 x b (hY hb.2) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hb.1).2
      exact c4 h1.1 h2.1 (h1.2.symm.trans h2.2)
    · intro hne
      unfold dg at hne
      obtain ⟨a, ha⟩ := Finset.card_ne_zero.mp hne
      simp only [Finset.mem_filter] at ha
      have h1 := c3 x a (hY ha.2) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp ha.1).2
      exact Finset.mem_image.mpr ⟨a, h1.1, h1.2.symm⟩
  -- edges of X
  have hsumle : ∀ (Y' : SimpleGraph ℕ), Y' ≤ X → ∀ S ⊆ WH,
      ∑ v ∈ S, dg Y' WG v ≤ (S.filter (fun v => dg Y' WG v ≠ 0)).card := by
    intro Y' hY' S hS
    calc ∑ v ∈ S, dg Y' WG v ≤ ∑ v ∈ S, (if dg Y' WG v ≠ 0 then 1 else 0) := by
          apply Finset.sum_le_sum
          intro v hv
          obtain ⟨h1, _⟩ := hone Y' hY' v (hS hv)
          split_ifs with h
          · exact h1
          · omega
      _ = _ := by rw [Finset.sum_boole]; simp
  set Y := WH.filter (· ∈ Bj.image f) with hYdef
  have hcrX : cr X WH WG ≤ Y.card := by
    rw [cr_eq_sum]
    refine (hsumle X le_rfl WH le_rfl).trans (Finset.card_le_card ?_)
    intro v hv
    simp only [hYdef, Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, (hone X le_rfl v hv.1).2 hv.2⟩
  have hepX : ep X W ≤ ep Hp WH + ep G WG + 2 * Y.card := by
    have := ep_union X hdisj
    rw [hunion] at this
    have h1 : ep X WH ≤ ep Hp WH := ep_le_of_adj (fun x hx y hy hxy =>
      c1 x y hxy (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    have h2 : ep X WG ≤ ep G WG := ep_le_of_adj (fun x hx y hy hxy =>
      c2 x y hxy (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    omega
  -- splitting the forest
  set t := cr F WH WG with ht
  set eH := ep (ind F WH) WH with heH
  set eG := ep (ind F WG) WG with heG
  have hepF : ep F W = eH + eG + 2 * t := by
    have := ep_union F hdisj; rw [hunion] at this; rw [heH, heG, ep_ind_self, ep_ind_self]
    exact this
  set T := WH.filter (fun x => dg F WG x ≠ 0) with hTdef
  have htT : t ≤ T.card := by
    rw [ht, cr_eq_sum]; exact hsumle F hF.le WH le_rfl
  have hTimg : T ⊆ Bj.image f := fun x hx =>
    (hone F hF.le x (Finset.mem_filter.mp hx).1).2 (Finset.mem_filter.mp hx).2
  have hdef : ep F W ≤ eH + t + 2 * WG.card := by
    have h1 := hF.sum_dg_le WG
    have h2 : ∑ v ∈ WG, dg F W v = eG + t := by
      rw [← hunion]
      have : ∀ v, dg F (WH ∪ WG) v = dg F WH v + dg F WG v := by
        intro v; unfold dg
        rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      simp only [this, Finset.sum_add_distrib]
      rw [heG, ep_ind_self, ep_eq_sum, ht, cr_symm, cr_eq_sum]
      ring
    omega
  have hB1 := lemmaB hFH (Finset.filter_subset _ _) (hsep.mono le_rfl hTimg hρ)
  have hB2 := lemmaB hFH (Finset.filter_subset _ _)
    (hsep.mono le_rfl (fun x hx => (Finset.mem_filter.mp hx).2) hρ)
  have hPG := hP WG (ind F WG) hFG
  have hLSH := hLS WH (le_trans (by exact_mod_cast Finset.card_le_card hWHsub) hW)
  have heHle : eH ≤ 2 * WH.card := hFH.ep_le
  have heGle : eG ≤ 2 * WG.card := hFG.ep_le
  -- real arithmetic
  have hnH : (WH.card : ℝ) + WG.card = W.card := by exact_mod_cast hcard
  have hX : (ep X W : ℝ) ≤ ep Hp WH + ep G WG + 2 * Y.card := by exact_mod_cast hepX
  have hF1 : (ep F W : ℝ) = eH + eG + 2 * t := by exact_mod_cast hepF
  have hF2 : (ep F W : ℝ) ≤ eH + t + 2 * WG.card := by exact_mod_cast hdef
  have htT' : (t : ℝ) ≤ T.card := by exact_mod_cast htT
  have hB1' : 2 * ((ρ : ℝ) + 1) * T.card + ((ρ : ℝ) + 1) * eH ≤
      2 * ((ρ : ℝ) + 1) * WH.card + 2 * WH.card := by exact_mod_cast hB1
  have hB2' : 2 * ((ρ : ℝ) + 1) * Y.card + ((ρ : ℝ) + 1) * eH ≤
      2 * ((ρ : ℝ) + 1) * WH.card + 2 * WH.card := by exact_mod_cast hB2
  have heH' : (eH : ℝ) ≤ 2 * WH.card := by exact_mod_cast heHle
  have heG' : (eG : ℝ) ≤ 2 * WG.card := by exact_mod_cast heGle
  set q : ℝ := (ρ : ℝ) + 1 with hq
  have hq1 : 1 ≤ q := by rw [hq]; have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _; linarith
  set PH : ℝ := 2 * WH.card - eH with hPH
  set PG : ℝ := 2 * WG.card - eG with hPGd
  set P' : ℝ := 2 * W.card - ep F W with hP'
  have hPH0 : 0 ≤ PH := by linarith
  have hPG0 : 0 ≤ PG := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hnH0 : (0 : ℝ) ≤ WH.card := Nat.cast_nonneg _
  have hY2 : q * (2 * Y.card) ≤ q * PH + 2 * WH.card := by rw [hPH]; nlinarith
  have hT2 : 2 * (q * t) ≤ q * PH + 2 * WH.card := by
    have : q * t ≤ q * T.card := mul_le_mul_of_nonneg_left htT' (by linarith)
    rw [hPH]; nlinarith
  have hPHt : PH ≤ P' + t := by rw [hPH, hP']; linarith
  have hqt : q * t ≤ q * P' + 2 * WH.card := by
    have : q * PH ≤ q * (P' + t) := mul_le_mul_of_nonneg_left hPHt (by linarith)
    nlinarith
  have hsum : PH + PG = P' + 2 * t := by rw [hPH, hPGd, hP']; linarith
  have hmain1 : q * ep X W ≤ q * (2 * (1 + τ') * W.card) + q * (C * PG) + q * PH +
      2 * WH.card := by
    have hsplit : (1 + τ') * (W.card : ℝ) = (1 + τ') * WH.card + (1 + τ') * WG.card := by
      rw [← hnH]; ring
    have h1 : (ep X W : ℝ) ≤ 2 * (1 + τ') * W.card + C * PG + 2 * Y.card := by
      rw [hPGd]; linarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ q)
    linarith
  have hmain2 : q * (C * PG) + q * PH ≤ q * (C + 1) * (P' + 2 * t) := by
    rw [← hsum]
    have h1 : 0 ≤ q * C * PH := by positivity
    have h2 : 0 ≤ q * PG := by positivity
    linarith
  have hmain3 : q * (C + 1) * (P' + 2 * t) ≤ 3 * (C + 1) * (q * P') + 4 * (C + 1) * WH.card := by
    have : (C + 1) * (q * t) ≤ (C + 1) * (q * P' + 2 * WH.card) :=
      mul_le_mul_of_nonneg_left hqt (by linarith)
    linarith
  have hWHle : (WH.card : ℝ) ≤ W.card := by linarith [(Nat.cast_nonneg WG.card : (0:ℝ) ≤ _)]
  have : (4 * C + 6) * WH.card ≤ (4 * C + 6) * W.card :=
    mul_le_mul_of_nonneg_left hWHle (by linarith)
  linarith

lemma dg_union (G : SimpleGraph ℕ) {A B : Finset ℕ} (h : Disjoint A B) (v : ℕ) :
    dg G (A ∪ B) v = dg G A v + dg G B v := by
  unfold dg
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

/-- The tail step: removing all pieces after the critical one. -/
theorem tail_bound {Hq X F : SimpleGraph ℕ} {TA TB W : Finset ℕ} {r : ℕ} {τ' c1 c2 : ℝ}
    (hTAB : Disjoint TA TB)
    (t1 : ∀ x y, Hq.Adj x y → x ∉ TA ∪ TB → y ∉ TA ∪ TB → X.Adj x y)
    (t2 : ∀ b ∈ TB, ∃ z, ∀ y, Hq.Adj b y → y ∈ TA ∨ y = z)
    (t3 : ∀ b ∈ TB, ∀ S, dg Hq S b ≤ r + 1)
    (t4 : ∀ a ∈ TA, ∀ y, Hq.Adj a y → y ∈ TB)
    (hX : ∀ W' F', LinForest X W' F' → W' ⊆ W →
      (ep X W' : ℝ) ≤ 2 * (1 + τ') * W'.card + c1 * (2 * W'.card - ep F' W') + c2 * W'.card)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hτ : 0 ≤ 1 + τ')
    (hF : LinForest Hq W F) :
    (ep Hq W : ℝ) ≤ 2 * (1 + τ') * W.card +
        c1 * ((2 * W.card - ep F W) + 2 * ((W ∩ TA).card + (W ∩ TB).card)) + c2 * W.card +
        2 * (r + 1) * (W ∩ TB).card ∧
      (W ∩ TB).card + ep F W ≤ 2 * (W ∩ TA).card + 2 * W.card := by
  set T := TA ∪ TB with hT
  set WT := W.filter (· ∈ T) with hWT
  set W' := W.filter (· ∉ T) with hW'
  have hdisj : Disjoint W' WT := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hv').2
  have hunion : W' ∪ WT = W := by
    ext v; simp only [hWT, hW', Finset.mem_union, Finset.mem_filter]; tauto
  have hcard : W'.card + WT.card = W.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hWTcard : WT.card = (W ∩ TA).card + (W ∩ TB).card := by
    have : WT = (W ∩ TA) ∪ (W ∩ TB) := by
      ext v; simp only [hWT, hT, Finset.mem_filter, Finset.mem_union, Finset.mem_inter]; tauto
    rw [this, Finset.card_union_of_disjoint]
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hTAB)
  have hW'sub : W' ⊆ W := Finset.filter_subset _ _
  have hF' : LinForest X W' (ind F W') := hF.restrict hW'sub (by
    intro x hx y hy hxy
    exact t1 x y hxy (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  -- forest edges lost
  have hFlost : ep F W ≤ ep F W' + 4 * WT.card := by
    have h1 := ep_union F hdisj
    rw [hunion] at h1
    have h2 : ep F WT + 2 * cr F W' WT ≤ 4 * WT.card := by
      rw [ep_eq_sum, cr_symm, cr_eq_sum]
      have h3 := hF.sum_dg_le WT
      have h4 : ∀ v, dg F W v = dg F W' v + dg F WT v := by
        intro v; rw [← hunion, dg_union F hdisj]
      simp only [h4, Finset.sum_add_distrib] at h3
      omega
    omega
  -- graph edges lost
  have hHlost : ep Hq W ≤ ep Hq W' + 2 * cr Hq (W ∩ TB) W := by
    have hsub : (W ×ˢ W).filter (fun q => Hq.Adj q.1 q.2) ⊆
        ((W' ×ˢ W').filter (fun q => Hq.Adj q.1 q.2) ∪
          ((W ∩ TB) ×ˢ W).filter (fun q => Hq.Adj q.1 q.2)) ∪
          (W ×ˢ (W ∩ TB)).filter (fun q => Hq.Adj q.1 q.2) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_inter,
        hW', hT] at hq ⊢
      obtain ⟨⟨hx, hy⟩, hadj⟩ := hq
      by_cases hxB : q.1 ∈ TB
      · exact Or.inl (Or.inr ⟨⟨⟨hx, hxB⟩, hy⟩, hadj⟩)
      by_cases hyB : q.2 ∈ TB
      · exact Or.inr ⟨⟨hx, hy, hyB⟩, hadj⟩
      have hxA : q.1 ∉ TA := fun h => hyB (t4 _ h _ hadj)
      have hyA : q.2 ∉ TA := fun h => hxB (t4 _ h _ hadj.symm)
      exact Or.inl (Or.inl ⟨⟨⟨hx, by tauto⟩, hy, by tauto⟩, hadj⟩)
    have := Finset.card_le_card hsub
    have h1 := Finset.card_union_le ((W' ×ˢ W').filter (fun q => Hq.Adj q.1 q.2) ∪
          ((W ∩ TB) ×ˢ W).filter (fun q => Hq.Adj q.1 q.2))
          ((W ×ˢ (W ∩ TB)).filter (fun q => Hq.Adj q.1 q.2))
    have h2 := Finset.card_union_le ((W' ×ˢ W').filter (fun q => Hq.Adj q.1 q.2))
          (((W ∩ TB) ×ˢ W).filter (fun q => Hq.Adj q.1 q.2))
    have h3 : cr Hq W (W ∩ TB) = cr Hq (W ∩ TB) W := cr_symm _ _ _
    unfold ep
    unfold cr at h3 ⊢
    omega
  have hHX : ep Hq W' ≤ ep X W' := ep_le_of_adj (fun x hx y hy hxy =>
    t1 x y hxy (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have hcrB : cr Hq (W ∩ TB) W ≤ (r + 1) * (W ∩ TB).card := by
    rw [cr_eq_sum]
    calc _ ≤ ∑ _b ∈ W ∩ TB, (r + 1) :=
          Finset.sum_le_sum (fun b hb => t3 b (Finset.mem_inter.mp hb).2 W)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- second conclusion
  have hii : (W ∩ TB).card + ep F W ≤ 2 * (W ∩ TA).card + 2 * W.card := by
    set B1 := (W ∩ TB).filter (fun b => dg F (W ∩ TA) b ≠ 0) with hB1
    set B2 := (W ∩ TB).filter (fun b => ¬ dg F (W ∩ TA) b ≠ 0) with hB2
    have hsplit : B1.card + B2.card = (W ∩ TB).card :=
      Finset.card_filter_add_card_filter_not _
    have hB1le : B1.card ≤ 2 * (W ∩ TA).card := by
      have e1 : B1.card ≤ ∑ b ∈ B1, dg F (W ∩ TA) b := by
        calc B1.card = ∑ _b ∈ B1, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun b hb => by
                have := (Finset.mem_filter.mp hb).2; omega)
      have e2 : ∑ b ∈ B1, dg F (W ∩ TA) b = ∑ a ∈ W ∩ TA, dg F B1 a := by
        rw [← cr_eq_sum, cr_symm, cr_eq_sum]
      have e3 : ∑ a ∈ W ∩ TA, dg F B1 a ≤ ∑ a ∈ W ∩ TA, dg F W a :=
        Finset.sum_le_sum (fun a _ => dg_mono_set F
          ((Finset.filter_subset _ _).trans Finset.inter_subset_left) a)
      have e4 := hF.sum_dg_le (W ∩ TA)
      omega
    have hB2deg : ∀ b ∈ B2, dg F W b ≤ 1 := by
      intro b hb
      have hb' := Finset.mem_filter.mp hb
      obtain ⟨z, hz⟩ := t2 b (Finset.mem_inter.mp hb'.1).2
      unfold dg
      apply Finset.card_le_one.mpr
      intro y1 hy1 y2 hy2
      simp only [Finset.mem_filter] at hy1 hy2
      have k1 := hz y1 (hF.le hy1.2)
      have k2 := hz y2 (hF.le hy2.2)
      have notA : ∀ y, y ∈ W → F.Adj b y → y ∉ TA := by
        intro y hyW hadj hyA
        apply hb'.2
        unfold dg
        exact Finset.card_ne_zero.mpr ⟨y, by simp [hyW, hyA, hadj]⟩
      rcases k1 with k1 | k1
      · exact absurd k1 (notA y1 hy1.1 hy1.2)
      rcases k2 with k2 | k2
      · exact absurd k2 (notA y2 hy2.1 hy2.2)
      rw [k1, k2]
    have hB2sub : B2 ⊆ W := (Finset.filter_subset _ _).trans Finset.inter_subset_left
    have e1 : ∑ v ∈ B2, dg F W v ≤ B2.card := by
      calc _ ≤ ∑ _v ∈ B2, 1 := Finset.sum_le_sum hB2deg
        _ = _ := by simp
    have e2 := hF.sum_dg_le (W \ B2)
    have e3 : ∑ v ∈ W, dg F W v = ∑ v ∈ B2, dg F W v + ∑ v ∈ W \ B2, dg F W v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB2sub]
    have e4 := Finset.card_sdiff_add_card_eq_card hB2sub
    rw [ep_eq_sum]
    omega
  refine ⟨?_, hii⟩
  have hXb := hX W' (ind F W') hF' hW'sub
  rw [ep_ind_self] at hXb
  have r1 : (ep Hq W : ℝ) ≤ ep X W' + 2 * ((r : ℝ) + 1) * (W ∩ TB).card := by
    have : (ep Hq W : ℝ) ≤ ep Hq W' + 2 * cr Hq (W ∩ TB) W := by exact_mod_cast hHlost
    have h2 : (ep Hq W' : ℝ) ≤ ep X W' := by exact_mod_cast hHX
    have h3 : (cr Hq (W ∩ TB) W : ℝ) ≤ ((r : ℝ) + 1) * (W ∩ TB).card := by exact_mod_cast hcrB
    linarith
  have r2 : (ep F W : ℝ) ≤ ep F W' + 4 * WT.card := by exact_mod_cast hFlost
  have r3 : (W'.card : ℝ) + WT.card = W.card := by exact_mod_cast hcard
  have r4 : (WT.card : ℝ) = (W ∩ TA).card + (W ∩ TB).card := by exact_mod_cast hWTcard
  have r5 : (0 : ℝ) ≤ WT.card := Nat.cast_nonneg _
  have r6 : 2 * (W'.card : ℝ) - ep F W' ≤ (2 * W.card - ep F W) + 2 * WT.card := by linarith
  have r7 : c1 * (2 * (W'.card : ℝ) - ep F W') ≤ c1 * ((2 * W.card - ep F W) + 2 * WT.card) :=
    mul_le_mul_of_nonneg_left r6 hc1
  have r8 : (W'.card : ℝ) ≤ W.card := by linarith
  have r9 : 2 * (1 + τ') * (W'.card : ℝ) ≤ 2 * (1 + τ') * W.card :=
    mul_le_mul_of_nonneg_left r8 (by linarith)
  have r10 : c2 * (W'.card : ℝ) ≤ c2 * W.card := mul_le_mul_of_nonneg_left r8 hc2
  rw [← r4]
  linarith

end

end LinearChordFraction
