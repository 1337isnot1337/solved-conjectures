import Conjectures.AharoniKormanFishBone.Cofinality
import Conjectures.AharoniKormanFishBone.Gluing
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Towers of countable cofinality

Section 12 of the written proof: Proposition 26.
-/

set_option linter.unusedSectionVars false

universe u

namespace AharoniKormanFishBone

open Cardinal Set

variable {P : Type u} [PartialOrder P] {κ ν δ : Cardinal.{u}}
variable {b b' : Bool} {V e f : Set P}

/-- An uncountable cardinal of countable cofinality is the limit of an increasing sequence of
smaller infinite cardinals. -/
lemma exists_cardinal_seq (hκ : ℵ₀ < κ) (hcof : κ.ord.cof = ℵ₀) :
    ∃ δ : ℕ → Cardinal.{u}, Monotone δ ∧ (∀ n, ℵ₀ ≤ δ n) ∧ (∀ n, δ n < κ) ∧
      ∀ μ < κ, ∃ n, μ < δ n := by
  have hsing : κ.IsSingular := (isRegular_or_isSingular hκ.le).resolve_left fun h => by
    have := h.le_cof_ord
    rw [hcof] at this
    exact not_lt_of_ge this hκ
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := κ.ord) (a := Ordinal.omega0) (by
    rw [hcof, ord_aleph0])
  let m : ℕ → Cardinal.{u} := fun n => (f ⟨n, Ordinal.natCast_lt_omega0 n⟩).1.card
  have hm : ∀ n, m n < κ := fun n => lt_ord.1 (f ⟨n, Ordinal.natCast_lt_omega0 n⟩).2
  refine ⟨fun n => max ℵ₀ ((Finset.range (n + 1)).sup m), fun i j hij => ?_,
    fun n => le_max_left _ _, fun n => max_lt hκ ?_, fun μ hμ => ?_⟩
  · exact max_le_max_left _ (Finset.sup_mono (Finset.range_mono (by omega)))
  · exact (Finset.sup_lt_iff (aleph0_pos.trans hκ)).2 fun i _ => hm i
  · have h1 : Order.succ μ < κ := hsing.isSuccLimit.succ_lt hμ
    obtain ⟨_, ⟨⟨i, hi⟩, rfl⟩, h2⟩ := hf.isCofinal_range ⟨(Order.succ μ).ord, ord_lt_ord.2 h1⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hi
    refine ⟨n, (Order.lt_succ μ).trans_le (le_trans ?_ (le_max_right _ _))⟩
    refine le_trans ?_ (Finset.le_sup (f := m) (Finset.self_mem_range_succ n))
    exact ord_le.1 h2

/-- The set `E_δ`. Its elements are ends together with their types. -/
def EE (κ : Cardinal.{u}) (V : Set P) (δ : Cardinal.{u}) : Set (Bool × Set P) :=
  {e | Good V e.1 e.2 ∧ δ ≤ sig V e.1 e.2 ∧ sig V e.1 e.2 < κ}

/-- The set `M_δ`. -/
def MM (κ : Cardinal.{u}) (V : Set P) (δ : Cardinal.{u}) : Set (Bool × Set P) :=
  {e | e ∈ EE κ V δ ∧ ((e.1 = true ∧ sig V e.1 e.2 = δ) ∨
    (e.1 = false ∧ #(low V e.1 e.2) < δ))}

/-- Part (a) in the proof of Proposition 26. -/
lemma exists_EE [ChainCover P] {h : Set P} (hV : Tower κ V h) (hδ : ℵ₀ ≤ δ) (hδκ : δ < κ) :
    (EE κ V δ).Nonempty := by
  obtain ⟨s, hs, h1⟩ := exists_large_initial hδ hV.end_.2.1 hV.dom (hδκ.trans_eq hV.card.symm)
  obtain ⟨(r : P), hr, hsr⟩ := DEnd.exists_lt (P := Pᵒᵈ) le_rfl (dEnd_dual.2 hV.end_) hs
  replace hsr : s < r := hsr
  have h2 : #(V ∩ Iic s : Set P) < κ := by
    refine lt_of_le_of_lt (mono_card ?_) (hV.small r hr)
    exact fun x hx => ⟨hx.1, fun h => not_lt_of_ge (h.trans hx.2) hsr⟩
  obtain ⟨T, hT⟩ := theorem_2 (hδ.trans h1) (V ∩ Iic s)
  obtain ⟨b, e, -, h3, h4, -⟩ := lemma_18 (V := V) (hδ.trans h1)
    ⟨inter_subset_left, fun x hx y hy hyx => ⟨hy, hyx.trans hx.2⟩⟩ rfl hT
  exact ⟨(b, e), h3, h1.trans_eq h4.symm, h4.trans_lt h2⟩

lemma up_aux (hf : Good V true f) (he : Good V true e) (hchain : ∀ x ∈ e, ∀ y ∈ f, x ≤ y ∨ y ≤ x)
    (h : sig V true f = sig V true e) : Dn f ⊆ Dn e := by
  refine Dn_subset fun t ht => ?_
  by_contra hte
  have h1 : low V true e ⊆ {v ∈ V | v ∈ Dn f ∧ ¬ t ≤ v} := by
    rintro v ⟨hv, s, hs, hvs⟩
    have h2 : ¬ t ≤ s := fun h => hte ⟨s, hs, h⟩
    exact ⟨hv, ⟨t, ht, hvs.trans ((hchain s hs t ht).resolve_right h2)⟩,
      fun h => h2 (h.trans hvs)⟩
  have h3 := (mono_card h1).trans_lt (hf.2.2 t ht)
  rw [he.card_low_true, h] at h3
  exact lt_irrefl _ h3

lemma down_aux (hchain : ∀ x ∈ e, ∀ y ∈ f, x ≤ y ∨ y ≤ x) (hf : δ ≤ sig V false f)
    (he : #(low V false e) < δ) : Up f ⊆ Up e := by
  refine Up_subset fun t ht => ?_
  by_contra hte
  have h1 : Rg V false f t ⊆ low V false e := by
    rintro v ⟨hv, -, hvt⟩
    refine ⟨hv, fun s hs => lt_of_le_of_lt hvt ?_⟩
    have h2 : ¬ s ≤ t := fun h => hte ⟨s, hs, h⟩
    exact lt_of_not_le ((hchain s hs t ht).symm) h2
  exact absurd ((hf.trans (sig_le ht)).trans (mono_card h1)) (not_le.2 he)

/-- Part (b): `M_δ` is finite up to equivalence. -/
lemma MM_finite [hc : ChainCover P] : ∃ F : Set (Bool × Set P), F.Finite ∧ F ⊆ MM κ V δ ∧
    ∀ e ∈ MM κ V δ, ∃ f ∈ F, Equi f.1 f.2 e.1 e.2 := by
  classical
  obtain ⟨n, c, hc⟩ := hc.cover
  let Q : Bool × Fin n → Bool × Set P → Prop := fun p e =>
    e ∈ MM κ V δ ∧ e.1 = p.1 ∧ e.2 ⊆ c ⁻¹' {p.2}
  have hG : ∀ p, ∃ e, (∃ e, Q p e) → Q p e := fun p => by
    by_cases h : ∃ e, Q p e
    · exact h.imp fun e he _ => he
    · exact ⟨(true, ∅), fun h' => absurd h' h⟩
  choose G hG using hG
  refine ⟨G '' {p | ∃ e, Q p e}, (toFinite _).image G, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hG p hp).1
  · rintro ⟨b, e⟩ ⟨⟨h1, h2, h3⟩, h4⟩
    simp only at h1 h2 h3 h4
    obtain ⟨i, h5, h6⟩ := h1.1.colour le_rfl c
    have h7 : Good V b (e ∩ c ⁻¹' {i}) :=
      h1.congr h6.symm h5 (inter_subset_left.trans h1.2.1)
    have h8 := h6.sig_eq (V := V) h5.ne h1.1.ne
    have h9 : Q (b, i) (b, e ∩ c ⁻¹' {i}) := by
      refine ⟨⟨⟨h7, ?_, ?_⟩, ?_⟩, rfl, inter_subset_right⟩
      · simpa only [h8] using h2
      · simpa only [h8] using h3
      · simpa only [h8, h6.low_eq (V := V)] using h4
    refine ⟨G (b, i), ⟨(b, i), ⟨_, h9⟩, rfl⟩, Equi.trans ?_ h6⟩
    obtain ⟨h10, h11, h12⟩ := hG (b, i) ⟨_, h9⟩
    generalize G (b, i) = g at h10 h11 h12
    obtain ⟨b', g⟩ := g
    simp only at h11 h12
    subst h11
    obtain ⟨⟨h13, h14, -⟩, h15⟩ := h10
    obtain ⟨⟨-, h16, -⟩, h17⟩ := h9.1
    simp only at h13 h14 h15 h16 h17 ⊢
    have hch : ∀ x ∈ g, ∀ y ∈ e ∩ c ⁻¹' {i}, x ≤ y ∨ y ≤ x := fun x hx y hy =>
      hc x y ((h12 hx).trans hy.2.symm)
    have hch' : ∀ x ∈ e ∩ c ⁻¹' {i}, ∀ y ∈ g, x ≤ y ∨ y ≤ x := fun x hx y hy =>
      (hch y hy x hx).symm
    cases b'
    · have h18 := (h15.resolve_left (by simp)).2
      have h19 := (h17.resolve_left (by simp)).2
      exact (down_aux hch' h14 h19).antisymm (down_aux hch h16 h18)
    · have h18 := (h15.resolve_right (by simp)).2
      have h19 := (h17.resolve_right (by simp)).2
      exact (up_aux h13 h7 hch' (h18.trans h19.symm)).antisymm
        (up_aux h7 h13 hch (h19.trans h18.symm))

/-- `e = f` up to equivalence, or `e ⊲ f`. -/
def Leq (V : Set P) (e f : Bool × Set P) : Prop :=
  Equi e.1 e.2 f.1 f.2 ∨ Lhd V e.1 e.2 f.1 f.2

lemma Leq.trans_lhd [ChainCover P] (hκ : ℵ₀ < κ) (hM : ∀ ν < κ, ℵ₀ ≤ ν → SpineUpTo ν)
    {δ₁ δ₂ δ₃ : Cardinal.{u}} {e f g : Bool × Set P} (he : e ∈ EE κ V δ₁) (hf : f ∈ EE κ V δ₂)
    (hg : g ∈ EE κ V δ₃) (h1 : Leq V e f) (h2 : Lhd V f.1 f.2 g.1 g.2) :
    Lhd V e.1 e.2 g.1 g.2 := by
  rcases h1 with h1 | h1
  · obtain ⟨b, e⟩ := e
    obtain ⟨b', f⟩ := f
    obtain rfl : b = b' := h1.type_eq
    exact h2.congr_left h1.symm hf.1.1 he.1.1 he.1.2.1
  · exact corollary_25 he.1 hf.1 hg.1 h1 h2
      (hasSpine_of_lt hκ hM (he.1.card_low_le.trans_lt he.2.2))

lemma Leq.trans [ChainCover P] (hκ : ℵ₀ < κ) (hM : ∀ ν < κ, ℵ₀ ≤ ν → SpineUpTo ν)
    {δ₁ δ₂ δ₃ : Cardinal.{u}} {e f g : Bool × Set P} (he : e ∈ EE κ V δ₁) (hf : f ∈ EE κ V δ₂)
    (hg : g ∈ EE κ V δ₃) (h1 : Leq V e f) (h2 : Leq V f g) : Leq V e g := by
  rcases h2 with h2 | h2
  · obtain ⟨b, f⟩ := f
    obtain ⟨b', g⟩ := g
    obtain rfl : b = b' := h2.type_eq
    exact h1.imp (fun h => h.trans h2) fun h => h.congr_right h2
  · exact Or.inr (h1.trans_lhd hκ hM he hf hg h2)

/-- The step in part (c) for down-ends. -/
lemma step_down [ChainCover P] (hM : ∀ ν < κ, ℵ₀ ≤ ν → SpineUpTo ν) (hδ : ℵ₀ ≤ δ)
    (he : (false, e) ∈ EE κ V δ) (hδe : δ ≤ #(low V false e)) :
    ∃ e' ∈ EE κ V δ, Lhd V e'.1 e'.2 false e ∧ sig V e'.1 e'.2 = #(low V false e) := by
  obtain ⟨h1, h2, h3⟩ := he
  simp only at h1 h2 h3
  have hlt : #(low V false e) < κ := lt_of_lt_of_le (show _ < _ from h1.2.2) h3.le
  have hν := hδ.trans hδe
  obtain ⟨T, hT⟩ := theorem_2 hν (low V false e)
  obtain ⟨b, l, hlT, hl, hsig, hroom⟩ := lemma_18 hν downIn_low rfl hT
  obtain ⟨φ, hφ⟩ := hM _ hlt hν P T (mono_card hT.subset)
  obtain ⟨φ', h4, -, -, h5⟩ := extend_attacked hφ hν (fun t ht => hT.lt ht)
    (R := low V false e \ T) disjoint_sdiff_left (mono_card sdiff_subset)
    (fun q hq => hT.le hq.1 hq.2) ((fun t => Ins T φ (Rg V b l t)) '' l)
    (mk_image_le.trans (mono_card (hlT.trans hT.subset))) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨fun x hx => hx.1, hsig ▸ hroom φ hφ t ht⟩)
  have h6 : Room V b l (T ∪ low V false e \ T) φ' := Room.extend fun t ht => by
    rw [hsig]; exact h5 _ ⟨t, ht, rfl⟩
  rw [union_sdiff_cancel hT.subset] at h4 h6
  have hll := hlT.trans hT.subset
  obtain ⟨t, ht⟩ := hl.1.ne
  refine ⟨(b, l), ⟨hl, hδe.trans_eq hsig.symm, hsig.trans_lt hlt⟩,
    ⟨fun h => ?_, ⟨t, ht, tl_sub.trans hll⟩, φ', h4, h6⟩, hsig⟩
  simp only at h
  obtain rfl := h.type_eq
  rw [← h.low_eq] at hll
  exact Bool.false_ne_true (type_of_subset_low hl.1.ne hll)

/-- The step in part (c) for up-ends. -/
lemma step_up [ChainCover P] (hS : ∀ ν < κ, ℵ₀ < ν → TowerSplit ν) (hδ : ℵ₀ ≤ δ)
    (he : (true, e) ∈ EE κ V δ) (hδe : sig V true e ≠ δ) :
    ∃ e' ∈ EE κ V δ, Lhd V e'.1 e'.2 true e ∧ sig V e'.1 e'.2 < sig V true e := by
  obtain ⟨h1, h2, h3⟩ := he
  simp only at h1 h2 h3
  have hlt := lt_of_le_of_ne h2 hδe.symm
  obtain ⟨b, l, hl, h4, h5, φ, hφ, hr⟩ := hS _ h3 (hδ.trans_lt hlt) P δ hδ hlt _ _ h1.tower
  have hd : DownIn (low V true e) V := downIn_low
  rw [hd.sig_eq hl.2.1] at h4 h5
  obtain ⟨t, ht⟩ := hl.1.ne
  refine ⟨(b, l), ⟨hl.of_downIn hd, h4, h5.trans h3⟩, ⟨fun h => ?_,
    ⟨t, ht, tl_sub.trans hl.2.1⟩, φ, hφ, hd.room hl.2.1 hr⟩, h5⟩
  simp only at h
  obtain rfl := h.type_eq
  exact h5.ne (h.sig_eq hl.1.ne h1.1.ne)

/-- Part (c) in the proof of Proposition 26. -/
lemma exists_MM [ChainCover P] (hκ : ℵ₀ < κ) (hM : ∀ ν < κ, ℵ₀ ≤ ν → SpineUpTo ν)
    (hS : ∀ ν < κ, ℵ₀ < ν → TowerSplit ν) (hδ : ℵ₀ ≤ δ) (μ : Cardinal.{u}) :
    ∀ e ∈ EE κ V δ, #(low V e.1 e.2) = μ → ∃ m ∈ MM κ V δ, Leq V m e := by
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
  have key : ∀ e ∈ EE κ V δ, ∀ e' ∈ EE κ V δ, Lhd V e'.1 e'.2 e.1 e.2 →
      (∃ m ∈ MM κ V δ, Leq V m e') → ∃ m ∈ MM κ V δ, Leq V m e := by
    rintro e he e' he' h ⟨m, hm, h1⟩
    exact ⟨m, hm, Or.inr (h1.trans_lhd hκ hM hm.1 he' he h)⟩
  have hup : ∀ e, (true, e) ∈ EE κ V δ → #(low V true e) = μ →
      ∃ m ∈ MM κ V δ, Leq V m (true, e) := by
    intro e he hμ
    by_cases h1 : sig V true e = δ
    · exact ⟨_, ⟨he, Or.inl ⟨rfl, h1⟩⟩, Or.inl (Equi.refl _ _)⟩
    · obtain ⟨e', he', h2, h3⟩ := step_up hS hδ he h1
      refine key _ he e' he' h2 (ih _ ?_ e' he' rfl)
      rw [← hμ, Good.card_low_true he.1]
      exact he'.1.card_low_le.trans_lt h3
  rintro ⟨b, e⟩ he hμ
  cases b
  · simp only at hμ
    by_cases h1 : #(low V false e) < δ
    · exact ⟨_, ⟨he, Or.inr ⟨rfl, h1⟩⟩, Or.inl (Equi.refl _ _)⟩
    · obtain ⟨⟨b', e'⟩, he', h2, h3⟩ := step_down hM hδ he (not_lt.1 h1)
      refine key _ he _ he' h2 ?_
      simp only at h3
      cases b'
      · exact ih _ (by
          rw [← hμ, ← h3]
          exact he'.1.2.2) _ he' rfl
      · exact hup _ he' (by rw [Good.card_low_true he'.1, h3, hμ])
  · exact hup e he hμ

/-- **Proposition 26.** -/
theorem proposition_26 [ChainCover P] (hκ : ℵ₀ < κ) (hcof : κ.ord.cof = ℵ₀)
    (hM : ∀ ν < κ, ℵ₀ ≤ ν → SpineUpTo ν) (hS : ∀ ν < κ, ℵ₀ < ν → TowerSplit ν) {h : Set P}
    (hV : Tower κ V h) : ∃ (bs : ℕ → Bool) (l : ℕ → Set P) (φ : P → P),
      (∀ k, Good V (bs k) (l k) ∧ sig V (bs k) (l k) < κ) ∧ ⨆ k, sig V (bs k) (l k) = κ ∧
      ⋃ k, low V (bs k) (l k) = V ∧ SpinePartition V φ ∧ ∀ k, Room V (bs k) (l k) V φ := by
  obtain ⟨δ, hδm, hδ, hδκ, hδs⟩ := exists_cardinal_seq hκ hcof
  choose F hFf hFM hF using fun n => MM_finite (κ := κ) (V := V) (δ := δ n)
  have hEE : ∀ {i j : ℕ}, i ≤ j → EE κ V (δ j) ⊆ EE κ V (δ i) := fun hij e he =>
    ⟨he.1, (hδm hij).trans he.2.1, he.2.2⟩
  have hFE : ∀ n e, e ∈ EE κ V (δ n) → ∃ f ∈ F n, Leq V f e := by
    intro n e he
    obtain ⟨m, hm, h1⟩ := exists_MM hκ hM hS (hδ n) _ e he rfl
    obtain ⟨f, hf, h2⟩ := hF n m hm
    exact ⟨f, hf, Leq.trans hκ hM (hFM n hf).1 hm.1 he (Or.inl h2) h1⟩
  have : ∀ n, Finite (F n) := hFf
  have : ∀ n, Nonempty (F n) := fun n => by
    obtain ⟨e, he⟩ := exists_EE hV (hδ n) (hδκ n)
    obtain ⟨f, hf, -⟩ := hFE n e he
    exact ⟨⟨f, hf⟩⟩
  obtain ⟨x, hx⟩ := konig (α := fun n => F n) (fun n a c => Leq V a.1 c.1) fun n c => by
    obtain ⟨f, hf, h1⟩ := hFE n c.1 (hEE n.le_succ (hFM _ c.2).1)
    exact ⟨⟨f, hf⟩, h1⟩
  have hxE : ∀ n, (x n).1 ∈ EE κ V (δ n) := fun n => (hFM n (x n).2).1
  have hle : ∀ {i j : ℕ}, i ≤ j → Leq V (x i).1 (x j).1 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Or.inl (Equi.refl _ _)
    | succ j hij ih => exact Leq.trans hκ hM (hxE i) (hxE j) (hxE (j + 1)) ih (hx j)
  have hnext : ∀ n, ∃ m, n < m ∧ Lhd V (x n).1.1 (x n).1.2 (x m).1.1 (x m).1.2 := by
    intro n
    obtain ⟨m, hm⟩ := hδs _ (hxE n).2.2
    refine ⟨max m (n + 1), by omega, (hle (by omega)).resolve_left fun h1 => ?_⟩
    have h2 := ((hm.trans_le (hδm (le_max_left m (n + 1)))).trans_le (hxE _).2.1).ne
    have h3 := (hxE n).1.1.ne
    have h4 := (hxE (max m (n + 1))).1.1.ne
    generalize (x n).1 = e at h1 h2 h3
    generalize (x (max m (n + 1))).1 = f at h1 h2 h4
    obtain ⟨b, e⟩ := e
    obtain ⟨b', f⟩ := f
    obtain rfl : b = b' := h1.type_eq
    exact h2 (h1.sig_eq h3 h4)
  choose nxt hn1 hn2 using hnext
  let r : ℕ → ℕ := fun k => Nat.rec 0 (fun _ n => nxt n) k
  have hr : ∀ k, k ≤ r k := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact lt_of_le_of_lt ih (hn1 (r k))
  let bs : ℕ → Bool := fun k => (x (r k)).1.1
  let l : ℕ → Set P := fun k => (x (r k)).1.2
  have hgood : ∀ k, Good V (bs k) (l k) := fun k => (hxE (r k)).1
  have hsig : ∀ k, sig V (bs k) (l k) < κ := fun k => (hxE (r k)).2.2
  have hbig : ∀ μ < κ, ∃ k, μ < sig V (bs k) (l k) := fun μ hμ => by
    obtain ⟨n, hn⟩ := hδs μ hμ
    exact ⟨n, (hn.trans_le (hδm (hr n))).trans_le (hxE (r n)).2.1⟩
  have hcov : ⋃ k, low V (bs k) (l k) = V := by
    refine (iUnion_subset fun k => low_sub).antisymm fun v hv => ?_
    obtain ⟨s, hs, hvs⟩ := hV.dom hv
    obtain ⟨(t : P), ht, hst⟩ := DEnd.exists_lt (P := Pᵒᵈ) le_rfl (dEnd_dual.2 hV.end_) hs
    replace hst : s < t := hst
    obtain ⟨k, hk⟩ := hbig _ (hV.small t ht)
    have h1 : ∀ s ∈ l k, ∃ u ∈ Rg V (bs k) (l k) s, t ≤ u := fun s hs => by
      by_contra hcon
      push Not at hcon
      have h2 : Rg V (bs k) (l k) s ⊆ {v ∈ V | ¬ t ≤ v} := fun u hu => ⟨Rg_sub hu, hcon u hu⟩
      exact absurd ((sig_le hs).trans (mono_card h2)) (not_le.2 hk)
    refine mem_iUnion.2 ⟨k, ?_⟩
    have h2 := (hgood k).1.ne
    generalize bs k = b at h1 ⊢
    cases b
    · refine ⟨hv, fun s hs => ?_⟩
      obtain ⟨u, hu, htu⟩ := h1 s hs
      exact (hvs.trans_lt hst).trans_le (htu.trans hu.2.2)
    · obtain ⟨s, hs⟩ := h2
      obtain ⟨u, hu, htu⟩ := h1 s hs
      exact ⟨hv, Dn_closed hu.2.1 ((hvs.trans hst.le).trans htu)⟩
  obtain ⟨φ, h1, h2⟩ := lemma_24 (N := ⊤) (V := V) (bs := bs) (l := l) (fun k _ => hgood k)
    (fun k _ => hn2 (r k)) (hasSpine_of_lt hκ hM ((hgood 0).card_low_le.trans_lt (hsig 0)))
  have h3 : (⋃ k : {k : ℕ // (k : ℕ∞) ≤ ⊤}, low V (bs k) (l k)) = V :=
    (iUnion_subset fun k => low_sub).antisymm (hcov.ge.trans (iUnion_subset fun k =>
      subset_iUnion (fun k : {k : ℕ // (k : ℕ∞) ≤ ⊤} => low V (bs k) (l k)) ⟨k, le_top⟩))
  rw [h3] at h1 h2
  refine ⟨bs, l, φ, fun k => ⟨hgood k, hsig k⟩, ?_, hcov, h1,
    fun k => h2 k (ENat.natCast_lt_top k)⟩
  refine (ciSup_le' fun k => (hsig k).le).antisymm (le_of_forall_lt fun μ hμ => ?_)
  obtain ⟨k, hk⟩ := hbig μ hμ
  exact hk.trans_le (le_ciSup (f := fun k => sig V (bs k) (l k)) Cardinal.bddAbove_of_small k)

/-- The last statement of Proposition 26. -/
theorem proposition_26_split (hκ : ℵ₀ < κ) (hcof : κ.ord.cof = ℵ₀)
    (hM : ∀ ν < κ, ℵ₀ ≤ ν → SpineUpTo ν) (hS : ∀ ν < κ, ℵ₀ < ν → TowerSplit ν) :
    TowerSplit κ := by
  intro P _ _ δ hδ hδκ V h hV
  obtain ⟨bs, l, φ, h1, h2, -, h3, h4⟩ := proposition_26 hκ hcof hM hS hV
  obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup' (hδκ.trans_eq h2.symm)
  exact ⟨bs k, l k, (h1 k).1, hk.le, (h1 k).2, φ, h3, h4 k⟩

end AharoniKormanFishBone
