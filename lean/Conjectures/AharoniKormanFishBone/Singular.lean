import Conjectures.AharoniKormanFishBone.Towers
import Mathlib.Tactic.FinCases

/-!
# Singular cardinals of countable cofinality

Section 13 of the written proof: Proposition 27.
-/

set_option linter.unusedSectionVars false

universe u

namespace AharoniKormanFishBone

open Cardinal Set

variable {P : Type u} [PartialOrder P] {κ σ ρ : Cardinal.{u}}

/-- An outer part of `Z` above `p`. In the proof of Proposition 27 `L` is `Z⁻(λ)`, `L'` is
`Z^≥(λ)`, and `A` is the union of the classes with indices in `L'`. -/
structure Outer (κ : Cardinal.{u}) (Z : Set P) (p : P) (L L' A : Set P) (φ : P → P)
    (σ : Cardinal.{u}) : Prop where
  le : ℵ₀ ≤ σ
  lt : σ < κ
  L_sub : L ⊆ Z
  closed : ∀ x ∈ L, ∀ y ∈ Z, y ≤ x → y ∈ L
  p_mem : p ∈ L
  L_lt : ∀ x ∈ L, ∀ y ∈ L', x < y
  card : #{v ∈ L | ¬ v < p} ≤ σ
  spine : SpinePartition A φ
  idx : ∀ x ∈ A, φ x ∈ L'
  A_sub : A ⊆ Z
  disj : Disjoint A L
  rest : #(Z \ (L ∪ A) : Set P) ≤ σ
  attack : (∀ q ∈ Z \ (L ∪ A), σ ≤ #(Ins A φ (I q))) ∨
    ∀ K ⊆ Z, p ∈ K → (∀ x ∈ K, ∀ y ∈ Z, x ≤ y → y ∈ K) → ℵ₀ ≤ #(L ∩ K : Set P) ∧
      ∀ T ψ, Stable #(L ∩ K : Set P) (L ∩ K) T → SpinePartition T ψ →
        ∀ q ∈ Z \ (L ∪ A), σ ≤ #(Ins T ψ (I q))

/-- Part (a) in the proof of Proposition 27. -/
lemma attack_middle [ChainCover P] {Z K l T : Set P} {p t₀ t : P} {ψ : P → P}
    (hl : Good {v ∈ Z | ¬ v < p} true l) (hKp : p ∈ K)
    (hK : ∀ x ∈ K, ∀ y ∈ Z, x ≤ y → y ∈ K) (ht₀ : t₀ ∈ l) (hpt : p ≤ t₀)
    (hT : Stable #(low Z true l ∩ K : Set P) (low Z true l ∩ K) T) (hψ : SpinePartition T ψ)
    (ht : t ∈ tl true l t₀) : sig {v ∈ Z | ¬ v < p} true l ≤
      #(Ins T ψ (Rg {v ∈ Z | ¬ v < p} true l t)) := by
  have hσ := hl.aleph0_le
  have h1 : ∀ r ∈ Rg {v ∈ Z | ¬ v < p} true l t₀, r ∈ low Z true l ∩ K ∧ p ≤ r := by
    rintro r ⟨⟨hr, -⟩, hr1, hr2⟩
    exact ⟨⟨⟨hr, hr1⟩, hK p hKp r hr (hpt.trans hr2)⟩, hpt.trans hr2⟩
  have h2 : ∀ a ∈ low Z true l ∩ K, ∀ r, p ≤ r → a ∈ I r → a ∈ {v ∈ Z | ¬ v < p} ∧ a ∈ Dn l :=
    fun a ha r hr har => ⟨⟨ha.1.1, fun h => har.2 (h.le.trans hr)⟩, ha.1.2⟩
  have hsub : Rg {v ∈ Z | ¬ v < p} true l t₀ ⊆ T := by
    intro r hr
    obtain ⟨hrM, hpr⟩ := h1 r hr
    by_contra hrT
    obtain ⟨s, hs, hrs⟩ := hr.2.1
    have h3 : I r ∩ T ⊆
        {v ∈ {v ∈ Z | ¬ v < p} | v ∈ Dn l ∧ ¬ s ≤ v} := fun a ha => by
      have h4 := h2 a (hT.subset ha.2) r hpr ha.1
      exact ⟨h4.1, h4.2, fun h => ha.1.1 (hrs.trans h)⟩
    exact absurd ((sig_le ht₀).trans ((mono_card fun r hr => (h1 r hr).1).trans
      ((hT.le hrM hrT).trans (mono_card h3)))) (not_le.2 (hl.2.2 s hs))
  have hts : Rg {v ∈ Z | ¬ v < p} true l t ⊆ T := (Rg_mono ht).trans hsub
  have h3 := hψ.card_image hσ hts (sig_le ht.1)
  by_contra hlt
  have h4 : ψ '' (Rg {v ∈ Z | ¬ v < p} true l t) ⊆
      Ins T ψ (Rg {v ∈ Z | ¬ v < p} true l t) ∪
        ψ '' {v ∈ {v ∈ Z | ¬ v < p} | v ∈ Dn l ∧ ¬ t ≤ v} := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h5 : cls T ψ (ψ x) ⊆ Rg {v ∈ Z | ¬ v < p} true l t
    · exact Or.inl ⟨hψ.idx_mem (hts hx), h5⟩
    · obtain ⟨a, ⟨ha, hax⟩, ha'⟩ := not_subset.1 h5
      have h6 : a ∈ I x := hψ.anti x (hts hx) a ha hax.symm fun h => ha' (h ▸ hx)
      have h7 := h2 a (hT.subset ha) x (h1 x (Rg_mono ht hx)).2 h6
      exact Or.inr ⟨a, ⟨h7.1, h7.2, fun h => ha' ⟨h7.1, h7.2, h⟩⟩, hax⟩
  exact absurd (h3.trans (mono_card h4)) (not_le.2 (union_lt hσ (not_le.1 hlt)
    (mk_image_le.trans_lt (hl.2.2 t ht.1))))

/-- The first step in the proof of Proposition 27: a good end and a spine partition of the tower
`{v ∈ Z | ¬ v < p}` give an outer part. -/
lemma exists_outer [ChainCover P] {Z l : Set P} {p : P} {b : Bool} {φ : P → P}
    (hl : Good {v ∈ Z | ¬ v < p} b l) (hσ : sig {v ∈ Z | ¬ v < p} b l < κ)
    (hp : p ∈ low {v ∈ Z | ¬ v < p} b l) (hφ : SpinePartition {v ∈ Z | ¬ v < p} φ)
    (hr : Room {v ∈ Z | ¬ v < p} b l {v ∈ Z | ¬ v < p} φ) :
    Outer κ Z p (low Z b l) (high Z b l) {x ∈ {v ∈ Z | ¬ v < p} | φ x ∈ high Z b l} φ
      (sig {v ∈ Z | ¬ v < p} b l) := by
  set W : Set P := {v ∈ Z | ¬ v < p} with hW
  have hWZ : W ⊆ Z := fun x hx => hx.1
  have hlow : ∀ x, x ∈ low W b l ↔ x ∈ low Z b l ∧ ¬ x < p := fun x => by
    cases b <;> exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have hhigh : ∀ x, x ∈ high W b l → x ∈ high Z b l := fun x => by
    cases b <;> exact fun h => ⟨h.1.1, h.2⟩
  have hpL : p ∈ low Z b l := ((hlow p).1 hp).1
  have hbel : ∀ x ∈ Z, x ∉ low Z b l → x ∈ W := fun x hx hxL =>
    ⟨hx, fun h => hxL (low_closed hpL hx h.le)⟩
  have hrest : ∀ q ∈ Z \ (low Z b l ∪ {x ∈ W | φ x ∈ high Z b l}), q ∈ W ∧
      φ q ∈ low W b l ∧ ∃ t ∈ l, Rg W b l t ⊆ I q := by
    rintro q ⟨hq, hq'⟩
    have hqW := hbel q hq fun h => hq' (Or.inl h)
    have hqφ : φ q ∈ low W b l := (idx_low_or_high hl.aleph0_le le_rfl hφ hr hqW).resolve_right
      fun h => hq' (Or.inr ⟨hqW, hhigh _ h⟩)
    refine ⟨hqW, hqφ, ?_⟩
    rcases trichotomy (e := l) (b := b) hqW with h | h | ⟨t, ht, -, h⟩
    · exact absurd (Or.inl ((hlow q).1 h).1) hq'
    · have h1 := low_lt_high hqφ h
      rcases hφ.eq_or_mem_I hqW with h2 | h2
      · exact absurd h2 h1.ne
      · exact absurd h1.le h2.2
    · exact ⟨t, ht, h⟩
  refine ⟨hl.aleph0_le, hσ, low_sub, fun x hx y hy h => low_closed hx hy h, hpL,
    fun x hx y hy => low_lt_high hx hy,
    (mono_card fun x hx => (hlow x).2 hx).trans hl.card_low_le,
    ⟨fun x hx => ⟨hφ.maps x hx.1, by rw [hφ.idem x hx.1]; exact hx.2⟩, fun x hx => hφ.idem x hx.1,
      fun x hx y hy => hφ.chain x hx.1 y hy.1, fun x hx y hy => hφ.anti x hx.1 y hy.1⟩,
    fun x hx => hx.2, fun x hx => hx.1.1, disjoint_left.2 fun x hx hxL => ?_, ?_, ?_⟩
  · have h1 := low_lt_high hxL hx.2
    rcases hφ.eq_or_mem_I hx.1 with h2 | h2
    · exact h1.ne h2.symm
    · exact h2.1 h1.le
  · refine hφ.card_le_of_image hl.aleph0_le (fun q hq => (hrest q hq).1)
      ((mono_card ?_).trans hl.card_low_le)
    rintro _ ⟨q, hq, rfl⟩
    exact (hrest q hq).2.1
  · cases b
    · refine Or.inl fun q hq => ?_
      obtain ⟨-, -, t, ht, h1⟩ := hrest q hq
      refine (hr t ht).trans (mono_card fun c hc => ?_)
      have h2 : c ∈ Rg W false l t := hc.2 ⟨hc.1.1, hc.1.2⟩
      refine ⟨⟨⟨hc.1.1, ?_⟩, hc.1.2⟩, fun x hx => h1 (hc.2 ⟨hx.1.1, hx.2⟩)⟩
      rw [hc.1.2]
      exact ⟨h2.1.1, h2.2.1⟩
    · refine Or.inr fun K hK hpK hKup => ?_
      obtain ⟨t₀, ht₀, hpt⟩ := hp.2
      refine ⟨hl.aleph0_le.trans ((sig_le ht₀).trans (mono_card ?_)), fun T ψ hT hψ q hq => ?_⟩
      · rintro r ⟨hr0, hr1, hr2⟩
        exact ⟨⟨hr0.1, hr1⟩, hKup p hpK r hr0.1 (hpt.trans hr2)⟩
      · obtain ⟨-, -, t, ht, h1⟩ := hrest q hq
        obtain ⟨r, hr, h2, h3⟩ := hl.1.common ht ht₀
        exact (attack_middle hl hpK hKup ht₀ hpt hT hψ h3).trans
          (mono_card (Ins_mono ((Rg_mono h2).trans h1)))

/-- Classes contained in `X` remain when two spine partitions are glued. -/
lemma Ins_glue_left {D E X : Set P} {f g h : P → P} (hg : SpinePartition E g)
    (hDE : Disjoint D E) (h1 : EqOn h f D) (h2 : EqOn h g E) :
    Ins D f X ⊆ Ins (D ∪ E) h X := fun _ hc =>
  Ins_of_cls_eq hc (cls_glue hg hDE h1 h2 hc.1.1)

lemma Ins_glue_right {D E X : Set P} {f g h : P → P} (hf : SpinePartition D f)
    (hDE : Disjoint D E) (h1 : EqOn h f D) (h2 : EqOn h g E) :
    Ins E g X ⊆ Ins (D ∪ E) h X := by
  rw [union_comm D E]
  exact Ins_glue_left hf hDE.symm h2 h1

/-- The union of the two outer parts and the middle part. -/
lemma hasSpine_of_outer [ChainCover P] (hκ : ℵ₀ < κ) (hM : ∀ ν < κ, ℵ₀ ≤ ν → SpineUpTo ν)
    {Z L L' A K K' G : Set P} {p : P} {φ γ : P → P} (hu : Outer κ Z p L L' A φ σ)
    (hd : @Outer Pᵒᵈ _ κ Z p K K' G γ ρ) : HasSpine Z := by
  have hKup : ∀ x ∈ K, ∀ y ∈ Z, x ≤ y → y ∈ K := hd.closed
  have hK' : ∀ x ∈ K, ∀ y ∈ K', y < x := hd.L_lt
  have hI : ∀ q : P, @I Pᵒᵈ _ q = @I P _ q := fun q => I_dual (P := P) q
  -- the middle part
  have hMκ : #(L ∩ K : Set P) < κ := by
    refine (mono_card (B := {v ∈ L | ¬ v < p} ∪ {v ∈ K | ¬ p < v}) fun x hx => ?_).trans_lt
      (union_lt hκ.le (hu.card.trans_lt hu.lt) (lt_of_le_of_lt hd.card hd.lt))
    by_cases h : x < p
    · exact Or.inr ⟨hx.2, h.asymm⟩
    · exact Or.inl ⟨hx.1, h⟩
  obtain ⟨T, hTM, ⟨ψ, hψ⟩, hTst, hTa⟩ : ∃ T ⊆ L ∩ K, HasSpine T ∧
      (ℵ₀ ≤ #(L ∩ K : Set P) → Stable #(L ∩ K : Set P) (L ∩ K) T) ∧
      ∀ ψ, SpinePartition T ψ → ∀ q ∈ (L ∩ K) \ T,
        max #(L ∩ K : Set P) ℵ₀ ≤ #(Ins T ψ (I q)) := by
    by_cases h : ℵ₀ ≤ #(L ∩ K : Set P)
    · obtain ⟨T, hT⟩ := theorem_2 h (L ∩ K)
      refine ⟨T, hT.subset, hM _ hMκ h P T (mono_card hT.subset), fun _ => hT, fun ψ hψ q hq => ?_⟩
      rw [max_eq_left h]
      exact lemma_15_2 h (fun t ht => hT.lt ht) hψ (hT.le hq.1 hq.2)
    · exact ⟨L ∩ K, le_rfl, hasSpine_of_lt hκ hM hMκ, fun h' => absurd h' h,
        fun ψ _ q hq => absurd hq.1 hq.2⟩
  -- the lower part without the elements of the upper part
  have hγ : SpinePartition G γ := SpinePartition.dual (P := Pᵒᵈ) hd.spine
  have hidx : ∀ x ∈ G, γ x ∉ A := fun x hx h => by
    refine disjoint_left.1 hu.disj h (hu.closed p hu.p_mem _ (hd.A_sub (hγ.maps x hx)) ?_)
    exact (hK' p hd.p_mem _ (hd.idx x hx)).le
  have hγ' : SpinePartition (G \ A) γ :=
    ⟨fun x hx => ⟨hγ.maps x hx.1, hidx x hx.1⟩, fun x hx => hγ.idem x hx.1,
      fun x hx y hy => hγ.chain x hx.1 y hy.1, fun x hx y hy => hγ.anti x hx.1 y hy.1⟩
  have hGT : Disjoint (G \ A) T := disjoint_left.2 fun x hx hxT =>
    disjoint_left.1 hd.disj hx.1 (hTM hxT).2
  obtain ⟨χ₁, h1, h2, h3⟩ := hγ'.glue hψ hGT fun c hc d hd' => Or.inl (by
    have := hd.idx c hc.1.1
    rw [hc.2] at this
    exact (hK' d (hTM hd'.1).2 c this).le)
  have hdisj : Disjoint (G \ A ∪ T) A := disjoint_left.2 fun x hx hxA => by
    rcases hx with hx | hx
    · exact hx.2 hxA
    · exact disjoint_left.1 hu.disj hxA (hTM hx).1
  obtain ⟨χ, h4, h5, h6⟩ := h1.glue hu.spine hdisj fun c hc d hd' => Or.inl (by
    have hdL := hu.idx d hd'.1
    rw [hd'.2] at hdL
    rcases hc.1 with hc' | hc'
    · have h7 := hd.idx c hc'.1
      rw [← h2 hc', hc.2] at h7
      exact ((hK' p hd.p_mem c h7).trans (hu.L_lt p hu.p_mem d hdL)).le
    · exact (hu.L_lt c (hTM hc').1 d hdL).le)
  -- the number of classes
  have hiT : ∀ X, Ins T ψ X ⊆ Ins (G \ A ∪ T ∪ A) χ X := fun X =>
    (Ins_glue_right hγ' hGT h2 h3).trans (Ins_glue_left hu.spine hdisj h5 h6)
  have hiA : ∀ X, Ins A φ X ⊆ Ins (G \ A ∪ T ∪ A) χ X := fun X =>
    Ins_glue_right h1 hdisj h5 h6
  have hiG : ∀ X, Ins G γ X ⊆ Ins (G \ A ∪ T ∪ A) χ X := fun X c hc => by
    refine Ins_glue_left hu.spine hdisj h5 h6 (Ins_glue_left hψ hGT h2 h3 ?_)
    exact ⟨⟨⟨hc.1.1, hc.1.2 ▸ hidx c hc.1.1⟩, hc.1.2⟩, fun x hx => hc.2 ⟨hx.1.1, hx.2⟩⟩
  have hS : ∀ q ∈ Z \ (L ∪ A), σ ≤ #(Ins (G \ A ∪ T ∪ A) χ (I q)) := fun q hq => by
    rcases hu.attack with h | h
    · exact (h q hq).trans (mono_card (hiA _))
    · obtain ⟨h7, h8⟩ := h K hd.L_sub hd.p_mem hKup
      exact (h8 T ψ (hTst h7) hψ q hq).trans (mono_card (hiT _))
  have hS' : ∀ q ∈ Z \ (K ∪ G), ρ ≤ #(Ins (G \ A ∪ T ∪ A) χ (I q)) := fun q hq => by
    rcases hd.attack with h | h
    · have := h q hq
      rw [hI] at this
      exact this.trans (mono_card (hiG _))
    · have h7 := h L hu.L_sub hu.p_mem hu.closed
      have h9 : @Inter.inter (Set Pᵒᵈ) _ K L = @Inter.inter (Set P) _ L K :=
        inter_comm (α := P) K L
      rw [h9] at h7
      have h8 := h7.2 T ψ (stable_dual.2 (hTst h7.1)) hψ.dual q hq
      rw [hI] at h8
      exact h8.trans (mono_card (hiT _))
  -- the remaining elements
  let ν : Fin 3 → Cardinal.{u} := ![σ, ρ, max #(L ∩ K : Set P) ℵ₀]
  let R : Fin 3 → Set P := fun i => ![Z \ (L ∪ A), Z \ (K ∪ G), (L ∩ K) \ T] i \ (G \ A ∪ T ∪ A)
  obtain ⟨χ', h7, -⟩ := lemma_16 h4 ν (fun i => by
      fin_cases i
      · exact hu.le
      · exact hd.le
      · exact le_max_right _ _) R (fun i => disjoint_sdiff_left) (fun i => by
      refine (mono_card sdiff_subset).trans ?_
      fin_cases i
      · exact hu.rest
      · exact hd.rest
      · exact (mono_card sdiff_subset).trans (le_max_left _ _))
    (fun q => Ins (G \ A ∪ T ∪ A) χ (I q)) (fun i q hq => ⟨le_rfl, by
      have hq := hq.1
      fin_cases i
      · exact hS q hq
      · exact hS' q hq
      · exact (hTa ψ hψ q hq).trans (mono_card (hiT _))⟩)
    (fun _ => ∅) (fun i => by simp) (fun i => by simp)
  refine ⟨χ', ?_⟩
  convert h7 using 1
  refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ (iUnion_subset fun i => ?_))
  · by_cases h8 : x ∈ G \ A ∪ T ∪ A
    · exact Or.inl h8
    · have hxA : x ∉ A := fun h => h8 (Or.inr h)
      have hxG : x ∉ G := fun h => h8 (Or.inl (Or.inl ⟨h, hxA⟩))
      have hxT : x ∉ T := fun h => h8 (Or.inl (Or.inr h))
      refine Or.inr (mem_iUnion.2 ?_)
      by_cases hxL : x ∈ L
      · by_cases hxK : x ∈ K
        · exact ⟨2, ⟨⟨hxL, hxK⟩, hxT⟩, h8⟩
        · exact ⟨1, ⟨hx, fun h => h.elim hxK hxG⟩, h8⟩
      · exact ⟨0, ⟨hx, fun h => h.elim hxL hxA⟩, h8⟩
  · exact union_subset (union_subset (fun x hx => hd.A_sub hx.1)
      fun x hx => hu.L_sub (hTM hx).1) hu.A_sub
  · refine sdiff_subset.trans ?_
    fin_cases i
    · exact sdiff_subset
    · exact sdiff_subset
    · exact fun x hx => hu.L_sub hx.1.1

/-- **Proposition 27.** -/
theorem proposition_27 (hκ : ℵ₀ < κ) (hcof : κ.ord.cof = ℵ₀)
    (hM : ∀ ν < κ, ℵ₀ ≤ ν → SpineUpTo ν) (hS : ∀ ν < κ, ℵ₀ < ν → TowerSplit ν) :
    SpineUpTo κ := by
  have key : ∀ (P : Type u) [PartialOrder P] [ChainCover P] (Z h : Set P) (p : P), p ∈ Z →
      Tower κ {v ∈ Z | ¬ v < p} h → ∃ L L' A φ σ, Outer κ Z p L L' A φ σ := by
    intro P _ _ Z h p hp hV
    obtain ⟨bs, l, φ, h1, -, h2, h3, h4⟩ := proposition_26 hκ hcof hM hS hV
    have hpV : p ∈ {v ∈ Z | ¬ v < p} := ⟨hp, lt_irrefl p⟩
    rw [← h2] at hpV
    obtain ⟨k, hk⟩ := mem_iUnion.1 hpV
    exact ⟨_, _, _, _, _, exists_outer (h1 k).1 (h1 k).2 hk h3 (h4 k)⟩
  intro P _ _ Q hQ
  obtain ⟨T, hT⟩ := theorem_2 hκ.le Q
  refine hasSpine_of_stable hκ.le hQ hT (hasSpine_of_waves fun Q' hQ' ⟨x, hx⟩ => ?_)
  refine HasWave.of_comp hx (HasSpine.hasWave ?_ ⟨x, mem_comp_self _ _⟩)
  have hZT := (comp_subset_self hx).trans hQ'
  rcases ((mono_card (hZT.trans hT.subset)).trans hQ).lt_or_eq with hlt | heq
  · exact hasSpine_of_lt hκ hM hlt
  rcases lemma_19 hκ.le (light_comp hT hQ' hx) heq with ⟨h, hh⟩ | ⟨h, hh⟩ | h1
  · obtain ⟨-, -, φ, -, -, -, h3, -⟩ := proposition_26 hκ hcof hM hS hh
    exact ⟨φ, h3⟩
  · obtain ⟨-, -, φ, -, -, -, h3, -⟩ := proposition_26 (P := Pᵒᵈ) hκ hcof hM hS hh
    exact hasSpine_dual.1 ⟨φ, h3⟩
  · have hp := mem_comp_self Q' x
    obtain ⟨⟨h, hh⟩, h', hh'⟩ := h1 x hp
    obtain ⟨L, L', A, φ, σ, hu⟩ := key P _ h x hp hh
    obtain ⟨K, K', G, γ, ρ, hd⟩ := key Pᵒᵈ _ h' x hp hh'
    exact hasSpine_of_outer hκ hM hu hd

end AharoniKormanFishBone
