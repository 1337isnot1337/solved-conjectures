import Conjectures.ErdosKleitmanMaximalUnions.Upper

/-!
# Maximal unions of intersecting families: the lower bound for two colours

Lemma 4 (choices that survive recolouring), the symmetric chains and Lemma 5, and
Theorem 1(i): `log₂ M_2(n) / W_n → 1/2`.
-/

set_option linter.unusedSectionVars false

namespace ErdosKleitmanMaximalUnions

open Finset Filter
open scoped Topology

/-! ## Section 4: choices that survive recolouring -/

section Gadgets

variable {k : ℕ} {μ : Type*} [PartialOrder μ]

/-- In each colour the distinct comparable pairs of equal height form a matching. -/
def Matching (h : Fin k → μ → ℕ) : Prop :=
  ∀ j S T S' T', S < T → S' < T' → h j S = h j T → h j S' = h j T' →
    (S = S' ∨ S = T' ∨ T = S' ∨ T = T') → S = S' ∧ T = T'

/-- A group of positions with `opts` admissible choices. A position is a side (`true` for the left
set `L(S, Y)`, `false` for the right set `R(S, Y)`) and a marker. `sel o` lists the positions kept
by choice `o`, each with the colour it receives. -/
structure Gadget (h : Fin k → μ → ℕ) where
  opts : ℕ
  lvl : ℕ
  pos : Finset (Bool × μ)
  sel : Fin opts → Finset ((Bool × μ) × Fin k)
  opts_pos : 0 < opts
  level : ∀ p ∈ pos, if p.1 then ∀ j, h j p.2 ≤ lvl else ∀ j, lvl ≤ h j p.2
  sel_pos : ∀ o, ∀ x ∈ sel o, x.1 ∈ pos
  sel_list : ∀ o, ∀ x ∈ sel o, h x.2 x.1.2 = lvl
  sel_link : ∀ o, ∀ x ∈ sel o, ∃ S T, S < T ∧ h x.2 S = h x.2 T ∧ (true, S) ∈ pos ∧
    (false, T) ∈ pos ∧ (x.1 = (true, S) ∨ x.1 = (false, T))
  sel_one : ∀ o S T j, S < T → h j S = h j T → ((true, S), j) ∈ sel o →
    ((false, T), j) ∈ sel o → False
  cover : ∀ o o', o ≠ o' → ∀ p ∈ pos, ∃ j, (p, j) ∈ sel o ∨ (p, j) ∈ sel o'
  uncolorable : ∀ col : Bool × μ → Fin k, (∀ p ∈ pos, h (col p) p.2 = lvl) →
    (∀ S T, (true, S) ∈ pos → (false, T) ∈ pos → S ≤ T → col (true, S) ≠ col (false, T)) → False

variable {h : Fin k → μ → ℕ} [DecidableEq μ] {β : Type*} [Fintype β] [DecidableEq β]

/-- A set of the ground set `{z} ⊔ markers ⊔ base` which omits `z`. -/
def bset {m : ℕ} (S : Finset β) (Z : Finset (Fin m)) : Finset (Option (β ⊕ Fin m)) :=
  (S.disjSum Z).map Function.Embedding.some

/-- `L(S, Y)` for `p = (true, S)` and `R(S, Y)` for `p = (false, S)`. -/
def pset {m : ℕ} (e : μ ≃o Finset β) (p : Bool × μ) (Z : Finset (Fin m)) :
    Finset (Option (β ⊕ Fin m)) :=
  if p.1 then bset (e p.2) Z else (bset (e p.2) Z)ᶜ

lemma some_inl_mem_bset {m : ℕ} {S : Finset β} {Z : Finset (Fin m)} {x : β} :
    some (Sum.inl x) ∈ bset S Z ↔ x ∈ S := by simp [bset]

lemma some_inr_mem_bset {m : ℕ} {S : Finset β} {Z : Finset (Fin m)} {x : Fin m} :
    some (Sum.inr x) ∈ bset S Z ↔ x ∈ Z := by simp [bset]

lemma none_notMem_bset {m : ℕ} {S : Finset β} {Z : Finset (Fin m)} :
    (none : Option (β ⊕ Fin m)) ∉ bset S Z := by simp [bset]

lemma bset_subset {m : ℕ} {S T : Finset β} {Y Z : Finset (Fin m)} :
    bset S Y ⊆ bset T Z ↔ S ⊆ T ∧ Y ⊆ Z := by
  constructor
  · intro h
    exact ⟨fun x hx => some_inl_mem_bset.1 (h (some_inl_mem_bset.2 hx)),
      fun x hx => some_inr_mem_bset.1 (h (some_inr_mem_bset.2 hx))⟩
  · rintro ⟨h1, h2⟩
    exact map_subset_map.2 (disjSum_mono h1 h2)

/-- The finite form of **Lemma 4**. `P` are the disjoint anchor blocks of size `t`. -/
theorem lemma_four_finite (hk : 0 < k) (e : μ ≃o Finset β) (hmono : ∀ j, Monotone (h j))
    (hmatch : Matching h) {G : Type*} [Fintype G] [DecidableEq G] (g : G → Gadget h)
    (hdisj : ∀ a b, a ≠ b → Disjoint (g a).pos (g b).pos)
    (m t H n : ℕ) (hn : n = Fintype.card β + m + 1) (hkn : k ≤ n) (ht : 0 < t)
    (hH : ∀ j S, h j S ≤ H) (hlvl : ∀ a, (g a).lvl ≤ H)
    (P : Fin k → Finset (Fin m)) (hP : ∀ j, (P j).card = t)
    (hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (Ys : G → Finset (Finset (Fin m)))
    (hYs : ∀ a, ∀ Y ∈ Ys a, Y.card = m / 2 + 2 * k * t * (1 + H - (g a).lvl) ∧
      ∀ j, (Y ∩ P j).Nonempty ∧ ¬ P j ⊆ Y) :
    ∏ a, (g a).opts ^ (Ys a).card ≤ M k n := by
  classical
  set r : ℕ → ℕ := fun v => m / 2 + 2 * k * t * (1 + H - v) with hr
  set Pne : Fin k → Finset (Fin m) := fun j => (univ.erase j).biUnion P with hPne
  have hPnec : ∀ j, (Pne j).card ≤ k * t := by
    intro j
    refine card_biUnion_le.trans ?_
    rw [sum_congr rfl fun i _ => hP i, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_univ _ |>.trans_eq (Fintype.card_fin k))
  have hPPne : ∀ j, Disjoint (P j) (Pne j) := by
    intro j
    rw [hPne, disjoint_biUnion_right]
    exact fun i hi => hPd j i (ne_of_mem_erase hi).symm
  have hPsub : ∀ i j, i ≠ j → P i ⊆ Pne j := fun i j hij x hx =>
    mem_biUnion.2 ⟨i, mem_erase.2 ⟨hij, mem_univ _⟩, hx⟩
  have hkt : 0 < k * t := Nat.mul_pos hk ht
  have h2kt : 2 * k * t = 2 * (k * t) := by ring
  have hr_step : ∀ v w, v < w → w ≤ H → r w + 2 * (k * t) ≤ r v := by
    intro v w hvw hw
    have : 2 * (k * t) * (1 + H - w + 1) ≤ 2 * (k * t) * (1 + H - v) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, mul_one] at this
    simp only [hr, h2kt]
    omega
  have hr_low : ∀ v, v ≤ H → m / 2 + 2 * (k * t) ≤ r v := by
    intro v hv
    have : 2 * (k * t) * 1 ≤ 2 * (k * t) * (1 + H - v) := Nat.mul_le_mul_left _ (by omega)
    simp only [hr, h2kt]
    omega
  have hr_anti : ∀ v w, v ≤ w → r w ≤ r v := by
    intro v w hvw
    have : 2 * k * t * (1 + H - w) ≤ 2 * k * t * (1 + H - v) := Nat.mul_le_mul_left _ (by omega)
    simp only [hr]
    omega
  set blkY : Fin k → Bool → Finset (Fin m) → Finset (Fin m) :=
    fun j b Y => if b then Y ∪ Pne j else Y \ Pne j with hblkY
  set Sel : (∀ a, Ys a → Fin (g a).opts) → Fin k → Bool × μ → Finset (Fin m) → Prop :=
    fun σ j p Z => ∃ a, ∃ Y : Ys a, (p, j) ∈ (g a).sel (σ a Y) ∧ Z = Y.1 with hSel
  set Blk : Fin k → Bool × μ → Finset (Fin m) → Prop :=
    fun j p Z => ∃ a, ∃ Y : Ys a, ∃ q ∈ (g a).pos, h j q.2 ≠ (g a).lvl ∧ p = (!q.1, q.2) ∧
      Z = blkY j q.1 Y.1 with hBlk
  -- properties of the members of each class
  have hleft : ∀ σ j S Z, (Sel σ j (true, S) Z ∨ Blk j (true, S) Z) →
      r (h j S) ≤ Z.card ∧ m < 2 * Z.card ∧ (Z ∩ P j).Nonempty ∧
        (Z.card = r (h j S) → Sel σ j (true, S) Z) := by
    intro σ j S Z hZ
    rcases hZ with hs | ⟨a, Y, q, hq, hne, hpq, rfl⟩
    · have hs' := hs
      obtain ⟨a, Y, hx, rfl⟩ := hs'
      have hl : h j S = (g a).lvl := (g a).sel_list _ _ hx
      have hc : Y.1.card = r (h j S) := by rw [hl]; exact (hYs a _ Y.2).1
      have := hr_low _ (hH j S)
      exact ⟨hc.ge, by omega, ((hYs a _ Y.2).2 j).1, fun _ => hs⟩
    · have hq1 : q.1 = false := by
        have := congrArg Prod.fst hpq
        simpa using this.symm
      have hq2 : S = q.2 := congrArg Prod.snd hpq
      have hlev := (g a).level q hq
      rw [hq1, ite_eq_right Bool.false_ne_true, ← hq2] at hlev
      rw [← hq2] at hne
      have hlt : (g a).lvl < h j S := lt_of_le_of_ne (hlev j) (Ne.symm hne)
      have hstep := hr_step _ _ hlt (hH j S)
      have hc : Y.1.card = r (g a).lvl := (hYs a _ Y.2).1
      have hZ : blkY j q.1 Y.1 = Y.1 \ Pne j := by simp [hblkY, hq1]
      rw [hZ]
      have h1 := le_card_sdiff (Pne j) Y.1
      have h2 := hPnec j
      have h3 := hr_low _ (hH j S)
      refine ⟨by omega, by omega, ?_, fun h => by omega⟩
      obtain ⟨x, hx⟩ := ((hYs a _ Y.2).2 j).1
      rw [mem_inter] at hx
      exact ⟨x, mem_inter.2 ⟨mem_sdiff.2 ⟨hx.1, disjoint_left.1 (hPPne j) hx.2⟩, hx.2⟩⟩
  have hright : ∀ σ j T Z, (Sel σ j (false, T) Z ∨ Blk j (false, T) Z) →
      Z.card ≤ r (h j T) ∧ ¬ P j ⊆ Z ∧ (Z.card = r (h j T) → Sel σ j (false, T) Z) := by
    intro σ j T Z hZ
    rcases hZ with hs | ⟨a, Y, q, hq, hne, hpq, rfl⟩
    · have hs' := hs
      obtain ⟨a, Y, hx, rfl⟩ := hs'
      have hl : h j T = (g a).lvl := (g a).sel_list _ _ hx
      have hc : Y.1.card = r (h j T) := by rw [hl]; exact (hYs a _ Y.2).1
      exact ⟨hc.le, ((hYs a _ Y.2).2 j).2, fun _ => hs⟩
    · have hq1 : q.1 = true := by
        have := congrArg Prod.fst hpq
        simpa using this.symm
      have hq2 : T = q.2 := congrArg Prod.snd hpq
      have hlev := (g a).level q hq
      rw [hq1, ite_eq_left rfl, ← hq2] at hlev
      rw [← hq2] at hne
      have hlt : h j T < (g a).lvl := lt_of_le_of_ne (hlev j) hne
      have hlH : (g a).lvl ≤ H := hlvl a
      have hstep := hr_step _ _ hlt hlH
      have hc : Y.1.card = r (g a).lvl := (hYs a _ Y.2).1
      have hZ : blkY j q.1 Y.1 = Y.1 ∪ Pne j := by simp [hblkY, hq1]
      rw [hZ]
      have h1 := card_union_le Y.1 (Pne j)
      have h2 := hPnec j
      refine ⟨by omega, fun hsub => ?_, fun h => by omega⟩
      apply ((hYs a _ Y.2).2 j).2
      intro x hx
      exact (mem_union.1 (hsub hx)).resolve_right (disjoint_left.1 (hPPne j) hx)
  -- the classes are intersecting
  set anc : Fin k → Finset (Option (β ⊕ Fin m)) := fun j => bset ∅ (P j) with hanc
  set Cls : (∀ a, Ys a → Fin (g a).opts) → Fin k → Finset (Option (β ⊕ Fin m)) → Prop :=
    fun σ j X => X = anc j ∨ ∃ p Z, (Sel σ j p Z ∨ Blk j p Z) ∧ X = pset e p Z with hCls
  have hPne' : ∀ j, (P j).Nonempty := fun j => card_pos.1 (by rw [hP j]; exact ht)
  have hanc_left : ∀ (j : Fin k) (S : Finset β) (Z : Finset (Fin m)), (Z ∩ P j).Nonempty →
      ¬ Disjoint (anc j) (bset S Z) := by
    intro j S Z ⟨x, hx⟩ hd
    rw [mem_inter] at hx
    exact disjoint_left.1 hd (some_inr_mem_bset.2 hx.2) (some_inr_mem_bset.2 hx.1)
  have hanc_right : ∀ (j : Fin k) (S : Finset β) (Z : Finset (Fin m)), ¬ P j ⊆ Z →
      ¬ Disjoint (anc j) (bset S Z)ᶜ := by
    intro j S Z hsub hd
    obtain ⟨x, hx, hxZ⟩ := not_subset.1 hsub
    exact disjoint_left.1 hd (some_inr_mem_bset.2 hx)
      (mem_compl.2 fun h => hxZ (some_inr_mem_bset.1 h))
  have hanc_set : ∀ σ j p Z, (Sel σ j p Z ∨ Blk j p Z) → ¬ Disjoint (anc j) (pset e p Z) := by
    intro σ j p Z hZ
    obtain ⟨b, S⟩ := p
    cases b
    · exact hanc_right j _ _ (hright σ j S Z hZ).2.1
    · exact hanc_left j _ _ (hleft σ j S Z hZ).2.2.1
  have hcross : ∀ σ j S Z T Z', (Sel σ j (true, S) Z ∨ Blk j (true, S) Z) →
      (Sel σ j (false, T) Z' ∨ Blk j (false, T) Z') → S ≤ T → Z ⊆ Z' → False := by
    intro σ j S Z T Z' h1 h2 hST hZZ
    obtain ⟨hl1, -, -, hl4⟩ := hleft σ j S Z h1
    obtain ⟨hr1, -, hr3⟩ := hright σ j T Z' h2
    have hmonoST : h j S ≤ h j T := hmono j hST
    have h3 := hr_anti _ _ hmonoST
    have h4 := card_le_card hZZ
    have heq : h j S = h j T := by
      by_contra hne
      have := hr_step _ _ (lt_of_le_of_ne hmonoST hne) (hH j T)
      omega
    have hZeq : Z = Z' := eq_of_subset_of_card_le hZZ (by omega)
    obtain ⟨a, Y, hx, hY⟩ := hl4 (by omega)
    obtain ⟨a', Y', hx', hY'⟩ := hr3 (by omega)
    obtain ⟨S1, T1, hlt1, he1, hS1, hT1, hor1⟩ := (g a).sel_link _ _ hx
    obtain ⟨S0, T0, hlt0, he0, hS0, hT0, hor0⟩ := (g a').sel_link _ _ hx'
    have hS1S : S1 = S := by
      rcases hor1 with h | h
      · exact (congrArg Prod.snd h).symm
      · exact absurd (congrArg Prod.fst h) (by simp)
    have hT0T : T0 = T := by
      rcases hor0 with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · exact (congrArg Prod.snd h).symm
    rw [hS1S] at hlt1 he1 hS1
    rw [hT0T] at hlt0 he0 hT0
    dsimp only at hlt1 he1 hlt0 he0
    rcases eq_or_lt_of_le hST with hST' | hST'
    · subst hST'
      have := hmatch j S T1 S0 S hlt1 hlt0 he1 he0 (Or.inr (Or.inl rfl))
      exact hlt1.ne' this.2
    · have hTT : S = S ∧ T1 = T :=
        hmatch j S T1 S T hlt1 hST' he1 heq (Or.inl rfl)
      rw [hTT.2] at hT1
      have haa : a = a' := by
        by_contra hne
        exact disjoint_left.1 (hdisj a a' hne) hT1 hT0
      subst haa
      have hYY : Y = Y' := Subtype.ext (by rw [← hY, ← hY', hZeq])
      subst hYY
      exact (g a).sel_one _ S T j hST' heq hx hx'
  have hint : ∀ σ j X X', Cls σ j X → Cls σ j X' → ¬ Disjoint X X' := by
    intro σ j X X' hX hX'
    rcases hX with rfl | ⟨p, Z, hm, rfl⟩ <;> rcases hX' with rfl | ⟨p', Z', hm', rfl⟩
    · intro hd
      obtain ⟨x, hx⟩ := hPne' j
      exact disjoint_left.1 hd (some_inr_mem_bset.2 hx) (some_inr_mem_bset.2 hx)
    · exact hanc_set σ j p' Z' hm'
    · exact fun hd => hanc_set σ j p Z hm hd.symm
    · obtain ⟨b, S⟩ := p
      obtain ⟨b', T⟩ := p'
      cases b <;> cases b'
      · intro hd
        exact disjoint_left.1 hd (mem_compl.2 none_notMem_bset) (mem_compl.2 none_notMem_bset)
      · intro hd
        have h1 : bset (e T) Z' ⊆ bset (e S) Z := disjoint_compl_left_iff.1 hd
        rw [bset_subset] at h1
        exact hcross σ j T Z' S Z hm' hm (e.le_iff_le.1 h1.1) h1.2
      · intro hd
        have h1 : bset (e S) Z ⊆ bset (e T) Z' := disjoint_compl_right_iff.1 hd
        rw [bset_subset] at h1
        exact hcross σ j S Z T Z' hm hm' (e.le_iff_le.1 h1.1) h1.2
      · intro hd
        have h1 := (hleft σ j S Z hm).2.1
        have h2 := (hleft σ j T Z' hm').2.1
        have h3 : Disjoint Z Z' := disjoint_left.2 fun x hx hx' =>
          disjoint_left.1 hd (some_inr_mem_bset.2 hx) (some_inr_mem_bset.2 hx')
        have h4 := card_union_of_disjoint h3
        have h5 := card_le_univ (Z ∪ Z')
        rw [Fintype.card_fin] at h5
        omega
  set Fam : (∀ a, Ys a → Fin (g a).opts) → Finset (Finset (Option (β ⊕ Fin m))) :=
    fun σ => univ.filter fun X => ∃ j, Cls σ j X with hFam
  have hcol : ∀ σ, Colorable k (Fam σ) := by
    intro σ
    refine ⟨fun X => if h : ∃ j, Cls σ j X then h.choose else ⟨0, hk⟩, fun X hX Y hY hd heq => ?_⟩
    have h1 : ∃ j, Cls σ j X := (mem_filter.1 hX).2
    have h2 : ∃ j, Cls σ j Y := (mem_filter.1 hY).2
    simp only [dite_eq_left h1, dite_eq_left h2] at heq
    exact hint σ _ X Y h1.choose_spec (heq ▸ h2.choose_spec) hd
  choose U hsub hUcol hUmax using fun σ => exists_maximal_colorable (hcol σ)
  -- distinct choices give distinct maximal families
  have hinj : Function.Injective U := by
    intro σ σ' hUU
    by_contra hne
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
    obtain ⟨Y, hY⟩ := Function.ne_iff.1 ha
    have hmemF : ∀ τ j X, Cls τ j X → X ∈ U τ := fun τ j X h =>
      hsub τ (mem_filter.2 ⟨mem_univ _, j, h⟩)
    have hmemU : ∀ j X, Cls σ j X → X ∈ U σ := hmemF σ
    obtain ⟨col, hc⟩ := hUcol σ
    have hancU : ∀ j, anc j ∈ U σ := fun j => hmemU j _ (Or.inl rfl)
    have hancinj : Function.Injective fun j => col (anc j) := by
      intro i j hij
      by_contra hne'
      refine hc _ (hancU i) _ (hancU j) ?_ hij
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      rcases y with y | y
      · simp at hy
      · rw [inr_mem_disjSum] at hy
        exact disjoint_left.1 (hPd i j hne') hy (some_inr_mem_bset.1 hx')
    set π := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hancinj) with hπ
    have hπa : ∀ j, π.symm (col (anc j)) = j := fun j => π.symm_apply_apply j
    have hπc : ∀ X ∈ U σ, ∀ Z ∈ U σ, Disjoint X Z → π.symm (col X) ≠ π.symm (col Z) :=
      fun X hX Z hZ hd h => hc X hX Z hZ hd (π.symm.injective h)
    have hforce : ∀ q ∈ (g a).pos, pset e q Y.1 ∈ U σ →
        h (π.symm (col (pset e q Y.1))) q.2 = (g a).lvl := by
      intro q hq hqU
      set c := π.symm (col (pset e q Y.1)) with hcdef
      by_contra hne'
      set B := pset e (!q.1, q.2) (blkY c q.1 Y.1) with hB
      have hBU : B ∈ U σ :=
        hmemU c B (Or.inr ⟨_, _, Or.inr ⟨a, Y, q, hq, hne', rfl, rfl⟩, rfl⟩)
      have hd1 : Disjoint B (pset e q Y.1) := by
        obtain ⟨b, S⟩ := q
        cases b
        · simp only [hB, pset, hblkY, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact disjoint_compl_right_iff.2 (bset_subset.2 ⟨Finset.Subset.refl _,
            sdiff_subset⟩)
        · simp only [hB, pset, hblkY, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact disjoint_compl_left_iff.2 (bset_subset.2 ⟨Finset.Subset.refl _,
            subset_union_left⟩)
      have hd2 : ∀ l, l ≠ c → Disjoint B (anc l) := by
        intro l hl
        obtain ⟨b, S⟩ := q
        cases b
        · simp only [hB, pset, hblkY, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          refine disjoint_left.2 fun x hx hx' => ?_
          obtain ⟨y, hy, rfl⟩ := mem_map.1 hx'
          rcases y with y | y
          · simp at hy
          · rw [inr_mem_disjSum] at hy
            exact (mem_sdiff.1 (some_inr_mem_bset.1 hx)).2 (hPsub l c hl hy)
        · simp only [hB, pset, hblkY, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine disjoint_compl_left_iff.2 (bset_subset.2 ⟨empty_subset _, ?_⟩)
          exact (hPsub l c hl).trans subset_union_right
      have hBc : π.symm (col B) = c := by
        by_contra hne''
        exact hπc B hBU _ (hancU _) (hd2 _ hne'') (hπa _).symm
      exact hπc B hBU _ hqU hd1 hBc
    have hall : ∀ q ∈ (g a).pos, pset e q Y.1 ∈ U σ := by
      intro q hq
      obtain ⟨j, hj | hj⟩ := (g a).cover _ _ hY q hq
      · exact hmemU j _ (Or.inr ⟨q, Y.1, Or.inl ⟨a, Y, hj, rfl⟩, rfl⟩)
      · rw [hUU]
        exact hmemF σ' j _ (Or.inr ⟨q, Y.1, Or.inl ⟨a, Y, hj, rfl⟩, rfl⟩)
    refine (g a).uncolorable (fun q => π.symm (col (pset e q Y.1)))
      (fun q hq => hforce q hq (hall q hq)) fun S T hS hT hST => ?_
    refine hπc _ (hall _ hS) _ (hall _ hT) ?_
    simp only [pset, Bool.false_eq_true, ↓reduceIte]
    exact disjoint_compl_right_iff.2
      (bset_subset.2 ⟨e.le_iff_le.2 hST, Finset.Subset.refl _⟩)
  have hcard : Fintype.card (Option (β ⊕ Fin m)) = n := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, hn]
  have := card_le_unionCount hk hkn (Fintype.equivFinOfCardEq hcard) U hinj
    (fun σ => ⟨hUcol σ, hUmax σ⟩)
  refine le_trans (le_of_eq ?_) this
  rw [Fintype.card_pi]
  refine prod_congr rfl fun a _ => ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

end Gadgets

/-! ### Counting the base sets -/

lemma choose_two_le {M r : ℕ} (h : M + 1 ≤ 2 * r) : M.choose r * 2 ≤ (M + 1).choose r := by
  obtain ⟨r, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  rw [Nat.choose_succ_succ' M r]
  suffices M.choose (r + 1) ≤ M.choose r by omega
  have h1 := Nat.choose_succ_right_eq M r
  have h2 : M.choose r * (M - r) ≤ M.choose r * (r + 1) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right (h1.le.trans h2) (by omega)

lemma choose_sub_mul_two_pow {m r t : ℕ} (hm : m < 2 * r) (ht : t ≤ m) :
    (m - t).choose r * 2 ^ t ≤ m.choose r := by
  induction t with
  | zero => simp
  | succ t ih =>
    refine le_trans ?_ (ih (by omega))
    have h := choose_two_le (M := m - (t + 1)) (r := r) (by omega)
    rw [show m - (t + 1) + 1 = m - t by omega] at h
    calc (m - (t + 1)).choose r * 2 ^ (t + 1)
        = ((m - (t + 1)).choose r * 2) * 2 ^ t := by ring
      _ ≤ (m - t).choose r * 2 ^ t := Nat.mul_le_mul_right _ h

lemma choose_sub_sub_mul {m r t : ℕ} (hm : 3 * r ≤ 2 * m) (htr : t ≤ r) (htm : t ≤ m) :
    (m - t).choose (r - t) * 3 ^ t ≤ m.choose r * 2 ^ t := by
  induction t generalizing m r with
  | zero => simp
  | succ t ih =>
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    have h1 := ih (m := m) (r := r) (by omega) (by omega) (by omega)
    have h2 : m.choose r * 3 ≤ (m + 1).choose (r + 1) * 2 := by
      have h3 := Nat.add_one_mul_choose_eq m r
      have h4 : (m + 1) * (m.choose r * 3) ≤ (m + 1) * ((m + 1).choose (r + 1) * 2) := by
        calc (m + 1) * (m.choose r * 3) = ((m + 1) * m.choose r) * 3 := by ring
          _ = (m + 1).choose (r + 1) * (3 * (r + 1)) := by rw [h3]; ring
          _ ≤ (m + 1).choose (r + 1) * (2 * (m + 1)) := Nat.mul_le_mul_left _ hm
          _ = (m + 1) * ((m + 1).choose (r + 1) * 2) := by ring
      exact Nat.le_of_mul_le_mul_left h4 (by omega)
    rw [show m + 1 - (t + 1) = m - t by omega, show r + 1 - (t + 1) = r - t by omega]
    calc (m - t).choose (r - t) * 3 ^ (t + 1) = ((m - t).choose (r - t) * 3 ^ t) * 3 := by ring
      _ ≤ (m.choose r * 2 ^ t) * 3 := Nat.mul_le_mul_right _ h1
      _ = (m.choose r * 3) * 2 ^ t := by ring
      _ ≤ ((m + 1).choose (r + 1) * 2) * 2 ^ t := Nat.mul_le_mul_right _ h2
      _ = (m + 1).choose (r + 1) * 2 ^ (t + 1) := by ring

/-- Almost every `r`-set meets every block in a proper nonempty part. -/
lemma card_good_sets {k m t r : ℕ} (hm : m < 2 * r) (h3 : 3 * r ≤ 2 * m) (htr : t ≤ r)
    (htm : t ≤ m) (P : Fin k → Finset (Fin m)) (hP : ∀ j, (P j).card = t) :
    (1 - k * ((1 / 2 : ℝ) ^ t + (2 / 3 : ℝ) ^ t)) * m.choose r
      ≤ (((univ : Finset (Fin m)).powersetCard r).filter fun Y =>
          ∀ j, (Y ∩ P j).Nonempty ∧ ¬ P j ⊆ Y).card := by
  set all := (univ : Finset (Fin m)).powersetCard r with hall
  set good := all.filter fun Y => ∀ j, (Y ∩ P j).Nonempty ∧ ¬ P j ⊆ Y with hgood
  have hsub : all ⊆ good ∪ univ.biUnion fun j =>
      (P j)ᶜ.powersetCard r ∪ ((P j)ᶜ.powersetCard (r - t)).image (· ∪ P j) := by
    intro Y hY
    by_cases h : ∀ j, (Y ∩ P j).Nonempty ∧ ¬ P j ⊆ Y
    · exact mem_union_left _ (mem_filter.2 ⟨hY, h⟩)
    obtain ⟨j, hj⟩ := not_forall.1 h
    refine mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, ?_⟩)
    have hYc := (mem_powersetCard.1 hY).2
    rw [not_and_or, not_not, not_nonempty_iff_eq_empty] at hj
    rcases hj with hj | hj
    · refine mem_union_left _ (mem_powersetCard.2 ⟨fun x hx => mem_compl.2 fun hxP => ?_, hYc⟩)
      have : x ∈ Y ∩ P j := mem_inter.2 ⟨hx, hxP⟩
      simp [hj] at this
    · refine mem_union_right _ (mem_image.2 ⟨Y \ P j, mem_powersetCard.2
        ⟨fun x hx => mem_compl.2 (mem_sdiff.1 hx).2, ?_⟩, sdiff_union_of_subset hj⟩)
      rw [card_sdiff_of_subset hj, hYc, hP]
  have hc : all.card ≤ good.card + k * ((m - t).choose r + (m - t).choose (r - t)) := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine card_biUnion_le.trans ?_
    have : ∀ j : Fin k, ((P j)ᶜ.powersetCard r
        ∪ ((P j)ᶜ.powersetCard (r - t)).image (· ∪ P j)).card
          ≤ (m - t).choose r + (m - t).choose (r - t) := by
      intro j
      have hcc : ((P j)ᶜ).card = m - t := by rw [card_compl, Fintype.card_fin, hP]
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans ?_))
      · rw [card_powersetCard, hcc]
      · rw [card_powersetCard, hcc]
    refine (sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hall' : all.card = m.choose r := by
    rw [hall, card_powersetCard, card_univ, Fintype.card_fin]
  have h1 : ((m - t).choose r : ℝ) ≤ (1 / 2) ^ t * m.choose r := by
    rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast choose_sub_mul_two_pow hm htm
  have h2 : ((m - t).choose (r - t) : ℝ) ≤ (2 / 3) ^ t * m.choose r := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((2 : ℝ) ^ t)]
    exact_mod_cast choose_sub_sub_mul h3 htr htm
  have h4 : (m.choose r : ℝ)
      ≤ good.card + k * ((m - t).choose r + (m - t).choose (r - t)) := by
    rw [← hall']
    exact_mod_cast hc
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg (α := ℝ) k)
  linarith

/-- The levels `m/2 + d` with `d` small are as large as the middle one. -/
lemma choose_near_middle {m d : ℕ} (hm : 0 < m) (hx : 4 * d + 2 ≤ m) :
    (1 - d * ((4 * d + 2 : ℝ) / m)) * W m ≤ m.choose (m / 2 + d) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set x : ℝ := (4 * d + 2 : ℝ) / m with hx'
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx', div_le_one hm0]
    exact_mod_cast hx
  have key : ∀ i, i ≤ d → (1 - i * x) * W m ≤ m.choose (m / 2 + i) := by
    intro i
    induction i with
    | zero => simp [W]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := Nat.choose_succ_right_eq m (m / 2 + i)
      set a := m / 2 + i with ha
      have ham : a ≤ m := by omega
      have h3 : (1 - x) * m.choose a ≤ m.choose (a + 1) := by
        have h4 : (m.choose (a + 1) : ℝ) * (a + 1) = m.choose a * ((m : ℝ) - a) := by
          have := congrArg (Nat.cast : ℕ → ℝ) h2
          push_cast [Nat.cast_sub ham] at this
          exact this
        have h5 : (1 - x) * (a + 1) ≤ (m : ℝ) - a := by
          have h6 : (m : ℝ) ≤ 2 * (a + 1) := by exact_mod_cast (show m ≤ 2 * (a + 1) by omega)
          have h7 : 2 * (a : ℝ) + 1 - m ≤ 2 * d + 1 := by
            have : (2 * a + 1 : ℝ) ≤ m + (2 * d + 1) := by
              exact_mod_cast (show 2 * a + 1 ≤ m + (2 * d + 1) by omega)
            linarith
          have h8 : 2 * (d : ℝ) + 1 ≤ x * (a + 1) := by
            have h9 : x * (m / 2) = 2 * d + 1 := by
              rw [hx']; field_simp; ring
            have h10 := mul_le_mul_of_nonneg_left (show (m : ℝ) / 2 ≤ a + 1 by linarith) hx0
            linarith
          linarith
        have h11 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (m.choose a))
        refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < a + 1 by positivity)
        linarith
      rw [show m / 2 + (i + 1) = a + 1 by omega]
      refine le_trans ?_ h3
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by linarith))
      have h12 : 0 ≤ (i : ℝ) * x * x * W m := by positivity
      push_cast
      linarith [show (1 - x) * ((1 - i * x) * W m)
        = (1 - (i + 1) * x) * W m + (i : ℝ) * x * x * W m by ring]
  exact key d le_rfl

lemma W_ratio_tendsto : Tendsto (fun n : ℕ => (W (n + 1) : ℝ) / W n) atTop (𝓝 2) := by
  have key : ∀ n : ℕ, |(W (n + 1) : ℝ) / W n - 2| ≤ 2 * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hW : (0 : ℝ) < W n := by exact_mod_cast W_pos n
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩
    · have h1 : W (2 * a + 1) * (a + 1) = (2 * a + 1) * W (2 * a) := by
        have h2 := W_odd a
        have h3 := Nat.succ_mul_centralBinom_succ a
        rw [W_even]
        rw [← h2] at h3
        nlinarith
      have h4 : (W (2 * a + 1) : ℝ) * (a + 1) = (2 * a + 1) * W (2 * a) := by exact_mod_cast h1
      have h5 : (W (2 * a + 1) : ℝ) / W (2 * a) - 2 = -(1 / (a + 1)) := by
        rw [div_sub' hW.ne', div_eq_iff hW.ne']
        field_simp
        linear_combination h4
      rw [h5, abs_neg, abs_of_nonneg (by positivity), mul_one_div,
        div_le_div_iff₀ (by positivity) hn1]
      push_cast
      linarith
    · have h1 : W (2 * a + 1 + 1) = 2 * W (2 * a + 1) := by
        rw [show 2 * a + 1 + 1 = 2 * (a + 1) by ring, W_even, W_odd]
      rw [h1, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, div_self hW.ne', mul_one, sub_self,
        abs_zero]
      positivity
  have h0 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rwa [mul_zero] at this
  have h1 := squeeze_zero_norm (f := fun n : ℕ => (W (n + 1) : ℝ) / W n - 2) key h0
  have h2 := h1.add_const 2
  rw [zero_add] at h2
  exact h2.congr fun n => by ring

lemma W_shift_tendsto (c : ℕ) :
    Tendsto (fun n : ℕ => (W n : ℝ) / W (n + c)) atTop (𝓝 ((1 / 2) ^ c)) := by
  induction c with
  | zero =>
    rw [pow_zero]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [add_zero, div_self (by exact_mod_cast (W_pos n).ne')]
  | succ c ih =>
    have h := (W_ratio_tendsto.comp (tendsto_add_atTop_nat c)).inv₀ (by norm_num)
    have h2 := ih.mul h
    rw [← one_div, ← pow_succ] at h2
    refine h2.congr fun n => ?_
    have h1 : (W (n + c) : ℝ) ≠ 0 := by exact_mod_cast (W_pos _).ne'
    have h3 : (W (n + c + 1) : ℝ) ≠ 0 := by exact_mod_cast (W_pos _).ne'
    simp only [Function.comp_apply, inv_div]
    rw [← add_assoc]
    field_simp

lemma clog_two_le {n : ℕ} (hn : 1 ≤ n) : (Nat.clog 2 n : ℝ) ≤ 2 * Real.log n + 1 := by
  have h1 : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have h2 := Real.natLog_le_logb n 2
  have h3 : Real.logb 2 n ≤ 2 * Real.log n := by
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have := Real.log_two_gt_d9
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.log 2 by linarith) hl
    linarith
  have h4 := (Nat.cast_le (α := ℝ)).2 h1
  push_cast at h4 h2
  linarith

/-- `⌈log₂ n⌉²` is negligible compared with `n`. -/
lemma clog_sq_le (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * (Nat.clog 2 n : ℝ) ^ 2 ≤ n := by
  have h : Tendsto (fun n : ℕ => (2 * Real.log n + 1) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : ∀ a : ℕ, Tendsto (fun x : ℝ => Real.log x ^ a / x) atTop (𝓝 0) := by
      intro a
      have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 a one_ne_zero
      simpa using this
    have h2 := (((h1 2).const_mul 4).add ((h1 1).const_mul 4)).add (h1 0)
    simp only [mul_zero, add_zero] at h2
    refine (h2.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, pow_zero, pow_one]
    ring
  have hC : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  filter_upwards [h.eventually (eventually_le_nhds hC), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_le_iff₀ hn0] at hn
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (clog_two_le hn1) 2
  have h3 : (|C| + 1) * (Nat.clog 2 n : ℝ) ^ 2 ≤ n := by
    have := mul_le_mul_of_nonneg_left (h1.trans hn) (show 0 ≤ |C| + 1 by positivity)
    have e : (|C| + 1) * (1 / (|C| + 1) * (n : ℝ)) = n := by field_simp
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h3
  linarith [le_abs_self C]

/-- **Lemma 4.** If the positions of finitely many groups are disjoint, then for every `ε > 0`
and all large `n`, `log₂ M_k(n) ≥ ((∑ log₂ opts) / 2^{q+1} - ε) W_n`, where `q` is the number of
marker coordinates. -/
theorem lemma_four {k : ℕ} (hk : 0 < k) {μ β : Type*} [PartialOrder μ] [Fintype μ]
    [DecidableEq μ] [Fintype β] [DecidableEq β] (e : μ ≃o Finset β) {h : Fin k → μ → ℕ}
    (hmono : ∀ j, Monotone (h j)) (hmatch : Matching h) {G : Type*} [Fintype G] [DecidableEq G]
    (g : G → Gadget h) (hdisj : ∀ a b, a ≠ b → Disjoint (g a).pos (g b).pos)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ((∑ a, Real.logb 2 (g a).opts) / 2 ^ (Fintype.card β + 1) - ε) * W n
        ≤ Real.logb 2 (M k n) := by
  set q := Fintype.card β with hq
  set Λ := ∑ a, Real.logb 2 (g a).opts with hΛ
  set c : ℝ := (1 / 2) ^ (q + 1) with hc
  have hL0 : ∀ a, 0 ≤ Real.logb 2 (g a).opts := fun a =>
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (g a).opts_pos)
  have hΛ0 : 0 ≤ Λ := sum_nonneg fun a _ => hL0 a
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set δ := min (ε / (2 * Λ + 2)) c with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) hc0
  have hδc : δ ≤ c := min_le_right _ _
  set H := (univ.sup fun x : Fin k × μ => h x.1 x.2) ⊔ (univ.sup fun a => (g a).lvl) with hH
  have hHh : ∀ j S, h j S ≤ H := fun j S =>
    le_trans (le_sup (f := fun x : Fin k × μ => h x.1 x.2) (mem_univ (j, S))) le_sup_left
  have hHl : ∀ a, (g a).lvl ≤ H := fun a =>
    le_trans (le_sup (f := fun a => (g a).lvl) (mem_univ a)) le_sup_right
  set K : ℕ := 2 * k * (1 + H) with hK
  have htpow : ∀ᶠ n : ℕ in atTop,
      (k : ℝ) * ((1 / 2 : ℝ) ^ Nat.clog 2 n + (2 / 3 : ℝ) ^ Nat.clog 2 n) ≤ δ / 2 := by
    have h1 : Tendsto (fun n : ℕ => Nat.clog 2 n) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_gt_atTop (2 ^ b)] with n hn
      exact ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 hn).le
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).add (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
      (by norm_num))).const_mul (k : ℝ)
    rw [add_zero, mul_zero] at h2
    exact (h2.comp h1).eventually (eventually_le_nhds (by positivity))
  have hratio : ∀ᶠ n : ℕ in atTop, c - δ ≤ (W (n - (q + 1)) : ℝ) / W n := by
    have h1 := (W_shift_tendsto (q + 1)).comp (tendsto_sub_atTop_nat (q + 1))
    have h2 : Tendsto (fun n : ℕ => (W (n - (q + 1)) : ℝ) / W n) atTop (𝓝 c) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (q + 1)] with n hn
      rw [Function.comp_apply, Nat.sub_add_cancel hn]
    exact h2.eventually (eventually_ge_nhds (by linarith))
  filter_upwards [htpow, hratio, clog_sq_le (100 * (K : ℝ) ^ 2 / δ), clog_sq_le (100 * K),
    clog_sq_le 100, eventually_ge_atTop (2 * (q + 1) + k + 20)] with n h1 h2 h3 h4 h5 h6
  set t := Nat.clog 2 n with ht
  set m := n - (q + 1) with hm
  have ht1 : 1 ≤ t := Nat.clog_pos (by norm_num) (by omega)
  have hnm : n ≤ 2 * m := by omega
  have h4' : 100 * K * t ^ 2 ≤ n := by exact_mod_cast h4
  have h5' : 100 * t ^ 2 ≤ n := by exact_mod_cast h5
  have htt : t ≤ t ^ 2 := Nat.le_self_pow two_ne_zero t
  have hKt : 50 * (K * t) ≤ m := by
    have h8 : 100 * K * t ≤ 100 * K * t ^ 2 := Nat.mul_le_mul_left _ htt
    have h9 : 100 * (K * t) = 100 * K * t := by ring
    omega
  have htm : 50 * t ≤ m := by omega
  have hK1 : 2 * k ≤ K := by
    have : 2 * k * 1 ≤ 2 * k * (1 + H) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hktm : k * t ≤ m := by
    have : k * t ≤ K * t := Nat.mul_le_mul_right _ (by omega)
    omega
  set P : Fin k → Finset (Fin m) := fun j =>
    univ.filter fun x => j.val * t ≤ x.val ∧ x.val < (j.val + 1) * t with hPdef
  have hPc : ∀ j, (P j).card = t := by
    intro j
    have hjm : (j.val + 1) * t ≤ m := (Nat.mul_le_mul_right _ j.isLt).trans hktm
    have : (P j).map Fin.valEmbedding = Finset.Ico (j.val * t) ((j.val + 1) * t) := by
      ext x
      simp only [hPdef, Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_Ico]
      exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun h => ⟨⟨x, h.2.trans_le hjm⟩, h, rfl⟩⟩
    rw [← card_map Fin.valEmbedding, this, Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
  have hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    refine disjoint_left.2 fun x hi hj => hij (Fin.ext ?_)
    simp only [hPdef, mem_filter, mem_univ, true_and] at hi hj
    have a1 : i.val < j.val + 1 := Nat.lt_of_mul_lt_mul_right (hi.1.trans_lt hj.2)
    have a2 : j.val < i.val + 1 := Nat.lt_of_mul_lt_mul_right (hj.1.trans_lt hi.2)
    omega
  set rr : G → ℕ := fun a => m / 2 + 2 * k * t * (1 + H - (g a).lvl) with hrr
  set Ys : G → Finset (Finset (Fin m)) := fun a =>
    ((univ : Finset (Fin m)).powersetCard (rr a)).filter fun Y =>
      ∀ j, (Y ∩ P j).Nonempty ∧ ¬ P j ⊆ Y with hYsdef
  have hfin := lemma_four_finite hk e hmono hmatch g hdisj m t H n (by omega) (by omega) (by omega)
    hHh hHl P hPc hPd Ys (fun a Y hY => by
      simp only [hYsdef, mem_filter, mem_powersetCard] at hY
      exact ⟨hY.1.2, hY.2⟩)
  -- each group has almost `W_m` base sets
  have hcount : ∀ a, (1 - δ) * W m ≤ (Ys a).card := by
    intro a
    set d := 2 * k * t * (1 + H - (g a).lvl) with hd
    have hdK : d ≤ K * t := by
      have : 2 * k * t * (1 + H - (g a).lvl) ≤ 2 * k * t * (1 + H) :=
        Nat.mul_le_mul_left _ (by omega)
      have e1 : 2 * k * t * (1 + H) = K * t := by rw [hK]; ring
      omega
    have htd : t ≤ m / 2 := by omega
    have hdt : 0 < d := by
      have := hHl a
      exact Nat.mul_pos (Nat.mul_pos (by omega) ht1) (by omega)
    have hgs := card_good_sets (k := k) (m := m) (t := t) (r := m / 2 + d) (by omega) (by omega)
      (by omega) (by omega) P hPc
    have hnear := choose_near_middle (m := m) (d := d) (by omega) (by omega)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h7 : (d : ℝ) * ((4 * d + 2 : ℝ) / m) ≤ δ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hm0]
      have h8 : (d : ℝ) ≤ K * t := by exact_mod_cast hdK
      have h9 : (1 : ℝ) ≤ d := by exact_mod_cast hdt
      have h10 : (d : ℝ) * (4 * d + 2) ≤ 6 * (K * t) ^ 2 := by
        have h11 := mul_le_mul h8 h8 (by positivity) (by positivity)
        have h12 := mul_le_mul_of_nonneg_left h9 (show (0 : ℝ) ≤ d by positivity)
        linarith [show (d : ℝ) * (4 * d + 2) = 4 * (d * d) + 2 * (d * 1) by ring,
          show 6 * ((K : ℝ) * t) ^ 2 = 6 * ((K * t) * (K * t)) by ring]
      have h13 : 100 * ((K : ℝ) * t) ^ 2 ≤ δ * n := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hδ0] at h3
        linarith [show 100 * ((K : ℝ) * t) ^ 2 = 100 * (K : ℝ) ^ 2 * (t : ℝ) ^ 2 by ring]
      have h14 : (n : ℝ) ≤ 2 * m := by exact_mod_cast hnm
      have h15 := mul_le_mul_of_nonneg_left h14 hδ0.le
      have h16 : 0 ≤ ((K : ℝ) * t) ^ 2 := by positivity
      linarith
    set y : ℝ := (k : ℝ) * ((1 / 2 : ℝ) ^ t + (2 / 3 : ℝ) ^ t) with hy
    set z : ℝ := (d : ℝ) * ((4 * d + 2 : ℝ) / m) with hz
    have hz0 : 0 ≤ z := by positivity
    have hy0 : 0 ≤ y := by positivity
    have hδ1 : δ ≤ 1 := hδc.trans hc1
    have hW0 : (0 : ℝ) ≤ W m := Nat.cast_nonneg _
    calc (1 - δ) * (W m : ℝ) ≤ (1 - y) * ((1 - z) * W m) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hW0
          have := mul_nonneg hy0 hz0
          linarith [show (1 - y) * (1 - z) = 1 - y - z + y * z by ring]
      _ ≤ (1 - y) * m.choose (m / 2 + d) :=
          mul_le_mul_of_nonneg_left hnear (by linarith)
      _ ≤ (Ys a).card := hgs
  have hMpos : 0 < M k n := unionCount_pos hk (by simp; omega)
  have hlog : ∑ a, ((Ys a).card : ℝ) * Real.logb 2 (g a).opts ≤ Real.logb 2 (M k n) := by
    have hpos : ∀ a, (0 : ℝ) < ((g a).opts : ℝ) ^ (Ys a).card := fun a =>
      pow_pos (by exact_mod_cast (g a).opts_pos) _
    have h7 : Real.logb 2 (∏ a, ((g a).opts : ℝ) ^ (Ys a).card)
        = ∑ a, ((Ys a).card : ℝ) * Real.logb 2 (g a).opts := by
      rw [Real.logb_prod _ _ fun a _ => (hpos a).ne']
      exact sum_congr rfl fun a _ => Real.logb_pow _ _ _
    rw [← h7]
    exact Real.logb_le_logb_of_le (by norm_num) (prod_pos fun a _ => hpos a)
      (by exact_mod_cast hfin)
  have hδ1 : δ ≤ 1 := hδc.trans hc1
  have hWm0 : (0 : ℝ) ≤ W m := Nat.cast_nonneg _
  have h8 : (1 - δ) * W m * Λ ≤ Real.logb 2 (M k n) := by
    refine le_trans ?_ hlog
    rw [hΛ, mul_sum]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hcount a) (hL0 a)
  have hWn : (0 : ℝ) < W n := by exact_mod_cast W_pos n
  have h9 : (c - δ) * W n ≤ W m := (le_div_iff₀ hWn).1 h2
  have h10 : Λ / 2 ^ (q + 1) - ε ≤ (1 - δ) * (c - δ) * Λ := by
    have h11 : Λ / 2 ^ (q + 1) = c * Λ := by rw [hc, div_pow, one_pow]; ring
    have h12 : δ * (2 * Λ + 2) ≤ ε := by
      have := min_le_left (ε / (2 * Λ + 2)) c
      rw [← hδ, le_div_iff₀ (by positivity)] at this
      exact this
    have h13 : c - 2 * δ ≤ (1 - δ) * (c - δ) := by
      have h14 := mul_le_mul_of_nonneg_left hc1 hδ0.le
      have h15 := sq_nonneg δ
      linarith [show (1 - δ) * (c - δ) = c - δ - δ * c + δ ^ 2 by ring]
    have h16 := mul_le_mul_of_nonneg_right h13 hΛ0
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right h10 hWn.le) (le_trans ?_ h8)
  have h17 := mul_le_mul_of_nonneg_left h9 (show (0 : ℝ) ≤ (1 - δ) * Λ by
    exact mul_nonneg (by linarith) hΛ0)
  linarith

/-! ## Section 5: alternating links on the Greene–Kleitman chains -/

section Parens

variable {d : ℕ}

/-- The excess of ones over zeros in the suffix of the word `P` starting at `s`. -/
def exc (P : Finset (Fin d)) (s : ℕ) : ℤ :=
  ∑ i : Fin d, if s ≤ i.val then (if i ∈ P then 1 else -1) else 0

/-- The number of free (unmatched) ones: the largest suffix excess. -/
def free (P : Finset (Fin d)) : ℤ := (range (d + 1)).sup' nonempty_range_add_one (exc P)

lemma exc_le_free (P : Finset (Fin d)) {s : ℕ} (hs : s ≤ d) : exc P s ≤ free P :=
  le_sup' (exc P) (mem_range.2 (by omega))

lemma exc_top (P : Finset (Fin d)) : exc P d = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [ite_eq_right (not_le.2 i.isLt)]

lemma free_nonneg (P : Finset (Fin d)) : 0 ≤ free P := exc_top P ▸ exc_le_free P le_rfl

lemma exists_exc_eq_free (P : Finset (Fin d)) : ∃ s, s ≤ d ∧ exc P s = free P := by
  obtain ⟨s, hs, h⟩ := exists_mem_eq_sup' nonempty_range_add_one (exc P)
  exact ⟨s, by rw [mem_range] at hs; omega, h.symm⟩

lemma exc_step (P : Finset (Fin d)) (j : Fin d) :
    exc P j.val = exc P (j.val + 1) + (if j ∈ P then 1 else -1) := by
  have h : ∀ i : Fin d,
      (if j.val ≤ i.val then (if i ∈ P then (1 : ℤ) else -1) else 0)
        = (if j.val + 1 ≤ i.val then (if i ∈ P then (1 : ℤ) else -1) else 0)
          + (if i = j then (if j ∈ P then 1 else -1) else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp
    · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [ite_eq_right hij, add_zero]
      exact if_congr (by omega) rfl rfl
  unfold exc
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_ite_eq' univ j, ite_eq_left (mem_univ _)]

lemma exc_erase {P : Finset (Fin d)} {j : Fin d} (hj : j ∈ P) (s : ℕ) :
    exc (P.erase j) s = exc P s - (if s ≤ j.val then 2 else 0) := by
  have h : ∀ i : Fin d,
      (if s ≤ i.val then (if i ∈ P.erase j then (1 : ℤ) else -1) else 0)
        = (if s ≤ i.val then (if i ∈ P then (1 : ℤ) else -1) else 0)
          - (if i = j then (if s ≤ j.val then 2 else 0) else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij
      by_cases h : s ≤ i.val <;> simp [h, hj]
    · simp [hij]
  unfold exc
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, sum_ite_eq' univ j, ite_eq_left (mem_univ _)]

lemma exc_insert {P : Finset (Fin d)} {j : Fin d} (hj : j ∉ P) (s : ℕ) :
    exc (insert j P) s = exc P s + (if s ≤ j.val then 2 else 0) := by
  have h := exc_erase (mem_insert_self j P) s
  rw [erase_insert hj] at h
  omega

/-- `j` is the first free one of `P`: the last starting point of a maximal suffix. -/
def IsFirst (P : Finset (Fin d)) (j : Fin d) : Prop :=
  exc P j.val = free P ∧ ∀ s, j.val < s → s ≤ d → exc P s < free P

lemma exists_isFirst {P : Finset (Fin d)} (h : 0 < free P) : ∃ j ∈ P, IsFirst P j := by
  set A := (range (d + 1)).filter fun s => exc P s = free P with hA
  have hne : A.Nonempty := by
    obtain ⟨s, hs, he⟩ := exists_exc_eq_free P
    exact ⟨s, mem_filter.2 ⟨mem_range.2 (by omega), he⟩⟩
  set s := A.max' hne with hs
  have hsA := mem_filter.1 (A.max'_mem hne)
  rw [← hs, mem_range] at hsA
  have hsd : s < d := by
    rcases Nat.lt_or_ge s d with h1 | h1
    · exact h1
    · have : s = d := by omega
      rw [this, exc_top] at hsA
      omega
  have hfirst : IsFirst P ⟨s, hsd⟩ := by
    refine ⟨hsA.2, fun s' h1 h2 => lt_of_le_of_ne (exc_le_free P h2) fun he => ?_⟩
    have : s' ≤ s := A.le_max' _ (mem_filter.2 ⟨mem_range.2 (by omega), he⟩)
    dsimp only at h1
    omega
  refine ⟨⟨s, hsd⟩, ?_, hfirst⟩
  by_contra hmem
  have h1 := exc_step P ⟨s, hsd⟩
  rw [ite_eq_right hmem] at h1
  have h2 := exc_le_free P (s := s + 1) hsd
  have h3 := hsA.2
  dsimp only at h1
  omega

lemma IsFirst.unique {P : Finset (Fin d)} {i j : Fin d} (hi : IsFirst P i) (hj : IsFirst P j) :
    i = j := by
  refine Fin.ext (le_antisymm ?_ ?_)
  · by_contra h
    exact (hj.2 _ (not_le.1 h) i.isLt.le).ne hi.1
  · by_contra h
    exact (hi.2 _ (not_le.1 h) j.isLt.le).ne hj.1

/-- The predecessor in the chain: change the first free one to zero. -/
noncomputable def pred (P : Finset (Fin d)) : Finset (Fin d) :=
  if h : 0 < free P then P.erase (exists_isFirst h).choose else P

lemma pred_spec {P : Finset (Fin d)} (h : 0 < free P) :
    ∃ j ∈ P, IsFirst P j ∧ pred P = P.erase j :=
  ⟨_, (exists_isFirst h).choose_spec.1, (exists_isFirst h).choose_spec.2, by
    rw [pred, dite_eq_left h]⟩

/-- The predecessor has one free one less, and `j + 1` is its first maximal suffix. -/
lemma pred_data {P : Finset (Fin d)} {j : Fin d} (hj : j ∈ P)
    (hf : IsFirst P j) :
    free (P.erase j) = free P - 1 ∧ exc (P.erase j) (j.val + 1) = free P - 1 ∧
      ∀ s ≤ j.val, exc (P.erase j) s ≤ free P - 2 := by
  have h1 : exc (P.erase j) (j.val + 1) = free P - 1 := by
    rw [exc_erase hj, ite_eq_right (by omega), sub_zero]
    have := exc_step P j
    rw [ite_eq_left hj, hf.1] at this
    omega
  have h2 : ∀ s ≤ j.val, exc (P.erase j) s ≤ free P - 2 := by
    intro s hs
    rw [exc_erase hj, ite_eq_left hs]
    have := exc_le_free P (s := s) (hs.trans j.isLt.le)
    omega
  refine ⟨le_antisymm (sup'_le _ _ fun s hs => ?_) ?_, h1, h2⟩
  · rw [mem_range] at hs
    rcases le_or_gt s j.val with hsj | hsj
    · exact (h2 s hsj).trans (by omega)
    · rw [exc_erase hj, ite_eq_right (by omega), sub_zero]
      have := hf.2 s hsj (by omega)
      omega
  · exact h1 ▸ exc_le_free _ (s := j.val + 1) j.isLt

lemma free_pred {P : Finset (Fin d)} (h : 0 < free P) : free (pred P) = free P - 1 := by
  obtain ⟨j, hj, hf, he⟩ := pred_spec h
  rw [he]
  exact (pred_data hj hf).1

lemma card_pred {P : Finset (Fin d)} (h : 0 < free P) : (pred P).card + 1 = P.card := by
  obtain ⟨j, hj, -, he⟩ := pred_spec h
  rw [he, card_erase_add_one hj]

/-- Each word has at most one successor. -/
lemma pred_inj {P Q : Finset (Fin d)} (hP : 0 < free P) (hQ : 0 < free Q)
    (h : pred P = pred Q) : P = Q := by
  obtain ⟨i, hi, hfi, ei⟩ := pred_spec hP
  obtain ⟨j, hj, hfj, ej⟩ := pred_spec hQ
  obtain ⟨a1, a2, a3⟩ := pred_data hi hfi
  obtain ⟨b1, b2, b3⟩ := pred_data hj hfj
  rw [← ei] at a1 a2 a3
  rw [← ej, ← h] at b1 b2 b3
  have hfree : free P = free Q := by omega
  have hij : i = j := by
    refine Fin.ext (le_antisymm ?_ ?_)
    · by_contra hc
      have := a3 (j.val + 1) (by omega)
      omega
    · by_contra hc
      have := b3 (i.val + 1) (by omega)
      omega
  subst hij
  rw [← insert_erase hi, ← insert_erase hj, ← ei, ← ej, h]

/-- A successor exists whenever some maximal suffix is not the whole word. -/
lemma exists_succ {P : Finset (Fin d)} (h : exc P 0 < free P) :
    ∃ Q, 0 < free Q ∧ pred Q = P := by
  set A := (range (d + 1)).filter fun s => exc P s = free P with hA
  have hne : A.Nonempty := by
    obtain ⟨s, hs, he⟩ := exists_exc_eq_free P
    exact ⟨s, mem_filter.2 ⟨mem_range.2 (by omega), he⟩⟩
  set s0 := A.min' hne with hs0
  have hs0A := mem_filter.1 (A.min'_mem hne)
  rw [← hs0, mem_range] at hs0A
  have hpos : 0 < s0 := by
    rcases Nat.eq_zero_or_pos s0 with h0 | h0
    · rw [h0] at hs0A
      omega
    · exact h0
  set j : Fin d := ⟨s0 - 1, by omega⟩ with hj
  have hjv : j.val + 1 = s0 := by simp [hj]; omega
  have hlt : ∀ s ≤ j.val, exc P s < free P := by
    intro s hs
    refine lt_of_le_of_ne (exc_le_free P (by omega)) fun he => ?_
    have : s0 ≤ s := A.min'_le _ (mem_filter.2 ⟨mem_range.2 (by omega), he⟩)
    omega
  have hstep := exc_step P j
  rw [hjv, hs0A.2] at hstep
  have hjP : j ∉ P := by
    intro hmem
    rw [ite_eq_left hmem] at hstep
    have := hlt j.val le_rfl
    omega
  rw [ite_eq_right hjP] at hstep
  set Q := insert j P with hQ
  have hQj : exc Q j.val = free P + 1 := by
    rw [hQ, exc_insert hjP, ite_eq_left le_rfl]
    omega
  have hQfree : free Q = free P + 1 := by
    refine le_antisymm (sup'_le _ _ fun s hs => ?_) (hQj ▸ exc_le_free _ j.isLt.le)
    rw [mem_range] at hs
    rw [hQ, exc_insert hjP]
    split_ifs with hsj
    · have := hlt s hsj
      omega
    · have := exc_le_free P (s := s) (by omega)
      omega
  have hQpos : 0 < free Q := by
    have := free_nonneg P
    omega
  have hfirst : IsFirst Q j := by
    refine ⟨by rw [hQj, hQfree], fun s hs hsd => ?_⟩
    rw [hQfree, hQ, exc_insert hjP, ite_eq_right (by omega), add_zero]
    have := exc_le_free P hsd
    omega
  refine ⟨Q, hQpos, ?_⟩
  obtain ⟨i, hi, hfi, ei⟩ := pred_spec hQpos
  rw [ei, hfi.unique hfirst, hQ, erase_insert hjP]

lemma exc_zero (P : Finset (Fin d)) : exc P 0 = 2 * P.card - d := by
  have h : ∀ i : Fin d, (if 0 ≤ i.val then (if i ∈ P then (1 : ℤ) else -1) else 0)
      = 2 * (if i ∈ P then 1 else 0) - 1 := by
    intro i
    rw [ite_eq_left (Nat.zero_le _)]
    split_ifs <;> norm_num
  unfold exc
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, ← mul_sum, sum_boole,
    filter_mem_eq_inter, univ_inter]
  simp

/-- The chain bottoms: no free one. -/
def bottoms (d : ℕ) : Finset (Finset (Fin d)) := univ.filter fun P => free P = 0

/-- The markers having a predecessor, that is, the successive links. -/
def links (d : ℕ) : Finset (Finset (Fin d)) := univ.filter fun P => 0 < free P

lemma card_links_add (d : ℕ) : (links d).card + (bottoms d).card = 2 ^ d := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin d))))
    (fun P => 0 < free P)
  rw [card_univ, Fintype.card_finset, Fintype.card_fin] at h
  have : bottoms d = univ.filter fun P : Finset (Fin d) => ¬ 0 < free P := by
    refine filter_congr fun P _ => ?_
    have := free_nonneg P
    omega
  rw [links, this, h]

lemma card_bottom_le {B : Finset (Fin d)} (h : free B = 0) : 2 * B.card ≤ d := by
  have := exc_le_free B (Nat.zero_le d)
  rw [exc_zero, h] at this
  omega

/-- Going up the chain from the bottom `B`. -/
lemma exists_up {B : Finset (Fin d)} (hB : free B = 0) (t : ℕ) (ht : 2 * B.card + t ≤ d) :
    ∃ Q : Finset (Fin d), free Q = t ∧ Q.card = B.card + t ∧ pred^[t] Q = B := by
  induction t with
  | zero => exact ⟨B, by simpa using hB, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨Q, h1, h2, h3⟩ := ih (by omega)
    have h0 : exc Q 0 < free Q := by
      rw [exc_zero, h1, h2]
      omega
    obtain ⟨R, hR, hRQ⟩ := exists_succ h0
    have h4 := free_pred hR
    have h5 := card_pred hR
    rw [hRQ] at h4 h5
    refine ⟨R, by omega, by omega, ?_⟩
    rw [Function.iterate_succ_apply, hRQ, h3]

lemma down (t : ℕ) (P : Finset (Fin d)) (h : free P = t) :
    free (pred^[t] P) = 0 ∧ (pred^[t] P).card + t = P.card := by
  induction t generalizing P with
  | zero => simpa using h
  | succ t ih =>
    have hpos : 0 < free P := by omega
    obtain ⟨h1, h2⟩ := ih (pred P) (by rw [free_pred hpos]; omega)
    have h3 := card_pred hpos
    rw [Function.iterate_succ_apply]
    exact ⟨h1, by omega⟩

lemma iterate_inj (t : ℕ) (P Q : Finset (Fin d)) (hP : free P = t) (hQ : free Q = t)
    (h : pred^[t] P = pred^[t] Q) : P = Q := by
  induction t generalizing P Q with
  | zero => exact h
  | succ t ih =>
    have hP0 : 0 < free P := by omega
    have hQ0 : 0 < free Q := by omega
    refine pred_inj hP0 hQ0 (ih (pred P) (pred Q) (by rw [free_pred hP0]; omega)
      (by rw [free_pred hQ0]; omega) ?_)
    rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at h

/-- There are `W_d` symmetric chains. -/
theorem card_bottoms (d : ℕ) : (bottoms d).card = W d := by
  have hW : W d = ((univ : Finset (Fin d)).powersetCard (d / 2)).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin, W]
  rw [hW]
  have hup : ∀ B ∈ bottoms d, ∃ Q : Finset (Fin d), free Q = (d / 2 - B.card : ℕ) ∧
      Q.card = d / 2 ∧ pred^[d / 2 - B.card] Q = B := by
    intro B hB
    have hB' := (mem_filter.1 hB).2
    have h1 := card_bottom_le hB'
    obtain ⟨Q, a, b, c⟩ := exists_up hB' (d / 2 - B.card) (by omega)
    exact ⟨Q, a, by omega, c⟩
  choose! Q hQ1 hQ2 hQ3 using hup
  refine le_antisymm (card_le_card_of_injOn Q (fun B hB => ?_) fun B hB C hC h => ?_) ?_
  · exact mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, hQ2 B hB⟩)
  · rw [mem_coe] at hB hC
    have h1 := hQ3 B hB
    have h2 := hQ3 C hC
    have e1 := hQ1 B hB
    have e2 := hQ1 C hC
    rw [h] at h1 e1
    have : d / 2 - B.card = d / 2 - C.card := by omega
    rw [this] at h1
    rw [← h1, h2]
  · refine card_le_card_of_injOn (fun P => pred^[(free P).toNat] P) (fun P _ => ?_)
      fun P hP R hR h => ?_
    · have h := free_nonneg P
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (down _ P (by omega)).1⟩)
    · rw [mem_coe, mem_powersetCard] at hP hR
      have h1 := free_nonneg P
      have h2 := free_nonneg R
      have a := (down _ P (show free P = ((free P).toNat : ℤ) by omega)).2
      have b := (down _ R (show free R = ((free R).toNat : ℤ) by omega)).2
      dsimp only at h
      rw [h] at a
      have : (free P).toNat = (free R).toNat := by omega
      rw [this] at h
      exact iterate_inj (free R).toNat P R (by omega) (by omega) h

/-! ### The heights of Lemma 5 -/

def Dz (d : ℕ) : ℕ := 8 * (d + 1)

/-- `a(P) = D₀ (|P| + 1) + ∑_{i ∈ P} i` (the added `D₀` keeps all values positive). -/
def aa (P : Finset (Fin d)) : ℕ := Dz d * (P.card + 1) + ∑ i ∈ P, (i.val + 1)

noncomputable def bb (P : Finset (Fin d)) : ℕ :=
  if 0 < free P then aa (pred P) else aa P - 4 * (d + 1)

/-- The colour `c(P)`: the parity of the number of free ones. -/
def col (P : Finset (Fin d)) : ℕ := (free P).toNat % 2

/-- The height functions of the two colours `0` and `1`. -/
noncomputable def uu (i : ℕ) (P : Finset (Fin d)) : ℕ := if i = col P then aa P else bb P

lemma aa_erase {P : Finset (Fin d)} {j : Fin d} (hj : j ∈ P) :
    aa P = aa (P.erase j) + Dz d + (j.val + 1) := by
  unfold aa
  rw [← card_erase_add_one hj, ← add_sum_erase P _ hj]
  ring

lemma bb_bounds (P : Finset (Fin d)) : bb P + 4 * (d + 1) ≤ aa P ∧ aa P ≤ bb P + Dz d + d := by
  have hz : Dz d = 8 * (d + 1) := rfl
  unfold bb
  split_ifs with h
  · obtain ⟨j, hj, -, he⟩ := pred_spec h
    have := aa_erase hj
    have := j.isLt
    rw [he]
    omega
  · have : Dz d * 1 ≤ Dz d * (P.card + 1) := Nat.mul_le_mul_left _ (by omega)
    have : Dz d * 1 ≤ aa P := this.trans (Nat.le_add_right _ _)
    omega

lemma bb_lt_aa (P : Finset (Fin d)) : bb P < aa P := by have := (bb_bounds P).1; omega

lemma Dz_le_aa (P : Finset (Fin d)) : Dz d ≤ aa P := by
  have : Dz d * 1 ≤ Dz d * (P.card + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [mul_one] at this
  exact this.trans (Nat.le_add_right _ _)

lemma bb_pos (P : Finset (Fin d)) : 0 < bb P := by
  have hz : Dz d = 8 * (d + 1) := rfl
  unfold bb
  split_ifs
  · have := Dz_le_aa (pred P)
    omega
  · have := Dz_le_aa P
    omega

lemma uu_le_aa (i : ℕ) (P : Finset (Fin d)) : uu i P ≤ aa P := by
  unfold uu
  split_ifs
  · exact le_rfl
  · exact (bb_lt_aa P).le

lemma bb_le_uu (i : ℕ) (P : Finset (Fin d)) : bb P ≤ uu i P := by
  unfold uu
  split_ifs
  · exact (bb_lt_aa P).le
  · exact le_rfl

lemma uu_cover (i : ℕ) (hi : i < 2) {X : Finset (Fin d)} {x : Fin d} (hx : x ∉ X) :
    uu i X ≤ uu i (insert x X) ∧ (uu i X = uu i (insert x X) →
      0 < free (insert x X) ∧ X = pred (insert x X) ∧ i = col X) := by
  set T := insert x X with hT
  have hz : Dz d = 8 * (d + 1) := rfl
  have hxT : x ∈ T := mem_insert_self _ _
  have hXT : X = T.erase x := by rw [hT, erase_insert hx]
  have haa := aa_erase hxT
  rw [← hXT] at haa
  have hxd := x.isLt
  have hlow := uu_le_aa i X
  have strict : uu i X < uu i T → uu i X ≤ uu i T ∧ (uu i X = uu i T →
      0 < free T ∧ X = pred T ∧ i = col X) := fun h => ⟨h.le, fun e => absurd e h.ne⟩
  by_cases hiT : i = col T
  · refine strict ?_
    have : uu i T = aa T := by rw [uu, ite_eq_left hiT]
    omega
  have huT : uu i T = bb T := by rw [uu, ite_eq_right hiT]
  by_cases hpos : 0 < free T
  swap
  · refine strict ?_
    have : bb T = aa T - 4 * (d + 1) := by rw [bb, ite_eq_right hpos]
    have := (bb_bounds T).1
    omega
  obtain ⟨j, hj, hf, hpred⟩ := pred_spec hpos
  have hbT : bb T = aa (T.erase j) := by rw [bb, ite_eq_left hpos, hpred]
  have hcol : col (pred T) = i := by
    have h1 := free_pred hpos
    have h2 := free_nonneg (pred T)
    unfold col at hiT ⊢
    omega
  have haj := aa_erase hj
  have hjd := j.isLt
  rcases lt_trichotomy x j with h | h | h
  · -- deleting a one before the first free one keeps the number of free ones
    refine strict ?_
    have hfree : free X = free T := by
      have h1 : exc X j.val = free T := by
        rw [hXT, exc_erase hxT, ite_eq_right (by rw [Fin.lt_def] at h; omega), sub_zero]
        exact hf.1
      refine le_antisymm (sup'_le _ _ fun s hs => ?_) (h1 ▸ exc_le_free _ j.isLt.le)
      rw [mem_range] at hs
      rw [hXT, exc_erase hxT]
      have := exc_le_free T (s := s) (by omega)
      split_ifs <;> omega
    have hc : col X = col T := by rw [col, col, hfree]
    have : uu i X = bb X := by rw [uu, ite_eq_right (hc ▸ hiT)]
    have := (bb_bounds X).1
    have := (bb_bounds T).2
    omega
  · subst h
    have hXp : X = pred T := by rw [hpred, hXT]
    have hcX : i = col X := by rw [hXp, hcol]
    have : uu i X = uu i T := by
      rw [huT, hbT, uu, ite_eq_left hcX, ← hXT]
    exact ⟨this.le, fun _ => ⟨hpos, hXp, hcX⟩⟩
  · refine strict ?_
    have : x.val > j.val := h
    have h1 : aa X < aa (T.erase j) := by omega
    omega

lemma aa_cover {X : Finset (Fin d)} {x : Fin d} (hx : x ∉ X) : aa X < aa (insert x X) := by
  have h := aa_erase (mem_insert_self x X)
  rw [erase_insert hx] at h
  have : Dz d = 8 * (d + 1) := rfl
  omega

lemma bb_cover {X : Finset (Fin d)} {x : Fin d} (hx : x ∉ X) : bb X < bb (insert x X) := by
  have h := aa_erase (mem_insert_self x X)
  rw [erase_insert hx] at h
  have : Dz d = 8 * (d + 1) := rfl
  have := (bb_bounds X).1
  have := (bb_bounds (insert x X)).2
  omega

/-- A function increasing along covers is increasing. -/
lemma le_of_cover {γ : Type*} [DecidableEq γ] {f : Finset γ → ℕ}
    (hf : ∀ (X : Finset γ) x, x ∉ X → f X ≤ f (insert x X)) : Monotone f := by
  intro X Y h
  have key : ∀ Z : Finset γ, Disjoint X Z → f X ≤ f (X ∪ Z) := by
    intro Z
    induction Z using Finset.induction with
    | empty => simp
    | insert z Z hz ih =>
      intro hd
      rw [disjoint_insert_right] at hd
      rw [union_insert]
      exact (ih hd.2).trans (hf _ _ (by simp [hd.1, hz]))
  have := key (Y \ X) disjoint_sdiff
  rwa [union_sdiff_of_subset h] at this

lemma aa_strictMono : StrictMono (aa (d := d)) := by
  intro X Y h
  obtain ⟨x, hx, hxY⟩ := (ssubset_iff).1 h
  exact (aa_cover hx).trans_le (le_of_cover (fun _ _ h => (aa_cover h).le) hxY)

lemma bb_strictMono : StrictMono (bb (d := d)) := by
  intro X Y h
  obtain ⟨x, hx, hxY⟩ := (ssubset_iff).1 h
  exact (bb_cover hx).trans_le (le_of_cover (fun _ _ h => (bb_cover h).le) hxY)

lemma uu_mono {i : ℕ} (hi : i < 2) : Monotone (uu (d := d) i) :=
  le_of_cover fun _ _ h => (uu_cover i hi h).1

lemma uu_pred {Q : Finset (Fin d)} (h : 0 < free Q) : uu (col (pred Q)) (pred Q)
    = uu (col (pred Q)) Q := by
  have h1 := free_pred h
  have h2 := free_nonneg (pred Q)
  have hne : col (pred Q) ≠ col Q := by unfold col; omega
  rw [uu, ite_eq_left rfl, uu, ite_eq_right hne, bb, ite_eq_left h]

/-- **Lemma 5**: the only equalities between distinct comparable markers are from a word to its
chain successor, in the colour of the lower one. -/
theorem uu_tie {i : ℕ} (hi : i < 2) {X Y : Finset (Fin d)} (h : X ⊂ Y) (he : uu i X = uu i Y) :
    0 < free Y ∧ X = pred Y ∧ i = col X := by
  have step : ∀ (A : Finset (Fin d)) (x : Fin d), x ∉ A → insert x A ⊆ Y → uu i A = uu i Y →
      uu i (insert x A) = uu i Y ∧ 0 < free (insert x A) ∧ A = pred (insert x A) ∧ i = col A := by
    intro A x hx hsub hA
    have h1 := (uu_cover i hi hx).1
    have h2 := uu_mono hi hsub
    exact ⟨by omega, (uu_cover i hi hx).2 (by omega)⟩
  obtain ⟨x, hx, hxY⟩ := (ssubset_iff).1 h
  obtain ⟨e1, p1, p2, p3⟩ := step X x hx hxY he
  rcases eq_or_ssubset_of_subset hxY with heq | hss
  · exact heq ▸ ⟨p1, p2, p3⟩
  · obtain ⟨y, hy, hyY⟩ := (ssubset_iff).1 hss
    obtain ⟨-, q1, q2, q3⟩ := step (insert x X) y hy hyY e1
    have h1 := free_pred p1
    rw [← p2] at h1
    have h2 := free_nonneg X
    unfold col at p3 q3
    omega

/-- Lemma 5 as a matching statement. -/
lemma uu_matching {i : ℕ} (hi : i < 2) {S T S' T' : Finset (Fin d)} (h : S < T) (h' : S' < T')
    (he : uu i S = uu i T) (he' : uu i S' = uu i T')
    (hv : S = S' ∨ S = T' ∨ T = S' ∨ T = T') : S = S' ∧ T = T' := by
  obtain ⟨p1, p2, p3⟩ := uu_tie hi h he
  obtain ⟨q1, q2, q3⟩ := uu_tie hi h' he'
  have parity : ∀ A B : Finset (Fin d), 0 < free B → A = pred B → col A ≠ col B := by
    intro A B hB hA
    have h1 := free_pred hB
    rw [← hA] at h1
    have h2 := free_nonneg A
    unfold col
    omega
  rcases hv with e | e | e | e
  · subst e
    refine ⟨rfl, ?_⟩
    exact pred_inj p1 q1 (p2.symm.trans q2)
  · subst e
    exfalso
    exact parity S' S q1 q2 (by omega)
  · subst e
    exfalso
    exact parity S T p1 p2 (by omega)
  · subst e
    exact ⟨p2.trans q2.symm, rfl⟩

end Parens

/-! ### Two colours -/

noncomputable def twoHeights (d : ℕ) : Fin 2 → Finset (Fin d) → ℕ := fun j P => uu j.val P

/-- One pair group for each successive link. -/
noncomputable def pairGadget {d : ℕ} (Q : links d) : Gadget (twoHeights d) := by
  have hQ : 0 < free Q.1 := (mem_filter.1 Q.2).2
  set P := pred Q.1 with hP
  set j : Fin 2 := ⟨col P, Nat.mod_lt _ (by norm_num)⟩ with hj
  have hjv : j.val = col P := rfl
  have hlt : P < Q.1 := by
    obtain ⟨x, hx, -, he⟩ := pred_spec hQ
    rw [hP, he]
    exact erase_ssubset hx
  have htie : twoHeights d j P = twoHeights d j Q.1 := uu_pred hQ
  have hPa : twoHeights d j P = aa P := by simp [twoHeights, uu, hjv]
  have hcol : col Q.1 ≠ col P := by
    have h1 := free_pred hQ
    have h2 := free_nonneg (pred Q.1)
    rw [hP]
    unfold col
    omega
  have hQj : uu j.val Q.1 = bb Q.1 := by rw [uu, ite_eq_right (hjv ▸ hcol.symm)]
  have hbQ : bb Q.1 = aa P := by rw [bb, ite_eq_left hQ]
  have hmax : ∀ i : Fin 2, twoHeights d i P ≤ aa P := fun i => uu_le_aa _ _
  have hmin : ∀ i : Fin 2, aa P ≤ twoHeights d i Q.1 := fun i => hbQ ▸ bb_le_uu _ _
  have only : ∀ (i : Fin 2) (R : Finset (Fin d)), R = P ∨ R = Q.1 → twoHeights d i R = aa P →
      i = j := by
    intro i R hR he
    refine Fin.ext ?_
    rw [hjv]
    have hbP := bb_lt_aa P
    have haQ := bb_lt_aa Q.1
    have hi := i.isLt
    have hcP : col P < 2 := Nat.mod_lt _ (by norm_num)
    have hcQ : col Q.1 < 2 := Nat.mod_lt _ (by norm_num)
    unfold twoHeights uu at he
    rcases hR with rfl | rfl <;> split_ifs at he with h <;> omega
  refine
    { opts := 2
      lvl := aa P
      pos := {(true, P), (false, Q.1)}
      sel := fun o => if o = 0 then {((true, P), j)} else {((false, Q.1), j)}
      opts_pos := by norm_num
      level := ?_
      sel_pos := ?_
      sel_list := ?_
      sel_link := ?_
      sel_one := ?_
      cover := ?_
      uncolorable := ?_ }
  · intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · simpa using hmax
    · rw [mem_singleton] at hp
      subst hp
      simpa using hmin
  · intro o x hx
    split_ifs at hx <;> rw [mem_singleton] at hx <;> subst hx <;> simp
  · intro o x hx
    split_ifs at hx <;> rw [mem_singleton] at hx <;> subst hx
    · exact hPa
    · exact htie ▸ hPa
  · intro o x hx
    refine ⟨P, Q.1, hlt, ?_, by simp, by simp, ?_⟩
    · split_ifs at hx <;> rw [mem_singleton] at hx <;> subst hx <;> exact htie
    · split_ifs at hx <;> rw [mem_singleton] at hx <;> subst hx <;> simp
  · intro o S T i _ _ h1 h2
    split_ifs at h1 h2 <;> simp at h1 h2
  · intro o o' ho p hp
    refine ⟨j, ?_⟩
    have : (o = 0 ∧ o' = 1) ∨ (o = 1 ∧ o' = 0) := by
      revert ho; revert o o'; decide
    rcases mem_insert.1 hp with rfl | hp
    · rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rw [mem_singleton] at hp
      subst hp
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro c hc hd
    have h1 := only _ P (Or.inl rfl) (hc (true, P) (by simp))
    have h2 := only _ Q.1 (Or.inr rfl) (hc (false, Q.1) (by simp))
    exact hd P Q.1 (by simp) (by simp) hlt.le (h1.trans h2.symm)

lemma pairGadget_pos {d : ℕ} (Q : links d) :
    (pairGadget Q).pos = {(true, pred Q.1), (false, Q.1)} := rfl

lemma pairGadget_opts {d : ℕ} (Q : links d) : (pairGadget Q).opts = 2 := rfl

/-- The bound for two colours obtained from the chains on `d` coordinates. -/
theorem lower_two_dim (d : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ((2 ^ d - W d : ℝ) / 2 ^ (d + 1) - ε) * W n ≤ Real.logb 2 (M 2 n) := by
  have h := lemma_four (k := 2) (by norm_num) (OrderIso.refl (Finset (Fin d)))
    (h := twoHeights d) (fun j => uu_mono j.isLt)
    (fun j S T S' T' h1 h2 h3 h4 h5 => uu_matching j.isLt h1 h2 h3 h4 h5)
    (pairGadget (d := d)) (fun a b hab => by
      have ha : 0 < free a.1 := (mem_filter.1 a.2).2
      have hb : 0 < free b.1 := (mem_filter.1 b.2).2
      have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have hne' : pred a.1 ≠ pred b.1 := fun h => hne (pred_inj ha hb h)
      rw [pairGadget_pos, pairGadget_pos]
      simp [hne.symm, hne'.symm]) ε hε
  have hsum : ∑ a : links d, Real.logb 2 (pairGadget a).opts = (2 ^ d - W d : ℝ) := by
    simp only [pairGadget_opts, Nat.cast_ofNat, Real.logb_self_eq_one (b := 2) (by norm_num),
      sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    have h1 := card_links_add d
    rw [card_bottoms] at h1
    have h2 := congrArg (Nat.cast : ℕ → ℝ) h1
    push_cast at h2
    linarith
  rw [hsum, Fintype.card_fin] at h
  exact h

/-- The lower bound of Theorem 1(i). -/
theorem lower_two (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 / 2 - ε) * W n ≤ Real.logb 2 (M 2 n) := by
  obtain ⟨d, hd⟩ := (W_div_two_pow_tendsto.eventually (eventually_le_nhds hε)).exists
  filter_upwards [lower_two_dim d (ε / 2) (by positivity)] with n hn
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hn
  have h : (2 ^ d - W d : ℝ) / 2 ^ (d + 1) = 1 / 2 - (W d / 2 ^ d) / 2 := by
    rw [pow_succ]
    field_simp
  rw [h]
  linarith

/-- **Theorem 1(i)**: `log₂ M_2(n) / W_n → 1/2`. -/
theorem theorem_one_two :
    Tendsto (fun n : ℕ => Real.logb 2 (M 2 n) / W n) atTop (𝓝 (1 / 2)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [lower_two ((1 / 2 - a) / 2) (by linarith)] with n hn
    have hW : (0 : ℝ) < W n := by exact_mod_cast W_pos n
    rw [lt_div_iff₀ hW]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ hW) hn
    linarith
  · filter_upwards [upper_two ((a - 1 / 2) / 2) (by linarith)] with n hn
    have hW : (0 : ℝ) < W n := by exact_mod_cast W_pos n
    rw [div_lt_iff₀ hW]
    refine lt_of_le_of_lt hn (mul_lt_mul_of_pos_right ?_ hW)
    linarith

end ErdosKleitmanMaximalUnions
