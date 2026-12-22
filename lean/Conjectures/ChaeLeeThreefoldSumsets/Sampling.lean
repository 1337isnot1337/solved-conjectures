import Conjectures.ChaeLeeThreefoldSumsets.Petals
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
The sampling lemma: one representation survives, except on samples of tiny weight.
-/

namespace ChaeLeeThreefoldSumsets

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A family of `R` pairwise disjoint present edges with distinct desired labels. -/
def Packing (D Y : Finset G) (r R : ℕ) (B : Finset G) (S : Finset (Finset G)) : Prop :=
  S.card = R ∧ (∀ E ∈ S, (E ⊆ D ∧ E.card = r) ∧ ∑ x ∈ E, x ∈ Y ∧ E ⊆ B) ∧
    (∀ E ∈ S, ∀ E' ∈ S, E ≠ E' → Disjoint E E' ∧ ∑ x ∈ E, x ≠ ∑ x ∈ E', x)

lemma no_packing_pr (D Y : Finset G) {r R : ℕ} (hr : 2 ≤ r) {θ X e m : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hX : D.card * θ ≤ X) (hX1 : 1 ≤ X)
    (hov : (Y.card : ℝ) * (2 ^ r * r) * (θ * X ^ (r - 2)) ≤ 1 / 2)
    (he : ∀ y ∈ Y, e ≤ (edges D r y).card) (hR : R ≤ Y.card)
    (he0 : 0 ≤ e - r * R * (D.card : ℝ) ^ (r - 2))
    (hm : m ≤ (Y.card - R) * (e - r * R * (D.card : ℝ) ^ (r - 2))) :
    pr θ (fun B => ¬ ∃ S, Packing D Y r R B S) ≤
      R * ((Fintype.card G : ℝ) ^ r) ^ R * Real.exp (-(m * θ ^ r / 2)) := by
  set EE : Finset (Finset G) := Y.biUnion fun y => edges D r y with hEE
  have mEE : ∀ E, E ∈ EE ↔ (E ⊆ D ∧ E.card = r) ∧ ∑ x ∈ E, x ∈ Y := by
    intro E; simp only [hEE, Finset.mem_biUnion, mem_edges]
    constructor
    · rintro ⟨y, hy, h, rfl⟩; exact ⟨h, hy⟩
    · rintro ⟨h, hy⟩; exact ⟨_, hy, h, rfl⟩
  have hn : 1 ≤ Fintype.card G := Fintype.card_pos
  have hEEc : EE.card ≤ Fintype.card G ^ r := by
    have : EE ⊆ (univ : Finset G).powersetCard r := by
      intro E h; exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ((mEE E).1 h).1.2⟩
    refine (Finset.card_le_card this).trans ?_
    rw [Finset.card_powersetCard]; exact Nat.choose_le_pow _ _
  set I := (Finset.range R).biUnion fun s => EE.powersetCard s with hI
  have hIc : I.card ≤ R * (Fintype.card G ^ r) ^ R := by
    have := Finset.card_biUnion_le_card_mul (Finset.range R) (fun s => EE.powersetCard s)
      ((Fintype.card G ^ r) ^ R) (fun s hs => by
        rw [Finset.card_powersetCard]
        refine (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hEEc s).trans ?_)
        exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ hn) (Finset.mem_range.1 hs).le)
    rwa [Finset.card_range] at this
  set F : Finset (Finset G) → Finset (Finset G) := fun S =>
    EE.filter fun E => ∀ E' ∈ S, Disjoint E E' ∧ ∑ x ∈ E, x ≠ ∑ x ∈ E', x with hF
  have hstep := pr_union h0 h1 I (A := fun B => ¬ ∃ S, Packing D Y r R B S)
    (fun S B => ∀ E ∈ F S, ¬ E ⊆ B) (by
      intro B hB
      obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (EE.powerset.filter fun S =>
        (∀ E ∈ S, E ⊆ B) ∧ ∀ E ∈ S, ∀ E' ∈ S, E ≠ E' → Disjoint E E' ∧ ∑ x ∈ E, x ≠ ∑ x ∈ E', x)
        Finset.card ⟨∅, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS hmax
      obtain ⟨hS1, hS2, hS3⟩ := hS
      have hlt : S.card < R := by
        by_contra hcon; push Not at hcon
        obtain ⟨S', hS', hc'⟩ := Finset.exists_subset_card_eq hcon
        refine hB ⟨S', hc', fun E hE => ?_, fun E hE E' hE' => hS3 E (hS' hE) E' (hS' hE')⟩
        have := (mEE E).1 (hS1 (hS' hE))
        exact ⟨this.1, this.2, hS2 E (hS' hE)⟩
      refine ⟨S, Finset.mem_biUnion.2 ⟨S.card, Finset.mem_range.2 hlt,
        Finset.mem_powersetCard.2 ⟨hS1, rfl⟩⟩, fun E hE hEB => ?_⟩
      obtain ⟨hE1, hE2⟩ := Finset.mem_filter.1 hE
      have hES : E ∉ S := fun h => (hE2 E h).2 rfl
      have := hmax (insert E S) ⟨Finset.insert_subset hE1 hS1,
        Finset.forall_mem_insert _ _ _ |>.2 ⟨hEB, hS2⟩, by
          intro A hA A' hA' hne
          rcases Finset.mem_insert.1 hA with rfl | hA <;> rcases Finset.mem_insert.1 hA' with rfl | hA'
          · exact absurd rfl hne
          · exact hE2 A' hA'
          · exact ⟨(hE2 A (by assumption)).1.symm, (hE2 A (by assumption)).2.symm⟩
          · exact hS3 A hA A' hA' hne⟩
      rw [Finset.card_insert_of_notMem hES] at this; omega)
  refine hstep.trans ?_
  have hθ : 0 ≤ θ ^ r := pow_nonneg h0 r
  have hθ1 : θ ^ r ≤ 1 := pow_le_one₀ h0 h1
  have hterm : ∀ S ∈ I, pr θ (fun B => ∀ E ∈ F S, ¬ E ⊆ B) ≤ Real.exp (-(m * θ ^ r / 2)) := by
    intro S hS
    obtain ⟨s, hs, hS⟩ := Finset.mem_biUnion.1 hS
    obtain ⟨hS1, hS2⟩ := Finset.mem_powersetCard.1 hS
    have hsR := Finset.mem_range.1 hs
    have hFE : ∀ E ∈ F S, (E ⊆ D ∧ E.card = r) ∧ ∑ x ∈ E, x ∈ Y := fun E hE =>
      (mEE E).1 (Finset.mem_filter.1 hE).1
    have hab := absence h0 h1 r (F S) (fun E hE => (hFE E hE).1.2) (fun E hE =>
      (overlap_sum D Y hr h0 hX hX1 (F S) hFE E (hFE E hE).1.2).trans hov)
    refine hab.trans ?_
    -- lower bound for the number of remaining edges
    set V := S.biUnion id with hV
    have hVc : V.card ≤ R * r := by
      refine (Finset.card_biUnion_le_card_mul S id r fun E hE => ((mEE E).1 (hS1 hE)).1.2.le).trans ?_
      exact Nat.mul_le_mul_right _ (by omega)
    set Y' := Y \ S.image (fun E => ∑ x ∈ E, x) with hY'
    have hY'c : (Y.card : ℝ) - R ≤ Y'.card := by
      have h1 : Y.card - (S.image (fun E => ∑ x ∈ E, x)).card ≤ Y'.card :=
        Finset.le_card_sdiff _ _
      have h2 : (S.image (fun E => ∑ x ∈ E, x)).card ≤ S.card := Finset.card_image_le
      have : Y.card ≤ Y'.card + R := by omega
      have : (Y.card : ℝ) ≤ Y'.card + R := by exact_mod_cast this
      linarith
    have hcol : ∀ y ∈ Y', e - r * R * (D.card : ℝ) ^ (r - 2) ≤
        (((edges D r y).filter fun E => Disjoint E V).card : ℝ) := by
      intro y hy
      have h1 := he y (Finset.mem_sdiff.1 hy).1
      have h2 : (edges D r y).card ≤ ((edges D r y).filter fun E => Disjoint E V).card
          + V.card * D.card ^ (r - 2) := by
        rw [← Finset.card_filter_add_card_filter_not (s := edges D r y) (fun E => Disjoint E V)]
        refine Nat.add_le_add_left ?_ _
        refine (Finset.card_le_card (t := V.biUnion fun v => (edges D r y).filter fun S => v ∈ S)
          ?_).trans (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => edges_vertex_card D hr y v)
        intro E hE
        obtain ⟨hE, hd⟩ := Finset.mem_filter.1 hE
        obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.1 hd
        exact Finset.mem_biUnion.2 ⟨v, hv', Finset.mem_filter.2 ⟨hE, hv⟩⟩
      have h3 : ((edges D r y).card : ℝ) ≤ ((edges D r y).filter fun E => Disjoint E V).card
          + V.card * (D.card : ℝ) ^ (r - 2) := by exact_mod_cast h2
      have h4 : (V.card : ℝ) ≤ R * r := by exact_mod_cast hVc
      have h5 := mul_le_mul_of_nonneg_right h4 (pow_nonneg (Nat.cast_nonneg D.card) (r - 2) : (0:ℝ) ≤ _)
      linarith
    have hFc : m ≤ (F S).card := by
      have hsub : Y'.biUnion (fun y => (edges D r y).filter fun E => Disjoint E V) ⊆ F S := by
        intro E hE
        obtain ⟨y, hy, hE⟩ := Finset.mem_biUnion.1 hE
        obtain ⟨hE, hd⟩ := Finset.mem_filter.1 hE
        obtain ⟨hE1, hE2⟩ := mem_edges.1 hE
        obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 hy
        refine Finset.mem_filter.2 ⟨(mEE E).2 ⟨hE1, hE2 ▸ hy1⟩, fun E' hE' => ⟨?_, fun h => ?_⟩⟩
        · exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hE') hd
        · exact hy2 (Finset.mem_image.2 ⟨E', hE', by rw [← h, hE2]⟩)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_biUnion] at hc
      · have hc' : (∑ y ∈ Y', ((edges D r y).filter fun E => Disjoint E V).card : ℝ) ≤ (F S).card := by
          exact_mod_cast hc
        refine le_trans ?_ hc'
        have h6 := Finset.card_nsmul_le_sum Y' _ _ hcol
        rw [nsmul_eq_mul] at h6
        exact hm.trans ((mul_le_mul_of_nonneg_right hY'c he0).trans h6)
      · intro y _ y' _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro E h h'
        exact hne ((mem_edges.1 (Finset.mem_filter.1 h).1).2.symm.trans
          (mem_edges.1 (Finset.mem_filter.1 h').1).2)
    have h2 : 1 - θ ^ r / 2 ≤ Real.exp (-(θ ^ r / 2)) := by
      have := Real.add_one_le_exp (-(θ ^ r / 2)); linarith
    calc (1 - θ ^ r / 2) ^ (F S).card ≤ Real.exp (-(θ ^ r / 2)) ^ (F S).card :=
          pow_le_pow_left₀ (by linarith) h2 _
      _ = Real.exp (-((F S).card * θ ^ r / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
          rw [Real.exp_le_exp]
          have := mul_le_mul_of_nonneg_right hFc hθ
          linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact_mod_cast hIc

/-- A desired edge is spoiled by one of the two kinds of equations in the sample. -/
def Spoiled (D : Finset G) (r : ℕ) (Λ : G → Finset G) (F : Finset G) (B E : Finset G) : Prop :=
  (∃ m : G → ℕ, supp m ⊆ B ∩ D ∧ ∑ v, m v = r ∧ ∑ v, m v • v ∈ Λ (∑ x ∈ E, x)) ∨
  (∃ m : G → ℕ, supp m ⊆ B ∩ D ∧ ∑ v, m v < r ∧ ∑ v, m v • v ∈ F ∧
    ∃ v ∈ E, ¬ ∀ x : G, m v • x = 0)

/-- Drop the coefficients that vanish as maps. -/
def dropZero (m : G → ℕ) : G → ℕ := fun v => if ∀ x : G, m v • x = 0 then 0 else m v

lemma supp_card_le (m : G → ℕ) (S : Finset G) (hS : S ⊆ supp m) : S.card ≤ ∑ v ∈ S, m v := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.2 (mem_supp.1 (hS hv))

lemma dropZero_props (m : G → ℕ) {r U : ℕ} (hm : ∑ v, m v ≤ r)
    (hU : ∀ a, 1 ≤ a → a ≤ r → (∀ x : G, a • x = 0) ∨ ker G a ≤ U) :
    (∀ v, dropZero m v ≤ r) ∧ supp (dropZero m) ⊆ supp m ∧
    (∀ v ∈ supp (dropZero m), ker G (dropZero m v) ≤ U) ∧
    ∑ v, dropZero m v • v = ∑ v, m v • v ∧ (supp (dropZero m)).card ≤ ∑ v, m v := by
  have hle : ∀ v, m v ≤ r := fun v =>
    (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans hm
  have hsub : supp (dropZero m) ⊆ supp m := by
    intro v hv; rw [mem_supp] at hv ⊢; intro h; apply hv; simp [dropZero, h]
  refine ⟨fun v => ?_, hsub, fun v hv => ?_, ?_, ?_⟩
  · unfold dropZero; split_ifs
    · omega
    · exact hle v
  · rw [mem_supp] at hv
    unfold dropZero at hv ⊢
    split_ifs at hv ⊢ with h
    · exact absurd rfl hv
    · exact (hU (m v) (Nat.one_le_iff_ne_zero.2 hv) (hle v)).resolve_left h
  · refine Finset.sum_congr rfl fun v _ => ?_
    unfold dropZero; split_ifs with h
    · rw [h v, zero_smul]
    · rfl
  · refine (supp_card_le m _ hsub).trans ?_
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The two families of possible petals together. -/
def allPetals (D Y F K : Finset G) (Λ : G → Finset G) (r U : ℕ) : Finset (Finset G) :=
  petals D K r U r r (Y.biUnion fun y => (Λ y).image fun w => (y, w)) ∪
    petals D K r U (r - 1) (r - 1) (Y ×ˢ F)

lemma spoiled_petals (D Y F B : Finset G) (Λ : G → Finset G) {r U u R : ℕ} (hr : 2 ≤ r)
    (hU : ∀ a, 1 ≤ a → a ≤ r → (∀ x : G, a • x = 0) ∨ ker G a ≤ U)
    (hΛ : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → Disjoint (Λ y) (Λ y')) (hΛy : ∀ y ∈ Y, y ∉ Λ y)
    (hR : ((2 * r + 1) * (u + 2 * r + (r + 1) ^ (2 * r))) ^ (2 * r + 1) ≤ R)
    (S : Finset (Finset G)) (hS : Packing D Y r R B S) (hsp : ∀ E ∈ S, Spoiled D r Λ F B E) :
    ∃ K : Finset G, K.card ≤ 2 * r ∧ ∃ φ : Fin u → Finset G, (∀ i, φ i ∈ allPetals D Y F K Λ r U) ∧
      (∀ i j, i ≠ j → Disjoint (φ i) (φ j)) ∧ ∀ i, φ i ⊆ B := by
  obtain ⟨hSc, hSE, hSd⟩ := hS
  -- normal form of a witness
  have hw : ∀ E ∈ S, ∃ m : G → ℕ, (∀ v, m v ≤ r) ∧ supp m ⊆ B ∩ D ∧
      (∀ v ∈ supp m, ker G (m v) ≤ U) ∧ (supp m).card ≤ r ∧ ¬ E ⊆ supp m ∧
      ((∑ v, m v • v ∈ Λ (∑ x ∈ E, x)) ∨
        (∑ v, m v • v ∈ F ∧ (supp m).card ≤ r - 1 ∧ ¬ Disjoint E (supp m))) := by
    intro E hE
    obtain ⟨⟨hE1, hE2⟩, hEY, hEB⟩ := hSE E hE
    rcases hsp E hE with ⟨m, h1, h2, h3⟩ | ⟨m, h1, h2, h3, v, hv, hv'⟩
    · obtain ⟨p1, p2, p3, p4, p5⟩ := dropZero_props m h2.le hU
      refine ⟨dropZero m, p1, p2.trans h1, p3, p5.trans h2.le, fun hsub => ?_, Or.inl (p4 ▸ h3)⟩
      have hEm := hsub.trans p2
      -- all multiplicities are one
      have hone : ∀ v ∈ E, m v = 1 := by
        intro v hv
        have hge : 1 ≤ m v := Nat.one_le_iff_ne_zero.2 (mem_supp.1 (hEm hv))
        have h4 : m v + ∑ x ∈ E.erase v, m x ≤ r := by
          rw [Finset.add_sum_erase E m hv, ← h2]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have h5 := supp_card_le m (E.erase v) ((Finset.erase_subset _ _).trans hEm)
        rw [Finset.card_erase_of_mem hv] at h5; omega
      have hzero : ∀ v, v ∉ E → m v = 0 := by
        intro v hv
        have h4 : ∑ x ∈ insert v E, m x ≤ r := by
          rw [← h2]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_insert hv, Finset.sum_congr rfl hone] at h4
        simp at h4; omega
      have : ∑ v, m v • v = ∑ x ∈ E, x := by
        rw [← Finset.sum_subset (Finset.subset_univ E) (fun v _ hv => by rw [hzero v hv, zero_smul])]
        exact Finset.sum_congr rfl fun v hv => by rw [hone v hv, one_smul]
      rw [this] at h3
      exact hΛy _ hEY h3
    · obtain ⟨p1, p2, p3, p4, p5⟩ := dropZero_props m h2.le hU
      refine ⟨dropZero m, p1, p2.trans h1, p3, by omega, fun hsub => ?_,
        Or.inr ⟨p4 ▸ h3, by omega, ?_⟩⟩
      · have := Finset.card_le_card hsub; omega
      · rw [Finset.not_disjoint_iff]
        refine ⟨v, hv, mem_supp.2 ?_⟩
        have hne : m v ≠ 0 := fun h => hv' fun x => by rw [h, zero_smul]
        simpa only [dropZero, hv', ite_false] using hne
  choose! w hw1 hw2 hw3 hw4 hw5 hw6 using hw
  set s := u + 2 * r + (r + 1) ^ (2 * r) with hs
  have hs1 : 1 ≤ s := by have := Nat.one_le_pow (2 * r) (r + 1) (by omega); omega
  obtain ⟨K, hK, J, hJS, hJs, hJd⟩ := sunflower (2 * r) s hs1 (2 * r) le_rfl S
    (fun E => E ∪ supp (w E)) (fun E hE => by
      refine (Finset.card_union_le _ _).trans ?_
      have := (hSE E hE).1.2; have := hw4 E hE; omega) (hR.trans hSc.ge)
  -- discard the edges meeting the core
  have hbad1 : (J.filter fun E => ¬ Disjoint E K).card ≤ 2 * r := by
    refine le_trans ?_ hK
    have h : ∀ E ∈ J.filter (fun E => ¬ Disjoint E K), ∃ v, v ∈ E ∧ v ∈ K := fun E hE =>
      Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hE).2
    choose! f hf1 hf2 using h
    refine Finset.card_le_card_of_injOn f (fun E hE => hf2 E hE) ?_
    intro E hE E' hE' heq
    by_contra hne
    have hd := (hSd E (hJS (Finset.mem_filter.1 hE).1) E' (hJS (Finset.mem_filter.1 hE').1) hne).1
    exact Finset.disjoint_left.1 hd (hf1 E hE) (heq ▸ hf1 E' hE')
  -- discard witnesses supported on the core
  have hbad2 : (J.filter fun E => Disjoint E K ∧ supp (w E) ⊆ K).card ≤ (r + 1) ^ (2 * r) := by
    refine le_trans (Finset.card_le_card_of_injOn w ?_ ?_) (Kfun_card K r _ hK)
    · intro E hE
      obtain ⟨hE, _, hE2⟩ := Finset.mem_filter.1 hE
      refine Fintype.mem_piFinset.2 fun v => ?_
      split_ifs with h
      · exact Finset.mem_range.2 (Nat.lt_succ_of_le (hw1 E (hJS hE) v))
      · rw [Finset.mem_singleton]; by_contra hv; exact h (hE2 (mem_supp.2 hv))
    · intro E hE E' hE' heq
      by_contra hne
      have key : ∀ E ∈ J.filter (fun E => Disjoint E K ∧ supp (w E) ⊆ K),
          E ∈ S ∧ ∑ v, w E v • v ∈ Λ (∑ x ∈ E, x) := by
        intro E hE
        obtain ⟨hE, h1, h2⟩ := Finset.mem_filter.1 hE
        refine ⟨hJS hE, (hw6 E (hJS hE)).resolve_right fun h => h.2.2 ?_⟩
        exact Finset.disjoint_of_subset_right h2 h1
      obtain ⟨a1, a2⟩ := key E hE
      obtain ⟨b1, b2⟩ := key E' hE'
      rw [← heq] at b2
      exact Finset.disjoint_left.1 (hΛ _ (hSE E a1).2.1 _ (hSE E' b1).2.1 (hSd E a1 E' b1 hne).2) a2 b2
  set J' := J.filter fun E => Disjoint E K ∧ ¬ supp (w E) ⊆ K with hJ'
  have hJ'c : u ≤ J'.card := by
    have : J.card ≤ (J.filter fun E => ¬ Disjoint E K).card +
        ((J.filter fun E => Disjoint E K ∧ supp (w E) ⊆ K).card + J'.card) := by
      refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      intro E hE
      simp only [hJ', Finset.mem_union, Finset.mem_filter, hE, true_and]; tauto
    omega
  obtain ⟨J'', hJ''1, hJ''2⟩ := Finset.exists_subset_card_eq hJ'c
  set ψ := J''.equivFinOfCardEq hJ''2 with hψ
  have hmem : ∀ i, ((ψ.symm i : Finset G) ∈ S) ∧ (ψ.symm i : Finset G) ∈ J ∧
      Disjoint (ψ.symm i : Finset G) K ∧ ¬ supp (w (ψ.symm i)) ⊆ K := by
    intro i
    have h := Finset.mem_filter.1 (hJ''1 (ψ.symm i).2)
    exact ⟨hJS h.1, h.1, h.2⟩
  refine ⟨K, hK, fun i => ((ψ.symm i : Finset G) ∪ supp (w (ψ.symm i))) \ K, fun i => ?_,
    fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨hS', _, hd, hns⟩ := hmem i
    set E : Finset G := (ψ.symm i : Finset G) with hE
    obtain ⟨⟨hE1, hE2⟩, hEY, hEB⟩ := hSE E hS'
    have hW := hw2 E hS'
    have hne : (supp (w E) \ K).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h
      exact hns (Finset.sdiff_eq_empty_iff_subset.1 h)
    have h1 : 1 ≤ (E \ supp (w E)).card := by
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      exact hw5 E hS'
    rcases hw6 E hS' with h | ⟨h, h', h''⟩
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (∑ x ∈ E, x, ∑ v, w E v • v), ?_, E, w E, mem_edges.2 ⟨⟨hE1, hE2⟩, rfl⟩, hd, hw1 E hS',
        hW.trans Finset.inter_subset_right, hw4 E hS', hw3 E hS', rfl, hne, h1, ?_, rfl⟩)
      · exact Finset.mem_biUnion.2 ⟨_, hEY, Finset.mem_image.2 ⟨_, h, rfl⟩⟩
      · exact (Finset.card_le_card Finset.sdiff_subset).trans hE2.le
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (∑ x ∈ E, x, ∑ v, w E v • v), Finset.mem_product.2 ⟨hEY, h⟩, E, w E,
        mem_edges.2 ⟨⟨hE1, hE2⟩, rfl⟩, hd, hw1 E hS',
        hW.trans Finset.inter_subset_right, h', hw3 E hS', rfl, hne, h1, ?_, rfl⟩)
      have p : 0 < (E ∩ supp (w E)).card := by
        rw [Finset.card_pos]; exact Finset.not_disjoint_iff_nonempty_inter.1 h''
      have := Finset.card_sdiff_add_card_inter E (supp (w E)); omega
  · refine hJd _ (hmem i).2.1 _ (hmem j).2.1 fun h => hij ?_
    exact ψ.symm.injective (Subtype.ext h)
  · obtain ⟨hS', _, _, _⟩ := hmem i
    refine Finset.sdiff_subset.trans (Finset.union_subset (hSE _ hS').2.2 ?_)
    exact (hw2 _ hS').trans Finset.inter_subset_left

/-- The one-petal cost. -/
def petalCost (r U : ℕ) (θ X M f : ℝ) : ℝ :=
  M * ((r + 1) ^ (2 * r) * r) * (r ^ r * U * 2 ^ r) *
    (U * (θ * X ^ (r - 1)) ^ 2 + f * (θ * X ^ (r - 2)) ^ 2)

/-- The sampling lemma with all its costs displayed. -/
theorem sampling (D Y F : Finset G) (Λ : G → Finset G) {r U u R : ℕ} (hr : 2 ≤ r)
    (hU : ∀ a, 1 ≤ a → a ≤ r → (∀ x : G, a • x = 0) ∨ ker G a ≤ U)
    (hΛ : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → Disjoint (Λ y) (Λ y')) (hΛy : ∀ y ∈ Y, y ∉ Λ y)
    (hΛc : ∀ y ∈ Y, (Λ y).card ≤ U)
    (hR : ((2 * r + 1) * (u + 2 * r + (r + 1) ^ (2 * r))) ^ (2 * r + 1) ≤ R)
    {θ X e m : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hX : D.card * θ ≤ X) (hX1 : 1 ≤ X)
    (hov : (Y.card : ℝ) * (2 ^ r * r) * (θ * X ^ (r - 2)) ≤ 1 / 2)
    (he : ∀ y ∈ Y, e ≤ (edges D r y).card) (hRY : R ≤ Y.card)
    (he0 : 0 ≤ e - r * R * (D.card : ℝ) ^ (r - 2))
    (hm : m ≤ (Y.card - R) * (e - r * R * (D.card : ℝ) ^ (r - 2))) :
    pr θ (fun B => ∀ y ∈ Y, ∀ E ∈ edges D r y, E ⊆ B → Spoiled D r Λ F B E) ≤
      R * ((Fintype.card G : ℝ) ^ r) ^ R * Real.exp (-(m * θ ^ r / 2)) +
      ((2 * r + 1 : ℕ) * (Fintype.card G : ℝ) ^ (2 * r)) *
        (petalCost r U θ X Y.card F.card) ^ u := by
  set I : Finset (Finset G) := (Finset.range (2 * r + 1)).biUnion fun s =>
    (univ : Finset G).powersetCard s with hI
  have hn : 1 ≤ Fintype.card G := Fintype.card_pos
  have hIc : I.card ≤ (2 * r + 1) * Fintype.card G ^ (2 * r) := by
    have := Finset.card_biUnion_le_card_mul (Finset.range (2 * r + 1))
      (fun s => (univ : Finset G).powersetCard s) (Fintype.card G ^ (2 * r)) (fun s hs => by
        rw [Finset.card_powersetCard]
        refine (Nat.choose_le_pow _ _).trans ?_
        exact Nat.pow_le_pow_right hn (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)))
    rwa [Finset.card_range] at this
  have hXn : 0 ≤ X := by linarith
  have hcost : ∀ K ∈ I, ∑ V ∈ allPetals D Y F K Λ r U, θ ^ V.card ≤
      petalCost r U θ X Y.card F.card := by
    intro K hK
    obtain ⟨s, hs, hK⟩ := Finset.mem_biUnion.1 hK
    have hKc : K.card ≤ 2 * r := by
      have := (Finset.mem_powersetCard.1 hK).2; have := Finset.mem_range.1 hs; omega
    have hL1 : ((Y.biUnion fun y => (Λ y).image fun w => (y, w)).card : ℝ) ≤ Y.card * U := by
      exact_mod_cast Finset.card_biUnion_le_card_mul _ _ _ fun y hy =>
        Finset.card_image_le.trans (hΛc y hy)
    have p1 := petals_weight D K (U := U) (P := r)
      (Y.biUnion fun y => (Λ y).image fun w => (y, w)) h0 hX hX1 le_rfl hKc
    have p2 := petals_weight D K (r := r) (U := U) (J := r - 1) (P := r - 1)
      (Y ×ˢ F) h0 hX hX1 (Nat.sub_le _ _) hKc
    rw [Finset.card_product, Nat.sub_sub] at p2
    push_cast at p2
    have p3 : ∑ V ∈ allPetals D Y F K Λ r U, θ ^ V.card ≤
        ∑ V ∈ petals D K r U r r (Y.biUnion fun y => (Λ y).image fun w => (y, w)), θ ^ V.card +
        ∑ V ∈ petals D K r U (r - 1) (r - 1) (Y ×ˢ F), θ ^ V.card := by
      unfold allPetals
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => pow_nonneg h0 _)
    have p4 := p1.trans (show _ ≤ (Y.card * U : ℝ) * ((r + 1) ^ (2 * r) * r) *
      (r ^ r * U * 2 ^ r) * (θ * X ^ (r - 1) * (θ * X ^ (r - 1))) by gcongr)
    refine p3.trans ((add_le_add p4 p2).trans (le_of_eq ?_))
    · unfold petalCost; ring
  have hsplit : pr θ (fun B => ∀ y ∈ Y, ∀ E ∈ edges D r y, E ⊆ B → Spoiled D r Λ F B E) ≤
      pr θ (fun B => ¬ ∃ S, Packing D Y r R B S) +
      pr θ (fun B => ∃ K ∈ I, ∃ φ : Fin u → Finset G, (∀ i, φ i ∈ allPetals D Y F K Λ r U) ∧
        (∀ i j, i ≠ j → Disjoint (φ i) (φ j)) ∧ ∀ i, φ i ⊆ B) := by
    have := pr_union h0 h1 (univ : Finset Bool)
      (A := fun B => ∀ y ∈ Y, ∀ E ∈ edges D r y, E ⊆ B → Spoiled D r Λ F B E)
      (fun b B => if b then ¬ ∃ S, Packing D Y r R B S else
        ∃ K ∈ I, ∃ φ : Fin u → Finset G, (∀ i, φ i ∈ allPetals D Y F K Λ r U) ∧
        (∀ i j, i ≠ j → Disjoint (φ i) (φ j)) ∧ ∀ i, φ i ⊆ B) (by
        intro B hB
        by_cases hp : ∃ S, Packing D Y r R B S
        · refine ⟨false, Finset.mem_univ _, ?_⟩
          obtain ⟨S, hS⟩ := hp
          obtain ⟨K, hK, h⟩ := spoiled_petals D Y F B Λ hr hU hΛ hΛy hR S hS (fun E hE => by
            obtain ⟨h1, h2, h3⟩ := hS.2.1 E hE
            exact hB _ h2 E (mem_edges.2 ⟨h1, rfl⟩) h3)
          simp only [Bool.false_eq_true, ite_false]
          exact ⟨K, Finset.mem_biUnion.2 ⟨K.card, Finset.mem_range.2 (by omega),
            Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩, h⟩
        · exact ⟨true, Finset.mem_univ _, by simpa using hp⟩)
    simpa using this
  refine hsplit.trans (add_le_add (no_packing_pr D Y hr h0 h1 hX hX1 hov he hRY he0 hm) ?_)
  refine (pr_union h0 h1 I _ fun B h => h).trans ?_
  refine (Finset.sum_le_sum fun K hK => (disjoint_occurrence h0 h1 _ u).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => pow_nonneg h0 _) (hcost K hK) u)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hpc : 0 ≤ petalCost r U θ X Y.card F.card := by unfold petalCost; positivity
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hpc _)
  exact_mod_cast hIc

end

end ChaeLeeThreefoldSumsets
