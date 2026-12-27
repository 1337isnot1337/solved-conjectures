import Conjectures.KVWXColorability.Correction

/-!
# The general correction theorem

The argument of `results/kvwx-colorability/EXACT.md`: the moment matrix is close to the identity in a
weighted norm, a high moment controls the large values of the correction, and Hahn-Banach turns it
into a density close to one.
-/

open Finset
open scoped symmDiff

namespace KVWXColorability

/-- An edge set is recovered from its pull back along an enumeration of its endpoints. -/
lemma image_filter_map {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype W]
    {A : Finset (Sym2 V)} (hA : ∀ e ∈ A, ¬ e.IsDiag) (φ : W → V)
    (hφ : ∀ v ∈ verts A, ∃ w, φ w = v) :
    ((allPairs (univ : Finset W)).filter (fun z => z.map φ ∈ A)).image (Sym2.map φ) = A := by
  ext e
  simp only [mem_image, mem_filter, mem_allPairs, mem_univ, implies_true, and_true]
  constructor
  · rintro ⟨z, ⟨_, hz⟩, rfl⟩; exact hz
  · intro he
    have hd := hA e he
    revert hd he
    induction e using Sym2.ind with
    | _ a b =>
      intro he hd
      obtain ⟨x, hx⟩ := hφ a (mem_verts.2 ⟨_, he, Sym2.mem_mk_left a b⟩)
      obtain ⟨y, hy⟩ := hφ b (mem_verts.2 ⟨_, he, Sym2.mem_mk_right a b⟩)
      refine ⟨s(x, y), ⟨?_, by simpa [hx, hy] using he⟩, by simp [hx, hy]⟩
      intro h
      rw [Sym2.mk_isDiag_iff] at h
      apply hd
      rw [Sym2.mk_isDiag_iff, ← hx, ← hy, h]

/-- Edge sets of size at most `d`. -/
lemma card_powerset_le_pow {α : Type*} [DecidableEq α] (E : Finset α) (d : ℕ) :
    (E.powerset.filter (fun A => A.card ≤ d)).card ≤ (E.card + 1) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero]
    refine card_le_one.2 fun A hA B hB => ?_
    rw [mem_filter, Nat.le_zero, card_eq_zero] at hA hB
    rw [hA.2, hB.2]
  | succ d ih =>
    have hsub : E.powerset.filter (fun A => A.card ≤ d + 1) ⊆
        ((E.powerset.filter (fun A => A.card ≤ d)) ×ˢ insertNone E).image
          (fun p => p.2.elim p.1 (fun a => insert a p.1)) := by
      intro A hA
      rw [mem_filter, mem_powerset] at hA
      rw [mem_image]
      rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨(∅, none), by simp, rfl⟩
      · refine ⟨(A.erase a, some a), ?_, insert_erase ha⟩
        rw [mem_product, mem_filter, mem_powerset, card_erase_of_mem ha]
        exact ⟨⟨(erase_subset _ _).trans hA.1, by omega⟩, some_mem_insertNone.2 (hA.1 ha)⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product, card_insertNone, pow_succ]
    exact Nat.mul_le_mul_right _ ih

/-- Counting the edge sets `H` with given number of endpoints and of endpoints outside `W`. -/
lemma card_new_old_le {n : ℕ} (W : Finset (Fin n)) (F : Finset (Finset (Sym2 (Fin n))))
    (u s m : ℕ) (hF : ∀ H ∈ F, (∀ e ∈ H, ¬ e.IsDiag) ∧ H.card ≤ m ∧ (verts H).card = u ∧
      (verts H \ W).card = s) :
    (F.card : ℝ) ≤ (n : ℝ) ^ s * (W.card : ℝ) ^ (u - s) * Real.exp (2 * u * Real.sqrt m) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨H₀, hH₀⟩
  · simp only [card_empty, Nat.cast_zero]; positivity
  have hsu : s ≤ u := by
    obtain ⟨_, _, h3, h4⟩ := hF H₀ hH₀
    rw [← h3, ← h4]
    exact card_le_card sdiff_subset
  set G := fun Z : Finset (Fin n) × Finset (Fin n) =>
    (allPairs (Z.1 ∪ Z.2)).powerset.filter (fun H => H.card ≤ m) with hG
  set D := (powersetCard s (univ \ W)) ×ˢ (powersetCard (u - s) W) with hD
  have hsub : F ⊆ D.biUnion G := by
    intro H hH
    obtain ⟨h1, h2, h3, h4⟩ := hF H hH
    refine mem_biUnion.2 ⟨(verts H \ W, verts H ∩ W), ?_, ?_⟩
    · rw [hD, mem_product, mem_powersetCard, mem_powersetCard]
      refine ⟨⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _), h4⟩, inter_subset_right, ?_⟩
      have := card_sdiff_add_card_inter (verts H) W
      dsimp only
      omega
    · rw [hG, mem_filter, mem_powerset, sdiff_union_inter]
      exact ⟨subset_allPairs_verts h1, h2⟩
  have hGle : ∀ Z ∈ D, ((G Z).card : ℝ) ≤ Real.exp (2 * u * Real.sqrt m) := by
    intro Z hZ
    rw [hD, mem_product, mem_powersetCard, mem_powersetCard] at hZ
    refine (card_graphs_le (Z.1 ∪ Z.2) m).trans (Real.exp_le_exp.2 ?_)
    have h5 : (Z.1 ∪ Z.2).card ≤ u := by
      have := card_union_le Z.1 Z.2
      omega
    have : ((Z.1 ∪ Z.2).card : ℝ) ≤ u := by exact_mod_cast h5
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have h1 : (F.card : ℝ) ≤ ∑ Z ∈ D, ((G Z).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine h1.trans ((sum_le_sum hGle).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [hD, card_product, card_powersetCard, card_powersetCard]
  have a1 : (univ \ W).card.choose s ≤ n ^ s := by
    refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have a2 := Nat.choose_le_pow W.card (u - s)
  exact_mod_cast Nat.mul_le_mul a1 a2

/-- The moment estimate for products: the sum over lists of nonempty edge sets. -/
lemma sum_lists_le {n m d : ℕ} (hn : 0 < n) (σ : Fin m → ℕ)
    (F : Finset (Fin m → Finset (Sym2 (Fin n))))
    (hF : ∀ f ∈ F, ∀ i, (∀ e ∈ f i, ¬ e.IsDiag) ∧ (f i).card ≤ d ∧ (verts (f i)).card = σ i) :
    ∑ f ∈ F, ((n : ℝ) ^ (univ.biUnion (fun i => verts (f i))).card)⁻¹
      ≤ Real.exp (2 * (∑ i, σ i : ℕ) * Real.sqrt d)
        * (((∑ i, σ i : ℕ) + 1) * ((∑ i, σ i : ℕ) : ℝ) ^ (∑ i, σ i)) := by
  classical
  set T := ∑ i, σ i with hT
  let W := (i : Fin m) × Fin (σ i)
  have hW : Fintype.card W = T := by
    rw [Fintype.card_sigma]; simp [hT]
  set G : (i : Fin m) → Finset (Finset (Sym2 (Fin (σ i)))) := fun i =>
    (allPairs (univ : Finset (Fin (σ i)))).powerset.filter (fun H => H.card ≤ d) with hG
  set D := (univ : Finset (W → Fin n)) ×ˢ Fintype.piFinset G with hD
  set dec : (W → Fin n) × ((i : Fin m) → Finset (Sym2 (Fin (σ i)))) →
      (Fin m → Finset (Sym2 (Fin n))) :=
    fun p i => (p.2 i).image (Sym2.map (fun k => p.1 ⟨i, k⟩)) with hdec
  have henc : ∀ f ∈ F, ∃ p ∈ D, dec p = f ∧
      (univ.image p.1).card = (univ.biUnion (fun i => verts (f i))).card := by
    intro f hf
    have e : ∀ i, Fin (σ i) ≃ verts (f i) := fun i =>
      (finCongr (hF f hf i).2.2.symm).trans (verts (f i)).equivFin.symm
    let φ : W → Fin n := fun w => (e w.1 w.2 : Fin n)
    let g : (i : Fin m) → Finset (Sym2 (Fin (σ i))) := fun i =>
      (allPairs univ).filter (fun z => z.map (fun k => φ ⟨i, k⟩) ∈ f i)
    have hrec : ∀ i, (g i).image (Sym2.map (fun k => φ ⟨i, k⟩)) = f i := fun i =>
      image_filter_map (hF f hf i).1 _ fun v hv => ⟨(e i).symm ⟨v, hv⟩, by simp [φ]⟩
    refine ⟨(φ, g), ?_, funext hrec, ?_⟩
    · rw [hD, mem_product, Fintype.mem_piFinset]
      refine ⟨mem_univ _, fun i => ?_⟩
      rw [hG, mem_filter, mem_powerset]
      refine ⟨filter_subset _ _, le_trans ?_ (hF f hf i).2.1⟩
      have hinj : Function.Injective (fun k => φ ⟨i, k⟩) := fun x y h =>
        (e i).injective (Subtype.ext h)
      conv_rhs => rw [← hrec i]
      rw [card_image_of_injective _ (Sym2.map.injective hinj)]
    · congr 1
      ext v
      simp only [mem_image, mem_univ, true_and, mem_biUnion]
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨w.1, (e w.1 w.2).2⟩
      · rintro ⟨i, hv⟩
        exact ⟨⟨i, (e i).symm ⟨v, hv⟩⟩, by simp [φ]⟩
  have : Nonempty ((W → Fin n) × ((i : Fin m) → Finset (Sym2 (Fin (σ i))))) :=
    ⟨(fun _ => ⟨0, hn⟩, fun _ => ∅)⟩
  choose! enc henc using henc
  have hinj : Set.InjOn enc F := fun f hf g hg h => by
    rw [← (henc f hf).2.1, ← (henc g hg).2.1, h]
  have h1 : ∑ f ∈ F, ((n : ℝ) ^ (univ.biUnion (fun i => verts (f i))).card)⁻¹
      ≤ ∑ p ∈ D, ((n : ℝ) ^ (univ.image p.1).card)⁻¹ := by
    rw [sum_congr rfl (g := fun f => ((n : ℝ) ^ (univ.image (enc f).1).card)⁻¹)
      (fun f hf => by rw [(henc f hf).2.2]),
      ← sum_image (f := fun p => ((n : ℝ) ^ (univ.image p.1).card)⁻¹) hinj]
    exact sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.2 fun f hf => (henc f hf).1) fun _ _ _ => by positivity
  refine h1.trans ?_
  rw [hD, sum_product_right]
  dsimp only
  rw [sum_const, nsmul_eq_mul]
  have h2 := sum_inv_image_le (α := W) hn
  rw [hW] at h2
  refine mul_le_mul ?_ h2 (sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
  rw [Fintype.card_piFinset, Nat.cast_prod]
  refine (prod_le_prod₀ (g := fun i => Real.exp (2 * σ i * Real.sqrt d))
    (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)).trans (le_of_eq ?_)
  · have := card_graphs_le (univ : Finset (Fin (σ i))) d
    simpa [hG] using this
  · rw [← Real.exp_sum, hT, Nat.cast_sum, mul_sum, sum_mul]

set_option maxHeartbeats 2000000 in
-- one long proof with many numerical side conditions
/-- `correction` for `b ≤ 1`. -/
lemma correction_of_le_one (b K : ℝ) (hb : 1 / 2 < b) (hb1 : b ≤ 1) (hK : 1 ≤ K) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (Ω : Type) [Fintype Ω] (x : Ω → Sym2 (Fin n) → ℝ) (P : Ω → ℝ),
      (∀ ω e, x ω e = 1 ∨ x ω e = -1) → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      (∀ A ⊆ allPairs (univ : Finset (Fin n)), (A.card : ℝ) ≤ Real.log n ^ 6 →
        |∑ ω, P ω * chi x A ω| ≤ (n : ℝ) ^ (-(b * (verts A).card)) *
          Real.exp (K * ((verts A).card * Real.log (2 + (verts A).card) + A.card))) →
      ∃ r : Ω → ℝ, (∀ ω, |r ω| ≤ 1 / 2) ∧
        (∀ ω, |r ω| ≤ 3 * (n : ℝ) ^ (-((b - 1 / 2) / 16))) ∧
        ∀ A ⊆ allPairs (univ : Finset (Fin n)), (A.card : ℝ) ≤ κ * Real.log n ^ 2 →
          ∑ ω, P ω * (1 - r ω) * chi x A ω = if A = ∅ then 1 else 0 := by
  set γ : ℝ := (b - 1 / 2) / 2 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hγ1 : γ ≤ 1 / 4 := by rw [hγ]; linarith
  set a : ℝ := 1 / 2 + γ with ha
  have hab : b = a + γ := by rw [ha, hγ]; ring
  set sκ : ℝ := γ / (32 * (K + 2)) with hsκ
  have hsκ0 : 0 < sκ := by positivity
  have hsκ1 : sκ ≤ 1 := by
    rw [hsκ, div_le_one (by positivity)]; linarith
  refine ⟨sκ ^ 2, by positivity, ?_⟩
  have htend : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ L : ℝ in Filter.atTop, (K + 1) * (Real.log 10 + 5 * Real.log L) + 1
      ≤ γ / 8 * L := by
    have h1 := Real.isLittleO_log_id_atTop.def (c := γ / (80 * (K + 1))) (by positivity)
    filter_upwards [h1, Filter.eventually_ge_atTop (16 * ((K + 1) * Real.log 10 + 1) / γ),
      Filter.eventually_ge_atTop 1] with L h1 h2 h3
    rw [Real.norm_of_nonneg (Real.log_nonneg h3), id, Real.norm_of_nonneg (by linarith)] at h1
    rw [div_le_iff₀ hγ0] at h2
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 5 * (K + 1) by positivity)
    have h5 : 5 * (K + 1) * (γ / (80 * (K + 1)) * L) = γ / 16 * L := by
      field_simp; ring
    rw [h5] at h4
    linarith
  have hpow : ∀ (C : ℝ) (k : ℕ) (c : ℝ), 0 < c → ∀ᶠ n : ℕ in Filter.atTop,
      C * Real.log n ^ k ≤ (n : ℝ) ^ c := fun C k c hc => eventually_log_pow_le C k hc
  filter_upwards [htend.eventually hlog, htend.eventually (Filter.eventually_ge_atTop 4),
    htend.eventually (Filter.eventually_ge_atTop (8 / γ)),
    htend.eventually (Filter.eventually_ge_atTop (16 / γ)),
    hpow 25 4 γ hγ0, hpow 6 0 (γ / 8) (by positivity), hpow 2 0 (3 * γ / 8) (by positivity),
    Filter.eventually_ge_atTop 2]
    with n hE hL4 hL8 hL16 hpoly hsix htwo hn2
  intro Ω _ x P hx hP hP1 hmom
  set L := Real.log n with hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hγL : 0 ≤ γ * L := mul_nonneg hγ0.le hL0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hrp : ∀ t : ℝ, (n : ℝ) ^ t = Real.exp (L * t) := fun t => Real.rpow_def_of_pos hn0 t
  set d := ⌊sκ ^ 2 * L ^ 2⌋₊ with hd
  set p := ⌈L ^ 3⌉₊ with hp
  have hdr : (d : ℝ) ≤ sκ ^ 2 * L ^ 2 := Nat.floor_le (by positivity)
  have hdL : (d : ℝ) ≤ L ^ 2 :=
    hdr.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hsκ0.le hsκ1))
  have hsd : Real.sqrt d ≤ sκ * L := by
    rw [Real.sqrt_le_left (by positivity), mul_pow]; exact hdr
  have hpL : L ^ 3 ≤ p := Nat.le_ceil _
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have hpU : (p : ℝ) ≤ 2 * L ^ 3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L ^ 3 by positivity)
    rw [← hp] at this
    linarith
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) ≤ p := hL3.trans hpL
    exact_mod_cast this
  have hsκL : (K + 2) * (sκ * L) = γ / 32 * L := by
    rw [hsκ]; field_simp
  have hL5 : 1 ≤ L ^ 5 := one_le_pow₀ hL1
  have hL25 : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hlogb : ∀ y : ℝ, 0 < y → y ≤ 10 * L ^ 5 → Real.log y ≤ Real.log 10 + 5 * Real.log L := by
    intro y hy0 hy
    refine (Real.log_le_log hy0 hy).trans (le_of_eq ?_)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  set ℓ := Real.log 10 + 5 * Real.log L with hℓ
  have hℓ0 : 0 ≤ ℓ := by
    have h1 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    have h2 := Real.log_nonneg hL1
    rw [hℓ]; linarith
  set ε₀ : ℝ := (n : ℝ) ^ (-(γ / 2)) with hε₀
  set δ : ℝ := (n : ℝ) ^ (-(γ / 8)) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hn0 _
  have hε0 : 0 < ε₀ := Real.rpow_pos_of_pos hn0 _
  have hεδ : 2 * ε₀ ≤ δ := by
    have h := htwo
    rw [pow_zero, mul_one] at h
    calc 2 * ε₀ ≤ (n : ℝ) ^ (3 * γ / 8) * ε₀ := mul_le_mul_of_nonneg_right h hε0.le
      _ = δ := by rw [hε₀, hδ, ← Real.rpow_add hn0]; congr 1; ring
  have hδ6 : δ ≤ 1 / 6 := by
    have h := hsix
    rw [pow_zero, mul_one] at h
    rw [hδ, Real.rpow_neg hn0.le, one_div]
    exact inv_anti₀ (by norm_num) h
  have hε2 : ε₀ ≤ 1 / 2 := by linarith
  set μ : Finset (Sym2 (Fin n)) → ℝ := fun H => ∑ ω, P ω * chi x H ω with hμ
  set E := allPairs (univ : Finset (Fin n)) with hE'
  set I := E.powerset.filter (fun A => A.card ≤ d) with hI
  have hmemI : ∀ A, A ∈ I ↔ A ⊆ E ∧ A.card ≤ d := fun A => by rw [hI, mem_filter, mem_powerset]
  have h0I : (∅ : Finset (Sym2 (Fin n))) ∈ I := (hmemI _).2 ⟨empty_subset _, Nat.zero_le _⟩
  have hnd : ∀ A ⊆ E, ∀ e ∈ A, ¬ e.IsDiag := fun A hA e he => (mem_allPairs.1 (hA he)).1
  have hμ0 : μ ∅ = 1 := by simp [hμ, hP1]
  set w : Finset (Sym2 (Fin n)) → ℝ := fun A => (n : ℝ) ^ (-(a * (verts A).card)) with hw
  have hw0 : ∀ A, 0 < w A := fun A => Real.rpow_pos_of_pos hn0 _
  have hwe : w ∅ = 1 := by simp [hw, verts]
  set M : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → ℝ :=
    fun A B => μ (A ∆ B) - if A = B then 1 else 0 with hM
  have hMsymm : ∀ A B, M A B = M B A := fun A B => by
    simp only [hM, symmDiff_comm A B, eq_comm (a := A)]
  -- the weighted row sums of `G - 1`
  have hrow : ∀ A ∈ I, ∑ B ∈ I, |M A B| * w B ≤ ε₀ * w A := by
    intro A hA
    obtain ⟨hAE, hAd⟩ := (hmemI A).1 hA
    have h1 : ∑ B ∈ I, |M A B| * w B = ∑ B ∈ I.erase A, |μ (A ∆ B)| * w B := by
      rw [← sum_erase (a := A) I (by simp [hM, hμ0])]
      refine sum_congr rfl fun B hB => ?_
      simp only [hM, ite_eq_right (ne_of_mem_erase hB).symm, sub_zero]
    set J := (I.erase A).image (fun B => A ∆ B) with hJ
    have h2 : ∑ B ∈ I.erase A, |μ (A ∆ B)| * w B = ∑ H ∈ J, |μ H| * w (A ∆ H) := by
      rw [hJ, sum_image (fun B _ C _ h => symmDiff_right_injective A h)]
      simp only [symmDiff_symmDiff_cancel_left]
    have hJprop : ∀ H ∈ J, H ⊆ E ∧ H.card ≤ 2 * d ∧ H.Nonempty ∧ (A ∆ H).card ≤ d := by
      intro H hH
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hH
      obtain ⟨hBA, hBI⟩ := mem_erase.1 hB
      obtain ⟨hBE, hBd⟩ := (hmemI B).1 hBI
      have hsub : A ∆ B ⊆ A ∪ B := symmDiff_le_sup (a := A) (b := B)
      refine ⟨hsub.trans (union_subset hAE hBE), ?_, ?_, ?_⟩
      · have := (card_le_card hsub).trans (card_union_le _ _)
        omega
      · rw [nonempty_iff_ne_empty, Ne, ← bot_eq_empty, symmDiff_eq_bot]
        exact Ne.symm hBA
      · rwa [symmDiff_symmDiff_cancel_left]
    set key : Finset (Sym2 (Fin n)) → ℕ × ℕ :=
      fun H => ((verts H).card, (verts H \ verts A).card) with hkey
    set R := Ico 2 (4 * d + 1) ×ˢ range (4 * d + 1) with hR
    have hmaps : ∀ H ∈ J, key H ∈ R := by
      intro H hH
      obtain ⟨hHE, hHd, hHne, _⟩ := hJprop H hH
      have h3 := two_le_card_verts hHne (hnd H hHE)
      have h4 := card_verts_le H
      have h5 : (verts H \ verts A).card ≤ (verts H).card := card_le_card sdiff_subset
      simp only [hR, hkey, mem_product, mem_Ico, mem_range]
      omega
    have hfib : ∀ us ∈ R, ∑ H ∈ J.filter (fun H => key H = us), |μ H| * w (A ∆ H)
        ≤ (n : ℝ) ^ (-(3 * γ / 2)) * w A := by
      rintro ⟨u, s⟩ hus
      rw [hR, mem_product, mem_Ico, mem_range] at hus
      set Jf := J.filter (fun H => key H = (u, s)) with hJf
      have hJfp : ∀ H ∈ Jf, (∀ e ∈ H, ¬ e.IsDiag) ∧ H.card ≤ 2 * d ∧ (verts H).card = u ∧
          (verts H \ verts A).card = s := by
        intro H hH
        obtain ⟨hHJ, hk⟩ := mem_filter.1 hH
        obtain ⟨hHE, hHd, _, _⟩ := hJprop H hHJ
        rw [hkey] at hk
        exact ⟨hnd H hHE, hHd, (Prod.mk.inj hk).1, (Prod.mk.inj hk).2⟩
      rcases Jf.eq_empty_or_nonempty with h | ⟨H₀, hH₀⟩
      · rw [h, sum_empty]; exact mul_nonneg (by positivity) (hw0 A).le
      have hsu : s ≤ u := by
        obtain ⟨_, _, h3, h4⟩ := hJfp H₀ hH₀
        rw [← h3, ← h4]; exact card_le_card sdiff_subset
      have hu4 : u ≤ 4 * d := by omega
      have hd1 : 1 ≤ d := by omega
      have hcard := card_new_old_le (verts A) Jf u s (2 * d) hJfp
      set B₁ : ℝ := (n : ℝ) ^ (-(b * u)) *
        Real.exp (K * (u * Real.log (2 + u) + u * Real.sqrt (2 * d))) with hB₁
      set B₂ : ℝ := w A * (n : ℝ) ^ (-(a * (2 * s - u))) with hB₂
      have hterm : ∀ H ∈ Jf, |μ H| * w (A ∆ H) ≤ B₁ * B₂ := by
        intro H hH
        obtain ⟨hHnd, hHd, hHu, hHs⟩ := hJfp H hH
        obtain ⟨hHJ, _⟩ := mem_filter.1 hH
        obtain ⟨hHE, _, _, hBd⟩ := hJprop H hHJ
        refine mul_le_mul ?_ ?_ (hw0 _).le (by positivity)
        · have hHL : (H.card : ℝ) ≤ L ^ 6 := by
            have h6 : (H.card : ℝ) ≤ 2 * d := by exact_mod_cast hHd
            have h7 : (2 : ℝ) ≤ L ^ 4 := by
              have : (4 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL4 4
              linarith
            have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg L)
            nlinarith
          refine (hmom H hHE hHL).trans ?_
          rw [hHu, hB₁]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have h9 := card_le_verts_sqrt hHnd hHd
          rw [hHu] at h9
          push_cast at h9
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        · rw [hB₂, hw]
          dsimp only
          rw [← Real.rpow_add hn0]
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          have hv : (verts A).card + 2 * s ≤ (verts (A ∆ H)).card + u := by
            have hsub : (verts H \ verts A) ∪ (verts A \ verts H) ⊆ verts (A ∆ H) := by
              intro v hv
              rcases mem_union.1 hv with hv | hv <;> obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
              · obtain ⟨e, he, hve⟩ := mem_verts.1 h1
                refine mem_verts.2 ⟨e, mem_symmDiff.2 (Or.inr ⟨he, fun h => ?_⟩), hve⟩
                exact h2 (mem_verts.2 ⟨e, h, hve⟩)
              · obtain ⟨e, he, hve⟩ := mem_verts.1 h1
                refine mem_verts.2 ⟨e, mem_symmDiff.2 (Or.inl ⟨he, fun h => ?_⟩), hve⟩
                exact h2 (mem_verts.2 ⟨e, h, hve⟩)
            have h3 := card_le_card hsub
            rw [card_union_of_disjoint disjoint_sdiff_sdiff, hHs] at h3
            have h4 := card_sdiff_add_card_inter (verts A) (verts H)
            have h5 := card_sdiff_add_card_inter (verts H) (verts A)
            rw [inter_comm] at h5
            omega
          have hvr : ((verts A).card : ℝ) + 2 * s ≤ (verts (A ∆ H)).card + u := by
            exact_mod_cast hv
          have ha0 : 0 ≤ a := by rw [ha]; positivity
          nlinarith [mul_le_mul_of_nonneg_left hvr ha0]
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
      have hvA : ((verts A).card : ℝ) ^ (u - s) ≤ Real.exp (u * Real.log (2 * d + 1)) := by
        have h3 : ((verts A).card : ℝ) ≤ 2 * d + 1 := by
          have := card_verts_le A
          exact_mod_cast (show (verts A).card ≤ 2 * d + 1 by omega)
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _).trans
          (pow_le_pow_right₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
            (Nat.sub_le _ _))
      have hE1 : Real.log (2 * d + 1) + 2 * Real.sqrt (2 * d)
          + K * (Real.log (2 + u) + Real.sqrt (2 * d)) ≤ γ / 4 * L := by
        have hdd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have hur : (u : ℝ) ≤ 4 * d := by exact_mod_cast hu4
        have l1 : Real.log (2 * d + 1) ≤ ℓ := hlogb _ (by positivity) (by linarith)
        have l2 : Real.log (2 + u) ≤ ℓ := hlogb _ (by positivity) (by linarith)
        have s2 : Real.sqrt (2 * d) ≤ 2 * (sκ * L) := by
          rw [Real.sqrt_le_left (by positivity)]
          have h1 := mul_nonneg (show 0 ≤ sκ ^ 2 by positivity) (sq_nonneg L)
          have h2 : (2 * (sκ * L)) ^ 2 = 4 * (sκ ^ 2 * L ^ 2) := by ring
          linarith
        have m1 := mul_le_mul_of_nonneg_left l2 (show 0 ≤ K by linarith)
        have m2 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ K + 2 by linarith)
        linarith
      have htot : (n : ℝ) ^ s * Real.exp (u * Real.log (2 * d + 1))
          * Real.exp (2 * u * Real.sqrt ((2 * d : ℕ) : ℝ)) * (B₁ * B₂)
          ≤ (n : ℝ) ^ (-(3 * γ / 2)) * w A := by
        have hns : (n : ℝ) ^ s = Real.exp (L * s) := by
          rw [← Real.rpow_natCast, hrp]
        have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast hus.1.1
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        push_cast
        rw [hB₁, hB₂, hns, hrp, hrp (-(a * (2 * s - u))), hrp (-(3 * γ / 2))]
        have : ∀ y₁ y₂ y₃ y₄ y₅ y₆ : ℝ, Real.exp y₁ * Real.exp y₂ * Real.exp y₃ *
            (Real.exp y₄ * Real.exp y₅ * (w A * Real.exp y₆))
            = Real.exp (y₁ + y₂ + y₃ + y₄ + y₅ + y₆) * w A := by
          intro y₁ y₂ y₃ y₄ y₅ y₆
          simp only [Real.exp_add]; ring
        rw [this]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hw0 A).le
        have m1 := mul_le_mul_of_nonneg_left hE1 (show (0 : ℝ) ≤ u by positivity)
        have m2 : 0 ≤ L * γ * s := by positivity
        have m3 := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ L * γ by positivity)
        have expo : L * s + -(a * (2 * s - u)) * L + -(b * u) * L
            = -(2 * (L * γ * s)) - L * γ * u := by
          rw [hab, ha]; ring
        linear_combination m1 + 3 / 4 * m3 + 2 * m2 + expo.le
      refine le_trans ?_ htot
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hvA (by positivity)) (Real.exp_pos _).le
    have h3 : ∑ H ∈ J, |μ H| * w (A ∆ H) ≤ R.card * ((n : ℝ) ^ (-(3 * γ / 2)) * w A) := by
      rw [← sum_fiberwise_of_maps_to hmaps, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hfib
    have h4 : (R.card : ℝ) * (n : ℝ) ^ (-(3 * γ / 2)) ≤ ε₀ := by
      rcases Nat.eq_zero_or_pos d with h | h
      · have : R = ∅ := by rw [hR, h]; rfl
        rw [this]; simpa using hε0.le
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h
      have h5 : (R.card : ℝ) ≤ (n : ℝ) ^ γ := by
        have : R.card ≤ (4 * d + 1) * (4 * d + 1) := by
          rw [hR, card_product, Nat.card_Ico, card_range]
          exact Nat.mul_le_mul_right _ (by omega)
        have : (R.card : ℝ) ≤ (4 * d + 1) * (4 * d + 1) := by exact_mod_cast this
        refine this.trans (le_trans ?_ hpoly)
        have h6 : (4 * (d : ℝ) + 1) ≤ 5 * L ^ 2 := by linarith
        have h7 := mul_le_mul h6 h6 (by positivity) (by positivity)
        linear_combination h7
      calc (R.card : ℝ) * (n : ℝ) ^ (-(3 * γ / 2)) ≤ (n : ℝ) ^ γ * (n : ℝ) ^ (-(3 * γ / 2)) :=
            mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = ε₀ := by rw [hε₀, ← Real.rpow_add hn0]; congr 1; ring
    rw [h1, h2]
    refine h3.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 (hw0 A).le
  -- the Gram matrix
  have hquad : ∀ z : I → ℝ,
      (∑ i, z i ^ 2) / 2 ≤ ∑ i : I, ∑ j : I, z i * μ (i.1 ∆ j.1) * z j := by
    intro z
    have h := schur_test (fun i j : I => M i.1 j.1) (fun i => w i.1) ε₀
      (fun i j => hMsymm _ _) (fun i => hw0 _)
      (fun i => by
        rw [sum_coe_sort I (fun B => |M i.1 B| * w B)]
        exact hrow _ i.2) z
    have h2 : ∑ i : I, ∑ j : I, z i * M i.1 j.1 * z j
        = (∑ i : I, ∑ j : I, z i * μ (i.1 ∆ j.1) * z j) - ∑ i, z i ^ 2 := by
      have : ∀ i : I, ∑ j : I, z i * M i.1 j.1 * z j
          = (∑ j : I, z i * μ (i.1 ∆ j.1) * z j) - z i ^ 2 := by
        intro i
        simp only [hM, mul_sub, sub_mul, sum_sub_distrib, Subtype.coe_inj, mul_ite, ite_mul,
          mul_one, mul_zero, zero_mul, sum_ite_eq, mem_univ, ite_true, sq]
      simp only [this, sum_sub_distrib]
    rw [h2] at h
    have h3 := (abs_le.1 h).1
    have h4 := mul_le_mul_of_nonneg_right hε2 (sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (z i))
    linarith
  set G : Matrix I I ℝ := Matrix.of (fun i j => μ (i.1 ∆ j.1)) with hG
  have hGinj : Function.Injective G.mulVec := by
    intro u v huv
    have h0 : G.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h1 := hquad (u - v)
    have h2 : ∑ i : I, ∑ j : I, (u - v) i * μ (i.1 ∆ j.1) * (u - v) j = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have := congr_fun h0 i
      simp only [Matrix.mulVec, dotProduct, hG, Matrix.of_apply, Pi.zero_apply] at this
      rw [sum_congr rfl (fun j _ => mul_assoc ((u - v) i) _ _), ← mul_sum, this, mul_zero]
    rw [h2] at h1
    have h3 : ∑ i, (u - v) i ^ 2 = 0 :=
      le_antisymm (by linarith) (sum_nonneg fun i _ => sq_nonneg _)
    funext i
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h3 i (mem_univ _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  set i₀ : I := ⟨∅, h0I⟩ with hi₀
  set e₀ : I → ℝ := Pi.single i₀ 1 with he₀
  have hsurj : Function.Surjective G.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hGinj)
  obtain ⟨c, hc⟩ := hsurj (G.mulVec e₀ - e₀)
  have hcrow : ∀ i : I, ∑ j : I, μ (i.1 ∆ j.1) * c j = μ i.1 - e₀ i := by
    intro i
    have := congr_fun hc i
    simp only [Matrix.mulVec, dotProduct, hG, Matrix.of_apply, Pi.sub_apply] at this
    rw [this, he₀]
    congr 1
    rw [sum_eq_single i₀ (fun b _ hb => by simp [hb]) (by simp)]
    simp [hi₀, ← bot_eq_empty]
  have hcw : ∀ i : I, |c i| ≤ 2 * ε₀ * w i.1 := by
    have : Nonempty I := ⟨i₀⟩
    obtain ⟨k, _, hk⟩ := exists_max_image univ (fun i : I => |c i| / w i.1) univ_nonempty
    set m := |c k| / w k.1 with hm
    have hcm : ∀ i : I, |c i| ≤ m * w i.1 := fun i =>
      (div_le_iff₀ (hw0 _)).1 (hk i (mem_univ _))
    have hm0 : 0 ≤ m := div_nonneg (abs_nonneg _) (hw0 _).le
    have h1 : ∀ i : I, c i = ∑ j : I, M i.1 j.1 * (e₀ j - c j) := by
      intro i
      have h2 : ∑ j : I, M i.1 j.1 * (e₀ j - c j)
          = ∑ j : I, (μ (i.1 ∆ j.1) * e₀ j - μ (i.1 ∆ j.1) * c j
              - (if i = j then e₀ j - c j else 0)) := by
        refine sum_congr rfl fun j _ => ?_
        simp only [hM, Subtype.coe_inj]
        split <;> ring
      rw [h2, sum_sub_distrib, sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _), hcrow]
      have h3 : ∑ j : I, μ (i.1 ∆ j.1) * e₀ j = μ i.1 := by
        rw [sum_eq_single i₀ (fun b _ hb => by simp [he₀, hb]) (by simp)]
        simp [he₀, hi₀, ← bot_eq_empty]
      rw [h3]; ring
    have h4 : ∀ j : I, |e₀ j - c j| ≤ (1 + m) * w j.1 := by
      intro j
      have h5 : |e₀ j| ≤ w j.1 := by
        rcases eq_or_ne j i₀ with h | h
        · rw [h]; simp [he₀, hi₀, hwe]
        · simp [he₀, h, (hw0 j.1).le]
      have h6 := abs_sub (e₀ j) (c j)
      have h7 := hcm j
      linear_combination h6 + h5 + h7
    have h8 : m ≤ ε₀ * (1 + m) := by
      rw [hm, div_le_iff₀ (hw0 _), ← hm]
      conv_lhs => rw [h1 k]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h9 : ∑ j : I, |M k.1 j.1 * (e₀ j - c j)|
          ≤ ∑ j : I, (1 + m) * (|M k.1 j.1| * w j.1) := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (h4 j) (abs_nonneg _)).trans_eq (by ring)
      rw [← mul_sum, sum_coe_sort I (fun B => |M k.1 B| * w B)] at h9
      refine h9.trans ((mul_le_mul_of_nonneg_left (hrow _ k.2) (by positivity)).trans_eq ?_)
      ring
    have hm2 : m ≤ 2 * ε₀ := by
      have := mul_le_mul_of_nonneg_right hε2 hm0
      linarith
    exact fun i => (hcm i).trans (mul_le_mul_of_nonneg_right hm2 (hw0 _).le)
  set I' := I.erase ∅ with hI'
  set cc : Finset (Sym2 (Fin n)) → ℝ := fun A => if h : A ∈ I then c ⟨A, h⟩ else 0 with hcc
  have hccw : ∀ A, |cc A| ≤ 2 * ε₀ * w A := by
    intro A
    simp only [hcc]
    split
    · next h => exact hcw ⟨A, h⟩
    · rw [abs_zero]; exact mul_nonneg (by positivity) (hw0 A).le
  have hsumI : ∀ φ : Finset (Sym2 (Fin n)) → ℝ, ∑ j : I, φ j.1 * c j = ∑ A ∈ I, φ A * cc A := by
    intro φ
    rw [← sum_coe_sort I (fun A => φ A * cc A)]
    exact sum_congr rfl fun j _ => by simp [hcc, j.2]
  set g : Ω → ℝ := fun ω => ∑ A ∈ I, cc A * chi x A ω with hg
  set g₀ : Ω → ℝ := fun ω => ∑ A ∈ I', cc A * chi x A ω with hg₀
  have hgg : ∀ ω, g ω = cc ∅ + g₀ ω := by
    intro ω
    simp only [hg, hg₀, hI']
    rw [← add_sum_erase I _ h0I, chi_empty, mul_one]
  have hmean : ∀ B ∈ I, ∑ ω, P ω * chi x B ω * g ω = μ B - if B = ∅ then 1 else 0 := by
    intro B hB
    have h1 : ∑ ω, P ω * chi x B ω * g ω = ∑ A ∈ I, μ (B ∆ A) * cc A := by
      simp only [hg, mul_sum, hμ, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun A _ => sum_congr rfl fun ω _ => ?_
      rw [← chi_mul x hx]; ring
    rw [h1, ← hsumI (fun A => μ (B ∆ A)), hcrow ⟨B, hB⟩, he₀, Pi.single_apply]
    simp only [hi₀, Subtype.mk.injEq]
  -- the large values of the correction
  have hmoment : ∑ ω, P ω * g₀ ω ^ (2 * p) ≤ (n : ℝ) ^ (-(γ * p)) := by
    set F := Fintype.piFinset (fun _ : Fin (2 * p) => I') with hF
    set prodw : (Fin (2 * p) → Finset (Sym2 (Fin n))) → ℝ :=
      fun f => (∏ i, w (f i)) * |μ (oddSet f)| with hprodw
    have hexp : ∑ ω, P ω * g₀ ω ^ (2 * p) = ∑ f ∈ F, (∏ i, cc (f i)) * μ (oddSet f) := by
      have h1 : ∀ ω, g₀ ω ^ (2 * p) = ∑ f ∈ F, (∏ i, cc (f i)) * chi x (oddSet f) ω := by
        intro ω
        rw [hg₀]
        dsimp only
        rw [sum_pow']
        refine sum_congr rfl fun f _ => ?_
        rw [prod_mul_distrib, prod_chi x hx]
      simp only [h1, mul_sum, hμ]
      rw [sum_comm]
      exact sum_congr rfl fun f _ => sum_congr rfl fun ω _ => by ring
    have h2 : ∑ f ∈ F, (∏ i, cc (f i)) * μ (oddSet f) ≤ ∑ f ∈ F, prodw f := by
      refine sum_le_sum fun f _ => (le_abs_self _).trans ?_
      rw [abs_mul, abs_prod]
      refine mul_le_mul_of_nonneg_right
        (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)) (abs_nonneg _)
      exact (hccw _).trans (mul_le_of_le_one_left (hw0 _).le (by linarith))
    set key : (Fin (2 * p) → Finset (Sym2 (Fin n))) → (Fin (2 * p) → ℕ) :=
      fun f i => (verts (f i)).card with hkey
    set S := Fintype.piFinset (fun _ : Fin (2 * p) => range (2 * d + 1)) with hS
    have hFmem : ∀ f ∈ F, ∀ i, f i ⊆ E ∧ (f i).card ≤ d ∧ (f i).Nonempty := by
      intro f hf i
      have := Fintype.mem_piFinset.1 hf i
      rw [hI', mem_erase, hmemI] at this
      exact ⟨this.2.1, this.2.2, nonempty_iff_ne_empty.2 this.1⟩
    have hmaps : ∀ f ∈ F, key f ∈ S := by
      intro f hf
      refine Fintype.mem_piFinset.2 fun i => mem_range.2 ?_
      have := card_verts_le (f i)
      have := (hFmem f hf i).2.1
      simp only [hkey]; omega
    have hfib : ∀ σ ∈ S, ∑ f ∈ F.filter (fun f => key f = σ), prodw f
        ≤ (n : ℝ) ^ (-(3 * γ * p)) := by
      intro σ hσ
      set Ff := F.filter (fun f => key f = σ) with hFf
      rcases Ff.eq_empty_or_nonempty with h | ⟨f₀, hf₀⟩
      · rw [h, sum_empty]; positivity
      set T := ∑ i, σ i with hT
      have hσv : ∀ f ∈ Ff, ∀ i, (verts (f i)).card = σ i := fun f hf i =>
        congr_fun (mem_filter.1 hf).2 i
      have hσ2 : ∀ i, 2 ≤ σ i ∧ σ i ≤ 2 * d := by
        intro i
        have h1 := hFmem f₀ (mem_filter.1 hf₀).1 i
        refine ⟨?_, ?_⟩
        · rw [← hσv f₀ hf₀ i]; exact two_le_card_verts h1.2.2 (hnd _ h1.1)
        · have := mem_range.1 (Fintype.mem_piFinset.1 hσ i)
          omega
      have hT4 : 4 * p ≤ T := by
        have := sum_le_sum (s := univ) fun i _ => (hσ2 i).1
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
        omega
      have hTU : T ≤ 4 * p * d := by
        have := sum_le_sum (s := univ) fun i _ => (hσ2 i).2
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
        refine this.trans_eq ?_
        ring
      have hT1 : 1 ≤ T := by omega
      have hTr : (0 : ℝ) < T := by exact_mod_cast hT1
      have hd1 : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · rw [h] at hTU; omega
        · exact h
      set E2 : ℝ := K * (Real.log (2 + 4 * p * d) + Real.sqrt d) with hE2
      set B : ℝ := (n : ℝ) ^ (-(γ * T)) * Real.exp (T * E2) with hB
      have hterm : ∀ f ∈ Ff, prodw f
          ≤ B * ((n : ℝ) ^ (univ.biUnion (fun i => verts (f i))).card)⁻¹ := by
        intro f hf
        have hfF := (mem_filter.1 hf).1
        set U := univ.biUnion (fun i => verts (f i)) with hU
        set H := oddSet f with hH
        have hHsub : H ⊆ univ.biUnion f := oddSet_subset f
        have hHE : H ⊆ E :=
          hHsub.trans (biUnion_subset.2 fun i _ => (hFmem f hfF i).1)
        have hvH : verts H ⊆ U := by
          intro v hv
          obtain ⟨e, he, hve⟩ := mem_verts.1 hv
          obtain ⟨i, _, hi⟩ := mem_biUnion.1 (hHsub he)
          exact mem_biUnion.2 ⟨i, mem_univ _, mem_verts.2 ⟨e, hi, hve⟩⟩
        have hUT : U.card ≤ T := by
          refine card_biUnion_le.trans_eq ?_
          exact sum_congr rfl fun i _ => hσv f hf i
        set h := (verts H).card with hh
        have hhT : h ≤ T := (card_le_card hvH).trans hUT
        have h2U : 2 * U.card ≤ T + h := by
          have := two_mul_card_biUnion_le f
          rwa [← hU, ← hH, sum_congr rfl fun i _ => hσv f hf i] at this
        have hHd : H.card ≤ 2 * p * d := by
          refine (card_le_card hHsub).trans (card_biUnion_le.trans ?_)
          refine (sum_le_sum fun i (_ : i ∈ univ) => (hFmem f hfF i).2.1).trans_eq ?_
          simp
        have hHT : (H.card : ℝ) ≤ T * Real.sqrt d := by
          have h1 : H.card ≤ ∑ i, (f i).card := (card_le_card hHsub).trans card_biUnion_le
          have h2 : (H.card : ℝ) ≤ ∑ i, ((f i).card : ℝ) := by exact_mod_cast h1
          rw [hT, Nat.cast_sum, sum_mul]
          refine h2.trans (sum_le_sum fun i _ => ?_)
          have := card_le_verts_sqrt (hnd _ (hFmem f hfF i).1) (hFmem f hfF i).2.1
          rwa [hσv f hf i] at this
        have hHL : (H.card : ℝ) ≤ L ^ 6 := by
          have h1 : (H.card : ℝ) ≤ 2 * p * d := by exact_mod_cast hHd
          have h2 : (p : ℝ) * d ≤ (2 * L ^ 3) * L ^ 2 :=
            mul_le_mul hpU hdL (Nat.cast_nonneg _) (by positivity)
          have h3 := mul_le_mul_of_nonneg_left hL4 (show 0 ≤ L ^ 5 by positivity)
          linear_combination h1 + 2 * h2 + h3
        have hμH := hmom H hHE hHL
        have hwp : ∏ i, w (f i) = (n : ℝ) ^ (-(a * T)) := by
          simp only [hw]
          rw [← Real.rpow_sum_of_pos hn0]
          congr 1
          rw [sum_neg_distrib, ← mul_sum, hT, Nat.cast_sum]
          exact congrArg _ (congrArg _ (sum_congr rfl fun i _ => by rw [hσv f hf i]))
        have hexpo : K * (h * Real.log (2 + h) + H.card) ≤ T * E2 := by
          have h1 : (h : ℝ) ≤ T := by exact_mod_cast hhT
          have h2 : (h : ℝ) ≤ 4 * p * d := by exact_mod_cast hhT.trans hTU
          have h3 : Real.log (2 + h) ≤ Real.log (2 + 4 * p * d) :=
            Real.log_le_log (by have : (0 : ℝ) ≤ h := Nat.cast_nonneg _; linarith) (by linarith)
          have h4 : 0 ≤ Real.log (2 + h) :=
            Real.log_nonneg (by have : (0 : ℝ) ≤ h := Nat.cast_nonneg h; linarith)
          have h5 := mul_le_mul h1 h3 h4 (Nat.cast_nonneg T)
          have h6 := mul_le_mul_of_nonneg_left (add_le_add h5 hHT) (show 0 ≤ K by linarith)
          rw [hE2]; linear_combination h6
        simp only [hprodw]
        rw [hwp, ← hH]
        refine (mul_le_mul_of_nonneg_left hμH (by positivity)).trans ?_
        rw [← hh, hB, ← Real.rpow_natCast, ← Real.rpow_neg hn0.le]
        have : (n : ℝ) ^ (-(a * T)) * ((n : ℝ) ^ (-(b * h)) *
            Real.exp (K * (h * Real.log (2 + h) + H.card)))
            = (n : ℝ) ^ (-(a * T) + -(b * h)) *
              Real.exp (K * (h * Real.log (2 + h) + H.card)) := by
          rw [Real.rpow_add hn0]; ring
        rw [this, mul_right_comm, ← Real.rpow_add hn0]
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn1 ?_) (Real.exp_le_exp.2 hexpo)
          (Real.exp_pos _).le (by positivity)
        have h1 : 2 * (U.card : ℝ) ≤ T + h := by exact_mod_cast h2U
        have h2 : 0 ≤ γ * h := mul_nonneg hγ0.le (Nat.cast_nonneg _)
        rw [hab, ha]
        nlinarith
      have hcount := sum_lists_le (n := n) (d := d) (by omega) σ Ff (fun f hf i =>
        ⟨hnd _ (hFmem f (mem_filter.1 hf).1 i).1, (hFmem f (mem_filter.1 hf).1 i).2.1,
          hσv f hf i⟩)
      rw [← hT] at hcount
      refine (sum_le_sum hterm).trans ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hcount (by positivity)).trans ?_
      have hT1' : ((T : ℝ) + 1) ≤ Real.exp T := Real.add_one_le_exp _
      have hTT : (T : ℝ) ^ T = Real.exp (T * Real.log T) := by
        rw [Real.exp_nat_mul, Real.exp_log hTr]
      have hE3 : E2 + 2 * Real.sqrt d + 1 + Real.log T ≤ γ / 4 * L := by
        have h1 : (p : ℝ) * d ≤ (2 * L ^ 3) * L ^ 2 :=
          mul_le_mul hpU hdL (Nat.cast_nonneg _) (by positivity)
        have h1' : (p : ℝ) * d ≤ 2 * L ^ 5 := h1.trans_eq (by ring)
        have l1 : Real.log (2 + 4 * p * d) ≤ ℓ :=
          hlogb _ (by positivity) (by linear_combination 4 * h1' + 2 * hL5)
        have hTr' : (T : ℝ) ≤ 4 * p * d := by exact_mod_cast hTU
        have l2 : Real.log T ≤ ℓ := hlogb _ hTr (by linear_combination hTr' + 4 * h1' + 2 * hL5)
        have m1 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ K by linarith)
        have m2 := mul_le_mul_of_nonneg_left hsd (show 0 ≤ K + 2 by linarith)
        rw [hE2]; linarith
      have : B * (Real.exp (2 * T * Real.sqrt d) * ((T + 1) * (T : ℝ) ^ T))
          ≤ (n : ℝ) ^ (-(γ * T)) * Real.exp (T * (E2 + 2 * Real.sqrt d + 1 + Real.log T)) := by
        rw [hB, hTT]
        have h1 : (n : ℝ) ^ (-(γ * T)) * Real.exp (T * (E2 + 2 * Real.sqrt d + 1 + Real.log T))
            = (n : ℝ) ^ (-(γ * T)) * Real.exp (T * E2) * (Real.exp (2 * T * Real.sqrt d) *
              (Real.exp T * Real.exp (T * Real.log T))) := by
          rw [mul_assoc]
          congr 1
          simp only [← Real.exp_add]
          congr 1; ring
        rw [h1]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hT1' (Real.exp_pos _).le) (Real.exp_pos _).le)
          (by positivity)
      refine this.trans ?_
      rw [hrp, hrp, ← Real.exp_add, Real.exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_left hE3 (Nat.cast_nonneg (α := ℝ) T)
      have h2 : (4 : ℝ) * p ≤ T := by exact_mod_cast hT4
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ L * γ by positivity)
      linear_combination h1 + 3 / 4 * h3
    have h3 : ∑ f ∈ F, prodw f ≤ S.card * (n : ℝ) ^ (-(3 * γ * p)) := by
      rw [← sum_fiberwise_of_maps_to hmaps, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hfib
    have h4 : (S.card : ℝ) ≤ (n : ℝ) ^ (γ * p) := by
      have h5 : S.card = (2 * d + 1) ^ (2 * p) := by
        rw [hS, Fintype.card_piFinset]
        simp
      have h6 : 2 * Real.log (2 * d + 1) ≤ γ * L := by
        have l1 : Real.log (2 * d + 1) ≤ ℓ :=
          hlogb _ (by positivity) (by linear_combination 2 * hdL + 2 * hL25 + hL5 + 7 * hL5)
        have m1 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ K + 1 by linarith) hℓ0
        have m2 : 0 ≤ γ * L := by positivity
        linarith
      rw [h5, hrp]
      push_cast
      have h7 : (2 * (d : ℝ) + 1) ^ (2 * p)
          = Real.exp ((2 * p : ℕ) * Real.log (2 * d + 1)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [h7, Real.exp_le_exp]
      push_cast
      have := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) p)
      linear_combination this
    rw [hexp]
    refine (h2.trans h3).trans ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_)
    rw [← Real.rpow_add hn0]
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    have : 0 ≤ γ * p := by positivity
    linarith
  set tail : ℝ := ∑ ω, P ω * (if δ < |g₀ ω| then |g₀ ω| else 0) with htail
  have htail0 : 0 ≤ tail := sum_nonneg fun ω _ => mul_nonneg (hP ω) (by split <;> positivity)
  have htb : tail ≤ (n : ℝ) ^ (-(3 * γ * p / 4)) := by
    have h1 : tail ≤ (∑ ω, P ω * g₀ ω ^ (2 * p)) / δ ^ (2 * p - 1) := by
      rw [htail, sum_div]
      refine sum_le_sum fun ω _ => ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hP ω)
      rw [le_div_iff₀ (pow_pos hδ0 _)]
      have heven : g₀ ω ^ (2 * p) = |g₀ ω| ^ (2 * p) := by
        rw [pow_mul, pow_mul, sq_abs]
      split
      · next h =>
        have h2 : |g₀ ω| ^ (2 * p) = |g₀ ω| * |g₀ ω| ^ (2 * p - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [heven, h2]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le h.le _) (abs_nonneg _)
      · rw [zero_mul, heven]; positivity
    refine h1.trans ?_
    rw [div_le_iff₀ (pow_pos hδ0 _)]
    refine hmoment.trans ?_
    rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    have h2 : ((2 * p - 1 : ℕ) : ℝ) ≤ 2 * p := by exact_mod_cast Nat.sub_le _ _
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ γ / 8 by positivity)
    linear_combination h3
  have hNn : (I.card : ℝ) ≤ (n : ℝ) ^ ((3 * d : ℕ) : ℝ) := by
    have h1 : I.card ≤ (E.card + 1) ^ d := card_powerset_le_pow E d
    have h2 : E.card + 1 ≤ n ^ 3 := by
      have h3 : E.card = n.choose 2 := by
        rw [hE', card_allPairs, card_univ, Fintype.card_fin]
      have h4 := Nat.choose_le_pow n 2
      have h5 : n ^ 2 * 2 ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn2
      have h6 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
      rw [h3, pow_succ n 2]; omega
    have h7 : I.card ≤ n ^ (3 * d) := by
      rw [pow_mul]; exact h1.trans (Nat.pow_le_pow_left h2 _)
    rw [Real.rpow_natCast]
    exact_mod_cast h7
  have hNtail : 2 * (I.card : ℝ) * tail ≤ δ := by
    have h1 : 2 * (I.card : ℝ) * tail
        ≤ 2 * (n : ℝ) ^ ((3 * d : ℕ) : ℝ) * (n : ℝ) ^ (-(3 * γ * p / 4)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hNn (by norm_num)) htb htail0 (by positivity)
    refine h1.trans ?_
    have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
    rw [h2, hrp, hrp, hδ, hrp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    have l2 : Real.log 2 ≤ L := by
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      linarith
    have h8 : 8 ≤ L * γ := by rwa [div_le_iff₀ hγ0] at hL8
    have h3 : 3 * (d : ℝ) - 3 * γ * p / 4 + γ / 8 + 1 ≤ -(γ / 8) := by
      have h4 := mul_le_mul_of_nonneg_left hpL (show 0 ≤ 3 * γ / 4 by positivity)
      have h5 := mul_le_mul_of_nonneg_right h8 (sq_nonneg L)
      have h6 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
      linear_combination h4 + 3 / 4 * h5 + 3 * hdL + 3 * h6 + hγ1 / 4
    have h9 := mul_le_mul_of_nonneg_left h3 hL0
    linear_combination l2 + h9 + 1 / 8 * hγL
  -- Hahn-Banach
  set U : Submodule ℝ (Ω → ℝ) := Submodule.span ℝ (Set.range (fun i : I => chi x i.1)) with hU
  set Λ : (Ω → ℝ) →ₗ[ℝ] ℝ := ∑ ω, (P ω * g ω) • LinearMap.proj ω with hΛ
  have hΛv : ∀ f, Λ f = ∑ ω, P ω * f ω * g ω := by
    intro f
    simp only [hΛ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact sum_congr rfl fun ω _ => by ring
  have hbound : ∀ f ∈ U, Λ f ≤ 3 * δ * ∑ ω, P ω * |f ω| := by
    intro f hf
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hf
    have hfv : ∀ ω, f ω = ∑ i : I, z i * chi x i.1 ω := fun ω => by
      rw [← hz]; simp [Finset.sum_apply]
    set A1 := ∑ ω, P ω * |f ω| with hA1
    have hA10 : 0 ≤ A1 := sum_nonneg fun ω _ => mul_nonneg (hP ω) (abs_nonneg _)
    have h2 : ∑ ω, P ω * f ω ^ 2 = ∑ i : I, ∑ j : I, z i * μ (i.1 ∆ j.1) * z j := by
      have : ∀ ω, P ω * f ω ^ 2
          = ∑ i : I, ∑ j : I, z i * z j * (P ω * chi x (i.1 ∆ j.1) ω) := by
        intro ω
        rw [sq, hfv, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [← chi_mul x hx]; ring
      simp only [this]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, hμ]
      ring
    have hsup : ∀ ω, |f ω| ≤ 2 * I.card * A1 := by
      intro ω₁
      have : Nonempty Ω := ⟨ω₁⟩
      obtain ⟨ω', _, hω'⟩ := exists_max_image univ (fun ω => |f ω|) univ_nonempty
      refine (hω' ω₁ (mem_univ _)).trans ?_
      set m := |f ω'| with hm
      have hm0 : 0 ≤ m := abs_nonneg _
      have h3 : m ^ 2 ≤ I.card * ∑ i, z i ^ 2 := by
        rw [hm, sq_abs, hfv]
        refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans_eq ?_
        have : ∀ i : I, chi x i.1 ω' ^ 2 = 1 := fun i => by
          rw [← sq_abs, abs_chi x hx, one_pow]
        simp only [this, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
        ring
      have h4 : ∑ i, z i ^ 2 ≤ 2 * ∑ ω, P ω * f ω ^ 2 := by
        rw [h2]; linarith [hquad z]
      have h5 : ∑ ω, P ω * f ω ^ 2 ≤ m * A1 := by
        rw [hA1, mul_sum]
        refine sum_le_sum fun ω _ => ?_
        rw [← sq_abs, sq, mul_left_comm]
        exact mul_le_mul_of_nonneg_right (hω' ω (mem_univ _)) (mul_nonneg (hP ω) (abs_nonneg _))
      have h6 : m * m ≤ (2 * I.card * A1) * m := by
        have := h3.trans (mul_le_mul_of_nonneg_left (h4.trans
          (mul_le_mul_of_nonneg_left h5 zero_le_two)) (Nat.cast_nonneg _))
        linear_combination this
      rcases hm0.eq_or_lt with h | h
      · rw [← h]; exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hA10
      · exact le_of_mul_le_mul_right h6 h
    have h7 : Λ f ≤ ∑ ω, ((|cc ∅| + δ) * (P ω * |f ω|) +
        (2 * I.card * A1) * (P ω * (if δ < |g₀ ω| then |g₀ ω| else 0))) := by
      rw [hΛv]
      refine sum_le_sum fun ω _ => (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hP ω), hgg]
      have h8 := abs_add_le (cc ∅) (g₀ ω)
      have h9 : |f ω| * |g₀ ω| ≤ δ * |f ω|
          + (2 * I.card * A1) * (if δ < |g₀ ω| then |g₀ ω| else 0) := by
        split
        · have := mul_le_mul_of_nonneg_right (hsup ω) (abs_nonneg (g₀ ω))
          linear_combination this + mul_nonneg hδ0.le (abs_nonneg (f ω))
        · next h =>
          have := mul_le_mul_of_nonneg_left (not_lt.1 h) (abs_nonneg (f ω))
          linear_combination this
      have h10 := mul_le_mul_of_nonneg_left h8 (abs_nonneg (f ω))
      have h11 := mul_le_mul_of_nonneg_left
        (show |f ω| * |cc ∅ + g₀ ω| ≤ (|cc ∅| + δ) * |f ω|
          + (2 * I.card * A1) * (if δ < |g₀ ω| then |g₀ ω| else 0) by
            linear_combination h10 + h9) (hP ω)
      linear_combination h11
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hA1, ← htail] at h7
    have hc0 : |cc ∅| ≤ δ := by
      have := hccw ∅
      rw [hwe, mul_one] at this
      exact this.trans hεδ
    have h12 := mul_le_mul_of_nonneg_right hNtail hA10
    have h13 := mul_le_mul_of_nonneg_right hc0 hA10
    linear_combination h7 + h12 + h13
  obtain ⟨r, hr, hrf⟩ := exists_density P hP (3 * δ) (by positivity) U Λ hbound
  refine ⟨r, fun ω => (hr ω).trans (by linarith), fun ω => (hr ω).trans (le_of_eq ?_),
    fun A hA hAd => ?_⟩
  · rw [hδ]; congr 2; rw [hγ]; ring
  have hAI : A ∈ I := (hmemI A).2 ⟨hA, Nat.le_floor (hAd.trans_eq rfl)⟩
  have h1 := hrf (chi x A) (Submodule.subset_span ⟨⟨A, hAI⟩, rfl⟩)
  rw [hΛv, hmean A hAI] at h1
  have h2 : ∑ ω, P ω * (1 - r ω) * chi x A ω = μ A - ∑ ω, P ω * r ω * chi x A ω := by
    rw [hμ, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  rw [h2, h1]; ring

/-- **Correction of approximate moments.** Let `b > 1/2` and `K ≥ 1`. There is `κ > 0` such that
for all large `n`: a law `P` on sign vectors indexed by the pairs of `[n]` whose moments satisfy
`|E χ_A| ≤ n^(-b v(A)) exp (K (v(A) log (2 + v(A)) + |A|))` for `|A| ≤ (log n)^6` can be reweighted
by a density `1 - r`, with `r` uniformly small, so that all its moments of degree at most
`κ (log n)^2` are those of independent fair signs. -/
theorem correction (b K : ℝ) (hb : 1 / 2 < b) (hK : 1 ≤ K) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (Ω : Type) [Fintype Ω] (x : Ω → Sym2 (Fin n) → ℝ) (P : Ω → ℝ),
      (∀ ω e, x ω e = 1 ∨ x ω e = -1) → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      (∀ A ⊆ allPairs (univ : Finset (Fin n)), (A.card : ℝ) ≤ Real.log n ^ 6 →
        |∑ ω, P ω * chi x A ω| ≤ (n : ℝ) ^ (-(b * (verts A).card)) *
          Real.exp (K * ((verts A).card * Real.log (2 + (verts A).card) + A.card))) →
      ∃ r : Ω → ℝ, (∀ ω, |r ω| ≤ 1 / 2) ∧
        (∀ ω, |r ω| ≤ 3 * (n : ℝ) ^ (-((min b 1 - 1 / 2) / 16))) ∧
        ∀ A ⊆ allPairs (univ : Finset (Fin n)), (A.card : ℝ) ≤ κ * Real.log n ^ 2 →
          ∑ ω, P ω * (1 - r ω) * chi x A ω = if A = ∅ then 1 else 0 := by
  obtain ⟨κ, hκ, h⟩ := correction_of_le_one (min b 1) K (lt_min hb (by norm_num))
    (min_le_right _ _) hK
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [h, Filter.eventually_ge_atTop 1] with n hn h1 Ω _ x P hx hP hP1 hmom
  refine hn Ω x P hx hP hP1 fun A hA hAm => (hmom A hA hAm).trans ?_
  refine mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) ?_) (Real.exp_pos _).le
  exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))

end KVWXColorability
