import Conjectures.ErdosNathansonSimultaneousOrders.Thinning
import Mathlib.Analysis.PSeries

/-!
# The proposition of `thinning.md`
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter MeasureTheory
open scoped ENNReal

/-- **Proposition** (`thinning.md`). A sparse set can be thinned so that all forbidden sums and
mixed collisions disappear, while the protected initial segment stays and a tail of the class
`w * c (mod Q)`, apart from the forbidden targets of length `w`, stays covered. -/
theorem thinning {w : ℕ} (hw : 3 ≤ w) {α : ℝ} {P R : Set ℕ} (hP : P.Infinite)
    (hPp : ∀ p ∈ P, p.Prime) (hS : Sparse w α P R) {Q c : ℕ} (hQ : Admissible P Q) (K L0 : ℕ) :
    ∃ L, L0 ≤ L ∧ ∃ J, L < J ∧ ∀ (D : Finset ℕ) (Λ : Finset (ℕ × ℕ)), Data w K J R D Λ →
      ∃ R' : Set ℕ, R' ⊆ R ∧ R ∩ Set.Iic L ⊆ R' ∧ Sparse w α P R' ∧ Sidon (↑D ∪ R') ∧
        (∀ q ∈ Λ, ¬ ∃ x : Fin q.1 → ℕ, (∀ i, x i ∈ R' ∩ cls Q c) ∧ ∑ i, x i = q.2) ∧
        ∀ z, L ≤ 2 * z → z ≡ w * c [MOD Q] → (∀ q ∈ Λ, q.1 = w → z ≠ q.2) →
          ∃ x : Fin w → ℕ, Function.Injective x ∧ (∀ i, x i ∈ R' ∩ cls Q c) ∧ ∑ i, x i = z := by
  classical
  obtain ⟨B, hB⟩ := hS.short
  set Δ := degBound w K B with hΔ
  set κ := rate w Δ with hκ
  have hκ0 : 0 < κ := rate_pos w Δ
  have hlogt : Tendsto (fun z : ℕ => Real.log z) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ m, ∃ p ∈ P, eqBound w K + w + 4 + m < p := fun m => hP.exists_gt _
  have hcop : ∀ m p, 0 < m → p ∈ P → m < p → m.Coprime p := by
    intro m p hm hp hlt
    exact ((hPp p hp).coprime_iff_not_dvd.2 fun h => absurd (Nat.le_of_dvd hm h) (by omega)).symm
  have hadm : ∀ m p, Admissible P m → p ∈ P → Admissible P (m * p) := fun m p hm hp =>
    hm.mul (admissible_prime (hPp p hp) hp)
  obtain ⟨p0, hp0, hp0big⟩ := hbig Q
  have hcop0 : Q.Coprime p0 := hcop Q p0 hQ.1 hp0 (by omega)
  have hreps : ∀ (M : ℕ), Admissible P M → ∀ C : ℕ, ∀ᶠ z : ℕ in atTop, ∀ r' : Fin w → Fin M,
      z ≡ ∑ i, (r' i : ℕ) [MOD M] → ∃ F : Finset (Fin w → ℕ), (C : ℝ) * Real.log z ^ 2 ≤ F.card ∧
        (∀ x ∈ F, IsRep R M (fun i => (r' i : ℕ)) z x) ∧ DisjFam F := by
    intro M hM C
    exact eventually_all.2 fun r' => hS.many M hM (fun i => (r' i : ℕ)) C
  obtain ⟨z0, hz0⟩ := eventually_atTop.1 ((hreps (Q * p0) (hadm _ _ hQ hp0) 1).and
    (hlogt.eventually_ge_atTop (max (4 / κ) 1)))
  -- the tail of `∑ 1 / z²`
  have hsq : Summable fun z : ℕ => 1 / (z : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.2 one_lt_two
  obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add fun z : ℕ => 1 / (z : ℝ) ^ 2).eventually_lt_const
    one_pos).exists
  set L := max L0 (max (2 * z0) (2 * N)) with hL
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 ((hlogt.eventually_ge_atTop
    (max (2 * ((L + 1) * Δ : ℕ) : ℝ) 1)))
  set J := max J0 (L + 1) with hJ
  refine ⟨L, le_max_left _ _, J, lt_of_lt_of_le (Nat.lt_succ_self L) (le_max_right _ _),
    fun D Λ hd => ?_⟩
  set E : Finset ℕ → Prop := IsEdge R Q c D Λ with hE
  have hedgefin : ∀ v ∈ R, {e | E e ∧ v ∈ e}.Finite := by
    intro v hv
    by_contra h
    obtain ⟨S, hS', hSc⟩ := Set.Infinite.exists_subset_card_eq h (Δ + 1)
    have := edge_degree hS.sidon hB hd hv S fun e he => hS' he
    omega
  set edges : ℕ → Finset (Finset ℕ) := fun v =>
    if h : {e | E e ∧ v ∈ e}.Finite then h.toFinset else ∅ with hedges
  have hedges_eq : ∀ v ∈ R, ∀ e, e ∈ edges v ↔ E e ∧ v ∈ e := by
    intro v hv e
    simp only [hedges, dite_eq_left (hedgefin v hv), Set.Finite.mem_toFinset]
    rfl
  have hdeg : ∀ v ∈ R, (edges v).card ≤ Δ := fun v hv =>
    edge_degree hS.sidon hB hd hv _ fun e he => (hedges_eq v hv e).1 he
  have hsubR : ∀ e, E e → ∀ v ∈ e, v ∈ R := fun e he => IsEdge.subset he
  have hcard : ∀ e, E e → e.card ≤ w := fun e he => edge_card hw hS.sidon hd he
  have hLJ : L < J := lt_of_lt_of_le (Nat.lt_succ_self L) (le_max_right _ _)
  -- good representations of `z`, with no reduced edge
  have main : ∀ (m p : ℕ), Admissible P m → p ∈ P → eqBound w K + w + 4 + m < p →
      ∀ (r : Fin w → ℕ) (z : ℕ), z ≡ ∑ i, r i [MOD m] → (∀ q ∈ Λ, q.1 = w → z ≠ q.2) →
      ∀ (C : ℕ), (∀ r' : Fin w → Fin (m * p), z ≡ ∑ i, (r' i : ℕ) [MOD m * p] →
        ∃ F : Finset (Fin w → ℕ), (C : ℝ) * Real.log z ^ 2 ≤ F.card ∧
          (∀ x ∈ F, IsRep R (m * p) (fun i => (r' i : ℕ)) z x) ∧ DisjFam F) →
      max (2 * ((L + 1) * Δ : ℕ) : ℝ) 1 ≤ Real.log z ∨ z ≤ J →
      1 ≤ Real.log z → 1 ≤ C →
      ∃ F : Finset (Fin w → ℕ), ((C : ℝ) - 1 / 2) * Real.log z ^ 2 ≤ F.card ∧ DisjFam F ∧
        (∀ x ∈ F, Function.Injective x ∧ (∀ i, x i ∈ R) ∧ (∀ i, x i % m = r i % m) ∧
          ∑ i, x i = z) ∧ (∀ x ∈ F, ∀ e, E e → ¬ upper L e ⊆ univ.image x) := by
    intro m p hm hp hpbig r z hz hH C hC hJz hlog hC1
    obtain ⟨r', hr'm, hr'z, hr'⟩ := good_residues (Q := Q) (c := c) hw hd hm.1
      (hPp p hp) (hcop m p hm.1 hp (by omega)) (by omega) r hz hH
    obtain ⟨F0, hF0c, hF0, hF0d⟩ := hC r' hr'z
    set F := F0.filter fun x => ∀ e, E e → ¬ upper L e ⊆ univ.image x with hF
    have hnoedge : ∀ x ∈ F0, ∀ e, E e → ¬ e ⊆ univ.image x := fun x hx =>
      hr' x (hF0 x hx).1 (hF0 x hx).2.1 (hF0 x hx).2.2.1 (hF0 x hx).2.2.2
    refine ⟨F, ?_, hF0d.subset (filter_subset _ _), fun x hx => ?_,
      fun x hx => (mem_filter.1 hx).2⟩
    swap
    · have h := hF0 x (mem_filter.1 hx).1
      refine ⟨h.1, h.2.1, fun i => ?_, h.2.2.2⟩
      exact (Nat.ModEq.of_mul_right p (h.2.2.1 i)).trans (hr'm i)
    -- count the removed representations
    set bad := F0.filter fun x => ¬ ∀ e, E e → ¬ upper L e ⊆ univ.image x with hbad
    have hsplit : F.card + bad.card = F0.card := card_filter_add_card_filter_not _
    have hex : ∀ x ∈ bad, ∃ e, E e ∧ upper L e ⊆ univ.image x ∧
        (∃ v ∈ e, v ∈ R ∧ v ≤ L) ∧ (upper L e).Nonempty ∧ J < z := by
      intro x hx
      obtain ⟨hx0, h⟩ := mem_filter.1 hx
      push Not at h
      obtain ⟨e, he, hsub⟩ := h
      obtain ⟨v, hv, hvJ⟩ := edge_large hd he
      have hvu : v ∈ upper L e := mem_filter.2 ⟨hv, lt_trans hLJ hvJ⟩
      have hlow : ∃ v ∈ e, v ∈ R ∧ v ≤ L := by
        by_contra hcon
        refine hnoedge x hx0 e he fun u hu => hsub (mem_filter.2 ⟨hu, ?_⟩)
        by_contra hle
        exact hcon ⟨u, hu, hsubR e he u hu, by omega⟩
      obtain ⟨i, -, hi⟩ := mem_image.1 (hsub hvu)
      refine ⟨e, he, hsub, hlow, ⟨v, hvu⟩, lt_of_lt_of_le hvJ ?_⟩
      rw [← hi, ← (hF0 x hx0).2.2.2]
      exact single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hbadc : bad.card ≤ (L + 1) * Δ := by
      set EL := (range (L + 1)).biUnion fun v => if v ∈ R then edges v else ∅ with hEL
      have hELc : EL.card ≤ (L + 1) * Δ := by
        refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ Δ fun v _ => ?_).trans
          (by rw [card_range, smul_eq_mul]))
        by_cases h : v ∈ R
        · rw [ite_eq_left h]; exact hdeg v h
        · rw [ite_eq_right h]; simp
      refine le_trans ?_ hELc
      choose! g hgE hgs hgl hgn hgJ using hex
      refine card_le_card_of_injOn g (fun x hx => ?_) (fun x hx y hy h => ?_)
      · obtain ⟨v, hv, hvR, hvL⟩ := hgl x hx
        refine mem_biUnion.2 ⟨v, mem_range.2 (by omega), ?_⟩
        rw [ite_eq_left hvR]
        exact (hedges_eq v hvR _).2 ⟨hgE x hx, hv⟩
      · by_contra hne
        obtain ⟨u, hu⟩ := hgn x hx
        obtain ⟨i, -, hi⟩ := mem_image.1 (hgs x hx hu)
        rw [h] at hu
        obtain ⟨j, -, hj⟩ := mem_image.1 (hgs y hy hu)
        exact hF0d x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 hne i j (hi.trans hj.symm)
    have hlog2 : Real.log z ≤ Real.log z ^ 2 := le_self_pow₀ hlog two_ne_zero
    have hC1' : (1 : ℝ) ≤ C := by exact_mod_cast hC1
    have hfin : (F0.card : ℝ) = F.card + bad.card := by exact_mod_cast hsplit.symm
    rcases hJz with hJz | hJz
    · have h1 : (bad.card : ℝ) ≤ ((L + 1) * Δ : ℕ) := by exact_mod_cast hbadc
      have h2 := le_trans (le_max_left _ _) hJz
      linarith
    · have h1 : bad = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨-, -, -, -, -, h⟩ := hex x hx
        omega
      rw [h1, card_empty, Nat.cast_zero, add_zero] at hfin
      have h2 : (0 : ℝ) ≤ Real.log z ^ 2 := sq_nonneg _
      linarith
  have hJlog : ∀ z : ℕ, max (2 * ((L + 1) * Δ : ℕ) : ℝ) 1 ≤ Real.log z ∨ z ≤ J := by
    intro z
    rcases Nat.lt_or_ge J z with h | h
    · exact Or.inl (hJ0 z (le_trans (le_max_left _ _) h.le))
    · exact Or.inr h
  -- the failure probability at a single `z`
  have hfail : ∀ (z : ℕ) (F : Finset (Fin w → ℕ)), DisjFam F → (∀ x ∈ F, ∀ i, x i ∈ R) →
      (∀ x ∈ F, ∀ e, E e → ¬ upper L e ⊆ univ.image x) → 1 ≤ Real.log z →
      2 * Real.log z ≤ F.card * κ →
      fairμ {ω | ((F.filter fun x => ∀ i, x i ∈ thin R L E ω).card : ℝ) < F.card * κ} ≤
        ENNReal.ofReal (1 / (z : ℝ) ^ 2) := by
    intro z F hFd hFR hFfree hlog hbig2
    refine (survive_prob (Δ := Δ) edges (fun v hv e he hve => (hedges_eq v hv e).2 ⟨he, hve⟩)
      (fun v hv e he => (hedges_eq v hv e).1 he) hdeg hsubR hcard F hFd hFR hFfree).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hz0' : (0 : ℝ) < z := by
      rcases Nat.eq_zero_or_pos z with rfl | h
      · norm_num at hlog
      · exact_mod_cast h
    refine (Real.exp_le_exp.2 (neg_le_neg hbig2)).trans_eq ?_
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hz0', one_div, sq]
  -- coverage
  have hcov : ∀ z : ℕ, ∃ Bz : Set (ℕ → Bool),
      fairμ Bz ≤ ENNReal.ofReal (1 / (z : ℝ) ^ 2) ∧
      (L ≤ 2 * z → z ≡ w * c [MOD Q] → (∀ q ∈ Λ, q.1 = w → z ≠ q.2) → ∀ ω ∉ Bz,
        ∃ x : Fin w → ℕ, Function.Injective x ∧ (∀ i, x i ∈ thin R L E ω ∩ cls Q c) ∧
          ∑ i, x i = z) := by
    intro z
    by_cases hcond : L ≤ 2 * z ∧ z ≡ w * c [MOD Q] ∧ (∀ q ∈ Λ, q.1 = w → z ≠ q.2)
    swap
    · exact ⟨∅, by simp, fun h1 h2 h3 => (hcond ⟨h1, h2, h3⟩).elim⟩
    obtain ⟨hzL, hzQ, hzH⟩ := hcond
    have hzz : z0 ≤ z := by
      have : 2 * z0 ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    obtain ⟨hr, hlz⟩ := hz0 z hzz
    have hlog1 : 1 ≤ Real.log z := le_trans (le_max_right _ _) hlz
    have hzQ' : z ≡ ∑ _i : Fin w, c [MOD Q] := by
      rwa [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨F, hFc, hFd, hF, hFfree⟩ := main Q p0 hQ hp0 hp0big (fun _ => c) z hzQ' hzH 1 hr
      (hJlog z) hlog1 le_rfl
    have hFk : 2 * Real.log z ≤ F.card * κ := by
      have h1 : 4 / κ ≤ Real.log z := le_trans (le_max_left _ _) hlz
      rw [div_le_iff₀ hκ0] at h1
      have h2 : (1 / 2) * Real.log z ^ 2 ≤ F.card := by
        refine le_trans (le_of_eq ?_) hFc; push_cast; ring
      have h3 := mul_le_mul_of_nonneg_right h2 hκ0.le
      have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.log z by linarith)
      nlinarith
    refine ⟨_, hfail z F hFd (fun x hx => (hF x hx).2.1) hFfree hlog1 hFk, fun _ _ _ ω hω => ?_⟩
    rw [Set.mem_ofPred_eq, not_lt] at hω
    have hpos : (0 : ℝ) < ((F.filter fun x => ∀ i, x i ∈ thin R L E ω).card : ℝ) :=
      lt_of_lt_of_le (lt_of_lt_of_le (by linarith : (0 : ℝ) < 2 * Real.log z) hFk) hω
    obtain ⟨x, hx⟩ := card_pos.1 (by exact_mod_cast hpos)
    obtain ⟨hxF, hxt⟩ := mem_filter.1 hx
    have h := hF x hxF
    exact ⟨x, h.1, fun i => ⟨hxt i, h.2.2.1 i⟩, h.2.2.2⟩
  choose Bz hBz hBcov using hcov
  -- the union bound over the protected range
  have hunion : fairμ (⋃ k, Bz (k + N)) < 1 := by
    refine lt_of_le_of_lt ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => hBz (k + N))) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun k => 1 / (((k + N : ℕ)) : ℝ) ^ 2)
      (fun _ => by positivity) ((summable_nat_add_iff (f := fun z : ℕ => 1 / (z : ℝ) ^ 2) N).2 hsq)]
    exact ENNReal.ofReal_lt_one.2 hN
  -- the many disjoint representations survive almost surely
  have hmany : ∀ᵐ ω ∂fairμ, ∀ t : ℕ × (Fin w → ℕ) × ℕ, Admissible P t.1 →
      ∀ᶠ z : ℕ in atTop, z ≡ ∑ i, t.2.1 i [MOD t.1] → ∃ F : Finset (Fin w → ℕ),
        (t.2.2 : ℝ) * Real.log z ^ 2 ≤ F.card ∧
          (∀ x ∈ F, IsRep (thin R L E ω) t.1 t.2.1 z x) ∧ DisjFam F := by
    refine ae_all_iff.2 fun ⟨m, r, C⟩ => ?_
    by_cases hm : Admissible P m
    swap
    · exact ae_of_all _ fun _ h => (hm h).elim
    obtain ⟨p, hp, hpbig⟩ := hbig m
    set C' := ⌈((C : ℝ) + 2) / κ⌉₊ + 1 with hC'
    have hC'κ : (C : ℝ) + 2 ≤ ((C' : ℝ) - 1 / 2) * κ := by
      have h1 : ((C : ℝ) + 2) / κ ≤ (C' : ℝ) - 1 / 2 := by
        have := Nat.le_ceil (((C : ℝ) + 2) / κ)
        rw [hC']; push_cast; linarith
      rwa [div_le_iff₀ hκ0] at h1
    have hev : ∀ᶠ z : ℕ in atTop, ∃ Bz : Set (ℕ → Bool),
        fairμ Bz ≤ ENNReal.ofReal (1 / (z : ℝ) ^ 2) ∧
        ∀ ω ∉ Bz, z ≡ ∑ i, r i [MOD m] → ∃ F : Finset (Fin w → ℕ),
          (C : ℝ) * Real.log z ^ 2 ≤ F.card ∧
            (∀ x ∈ F, IsRep (thin R L E ω) m r z x) ∧ DisjFam F := by
      filter_upwards [hreps (m * p) (hadm _ _ hm hp) C', hlogt.eventually_ge_atTop 1,
        eventually_gt_atTop (Λ.sup Prod.snd)] with z hr hlog1 hsup
      by_cases hzm : z ≡ ∑ i, r i [MOD m]
      swap
      · exact ⟨∅, by simp, fun _ _ h => (hzm h).elim⟩
      have hzH : ∀ q ∈ Λ, q.1 = w → z ≠ q.2 := by
        intro q hq _
        have := le_sup (f := Prod.snd) hq
        omega
      obtain ⟨F, hFc, hFd, hF, hFfree⟩ := main m p hm hp hpbig r z hzm hzH C' hr
        (hJlog z) hlog1 (by omega)
      have hlog2 : Real.log z ≤ Real.log z ^ 2 := le_self_pow₀ hlog1 two_ne_zero
      have hbigF : ((C : ℝ) + 2) * Real.log z ^ 2 ≤ F.card * κ := by
        have h1 := mul_le_mul_of_nonneg_right hFc hκ0.le
        have h2 := mul_le_mul_of_nonneg_right hC'κ (sq_nonneg (Real.log z))
        nlinarith
      have hC0 : (0 : ℝ) ≤ (C : ℝ) * Real.log z ^ 2 := by positivity
      refine ⟨_, hfail z F hFd (fun x hx => (hF x hx).2.1) hFfree hlog1 (by linarith),
        fun ω hω _ => ?_⟩
      rw [Set.mem_ofPred_eq, not_lt] at hω
      refine ⟨F.filter fun x => ∀ i, x i ∈ thin R L E ω, ?_, fun x hx => ?_,
        hFd.subset (filter_subset _ _)⟩
      · have h1 : (0 : ℝ) ≤ Real.log z ^ 2 := sq_nonneg _
        linarith
      · obtain ⟨hxF, hxt⟩ := mem_filter.1 hx
        have h := hF x hxF
        exact ⟨h.1, hxt, h.2.2.1, h.2.2.2⟩
    obtain ⟨z1, hz1⟩ := eventually_atTop.1 hev
    have : ∀ z : ℕ, ∃ Bz : Set (ℕ → Bool), fairμ Bz ≤ ENNReal.ofReal (1 / (z : ℝ) ^ 2) ∧
        (z1 ≤ z → ∀ ω ∉ Bz, z ≡ ∑ i, r i [MOD m] → ∃ F : Finset (Fin w → ℕ),
          (C : ℝ) * Real.log z ^ 2 ≤ F.card ∧
            (∀ x ∈ F, IsRep (thin R L E ω) m r z x) ∧ DisjFam F) := by
      intro z
      by_cases h : z1 ≤ z
      · obtain ⟨Bz, h1, h2⟩ := hz1 z h
        exact ⟨Bz, h1, fun _ => h2⟩
      · exact ⟨∅, by simp, fun h' => (h h').elim⟩
    choose Bm hBm hBmc using this
    have h := ae_eventually_notMem_of_le (μ := fairμ) Bm _ hsq (Eventually.of_forall hBm)
    filter_upwards [h] with ω hω _
    filter_upwards [hω, eventually_ge_atTop z1] with z h1 h2
    exact hBmc z h2 ω h1
  -- a sample with both properties
  have hexω : ∃ ω, ω ∉ (⋃ k, Bz (k + N)) ∧ ∀ t : ℕ × (Fin w → ℕ) × ℕ, Admissible P t.1 →
      ∀ᶠ z : ℕ in atTop, z ≡ ∑ i, t.2.1 i [MOD t.1] → ∃ F : Finset (Fin w → ℕ),
        (t.2.2 : ℝ) * Real.log z ^ 2 ≤ F.card ∧
          (∀ x ∈ F, IsRep (thin R L E ω) t.1 t.2.1 z x) ∧ DisjFam F := by
    by_contra hcon
    push Not at hcon
    have h0 : fairμ (⋃ k, Bz (k + N))ᶜ = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hmany)
      intro ω hω h
      obtain ⟨t, ht, hf⟩ := hcon ω hω
      obtain ⟨z, ⟨h1, h2⟩, h3⟩ := (hf.and_eventually (h t ht)).exists
      obtain ⟨F, hF1, hF2, hF3⟩ := h3 h1
      exact h2 F hF1 hF2 hF3
    have h1 : (1 : ℝ≥0∞) ≤ fairμ (⋃ k, Bz (k + N)) + fairμ (⋃ k, Bz (k + N))ᶜ := by
      have := measure_union_le (μ := fairμ) (⋃ k, Bz (k + N)) (⋃ k, Bz (k + N))ᶜ
      rwa [Set.union_compl_self, measure_univ] at this
    rw [h0, add_zero] at h1
    exact absurd hunion (not_lt.2 h1)
  obtain ⟨ω, hω, hωmany⟩ := hexω
  have hR' : thin R L E ω ⊆ R := fun v hv => hv.1
  refine ⟨thin R L E ω, hR', fun v hv => ⟨hv.1, Or.inl hv.2⟩,
    ⟨fun x hx => hS.pos x (hR' hx), ?_, hS.sidon.mono hR', ?_, fun m hm r C => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hS.growth
    refine ⟨C, fun X => le_trans ?_ (hC X)⟩
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ hR')
      ((Set.finite_Iic X).inter_of_right _)
  · refine ⟨B, fun j hj hjw t => le_trans (Set.ncard_le_ncard (fun x hx => ?_)
      (finite_tuples_sum j t R)) (hB j hj hjw t)⟩
    exact ⟨fun i => hR' (hx.1 i), hx.2⟩
  · exact hωmany (m, r, C) hm
  · -- the Sidon property of `D ∪ R'`
    intro a ha b hb c' hc' d hd' hsum
    by_contra hcon
    rw [not_or] at hcon
    have hmem : ∀ u ∈ (↑D ∪ thin R L E ω : Set ℕ), u ∈ (↑D ∪ R : Set ℕ) := fun u hu =>
      hu.imp_right fun h => hR' h
    have hac : a ≠ c' := fun h => hcon.1 ⟨h, by omega⟩
    have had : a ≠ d := fun h => hcon.2 ⟨h, by omega⟩
    set e := ({a, b, c', d} : Finset ℕ).filter fun v => v ∈ R with he
    have hee : E e := by
      refine Or.inr ⟨a, b, c', d, ⟨hmem a ha, hmem b hb, hmem c' hc', hmem d hd'⟩, hsum, hac,
        had, fun v => ?_⟩
      rw [he, mem_filter, and_comm]
      simp only [mem_insert, mem_singleton]
    obtain ⟨v, hv, hvJ⟩ := edge_large hd hee
    refine thin_free (R := R) (ω := ω) hee ⟨v, hv, lt_trans hLJ hvJ⟩ fun u hu => ?_
    obtain ⟨hu1, huR⟩ := mem_filter.1 hu
    have : u ∈ (↑D ∪ thin R L E ω : Set ℕ) := by
      simp only [mem_insert, mem_singleton] at hu1
      rcases hu1 with rfl | rfl | rfl | rfl
      exacts [ha, hb, hc', hd']
    exact this.resolve_left fun h => Set.disjoint_left.1 hd.disj h huR
  · rintro q hq ⟨x, hx, hxs⟩
    have hee : E (univ.image x) :=
      Or.inl ⟨q, hq, x, fun i => ⟨hR' (hx i).1, (hx i).2⟩, hxs, rfl⟩
    obtain ⟨v, hv, hvJ⟩ := edge_large hd hee
    refine thin_free (R := R) (ω := ω) hee ⟨v, hv, lt_trans hLJ hvJ⟩ fun u hu => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hu
    exact (hx i).1
  · intro z hzL hzQ hzH
    have hNz : N ≤ z := by
      have : 2 * N ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    refine hBcov z hzL hzQ hzH ω fun h => hω (Set.mem_iUnion.2 ⟨z - N, ?_⟩)
    rwa [Nat.sub_add_cancel hNz]

end ErdosNathansonSimultaneousOrders
