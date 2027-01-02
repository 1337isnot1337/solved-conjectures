import Conjectures.AbelianPlanarDifferenceSets.Three

/-!
# Orders with a noncyclic numerical multiplier group

The order of the point group is the product of the order `v d` of a common fixed subgroup and at
least three pairwise coprime factors, each giving a smaller planar order. Either a subproduct lies
in a middle range, or two of the factors are large.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

theorem general_data {n : ℕ} (hn : n ∈ ordersNoncyclic) :
    ∃ (d : ℕ) (H : Finset ℕ), 3 ≤ #H ∧ v n = v d * ∏ h ∈ H, h ∧
      (∀ h ∈ H, ∀ h' ∈ H, h ≠ h' → h.Coprime h') ∧
      ∀ h ∈ H, 1 < h ∧ ∃ m, 1 ≤ m ∧ d ^ 2 ≤ m ∧ v m = v d * h ∧ m ^ 2 ≤ n ∧
        (2 ≤ m → m ∈ ordersNoncyclicThree ∨ Orient n m) := by
  obtain ⟨h2, G, i1, i2, D0, hD0, hcyc⟩ := hn
  obtain ⟨ℓ, hℓ, hR⟩ := exists_rank2_of_not_isCyclic hcyc
  obtain ⟨g, hD, hnI, hinv⟩ := exists_normal hD0 (by omega)
  obtain ⟨s, t, hP⟩ := hR.pair hinv
  set D := D0.image (fun x => x + g)
  have hodd : ¬ 2 ∣ Nat.card G := by rw [hD.card_group]; exact v_odd n
  obtain ⟨f, f1, f2, f3, f4⟩ := hP.lattice hodd hℓ hD.diff
  have hC : Closed D (Fix G s ⊓ Fix G t) := closed_and hD.diff hP.inv_s hP.inv_t
  obtain ⟨d, hd⟩ := exists_order hD.diff hC
  rw [hd] at f1 f2
  rw [hD.card_group] at f2
  have hinj : Set.InjOn f (univ.filter (fun i => f i ≠ 1) : Finset (Option (Fin ℓ))) := by
    intro i hi j _ hij
    by_contra hne
    have h1 := f3 i j hne
    rw [← hij, Nat.coprime_self] at h1
    exact (mem_filter.1 (mem_coe.1 hi)).2 h1
  have hf0 : ∀ i, f i ≠ 0 := by
    intro i h0
    have := f1 i
    rw [h0, mul_zero] at this
    exact Nat.card_pos.ne' this
  refine ⟨d, (univ.filter (fun i => f i ≠ 1)).image f, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]; exact f4
  · rw [prod_image hinj, prod_filter_ne_one]; exact f2
  · intro h hh h' hh' hne
    obtain ⟨i, -, rfl⟩ := mem_image.1 hh
    obtain ⟨j, -, rfl⟩ := mem_image.1 hh'
    exact f3 i j fun e => hne (by rw [e])
  · intro h hh
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hh
    have hi1 := (mem_filter.1 hi).2
    have hi0 := hf0 i
    have hgt : 1 < f i := by omega
    have hcl := hP.closed_sc hD.diff i
    obtain ⟨m, hm⟩ := exists_order hD.diff hcl
    have hvm : v m = v d * f i := hm.symm.trans (f1 i)
    have hdm : d < m := by
      rw [← v_strictMono.lt_iff_lt, hvm]
      exact lt_mul_of_one_lt_right (v_pos d) hgt
    have hmn : m < n := by
      obtain ⟨j, hj, hji⟩ : ∃ j ∈ univ.filter (fun i => f i ≠ 1), j ≠ i :=
        exists_mem_ne (by omega) i
      have hj1 := (mem_filter.1 hj).2
      have hj0 := hf0 j
      rw [← v_strictMono.lt_iff_lt, hvm, f2, ← mul_prod_erase univ f (mem_univ i)]
      apply Nat.mul_lt_mul_of_pos_left _ (v_pos d)
      apply lt_mul_of_one_lt_right (by omega)
      have h5 : f j ∣ ∏ x ∈ univ.erase i, f x :=
        dvd_prod_of_mem f (mem_erase.2 ⟨hji, mem_univ j⟩)
      have h6 : 0 < ∏ x ∈ univ.erase i, f x := prod_pos fun x _ => Nat.pos_of_ne_zero (hf0 x)
      have := Nat.le_of_dvd h6 h5
      omega
    refine ⟨hgt, m, by omega, sq_le_nested hD.diff hC hcl (Pair.le_sc i) hd hm hdm, hvm,
      sq_le_of_closed hD hcl (by omega) hm hmn.ne, fun hm2 => ?_⟩
    rcases rank2_or_orient hD hnI hcl hm2 hm with h7 | h7
    · exact Or.inl (mem_ordersNoncyclicThree.2 ⟨hm2, _, inferInstance, inferInstance, _,
        res_planar hD.diff hcl (by omega) hm, h7⟩)
    · exact Or.inr h7

/-- The possible factors over a common fixed subgroup of order `v d`. -/
def IsFactor (d h : ℕ) : Prop := 1 < h ∧ ∃ m, 1 ≤ m ∧ d ^ 2 ≤ m ∧ v m = v d * h

/-- The possible subproducts over a common fixed subgroup of order `v d`. -/
def IsSubproduct (d K : ℕ) : Prop :=
  ∃ I : Finset ℕ, (∀ h ∈ I, IsFactor d h) ∧ K = v d * ∏ h ∈ I, h

theorem three_v_sq (d : ℕ) : v d ^ 2 ≤ 3 * v (d ^ 2) := by
  have h : (3 * v (d ^ 2) : ℤ) - (v d : ℤ) ^ 2 = 2 * ((d : ℤ) - 1) ^ 2 * (d ^ 2 + d + 1) := by
    unfold v; push_cast; ring
  have h2 : (0 : ℤ) ≤ 2 * ((d : ℤ) - 1) ^ 2 * (d ^ 2 + d + 1) := by positivity
  have h3 : ((v d : ℕ) : ℤ) ^ 2 ≤ 3 * (v (d ^ 2) : ℕ) := by linarith
  exact_mod_cast h3

/-- The size conditions excluding degenerate coefficient equations. -/
theorem subproduct_large {d K : ℕ} {I : Finset ℕ} (hI : I.Nonempty) (hodd : ∀ h ∈ I, ¬ 2 ∣ h)
    (h : ∀ h ∈ I, IsFactor d h) (hK : K = v d * ∏ h ∈ I, h) :
    ((∃ m, 1 ≤ m ∧ K = v m) ∨ v d ^ 2 < K) ∧ v d ^ 2 ≤ 3 * K := by
  obtain ⟨a, ha⟩ := hI
  obtain ⟨ha1, m, hm1, hm2, hm3⟩ := h a ha
  have h1 := three_v_sq d
  have h2 := v_strictMono.monotone hm2
  rw [← mul_prod_erase I (fun x => x) ha, ← mul_assoc, ← hm3] at hK
  rcases (I.erase a).eq_empty_or_nonempty with he | ⟨b, hb⟩
  · rw [he, prod_empty, mul_one] at hK
    exact ⟨Or.inl ⟨m, hm1, hK⟩, by rw [hK]; omega⟩
  · have hb' := mem_of_mem_erase hb
    have hb1 := (h b hb').1
    have hb2 := hodd b hb'
    have h3 : 3 ≤ ∏ x ∈ I.erase a, x := by
      have h4 : b ∣ ∏ x ∈ I.erase a, x := dvd_prod_of_mem (fun x => x) hb
      have h5 : 0 < ∏ x ∈ I.erase a, x := prod_pos fun x hx => by
        have := (h x (mem_of_mem_erase hx)).1
        omega
      have := Nat.le_of_dvd h5 h4
      omega
    have h6 : v m * 3 ≤ K := by rw [hK]; exact Nat.mul_le_mul_left _ h3
    have hdm : v d < v m := by rw [hm3]; exact lt_mul_of_one_lt_right (v_pos d) ha1
    refine ⟨Or.inr ?_, by omega⟩
    rcases eq_or_ne d 1 with rfl | hd
    · have : v 1 = 3 := rfl
      rw [this] at hdm ⊢; omega
    · have h7 : v d ^ 2 ≠ 3 * v (d ^ 2) := by
        intro h8
        have h : (3 * v (d ^ 2) : ℤ) - (v d : ℤ) ^ 2 =
            2 * ((d : ℤ) - 1) ^ 2 * (d ^ 2 + d + 1) := by unfold v; push_cast; ring
        have h9 : ((v d : ℕ) : ℤ) ^ 2 = 3 * (v (d ^ 2) : ℕ) := by exact_mod_cast h8
        have h10 : (d : ℤ) - 1 ≠ 0 := by
          intro h11; apply hd; have : (d : ℤ) = 1 := by linarith
          exact_mod_cast this
        have h12 : 0 < 2 * ((d : ℤ) - 1) ^ 2 * (d ^ 2 + d + 1) := by positivity
        linarith
      omega

/-- Small factors reach any target range through a subproduct. -/
theorem exists_subproduct {A B c : ℝ} (hA : 0 ≤ A) (hc : c < A) (J : Finset ℕ)
    (hJ : ∀ h ∈ J, (h : ℝ) ≤ B) (h : A ≤ c * ∏ h ∈ J, (h : ℝ)) :
    ∃ I ⊆ J, A ≤ c * ∏ h ∈ I, (h : ℝ) ∧ c * ∏ h ∈ I, (h : ℝ) ≤ A * B := by
  induction J using Finset.induction_on with
  | empty => rw [prod_empty, mul_one] at h; exact absurd h (not_le.2 hc)
  | insert a J ha ih =>
    by_cases h1 : A ≤ c * ∏ h ∈ J, (h : ℝ)
    · obtain ⟨I, hI, h2⟩ := ih (fun h hh => hJ h (mem_insert_of_mem hh)) h1
      exact ⟨I, hI.trans (subset_insert _ _), h2⟩
    · refine ⟨_, Subset.rfl, h, ?_⟩
      rw [prod_insert ha, mul_left_comm, mul_comm]
      exact mul_le_mul (not_le.1 h1).le (hJ a (mem_insert_self _ _)) (by positivity) hA

/-- The two large factors. -/
structure TwoLarge (n : ℕ) (Y : ℝ) (d K h₁ h₂ m₁ m₂ : ℕ) : Prop where
  sub : IsSubproduct d K
  lt : (K : ℝ) < 4 * Y ^ 4
  eq : v n = K * (h₁ * h₂)
  e₁ : v m₁ = v d * h₁
  e₂ : v m₂ = v d * h₂
  co : h₁.Coprime h₂
  l₁ : Y ^ 3 < h₁
  l₂ : Y ^ 2 < h₂
  u₁ : (m₁ : ℝ) < Y ^ 2
  u₂ : (m₂ : ℝ) < Y ^ 2
  o₁ : m₁ ∈ ordersNoncyclicThree ∨ Orient n m₁
  o₂ : m₂ ∈ ordersNoncyclicThree ∨ Orient n m₂
  nd : (∃ m, 1 ≤ m ∧ K = v m) ∨ v d ^ 2 < K
  le : v d ^ 2 ≤ 3 * K

theorem exists_two_max {H : Finset ℕ} (hH : 2 ≤ #H) :
    ∃ a ∈ H, ∃ b ∈ H.erase a, b ≤ a ∧ ∀ h ∈ H.erase a, h ≤ b := by
  have hne : H.Nonempty := card_pos.1 (by omega)
  have hne' : (H.erase (H.max' hne)).Nonempty := by
    apply card_pos.1
    rw [card_erase_of_mem (max'_mem _ _)]; omega
  exact ⟨_, max'_mem _ hne, _, max'_mem _ hne', le_max' _ _ (mem_of_mem_erase (max'_mem _ hne')),
    fun h hh => le_max' _ _ hh⟩

theorem split {n X : ℕ} {Y : ℝ} (hY5 : Y ^ 5 = X) (hY : 10 ≤ Y) (hX : X ≤ n) (hX2 : n < 2 * X)
    (hn : n ∈ ordersNoncyclic) :
    (∃ d K, IsSubproduct d K ∧ Y ^ 4 ≤ K ∧ (K : ℝ) ≤ 10 * Y ^ 6 ∧ K ∣ v n) ∨
      ∃ d K h₁ h₂ m₁ m₂, TwoLarge n Y d K h₁ h₂ m₁ m₂ := by
  by_cases hmid : ∃ d K, IsSubproduct d K ∧ Y ^ 4 ≤ K ∧ (K : ℝ) ≤ 10 * Y ^ 6 ∧ K ∣ v n
  · exact Or.inl hmid
  right
  push Not at hmid
  obtain ⟨d, H, hH3, hvn, hco, hH⟩ := general_data hn
  have hfac : ∀ h ∈ H, IsFactor d h := fun h hh => by
    obtain ⟨h1, m, h2, h3, h4, -⟩ := hH h hh
    exact ⟨h1, m, h2, h3, h4⟩
  have hY0 : 0 < Y := by linarith
  have hno : ∀ I ⊆ H, Y ^ 4 ≤ ((v d * ∏ h ∈ I, h : ℕ) : ℝ) →
      10 * Y ^ 6 < ((v d * ∏ h ∈ I, h : ℕ) : ℝ) := by
    intro I hI h1
    by_contra h2
    refine hmid d _ ⟨I, fun h hh => hfac h (hI hh), rfl⟩ h1 (not_lt.1 h2) ?_
    rw [hvn]
    exact Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ _ hI)
  have hvX : X ^ 2 ≤ v n ∧ v n ≤ 4 * X ^ 2 := by
    unfold v
    have h1 : X ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hX 2
    have h2 : (n + 1) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left hX2 2
    constructor
    · omega
    · nlinarith
  have hX10 : ((X ^ 2 : ℕ) : ℝ) = Y ^ 10 := by push_cast; rw [← hY5]; ring
  have hvnl : Y ^ 10 ≤ (v n : ℝ) := by rw [← hX10]; exact_mod_cast hvX.1
  have hvnu : (v n : ℝ) ≤ 4 * Y ^ 10 := by rw [← hX10]; exact_mod_cast hvX.2
  have hsm : ∀ h ∈ H, ((v d * h : ℕ) : ℝ) < Y ^ 4 := by
    intro h hh
    obtain ⟨-, m, h2, h3, h4, h5, -⟩ := hH h hh
    by_contra hcon
    have h6 := hno {h} (singleton_subset_iff.2 hh) (by rw [prod_singleton]; exact not_lt.1 hcon)
    rw [prod_singleton, ← h4] at h6
    have h7 : v m ≤ 6 * X := by unfold v; nlinarith
    have h8 : (v m : ℝ) ≤ 6 * Y ^ 5 := by rw [hY5]; exact_mod_cast h7
    have h9 : Y ^ 5 * 1 ≤ Y ^ 5 * Y := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  obtain ⟨a, ha, b, hb, hba, hmax⟩ := exists_two_max (by omega : 2 ≤ #H)
  have hbH := mem_of_mem_erase hb
  have hb1 := (hH b hbH).1
  have ha1 := (hH a ha).1
  have hab : a.Coprime b := hco a ha b hbH (ne_of_mem_erase hb).symm
  have hv1 : (1 : ℝ) ≤ v d := by exact_mod_cast v_pos d
  have hleall : ∀ h ∈ H, (h : ℝ) < Y ^ 4 := by
    intro h hh
    refine lt_of_le_of_lt ?_ (hsm h hh)
    exact_mod_cast Nat.le_mul_of_pos_left h (v_pos d)
  have hY2 : 0 < Y ^ 2 := by positivity
  set K := v d * ∏ h ∈ (H.erase a).erase b, h with hK
  have hvK : v n = K * (a * b) := by
    rw [hvn, ← mul_prod_erase H (fun x => x) ha, ← mul_prod_erase (H.erase a) (fun x => x) hb, hK]
    ring
  have hvK' : (v n : ℝ) = K * (a * b) := by exact_mod_cast hvK
  have hsubK : (H.erase a).erase b ⊆ H := (erase_subset _ _).trans (erase_subset _ _)
  have hbig : Y ^ 6 < (a : ℝ) * b := by
    by_contra hcon
    push Not at hcon
    by_cases h1 : (a : ℝ) * b < Y ^ 4
    · have hbY : (b : ℝ) ≤ Y ^ 2 := by
        by_contra h2
        push Not at h2
        have h3 : (b : ℝ) ≤ a := by exact_mod_cast hba
        have : Y ^ 2 * Y ^ 2 ≤ (a : ℝ) * b :=
          mul_le_mul (h2.le.trans h3) h2.le hY2.le (by positivity)
        nlinarith
      obtain ⟨I, hI, h2, h3⟩ := exists_subproduct (A := Y ^ 4) (B := Y ^ 2)
        (c := ((v d * a : ℕ) : ℝ)) (by positivity) (hsm a ha) (H.erase a)
        (fun h hh => (Nat.cast_le.2 (hmax h hh)).trans hbY) (by
          have h4 : ((v d * a : ℕ) : ℝ) * ∏ h ∈ H.erase a, (h : ℝ) = v n := by
            rw [hvn, ← mul_prod_erase H (fun x => x) ha]; push_cast; ring
          rw [h4]
          refine le_trans ?_ hvnl
          exact pow_le_pow_right₀ (by linarith) (by norm_num))
      have haI : a ∉ I := fun h => (notMem_erase a H) (hI h)
      have h4 : ((v d * a : ℕ) : ℝ) * ∏ h ∈ I, (h : ℝ) =
          ((v d * ∏ h ∈ insert a I, h : ℕ) : ℝ) := by
        rw [prod_insert haI]; push_cast; ring
      rw [h4] at h2 h3
      have h5 := hno (insert a I) (insert_subset ha (hI.trans (erase_subset _ _))) h2
      have : 0 < Y ^ 6 := by positivity
      nlinarith
    · push Not at h1
      have h2 : Y ^ 4 ≤ (K : ℝ) := by
        by_contra h3
        push Not at h3
        have h4 : (v n : ℝ) < Y ^ 4 * Y ^ 6 := by
          rw [hvK']
          calc (K : ℝ) * (a * b) ≤ K * Y ^ 6 := mul_le_mul_of_nonneg_left hcon (by positivity)
            _ < Y ^ 4 * Y ^ 6 := mul_lt_mul_of_pos_right h3 (by positivity)
        nlinarith
      have h3 := hno _ hsubK h2
      rw [← hK] at h3
      have h4 : 10 * Y ^ 6 * Y ^ 4 ≤ (v n : ℝ) := by
        rw [hvK']; exact mul_le_mul h3.le h1 (by positivity) (by positivity)
      have : 0 < Y ^ 10 := by positivity
      nlinarith
  have hKlt : (K : ℝ) < 4 * Y ^ 4 := by
    by_contra h1
    push Not at h1
    have h2 : 4 * Y ^ 4 * Y ^ 6 < (v n : ℝ) := by
      rw [hvK']
      calc 4 * Y ^ 4 * Y ^ 6 < 4 * Y ^ 4 * (a * b) := mul_lt_mul_of_pos_left hbig (by positivity)
        _ ≤ K * (a * b) := mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  have hb2 : Y ^ 2 < (b : ℝ) := by
    by_contra h1
    push Not at h1
    have : (a : ℝ) * b ≤ Y ^ 4 * Y ^ 2 :=
      mul_le_mul (hleall a ha).le h1 (by positivity) (by positivity)
    nlinarith
  have ha2 : Y ^ 3 < (a : ℝ) := by
    by_contra h1
    push Not at h1
    have h3 : (b : ℝ) ≤ a := by exact_mod_cast hba
    have : (a : ℝ) * b ≤ Y ^ 3 * Y ^ 3 :=
      mul_le_mul h1 (h3.trans h1) (by positivity) (by positivity)
    nlinarith
  obtain ⟨-, m₁, a1, a2, a3, a4, a5⟩ := hH a ha
  obtain ⟨-, m₂, b1, b2, b3, b4, b5⟩ := hH b hbH
  have hmu : ∀ m h : ℕ, h ∈ H → v m = v d * h → (m : ℝ) < Y ^ 2 := by
    intro m h hh hm
    have h1 := hsm h hh
    rw [← hm] at h1
    have h2 : (m : ℝ) ^ 2 ≤ v m := by unfold v; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    apply lt_of_pow_lt_pow_left₀ 2 hY2.le
    nlinarith
  have hm2 : ∀ m h : ℕ, 1 ≤ m → v m = v d * h → Y ^ 2 < (h : ℝ) → 2 ≤ m := by
    intro m h h1 hm h2
    by_contra h3
    have h4 : m = 1 := by omega
    rw [h4] at hm
    have h5 : h ≤ 3 := by
      have : h ≤ v d * h := Nat.le_mul_of_pos_left h (v_pos d)
      have e : v 1 = 3 := rfl
      omega
    have h6 : (h : ℝ) ≤ 3 := by exact_mod_cast h5
    nlinarith
  have hnd := subproduct_large (d := d) (K := K) (I := (H.erase a).erase b) (by
      apply card_pos.1
      rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega) (fun h hh h2 => by
      apply v_odd n
      rw [hvn]
      exact (h2.trans (dvd_prod_of_mem (fun x => x) (hsubK hh))).mul_left _)
    (fun h hh => hfac h (hsubK hh)) hK
  have hY23 : Y ^ 2 < (a : ℝ) := hb2.trans_le (by exact_mod_cast hba)
  exact ⟨d, K, a, b, m₁, m₂, ⟨_, fun h hh => hfac h (hsubK hh), hK⟩, hKlt, hvK, a3, b3, hab, ha2,
    hb2, hmu m₁ a ha a3, hmu m₂ b hbH b3, a5 (hm2 _ _ a1 a3 hY23), b5 (hm2 _ _ b1 b3 hb2), hnd.1,
    hnd.2⟩

end AbelianPlanarDifferenceSets
