import Definitions.Def_Prove2MeAffineOrbitRecognition

open Prove2MeAffineOrbitRecognition

private lemma add_self_K {K : Type*} [Field K] [CharP K 2] (x : K) : x + x = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  linear_combination x * h2

private lemma add_self_prod {K : Type*} [Field K] [CharP K 2] (p : K × K) : p + p = 0 := by
  ext <;> exact add_self_K _

private lemma prod_add_cancel {K : Type*} [Field K] [CharP K 2] (p q : K × K) :
    p + q + q = p := by
  rw [add_assoc, add_self_prod, add_zero]

private lemma eq_of_add_eq_zero_K {K : Type*} [Field K] [CharP K 2] {x y : K}
    (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa [add_assoc, add_self_K] using this

private lemma affineBinary_noQuad {K : Type*} [Field K] [CharP K 2]
    {e : (K × K) ≃ (K × K)} (he : affineBinary e) {S : Set (K × K)} (h4 : noQuad S) :
    noQuad (e '' S) := by
  intro x' hx' y' hy' z' hz' w' hw' hsum
  rcases hx' with ⟨x, hx, rfl⟩
  rcases hy' with ⟨y, hy, rfl⟩
  rcases hz' with ⟨z, hz, rfl⟩
  rcases hw' with ⟨w, hw, rfl⟩
  have hlin : ∀ u v : K × K, e (u + v) = e u + e v + e 0 := fun u v => by
    have := congrArg (· + e 0) (he u v)
    simpa [prod_add_cancel] using this
  have hxyzw : e (x + y + z + w) = e 0 := by
    rw [show x + y + z + w = (x + y) + (z + w) by abel]
    rw [hlin (x + y) (z + w), hlin x y, hlin z w]
    have h1 : (e x + e y + e 0) + (e z + e w + e 0) + e 0 =
        (e x + e y + e z + e w) + (e 0 + e 0) + e 0 := by abel
    rw [h1, hsum, add_self_prod, zero_add, zero_add]
  have h0 : x + y + z + w = 0 := e.injective hxyzw
  rcases h4 x hx y hy z hz w hw h0 with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma exists_nat_generator {K : Type*} [Field K] [Fintype K] :
    ∃ a : K, a ≠ 0 ∧ ∀ b : K, b ≠ 0 → ∃ i : ℕ, a ^ i = b := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨(u : K), u.ne_zero, fun b hb => ?_⟩
  let x : Kˣ := Units.mk0 b hb
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hu x)
  let N : ℕ := Fintype.card Kˣ
  have hN : 0 < N := Fintype.card_pos
  have huN : u ^ N = 1 := pow_card_eq_one
  let r : ℕ := (m % (N : ℤ)).toNat
  have hr_nonneg : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (by positivity)
  have hr_cast : (r : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hm_eq : m = (N : ℤ) * (m / (N : ℤ)) + (r : ℤ) := by
    rw [hr_cast]
    exact (Int.mul_ediv_add_emod m (N : ℤ)).symm
  have hpow : u ^ r = x := by
    rw [← hm, hm_eq, zpow_add, zpow_mul, zpow_natCast, huN, one_zpow, one_mul, zpow_natCast]
  refine ⟨r, ?_⟩
  have hcast := congrArg (fun g : Kˣ => (g : K)) hpow
  simpa [x] using hcast

theorem solution {K : Type*} [Field K] [Fintype K]
    [CharP K 2] (n : ℕ) (hn : Odd n) (h5 : 5 ≤ n) (hq : Fintype.card K = 2 ^ n)
    (S : Set (K × K)) (hs : S.ncard = 2 ^ n) (h4 : noQuad S) :
    (∃ (e : (K × K) ≃ (K × K)) (a : K), affineBinary e ∧ a ≠ 0 ∧
      (∀ b : K, b ≠ 0 → ∃ i : ℕ, a ^ i = b) ∧
      ∀ p ∈ e '' S, (a * p.1, a⁻¹ * p.2) ∈ e '' S) ↔
    ∃ e : (K × K) ≃ (K × K), affineBinary e ∧
      e '' S = Set.range (fun x : K => (x, x⁻¹)) := by
  classical
  constructor
  · rintro ⟨e, a, he, ha, hgen, hstab⟩
    set T : Set (K × K) := e '' S
    have hT_card : T.ncard = 2 ^ n := by
      simpa [T] using (Set.ncard_image_of_injective S e.injective).trans hs
    have hT_quad : noQuad T := affineBinary_noQuad he h4
    have hpow : ∀ i : ℕ, ∀ p ∈ T, (a ^ i * p.1, (a⁻¹) ^ i * p.2) ∈ T := by
      intro i
      induction i with
      | zero =>
        intro p hp
        simpa using hp
      | succ i ih =>
        intro p hp
        have h := hstab _ (ih p hp)
        simpa [pow_succ', mul_assoc] using h
    have hmul : ∀ b : K, b ≠ 0 → ∀ p ∈ T, (b * p.1, b⁻¹ * p.2) ∈ T := by
      intro b hb p hp
      obtain ⟨i, rfl⟩ := hgen b hb
      have h := hpow i p hp
      rwa [inv_pow] at h
    let orb : K × K → Set (K × K) := fun p =>
      (fun b : K => (b * p.1, b⁻¹ * p.2)) '' {b : K | b ≠ 0}
    have horb_sub : ∀ p ∈ T, orb p ⊆ T := by
      rintro p hp _ ⟨b, hb, rfl⟩
      exact hmul b hb p hp
    have hmem_orb : ∀ p : K × K, p ∈ orb p := fun p =>
      ⟨1, one_ne_zero, by simp⟩
    have hnonzero_card : ({b : K | b ≠ 0} : Set K).ncard = 2 ^ n - 1 := by
      have hset : ({b : K | b ≠ 0} : Set K) = Set.univ \ {0} := by
        ext x; simp
      rw [hset, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Nat.card_eq_fintype_card,
        hq, Set.ncard_singleton]
    have horb_card : ∀ p : K × K, p ≠ (0, 0) → (orb p).ncard = 2 ^ n - 1 := by
      intro p hp
      have hinj : Set.InjOn (fun b : K => (b * p.1, b⁻¹ * p.2)) {b : K | b ≠ 0} := by
        intro b₁ _ b₂ _ heq
        have h1 : b₁ * p.1 = b₂ * p.1 := congrArg Prod.fst heq
        have h2 : b₁⁻¹ * p.2 = b₂⁻¹ * p.2 := congrArg Prod.snd heq
        by_cases hp1 : p.1 = 0
        · have hp2 : p.2 ≠ 0 := by
            intro h0
            exact hp (Prod.ext hp1 h0)
          exact inv_injective (mul_right_cancel₀ hp2 h2)
        · exact mul_right_cancel₀ hp1 h1
      rw [hinj.ncard_image, hnonzero_card]
    have hzero_not_orb : ∀ p : K × K, p ≠ (0, 0) → (0, 0) ∉ orb p := by
      intro p hp ⟨b, hb, hbeq⟩
      have h1 : b * p.1 = 0 := congrArg Prod.fst hbeq
      have h2 : b⁻¹ * p.2 = 0 := congrArg Prod.snd hbeq
      have hp1 : p.1 = 0 := (mul_eq_zero.mp h1).resolve_left hb
      have hp2 : p.2 = 0 := (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hb)
      exact hp (Prod.ext hp1 hp2)
    have h2n_ge : 32 ≤ 2 ^ n := by
      calc
        32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h5
    -- T contains at least one nonzero point
    have hex_nz : ∃ p₀ ∈ T, p₀ ≠ (0, 0) := by
      by_contra hno
      push Not at hno
      have hsub : T ⊆ {(0, 0)} := fun p hp => Set.mem_singleton_iff.mpr (hno p hp)
      have hle : T.ncard ≤ ({(0, 0)} : Set (K × K)).ncard := Set.ncard_le_ncard hsub
      rw [hT_card, Set.ncard_singleton] at hle
      omega
    obtain ⟨p₀, hp₀T, hp₀nz⟩ := hex_nz
    -- Any point in T \ orb p₀ must be (0, 0)
    have hdiff_sub : T \ orb p₀ ⊆ {(0, 0)} := by
      intro q ⟨hqT, hqnot⟩
      rw [Set.mem_singleton_iff]
      by_contra hqnz
      have hdisj : Disjoint (orb p₀) (orb q) := by
        rw [Set.disjoint_left]
        rintro r ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, hbeq⟩
        apply hqnot
        refine ⟨b₂⁻¹ * b₁, mul_ne_zero (inv_ne_zero hb₂) hb₁, ?_⟩
        have h1 : b₂ * q.1 = b₁ * p₀.1 := congrArg Prod.fst hbeq
        have h2 : b₂⁻¹ * q.2 = b₁⁻¹ * p₀.2 := congrArg Prod.snd hbeq
        ext
        · calc
            b₂⁻¹ * b₁ * p₀.1 = b₂⁻¹ * (b₁ * p₀.1) := by ring
            _ = b₂⁻¹ * (b₂ * q.1) := by rw [← h1]
            _ = (b₂⁻¹ * b₂) * q.1 := by ring
            _ = q.1 := by rw [inv_mul_cancel₀ hb₂, one_mul]
        · calc
            (b₂⁻¹ * b₁)⁻¹ * p₀.2 = b₂ * (b₁⁻¹ * p₀.2) := by rw [mul_inv, inv_inv]; ring
            _ = b₂ * (b₂⁻¹ * q.2) := by rw [← h2]
            _ = (b₂ * b₂⁻¹) * q.2 := by ring
            _ = q.2 := by rw [mul_inv_cancel₀ hb₂, one_mul]
      have hunion_sub : orb p₀ ∪ orb q ⊆ T := Set.union_subset (horb_sub p₀ hp₀T) (horb_sub q hqT)
      have hunion_le : (orb p₀ ∪ orb q).ncard ≤ T.ncard := Set.ncard_le_ncard hunion_sub
      rw [Set.ncard_union_eq hdisj, horb_card p₀ hp₀nz, horb_card q hqnz, hT_card] at hunion_le
      omega
    have hdiff_card : (T \ orb p₀).ncard = 1 := by
      rw [Set.ncard_sdiff (horb_sub p₀ hp₀T), hT_card, horb_card p₀ hp₀nz]
      omega
    have hzero_mem : (0, 0) ∈ T := by
      have hne : (T \ orb p₀).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨q, hq⟩ := hne
      have hq0 : q = (0, 0) := Set.mem_singleton_iff.mp (hdiff_sub hq)
      exact hq0 ▸ hq.1
    have hT_eq : T = {(0, 0)} ∪ orb p₀ := by
      ext p
      constructor
      · intro hp
        by_cases hpo : p ∈ orb p₀
        · exact Or.inr hpo
        · exact Or.inl (hdiff_sub ⟨hp, hpo⟩)
      · rintro (rfl | hpo)
        · exact hzero_mem
        · exact horb_sub p₀ hp₀T hpo
    -- There exists v ∈ K with v ≠ 0 and v ≠ 1
    have hex_v : ∃ v : K, v ≠ 0 ∧ v ≠ 1 := by
      have hcard_lt : ({0, 1} : Finset K).card < Fintype.card K := by
        have hle : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
        omega
      have hne : (Finset.univ \ ({0, 1} : Finset K)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Finset.univ ⊆ ({0, 1} : Finset K) := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hge : Fintype.card K ≤ ({0, 1} : Finset K).card := Finset.card_le_card hsub
        omega
      obtain ⟨v, hv⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv
      push Not at hv
      exact ⟨v, hv.2.1, hv.2.2⟩
    obtain ⟨v, hv0, hv1⟩ := hex_v
    have hv10 : (1 : K) + v ≠ 0 := fun h => hv1 (eq_of_add_eq_zero_K h).symm
    -- Neither coordinate of p₀ can vanish
    have hp₀1 : p₀.1 ≠ 0 := by
      intro h1
      have h2 : p₀.2 ≠ 0 := fun h2 => hp₀nz (Prod.ext h1 h2)
      have hall : ∀ y : K, (0, y) ∈ T := by
        intro y
        by_cases hy : y = 0
        · simpa [hy] using hzero_mem
        · apply horb_sub p₀ hp₀T
          refine ⟨p₀.2 * y⁻¹, mul_ne_zero h2 (inv_ne_zero hy), ?_⟩
          ext
          · simp [h1]
          · simp [inv_inv]
            calc
              y * p₀.2⁻¹ * p₀.2 = y * (p₀.2⁻¹ * p₀.2) := by ring
              _ = y := by rw [inv_mul_cancel₀ h2, mul_one]
      have hsum : ((0 : K), (0 : K)) + (0, 1) + (0, v) + (0, 1 + v) = 0 := by
        ext
        · simp
        · change 0 + 1 + v + (1 + v) = 0
          rw [show (0 : K) + 1 + v + (1 + v) = (1 + 1) + (v + v) by ring, add_self_K, add_self_K,
            add_zero]
      rcases hT_quad (0, 0) (hall 0) (0, 1) (hall 1) (0, v) (hall v) (0, 1 + v) (hall (1 + v))
        hsum with h | h | h
      · exact one_ne_zero (congrArg Prod.snd h).symm
      · exact hv0 (congrArg Prod.snd h).symm
      · exact hv10 (congrArg Prod.snd h).symm
    have hp₀2 : p₀.2 ≠ 0 := by
      intro h2
      have hall : ∀ x : K, (x, 0) ∈ T := by
        intro x
        by_cases hx : x = 0
        · simpa [hx] using hzero_mem
        · apply horb_sub p₀ hp₀T
          refine ⟨x * p₀.1⁻¹, mul_ne_zero hx (inv_ne_zero hp₀1), ?_⟩
          ext
          · calc
              x * p₀.1⁻¹ * p₀.1 = x * (p₀.1⁻¹ * p₀.1) := by ring
              _ = x := by rw [inv_mul_cancel₀ hp₀1, mul_one]
          · simp [h2]
      have hsum : ((0 : K), (0 : K)) + (1, 0) + (v, 0) + (1 + v, 0) = 0 := by
        ext
        · change 0 + 1 + v + (1 + v) = 0
          rw [show (0 : K) + 1 + v + (1 + v) = (1 + 1) + (v + v) by ring, add_self_K, add_self_K,
            add_zero]
        · simp
      rcases hT_quad (0, 0) (hall 0) (1, 0) (hall 1) (v, 0) (hall v) (1 + v, 0) (hall (1 + v))
        hsum with h | h | h
      · exact one_ne_zero (congrArg Prod.fst h).symm
      · exact hv0 (congrArg Prod.fst h).symm
      · exact hv10 (congrArg Prod.fst h).symm
    -- Scale the second coordinate by d⁻¹ where d = p₀.1 * p₀.2
    let d : K := p₀.1 * p₀.2
    have hd : d ≠ 0 := mul_ne_zero hp₀1 hp₀2
    let s : (K × K) ≃ (K × K) :=
      { toFun := fun p => (p.1, d⁻¹ * p.2)
        invFun := fun p => (p.1, d * p.2)
        left_inv := fun p => by ext <;> simp [← mul_assoc, mul_inv_cancel₀ hd]
        right_inv := fun p => by ext <;> simp [← mul_assoc, inv_mul_cancel₀ hd] }
    have hs_add : ∀ p q : K × K, s (p + q) = s p + s q := fun p q => by
      ext
      · rfl
      · change d⁻¹ * (p.2 + q.2) = d⁻¹ * p.2 + d⁻¹ * q.2
        ring
    refine ⟨e.trans s, ?_, ?_⟩
    · intro x y
      change s (e (x + y)) + s (e 0) = s (e x) + s (e y)
      rw [← hs_add, he x y, hs_add]
    · have himg : (e.trans s) '' S = s '' T := by
        change (s ∘ e) '' S = s '' (e '' S)
        exact Set.image_comp s e S
      rw [himg, hT_eq]
      ext ⟨x, y⟩
      constructor
      · rintro ⟨p, rfl | ⟨b, hb, rfl⟩, hsp⟩
        · refine ⟨0, ?_⟩
          have : (0, 0) = (x, y) := by simpa [s] using hsp
          simpa using this
        · refine ⟨b * p₀.1, ?_⟩
          have hx : b * p₀.1 = x := congrArg Prod.fst hsp
          have hy : d⁻¹ * (b⁻¹ * p₀.2) = y := congrArg Prod.snd hsp
          ext
          · exact hx
          · rw [← hy]
            dsimp only [d]
            field_simp [hb, hp₀1, hp₀2]
      · rintro ⟨x₀, hxy⟩
        have hx : x₀ = x := congrArg Prod.fst hxy
        have hy : x₀⁻¹ = y := congrArg Prod.snd hxy
        subst hx; subst hy
        by_cases hx0 : x₀ = 0
        · refine ⟨(0, 0), Or.inl rfl, ?_⟩
          simp [s, hx0]
        · refine ⟨(x₀ * p₀.1⁻¹ * p₀.1, (x₀ * p₀.1⁻¹)⁻¹ * p₀.2),
            Or.inr ⟨x₀ * p₀.1⁻¹, mul_ne_zero hx0 (inv_ne_zero hp₀1), rfl⟩, ?_⟩
          ext
          · change x₀ * p₀.1⁻¹ * p₀.1 = x₀
            field_simp [hp₀1]
          · change d⁻¹ * ((x₀ * p₀.1⁻¹)⁻¹ * p₀.2) = x₀⁻¹
            dsimp only [d]
            field_simp [hx0, hp₀1, hp₀2]
  · rintro ⟨e, he, himg⟩
    obtain ⟨a, ha, hgen⟩ := exists_nat_generator (K := K)
    refine ⟨e, a, he, ha, hgen, ?_⟩
    intro p hp
    rw [himg] at hp ⊢
    rcases hp with ⟨x, rfl⟩
    by_cases hx : x = 0
    · refine ⟨0, ?_⟩
      simp [hx]
    · refine ⟨a * x, ?_⟩
      ext
      · rfl
      · dsimp only
        rw [mul_inv, mul_comm]
