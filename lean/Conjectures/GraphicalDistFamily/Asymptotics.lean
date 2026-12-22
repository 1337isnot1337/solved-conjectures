import Conjectures.GraphicalDistFamily.Star
import Conjectures.GraphicalDistFamily.Limit
import Conjectures.GraphicalDistMixture

/-! The two limits. First the page numbers grow and the number of distinct hub
values above a threshold approaches a mixture of two binomial laws. Then the number
of stars grows and all values up to the threshold occur. -/

namespace GraphicalDistFamily

open Polynomial Filter Topology

/-- Page numbers `(r+1)m, ..., 2rm` for `m = 3q`. -/
def pages (r q : ℕ) (i : Fin r) : ℕ := (r+i.val+1)*(3*q)

/-- The number of hubs above `u`, that is, the number of true `hubB`. -/
def upper {r : ℕ} {M : Fin r → ℕ} (ω : CoreData r M) : ℕ :=
  (Finset.univ.filter fun i => hubB ω.1 (ω.2 i).1 = true).card

/-- The hub values above `L`. -/
def high {r : ℕ} {M : Fin r → ℕ} (L : ℕ) (ω : CoreData r M) : Finset ℕ :=
  (Finset.univ.image fun i => hubValue ω.1 (ω.2 i)).filter (L < ·)

/-! ### The law of the number of upper hubs -/

theorem sum_upper {r : ℕ} (M : Fin r → ℕ) :
    ∑ ω : CoreData r M, (X^(upper ω) : ℂ[X]) =
      C ((3:ℂ)^(∑ i, M i)) * GraphicalDist.mixture ℂ r := by
  have factor : ∀ (A : Bool) (i : Fin r), ∑ x : Hub (M i),
      (if hubB A x.1 = true then X else 1 : ℂ[X]) =
        C ((3:ℂ)^M i) * (if A then C 2 * X + 1 else X + C 2) := by
    intro A i
    have c2 : (C (2:ℂ) : ℂ[X]) = 2 := map_ofNat C 2
    have c3 : (C (3:ℂ) : ℂ[X]) = 3 := map_ofNat C 3
    rw [Fintype.sum_prod_type, C_pow, c2, c3]
    cases A <;> simp [hubB, Fin.sum_univ_three] <;> ring
  have mono : ∀ ω : CoreData r M, (X^(upper ω) : ℂ[X]) =
      ∏ i, (if hubB ω.1 (ω.2 i).1 = true then X else 1 : ℂ[X]) := by
    intro ω
    rw [Finset.prod_ite]; simp [upper]
  simp only [mono]
  rw [Fintype.sum_prod_type]
  have := fun A : Bool => (Fintype.prod_sum
    (fun (i : Fin r) (x : Hub (M i)) => (if hubB A x.1 = true then X else 1 : ℂ[X]))).symm
  simp only [this, factor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  rw [← map_prod, Finset.prod_pow_eq_pow_sum, GraphicalDist.mixture]
  ring

theorem card_coreData {r : ℕ} (M : Fin r → ℕ) :
    Fintype.card (CoreData r M) = 2 * 3^r * 3^(∑ i, M i) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow_eq_pow_sum]
  ring

/-- The limiting law. -/
noncomputable def limitLaw (r : ℕ) : ℂ[X] :=
  C ((2 * 3^r : ℂ)⁻¹) * GraphicalDist.mixture ℂ r

theorem avg_upper {r : ℕ} (M : Fin r → ℕ) : avg (upper : CoreData r M → ℕ) = limitLaw r := by
  rw [avg, sum_upper, card_coreData, limitLaw, ← mul_assoc, ← C_mul]
  congr 2
  push_cast
  field_simp

theorem limitLaw_natDegree (r : ℕ) : (limitLaw r).natDegree = r := by
  rw [limitLaw, natDegree_C_mul
    (inv_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ three_ne_zero))), GraphicalDist.mixture_complex_degree]

theorem limitLaw_ne_zero (r : ℕ) (hr : 0 < r) : limitLaw r ≠ 0 := by
  intro h
  have := limitLaw_natDegree r
  rw [h, natDegree_zero] at this
  omega

theorem limitLaw_roots (r : ℕ) (hr : 2 ≤ r) (he : Even r) : NonrealRoots (limitLaw r) r := by
  obtain ⟨k,rfl⟩ := he
  obtain ⟨hc,him⟩ := GraphicalDist.even_mixture_roots k (by omega)
  rw [← two_mul]
  set S := (GraphicalDist.mixture ℂ (2*k)).roots.toFinset with hS
  have e : Fin (2*k) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  refine ⟨fun i => (e i : ℂ), Subtype.val_injective.comp e.injective, fun i => ?_⟩
  have m := Multiset.mem_toFinset.mp (e i).2
  refine ⟨?_, him _ m⟩
  have := (mem_roots'.mp m).2
  rw [IsRoot] at this
  rw [limitLaw, eval_mul, this, mul_zero]

/-! ### Hub values are close to their means -/

/-- Three times the deviation of one page from its mean. -/
def pageDev (B : Bool) (d : Fin 3) : ℤ := 3 * ((pageH B d).toNat : ℤ) - if B then 2 else 1

/-- Three times the deviation of the pages of a hub from their mean. -/
def dev {m : ℕ} (A : Bool) (x : Hub m) : ℤ := ∑ j, pageDev (hubB A x.1) (x.2 j)

theorem hub_moment (A : Bool) (m : ℕ) :
    ∑ x : Hub m, dev A x^2 = 2*m*Fintype.card (Hub m) := by
  have h0 : ∀ B, ∑ d, pageDev B d = 0 := by decide
  have h1 : ∀ B, ∑ d, pageDev B d^2 = 6 := by decide
  rw [Fintype.sum_prod_type]
  simp only [dev, second_moment _ (h0 _) (h1 _)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem sum_coordinate {r : ℕ} {β : Fin r → Type*} [∀ i, Fintype (β i)] (i : Fin r)
    (g : β i → ℤ) (c : ℤ) (h : ∑ x, g x = c * Fintype.card (β i)) :
    ∑ f : ∀ i, β i, g (f i) = c * Fintype.card (∀ i, β i) := by
  rw [Fintype.card_congr (Equiv.piSplitAt i β), ← (Equiv.piSplitAt i β).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [Equiv.piSplitAt, Equiv.coe_fn_symm_mk, dite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, ← Finset.mul_sum, h]
  push_cast
  ring

theorem core_moment {r : ℕ} (M : Fin r → ℕ) :
    ∑ ω : CoreData r M, ∑ i, dev ω.1 (ω.2 i)^2 =
      (∑ i, 2*(M i : ℤ)) * Fintype.card (CoreData r M) := by
  rw [Fintype.sum_prod_type]
  have : ∀ A : Bool, ∑ H : (i : Fin r) → Hub (M i), ∑ i, dev A (H i)^2 =
      (∑ i, 2*(M i : ℤ)) * Fintype.card ((i : Fin r) → Hub (M i)) := by
    intro A
    rw [Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ =>
      sum_coordinate (β := fun i => Hub (M i)) i (fun x => dev A x^2) _ (hub_moment A (M i))
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  ring

/-- Choices with some hub far from its mean. -/
def bad (r q : ℕ) : Finset (CoreData r (pages r q)) :=
  Finset.univ.filter fun ω => ∃ i, (q:ℤ) ≤ |dev ω.1 (ω.2 i)|

theorem bad_card (r q : ℕ) (hq : 0 < q) :
    ((bad r q).card : ℝ) / Fintype.card (CoreData r (pages r q)) ≤ 12*r^2/q := by
  have low : ((bad r q).card : ℤ) * q^2 ≤ ∑ ω : CoreData r (pages r q), ∑ i,
      dev ω.1 (ω.2 i)^2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun ω hω => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ =>
        Finset.sum_nonneg fun i _ => sq_nonneg _)
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hω).2
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => dev ω.1 (ω.2 i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i))
    exact sq_le_sq' (by linarith [abs_nonneg (dev ω.1 (ω.2 i))]) hi |>.trans (sq_abs _).le
  rw [core_moment] at low
  have up : ∑ i : Fin r, 2*(pages r q i : ℤ) ≤ 12*r^2*q := by
    have : ∀ i ∈ Finset.univ, 2*(pages r q i : ℤ) ≤ 12*r*q := by
      intro i _
      have hi : (i.val:ℤ)+1 ≤ r := by exact_mod_cast i.isLt
      have hq' : (0:ℤ) ≤ q := by positivity
      simp only [pages]
      push_cast
      nlinarith
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    simp
    ring
  have tot : ((bad r q).card : ℤ) * q^2 ≤ 12*r^2*q * Fintype.card (CoreData r (pages r q)) :=
    low.trans (mul_le_mul_of_nonneg_right up (by positivity))
  have tot' : ((bad r q).card : ℝ) * q^2 ≤ 12*r^2*q * Fintype.card (CoreData r (pages r q)) := by
    exact_mod_cast tot
  have c0 : (0:ℝ) < Fintype.card (CoreData r (pages r q)) := by
    exact_mod_cast Fintype.card_pos
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff₀ c0 q0]
  nlinarith

theorem dev_eq {m : ℕ} (A : Bool) (x : Hub m) :
    3 * (hubValue A x : ℤ) = 3 * ((hubB A x.1).toNat + (hubG A x.1).toNat) +
      (if hubB A x.1 then 2 else 1) * m + dev A x := by
  simp only [dev, pageDev, hubValue, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem high_card_of_good {r q : ℕ} (hq : 3 ≤ q) (ω : CoreData r (pages r q))
    (hω : ω ∉ bad r q) : (high ((2*r+1)*q) ω).card = upper ω := by
  have hd : ∀ i, |dev ω.1 (ω.2 i)| < q := by
    intro i
    by_contra h
    exact hω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, not_lt.mp h⟩)
  have q3 : (3:ℤ) ≤ q := by exact_mod_cast hq
  have up : ∀ i, hubB ω.1 (ω.2 i).1 = true →
      6*(r+i.val+1)*q - q < 3 * (hubValue ω.1 (ω.2 i) : ℤ) ∧
      3 * (hubValue ω.1 (ω.2 i) : ℤ) < 6*(r+i.val+1)*q + q + 7 := by
    intro i hi
    have h := dev_eq ω.1 (ω.2 i)
    obtain ⟨h1,h2⟩ := abs_lt.mp (hd i)
    have g1 := Bool.toNat_le (hubG ω.1 (ω.2 i).1)
    have hp : ((pages r q i : ℕ) : ℤ) = (r+i.val+1)*(3*q) := by simp [pages]
    rw [hi, hp] at h
    simp only [Bool.toNat_true, ite_true, Nat.cast_one] at h
    have g0 : (0:ℤ) ≤ ((hubG ω.1 (ω.2 i).1).toNat : ℤ) := Int.natCast_nonneg _
    have g1' : ((hubG ω.1 (ω.2 i).1).toNat : ℤ) ≤ 1 := Nat.cast_le_one.mpr g1
    constructor <;> linarith
  have down : ∀ i, hubB ω.1 (ω.2 i).1 = false →
      hubValue ω.1 (ω.2 i) ≤ (2*r+1)*q := by
    intro i hi
    have h := dev_eq ω.1 (ω.2 i)
    obtain ⟨h1,h2⟩ := abs_lt.mp (hd i)
    have g1 := Bool.toNat_le (hubG ω.1 (ω.2 i).1)
    have hp : ((pages r q i : ℕ) : ℤ) = (r+i.val+1)*(3*q) := by simp [pages]
    rw [hi, hp] at h
    simp only [Bool.toNat_false, Bool.false_eq_true, ite_false, Nat.cast_zero] at h
    have hi' : (i.val:ℤ)+1 ≤ r := by exact_mod_cast i.isLt
    have g1' : ((hubG ω.1 (ω.2 i).1).toNat : ℤ) ≤ 1 := Nat.cast_le_one.mpr g1
    have hm := mul_le_mul_of_nonneg_right hi' (by positivity : (0:ℤ) ≤ q)
    have : (hubValue ω.1 (ω.2 i) : ℤ) ≤ (2*r+1)*q := by linarith
    exact_mod_cast this
  have key : high ((2*r+1)*q) ω = (Finset.univ.filter fun i => hubB ω.1 (ω.2 i).1 = true).image
      fun i => hubValue ω.1 (ω.2 i) := by
    ext k
    simp only [high, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i,rfl⟩,h⟩
      refine ⟨i, ?_, rfl⟩
      by_contra hn
      exact absurd (down i (by simpa using hn)) (not_le.mpr h)
    · rintro ⟨i,hi,rfl⟩
      refine ⟨⟨i,rfl⟩, ?_⟩
      have := (up i hi).1
      have i0 : (0:ℤ) ≤ i.val := by positivity
      have : (((2*r+1)*q : ℕ) : ℤ) < hubValue ω.1 (ω.2 i) := by push_cast; nlinarith
      exact_mod_cast this
  have sep : ∀ i j : Fin r, i < j → hubB ω.1 (ω.2 i).1 = true → hubB ω.1 (ω.2 j).1 = true →
      hubValue ω.1 (ω.2 i) < hubValue ω.1 (ω.2 j) := by
    intro i j ij hi hj
    have a := (up i hi).2
    have b := (up j hj).1
    have ij' : (i.val:ℤ)+1 ≤ j.val := by exact_mod_cast ij
    have : (hubValue ω.1 (ω.2 i) : ℤ) < hubValue ω.1 (ω.2 j) := by nlinarith
    exact_mod_cast this
  rw [key, upper, Finset.card_image_of_injOn]
  intro i hi j hj e
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e (sep i j h hi hj).ne
  · exact h
  · exact absurd e.symm (sep j i h hj hi).ne

theorem high_card_le {r : ℕ} {M : Fin r → ℕ} (L : ℕ) (ω : CoreData r M) :
    (high L ω).card ≤ r :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

theorem first_limit (r i : ℕ) : Tendsto (fun q => (avg fun ω : CoreData r (pages r q) =>
    (high ((2*r+1)*q) ω).card).coeff i) atTop (𝓝 ((limitLaw r).coeff i)) := by
  refine avg_limit _ (fun q => upper) (fun q => bad r q) ?_ (limitLaw r)
    (fun q => avg_upper _) ?_ i
  · filter_upwards [eventually_ge_atTop 3] with q hq ω hω
    exact high_card_of_good hq ω hω
  · refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (12*(r:ℝ)^2))
    filter_upwards [eventually_gt_atTop 0] with q hq
    exact bad_card r q hq

/-! ### Stars supply all lower values -/

theorem patternValue_le {L : ℕ} (p : Pattern L) : patternValue p ≤ L+1 := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun o _ => Bool.toNat_le _).trans ?_
  simp

theorem exists_pattern {L t : ℕ} (ht : t ≤ L+1) : ∃ p : Pattern L, patternValue p = t := by
  classical
  obtain ⟨s,-,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Option (Fin L))))
    (n := t) (by simpa using ht)
  refine ⟨fun o => decide (o ∈ s), ?_⟩
  simp [patternValue, Bool.toNat, Bool.cond_eq_ite, hs]

theorem union_card {r : ℕ} {M : Fin r → ℕ} {R L : ℕ} (ω : CoreData r M)
    (σ : Fin R → Pattern L) : (coreValues ω ∪ starValues σ).card ≤ L+1 + (high (L+1) ω).card ∧
      (Function.Surjective σ → (coreValues ω ∪ starValues σ).card = L+1 + (high (L+1) ω).card) := by
  have dis : Disjoint (Finset.Icc 1 (L+1)) (high (L+1) ω) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact absurd (Finset.mem_filter.mp hk').2 (not_lt.mpr (Finset.mem_Icc.mp hk).2)
  have card : (Finset.Icc 1 (L+1) ∪ high (L+1) ω).card = L+1 + (high (L+1) ω).card := by
    rw [Finset.card_union_of_disjoint dis]; simp
  have sub : coreValues ω ∪ starValues σ ⊆ Finset.Icc 1 (L+1) ∪ high (L+1) ω := by
    intro k hk
    by_cases kl : k ≤ L+1
    · refine Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ?_, kl⟩)
      rcases Finset.mem_union.mp hk with h | h
      · exact ((mem_coreValues _ _).mp h).1
      · exact ((mem_starValues _ _).mp h).1
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, not_le.mp kl⟩)
      rcases Finset.mem_union.mp hk with h | h
      · rcases ((mem_coreValues _ _).mp h).2 with h | ⟨i,h⟩ | ⟨i,j,h⟩
        · have := Bool.toNat_le ω.1; omega
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩
        · have := Bool.toNat_le (pageD (hubB ω.1 (ω.2 i).1) ((ω.2 i).2 j)); omega
      · obtain ⟨-,s,h⟩ := (mem_starValues _ _).mp h
        have := patternValue_le (σ s); omega
  refine ⟨card ▸ Finset.card_le_card sub, fun surj => ?_⟩
  rw [← card]
  congr 1
  refine subset_antisymm sub fun k hk => ?_
  rcases Finset.mem_union.mp hk with h | h
  · obtain ⟨k1,k2⟩ := Finset.mem_Icc.mp h
    obtain ⟨p,hp⟩ := exists_pattern k2
    obtain ⟨s,rfl⟩ := surj p
    exact Finset.mem_union_right _ ((mem_starValues _ _).mpr ⟨by omega, s, hp⟩)
  · obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
    obtain ⟨i,-,hi⟩ := Finset.mem_image.mp h1
    exact Finset.mem_union_left _ ((mem_coreValues _ _).mpr ⟨by omega, Or.inr (Or.inl ⟨i,hi⟩)⟩)

/-- The normalized polynomial of a graph of the family with `R` stars. -/
noncomputable def starLaw {r : ℕ} (M : Fin r → ℕ) (L R : ℕ) : ℂ[X] :=
  avg fun p : CoreData r M × (Fin R → Pattern L) => (coreValues p.1 ∪ starValues p.2).card

theorem starLaw_natDegree {r : ℕ} (M : Fin r → ℕ) (L R : ℕ) :
    (starLaw M L R).natDegree ≤ L+1+r :=
  avg_natDegree _ _ fun p =>
    (union_card p.1 p.2).1.trans (Nat.add_le_add_left (high_card_le _ _) _)

/-- The law of the number of distinct hub values above `L`. -/
noncomputable def highLaw {r : ℕ} (M : Fin r → ℕ) (L : ℕ) : ℂ[X] :=
  avg fun ω : CoreData r M => (high L ω).card

theorem highLaw_natDegree {r : ℕ} (M : Fin r → ℕ) (L : ℕ) : (highLaw M L).natDegree ≤ r :=
  avg_natDegree _ _ (high_card_le _)

theorem second_limit {r : ℕ} (M : Fin r → ℕ) (L i : ℕ) :
    Tendsto (fun R => (starLaw M L R).coeff i) atTop
      (𝓝 ((X^(L+1) * highLaw M (L+1)).coeff i)) := by
  classical
  exact cover_limit (fun ω : CoreData r M => (high (L+1) ω).card)
    (fun R p => (coreValues p.1 ∪ starValues p.2).card) (L+1)
    (fun R p => (union_card p.1 p.2).2) i

/-! ### The infinite family -/

theorem highLaw_roots (r : ℕ) (hr : 2 ≤ r) (he : Even r) : ∃ (M : Fin r → ℕ) (L : ℕ),
    NonrealRoots (highLaw M (L+1)) r ∧ (highLaw M (L+1)).coeff r ≠ 0 := by
  have pos : 0 < r := by omega
  have e1 := NonrealRoots.eventually (G := fun q => highLaw (pages r q) ((2*r+1)*q))
    (limitLaw_ne_zero r pos)
    (fun q => (highLaw_natDegree _ _).trans (limitLaw_natDegree r).ge) (first_limit r)
    (limitLaw_roots r hr he)
  have top : (limitLaw r).coeff r ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr (limitLaw_ne_zero r pos)
    rwa [leadingCoeff, limitLaw_natDegree] at this
  have e2 := (first_limit r r).eventually_ne top
  obtain ⟨q,⟨h1,h2⟩,q1⟩ := ((e1.and e2).and (eventually_ge_atTop 1)).exists
  obtain ⟨L,hL⟩ : ∃ L, (2*r+1)*q = L+1 :=
    ⟨(2*r+1)*q-1, (Nat.succ_pred_eq_of_pos (Nat.mul_pos (by omega) q1)).symm⟩
  rw [hL] at h1 h2
  exact ⟨pages r q, L, h1, h2⟩

theorem star_roots {r : ℕ} (M : Fin r → ℕ) (L : ℕ) (h1 : NonrealRoots (highLaw M (L+1)) r)
    (h2 : (highLaw M (L+1)).coeff r ≠ 0) :
    ∃ R, NonrealRoots (starLaw M L R) r := by
  have F0 : highLaw M (L+1) ≠ 0 := fun h => h2 (by rw [h, coeff_zero])
  have dF : (highLaw M (L+1)).natDegree = r :=
    le_antisymm (highLaw_natDegree _ _) (le_natDegree_of_ne_zero h2)
  have G0 : X^(L+1) * highLaw M (L+1) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) F0
  have dG : (X^(L+1) * highLaw M (L+1)).natDegree = L+1+r := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) F0, natDegree_X_pow, dF]
  have rG : NonrealRoots (X^(L+1) * highLaw M (L+1)) r := by
    obtain ⟨z,inj,hz⟩ := h1
    exact ⟨z,inj,fun i => ⟨by rw [eval_mul, (hz i).1, mul_zero], (hz i).2⟩⟩
  exact (NonrealRoots.eventually G0 (fun R => (starLaw_natDegree M L R).trans dG.ge)
    (second_limit M L) rG).exists

theorem avg_roots {Ω : Type*} [Fintype Ω] [Nonempty Ω] (K : Ω → ℕ) (r : ℕ)
    (h : NonrealRoots (avg K) r) : NonrealRoots (∑ ω, X^(K ω)) r := by
  obtain ⟨z,inj,hz⟩ := h
  refine ⟨z, inj, fun i => ⟨?_, (hz i).2⟩⟩
  have := (hz i).1
  rw [avg, eval_mul, eval_C] at this
  exact (mul_eq_zero.mp this).resolve_left
    (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))

theorem family_roots (r : ℕ) (hr : 2 ≤ r) (he : Even r) : ∃ (M : Fin r → ℕ) (R L : ℕ),
    NonrealRoots (distPolynomial (familyGraph r M R L)) r := by
  obtain ⟨M,L,h1,h2⟩ := highLaw_roots r hr he
  obtain ⟨R,hR⟩ := star_roots M L h1 h2
  refine ⟨M, R, L, ?_⟩
  have := avg_roots _ r hR
  rwa [Fintype.sum_prod_type, ← dist_familyGraph] at this

end GraphicalDistFamily
