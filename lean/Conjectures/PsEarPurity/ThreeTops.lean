import Conjectures.PsEarPurity.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finset.Sort

/-!
# Divisors of three monomials

A pure multicomplex with three monomials of its top degree `d` consists of the divisors of these
three. This file reduces to the variables that occur and bounds the numbers of divisors of degree
`d - 1` and `d - 2` that a monomial contributes after some others.
-/

namespace PsEarPurity

open Finset

variable {m : ℕ}

/-- The divisors of degree `j` of the monomials in the list. -/
def level (Ts : List (Fin m → ℕ)) (j : ℕ) : Finset (Fin m → ℕ) :=
  (Finset.Nat.antidiagonalTuple m j).filter fun v => ∃ T ∈ Ts, v ≤ T

theorem mem_level {Ts : List (Fin m → ℕ)} {j : ℕ} {v : Fin m → ℕ} :
    v ∈ level Ts j ↔ deg v = j ∧ ∃ T ∈ Ts, v ≤ T := by
  rw [level, mem_filter, Finset.Nat.mem_antidiagonalTuple, deg]

theorem level_congr {Ts Ts' : List (Fin m → ℕ)} (h : ∀ T, T ∈ Ts ↔ T ∈ Ts') (j : ℕ) :
    level Ts j = level Ts' j := by
  ext v
  simp only [mem_level, h]

theorem eq_of_le_of_deg {ι : Type*} [Fintype ι] {v w : ι → ℕ} (h : v ≤ w) (hd : deg v = deg w) :
    v = w := by
  funext i
  exact (sum_eq_sum_iff_of_le fun i _ => h i).1 hd i (mem_univ i)

theorem deg_mono {ι : Type*} [Fintype ι] {v w : ι → ℕ} (h : v ≤ w) : deg v ≤ deg w :=
  sum_le_sum fun i _ => h i

/-! ### Reduction to the variables that occur -/

theorem deg_single {n : ℕ} (i : Fin n) (k : ℕ) : deg (Pi.single i k) = k := by
  simp [deg]

theorem eq_single_of_deg_one {n : ℕ} {v : Fin n → ℕ} (h : deg v = 1) :
    ∃ i, v = Pi.single i 1 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [deg, hcon] at h
  refine ⟨i, (eq_of_le_of_deg (fun j => ?_) (by rw [deg_single, h])).symm⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using Nat.one_le_iff_ne_zero.2 hi
  · simp [hj]

/-- A pure O-sequence with `h_1 = m` and `h_d = 3` counts the divisors of three different monomials
of degree `d` in `m` variables. -/
theorem IsPureOSequence.exists_tops {d : ℕ} {h : ℕ → ℤ} (hh : IsPureOSequence d h) (hd : 1 ≤ d)
    (h1 : h 1 = m) (h3 : h d = 3) : ∃ T1 T2 T3 : Fin m → ℕ, deg T1 = d ∧ deg T2 = d ∧ deg T3 = d ∧
      T1 ≠ T2 ∧ T1 ≠ T3 ∧ T2 ≠ T3 ∧ ∀ j ≤ d, h j = #(level [T1, T2, T3] j) := by
  classical
  obtain ⟨n, M, hM, hc⟩ := hh
  let I : Finset (Fin n) := {i | Pi.single i 1 ∈ M}
  have hI : #I = m := by
    have h4 : #I = degreeCount M 1 := by
      rw [degreeCount]
      refine card_bij (fun i _ => Pi.single i 1) (fun i hi => ?_) (fun i _ j _ hij => ?_)
        fun v hv => ?_
      · exact mem_filter.2 ⟨(mem_filter.1 hi).2, deg_single i 1⟩
      · by_contra hne
        have := congrFun hij i
        simp [hne] at this
      · obtain ⟨i, rfl⟩ := eq_single_of_deg_one (mem_filter.1 hv).2
        exact ⟨i, mem_filter.2 ⟨mem_univ i, (mem_filter.1 hv).1⟩, rfl⟩
    have h5 := hc 1 hd
    rw [h1] at h5
    exact h4.trans (by exact_mod_cast h5.symm)
  have hsupp : ∀ v ∈ M, ∀ i, i ∉ I → v i = 0 := by
    intro v hv i hi
    by_contra hne
    refine hi (mem_filter.2 ⟨mem_univ i, hM.lower v hv _ fun j => ?_⟩)
    rcases eq_or_ne j i with rfl | hj
    · simpa using Nat.one_le_iff_ne_zero.2 hne
    · simp [hj]
  let e : Fin m ≃ I := (I.orderIsoOfFin hI).toEquiv
  let r : (Fin n → ℕ) → Fin m → ℕ := fun v k => v (e k).1
  let s : (Fin m → ℕ) → Fin n → ℕ := fun v i => if hi : i ∈ I then v (e.symm ⟨i, hi⟩) else 0
  have hrs : ∀ v, r (s v) = v := fun v => by
    funext k
    simp [r, s]
  have hsr : ∀ v ∈ M, s (r v) = v := fun v hv => by
    funext i
    by_cases hi : i ∈ I
    · simp [r, s, hi]
    · simp [s, hi, hsupp v hv i hi]
  have hrdeg : ∀ v ∈ M, deg (r v) = deg v := fun v hv => by
    have h6 : deg (r v) = ∑ i : I, v i.1 := e.sum_comp fun i : I => v i.1
    rw [h6, sum_coe_sort I v, deg]
    exact sum_subset (subset_univ _) fun i _ hi => hsupp v hv i hi
  have hle : ∀ v w, v ≤ r w → s v ≤ w := fun v w hvw i => by
    by_cases hi : i ∈ I
    · have := hvw (e.symm ⟨i, hi⟩)
      simpa [r, s, hi] using this
    · simp [s, hi]
  have h4 : #{v ∈ M | deg v = d} = 3 := by
    have := hc d le_rfl
    rw [h3] at this
    exact_mod_cast this.symm
  obtain ⟨S1, S2, S3, h12, h13, h23, hS⟩ := card_eq_three.1 h4
  have hSm : ∀ v, v ∈ M ∧ deg v = d ↔ v = S1 ∨ v = S2 ∨ v = S3 := fun v => by
    have := congrArg (v ∈ ·) hS
    simpa using this
  obtain ⟨m1, d1⟩ := (hSm S1).2 (Or.inl rfl)
  obtain ⟨m2, d2⟩ := (hSm S2).2 (Or.inr (Or.inl rfl))
  obtain ⟨m3, d3⟩ := (hSm S3).2 (Or.inr (Or.inr rfl))
  have hinj : ∀ v ∈ M, ∀ w ∈ M, r v = r w → v = w := fun v hv w hw hvw => by
    rw [← hsr v hv, hvw, hsr w hw]
  refine ⟨r S1, r S2, r S3, by rw [hrdeg _ m1, d1], by rw [hrdeg _ m2, d2], by rw [hrdeg _ m3, d3],
    fun h => h12 (hinj _ m1 _ m2 h), fun h => h13 (hinj _ m1 _ m3 h),
    fun h => h23 (hinj _ m2 _ m3 h), fun j hj => ?_⟩
  rw [hc j hj, degreeCount]
  congr 1
  refine card_bij (fun v _ => r v) (fun v hv => ?_) (fun v hv w hw => hinj v (mem_filter.1 hv).1 w
    (mem_filter.1 hw).1) fun v hv => ?_
  · obtain ⟨hv, hvj⟩ := mem_filter.1 hv
    obtain ⟨w, hvw, hw⟩ := M.exists_le_maximal hv
    have hrw : r v ≤ r w := fun k => hvw _
    refine mem_level.2 ⟨by rw [hrdeg v hv, hvj], ?_⟩
    rcases (hSm w).1 ⟨hw.prop, hM.deg_eq w hw⟩ with rfl | rfl | rfl
    · exact ⟨_, by simp, hrw⟩
    · exact ⟨_, by simp, hrw⟩
    · exact ⟨_, by simp, hrw⟩
  · obtain ⟨hvj, T, hT, hvT⟩ := mem_level.1 hv
    have h5 : s v ∈ M := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl
      · exact hM.lower _ m1 _ (hle _ _ hvT)
      · exact hM.lower _ m2 _ (hle _ _ hvT)
      · exact hM.lower _ m3 _ (hle _ _ hvT)
    refine ⟨s v, mem_filter.2 ⟨h5, ?_⟩, hrs v⟩
    rw [← hrdeg _ h5, hrs, hvj]

/-! ### New divisors in the two degrees below the top -/

/-- Lower the exponent of `v` by one. -/
def dec (T : Fin m → ℕ) (v : Fin m) : Fin m → ℕ := Function.update T v (T v - 1)

theorem dec_self (T : Fin m → ℕ) (v : Fin m) : dec T v v = T v - 1 := by simp [dec]

theorem dec_ne (T : Fin m → ℕ) {v i : Fin m} (h : i ≠ v) : dec T v i = T i := by simp [dec, h]

theorem dec_le (T : Fin m → ℕ) (v : Fin m) : dec T v ≤ T := fun i => by
  rcases eq_or_ne i v with rfl | h
  · rw [dec_self]
    exact Nat.sub_le _ _
  · rw [dec_ne T h]

theorem deg_dec {T : Fin m → ℕ} {v : Fin m} (h : 1 ≤ T v) : deg (dec T v) + 1 = deg T := by
  rw [deg, deg, ← add_sum_erase univ _ (mem_univ v), ← add_sum_erase univ T (mem_univ v), dec_self,
    sum_congr rfl fun i hi => dec_ne T (ne_of_mem_erase hi)]
  omega

theorem le_dec {T v : Fin m → ℕ} {x : Fin m} (h : v ≤ T) (hx : v x < T x) :
    v ≤ dec T x := fun i => by
  rcases eq_or_ne i x with rfl | hi
  · rw [dec_self]
    exact Nat.le_sub_one_of_lt hx
  · rw [dec_ne T hi]
    exact h i

theorem exists_lt_of_deg_lt {v w : Fin m → ℕ} (h : deg v < deg w) : ∃ x, v x < w x := by
  by_contra hcon
  push Not at hcon
  exact absurd h (not_lt.2 (deg_mono hcon))

/-- The variables whose removal from `T` gives a monomial that divides none of the others. -/
def newVars (T : Fin m → ℕ) (Ts : List (Fin m → ℕ)) : Finset (Fin m) :=
  {v | 1 ≤ T v ∧ ∀ S ∈ Ts, ¬ dec T v ≤ S}

/-- The number of ways to remove two factors that both belong to `K` from `T`. -/
def pairCount (K : Finset (Fin m)) (T : Fin m → ℕ) : ℕ :=
  #{p : Fin m × Fin m | p.1 ≤ p.2 ∧ p.1 ∈ K ∧ p.2 ∈ K ∧ (p.1 = p.2 → 2 ≤ T p.1)}

theorem card_level_one {T : Fin m → ℕ} {Ts : List (Fin m → ℕ)} {d : ℕ} (h : deg T = d + 1) :
    #(level (T :: Ts) d) = #(level Ts d) + #(newVars T Ts) := by
  have h1 : level (T :: Ts) d = level Ts d ∪ (newVars T Ts).image (dec T) := by
    ext v
    simp only [mem_union, mem_image, mem_level, List.mem_cons, exists_eq_or_imp, newVars,
      mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h2, h3⟩
      by_cases h4 : ∃ S ∈ Ts, v ≤ S
      · exact Or.inl ⟨h2, h4⟩
      · right
        have h5 := h3.resolve_right h4
        obtain ⟨x, hx⟩ := exists_lt_of_deg_lt (by omega : deg v < deg T)
        have h6 := deg_dec (T := T) (v := x) (by omega)
        have h7 : v = dec T x := eq_of_le_of_deg (le_dec h5 hx) (by omega)
        exact ⟨x, ⟨by omega, fun S hS hle => h4 ⟨S, hS, h7 ▸ hle⟩⟩, h7.symm⟩
    · rintro (⟨h2, h3⟩ | ⟨x, ⟨h2, -⟩, rfl⟩)
      · exact ⟨h2, Or.inr h3⟩
      · have h6 := deg_dec h2
        exact ⟨by omega, Or.inl (dec_le T x)⟩
  rw [h1, card_union_of_disjoint, card_image_of_injOn]
  · intro x hx y hy hxy
    by_contra hne
    have h2 := congrFun hxy x
    rw [dec_self, dec_ne T hne] at h2
    have h3 := (mem_filter.1 hx).2.1
    omega
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv'
    obtain ⟨-, S, hS, hle⟩ := mem_level.1 hv
    exact (mem_filter.1 hx).2.2 S hS hle

theorem card_level_two {T : Fin m → ℕ} {Ts : List (Fin m → ℕ)} {d : ℕ} (h : deg T = d + 2) :
    #(level (T :: Ts) d) ≤ #(level Ts d) + pairCount (newVars T Ts) T := by
  have h1 : level (T :: Ts) d ⊆ level Ts d ∪ ({p : Fin m × Fin m | p.1 ≤ p.2 ∧
      p.1 ∈ newVars T Ts ∧ p.2 ∈ newVars T Ts ∧ (p.1 = p.2 → 2 ≤ T p.1)} : Finset _).image
        fun p => dec (dec T p.1) p.2 := by
    intro v hv
    obtain ⟨h2, h3⟩ := mem_level.1 hv
    by_cases h4 : ∃ S ∈ Ts, v ≤ S
    · exact mem_union_left _ (mem_level.2 ⟨h2, h4⟩)
    · refine mem_union_right _ (mem_image.2 ?_)
      simp only [List.mem_cons, exists_eq_or_imp] at h3
      have h5 := h3.resolve_right h4
      obtain ⟨x, hx⟩ := exists_lt_of_deg_lt (by omega : deg v < deg T)
      have h6 := deg_dec (T := T) (v := x) (by omega)
      have h7 := le_dec h5 hx
      obtain ⟨y, hy⟩ := exists_lt_of_deg_lt (by omega : deg v < deg (dec T x))
      have h8 := deg_dec (T := dec T x) (v := y) (by omega)
      have h9 : v = dec (dec T x) y := eq_of_le_of_deg (le_dec h7 hy) (by omega)
      have h10 : v y < T y := hy.trans_le (dec_le T x y)
      have hmem : ∀ z, v z < T z → z ∈ newVars T Ts := fun z hz =>
        mem_filter.2 ⟨mem_univ z, by omega, fun S hS hle => h4 ⟨S, hS, (le_dec h5 hz).trans hle⟩⟩
      have h11 : x = y → 2 ≤ T x := by
        rintro rfl
        rw [dec_self] at hy
        omega
      have hcomm : dec (dec T x) y = dec (dec T y) x := by
        rcases eq_or_ne x y with rfl | hne
        · rfl
        · funext i
          by_cases hix : i = x <;> by_cases hiy : i = y <;> simp_all [dec, Function.update_apply]
      rcases le_total x y with hxy | hxy
      · exact ⟨(x, y), mem_filter.2 ⟨mem_univ _, hxy, hmem x hx, hmem y h10, h11⟩, h9.symm⟩
      · refine ⟨(y, x), mem_filter.2 ⟨mem_univ _, hxy, hmem y h10, hmem x hx, fun e => ?_⟩, ?_⟩
        · have e : y = x := e
          exact e ▸ h11 e.symm
        · exact (h9.trans hcomm).symm
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add_left card_image_le _

@[simp] theorem level_nil (d : ℕ) : level ([] : List (Fin m → ℕ)) d = ∅ := by
  ext v
  simp [mem_level]

/-! ### Shared divisors -/

/-- Two different monomials of the same degree share a divisor of the next lower degree exactly when
one factor `x` of `T` is replaced by `y` in `S`. -/
def Linked (T S : Fin m → ℕ) : Option (Fin m × Fin m) → Prop
  | none => ∀ v, (1 ≤ T v → ¬ dec T v ≤ S) ∧ (1 ≤ S v → ¬ dec S v ≤ T)
  | some (x, y) => x ≠ y ∧ T x = S x + 1 ∧ S y = T y + 1 ∧ (∀ v, v ≠ x → v ≠ y → T v = S v) ∧
      ∀ v, (1 ≤ T v → (dec T v ≤ S ↔ v = x)) ∧ (1 ≤ S v → (dec S v ≤ T ↔ v = y))

theorem linked_of_dec_le {T S : Fin m → ℕ} (hdeg : deg T = deg S) (hne : T ≠ S) {x : Fin m}
    (hx : 1 ≤ T x) (hle : dec T x ≤ S) : ∃ y, Linked T S (some (x, y)) := by
  have h1 := deg_dec hx
  obtain ⟨y, hy⟩ := exists_lt_of_deg_lt (by omega : deg (dec T x) < deg S)
  have h2 := deg_dec (T := S) (v := y) (by omega)
  have h3 : dec T x = dec S y := eq_of_le_of_deg (le_dec hle hy) (by omega)
  have hxy : x ≠ y := by
    rintro rfl
    refine hne (funext fun i => ?_)
    have h4 := congrFun h3 i
    rcases eq_or_ne i x with rfl | hi
    · rw [dec_self, dec_self] at h4
      omega
    · rwa [dec_ne T hi, dec_ne S hi] at h4
  have h5 := congrFun h3 x
  rw [dec_self, dec_ne S hxy] at h5
  have h6 := congrFun h3 y
  rw [dec_self, dec_ne T hxy.symm] at h6
  have h7 : ∀ v, v ≠ x → v ≠ y → T v = S v := fun v hvx hvy => by
    have := congrFun h3 v
    rwa [dec_ne T hvx, dec_ne S hvy] at this
  refine ⟨y, hxy, by omega, by omega, h7, fun v => ⟨fun hv => ⟨fun hle' => ?_, ?_⟩,
    fun hv => ⟨fun hle' => ?_, ?_⟩⟩⟩
  · by_contra hvx
    have : dec T v x ≤ S x := hle' x
    rw [dec_ne T (Ne.symm hvx)] at this
    omega
  · rintro rfl
    exact hle
  · by_contra hvy
    have : dec S v y ≤ T y := hle' y
    rw [dec_ne S (Ne.symm hvy)] at this
    omega
  · rintro rfl
    rw [← h3]
    exact dec_le T x

theorem exists_linked {T S : Fin m → ℕ} (hdeg : deg T = deg S) (hne : T ≠ S) :
    ∃ a, Linked T S a := by
  by_cases h : ∃ x, 1 ≤ T x ∧ dec T x ≤ S
  · obtain ⟨x, hx, hle⟩ := h
    obtain ⟨y, hy⟩ := linked_of_dec_le hdeg hne hx hle
    exact ⟨_, hy⟩
  · by_cases h' : ∃ y, 1 ≤ S y ∧ dec S y ≤ T
    · obtain ⟨y, hy, hle⟩ := h'
      obtain ⟨x, -, h1, h2, h3, -⟩ := linked_of_dec_le hdeg.symm hne.symm hy hle
      refine absurd ⟨x, h2 ▸ Nat.le_add_left 1 _, fun v => ?_⟩ h
      rcases eq_or_ne v x with rfl | hvx
      · rw [dec_self, h2]
        exact le_rfl
      · rw [dec_ne T hvx]
        rcases eq_or_ne v y with rfl | hvy
        · exact h1 ▸ Nat.le_succ _
        · exact (h3 v hvy hvx).ge
    · push Not at h h'
      exact ⟨none, fun v => ⟨h v, h' v⟩⟩

end PsEarPurity
