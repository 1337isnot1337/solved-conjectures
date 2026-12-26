import Mathlib
import Definitions.Def_Prove2MeNonmixedGapDensity

open Prove2MeNonmixedGapDensity

open scoped BigOperators

-- ===== lean/Conjectures/NonmixedGapDensity.lean =====

/-! Integer interval counts, symmetric upper/lower densities, and periodic sets.
These definitions are shared by the packing formalizations. -/

open Filter
open scoped Topology

namespace NonmixedGap

noncomputable def occupied (A : Set ℤ) (u v : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Ico u v).filter (· ∈ A)

@[simp] theorem mem_occupied {A : Set ℤ} {u v t : ℤ} :
    t ∈ occupied A u v ↔ u ≤ t ∧ t < v ∧ t ∈ A := by
  classical
  simp only [occupied,Finset.mem_filter,Finset.mem_Ico,and_assoc]

noncomputable def count (A : Set ℤ) (u v : ℤ) : ℕ := (occupied A u v).card

theorem count_le_length (A : Set ℤ) {u v : ℤ} (huv : u ≤ v) :
    (count A u v : ℤ) ≤ v-u := by
  classical
  have hh : count A u v ≤ (Finset.Ico u v).card := Finset.card_filter_le _ _
  have hh' : (count A u v : ℤ) ≤ ((Finset.Ico u v).card : ℤ) := by exact_mod_cast hh
  simpa only [Int.card_Ico_of_le u v huv] using hh'

theorem count_mono (A : Set ℤ) {u v w z : ℤ} (hwu : w ≤ u) (hvz : v ≤ z) :
    count A u v ≤ count A w z := by
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hu,hv,htA⟩ := mem_occupied.mp ht
  exact mem_occupied.mpr ⟨by omega,by omega,htA⟩

theorem count_add (A : Set ℤ) {u v w : ℤ} (huv : u ≤ v) (hvw : v ≤ w) :
    count A u w = count A u v+count A v w := by
  classical
  have hset : occupied A u w = occupied A u v ∪ occupied A v w := by
    ext t
    simp only [Finset.mem_union,mem_occupied]
    constructor
    · rintro ⟨htu,htw,htA⟩
      by_cases htv : t < v
      · exact Or.inl ⟨htu,htv,htA⟩
      · exact Or.inr ⟨by omega,htw,htA⟩
    · rintro (⟨htu,htv,htA⟩ | ⟨htv,htw,htA⟩)
      · exact ⟨htu,lt_of_lt_of_le htv hvw,htA⟩
      · exact ⟨le_trans huv htv,htw,htA⟩
  have hdis : Disjoint (occupied A u v) (occupied A v w) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    have hh := mem_occupied.mp ht
    have hh' := mem_occupied.mp ht'
    omega
  unfold count
  rw [hset,Finset.card_union_of_disjoint hdis]

@[simp] theorem count_self (A : Set ℤ) (u : ℤ) : count A u u = 0 := by
  simp [count,occupied]

theorem count_unit (A : Set ℤ) [DecidablePred (· ∈ A)] (u : ℤ) :
    count A u (u+1) = if u ∈ A then 1 else 0 := by
  classical
  have hI : Finset.Ico u (u+1) = {u} := by
    ext t
    simp only [Finset.mem_Ico,Finset.mem_singleton]
    omega
  by_cases hu : u ∈ A
  · have hs : occupied A u (u+1) = {u} := by
      ext t
      simp only [mem_occupied,Finset.mem_singleton]
      constructor
      · intro hh; omega
      · intro hh; subst t; exact ⟨by omega,by omega,hu⟩
    simp only [count,hs,Finset.card_singleton,hu,ite_true]
  · have hs : occupied A u (u+1) = ∅ := by
      ext t
      simp only [mem_occupied,Finset.notMem_empty,iff_false]
      intro hh
      have ht : t=u := by omega
      subst t
      exact hu hh.2.2
    simp only [count,hs,Finset.card_empty,hu,ite_false]

/-- An adaptive bounded-length block estimate controls every interval. Empty
sites use singleton blocks, so no positive-density assumption is needed. -/
theorem local_block_upper (A : Set ℤ) (δ : ℝ) (hδ : 0 ≤ δ) (B : ℕ)
    (hblocks : ∀ t ∈ A, ∃ L : ℕ, 0 < L ∧ L ≤ B ∧
      (count A t (t+(L:ℤ)) : ℝ) ≤ δ*(L:ℝ)) :
    ∀ (N : ℕ) (u : ℤ), (count A u (u+(N:ℤ)) : ℝ) ≤ δ*(N:ℝ)+(B:ℝ) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro u
    by_cases hN : N=0
    · subst N
      simp only [Nat.cast_zero,add_zero,count_self,mul_zero]
      positivity
    have hNp : 0 < N := by omega
    by_cases hu : u ∈ A
    · obtain ⟨L,hL,hLB,hlocal⟩ := hblocks u hu
      by_cases hLN : L ≤ N
      · have hshort : N-L < N := by omega
        have htail := ih (N-L) hshort (u+(L:ℤ))
        have hjoin : (u+(L:ℤ))+((N-L:ℕ):ℤ) = u+(N:ℤ) := by omega
        have hcount := count_add A (show u ≤ u+(L:ℤ) by omega)
          (show u+(L:ℤ) ≤ u+(N:ℤ) by omega)
        rw [hjoin] at htail
        have hcountR : (count A u (u+(N:ℤ)) : ℝ) =
            (count A u (u+(L:ℤ)) : ℝ)+(count A (u+(L:ℤ)) (u+(N:ℤ)) : ℝ) := by
          exact_mod_cast hcount
        have hsplit : ((N-L:ℕ):ℝ)+(L:ℝ) = N := by exact_mod_cast Nat.sub_add_cancel hLN
        have hδsplit := congrArg (fun x : ℝ => δ*x) hsplit
        nlinarith only [hlocal,htail,hcountR,hδsplit]
      · have hlen := count_le_length A (show u ≤ u+(N:ℤ) by omega)
        have hlen' : (count A u (u+(N:ℤ)) : ℤ) ≤ N := by omega
        have hlenR : (count A u (u+(N:ℤ)) : ℝ) ≤ N := by exact_mod_cast hlen'
        have hNB : (N:ℝ) ≤ B := by exact_mod_cast (show N ≤ B by omega)
        have hmul : 0 ≤ δ*(N:ℝ) := mul_nonneg hδ (Nat.cast_nonneg N)
        linarith only [hlenR,hNB,hmul]
    · have htail := ih (N-1) (by omega) (u+1)
      have hjoin : (u+1)+((N-1:ℕ):ℤ) = u+(N:ℤ) := by omega
      rw [hjoin] at htail
      have hcount := count_add A (show u ≤ u+1 by omega)
        (show u+1 ≤ u+(N:ℤ) by omega)
      rw [count_unit,if_neg hu,zero_add] at hcount
      have hsplit : ((N-1:ℕ):ℝ)+1 = N := by exact_mod_cast Nat.sub_add_cancel (show 1 ≤ N by omega)
      rw [hcount]
      nlinarith only [htail,hsplit,hδ]

theorem local_block_uniform_upper (A : Set ℤ) (δ : ℝ) (hδ : 0 ≤ δ) (B : ℕ)
    (hblocks : ∀ t ∈ A, ∃ L : ℕ, 0 < L ∧ L ≤ B ∧
      (count A t (t+(L:ℤ)) : ℝ) ≤ δ*(L:ℝ)) :
    ∀ u v : ℤ, u ≤ v → (count A u v : ℝ) ≤ δ*(v-u)+(B:ℝ) := by
  intro u v huv
  have hh := local_block_upper A δ hδ B hblocks (v-u).toNat u
  have hcast : ((v-u).toNat:ℤ) = v-u := Int.toNat_of_nonneg (by omega)
  have hcastR : ((v-u).toNat:ℝ) = (v:ℝ)-(u:ℝ) := by exact_mod_cast hcast
  simpa only [hcast,hcastR,add_sub_cancel] using hh

noncomputable def densitySeq (A : Set ℤ) (N : ℕ) : ℝ :=
  (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1)

noncomputable def upperDensity (A : Set ℤ) : ℝ := limsup (densitySeq A) atTop

noncomputable def lowerDensity (A : Set ℤ) : ℝ := liminf (densitySeq A) atTop

theorem densitySeq_nonneg (A : Set ℤ) (N : ℕ) : 0 ≤ densitySeq A N := by
  unfold densitySeq
  positivity

theorem densitySeq_le_one (A : Set ℤ) (N : ℕ) : densitySeq A N ≤ 1 := by
  have hh := count_le_length A (show -(N:ℤ) ≤ (N:ℤ)+1 by omega)
  have hh' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) ≤ 2*(N:ℝ)+1 := by
    have hh'' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) ≤ ((N:ℝ)+1)-(-(N:ℝ)) := by
      exact_mod_cast hh
    linarith only [hh'']
  unfold densitySeq
  apply (div_le_one (by positivity : 0 < 2*(N:ℝ)+1)).mpr
  exact hh'

theorem densitySeq_bounded_below (A : Set ℤ) :
    atTop.IsBoundedUnder (· ≥ ·) (densitySeq A) := by
  refine ⟨0,?_⟩
  change ∀ᶠ N : ℕ in atTop, 0 ≤ densitySeq A N
  exact Eventually.of_forall (densitySeq_nonneg A)

theorem densitySeq_bounded_above (A : Set ℤ) :
    atTop.IsBoundedUnder (· ≤ ·) (densitySeq A) := by
  refine ⟨1,?_⟩
  change ∀ᶠ N : ℕ in atTop, densitySeq A N ≤ 1
  exact Eventually.of_forall (densitySeq_le_one A)

theorem density_error_tendsto (C : ℝ) :
    Tendsto (fun N : ℕ => C/(2*(N:ℝ)+1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => 2*N+1) atTop atTop :=
    tendsto_atTop_mono (fun N => by omega : ∀ N : ℕ, N ≤ 2*N+1) tendsto_id
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat C).comp ht

/-- A uniform finite-interval upper bound implies the asserted upper density. -/
theorem uniform_count_upper (A : Set ℤ) (δ C : ℝ)
    (h : ∀ u v : ℤ, u ≤ v → (count A u v : ℝ) ≤ δ*(v-u)+C) :
    upperDensity A ≤ δ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.limsup_le_of_le (densitySeq_bounded_below A).isCoboundedUnder_le
  have he := (density_error_tendsto C).eventually (gt_mem_nhds hε)
  filter_upwards [he] with N hN
  have hn : 0 < 2*(N:ℝ)+1 := by positivity
  have hh := h (-(N:ℤ)) ((N:ℤ)+1) (by omega)
  have hh' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) ≤ δ*(2*(N:ℝ)+1)+C := by
    push_cast at hh
    nlinarith only [hh]
  change (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1) ≤ δ+ε
  rw [div_le_iff₀ hn]
  have he' := (div_lt_iff₀ hn).mp hN
  nlinarith only [hh',he']

/-- The corresponding lower bound is used for coverings. -/
theorem uniform_count_lower (A : Set ℤ) (δ C : ℝ)
    (h : ∀ u v : ℤ, u ≤ v → δ*(v-u)-C ≤ (count A u v : ℝ)) :
    δ ≤ lowerDensity A := by
  apply le_of_forall_lt_imp_le_of_dense
  intro y hy
  have hε : 0 < δ-y := by linarith
  apply Filter.le_liminf_of_le (densitySeq_bounded_above A).isCoboundedUnder_ge
  have he := (density_error_tendsto C).eventually (gt_mem_nhds hε)
  filter_upwards [he] with N hN
  have hn : 0 < 2*(N:ℝ)+1 := by positivity
  have hh := h (-(N:ℤ)) ((N:ℤ)+1) (by omega)
  have hh' : δ*(2*(N:ℝ)+1)-C ≤ (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) := by
    push_cast at hh
    nlinarith only [hh]
  change y ≤ (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1)
  rw [le_div_iff₀ hn]
  have he' := (div_lt_iff₀ hn).mp hN
  nlinarith only [hh',he']

def IsPeriodic (A : Set ℤ) (P : ℤ) : Prop := ∀ t, t+P ∈ A ↔ t ∈ A

theorem periodic_mod_iff {A : Set ℤ} {P : ℤ} (h : IsPeriodic A P) (t : ℤ) :
    t%P ∈ A ↔ t ∈ A := by
  have hf : Function.Periodic (fun t => t ∈ A) P := fun t => propext (h t)
  have hh : (t-(t/P)*P ∈ A) = (t ∈ A) := by
    simpa using hf.sub_int_mul_eq (x := t) (t/P)
  have he : t-(t/P)*P = t%P := by
    have he' := Int.emod_add_mul_ediv t P
    nlinarith only [he']
  rw [he] at hh
  exact iff_of_eq hh

/-- Every full period has exactly the same number of centers, including periods
beginning at negative integers. -/
theorem count_period {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P) (u : ℤ) :
    count A u (u+P) = count A 0 P := by
  classical
  have himage0 := Int.image_Ico_emod u P (le_of_lt hP)
  have hinj : Set.InjOn (fun t : ℤ => t%P) (Finset.Ico u (u+P) : Set ℤ) := by
    apply Finset.card_image_iff.mp
    rw [himage0,Int.card_Ico,Int.card_Ico]
    congr 1
    ring
  have himage : (occupied A u (u+P)).image (fun t => t%P) = occupied A 0 P := by
    ext t
    constructor
    · intro ht
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨_,_,hvA⟩ := mem_occupied.mp hv
      exact mem_occupied.mpr ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hP,
        (periodic_mod_iff hA v).mpr hvA⟩
    · intro ht
      obtain ⟨ht0,htP,htA⟩ := mem_occupied.mp ht
      have htI : t ∈ (Finset.Ico u (u+P)).image (fun t => t%P) := by
        rw [himage0]
        exact Finset.mem_Ico.mpr ⟨ht0,htP⟩
      obtain ⟨v,hv,hvt⟩ := Finset.mem_image.mp htI
      refine Finset.mem_image.mpr ⟨v,?_,hvt⟩
      obtain ⟨hvu,hvP⟩ := Finset.mem_Ico.mp hv
      refine mem_occupied.mpr ⟨hvu,hvP,?_⟩
      apply (periodic_mod_iff hA v).mp
      rwa [hvt]
  unfold count
  rw [←himage]
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  exact hinj (Finset.mem_Ico.mpr ⟨(mem_occupied.mp hx).1,(mem_occupied.mp hx).2.1⟩)
    (Finset.mem_Ico.mpr ⟨(mem_occupied.mp hy).1,(mem_occupied.mp hy).2.1⟩) he

theorem count_periods {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P)
    (u : ℤ) (q : ℕ) : count A u (u+(q:ℤ)*P) = q*count A 0 P := by
  induction q with
  | zero => simp
  | succ q ih =>
    have he : u+((q+1:ℕ):ℤ)*P = (u+(q:ℤ)*P)+P := by push_cast; ring
    have huq : u ≤ u+(q:ℤ)*P := by
      have hh : 0 ≤ (q:ℤ)*P := mul_nonneg (Int.natCast_nonneg q) (le_of_lt hP)
      omega
    rw [he,count_add A huq (by omega),ih,count_period hP hA]
    ring

/-- A periodic set differs from its period average by at most one period in
every finite integer interval. -/
theorem periodic_interval_bounds {A : Set ℤ} {P : ℤ}
    (hP : 0 < P) (hA : IsPeriodic A P) (u v : ℤ) (huv : u ≤ v) :
    (count A 0 P : ℝ)/(P:ℝ)*(v-u)-(P:ℝ) ≤ (count A u v : ℝ) ∧
    (count A u v : ℝ) ≤ (count A 0 P : ℝ)/(P:ℝ)*(v-u)+(P:ℝ) := by
  let q : ℕ := ((v-u)/P).toNat
  have hq0 : 0 ≤ (v-u)/P := Int.ediv_nonneg (by omega) (le_of_lt hP)
  have hq : (q:ℤ) = (v-u)/P := Int.toNat_of_nonneg hq0
  have hrem := Int.emod_nonneg (v-u) (ne_of_gt hP)
  have hremP := Int.emod_lt_of_pos (v-u) hP
  have hdiv := Int.emod_add_mul_ediv (v-u) P
  have hlo : u+(q:ℤ)*P ≤ v := by rw [hq]; nlinarith only [hrem,hdiv]
  have hhi : v ≤ u+((q+1:ℕ):ℤ)*P := by
    push_cast
    rw [hq]
    nlinarith only [hremP,hdiv]
  have hclo := count_mono A (le_refl u) hlo
  have hchi := count_mono A (le_refl u) hhi
  rw [count_periods hP hA u q] at hclo
  rw [count_periods hP hA u (q+1)] at hchi
  have hcloR : (q:ℝ)*(count A 0 P : ℝ) ≤ (count A u v : ℝ) := by exact_mod_cast hclo
  have hchiR : ((q:ℝ)+1)*(count A 0 P : ℝ) ≥ (count A u v : ℝ) := by exact_mod_cast hchi
  have hloInt : (q:ℤ)*P ≤ v-u := by omega
  have hhiInt : v-u ≤ ((q:ℤ)+1)*P := by push_cast at hhi; omega
  have hloR : (q:ℝ)*(P:ℝ) ≤ (v:ℝ)-(u:ℝ) := by exact_mod_cast hloInt
  have hhiR : (v:ℝ)-(u:ℝ) ≤ ((q:ℝ)+1)*(P:ℝ) := by exact_mod_cast hhiInt
  have hPR : (0:ℝ) < P := by exact_mod_cast hP
  have hCP : (count A 0 P : ℝ) ≤ P := by
    have hCP' : (count A 0 P : ℤ) ≤ P := by simpa only [sub_zero] using count_le_length A (le_of_lt hP)
    exact_mod_cast hCP'
  let δ : ℝ := (count A 0 P : ℝ)/(P:ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδP : δ*(P:ℝ) = (count A 0 P : ℝ) := by
    dsimp [δ]
    exact div_mul_cancel₀ _ (ne_of_gt hPR)
  have hδq := congrArg (fun x : ℝ => (q:ℝ)*x) hδP
  have hlow := mul_le_mul_of_nonneg_left hloR hδ
  have hhigh := mul_le_mul_of_nonneg_left hhiR hδ
  constructor <;> nlinarith only [hcloR,hchiR,hCP,hδq,hδP,hlow,hhigh]

/-- Matching interval bounds give an actual density limit. -/
theorem uniform_count_tendsto (A : Set ℤ) (δ C : ℝ)
    (h : ∀ u v : ℤ, u ≤ v →
      δ*(v-u)-C ≤ (count A u v : ℝ) ∧ (count A u v : ℝ) ≤ δ*(v-u)+C) :
    Tendsto (densitySeq A) atTop (𝓝 δ) := by
  apply (tendsto_iff_norm_sub_tendsto_zero (f := densitySeq A) (b := δ)).mpr
  apply squeeze_zero (g := fun N : ℕ => C/(2*(N:ℝ)+1)) (fun N => norm_nonneg _)
  · intro N
    have hn : 0 < 2*(N:ℝ)+1 := by positivity
    obtain ⟨hlo,hhi⟩ := h (-(N:ℤ)) ((N:ℤ)+1) (by omega)
    have hlo' : δ*(2*(N:ℝ)+1)-C ≤ (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) := by
      push_cast at hlo
      nlinarith only [hlo]
    have hhi' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) ≤ δ*(2*(N:ℝ)+1)+C := by
      push_cast at hhi
      nlinarith only [hhi]
    rw [Real.norm_eq_abs,abs_le]
    unfold densitySeq
    have hlo'' : δ-C/(2*(N:ℝ)+1) ≤
        (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1) := by
      simpa only [sub_div,mul_div_cancel_right₀ _ (ne_of_gt hn)] using
        (div_le_div_iff_of_pos_right hn).mpr hlo'
    have hhi'' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1) ≤
        δ+C/(2*(N:ℝ)+1) := by
      simpa only [add_div,mul_div_cancel_right₀ _ (ne_of_gt hn)] using
        (div_le_div_iff_of_pos_right hn).mpr hhi'
    constructor <;> linarith only [hlo'',hhi'']
  · exact density_error_tendsto C

theorem periodic_density {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P) :
    Tendsto (densitySeq A) atTop (𝓝 ((count A 0 P : ℝ)/(P:ℝ))) := by
  exact uniform_count_tendsto A _ P (periodic_interval_bounds hP hA)

theorem periodic_upperDensity {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P) :
    upperDensity A = (count A 0 P : ℝ)/(P:ℝ) :=
  (periodic_density hP hA).limsup_eq

theorem periodic_lowerDensity {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P) :
    lowerDensity A = (count A 0 P : ℝ)/(P:ℝ) :=
  (periodic_density hP hA).liminf_eq

end NonmixedGap

-- ===== lean/Conjectures/NonmixedGap.lean =====

/-! Two nonmixed gaps: integer geometry and exact packing bounds. -/

namespace NonmixedGap

def Avoids (A : Set ℤ) (a b k m : ℤ) : Prop :=
  ∀ t ∈ A, ∀ i j : ℤ, 0 ≤ i → i ≤ k → 0 ≤ j → j ≤ m → 0 < i+j →
    t + (i*a+j*b) ∉ A

theorem avoids_swap {A : Set ℤ} {a b k m : ℤ}
    (h : Avoids A a b k m) : Avoids A b a m k := by
  intro t ht i j hi hik hj hjm hij
  simpa [add_comm, mul_comm] using h t ht j i hj hjm hi hik (by omega)

theorem avoids_translate {A : Set ℤ} {a b k m c : ℤ}
    (h : Avoids A a b k m) : Avoids {t | c+t ∈ A} a b k m := by
  intro t ht i j hi hik hj hjm hij
  simpa [add_assoc] using h (c+t) ht i j hi hik hj hjm hij

/-- The three possible ordered-lift displacements. Equal heights are allowed,
including the two copies of the anchored site at the ends of the path. -/
theorem displacement_cases {A : Set ℤ} {a b k m u v t t' : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hA : Avoids A a b k m) (ht : t ∈ A) (ht' : t' ∈ A)
    (ht0 : 0 ≤ t) (htn : t < (k+1)*a+m*b)
    (ht'0 : 0 ≤ t') (ht'n : t' < (k+1)*a+m*b)
    (heq : t' = t+a*u-b*v) (hw : 0 ≤ m*u+k*v)
    (hne : u ≠ 0 ∨ v ≠ 0) :
    (1 ≤ u ∧ 1 ≤ v) ∨
    (k+1 ≤ u ∧ 1-m ≤ v ∧ v ≤ 0) ∨
    (m+1 ≤ v ∧ -k ≤ u ∧ u ≤ 0) := by
  by_cases hv : v ≤ 0
  · have hu : 0 < u := by
      by_contra hn
      have hu0 : u ≤ 0 := by omega
      have hmu : m*u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hu0
      have hkv : k*v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hv
      have hmu0 : m*u = 0 := by omega
      have hkv0 : k*v = 0 := by omega
      have hu0' : u = 0 := (mul_eq_zero.mp hmu0).resolve_left (by omega)
      have hv0 : v = 0 := (mul_eq_zero.mp hkv0).resolve_left (by omega)
      omega
    have huk : k+1 ≤ u := by
      by_contra hn
      have huk' : u ≤ k := by omega
      have hmuk : m*u ≤ m*k := mul_le_mul_of_nonneg_left huk' (by omega)
      have hvm : -v ≤ m := by nlinarith
      have hex : t+(u*a+(-v)*b) ∈ A := by
        convert ht' using 1; nlinarith only [heq]
      exact hA t ht u (-v) (by omega) huk' (by omega) hvm (by omega) hex
    have hvm : 1-m ≤ v := by
      by_contra hn
      have hvm' : v ≤ -m := by omega
      have hau := mul_le_mul_of_nonneg_left huk (le_of_lt ha)
      have hbv := mul_le_mul_of_nonneg_left hvm' (le_of_lt hb)
      nlinarith only [heq, ht0, ht'n, hau, hbv]
    exact Or.inr (Or.inl ⟨huk,hvm,hv⟩)
  · by_cases hu : u ≤ 0
    · have hvp : 0 < v := by omega
      have hvm : m+1 ≤ v := by
        by_contra hn
        have hvm' : v ≤ m := by omega
        have hkvm : k*v ≤ k*m := mul_le_mul_of_nonneg_left hvm' (by omega)
        have huk : -u ≤ k := by nlinarith
        have hex : t'+((-u)*a+v*b) ∈ A := by
          convert ht using 1; nlinarith only [heq]
        exact hA t' ht' (-u) v (by omega) huk (by omega) hvm' (by omega) hex
      have huk : -k ≤ u := by
        by_contra hn
        have huk' : u ≤ -k-1 := by omega
        have hau := mul_le_mul_of_nonneg_left huk' (le_of_lt ha)
        have hbv := mul_le_mul_of_nonneg_left hvm (le_of_lt hb)
        nlinarith only [heq, ht'0, htn, hau, hbv, hb]
      exact Or.inr (Or.inr ⟨hvm,huk,hu⟩)
    · exact Or.inl ⟨by omega,by omega⟩

/-- The signed excess of a step: one for a nonpositive first coordinate,
minus one for a nonpositive second coordinate. -/
def stepExcess (u v : ℤ) : ℤ :=
  (if u ≤ 0 then 1 else 0) - (if v ≤ 0 then 1 else 0)

/-- The local inequalities sum directly to both interval counts. -/
theorem displacement_bounds {A : Set ℤ} {a b k m u v t t' : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hA : Avoids A a b k m) (ht : t ∈ A) (ht' : t' ∈ A)
    (ht0 : 0 ≤ t) (htn : t < (k+1)*a+m*b)
    (ht'0 : 0 ≤ t') (ht'n : t' < (k+1)*a+m*b)
    (heq : t' = t+a*u-b*v) (hw : 0 ≤ m*u+k*v)
    (hne : u ≠ 0 ∨ v ≠ 0) :
    0 < m*u+k*v ∧
    1+m*stepExcess u v ≤ v ∧
    (if t < k*a+(m+1)*b then 1 else 0) - k*stepExcess u v ≤ u := by
  rcases displacement_cases ha hb hk hm hA ht ht' ht0 htn ht'0 ht'n heq hw hne
      with ⟨hu,hv⟩ | ⟨hu,hv,hv0⟩ | ⟨hv,hu,hu0⟩
  · have hs : stepExcess u v = 0 := by simp [stepExcess,show ¬u ≤ 0 by omega,
        show ¬v ≤ 0 by omega]
    rw [hs]
    have hmu := mul_le_mul_of_nonneg_left hu (le_of_lt hm)
    have hkv := mul_le_mul_of_nonneg_left hv (le_of_lt hk)
    constructor
    · nlinarith only [hmu,hkv,hm,hk]
    constructor
    · omega
    · split_ifs <;> omega
  · have hs : stepExcess u v = -1 := by
      simp [stepExcess,show ¬u ≤ 0 by omega,hv0]
    rw [hs]
    have hmu := mul_le_mul_of_nonneg_left hu (le_of_lt hm)
    have hkv := mul_le_mul_of_nonneg_left hv (le_of_lt hk)
    constructor
    · nlinarith only [hmu,hkv,hm,hk]
    constructor
    · omega
    · split_ifs <;> omega
  · have hs : stepExcess u v = 1 := by
      simp [stepExcess,hu0,show ¬v ≤ 0 by omega]
    rw [hs]
    have hmu := mul_le_mul_of_nonneg_left hu (le_of_lt hm)
    have hkv := mul_le_mul_of_nonneg_left hv (le_of_lt hk)
    constructor
    · nlinarith only [hmu,hkv,hm,hk]
    constructor
    · omega
    · split_ifs with hsmall
      · have hu' : 1-k ≤ u := by
          by_contra hn
          have hueq : u = -k := by omega
          have hbv := mul_le_mul_of_nonneg_left hv (le_of_lt hb)
          rw [hueq] at heq
          nlinarith only [heq, ht'0, hsmall, hbv]
        omega
      · omega

/-- Numerical identities underlying the two density branches. -/
theorem branch_identities (a b k m d r : ℤ)
    (heq : a-b = (k+m+1)*d+r) :
    k*a+(m+1)*b = (k+m+1)*(b+k*d)+k*r ∧
    a*(b+k*d)-b*(b+k*d+r) = d*(k*a+(m+1)*b) ∧
    (b+k*d)*((k+1)*a+m*b)-(b+(k+1)*d)*(k*a+(m+1)*b) = b*r ∧
    (a-m*(d+1))*(k*a+(m+1)*b) -
      (a-(m+1)*(d+1))*((k+1)*a+m*b) = a*(k+m+1-r) := by
  have ha : a = b+(k+m+1)*d+r := by omega
  subst a
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Exchanging the gap lengths exchanges the two nonzero remainder branches. -/
theorem swap_remainder (a b k m d r : ℤ)
    (heq : a-b = (k+m+1)*d+r) :
    b-a = (m+k+1)*(-d-1)+(m+k+1-r) := by
  nlinarith only [heq]

def height (a b : ℤ) (p : ℤ × ℤ) : ℤ := a*p.1-b*p.2

def weight (k m : ℤ) (p : ℤ × ℤ) : ℤ := m*p.1+k*p.2

def normalizedLift (a b k m U V t : ℤ) : ℤ × ℤ :=
  let q := ((m*U-k*V)*t)/(k*a+m*b)
  (U*t-q*b, -V*t-q*a)

theorem normalizedLift_height (a b k m U V t : ℤ)
    (hbez : U*a+V*b=1) : height a b (normalizedLift a b k m U V t) = t := by
  unfold height normalizedLift
  dsimp
  calc
    _ = (U*a+V*b)*t := by ring
    _ = t := by rw [hbez]; ring

theorem normalizedLift_weight (a b k m U V t : ℤ) :
    weight k m (normalizedLift a b k m U V t) = ((m*U-k*V)*t)%(k*a+m*b) := by
  unfold weight normalizedLift
  dsimp
  have hh := Int.emod_add_mul_ediv ((m*U-k*V)*t) (k*a+m*b)
  calc
    _ = (m*U-k*V)*t - (k*a+m*b)*(((m*U-k*V)*t)/(k*a+m*b)) := by ring
    _ = ((m*U-k*V)*t)%(k*a+m*b) := by omega

@[simp] theorem normalizedLift_zero (a b k m U V : ℤ) :
    normalizedLift a b k m U V 0 = (0,0) := by simp [normalizedLift]

theorem normalizedLift_injective (a b k m U V : ℤ) (hbez : U*a+V*b=1) :
    Function.Injective (normalizedLift a b k m U V) := by
  intro t t' h
  have hh := congrArg (height a b) h
  simpa only [normalizedLift_height a b k m U V _ hbez] using hh

def GoodPoint (A : Set ℤ) (a b k m : ℤ) (p : ℤ × ℤ) : Prop :=
  height a b p ∈ A ∧ 0 ≤ height a b p ∧ height a b p < (k+1)*a+m*b ∧
    0 ≤ weight k m p ∧ weight k m p < k*a+m*b

theorem lift_good {A : Set ℤ} {a b k m U V t : ℤ}
    (hD : 0 < k*a+m*b) (hbez : U*a+V*b=1)
    (ht : t ∈ A) (ht0 : 0 ≤ t) (htn : t < (k+1)*a+m*b) :
    GoodPoint A a b k m (normalizedLift a b k m U V t) := by
  unfold GoodPoint
  rw [normalizedLift_height _ _ _ _ _ _ _ hbez, normalizedLift_weight]
  exact ⟨ht,ht0,htn,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hD⟩

theorem ordered_points_strict {A : Set ℤ} {a b k m : ℤ} {p q : ℤ × ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hA : Avoids A a b k m) (hp : GoodPoint A a b k m p)
    (hq : GoodPoint A a b k m q) (hpq : p ≠ q)
    (hw : weight k m p ≤ weight k m q) : weight k m p < weight k m q := by
  obtain ⟨ht,ht0,htn,_,_⟩ := hp
  obtain ⟨ht',ht'0,ht'n,_,_⟩ := hq
  have hdiff : 0 ≤ m*(q.1-p.1)+k*(q.2-p.2) := by
    unfold weight at hw
    nlinarith only [hw]
  have hne : q.1-p.1 ≠ 0 ∨ q.2-p.2 ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hpq
    exact Prod.ext (by omega) (by omega)
  have hh := (displacement_bounds ha hb hk hm hA ht ht' ht0 htn ht'0 ht'n
    (by unfold height; ring) hdiff hne).1
  unfold weight
  nlinarith only [hh]

/-- Sum the local inequalities along any strictly weight-ordered lift path.
The final endpoint is `(b,a)` and is not counted as a new center. -/
theorem path_count_bounds {A : Set ℤ} {a b k m : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hA : Avoids A a b k m) (hzero : 0 ∈ A)
    (p : ℤ × ℤ) (l : List (ℤ × ℤ))
    (hp : GoodPoint A a b k m p)
    (hl : ∀ q ∈ l, GoodPoint A a b k m q)
    (hord : (p::l).Pairwise (fun p q => weight k m p < weight k m q)) :
    ∃ z : ℤ,
      ((p::l).map (fun q => if height a b q < k*a+(m+1)*b then (1:ℤ) else 0)).sum
        ≤ b-p.1+k*z ∧
      ((p::l).length : ℤ) ≤ a-p.2-m*z := by
  induction l generalizing p with
  | nil =>
    obtain ⟨ht,ht0,htn,hwp,hwpD⟩ := hp
    have hn2 : 0 < (k+1)*a+m*b := by positivity
    have hw : 0 ≤ m*(b-p.1)+k*(a-p.2) := by
      unfold weight at hwpD
      nlinarith only [hwpD]
    have hne : b-p.1 ≠ 0 ∨ a-p.2 ≠ 0 := by
      by_contra hn
      push Not at hn
      unfold weight at hwpD
      have h1 : p.1 = b := by omega
      have h2 : p.2 = a := by omega
      rw [h1,h2] at hwpD
      nlinarith only [hwpD]
    obtain ⟨_,hv,hu⟩ := displacement_bounds ha hb hk hm hA ht hzero ht0 htn
      (by omega) hn2 (by unfold height; ring) hw hne
    refine ⟨stepExcess (b-p.1) (a-p.2),?_,?_⟩
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      omega
    · simp only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
      omega
  | cons q qs ih =>
    have hq := hl q (by simp)
    have hqs : ∀ r ∈ qs, GoodPoint A a b k m r := by
      intro r hr
      exact hl r (by simp [hr])
    obtain ⟨hpq,hrest⟩ := List.pairwise_cons.mp hord
    obtain ⟨z,hx,hy⟩ := ih q hq hqs hrest
    obtain ⟨ht,ht0,htn,_,_⟩ := hp
    obtain ⟨ht',ht'0,ht'n,_,_⟩ := hq
    have hwq := hpq q (by simp)
    have hw : 0 ≤ m*(q.1-p.1)+k*(q.2-p.2) := by
      unfold weight at hwq
      nlinarith only [hwq]
    have hne : q.1-p.1 ≠ 0 ∨ q.2-p.2 ≠ 0 := by
      by_contra hn
      push Not at hn
      unfold weight at hwq
      have h1 : q.1 = p.1 := by omega
      have h2 : q.2 = p.2 := by omega
      rw [h1,h2] at hwq
      exact lt_irrefl _ hwq
    obtain ⟨_,hv,hu⟩ := displacement_bounds ha hb hk hm hA ht ht' ht0 htn ht'0 ht'n
      (by unfold height; ring) hw hne
    refine ⟨stepExcess (q.1-p.1) (q.2-p.2)+z,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons]
      simp only [List.map_cons,List.sum_cons] at hx
      nlinarith only [hu,hx]
    · simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hy ⊢
      nlinarith only [hv,hy]

theorem exists_sorted_by {α : Type*} (l : List α) (f : α → ℤ) :
    ∃ l' : List α, l'.Perm l ∧ l'.Pairwise (fun x y => f x ≤ f y) := by
  let cmp := fun x y => decide (f x ≤ f y)
  refine ⟨l.mergeSort cmp,List.mergeSort_perm _ _,?_⟩
  have htrans : ∀ x y z, cmp x y → cmp y z → cmp x z := by
    intro x y z hxy hyz
    simp only [cmp,decide_eq_true_eq] at hxy hyz ⊢
    omega
  have htotal : ∀ x y, cmp x y || cmp y x := by
    intro x y
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    omega
  simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort htrans htotal l

/-- The finite anchored counting lemma. There is no restriction on the number
of centers or on the sizes of the four parameters. -/
theorem finite_counting {A : Set ℤ} {a b k m U V : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hbez : U*a+V*b=1) (hA : Avoids A a b k m)
    (F : Finset ℤ) (hzero : 0 ∈ F)
    (hF : ∀ t ∈ F, t ∈ A ∧ 0 ≤ t ∧ t < (k+1)*a+m*b) :
    ∃ z : ℤ, ((F.filter (· < k*a+(m+1)*b)).card : ℤ) ≤ b+k*z ∧
      (F.card : ℤ) ≤ a-m*z := by
  classical
  let lift := normalizedLift a b k m U V
  have hD : 0 < k*a+m*b := by positivity
  have hlift : ∀ t ∈ F, GoodPoint A a b k m (lift t) := by
    intro t ht
    obtain ⟨htA,ht0,htn⟩ := hF t ht
    exact lift_good hD hbez htA ht0 htn
  obtain ⟨l,hperm,hord⟩ := exists_sorted_by (F.erase 0).toList (weight k m ∘ lift)
  have hlmem : ∀ t, t ∈ l ↔ t ≠ 0 ∧ t ∈ F := by
    intro t
    rw [hperm.mem_iff,Finset.mem_toList,Finset.mem_erase]
  have hlnodup : l.Nodup := hperm.nodup_iff.mpr (F.erase 0).nodup_toList
  have hnodup : (0::l).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨by simp [hlmem],hlnodup⟩
  have hmem : ∀ t, t ∈ (0::l) ↔ t ∈ F := by
    intro t
    simp only [List.mem_cons,hlmem]
    by_cases ht : t=0
    · subst t; simp [hzero]
    · simp [ht]
  have hfin : (0::l).toFinset = F := by ext t; simpa using hmem t
  have hlength : (0::l).length = F.card := by
    rw [←hfin,List.toFinset_card_of_nodup hnodup]
  have hlistgood : ∀ p ∈ (0::l).map lift, GoodPoint A a b k m p := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact hlift t ((hmem t).mp ht)
  have hle : ((0::l).map lift).Pairwise (fun p q => weight k m p ≤ weight k m q) := by
    rw [List.pairwise_map]
    apply List.pairwise_cons.mpr
    refine ⟨?_,hord⟩
    intro t ht
    have hh := (hlift t ((hlmem t).mp ht).2).2.2.2.1
    simpa only [lift,normalizedLift_zero,weight,Int.mul_zero,add_zero] using hh
  have hmapnodup := hnodup.map (normalizedLift_injective a b k m U V hbez)
  have hstrict : ((0::l).map lift).Pairwise (fun p q => weight k m p < weight k m q) := by
    apply (hle.and hmapnodup).imp_of_mem
    intro p q hp hq hrel
    exact ordered_points_strict ha hb hk hm hA (hlistgood p hp) (hlistgood q hq)
      hrel.2 hrel.1
  have hzeroA := (hF 0 hzero).1
  have hp : GoodPoint A a b k m (0,0) := by
    simpa only [lift,normalizedLift_zero] using hlift 0 hzero
  have hrest : ∀ q ∈ l.map lift, GoodPoint A a b k m q := by
    intro q hq
    exact hlistgood q (by simp only [List.map_cons,List.mem_cons]; exact Or.inr hq)
  have hstrict' : ((0,0)::l.map lift).Pairwise (fun p q => weight k m p < weight k m q) := by
    simpa only [List.map_cons,lift,normalizedLift_zero] using hstrict
  obtain ⟨z,hx,hy⟩ := path_count_bounds ha hb hk hm hA hzeroA (0,0) (l.map lift)
    hp hrest hstrict'
  refine ⟨z,?_,?_⟩
  · have hsum : (((0::l).map lift).map
        (fun q => if height a b q < k*a+(m+1)*b then (1:ℤ) else 0)).sum =
        ((F.filter (· < k*a+(m+1)*b)).card : ℤ) := by
      calc
        _ = ((0::l).map (fun t => if t < k*a+(m+1)*b then (1:ℤ) else 0)).sum := by
          congr 1
          rw [List.map_map]
          apply List.map_congr_left
          intro t ht
          dsimp [lift]
          rw [normalizedLift_height _ _ _ _ _ _ _ hbez]
        _ = _ := by
          rw [←List.sum_toFinset _ hnodup,hfin]
          exact Finset.sum_boole (fun t : ℤ => t < k*a+(m+1)*b) F
    have hx' : (((0::l).map lift).map
        (fun q => if height a b q < k*a+(m+1)*b then (1:ℤ) else 0)).sum ≤ b+k*z := by
      simpa only [List.map_cons,lift,normalizedLift_zero,Prod.fst,sub_zero] using hx
    rw [hsum] at hx'
    exact hx'
  · have hlen' : ((0,0)::l.map lift).length = F.card := by
      simpa only [List.length_cons,List.length_map] using hlength
    simpa only [hlen',Prod.snd,sub_zero] using hy

/-- The paper's two interval counts, for arbitrary anchored avoiding sets. -/
theorem interval_counting {A : Set ℤ} {a b k m U V : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (hab : b ≤ a)
    (hbez : U*a+V*b=1) (hA : Avoids A a b k m) (hzero : 0 ∈ A) :
    ∃ z : ℤ,
      ((occupied A 0 (k*a+(m+1)*b)).card : ℤ) ≤ b+k*z ∧
      ((occupied A 0 ((k+1)*a+m*b)).card : ℤ) ≤ a-m*z := by
  classical
  have hlen : k*a+(m+1)*b ≤ (k+1)*a+m*b := by nlinarith only [hab]
  let F := occupied A 0 ((k+1)*a+m*b)
  have hz : 0 ∈ F := by
    change 0 ∈ occupied _ _ _
    rw [mem_occupied]
    exact ⟨by omega,by positivity,hzero⟩
  have hF : ∀ t ∈ F, t ∈ A ∧ 0 ≤ t ∧ t < (k+1)*a+m*b := by
    intro t ht
    have hh := mem_occupied.mp ht
    exact ⟨hh.2.2,hh.1,hh.2.1⟩
  obtain ⟨z,hx,hy⟩ := finite_counting ha hb hk hm hbez hA F hz hF
  have hfilt : F.filter (· < k*a+(m+1)*b) = occupied A 0 (k*a+(m+1)*b) := by
    ext t
    simp only [Finset.mem_filter,F,mem_occupied]
    constructor
    · rintro ⟨⟨ht0,ht2,htA⟩,ht1⟩
      exact ⟨ht0,ht1,htA⟩
    · rintro ⟨ht0,ht1,htA⟩
      exact ⟨⟨ht0,lt_of_lt_of_le ht1 hlen,htA⟩,ht1⟩
  exact ⟨z,by simpa only [hfilt] using hx,hy⟩

end NonmixedGap

-- ===== lean/Conjectures/NonmixedGapBounds.lean =====

namespace NonmixedGap

def numerator (a b k m d r : ℤ) : ℤ :=
  if r ≤ m then b+k*d else a-m*(d+1)

def denominator (a b k m r : ℤ) : ℤ :=
  if r ≤ m then k*a+(m+1)*b else (k+1)*a+m*b

noncomputable def densityValue (a b k m d r : ℤ) : ℝ :=
  (numerator a b k m d r : ℝ)/(denominator a b k m r : ℝ)

theorem denominator_pos {a b k m r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) :
    0 < denominator a b k m r := by
  unfold denominator
  split_ifs <;> positivity

theorem numerator_pos {a b k m d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (heq : a-b=(k+m+1)*d+r) (hr0 : 0 ≤ r) (hrs : r < k+m+1) :
    0 < numerator a b k m d r := by
  unfold numerator
  split_ifs with hrm
  · by_cases hd : 0 ≤ d
    · have hkd : 0 ≤ k*d := mul_nonneg (le_of_lt hk) hd
      omega
    · have hd' : d ≤ -1 := by omega
      have hmd := mul_le_mul_of_nonneg_left hd' (show 0 ≤ m+1 by omega)
      nlinarith only [heq,ha,hrm,hmd]
  · by_cases hd : 0 ≤ d
    · have hkd : 0 ≤ (k+1)*d := mul_nonneg (by omega) hd
      nlinarith only [heq,hb,hrm,hkd]
    · have hmd : m*(d+1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega

theorem densityValue_nonneg {a b k m d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (heq : a-b=(k+m+1)*d+r) (hr0 : 0 ≤ r) (hrs : r < k+m+1) :
    0 ≤ densityValue a b k m d r := by
  unfold densityValue
  have hp := numerator_pos ha hb hk hm heq hr0 hrs
  have hq := denominator_pos (r:=r) ha hb hk hm
  positivity

/-- The two counting inequalities imply one of the exact rational block bounds. -/
theorem counts_choose_block {a b k m d r J C z : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (heq : a-b=(k+m+1)*d+r) (hr0 : 0 ≤ r) (hrs : r < k+m+1)
    (hJ : J ≤ b+k*z) (hC : C ≤ a-m*z) :
    denominator a b k m r * J ≤ numerator a b k m d r * (k*a+(m+1)*b) ∨
    denominator a b k m r * C ≤ numerator a b k m d r * ((k+1)*a+m*b) := by
  have hn1 : 0 ≤ k*a+(m+1)*b := by positivity
  have hn2 : 0 ≤ (k+1)*a+m*b := by positivity
  obtain ⟨_,_,hid1,hid2⟩ := branch_identities a b k m d r heq
  by_cases hrm : r ≤ m
  · simp only [denominator,numerator,hrm,ite_true]
    by_cases hz : z ≤ d
    · left
      have hkd := mul_le_mul_of_nonneg_left hz (le_of_lt hk)
      have hh : J ≤ b+k*d := by omega
      have hmul := mul_le_mul_of_nonneg_left hh hn1
      nlinarith only [hmul]
    · right
      have hmz := mul_le_mul_of_nonneg_left (show d+1 ≤ z by omega) (le_of_lt hm)
      have hh : C ≤ b+(k+1)*d := by nlinarith only [hC,hmz,heq,hrm]
      have hmul := mul_le_mul_of_nonneg_left hh hn1
      have hbr : 0 ≤ b*r := mul_nonneg (le_of_lt hb) hr0
      nlinarith only [hmul,hid1,hbr]
  · simp only [denominator,numerator,hrm,ite_false]
    by_cases hz : d+1 ≤ z
    · right
      have hmz := mul_le_mul_of_nonneg_left hz (le_of_lt hm)
      have hh : C ≤ a-m*(d+1) := by omega
      have hmul := mul_le_mul_of_nonneg_left hh hn2
      nlinarith only [hmul]
    · left
      have hkz := mul_le_mul_of_nonneg_left (show z ≤ d by omega) (le_of_lt hk)
      have hh : J ≤ a-(m+1)*(d+1) := by nlinarith only [hJ,hkz,heq,hrm]
      have hmul := mul_le_mul_of_nonneg_left hh hn2
      have har : 0 ≤ a*(k+m+1-r) := mul_nonneg (le_of_lt ha) (by omega)
      nlinarith only [hmul,hid2,har]

theorem anchored_block {A : Set ℤ} {a b k m U V d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (hab : b ≤ a)
    (hbez : U*a+V*b=1) (heq : a-b=(k+m+1)*d+r)
    (hr0 : 0 ≤ r) (hrs : r < k+m+1)
    (hA : Avoids A a b k m) (hzero : 0 ∈ A) :
    ∃ L : ℤ, 0 < L ∧ L ≤ (k+1)*a+m*b ∧
      (count A 0 L : ℝ) ≤ densityValue a b k m d r * L := by
  obtain ⟨z,hJ,hC⟩ := interval_counting ha hb hk hm hab hbez hA hzero
  have hnum := counts_choose_block ha hb hk hm heq hr0 hrs hJ hC
  have hn : 0 < denominator a b k m r := denominator_pos ha hb hk hm
  have hnR : (0:ℝ) < denominator a b k m r := by exact_mod_cast hn
  have hquot : ∀ (L : ℤ),
      denominator a b k m r * (count A 0 L : ℤ) ≤ numerator a b k m d r * L →
      (count A 0 L : ℝ) ≤ densityValue a b k m d r * L := by
    intro L hL
    have hLR : (denominator a b k m r : ℝ)*(count A 0 L : ℝ) ≤
        (numerator a b k m d r : ℝ)*(L:ℝ) := by exact_mod_cast hL
    unfold densityValue
    rw [div_mul_eq_mul_div,le_div_iff₀ hnR]
    nlinarith only [hLR]
  rcases hnum with hshort | hlong
  · exact ⟨k*a+(m+1)*b,by positivity,by nlinarith only [hab],hquot _ hshort⟩
  · exact ⟨(k+1)*a+m*b,by positivity,le_rfl,hquot _ hlong⟩

end NonmixedGap

-- ===== lean/Conjectures/NonmixedGapPeriodic.lean =====

namespace NonmixedGap

theorem count_translate (A : Set ℤ) (c u v : ℤ) :
    count {t | c+t ∈ A} u v = count A (c+u) (c+v) := by
  classical
  unfold count
  apply Finset.card_bij (fun t _ => c+t)
  · intro t ht
    obtain ⟨htu,htv,htA⟩ := mem_occupied.mp ht
    exact mem_occupied.mpr ⟨by omega,by omega,htA⟩
  · intro t ht t' ht' he
    omega
  · intro t ht
    obtain ⟨htu,htv,htA⟩ := mem_occupied.mp ht
    refine ⟨t-c,?_,by omega⟩
    apply mem_occupied.mpr
    refine ⟨by omega,by omega,?_⟩
    change c+(t-c) ∈ A
    simpa only [add_sub_cancel] using htA

def modularWindow (P p H : ℤ) : Set ℤ := {t | (p*t)%P < H}

theorem window_periodic (P p H : ℤ) : IsPeriodic (modularWindow P p H) P := by
  intro t
  change (p*(t+P))%P < H ↔ (p*t)%P < H
  rw [mul_add,Int.add_mul_emod_self_right]

theorem inv_mul_mod {P p U V : ℤ} (hbez : U*p+V*P=1) (x : ℤ) :
    (U*((p*x)%P))%P = x%P := by
  have hunit : U*p ≡ 1 [ZMOD P] := by
    apply Int.modEq_of_dvd
    refine ⟨V,?_⟩
    nlinarith only [hbez]
  have hh := hunit.mul_right x
  change (U*((p*x)%P))%P = x%P
  calc
    _ = (U*(p*x))%P := by simp only [Int.mul_emod,Int.emod_emod]
    _ = ((U*p)*x)%P := by congr 1; ring
    _ = x%P := by simpa only [Int.ModEq,one_mul] using hh

/-- Coprime modular multiplication permutes the residue interval. -/
theorem window_count {P p H U V : ℤ} (hP : 0 < P) (hH : 0 ≤ H) (hHP : H ≤ P)
    (hbez : U*p+V*P=1) : (count (modularWindow P p H) 0 P : ℤ) = H := by
  classical
  have hcard : count (modularWindow P p H) 0 P = (Finset.Ico 0 H).card := by
    unfold count
    apply Finset.card_bij (fun t _ => (p*t)%P)
    · intro t ht
      obtain ⟨ht0,htP,htW⟩ := mem_occupied.mp ht
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (ne_of_gt hP),htW⟩
    · intro t ht t' ht' he
      obtain ⟨ht0,htP,_⟩ := mem_occupied.mp ht
      obtain ⟨ht'0,ht'P,_⟩ := mem_occupied.mp ht'
      have hh := congrArg (fun z => (U*z)%P) he
      rw [inv_mul_mod hbez,inv_mul_mod hbez,Int.emod_eq_of_lt ht0 htP,
        Int.emod_eq_of_lt ht'0 ht'P] at hh
      exact hh
    · intro r hr
      obtain ⟨hr0,hrH⟩ := Finset.mem_Ico.mp hr
      have hrP : r < P := lt_of_lt_of_le hrH hHP
      have hbez' : p*U+V*P=1 := by nlinarith only [hbez]
      have hinv : (p*((U*r)%P))%P = r := by
        rw [inv_mul_mod hbez',Int.emod_eq_of_lt hr0 hrP]
      refine ⟨(U*r)%P,?_,hinv⟩
      apply mem_occupied.mpr
      refine ⟨Int.emod_nonneg _ (ne_of_gt hP),Int.emod_lt_of_pos _ hP,?_⟩
      change (p*((U*r)%P))%P < H
      rw [hinv]
      exact hrH
  rw [hcard,Int.card_Ico_of_le 0 H hH,sub_zero]

theorem window_upperDensity {P p H U V : ℤ} (hP : 0 < P) (hH : 0 ≤ H) (hHP : H ≤ P)
    (hbez : U*p+V*P=1) : upperDensity (modularWindow P p H) = (H:ℝ)/(P:ℝ) := by
  rw [periodic_upperDensity hP (window_periodic P p H)]
  have hc := window_count hP hH hHP hbez
  have hcR : (count (modularWindow P p H) 0 P : ℝ) = H := by exact_mod_cast hc
  rw [hcR]

/-- If a forbidden step lands outside the two end windows, its two endpoints
cannot both lie in the character packing. -/
theorem window_avoids_step {P p H d t : ℤ} (hP : 0 < P)
    (hdlo : H ≤ (p*d)%P) (hdhi : (p*d)%P ≤ P-H)
    (ht : t ∈ modularWindow P p H) : t+d ∉ modularWindow P p H := by
  intro htd
  change (p*t)%P < H at ht
  change (p*(t+d))%P < H at htd
  have hx0 := Int.emod_nonneg (p*t) (ne_of_gt hP)
  have hy0 := Int.emod_nonneg (p*(t+d)) (ne_of_gt hP)
  have hd0 := Int.emod_nonneg (p*d) (ne_of_gt hP)
  have hdP := Int.emod_lt_of_pos (p*d) hP
  have hxy : (p*(t+d))%P = ((p*t)%P+(p*d)%P)%P := by
    rw [mul_add,Int.add_emod]
  have hsum : (p*t)%P+(p*d)%P < P := by omega
  rw [hxy,Int.emod_eq_of_lt (by omega) hsum] at htd
  omega

theorem gcd_dvd_residue (P p d : ℤ) : (Int.gcd p P : ℤ) ∣ (p*d)%P := by
  have hg1 := Int.gcd_dvd_left p P
  have hg2 := Int.gcd_dvd_right p P
  rw [Int.emod_def]
  exact dvd_sub (dvd_mul_of_dvd_left hg1 d) (dvd_mul_of_dvd_left hg2 ((p*d)/P))

theorem gcd_dvd_distance_numerator (P p d : ℤ) :
    (Int.gcd p P : ℤ) ∣ min ((p*d)%P) (P-(p*d)%P) := by
  have h1 := gcd_dvd_residue P p d
  have h2 := dvd_sub (Int.gcd_dvd_right p P) h1
  by_cases h : (p*d)%P ≤ P-(p*d)%P
  · rwa [min_eq_left h]
  · rwa [min_eq_right (le_of_lt (lt_of_not_ge h))]

/-- A nonprimitive character has the same density formula whenever its kernel
size divides the window length. This includes the explicit optimal character. -/
theorem window_upperDensity_of_gcd_dvd {P p H : ℤ}
    (hP : 0 < P) (hH : 0 ≤ H) (hHP : H ≤ P)
    (hgH : (Int.gcd p P : ℤ) ∣ H) :
    upperDensity (modularWindow P p H) = (H:ℝ)/(P:ℝ) := by
  have hg : 0 < Int.gcd p P := Int.gcd_pos_of_ne_zero_right p (ne_of_gt hP)
  let g : ℤ := Int.gcd p P
  have hgZ : 0 < g := by dsimp [g]; exact_mod_cast hg
  obtain ⟨p',P',hcop,hp',hP'⟩ := Int.exists_gcd_one hg
  change p = p'*g at hp'
  change P = P'*g at hP'
  obtain ⟨H',hH'⟩ := hgH
  change H = g*H' at hH'
  have hPpos : 0 < P' := by
    apply pos_of_mul_pos_left (b:=g)
    · simpa only [←hP'] using hP
    · exact le_of_lt hgZ
  have hHnonneg : 0 ≤ H' := by
    apply (mul_nonneg_iff_of_pos_left hgZ).mp
    rwa [←hH']
  have hHP' : H' ≤ P' := by
    apply (mul_le_mul_iff_of_pos_left hgZ).mp
    nlinarith only [hHP,hH',hP']
  obtain ⟨U,V,hbez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hmod : ∀ x : ℤ, (p*x)%P = g*((p'*x)%P') := by
    intro x
    rw [hp',hP']
    calc
      (p'*g*x)%(P'*g) = (g*(p'*x))%(g*P') := by congr 1 <;> ring
      _ = g*((p'*x)%P') := Int.mul_emod_mul_of_pos _ _ hgZ
  have hsets : modularWindow P p H = modularWindow P' p' H' := by
    ext x
    change (p*x)%P < H ↔ (p'*x)%P' < H'
    rw [hmod,hH',mul_lt_mul_iff_of_pos_left hgZ]
  rw [hsets,window_upperDensity hPpos hHnonneg hHP' hbez,hH',hP']
  push_cast
  have hgR : (g:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hgZ)
  field_simp

end NonmixedGap

-- ===== lean/Conjectures/NonmixedGapUpper.lean =====

namespace NonmixedGap

theorem upperDensity_le_sorted {A : Set ℤ} {a b k m U V d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (hab : b ≤ a)
    (hbez : U*a+V*b=1) (heq : a-b=(k+m+1)*d+r)
    (hr0 : 0 ≤ r) (hrs : r < k+m+1) (hA : Avoids A a b k m) :
    upperDensity A ≤ densityValue a b k m d r := by
  let B := ((k+1)*a+m*b).toNat
  have hδ := densityValue_nonneg ha hb hk hm heq hr0 hrs
  apply uniform_count_upper A (densityValue a b k m d r) (B:ℝ)
  apply local_block_uniform_upper A _ hδ B
  intro t ht
  have hAt : Avoids {x | t+x ∈ A} a b k m := avoids_translate hA
  have hzero : 0 ∈ {x | t+x ∈ A} := by simpa using ht
  obtain ⟨L,hL,hLB,hlocal⟩ := anchored_block ha hb hk hm hab hbez heq hr0 hrs hAt hzero
  have hcast : (L.toNat:ℤ) = L := Int.toNat_of_nonneg (le_of_lt hL)
  have hcastR : (L.toNat:ℝ) = (L:ℝ) := by exact_mod_cast hcast
  refine ⟨L.toNat,by omega,Int.toNat_le_toNat hLB,?_⟩
  rw [count_translate] at hlocal
  simpa only [add_zero,hcast,hcastR] using hlocal

theorem densityValue_swap {a b k m d r : ℤ} (hr0 : 0 < r) (hrs : r < k+m+1) :
    densityValue b a m k (-d-1) (k+m+1-r) = densityValue a b k m d r := by
  by_cases hrm : r ≤ m
  · have hr' : ¬k+m+1-r ≤ k := by omega
    simp only [densityValue,numerator,denominator,hr',hrm,ite_false,ite_true]
    congr 1 <;> norm_cast <;> ring
  · have hr' : k+m+1-r ≤ k := by omega
    simp only [densityValue,numerator,denominator,hr',hrm,ite_false,ite_true]
    congr 1 <;> norm_cast <;> ring

theorem densityValue_zero {a b k m d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (heq : a-b=(k+m+1)*d+0) :
    densityValue a b k m d 0 = 1/((k+m+1:ℤ):ℝ) := by
  have hs : 0 < k+m+1 := by omega
  have hh := numerator_pos ha hb hk hm heq (le_refl 0) hs
  have hh' : 0 < b+k*d := by simpa only [numerator,show 0 ≤ m by omega,ite_true] using hh
  have hn := (branch_identities a b k m d 0 heq).1
  have hn' : k*a+(m+1)*b = (k+m+1)*(b+k*d) := by nlinarith only [hn]
  unfold densityValue numerator denominator
  rw [if_pos (le_of_lt hm),if_pos (le_of_lt hm),hn']
  push_cast
  have hhR : (0:ℝ) < (b:ℝ)+(k:ℝ)*(d:ℝ) := by exact_mod_cast hh'
  have hsR : (0:ℝ) < (k:ℝ)+(m:ℝ)+1 := by exact_mod_cast hs
  field_simp
  <;> ring

/-- Upper bound for arbitrary positive coprime gap lengths, with no assumption
on their order, no bound on the two gap counts, and no periodicity assumption. -/
theorem upperDensity_le {A : Set ℤ} {a b k m U V d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hbez : U*a+V*b=1) (heq : a-b=(k+m+1)*d+r)
    (hr0 : 0 ≤ r) (hrs : r < k+m+1) (hA : Avoids A a b k m) :
    upperDensity A ≤ densityValue a b k m d r := by
  by_cases hab : b ≤ a
  · exact upperDensity_le_sorted ha hb hk hm hab hbez heq hr0 hrs hA
  · have hab' : a ≤ b := by omega
    have hbez' : V*b+U*a=1 := by nlinarith only [hbez]
    have hAs := avoids_swap hA
    by_cases hr : r=0
    · subst r
      have heq' : b-a=(m+k+1)*(-d)+0 := by nlinarith only [heq]
      have hs : 0 < m+k+1 := by omega
      have hbound := upperDensity_le_sorted hb ha hm hk hab' hbez' heq' (le_refl 0) hs hAs
      rw [densityValue_zero hb ha hm hk heq'] at hbound
      rw [densityValue_zero ha hb hk hm heq]
      convert hbound using 1 <;> congr 2 <;> ring
    · have hrp : 0 < r := by omega
      have heq' := swap_remainder a b k m d r heq
      have hr' : 0 ≤ m+k+1-r := by omega
      have hrs' : m+k+1-r < m+k+1 := by omega
      have hbound := upperDensity_le_sorted hb ha hm hk hab' hbez' heq' hr' hrs' hAs
      have hswap := densityValue_swap (a:=a) (b:=b) (d:=d) hrp hrs
      have hrema : m+k+1-r = k+m+1-r := by ring
      rw [hrema,hswap] at hbound
      exact hbound

noncomputable def packingDensity (a b k m : ℤ) : ℝ :=
  sSup {ρ : ℝ | ∃ A : Set ℤ, Avoids A a b k m ∧ ρ = upperDensity A}

theorem avoids_empty (a b k m : ℤ) : Avoids ∅ a b k m := by
  intro t ht
  exact ht.elim

theorem packingDensity_le {a b k m U V d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hbez : U*a+V*b=1) (heq : a-b=(k+m+1)*d+r)
    (hr0 : 0 ≤ r) (hrs : r < k+m+1) :
    packingDensity a b k m ≤ densityValue a b k m d r := by
  apply csSup_le (show {ρ : ℝ | ∃ A : Set ℤ, Avoids A a b k m ∧ ρ = upperDensity A}.Nonempty from
    ⟨upperDensity ∅,∅,avoids_empty a b k m,rfl⟩)
  rintro ρ ⟨A,hA,rfl⟩
  exact upperDensity_le ha hb hk hm hbez heq hr0 hrs hA

theorem le_packingDensity {A : Set ℤ} {a b k m U V d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hbez : U*a+V*b=1) (heq : a-b=(k+m+1)*d+r)
    (hr0 : 0 ≤ r) (hrs : r < k+m+1) (hA : Avoids A a b k m) :
    upperDensity A ≤ packingDensity a b k m := by
  apply le_csSup
  · refine ⟨densityValue a b k m d r,?_⟩
    rintro ρ ⟨B,hB,rfl⟩
    exact upperDensity_le ha hb hk hm hbez heq hr0 hrs hB
  · exact ⟨A,hA,rfl⟩

end NonmixedGap

-- ===== lean/Conjectures/NonmixedGapCharacter.lean =====

namespace NonmixedGap

structure CharacterCertificate (a b k m P p H : ℤ) : Prop where
  period_pos : 0 < P
  window_nonneg : 0 ≤ H
  window_half : 2*H ≤ P
  kernel_divides : (Int.gcd p P : ℤ) ∣ H
  separated : ∀ i j : ℤ, 0 ≤ i → i ≤ k → 0 ≤ j → j ≤ m → 0 < i+j →
    H ≤ (p*(i*a+j*b))%P ∧ (p*(i*a+j*b))%P ≤ P-H

theorem CharacterCertificate.swap {a b k m P p H : ℤ}
    (h : CharacterCertificate a b k m P p H) : CharacterCertificate b a m k P p H where
  period_pos := h.period_pos
  window_nonneg := h.window_nonneg
  window_half := h.window_half
  kernel_divides := h.kernel_divides
  separated := by
    intro i j hi him hj hjk hij
    simpa only [add_comm,mul_comm] using h.separated j i hj hjk hi him (by omega)

theorem CharacterCertificate.packing {a b k m P p H : ℤ}
    (h : CharacterCertificate a b k m P p H) :
    Avoids (modularWindow P p H) a b k m ∧
      upperDensity (modularWindow P p H) = (H:ℝ)/(P:ℝ) := by
  constructor
  · intro t ht i j hi hik hj hjm hij
    obtain ⟨hlo,hhi⟩ := h.separated i j hi hik hj hjm hij
    exact window_avoids_step h.period_pos hlo hhi ht
  · exact window_upperDensity_of_gcd_dvd h.period_pos h.window_nonneg
      (by have := h.window_half; have := h.window_nonneg; omega) h.kernel_divides

/-- Bezout's identity constructs the optimal character in the first remainder
branch. This includes remainder zero and permits either order of the gap lengths. -/
theorem first_character {a b k m U V d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hbez : U*a+V*b=1) (heq : a-b=(k+m+1)*d+r)
    (hr0 : 0 ≤ r) (hrs : r < k+m+1) (hrm : r ≤ m) :
    ∃ p : ℤ, CharacterCertificate a b k m (k*a+(m+1)*b) p (b+k*d) := by
  let H := b+k*d
  let P := k*a+(m+1)*b
  let p := U*(H+r)+V*H
  have hH : 0 < H := by
    simpa only [numerator,hrm,ite_true] using numerator_pos ha hb hk hm heq hr0 hrs
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨hid1,hid2,_,_⟩ := branch_identities a b k m d r heq
  change P = (k+m+1)*H+k*r at hid1
  change a*H-b*(H+r) = d*P at hid2
  have hhalf : 2*H ≤ P := by
    have hprod := mul_le_mul_of_nonneg_right (show 2 ≤ k+m+1 by omega) (le_of_lt hH)
    have hkr : 0 ≤ k*r := mul_nonneg (le_of_lt hk) hr0
    nlinarith only [hid1,hprod,hkr]
  have haEq : a*p-(H+r) = V*d*P := by
    calc
      a*p-(H+r) = a*(U*(H+r)+V*H)-(U*a+V*b)*(H+r) := by rw [hbez]; simp only [one_mul,p]
      _ = V*(a*H-b*(H+r)) := by ring
      _ = V*d*P := by rw [hid2]; ring
  have hbEq : b*p-H = -U*d*P := by
    calc
      b*p-H = b*(U*(H+r)+V*H)-(U*a+V*b)*H := by rw [hbez]; simp only [one_mul,p]
      _ = -U*(a*H-b*(H+r)) := by ring
      _ = -U*d*P := by rw [hid2]; ring
  have haMod : p*a ≡ H+r [ZMOD P] := by
    apply Int.modEq_of_dvd
    refine ⟨-V*d,?_⟩
    nlinarith only [haEq]
  have hbMod : p*b ≡ H [ZMOD P] := by
    apply Int.modEq_of_dvd
    refine ⟨U*d,?_⟩
    nlinarith only [hbEq]
  have hrep : ∀ i j : ℤ, 0 ≤ i → i ≤ k → 0 ≤ j → j ≤ m → 0 < i+j →
      (p*(i*a+j*b))%P = (i+j)*H+i*r ∧ H ≤ (i+j)*H+i*r ∧ (i+j)*H+i*r ≤ P-H := by
    intro i j hi hik hj hjm hij
    have hl1 := mul_le_mul_of_nonneg_right (show 1 ≤ i+j by omega) (le_of_lt hH)
    have hl2 := mul_nonneg hi hr0
    have hu1 := mul_le_mul_of_nonneg_right (show i+j ≤ k+m by omega) (le_of_lt hH)
    have hu2 := mul_le_mul_of_nonneg_right hik hr0
    have hlo : H ≤ (i+j)*H+i*r := by nlinarith only [hl1,hl2]
    have hhi : (i+j)*H+i*r ≤ P-H := by nlinarith only [hu1,hu2,hid1]
    have hres0 : 0 ≤ (i+j)*H+i*r := by omega
    have hresP : (i+j)*H+i*r < P := by omega
    have hmod := (haMod.mul_left i).add (hbMod.mul_left j)
    have hmod' : (p*(i*a+j*b))%P = ((i+j)*H+i*r)%P := by
      change (i*(p*a)+j*(p*b))%P = (i*(H+r)+j*H)%P at hmod
      convert hmod using 1 <;> congr 1 <;> ring
    rw [Int.emod_eq_of_lt hres0 hresP] at hmod'
    exact ⟨hmod',hlo,hhi⟩
  have hbResidue : (p*b)%P = H := by
    simpa using (hrep 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)).1
  refine ⟨p,?_⟩
  change CharacterCertificate a b k m P p H
  refine ⟨hP,le_of_lt hH,hhalf,?_,?_⟩
  · rw [←hbResidue]
    exact gcd_dvd_residue P p b
  · intro i j hi hik hj hjm hij
    obtain ⟨hres,hlo,hhi⟩ := hrep i j hi hik hj hjm hij
    exact ⟨by rwa [hres],by rwa [hres]⟩

theorem optimal_character {a b k m U V d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hbez : U*a+V*b=1) (heq : a-b=(k+m+1)*d+r)
    (hr0 : 0 ≤ r) (hrs : r < k+m+1) :
    ∃ P p H : ℤ, CharacterCertificate a b k m P p H ∧
      (H:ℝ)/(P:ℝ) = densityValue a b k m d r := by
  by_cases hrm : r ≤ m
  · obtain ⟨p,hp⟩ := first_character ha hb hk hm hbez heq hr0 hrs hrm
    exact ⟨_,p,_,hp,by simp only [densityValue,numerator,denominator,hrm,ite_true]⟩
  · have hbez' : V*b+U*a=1 := by nlinarith only [hbez]
    have heq' := swap_remainder a b k m d r heq
    have hrp : 0 < r := by omega
    have hr' : 0 ≤ m+k+1-r := by omega
    have hrs' : m+k+1-r < m+k+1 := by omega
    have hrk : m+k+1-r ≤ k := by omega
    obtain ⟨p,hp⟩ := first_character hb ha hm hk hbez' heq' hr' hrs' hrk
    refine ⟨m*b+(k+1)*a,p,a+m*(-d-1),hp.swap,?_⟩
    have he : a+m*(-d-1) = a-m*(d+1) := by ring
    have he' : m*b+(k+1)*a = (k+1)*a+m*b := by ring
    simp only [densityValue,numerator,denominator,hrm,ite_false,he,he']

/-- An explicit periodic packing attains the stated bound for every parameter. -/
theorem exists_optimal_packing {a b k m U V d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hbez : U*a+V*b=1) (heq : a-b=(k+m+1)*d+r)
    (hr0 : 0 ≤ r) (hrs : r < k+m+1) :
    ∃ (A : Set ℤ) (P : ℤ), 0 < P ∧ IsPeriodic A P ∧ Avoids A a b k m ∧
      upperDensity A = densityValue a b k m d r := by
  obtain ⟨P,p,H,hcert,hratio⟩ := optimal_character ha hb hk hm hbez heq hr0 hrs
  obtain ⟨hA,hdensity⟩ := hcert.packing
  exact ⟨modularWindow P p H,P,hcert.period_pos,window_periodic P p H,hA,hdensity.trans hratio⟩

/-- Exact all-parameter packing density, including arbitrary nonperiodic sets. -/
theorem packingDensity_eq {a b k m U V d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hbez : U*a+V*b=1) (heq : a-b=(k+m+1)*d+r)
    (hr0 : 0 ≤ r) (hrs : r < k+m+1) :
    packingDensity a b k m = densityValue a b k m d r := by
  apply le_antisymm (packingDensity_le ha hb hk hm hbez heq hr0 hrs)
  obtain ⟨A,P,hP,hperiod,hA,hdensity⟩ := exists_optimal_packing ha hb hk hm hbez heq hr0 hrs
  rw [←hdensity]
  exact le_packingDensity ha hb hk hm hbez heq hr0 hrs hA

end NonmixedGap

-- ===== lean/Conjectures/Loneliness.lean =====

/-!
# Exact real-time loneliness certificates

The distance is the distance to the nearest integer. `clearance` takes the
minimum over a finite speed list; its value on an empty list is one half.
`value` is the supremum over the real unit interval.

The upper certificate consists of rational intervals, each with a speed and
an integer that is close throughout the interval. A checked overlapping
chain covers every real time in the unit interval. The lower certificate is
one rational time, with exact bounds between consecutive integers. Thus a
certificate proves the actual real-time maximum, not a sampled maximum.
-/

namespace Loneliness

noncomputable section

def distance (x : ℝ) : ℝ := |x - (round x : ℝ)|

def clearance : List ℕ → ℝ → ℝ
  | [], _ => 1 / 2
  | d :: ds, t => min (distance (d * t)) (clearance ds t)

def value (ds : List ℕ) : ℝ :=
  sSup (clearance ds '' Set.Icc (0 : ℝ) 1)

theorem distance_nonneg (x : ℝ) : 0 ≤ distance x := abs_nonneg _

theorem distance_le_half (x : ℝ) : distance x ≤ 1 / 2 := abs_sub_round x

theorem distance_le_int (x : ℝ) (k : ℤ) : distance x ≤ |x - k| := round_le x k

theorem clearance_nonneg (ds : List ℕ) (t : ℝ) : 0 ≤ clearance ds t := by
  induction ds with
  | nil => norm_num [clearance]
  | cons d ds ih => exact le_min (distance_nonneg _) ih

theorem clearance_le_half (ds : List ℕ) (t : ℝ) : clearance ds t ≤ 1 / 2 := by
  cases ds with
  | nil => exact le_rfl
  | cons d ds => exact (min_le_left _ _).trans (distance_le_half _)

theorem clearance_le_of_mem {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) (t : ℝ) :
    clearance ds t ≤ distance (d * t) := by
  induction ds with
  | nil => simp at hd
  | cons e es ih =>
    rcases List.mem_cons.mp hd with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem le_clearance {ds : List ℕ} {t r : ℝ} (hr : r ≤ 1 / 2)
    (h : ∀ d ∈ ds, r ≤ distance (d * t)) : r ≤ clearance ds t := by
  induction ds with
  | nil => exact hr
  | cons d ds ih =>
    exact le_min (h d (by simp)) (ih (fun e he => h e (by simp [he])))

theorem image_nonempty (ds : List ℕ) :
    (clearance ds '' Set.Icc (0 : ℝ) 1).Nonempty := by
  exact ⟨clearance ds 0, 0, by norm_num, rfl⟩

theorem image_bddAbove (ds : List ℕ) :
    BddAbove (clearance ds '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨1 / 2, ?_⟩
  rintro y ⟨t, _, rfl⟩
  exact clearance_le_half ds t

theorem value_le {ds : List ℕ} {r : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, clearance ds t ≤ r) : value ds ≤ r := by
  apply csSup_le (image_nonempty ds)
  rintro y ⟨t, ht, rfl⟩
  exact h t ht

theorem le_value {ds : List ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    clearance ds t ≤ value ds :=
  le_csSup (image_bddAbove ds) ⟨t, ht, rfl⟩

theorem distance_lower_of_cell {x r : ℝ} {k : ℤ}
    (hl : r ≤ x - k) (hu : x - k ≤ 1 - r) : r ≤ distance x := by
  rcases le_or_gt (round x) k with hk | hk
  · have hk' : (round x : ℝ) ≤ k := by exact_mod_cast hk
    exact le_trans (by linarith : r ≤ x - round x) (le_abs_self _)
  · have hki : k + 1 ≤ round x := by omega
    have hk' : (k : ℝ) + 1 ≤ round x := by exact_mod_cast hki
    exact le_trans (by linarith : r ≤ -(x - round x)) (neg_le_abs _)

end

structure Segment where
  left : ℚ
  right : ℚ
  speed : ℕ
  shift : ℤ
  deriving DecidableEq, Repr

def Segment.Valid (ds : List ℕ) (r : ℚ) (c : Segment) : Prop :=
  c.speed ∈ ds ∧
    -r ≤ (c.speed : ℚ) * c.left - c.shift ∧
    (c.speed : ℚ) * c.right - c.shift ≤ r

instance (ds : List ℕ) (r : ℚ) (c : Segment) : Decidable (c.Valid ds r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def coversFrom : ℚ → List Segment → Prop
  | x, [] => 1 ≤ x
  | x, c :: cs => c.left ≤ x ∧ x ≤ c.right ∧ coversFrom c.right cs

instance (x : ℚ) (cs : List Segment) : Decidable (coversFrom x cs) := by
  induction cs generalizing x with
  | nil => exact inferInstanceAs (Decidable (1 ≤ x))
  | cons c cs ih =>
    unfold coversFrom
    exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (ih _))

def LowerCertificate : List ℕ → ℚ → ℚ → List ℤ → Prop
  | [], _, _, [] => True
  | d :: ds, r, t, k :: ks =>
    r ≤ (d : ℚ) * t - k ∧ (d : ℚ) * t - k ≤ 1 - r ∧ LowerCertificate ds r t ks
  | _, _, _, _ => False

instance (ds : List ℕ) (r t : ℚ) (ks : List ℤ) :
    Decidable (LowerCertificate ds r t ks) := by
  induction ds generalizing ks with
  | nil => cases ks <;> simp only [LowerCertificate] <;> infer_instance
  | cons d ds ih =>
    cases ks with
    | nil => exact isFalse id
    | cons k ks =>
      unfold LowerCertificate
      exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (ih ks))

theorem segment_upper {ds : List ℕ} {r : ℚ} {c : Segment}
    (hc : c.Valid ds r) {t : ℝ} (hl : (c.left : ℝ) ≤ t) (hu : t ≤ c.right) :
    clearance ds t ≤ (r : ℝ) := by
  rcases hc with ⟨hm, h₁, h₂⟩
  have h₁' : -(r : ℝ) ≤ (c.speed : ℝ) * c.left - c.shift := by exact_mod_cast h₁
  have h₂' : (c.speed : ℝ) * c.right - c.shift ≤ (r : ℝ) := by exact_mod_cast h₂
  have hs : (0 : ℝ) ≤ c.speed := Nat.cast_nonneg _
  have hx₁ := mul_le_mul_of_nonneg_left hl hs
  have hx₂ := mul_le_mul_of_nonneg_left hu hs
  apply (clearance_le_of_mem hm t).trans
  apply (distance_le_int _ c.shift).trans
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem coversFrom_upper {ds : List ℕ} {r x : ℚ} {cs : List Segment}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom x cs)
    {t : ℝ} (hl : (x : ℝ) < t) (hu : t ≤ 1) : clearance ds t ≤ (r : ℝ) := by
  induction cs generalizing x with
  | nil =>
    have hx : (1 : ℝ) ≤ x := by exact_mod_cast hcover
    linarith
  | cons c cs ih =>
    rcases hcover with ⟨hc₁, hc₂, htail⟩
    by_cases htc : t ≤ (c.right : ℝ)
    · have hc₁' : (c.left : ℝ) ≤ x := by exact_mod_cast hc₁
      exact segment_upper (hvalid c (by simp)) (hc₁'.trans hl.le) htc
    · exact ih (fun a ha => hvalid a (by simp [ha])) htail (lt_of_not_ge htc)

theorem cover_upper {ds : List ℕ} {r : ℚ} {cs : List Segment}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom 0 cs)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clearance ds t ≤ (r : ℝ) := by
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · cases cs with
    | nil => norm_num [coversFrom] at hcover
    | cons c cs =>
      rcases hcover with ⟨hl, hu, _⟩
      apply segment_upper (hvalid c (by simp))
      · rw [← ht0]
        exact_mod_cast hl
      · rw [← ht0]
        exact_mod_cast hu
  · exact coversFrom_upper hvalid hcover (by simpa using ht0) ht.2

theorem lowerCertificate_sound {ds : List ℕ} {r t : ℚ} {ks : List ℤ}
    (h : LowerCertificate ds r t ks) :
    ∀ d ∈ ds, (r : ℝ) ≤ distance (d * (t : ℝ)) := by
  induction ds generalizing ks with
  | nil => simp
  | cons d ds ih =>
    cases ks with
    | nil => exact False.elim h
    | cons k ks =>
      rcases h with ⟨hl, hu, htail⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · apply distance_lower_of_cell (k := k)
        · exact_mod_cast hl
        · exact_mod_cast hu
      · exact ih htail e he

theorem certified_value {ds : List ℕ} {r t : ℚ} {cs : List Segment} {ks : List ℤ}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom 0 cs)
    (hlower : LowerCertificate ds r t ks) (hr : r ≤ 1 / 2)
    (ht : 0 ≤ t ∧ t ≤ 1) : value ds = (r : ℝ) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact_mod_cast ht.1
    · exact_mod_cast ht.2
  have hr' : (r : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hr
    norm_num at h ⊢
    exact h
  apply le_antisymm
  · exact value_le (fun u hu => cover_upper hvalid hcover hu)
  · exact (le_clearance hr' (lowerCertificate_sound hlower)).trans
      (le_value ht')

theorem certified_maximum {ds : List ℕ} {r t : ℚ} {cs : List Segment} {ks : List ℤ}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom 0 cs)
    (hlower : LowerCertificate ds r t ks) (hr : r ≤ 1 / 2)
    (ht : 0 ≤ t ∧ t ≤ 1) :
    clearance ds (t : ℝ) = (r : ℝ) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, clearance ds u ≤ clearance ds (t : ℝ) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact_mod_cast ht.1
    · exact_mod_cast ht.2
  have hr' : (r : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hr
    norm_num at h ⊢
    exact h
  have heq : clearance ds (t : ℝ) = (r : ℝ) := le_antisymm
    (cover_upper hvalid hcover ht')
    (le_clearance hr' (lowerCertificate_sound hlower))
  refine ⟨heq, fun u hu => ?_⟩
  rw [heq]
  exact cover_upper hvalid hcover hu

end Loneliness

-- ===== lean/Conjectures/LonelinessContinuity.lean =====

/-! Continuity, attainment, and rational approximation for the loneliness
functional. These statements apply to every finite natural speed list. -/

namespace Loneliness

theorem distance_le_add (x y : ℝ) : distance x ≤ |x - y| + distance y := by
  calc
    distance x ≤ |x - (round y : ℝ)| := distance_le_int x (round y)
    _ = |(x - y) + (y - (round y : ℝ))| := by congr 1; ring
    _ ≤ |x - y| + |y - (round y : ℝ)| := abs_add_le _ _

theorem lipschitz_distance : LipschitzWith 1 distance := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have hxy := distance_le_add x y
  have hyx := distance_le_add y x
  rw [abs_sub_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem continuous_distance : Continuous distance := lipschitz_distance.continuous

theorem continuous_clearance (ds : List ℕ) : Continuous (clearance ds) := by
  induction ds with
  | nil => exact continuous_const
  | cons d ds ih =>
    exact (continuous_distance.comp (continuous_const.mul continuous_id)).min ih

theorem clearance_le_of_rat {ds : List ℕ} {r : ℝ}
    (h : ∀ q : ℚ, clearance ds (q : ℝ) ≤ r) (t : ℝ) : clearance ds t ≤ r := by
  apply (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).induction
    (P := fun x => clearance ds x ≤ r) ?_ ?_ t
  · rintro x ⟨q, rfl⟩
    exact h q
  · exact isClosed_le (continuous_clearance ds) continuous_const

theorem value_le_of_rat {ds : List ℕ} {r : ℝ}
    (h : ∀ q : ℚ, clearance ds (q : ℝ) ≤ r) : value ds ≤ r :=
  value_le (fun t _ => clearance_le_of_rat h t)

theorem value_max (ds : List ℕ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, clearance ds t = value ds := by
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩)
    (continuous_clearance ds).continuousOn
  exact ⟨t, ht, le_antisymm (le_value ht) (value_le hm)⟩

theorem value_nonneg (ds : List ℕ) : 0 ≤ value ds :=
  (clearance_nonneg ds 0).trans (le_value (by norm_num))

theorem value_le_half (ds : List ℕ) : value ds ≤ 1 / 2 :=
  value_le (fun t _ => clearance_le_half ds t)

end Loneliness

-- ===== lean/Conjectures/LonelinessRational.lean =====

namespace Loneliness

theorem clearance_eq_member {ds : List ℕ} (hne : ds ≠ []) (t : ℝ) :
    ∃ d ∈ ds, clearance ds t = distance (d * t) := by
  induction ds with
  | nil => exact False.elim (hne rfl)
  | cons d ds ih =>
    by_cases he : ds = []
    · subst ds
      exact ⟨d, by simp, min_eq_left (distance_le_half _)⟩
    · obtain ⟨e, he, heq⟩ := ih he
      by_cases hd : distance (d * t) ≤ clearance ds t
      · exact ⟨d, by simp, min_eq_left hd⟩
      · exact ⟨e, by simp [he], (min_eq_right (le_of_not_ge hd)).trans heq⟩

theorem distance_int_div (p n : ℤ) (hn : 0 < n) :
    distance ((p : ℝ) / n) =
      ((min (p % n) (n - p % n) : ℤ) : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfract : Int.fract ((p : ℝ) / n) = ((p % n : ℤ) : ℝ) / n := by
    have hnN : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.le
    have hnC : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast hnN
    have h := (Int.fract_div_intCast_eq_div_intCast_mod (m := p) (n := n.toNat) :
      Int.fract ((p : ℝ) / n.toNat) = ((p % (n.toNat : ℤ) : ℤ) : ℝ) / n.toNat)
    simpa only [hnN, hnC] using h
  rw [distance, abs_sub_round_eq_min, hfract]
  have hsub : (1 : ℝ) - ((p % n : ℤ) : ℝ) / n =
      ((n - p % n : ℤ) : ℝ) / n := by
    push_cast
    rw [sub_div, div_self hnR.ne']
  rw [hsub, Int.cast_min]
  exact min_div_div_right hnR.le _ _

end Loneliness

-- ===== lean/Conjectures/NonmixedGapCircle.lean =====

namespace NonmixedGap

noncomputable def differences (a b k m : ℤ) : Finset ℤ :=
  (((Finset.Icc 0 k).product (Finset.Icc 0 m)).filter
    (fun ij => 0 < ij.1+ij.2)).image (fun ij => ij.1*a+ij.2*b)

noncomputable def speeds (a b k m : ℤ) : List ℕ := (differences a b k m).toList.map Int.toNat

theorem mem_differences {a b k m w : ℤ} :
    w ∈ differences a b k m ↔ ∃ i j : ℤ,
      0 ≤ i ∧ i ≤ k ∧ 0 ≤ j ∧ j ≤ m ∧ 0 < i+j ∧ w=i*a+j*b := by
  constructor
  · intro hw
    obtain ⟨⟨i,j⟩,hij,hw⟩ := Finset.mem_image.mp hw
    obtain ⟨hpair,hij⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hpair
    obtain ⟨hi,hik⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj,hjm⟩ := Finset.mem_Icc.mp hj
    exact ⟨i,j,hi,hik,hj,hjm,hij,hw.symm⟩
  · rintro ⟨i,j,hi,hik,hj,hjm,hij,hw⟩
    apply Finset.mem_image.mpr
    refine ⟨(i,j),Finset.mem_filter.mpr ⟨?_,hij⟩,hw.symm⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hik⟩,
      Finset.mem_Icc.mpr ⟨hj,hjm⟩⟩

theorem difference_pos {a b i j : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : 0 < i+j) : 0 < i*a+j*b := by
  by_cases hi0 : i=0
  · subst i
    have hjp : 0 < j := by omega
    simpa using mul_pos hjp hb
  · have hip : 0 < i := by omega
    have h1 := mul_pos hip ha
    have h2 := mul_nonneg hj (le_of_lt hb)
    omega

theorem mem_speeds {a b k m : ℤ} {d : ℕ} (ha : 0 < a) (hb : 0 < b) :
    d ∈ speeds a b k m ↔ ∃ i j : ℤ,
      0 ≤ i ∧ i ≤ k ∧ 0 ≤ j ∧ j ≤ m ∧ 0 < i+j ∧ (d:ℤ)=i*a+j*b := by
  constructor
  · intro hd
    obtain ⟨w,hw,hwd⟩ := List.mem_map.mp hd
    have hw' : w ∈ differences a b k m := Finset.mem_toList.mp hw
    obtain ⟨i,j,hi,hik,hj,hjm,hij,rfl⟩ := mem_differences.mp hw'
    refine ⟨i,j,hi,hik,hj,hjm,hij,?_⟩
    have hpos := difference_pos ha hb hi hj hij
    rw [←hwd,Int.toNat_of_nonneg (le_of_lt hpos)]
  · rintro ⟨i,j,hi,hik,hj,hjm,hij,hd⟩
    apply List.mem_map.mpr
    refine ⟨i*a+j*b,?_,?_⟩
    · exact Finset.mem_toList.mpr (mem_differences.mpr ⟨i,j,hi,hik,hj,hjm,hij,rfl⟩)
    · omega

theorem speeds_nonempty {a b k m : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) : speeds a b k m ≠ [] := by
  have hd : b.toNat ∈ speeds a b k m := by
    apply (mem_speeds ha hb).mpr
    exact ⟨0,1,by omega,by omega,by omega,by omega,by omega,by simp [Int.toNat_of_nonneg (le_of_lt hb)]⟩
  intro hn
  rw [hn] at hd
  exact List.not_mem_nil hd

noncomputable def circleValue (a b k m : ℤ) : ℝ := Loneliness.value (speeds a b k m)

/-- Each rational-time clearance is the density of an actual periodic packing.
The minimum is attained by one of the forbidden differences, so its numerator
is integral and divisible by the character's kernel size. -/
theorem rational_character {a b k m : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (q : ℚ) :
    ∃ P p H : ℤ, CharacterCertificate a b k m P p H ∧
      Loneliness.clearance (speeds a b k m) (q:ℝ) = (H:ℝ)/(P:ℝ) := by
  let P : ℤ := q.den
  let p : ℤ := q.num
  have hP : 0 < P := by dsimp [P]; exact_mod_cast q.den_pos
  have hPR : (0:ℝ) < P := by exact_mod_cast hP
  have hq : (q:ℝ) = (p:ℝ)/(P:ℝ) := by simp only [Rat.cast_def,p,P,Int.cast_natCast]
  have hdistance : ∀ d : ℕ, Loneliness.distance ((d:ℝ)*(q:ℝ)) =
      ((min ((p*(d:ℤ))%P) (P-(p*(d:ℤ))%P) : ℤ):ℝ)/(P:ℝ) := by
    intro d
    have he : (d:ℝ)*(q:ℝ) = ((p*(d:ℤ):ℤ):ℝ)/(P:ℝ) := by rw [hq]; push_cast; ring
    rw [he,Loneliness.distance_int_div _ _ hP]
  obtain ⟨d,hd,heq⟩ := Loneliness.clearance_eq_member (speeds_nonempty ha hb hk hm) (q:ℝ)
  let H : ℤ := min ((p*(d:ℤ))%P) (P-(p*(d:ℤ))%P)
  have hratio : Loneliness.clearance (speeds a b k m) (q:ℝ) = (H:ℝ)/(P:ℝ) := by
    rw [heq,hdistance]
  have hr0 := Int.emod_nonneg (p*(d:ℤ)) (ne_of_gt hP)
  have hrP := Int.emod_lt_of_pos (p*(d:ℤ)) hP
  have hH : 0 ≤ H := le_min hr0 (by omega)
  have hhalf : 2*H ≤ P := by
    have h1 : H ≤ (p*(d:ℤ))%P := min_le_left _ _
    have h2 : H ≤ P-(p*(d:ℤ))%P := min_le_right _ _
    omega
  refine ⟨P,p,H,⟨hP,hH,hhalf,gcd_dvd_distance_numerator P p d,?_⟩,hratio⟩
  intro i j hi hik hj hjm hij
  have hwpos := difference_pos ha hb hi hj hij
  have hwcast : ((i*a+j*b).toNat:ℤ) = i*a+j*b := Int.toNat_of_nonneg (le_of_lt hwpos)
  have hwmem : (i*a+j*b).toNat ∈ speeds a b k m :=
    (mem_speeds ha hb).mpr ⟨i,j,hi,hik,hj,hjm,hij,hwcast⟩
  have hclear := Loneliness.clearance_le_of_mem hwmem (q:ℝ)
  rw [hratio,hdistance,hwcast] at hclear
  have hmin : H ≤ min ((p*(i*a+j*b))%P) (P-(p*(i*a+j*b))%P) := by
    exact_mod_cast (div_le_div_iff_of_pos_right hPR).mp hclear
  exact ⟨hmin.trans (min_le_left _ _),by have := hmin.trans (min_le_right _ _); omega⟩

theorem circleValue_le {a b k m U V d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hbez : U*a+V*b=1) (heq : a-b=(k+m+1)*d+r)
    (hr0 : 0 ≤ r) (hrs : r < k+m+1) :
    circleValue a b k m ≤ densityValue a b k m d r := by
  apply Loneliness.value_le_of_rat
  intro q
  obtain ⟨P,p,H,hcert,hratio⟩ := rational_character ha hb hk hm q
  obtain ⟨hA,hdensity⟩ := hcert.packing
  have hbound := upperDensity_le ha hb hk hm hbez heq hr0 hrs hA
  rw [hdensity] at hbound
  rwa [hratio]

/-- A modular separation certificate gives a real unit-interval time with the
same clearance; the time numerator is reduced modulo the period. -/
theorem CharacterCertificate.le_circleValue {a b k m P p H : ℤ}
    (ha : 0 < a) (hb : 0 < b) (h : CharacterCertificate a b k m P p H) :
    (H:ℝ)/(P:ℝ) ≤ circleValue a b k m := by
  have hPR : (0:ℝ) < P := by exact_mod_cast h.period_pos
  let t : ℝ := ((p%P:ℤ):ℝ)/(P:ℝ)
  have ht : t ∈ Set.Icc (0:ℝ) 1 := by
    have hp0 := Int.emod_nonneg p (ne_of_gt h.period_pos)
    have hpP := Int.emod_lt_of_pos p h.period_pos
    constructor
    · dsimp [t]; positivity
    · dsimp [t]
      apply (div_le_one hPR).mpr
      exact_mod_cast le_of_lt hpP
  have hhalf : (H:ℝ)/(P:ℝ) ≤ 1/2 := by
    have hh : (2:ℝ)*(H:ℝ) ≤ (P:ℝ) := by exact_mod_cast h.window_half
    rw [div_le_iff₀ hPR]
    nlinarith only [hh]
  apply le_trans (Loneliness.le_clearance (ds:=speeds a b k m) (t:=t) hhalf ?_)
    (Loneliness.le_value ht)
  intro d hd
  obtain ⟨i,j,hi,hik,hj,hjm,hij,hdij⟩ := (mem_speeds ha hb).mp hd
  obtain ⟨hlo,hhi⟩ := h.separated i j hi hik hj hjm hij
  have hmod : (((p%P)*(d:ℤ))%P) = (p*(i*a+j*b))%P := by
    rw [hdij]
    simp only [Int.mul_emod,Int.emod_emod]
  have hmin : H ≤ min ((((p%P)*(d:ℤ))%P)) (P-(((p%P)*(d:ℤ))%P)) := by
    rw [hmod]
    exact le_min hlo (by omega)
  have he : (d:ℝ)*t = (((p%P)*(d:ℤ):ℤ):ℝ)/(P:ℝ) := by dsimp [t]; push_cast; ring
  rw [he,Loneliness.distance_int_div _ _ h.period_pos]
  apply (div_le_div_iff_of_pos_right hPR).mpr
  exact_mod_cast hmin

theorem circleValue_eq {a b k m U V d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hbez : U*a+V*b=1) (heq : a-b=(k+m+1)*d+r)
    (hr0 : 0 ≤ r) (hrs : r < k+m+1) :
    circleValue a b k m = densityValue a b k m d r := by
  apply le_antisymm (circleValue_le ha hb hk hm hbez heq hr0 hrs)
  obtain ⟨P,p,H,hcert,hratio⟩ := optimal_character ha hb hk hm hbez heq hr0 hrs
  rw [←hratio]
  exact hcert.le_circleValue ha hb

end NonmixedGap

-- ===== lean/Conjectures/NonmixedGapTile.lean =====

namespace NonmixedGap

noncomputable def tile (a b k m : ℤ) : Finset ℤ :=
  (Finset.Icc 0 k).image (fun i => i*a) ∪
    (Finset.Icc 0 m).image (fun j => k*a+j*b)

theorem mem_tile {a b k m x : ℤ} :
    x ∈ tile a b k m ↔
      (∃ i : ℤ, 0 ≤ i ∧ i ≤ k ∧ x=i*a) ∨
      (∃ j : ℤ, 0 ≤ j ∧ j ≤ m ∧ x=k*a+j*b) := by
  simp only [tile,Finset.mem_union,Finset.mem_image,Finset.mem_Icc]
  aesop

/-- The bounded nonnegative combinations are exactly the positive differences
of the actual tile, including both of its gap segments. -/
theorem difference_iff_tile_difference {a b k m w : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k) (hm : 0 ≤ m) :
    w ∈ differences a b k m ↔ ∃ x ∈ tile a b k m, ∃ y ∈ tile a b k m,
      x < y ∧ w=y-x := by
  constructor
  · intro hw
    obtain ⟨i,j,hi,hik,hj,hjm,hij,rfl⟩ := mem_differences.mp hw
    refine ⟨(k-i)*a,?_,k*a+j*b,?_,?_,?_⟩
    · exact mem_tile.mpr (Or.inl ⟨k-i,by omega,by omega,rfl⟩)
    · exact mem_tile.mpr (Or.inr ⟨j,hj,hjm,rfl⟩)
    · have hp := difference_pos ha hb hi hj hij
      nlinarith only [hp]
    · ring
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    rcases mem_tile.mp hx with ⟨i,hi,hik,rfl⟩ | ⟨j,hj,hjm,rfl⟩
    · rcases mem_tile.mp hy with ⟨i',hi',hi'k,rfl⟩ | ⟨j,hj,hjm,rfl⟩
      · have hii : i < i' := by nlinarith only [hxy,ha]
        apply mem_differences.mpr
        exact ⟨i'-i,0,by omega,by omega,by omega,by omega,by omega,by ring⟩
      · have hpos : 0 < k-i+j := by
          by_contra hn
          have hki : k-i=0 := by omega
          have hj0 : j=0 := by omega
          have hik' : i=k := by omega
          subst j
          subst i
          simp at hxy
        apply mem_differences.mpr
        exact ⟨k-i,j,by omega,by omega,hj,hjm,hpos,by ring⟩
    · rcases mem_tile.mp hy with ⟨i,hi,hik,rfl⟩ | ⟨j',hj',hj'm,rfl⟩
      · have hm1 := mul_le_mul_of_nonneg_right hik (le_of_lt ha)
        have hm2 := mul_nonneg hj (le_of_lt hb)
        nlinarith only [hm1,hm2,hxy]
      · have hjj : j < j' := by nlinarith only [hxy,hb]
        apply mem_differences.mpr
        exact ⟨0,j'-j,by omega,by omega,by omega,by omega,by omega,by ring⟩

def Packs (A : Set ℤ) (S : Finset ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ s ∈ S, ∀ t ∈ S, x+s=y+t → x=y

/-- Packing disjoint tile translates is equivalent to the avoiding-set
definition used in the extremal density theorem. -/
theorem packs_iff_avoids {A : Set ℤ} {a b k m : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k) (hm : 0 ≤ m) :
    Packs A (tile a b k m) ↔ Avoids A a b k m := by
  constructor
  · intro hpack x hx i j hi hik hj hjm hij hy
    have hw : i*a+j*b ∈ differences a b k m :=
      mem_differences.mpr ⟨i,j,hi,hik,hj,hjm,hij,rfl⟩
    obtain ⟨s,hs,t,ht,hst,hwt⟩ := (difference_iff_tile_difference ha hb hk hm).mp hw
    have he : x+t=(x+(i*a+j*b))+s := by omega
    have hc := hpack x hx (x+(i*a+j*b)) hy t ht s hs he
    omega
  · intro hA x hx y hy s hs t ht he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · have hts : t < s := by omega
      have hw : y-x ∈ differences a b k m :=
        (difference_iff_tile_difference ha hb hk hm).mpr ⟨t,ht,s,hs,hts,by omega⟩
      obtain ⟨i,j,hi,hik,hj,hjm,hij,hw⟩ := mem_differences.mp hw
      have hy' : x+(i*a+j*b) ∈ A := by
        have hxy' : x+(i*a+j*b)=y := by omega
        rwa [hxy']
      exact hA x hx i j hi hik hj hjm hij hy'
    · have hst : s < t := by omega
      have hw : x-y ∈ differences a b k m :=
        (difference_iff_tile_difference ha hb hk hm).mpr ⟨s,hs,t,ht,hst,by omega⟩
      obtain ⟨i,j,hi,hik,hj,hjm,hij,hw⟩ := mem_differences.mp hw
      have hx' : y+(i*a+j*b) ∈ A := by
        have hyx' : y+(i*a+j*b)=x := by omega
        rwa [hyx']
      exact hA y hy i j hi hik hj hjm hij hx'

end NonmixedGap

-- ===== lean/Conjectures/NonmixedGapTheorem.lean =====

namespace NonmixedGap

/-- The literal three-case formula from the note. Integer Euclidean division
handles negative `a-b` as well as positive `a-b`. -/
noncomputable def formula (a b k m : ℤ) : ℝ :=
  let s := k+m+1
  let d := (a-b)/s
  let r := (a-b)%s
  if r=0 then 1/(s:ℝ)
  else if r ≤ m then ((b+k*d:ℤ):ℝ)/((k*a+(m+1)*b:ℤ):ℝ)
  else ((a-m*(d+1):ℤ):ℝ)/(((k+1)*a+m*b:ℤ):ℝ)

theorem formula_eq_densityValue {a b k m d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (heq : a-b=(k+m+1)*d+r) (hr0 : 0 ≤ r) (hrs : r < k+m+1) :
    formula a b k m = densityValue a b k m d r := by
  have hs : 0 < k+m+1 := by omega
  have hd : (a-b)/(k+m+1)=d := by
    exact ((Int.ediv_emod_unique (a:=a-b) (b:=k+m+1) (q:=d) (r:=r) hs).mpr
      ⟨by nlinarith only [heq],hr0,hrs⟩).1
  have hr : (a-b)%(k+m+1)=r := by
    have hrem := Int.emod_add_mul_ediv (a-b) (k+m+1)
    rw [hd] at hrem
    nlinarith only [hrem,heq]
  unfold formula
  dsimp
  rw [hd,hr]
  by_cases hrz : r=0
  · rw [hrz] at heq ⊢
    simp only [ite_true,densityValue_zero ha hb hk hm heq]
  · simp only [hrz,ite_false,densityValue,numerator,denominator]
    split_ifs <;> rfl

/-- Natalchenko–Sagdeev's two-nonmixed-gap density formula and circle identity,
for all positive coprime integer gap lengths and arbitrary positive gap counts. -/
theorem nonmixed_gap_density (a b k m : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (hcop : IsCoprime a b) :
    packingDensity a b k m = formula a b k m ∧
    circleValue a b k m = formula a b k m := by
  obtain ⟨U,V,hbez⟩ := hcop
  let s := k+m+1
  let d := (a-b)/s
  let r := (a-b)%s
  have hs : 0 < s := by dsimp [s]; omega
  have heq : a-b=(k+m+1)*d+r := by
    have hh := Int.emod_add_mul_ediv (a-b) s
    dsimp [s,d,r] at hh ⊢
    nlinarith only [hh]
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hs)
  have hrs : r < k+m+1 := Int.emod_lt_of_pos _ hs
  have hformula := formula_eq_densityValue ha hb hk hm heq hr0 hrs
  rw [hformula]
  exact ⟨packingDensity_eq ha hb hk hm hbez heq hr0 hrs,
    circleValue_eq ha hb hk hm hbez heq hr0 hrs⟩

/-- A periodic set of centers attains the exact density and its translates of
the explicitly defined tile are pairwise disjoint. -/
theorem nonmixed_gap_periodic_optimum (a b k m : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (hcop : IsCoprime a b) :
    ∃ (A : Set ℤ) (P : ℤ), 0 < P ∧ IsPeriodic A P ∧
      Packs A (tile a b k m) ∧ upperDensity A = formula a b k m := by
  obtain ⟨U,V,hbez⟩ := hcop
  let s := k+m+1
  let d := (a-b)/s
  let r := (a-b)%s
  have hs : 0 < s := by dsimp [s]; omega
  have heq : a-b=(k+m+1)*d+r := by
    have hh := Int.emod_add_mul_ediv (a-b) s
    dsimp [s,d,r] at hh ⊢
    nlinarith only [hh]
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hs)
  have hrs : r < k+m+1 := Int.emod_lt_of_pos _ hs
  obtain ⟨A,P,hP,hperiod,hA,hvalue⟩ := exists_optimal_packing ha hb hk hm hbez heq hr0 hrs
  refine ⟨A,P,hP,hperiod,(packs_iff_avoids ha hb (le_of_lt hk) (le_of_lt hm)).mpr hA,?_⟩
  rw [formula_eq_densityValue ha hb hk hm heq hr0 hrs]
  exact hvalue

theorem nonmixed_gap_density_nat (a b k m : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (hcop : Nat.Coprime a b) :
    packingDensity a b k m = formula a b k m ∧
    circleValue a b k m = formula a b k m := by
  exact nonmixed_gap_density a b k m (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hk) (by exact_mod_cast hm) hcop.isCoprime

end NonmixedGap

-- ===== lean/Conjectures/NonmixedGapResidues.lean =====

namespace NonmixedGap

def residueSlice (A : Set ℤ) (g r : ℤ) : Set ℤ := {t | r+g*t ∈ A}

/-- Exact decomposition into the residue classes of a positive scale. -/
theorem count_residue_blocks (A : Set ℤ) {g : ℤ} (hg : 0 < g) (u v : ℤ) :
    count A (g*u) (g*v) =
      ∑ r ∈ Finset.Ico 0 g, count (residueSlice A g r) u v := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s:=occupied A (g*u) (g*v)) (t:=Finset.Ico 0 g) (f:=fun x : ℤ => x%g)
    (by
      intro x hx
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (ne_of_gt hg),Int.emod_lt_of_pos _ hg⟩)
  change (occupied A (g*u) (g*v)).card = _
  rw [hcard]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hr0,hrg⟩ := Finset.mem_Ico.mp hr
  symm
  unfold count
  apply Finset.card_bij (fun t _ => r+g*t)
  · intro t ht
    obtain ⟨htu,htv,htA⟩ := mem_occupied.mp ht
    apply Finset.mem_filter.mpr
    refine ⟨mem_occupied.mpr ⟨?_,?_,htA⟩,?_⟩
    · have hh := mul_le_mul_of_nonneg_left htu (le_of_lt hg)
      linarith only [hh,hr0]
    · have hh := mul_le_mul_of_nonneg_left (show t+1 ≤ v by omega) (le_of_lt hg)
      nlinarith only [hh,hrg]
    · simp only [Int.add_emod,Int.mul_emod,Int.emod_self,zero_mul,Int.zero_emod,add_zero,
        Int.emod_eq_of_lt hr0 hrg]
  · intro t ht t' ht' he
    have hh : g*t=g*t' := by omega
    exact mul_left_cancel₀ (ne_of_gt hg) hh
  · intro x hx
    obtain ⟨hx,hxr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxu,hxv,hxA⟩ := mem_occupied.mp hx
    have hxsplit := Int.emod_add_mul_ediv x g
    rw [hxr] at hxsplit
    refine ⟨x/g,mem_occupied.mpr ⟨?_,?_,?_⟩,by omega⟩
    · apply (Int.le_ediv_iff_mul_le hg).mpr
      nlinarith only [hxu]
    · apply (Int.ediv_lt_iff_lt_mul hg).mpr
      nlinarith only [hxv]
    · change r+g*(x/g) ∈ A
      rwa [hxsplit]

/-- Uniform estimates on every residue class give a uniform estimate on the
whole set. The error is independent of the interval's location and length. -/
theorem uniform_count_from_residues (A : Set ℤ) {g : ℤ} (hg : 0 < g)
    (δ C : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ r : ℤ, 0 ≤ r → r < g → ∀ u v : ℤ, u ≤ v →
      (count (residueSlice A g r) u v : ℝ) ≤ δ*(v-u)+C) :
    ∀ u v : ℤ, u ≤ v →
      (count A u v : ℝ) ≤ δ*(v-u)+(g:ℝ)*(2*δ+C) := by
  intro u v huv
  have hum := Int.emod_nonneg u (ne_of_gt hg)
  have hvm := Int.emod_lt_of_pos v hg
  have hug := Int.emod_lt_of_pos u hg
  have hvg := Int.emod_nonneg v (ne_of_gt hg)
  have huq := Int.emod_add_mul_ediv u g
  have hvq := Int.emod_add_mul_ediv v g
  have hulo : g*(u/g) ≤ u := by omega
  have hvhi : v ≤ g*(v/g+1) := by nlinarith only [hvq,hvm]
  have hqq : u/g ≤ v/g+1 := by
    have hh := Int.ediv_le_ediv hg huv
    omega
  have hlen : g*(v/g+1-u/g) ≤ v-u+2*g := by nlinarith only [huq,hvq,hug,hvg]
  have hmono : (count A u v : ℝ) ≤ (count A (g*(u/g)) (g*(v/g+1)) : ℝ) := by
    exact_mod_cast count_mono A hulo hvhi
  have hc : ((Finset.Ico 0 g).card : ℝ) = (g:ℝ) := by
    have hh := Int.card_Ico_of_le 0 g (le_of_lt hg)
    simp only [sub_zero] at hh
    exact_mod_cast hh
  have hsum : (count A (g*(u/g)) (g*(v/g+1)) : ℝ) ≤
      (g:ℝ)*(δ*((v/g+1-u/g:ℤ):ℝ)+C) := by
    rw [count_residue_blocks A hg]
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ r ∈ Finset.Ico 0 g, (δ*((v/g+1-u/g:ℤ):ℝ)+C) := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hr0,hrg⟩ := Finset.mem_Ico.mp hr
        simpa only [Int.cast_sub] using h r hr0 hrg _ _ hqq
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hc]
  have hlenR : (g:ℝ)*((v/g+1-u/g:ℤ):ℝ) ≤ (v:ℝ)-(u:ℝ)+2*(g:ℝ) := by
    exact_mod_cast hlen
  have hm := mul_le_mul_of_nonneg_left hlenR hδ
  nlinarith only [hmono,hsum,hm]

def blowUp (A : Set ℤ) (g : ℤ) : Set ℤ := {x | x/g ∈ A}

theorem residueSlice_blowUp (A : Set ℤ) {g r : ℤ} (hg : 0 < g)
    (hr0 : 0 ≤ r) (hrg : r < g) : residueSlice (blowUp A g) g r = A := by
  ext t
  change (r+g*t)/g ∈ A ↔ t ∈ A
  rw [Int.add_mul_ediv_left _ _ (ne_of_gt hg),Int.ediv_eq_zero_of_lt hr0 hrg,zero_add]

theorem blowUp_periodic {A : Set ℤ} {P g : ℤ} (hg : 0 < g)
    (hA : IsPeriodic A P) : IsPeriodic (blowUp A g) (g*P) := by
  intro x
  change (x+g*P)/g ∈ A ↔ x/g ∈ A
  rw [Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  exact hA (x/g)

theorem count_blowUp (A : Set ℤ) {g : ℤ} (hg : 0 < g) (u v : ℤ) :
    count (blowUp A g) (g*u) (g*v) = g.toNat*count A u v := by
  rw [count_residue_blocks _ hg]
  calc
    _ = ∑ r ∈ Finset.Ico 0 g, count A u v := by
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨hr0,hrg⟩ := Finset.mem_Ico.mp hr
      rw [residueSlice_blowUp A hg hr0 hrg]
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Int.card_Ico,sub_zero,Nat.cast_id]

theorem blowUp_upperDensity {A : Set ℤ} {P g : ℤ}
    (hg : 0 < g) (hP : 0 < P) (hA : IsPeriodic A P) :
    upperDensity (blowUp A g) = upperDensity A := by
  have hcount : (count (blowUp A g) 0 (g*P) : ℝ) = (g:ℝ)*(count A 0 P : ℝ) := by
    have hh := count_residue_blocks (blowUp A g) hg 0 P
    simp only [mul_zero] at hh
    rw [hh]
    push_cast
    have hs : ∑ r ∈ Finset.Ico 0 g, (count (residueSlice (blowUp A g) g r) 0 P : ℝ) =
        ∑ r ∈ Finset.Ico 0 g, (count A 0 P : ℝ) := by
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨hr0,hrg⟩ := Finset.mem_Ico.mp hr
      rw [residueSlice_blowUp A hg hr0 hrg]
    rw [hs,Finset.sum_const,nsmul_eq_mul]
    congr 1
    have hh := Int.card_Ico_of_le 0 g (le_of_lt hg)
    simp only [sub_zero] at hh
    exact_mod_cast hh
  rw [periodic_upperDensity (mul_pos hg hP) (blowUp_periodic hg hA),
    periodic_upperDensity hP hA,hcount]
  push_cast
  have hgR : (g:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hg
  exact mul_div_mul_left _ _ hgR

theorem blowUp_lowerDensity {A : Set ℤ} {P g : ℤ}
    (hg : 0 < g) (hP : 0 < P) (hA : IsPeriodic A P) :
    lowerDensity (blowUp A g) = lowerDensity A := by
  rw [periodic_lowerDensity (mul_pos hg hP) (blowUp_periodic hg hA),
    periodic_lowerDensity hP hA]
  rw [←periodic_upperDensity (mul_pos hg hP) (blowUp_periodic hg hA),
    ←periodic_upperDensity hP hA]
  exact blowUp_upperDensity hg hP hA

theorem count_compl (A : Set ℤ) {u v : ℤ} (huv : u ≤ v) :
    (count A u v : ℝ)+(count Aᶜ u v : ℝ) = (v:ℝ)-(u:ℝ) := by
  classical
  have hh : count A u v+count Aᶜ u v = (Finset.Ico u v).card := by
    simpa only [count,occupied,Set.mem_compl_iff] using
      (Finset.card_filter_add_card_filter_not (s:=Finset.Ico u v) (fun x : ℤ => x ∈ A))
  have hlen := Int.card_Ico_of_le u v huv
  have hhI : (count A u v : ℤ)+(count Aᶜ u v : ℤ) = v-u := by
    have hh' : (count A u v : ℤ)+(count Aᶜ u v : ℤ) = ((Finset.Ico u v).card:ℤ) := by
      exact_mod_cast hh
    exact hh'.trans hlen
  exact_mod_cast hhI

theorem uniform_count_from_residues_lower (A : Set ℤ) {g : ℤ} (hg : 0 < g)
    (δ C : ℝ) (hδ : δ ≤ 1)
    (h : ∀ r : ℤ, 0 ≤ r → r < g → ∀ u v : ℤ, u ≤ v →
      δ*(v-u)-C ≤ (count (residueSlice A g r) u v : ℝ)) :
    ∀ u v : ℤ, u ≤ v →
      δ*(v-u)-(g:ℝ)*(2*(1-δ)+C) ≤ (count A u v : ℝ) := by
  have hcompl : ∀ r : ℤ, 0 ≤ r → r < g → ∀ u v : ℤ, u ≤ v →
      (count (residueSlice Aᶜ g r) u v : ℝ) ≤ (1-δ)*(v-u)+C := by
    intro r hr0 hrg u v huv
    have hlo := h r hr0 hrg u v huv
    have hh := count_compl (residueSlice A g r) huv
    have he : residueSlice Aᶜ g r = (residueSlice A g r)ᶜ := rfl
    rw [he]
    nlinarith only [hh,hlo]
  have hup := uniform_count_from_residues Aᶜ hg (1-δ) C (by linarith) hcompl
  intro u v huv
  have hh := count_compl A huv
  have hb := hup u v huv
  nlinarith only [hh,hb]

end NonmixedGap

-- ===== lean/Conjectures/NonmixedGapScaling.lean =====

namespace NonmixedGap

theorem packingDensity_swap (a b k m : ℤ) :
    packingDensity b a m k = packingDensity a b k m := by
  unfold packingDensity
  congr 1
  ext ρ
  constructor
  · rintro ⟨A,hA,hρ⟩
    exact ⟨A,avoids_swap hA,hρ⟩
  · rintro ⟨A,hA,hρ⟩
    exact ⟨A,avoids_swap hA,hρ⟩

theorem formula_swap {a b k m : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (hcop : IsCoprime a b) :
    formula b a m k = formula a b k m := by
  rw [←(nonmixed_gap_density b a m k hb ha hm hk hcop.symm).1,
    packingDensity_swap,(nonmixed_gap_density a b k m ha hb hk hm hcop).1]

theorem uniform_packing_bound_sorted {a b k m U V d r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (hab : b ≤ a)
    (hbez : U*a+V*b=1) (heq : a-b=(k+m+1)*d+r)
    (hr0 : 0 ≤ r) (hrs : r < k+m+1) :
    ∃ C : ℝ, ∀ A : Set ℤ, Avoids A a b k m → ∀ u v : ℤ, u ≤ v →
      (count A u v : ℝ) ≤ densityValue a b k m d r*(v-u)+C := by
  let B := ((k+1)*a+m*b).toNat
  refine ⟨B,?_⟩
  intro A hA
  apply local_block_uniform_upper A _ (densityValue_nonneg ha hb hk hm heq hr0 hrs) B
  intro t ht
  have hAt : Avoids {x | t+x ∈ A} a b k m := avoids_translate hA
  have hzero : 0 ∈ {x | t+x ∈ A} := by simpa using ht
  obtain ⟨L,hL,hLB,hlocal⟩ := anchored_block ha hb hk hm hab hbez heq hr0 hrs hAt hzero
  have hcast : (L.toNat:ℤ) = L := Int.toNat_of_nonneg (le_of_lt hL)
  have hcastR : (L.toNat:ℝ) = (L:ℝ) := by exact_mod_cast hcast
  refine ⟨L.toNat,by omega,Int.toNat_le_toNat hLB,?_⟩
  rw [count_translate] at hlocal
  simpa only [add_zero,hcast,hcastR] using hlocal

theorem uniform_packing_bound {a b k m : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (hcop : IsCoprime a b) :
    ∃ C : ℝ, ∀ A : Set ℤ, Avoids A a b k m → ∀ u v : ℤ, u ≤ v →
      (count A u v : ℝ) ≤ formula a b k m*(v-u)+C := by
  have hsorted : ∀ {a b k m : ℤ}, 0 < a → 0 < b → 0 < k → 0 < m →
      IsCoprime a b → b ≤ a → ∃ C : ℝ, ∀ A : Set ℤ, Avoids A a b k m →
      ∀ u v : ℤ, u ≤ v → (count A u v : ℝ) ≤ formula a b k m*(v-u)+C := by
    intro a b k m ha hb hk hm hcop hab
    obtain ⟨U,V,hbez⟩ := hcop
    let s := k+m+1
    let d := (a-b)/s
    let r := (a-b)%s
    have hs : 0 < s := by dsimp [s]; omega
    have heq : a-b=(k+m+1)*d+r := by
      have hh := Int.emod_add_mul_ediv (a-b) s
      dsimp [s,d,r] at hh ⊢
      nlinarith only [hh]
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hs)
    have hrs : r < k+m+1 := Int.emod_lt_of_pos _ hs
    rw [formula_eq_densityValue ha hb hk hm heq hr0 hrs]
    exact uniform_packing_bound_sorted ha hb hk hm hab hbez heq hr0 hrs
  by_cases hab : b ≤ a
  · exact hsorted ha hb hk hm hcop hab
  · obtain ⟨C,hC⟩ := hsorted hb ha hm hk hcop.symm (by omega)
    refine ⟨C,?_⟩
    intro A hA u v huv
    have hh := hC A (avoids_swap hA) u v huv
    rwa [formula_swap ha hb hk hm hcop] at hh

theorem formula_nonneg {a b k m : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (hcop : IsCoprime a b) :
    0 ≤ formula a b k m := by
  rw [←(nonmixed_gap_density a b k m ha hb hk hm hcop).2]
  exact Loneliness.value_nonneg (speeds a b k m)

theorem avoids_residueSlice {A : Set ℤ} {g a b k m : ℤ}
    (hA : Avoids A (g*a) (g*b) k m) (r : ℤ) :
    Avoids (residueSlice A g r) a b k m := by
  intro t ht i j hi hik hj hjm hij hnext
  apply hA (r+g*t) ht i j hi hik hj hjm hij
  change r+g*(t+(i*a+j*b)) ∈ A at hnext
  convert hnext using 1
  ring

theorem avoids_blowUp {A : Set ℤ} {g a b k m : ℤ} (hg : 0 < g)
    (hA : Avoids A a b k m) : Avoids (blowUp A g) (g*a) (g*b) k m := by
  intro x hx i j hi hik hj hjm hij hnext
  apply hA (x/g) hx i j hi hik hj hjm hij
  change (x+(i*(g*a)+j*(g*b)))/g ∈ A at hnext
  have he : x+(i*(g*a)+j*(g*b)) = x+g*(i*a+j*b) := by ring
  rw [he,Int.add_mul_ediv_left _ _ (ne_of_gt hg)] at hnext
  exact hnext

theorem scaled_upperDensity_le {A : Set ℤ} {g a b k m : ℤ}
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hcop : IsCoprime a b) (hA : Avoids A (g*a) (g*b) k m) :
    upperDensity A ≤ formula a b k m := by
  obtain ⟨C,hC⟩ := uniform_packing_bound ha hb hk hm hcop
  apply uniform_count_upper A _ ((g:ℝ)*(2*formula a b k m+C))
  apply uniform_count_from_residues A hg _ C (formula_nonneg ha hb hk hm hcop)
  intro r hr0 hrg u v huv
  exact hC _ (avoids_residueSlice hA r) u v huv

theorem scaled_packingDensity {g a b k m : ℤ}
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hcop : IsCoprime a b) : packingDensity (g*a) (g*b) k m = formula a b k m := by
  have hbound : BddAbove {ρ : ℝ | ∃ A : Set ℤ,
      Avoids A (g*a) (g*b) k m ∧ ρ=upperDensity A} := by
    refine ⟨formula a b k m,?_⟩
    rintro ρ ⟨A,hA,rfl⟩
    exact scaled_upperDensity_le hg ha hb hk hm hcop hA
  apply le_antisymm
  · apply csSup_le (show {ρ : ℝ | ∃ A : Set ℤ,
        Avoids A (g*a) (g*b) k m ∧ ρ=upperDensity A}.Nonempty from
      ⟨upperDensity ∅,∅,avoids_empty _ _ _ _,rfl⟩)
    rintro ρ ⟨A,hA,rfl⟩
    exact scaled_upperDensity_le hg ha hb hk hm hcop hA
  · obtain ⟨A,P,hP,hperiod,hpack,hvalue⟩ := nonmixed_gap_periodic_optimum a b k m ha hb hk hm hcop
    have hA := (packs_iff_avoids ha hb (le_of_lt hk) (le_of_lt hm)).mp hpack
    have hscale : upperDensity (blowUp A g) = formula a b k m :=
      (blowUp_upperDensity hg hP hperiod).trans hvalue
    rw [←hscale]
    exact le_csSup hbound ⟨blowUp A g,avoids_blowUp hg hA,rfl⟩

end NonmixedGap

-- ===== lean/Conjectures/NonmixedGapGeneral.lean =====

namespace NonmixedGap

/-- Scaling the forbidden differences preserves the certified circle
clearance after scaling the period and window by the same factor. -/
theorem CharacterCertificate.scale {a b k m P p H g : ℤ} (hg : 0 < g)
    (h : CharacterCertificate a b k m P p H) :
    CharacterCertificate (g*a) (g*b) k m (g*P) p (g*H) := by
  refine ⟨mul_pos hg h.period_pos,mul_nonneg (le_of_lt hg) h.window_nonneg,?_,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left h.window_half (le_of_lt hg)
    nlinarith only [hh]
  · let G : ℤ := Int.gcd p (g*P)
    have hG1 : G ∣ p := Int.gcd_dvd_left _ _
    have hG2 : G ∣ g*P := Int.gcd_dvd_right _ _
    have hG : G ∣ g*(Int.gcd p P : ℤ) := by
      rw [Int.gcd_eq_gcd_ab,mul_add]
      apply dvd_add
      · have hh := dvd_mul_of_dvd_left hG1 (g*Int.gcdA p P)
        convert hh using 1
        ring
      · have hh := dvd_mul_of_dvd_left hG2 (Int.gcdB p P)
        convert hh using 1
        ring
    obtain ⟨c,hc⟩ := h.kernel_divides
    rw [hc]
    simpa only [mul_assoc] using dvd_mul_of_dvd_left hG c
  · intro i j hi hik hj hjm hij
    obtain ⟨hlo,hhi⟩ := h.separated i j hi hik hj hjm hij
    have he : p*(i*(g*a)+j*(g*b)) = g*(p*(i*a+j*b)) := by ring
    rw [he,Int.mul_emod_mul_of_pos _ _ hg]
    constructor
    · exact mul_le_mul_of_nonneg_left hlo (le_of_lt hg)
    · have hh := mul_le_mul_of_nonneg_left hhi (le_of_lt hg)
      nlinarith only [hh]

theorem optimal_character_formula {a b k m : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (hcop : IsCoprime a b) :
    ∃ P p H : ℤ, CharacterCertificate a b k m P p H ∧
      (H:ℝ)/(P:ℝ) = formula a b k m := by
  obtain ⟨U,V,hbez⟩ := hcop
  let s := k+m+1
  let d := (a-b)/s
  let r := (a-b)%s
  have hs : 0 < s := by dsimp [s]; omega
  have heq : a-b=(k+m+1)*d+r := by
    have hh := Int.emod_add_mul_ediv (a-b) s
    dsimp [s,d,r] at hh ⊢
    nlinarith only [hh]
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hs)
  have hrs : r < k+m+1 := Int.emod_lt_of_pos _ hs
  rw [formula_eq_densityValue ha hb hk hm heq hr0 hrs]
  exact optimal_character ha hb hk hm hbez heq hr0 hrs

theorem scaled_circleValue {g a b k m : ℤ}
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hcop : IsCoprime a b) : circleValue (g*a) (g*b) k m = formula a b k m := by
  apply le_antisymm
  · apply Loneliness.value_le_of_rat
    intro q
    obtain ⟨P,p,H,hcert,hratio⟩ := rational_character (mul_pos hg ha) (mul_pos hg hb) hk hm q
    obtain ⟨hA,hdensity⟩ := hcert.packing
    have hh := scaled_upperDensity_le hg ha hb hk hm hcop hA
    rw [hdensity] at hh
    rwa [hratio]
  · obtain ⟨P,p,H,hcert,hratio⟩ := optimal_character_formula ha hb hk hm hcop
    have hh := (hcert.scale hg).le_circleValue (mul_pos hg ha) (mul_pos hg hb)
    have hgR : (g:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hg
    have he : ((g*H:ℤ):ℝ)/((g*P:ℤ):ℝ) = (H:ℝ)/(P:ℝ) := by
      push_cast
      exact mul_div_mul_left _ _ hgR
    rwa [he,hratio] at hh

/-- The noncoprime extension: the exact density and circle value are those of
the gap lengths divided by their greatest common divisor. -/
theorem nonmixed_gap_density_general (a b k m : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) :
    packingDensity a b k m = formula (a/(Int.gcd a b : ℤ)) (b/(Int.gcd a b : ℤ)) k m ∧
    circleValue a b k m = formula (a/(Int.gcd a b : ℤ)) (b/(Int.gcd a b : ℤ)) k m := by
  have hgN := Int.gcd_pos_of_ne_zero_left b (ne_of_gt ha)
  let g : ℤ := Int.gcd a b
  have hg : 0 < g := by dsimp [g]; exact_mod_cast hgN
  obtain ⟨a',b',hcop,ha',hb'⟩ := Int.exists_gcd_one hgN
  have hea : a=g*a' := by dsimp [g]; nlinarith only [ha']
  have heb : b=g*b' := by dsimp [g]; nlinarith only [hb']
  have ha'p : 0 < a' := by rw [hea] at ha; exact pos_of_mul_pos_right ha (le_of_lt hg)
  have hb'p : 0 < b' := by rw [heb] at hb; exact pos_of_mul_pos_right hb (le_of_lt hg)
  have hca : a/(Int.gcd a b : ℤ)=a' := by
    change a/g=a'
    rw [hea,Int.mul_ediv_cancel_left _ (ne_of_gt hg)]
  have hcb : b/(Int.gcd a b : ℤ)=b' := by
    change b/g=b'
    rw [heb,Int.mul_ediv_cancel_left _ (ne_of_gt hg)]
  rw [hca,hcb]
  have hcop' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  constructor
  · rw [hea,heb]
    exact scaled_packingDensity hg ha'p hb'p hk hm hcop'
  · rw [hea,heb]
    exact scaled_circleValue hg ha'p hb'p hk hm hcop'

theorem nonmixed_gap_general_periodic_optimum (a b k m : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) :
    ∃ (A : Set ℤ) (P : ℤ), 0 < P ∧ IsPeriodic A P ∧ Packs A (tile a b k m) ∧
      upperDensity A = packingDensity a b k m := by
  have hgN := Int.gcd_pos_of_ne_zero_left b (ne_of_gt ha)
  let g : ℤ := Int.gcd a b
  have hg : 0 < g := by dsimp [g]; exact_mod_cast hgN
  obtain ⟨a',b',hcop,ha',hb'⟩ := Int.exists_gcd_one hgN
  have hea : a=g*a' := by dsimp [g]; nlinarith only [ha']
  have heb : b=g*b' := by dsimp [g]; nlinarith only [hb']
  have ha'p : 0 < a' := by rw [hea] at ha; exact pos_of_mul_pos_right ha (le_of_lt hg)
  have hb'p : 0 < b' := by rw [heb] at hb; exact pos_of_mul_pos_right hb (le_of_lt hg)
  have hcop' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  obtain ⟨A,P,hP,hperiod,hpack,hvalue⟩ := nonmixed_gap_periodic_optimum a' b' k m ha'p hb'p hk hm hcop'
  have hA := (packs_iff_avoids ha'p hb'p (le_of_lt hk) (le_of_lt hm)).mp hpack
  refine ⟨blowUp A g,g*P,mul_pos hg hP,blowUp_periodic hg hperiod,?_,?_⟩
  · apply (packs_iff_avoids ha hb (le_of_lt hk) (le_of_lt hm)).mpr
    rw [hea,heb]
    exact avoids_blowUp hg hA
  · rw [blowUp_upperDensity hg hP hperiod,hvalue,hea,heb]
    exact (scaled_packingDensity hg ha'p hb'p hk hm hcop').symm

theorem example_five_three_two_two :
    packingDensity 5 3 2 2 = 3/19 ∧ circleValue 5 3 2 2 = 3/19 := by
  have hh := nonmixed_gap_density 5 3 2 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
  norm_num [formula] at hh ⊢
  exact hh

theorem example_five_three_two_two_packing :
    Packs {t : ℤ | t%19 < 3} (tile 5 3 2 2) ∧
      upperDensity {t : ℤ | t%19 < 3} = 3/19 := by
  have hcert : CharacterCertificate 5 3 2 2 19 1 3 := by
    refine ⟨by norm_num,by norm_num,by norm_num,by decide,?_⟩
    intro i j hi hik hj hjm hij
    have hlo : 0 ≤ i*5+j*3 := by omega
    have hhi : i*5+j*3 < 19 := by omega
    rw [one_mul,Int.emod_eq_of_lt hlo hhi]
    constructor <;> omega
  obtain ⟨hA,hdensity⟩ := hcert.packing
  have he : modularWindow 19 1 3 = {t : ℤ | t%19 < 3} := by
    ext t
    simp only [modularWindow,Set.mem_ofPred_eq,one_mul]
  rw [he] at hA hdensity
  exact ⟨(packs_iff_avoids (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr hA,
    hdensity⟩

end NonmixedGap


namespace Prove2MeNonmixedGapDensity

open scoped Classical

private lemma mem_source_differences_iff (a b k m : ℕ) (x : ℤ) :
    x ∈ (NonmixedGap.differences (a:ℤ) (b:ℤ) (k:ℤ) (m:ℤ) : Finset ℤ) ↔
      x ∈ differences a b k m := by
  rw [NonmixedGap.mem_differences]
  unfold differences
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, hi, hik, hj, hjm, hij, hx⟩
    let ii : ℕ := i.toNat
    let jj : ℕ := j.toNat
    have hii : (ii : ℤ) = i := Int.toNat_of_nonneg hi
    have hjj : (jj : ℤ) = j := Int.toNat_of_nonneg hj
    have hik' : ii ≤ k := by
      have : (ii : ℤ) ≤ (k : ℤ) := by omega
      exact_mod_cast this
    have hjm' : jj ≤ m := by
      have : (jj : ℤ) ≤ (m : ℤ) := by omega
      exact_mod_cast this
    have hij' : 0 < ii + jj := by
      have : (0 : ℤ) < (ii : ℤ) + (jj : ℤ) := by omega
      exact_mod_cast this
    refine ⟨ii, jj, hik', hjm', hij', ?_⟩
    rw [hx]
    push_cast
    rw [hii, hjj]
  · rintro ⟨i, j, hik, hjm, hij, hx⟩
    refine ⟨(i : ℤ), (j : ℤ), by positivity, by exact_mod_cast hik,
      by positivity, by exact_mod_cast hjm, by exact_mod_cast hij, ?_⟩
    rw [hx]
    push_cast
    ring

private lemma avoids_iff (a b k m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (A : Set ℤ) :
    Avoids (differences a b k m) A ↔
      NonmixedGap.Avoids A (a:ℤ) (b:ℤ) (k:ℤ) (m:ℤ) := by
  constructor
  · intro hP t ht i j hi hik hj hjm hij
    intro hmem
    have hsrc : i * (a:ℤ) + j * (b:ℤ) ∈
        (NonmixedGap.differences (a:ℤ) (b:ℤ) (k:ℤ) (m:ℤ) : Finset ℤ) :=
      NonmixedGap.mem_differences.mpr ⟨i, j, hi, hik, hj, hjm, hij, rfl⟩
    have hplat : i * (a:ℤ) + j * (b:ℤ) ∈ differences a b k m := by
      exact (mem_source_differences_iff a b k m _).mp hsrc
    have hdiff : t + (i * (a:ℤ) + j * (b:ℤ)) - t ∈ differences a b k m := by
      simpa using hplat
    exact hP t ht (t + (i * (a:ℤ) + j * (b:ℤ))) hmem hdiff
  · intro hN x hx y hy hdiff
    have hsrc : y - x ∈
        (NonmixedGap.differences (a:ℤ) (b:ℤ) (k:ℤ) (m:ℤ) : Finset ℤ) := by
      exact (mem_source_differences_iff a b k m (y - x)).mpr hdiff
    obtain ⟨i, j, hi, hik, hj, hjm, hij, hw⟩ :=
      NonmixedGap.mem_differences.mp hsrc
    have hyeq : y = x + (i * (a:ℤ) + j * (b:ℤ)) := by
      linarith only [hw]
    have hmem : x + (i * (a:ℤ) + j * (b:ℤ)) ∈ A := by
      rwa [← hyeq]
    exact hN x hx i j hi hik hj hjm hij hmem

private lemma formula_eq_predicted (a b k m : ℕ) :
    NonmixedGap.formula (a:ℤ) (b:ℤ) (k:ℤ) (m:ℤ) = predicted a b k m := by
  unfold NonmixedGap.formula predicted
  dsimp only
  split_ifs with h0 hle
  · rfl
  · push_cast
    ring
  · push_cast
    ring


private lemma card_filter_range_eq_count (A : Set ℤ) (N : ℕ) :
    (((Finset.range N).image (fun a : ℕ => (a : ℤ))).filter
      (fun z : ℤ => z ∈ A)).card =
      NonmixedGap.count A 0 (N : ℤ) := by
  classical
  have hrange : ((Finset.range N).image (fun a : ℕ => (a : ℤ))) =
      Finset.Ico (0 : ℤ) (N : ℤ) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨by positivity, ?_⟩
      exact_mod_cast ha
    · rintro ⟨hz0, hzN⟩
      refine ⟨z.toNat, ?_, Int.toNat_of_nonneg hz0⟩
      have : (z.toNat : ℤ) < (N : ℤ) := by omega
      exact_mod_cast this
  rw [hrange]
  unfold NonmixedGap.count NonmixedGap.occupied
  rfl

private lemma prefixDensity_eq_count (A : Set ℤ) (N : ℕ) :
    prefixDensity A N = (NonmixedGap.count A 0 (N : ℤ) : ℝ) / (N : ℝ) := by
  unfold prefixDensity
  have hdo : (do let a ← Finset.range N; pure (a : ℤ) : Finset ℤ) =
      (Finset.range N).image (fun a : ℕ => (a : ℤ)) := by
    ext z
    simp [Finset.mem_image]
  rw [hdo, card_filter_range_eq_count]

private lemma prefix_limsup_le {A : Set ℤ} {δ C : ℝ}
    (h : ∀ u v : ℤ, u ≤ v →
      (NonmixedGap.count A u v : ℝ) ≤ δ * (v - u) + C) :
    Filter.limsup (prefixDensity A) Filter.atTop ≤ δ := by
  have hbdd : Filter.atTop.IsBoundedUnder (· ≥ ·) (prefixDensity A) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ prefixDensity A N
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [prefixDensity_eq_count]
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.limsup_le_of_le hbdd.isCoboundedUnder_le
  have he : ∀ᶠ N : ℕ in Filter.atTop, C / (N : ℝ) < ε :=
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)
  filter_upwards [he, Filter.eventually_ge_atTop 1] with N hCN hN1
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hc := h 0 (N : ℤ) (by omega)
  have hc' : (NonmixedGap.count A 0 (N : ℤ) : ℝ) ≤ δ * (N : ℝ) + C := by
    simpa using hc
  rw [prefixDensity_eq_count, div_le_iff₀ hn]
  rw [div_lt_iff₀ hn] at hCN
  nlinarith only [hc', hCN]

private lemma prefix_upper_le_coprime {A : Set ℤ} {g a b k m : ℤ}
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hcop : IsCoprime a b)
    (hA : NonmixedGap.Avoids A (g * a) (g * b) k m) :
    Filter.limsup (prefixDensity A) Filter.atTop ≤ NonmixedGap.formula a b k m := by
  obtain ⟨C, hC⟩ := NonmixedGap.uniform_packing_bound ha hb hk hm hcop
  have hδ : 0 ≤ NonmixedGap.formula a b k m :=
    NonmixedGap.formula_nonneg ha hb hk hm hcop
  apply prefix_limsup_le (A := A) (δ := NonmixedGap.formula a b k m)
    (C := (g : ℝ) * (2 * NonmixedGap.formula a b k m + C))
  refine NonmixedGap.uniform_count_from_residues A hg
    (NonmixedGap.formula a b k m) C hδ ?_
  intro r hr0 hrg u v huv
  exact hC (NonmixedGap.residueSlice A g r)
    (NonmixedGap.avoids_residueSlice hA r) u v huv

private lemma prefix_upper_le_of_avoids {A : Set ℤ} {a b k m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    (hA : NonmixedGap.Avoids A (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ)) :
    Filter.limsup (prefixDensity A) Filter.atTop ≤
      predicted (a / Nat.gcd a b) (b / Nat.gcd a b) k m := by
  have hgN : 0 < Int.gcd (a : ℤ) (b : ℤ) := by
    apply Int.gcd_pos_of_ne_zero_left
    have : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
    exact ne_of_gt this
  let g : ℤ := Int.gcd (a : ℤ) (b : ℤ)
  have hg : 0 < g := by dsimp [g]; exact_mod_cast hgN
  obtain ⟨a', b', hcop, ha', hb'⟩ := Int.exists_gcd_one hgN
  have hea : (a : ℤ) = g * a' := by
    rw [ha']; dsimp [g]; ring
  have heb : (b : ℤ) = g * b' := by
    rw [hb']; dsimp [g]; ring
  have ha'p : 0 < a' := by
    have hpos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
    rw [hea] at hpos
    exact pos_of_mul_pos_right hpos (le_of_lt hg)
  have hb'p : 0 < b' := by
    have hpos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
    rw [heb] at hpos
    exact pos_of_mul_pos_right hpos (le_of_lt hg)
  have hA' : NonmixedGap.Avoids A (g * a') (g * b') (k : ℤ) (m : ℤ) := by
    rw [← hea, ← heb]
    exact hA
  have hbound := prefix_upper_le_coprime hg ha'p hb'p
    (by exact_mod_cast hk) (by exact_mod_cast hm)
    (Int.isCoprime_iff_gcd_eq_one.mpr hcop) hA'
  have hqa : a' = ((a / Nat.gcd a b : ℕ) : ℤ) := by
    have hca : (a : ℤ) / (Int.gcd (a : ℤ) (b : ℤ) : ℤ) = a' := by
      change (a : ℤ) / g = a'
      rw [hea, Int.mul_ediv_cancel_left _ (ne_of_gt hg)]
    rw [Int.gcd_natCast_natCast] at hca
    exact hca.symm.trans (Int.natCast_div a (Nat.gcd a b))
  have hqb : b' = ((b / Nat.gcd a b : ℕ) : ℤ) := by
    have hcb : (b : ℤ) / (Int.gcd (a : ℤ) (b : ℤ) : ℤ) = b' := by
      change (b : ℤ) / g = b'
      rw [heb, Int.mul_ediv_cancel_left _ (ne_of_gt hg)]
    rw [Int.gcd_natCast_natCast] at hcb
    exact hcb.symm.trans (Int.natCast_div b (Nat.gcd a b))
  have hform : NonmixedGap.formula a' b' (k : ℤ) (m : ℤ) =
      predicted (a / Nat.gcd a b) (b / Nat.gcd a b) k m := by
    rw [hqa, hqb]
    exact formula_eq_predicted (a / Nat.gcd a b) (b / Nat.gcd a b) k m
  rwa [hform] at hbound

private lemma periodic_prefix_upperDensity_eq (A : Set ℤ) {P : ℤ}
    (hP : 0 < P) (hA : NonmixedGap.IsPeriodic A P) :
    Filter.limsup (prefixDensity A) Filter.atTop =
      (NonmixedGap.count A 0 P : ℝ) / (P : ℝ) := by
  let ρ : ℝ := (NonmixedGap.count A 0 P : ℝ) / (P : ℝ)
  have htend : Filter.Tendsto (prefixDensity A) Filter.atTop (𝓝 ρ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hconst : Filter.Tendsto (fun N : ℕ => (P : ℝ) / (N : ℝ))
        Filter.atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (P : ℝ)
    obtain ⟨N0, hN0⟩ :=
      Filter.eventually_atTop.mp (hconst.eventually (gt_mem_nhds hε))
    refine ⟨max N0 1, ?_⟩
    intro N hN
    have hN0le : N0 ≤ N := le_trans (le_max_left _ _) hN
    have hNge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNge1
    have hεN : (P : ℝ) / (N : ℝ) < ε := hN0 N hN0le
    obtain ⟨hlo, hhi⟩ := NonmixedGap.periodic_interval_bounds hP hA 0 (N : ℤ) (by omega)
    have hlo' : ρ * (N : ℝ) - (P : ℝ) ≤
        (NonmixedGap.count A 0 (N : ℤ) : ℝ) := by
      simpa [ρ] using hlo
    have hhi' : (NonmixedGap.count A 0 (N : ℤ) : ℝ) ≤
        ρ * (N : ℝ) + (P : ℝ) := by
      simpa [ρ] using hhi
    have hleft : ρ - (P : ℝ) / (N : ℝ) ≤
        (NonmixedGap.count A 0 (N : ℤ) : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hn]
      have hmul : (ρ - (P : ℝ) / (N : ℝ)) * (N : ℝ) = ρ * (N : ℝ) - (P : ℝ) := by
        field_simp
      rw [hmul]
      exact hlo'
    have hright : (NonmixedGap.count A 0 (N : ℤ) : ℝ) / (N : ℝ) ≤
        ρ + (P : ℝ) / (N : ℝ) := by
      rw [div_le_iff₀ hn]
      have hmul : (ρ + (P : ℝ) / (N : ℝ)) * (N : ℝ) = ρ * (N : ℝ) + (P : ℝ) := by
        field_simp
      rw [hmul]
      exact hhi'
    rw [prefixDensity_eq_count, Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact htend.limsup_eq

private lemma distanceToInteger_eq_distance (x : ℝ) :
    distanceToInteger x = Loneliness.distance x := by
  unfold distanceToInteger Loneliness.distance
  dsimp only
  rw [abs_sub_round_eq_min]
  unfold Int.fract
  rfl

private lemma nat_mem_speeds_iff (a b k m : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (d : ℕ) :
    d ∈ NonmixedGap.speeds (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ) ↔
      (d : ℤ) ∈ differences a b k m := by
  rw [NonmixedGap.mem_speeds (by exact_mod_cast ha) (by exact_mod_cast hb)]
  unfold differences
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, hi, hik, hj, hjm, hij, hd⟩
    have hi0 : 0 ≤ i := hi
    have hj0 : 0 ≤ j := hj
    let ii : ℕ := i.toNat
    let jj : ℕ := j.toNat
    have hii : (ii : ℤ) = i := Int.toNat_of_nonneg hi0
    have hjj : (jj : ℤ) = j := Int.toNat_of_nonneg hj0
    have hik' : ii ≤ k := by
      have : (ii : ℤ) ≤ (k : ℤ) := by omega
      exact_mod_cast this
    have hjm' : jj ≤ m := by
      have : (jj : ℤ) ≤ (m : ℤ) := by omega
      exact_mod_cast this
    have hij' : 0 < ii + jj := by
      have : (0 : ℤ) < (ii : ℤ) + (jj : ℤ) := by omega
      exact_mod_cast this
    refine ⟨ii, jj, hik', hjm', hij', ?_⟩
    have hcast : (d : ℤ) = ((ii * a + jj * b : ℕ) : ℤ) := by
      rw [hd]
      push_cast
      rw [hii, hjj]
    exact_mod_cast hcast
  · rintro ⟨i, j, hik, hjm, hij, hd⟩
    refine ⟨(i : ℤ), (j : ℤ), by positivity, by exact_mod_cast hik,
      by positivity, by exact_mod_cast hjm, by exact_mod_cast hij, ?_⟩
    have hcast : ((d : ℤ) : ℤ) = ((i : ℤ) * (a : ℤ) + (j : ℤ) * (b : ℤ)) := by
      rw [hd]
      push_cast
      ring
    simpa using hcast

private lemma clearance_speeds_eq_sInf (a b k m : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) (t : ℝ) :
    Loneliness.clearance (NonmixedGap.speeds (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ)) t =
      sInf ((fun d : ℤ => distanceToInteger ((d : ℝ) * t)) '' differences a b k m) := by
  let L : List ℕ := NonmixedGap.speeds (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ)
  let S : Set ℝ := (fun d : ℤ => distanceToInteger ((d : ℝ) * t)) '' differences a b k m
  have hne : L ≠ [] := NonmixedGap.speeds_nonempty
    (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hk) (by exact_mod_cast hm)
  have hSnon : S.Nonempty := by
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil L hne
    have hz : (d : ℤ) ∈ differences a b k m :=
      (nat_mem_speeds_iff a b k m ha hb hk hm d).mp hd
    exact ⟨distanceToInteger (((d : ℤ) : ℝ) * t), ⟨(d : ℤ), hz, rfl⟩⟩
  have hSlow : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro x ⟨z, hz, rfl⟩
    change 0 ≤ distanceToInteger ((z : ℝ) * t)
    rw [distanceToInteger_eq_distance]
    exact Loneliness.distance_nonneg _
  have hle1 : sInf S ≤ Loneliness.clearance L t := by
    obtain ⟨d, hdL, hclear⟩ := Loneliness.clearance_eq_member hne t
    have hz : (d : ℤ) ∈ differences a b k m :=
      (nat_mem_speeds_iff a b k m ha hb hk hm d).mp hdL
    have helem : distanceToInteger (((d : ℤ) : ℝ) * t) ∈ S :=
      ⟨(d : ℤ), hz, rfl⟩
    have hcs := csInf_le hSlow helem
    rw [hclear, ← distanceToInteger_eq_distance]
    simpa using hcs
  have hle2 : Loneliness.clearance L t ≤ sInf S := by
    apply le_csInf hSnon
    rintro x ⟨z, hz, rfl⟩
    have hzsrc : z ∈ (NonmixedGap.differences (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ) : Finset ℤ) :=
      (mem_source_differences_iff a b k m z).mpr hz
    obtain ⟨i, j, hi, hik, hj, hjm, hij, hw⟩ :=
      NonmixedGap.mem_differences.mp hzsrc
    have hzpos : 0 < z := by
      rw [hw]
      exact NonmixedGap.difference_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
        hi hj hij
    let d : ℕ := z.toNat
    have hzd : (d : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hzpos)
    have hdmem : d ∈ L := by
      apply (nat_mem_speeds_iff a b k m ha hb hk hm d).mpr
      simpa [hzd] using hz
    have hcl := Loneliness.clearance_le_of_mem hdmem t
    have hdR : (d : ℝ) = (z : ℝ) := by exact_mod_cast hzd
    change Loneliness.clearance L t ≤ distanceToInteger ((z : ℝ) * t)
    rw [distanceToInteger_eq_distance]
    simpa [hdR] using hcl
  exact le_antisymm hle2 hle1

private lemma circleDensity_eq_circleValue (a b k m : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) :
    circleDensity (differences a b k m) =
      NonmixedGap.circleValue (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ) := by
  have hfun : ∀ t : ℝ,
      sInf ((fun d : ℤ => distanceToInteger ((d : ℝ) * t)) '' differences a b k m) =
        Loneliness.clearance (NonmixedGap.speeds (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ)) t := by
    intro t
    exact (clearance_speeds_eq_sInf a b k m ha hb hk hm t).symm
  have hset : ((fun t : ℝ =>
      sInf ((fun d : ℤ => distanceToInteger ((d : ℝ) * t)) '' differences a b k m)) ''
        Set.Icc (0 : ℝ) 1) =
      ((Loneliness.clearance (NonmixedGap.speeds (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ))) ''
        Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (hfun t).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, hfun t⟩
  unfold circleDensity NonmixedGap.circleValue Loneliness.value
  rw [hset]

private lemma source_circle_eq_predicted (a b k m : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) :
    NonmixedGap.circleValue (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ) =
      predicted (a / Nat.gcd a b) (b / Nat.gcd a b) k m := by
  have h := (NonmixedGap.nonmixed_gap_density_general (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ)
    (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hk) (by exact_mod_cast hm)).2
  rw [h]
  have hgcast : (Int.gcd (a : ℤ) (b : ℤ) : ℤ) = (Nat.gcd a b : ℤ) := by
    exact congrArg (fun n : ℕ => (n : ℤ)) (Int.gcd_natCast_natCast a b)
  have hqa : (a : ℤ) / (Int.gcd (a : ℤ) (b : ℤ) : ℤ) =
      ((a / Nat.gcd a b : ℕ) : ℤ) := by
    rw [hgcast]
    exact (Int.natCast_div a (Nat.gcd a b)).symm
  have hqb : (b : ℤ) / (Int.gcd (a : ℤ) (b : ℤ) : ℤ) =
      ((b / Nat.gcd a b : ℕ) : ℤ) := by
    rw [hgcast]
    exact (Int.natCast_div b (Nat.gcd a b)).symm
  rw [hqa, hqb]
  exact formula_eq_predicted (a / Nat.gcd a b) (b / Nat.gcd a b) k m

private lemma source_packing_eq_predicted (a b k m : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) :
    NonmixedGap.packingDensity (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ) =
      predicted (a / Nat.gcd a b) (b / Nat.gcd a b) k m := by
  have h := (NonmixedGap.nonmixed_gap_density_general (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ)
    (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hk) (by exact_mod_cast hm)).1
  rw [h]
  have hgcast : (Int.gcd (a : ℤ) (b : ℤ) : ℤ) = (Nat.gcd a b : ℤ) := by
    exact congrArg (fun n : ℕ => (n : ℤ)) (Int.gcd_natCast_natCast a b)
  have hqa : (a : ℤ) / (Int.gcd (a : ℤ) (b : ℤ) : ℤ) =
      ((a / Nat.gcd a b : ℕ) : ℤ) := by
    rw [hgcast]
    exact (Int.natCast_div a (Nat.gcd a b)).symm
  have hqb : (b : ℤ) / (Int.gcd (a : ℤ) (b : ℤ) : ℤ) =
      ((b / Nat.gcd a b : ℕ) : ℤ) := by
    rw [hgcast]
    exact (Int.natCast_div b (Nat.gcd a b)).symm
  rw [hqa, hqb]
  exact formula_eq_predicted (a / Nat.gcd a b) (b / Nat.gcd a b) k m

private lemma packingDensity_eq_predicted (a b k m : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) :
    packingDensity (differences a b k m) =
      predicted (a / Nat.gcd a b) (b / Nat.gcd a b) k m := by
  let val : ℝ := predicted (a / Nat.gcd a b) (b / Nat.gcd a b) k m
  have hbound : ∀ A : Set ℤ, Avoids (differences a b k m) A →
      Filter.limsup (prefixDensity A) Filter.atTop ≤ val := by
    intro A hA
    have hsrc := (avoids_iff a b k m ha hb A).mp hA
    exact prefix_upper_le_of_avoids ha hb hk hm hsrc
  have hBdd : BddAbove {s : ℝ | ∃ A : Set ℤ,
      Avoids (differences a b k m) A ∧ s = upperDensity A} := by
    refine ⟨val, ?_⟩
    rintro s ⟨A, hA, rfl⟩
    exact hbound A hA
  apply le_antisymm
  · apply csSup_le (show {s : ℝ | ∃ A : Set ℤ,
        Avoids (differences a b k m) A ∧ s = upperDensity A}.Nonempty from
      ⟨upperDensity ∅, ∅, by intro x hx; exact hx.elim, rfl⟩)
    rintro s ⟨A, hA, rfl⟩
    exact hbound A hA
  · obtain ⟨A, P, hP, hper, hpack, hup⟩ :=
      NonmixedGap.nonmixed_gap_general_periodic_optimum (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ)
        (by exact_mod_cast ha) (by exact_mod_cast hb)
        (by exact_mod_cast hk) (by exact_mod_cast hm)
    have hsrcA : NonmixedGap.Avoids A (a : ℤ) (b : ℤ) (k : ℤ) (m : ℤ) :=
      (NonmixedGap.packs_iff_avoids (by exact_mod_cast ha) (by exact_mod_cast hb)
        (by exact_mod_cast hk.le) (by exact_mod_cast hm.le)).mp hpack
    have hplatA : Avoids (differences a b k m) A :=
      (avoids_iff a b k m ha hb A).mpr hsrcA
    have hpref := periodic_prefix_upperDensity_eq A hP hper
    have hsrcUp := NonmixedGap.periodic_upperDensity hP hper
    have hsrcPack := source_packing_eq_predicted a b k m ha hb hk hm
    have hupval : upperDensity A = val := by
      unfold upperDensity
      rw [hpref, ← hsrcUp, hup, hsrcPack]
    have hmem : val ∈ {s : ℝ | ∃ A : Set ℤ,
        Avoids (differences a b k m) A ∧ s = upperDensity A} := by
      refine ⟨A, hplatA, ?_⟩
      exact hupval.symm
    exact le_csSup hBdd hmem



end Prove2MeNonmixedGapDensity

theorem solution (a b k m : ℕ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) :
    let D := differences a b k m
    let value := predicted (a / Nat.gcd a b) (b / Nat.gcd a b) k m
    packingDensity D = value ∧ circleDensity D = value := by
  dsimp only
  constructor
  · exact packingDensity_eq_predicted a b k m ha hb hk hm
  · rw [circleDensity_eq_circleValue a b k m ha hb hk hm]
    exact source_circle_eq_predicted a b k m ha hb hk hm
