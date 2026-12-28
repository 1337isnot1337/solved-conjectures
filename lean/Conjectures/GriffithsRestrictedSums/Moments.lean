import Conjectures.GriffithsRestrictedSums.Pairs
import Conjectures.GriffithsRestrictedSums.Tuples
import Conjectures.GriffithsRestrictedSums.Window
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Factorial moments of the number of coincident sums

For a subset `T` let `R` be the number of other subsets with the same sum of offsets. We compare
the factorial moments of `R` over the uniform choices with powers of an explicit number `λ`, and
deduce an estimate for the expectation of `1 / (1 + R)`.
-/

namespace GriffithsRestrictedSums

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Products of factors with private coordinates -/

lemma sum_update {Λ : ℕ} (i : ι) (f : (ι → Fin Λ) → ℝ) :
    ∑ ω, ∑ y, f (Function.update ω i y) = Λ * ∑ ω, f ω := by
  rw [← Fintype.sum_prod_type' (f := fun ω y => f (Function.update ω i y))]
  let e : (ι → Fin Λ) × Fin Λ ≃ (ι → Fin Λ) × Fin Λ := Function.Involutive.toPerm
    (fun x => (Function.update x.1 i x.2, x.1 i)) fun x => by simp
  rw [Fintype.sum_equiv e (fun x => f (Function.update x.1 i x.2)) (fun x => f x.1)
    (fun x => rfl), Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sum]

lemma sum_update_two {Λ : ℕ} (i i' : ι) (f : (ι → Fin Λ) → ℝ) :
    ∑ ω, ∑ y', ∑ y, f (Function.update (Function.update ω i y) i' y') =
      (Λ : ℝ) ^ 2 * ∑ ω, f ω := by
  have h1 := sum_update i' f
  have h2 := sum_update i fun ω => ∑ y', f (Function.update ω i' y')
  rw [h1] at h2
  have h3 : ∑ ω, ∑ y', ∑ y, f (Function.update (Function.update ω i y) i' y') =
      ∑ ω, ∑ y, ∑ y', f (Function.update (Function.update ω i y) i' y') :=
    sum_congr rfl fun ω _ => sum_comm
  rw [h3, h2]; ring

lemma prod_average {Λ r : ℕ} (hΛ : 0 < Λ) (F : Fin r → (ι → Fin Λ) → ℝ) (hF : ∀ k ω, 0 ≤ F k ω)
    {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : ∀ k, ∃ i i', (∀ l ≠ k, ∀ ω y y',
        F l (Function.update (Function.update ω i y) i' y') = F l ω) ∧
      ∀ ω, |∑ y', ∑ y, F k (Function.update (Function.update ω i y) i' y') - (Λ : ℝ) ^ 2 * c| ≤
        (Λ : ℝ) ^ 2 * e) (s : Finset (Fin r)) :
    |∑ ω, ∏ k ∈ s, F k ω - (Λ : ℝ) ^ Fintype.card ι * c ^ s.card| ≤
      (Λ : ℝ) ^ Fintype.card ι * ((c + e) ^ s.card - c ^ s.card) := by
  have hΛ' : (0 : ℝ) < Λ := by exact_mod_cast hΛ
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    obtain ⟨i, i', h1, h2⟩ := h k
    set H : (ι → Fin Λ) → ℝ := fun ω => ∏ k ∈ s, F k ω
    have hH : ∀ ω, 0 ≤ H ω := fun ω => prod_nonneg fun k _ => hF k ω
    have e1 : (Λ : ℝ) ^ 2 * ∑ ω, F k ω * H ω =
        ∑ ω, H ω * ∑ y', ∑ y, F k (Function.update (Function.update ω i y) i' y') := by
      rw [← sum_update_two i i' fun ω => F k ω * H ω]
      refine sum_congr rfl fun ω _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y' _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have : H (Function.update (Function.update ω i y) i' y') = H ω :=
        prod_congr rfl fun l hl => h1 l (fun e => hk (e ▸ hl)) ω y y'
      rw [this, mul_comm]
    have e2 : |(Λ : ℝ) ^ 2 * ∑ ω, F k ω * H ω - (Λ : ℝ) ^ 2 * (c * ∑ ω, H ω)| ≤
        (Λ : ℝ) ^ 2 * (e * ∑ ω, H ω) := by
      rw [e1, mul_sum _ _ c, mul_sum, mul_sum _ _ e, mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
      rw [show H ω * ∑ y', ∑ y, F k (Function.update (Function.update ω i y) i' y') -
        (Λ : ℝ) ^ 2 * (c * H ω) = H ω *
          (∑ y', ∑ y, F k (Function.update (Function.update ω i y) i' y') - (Λ : ℝ) ^ 2 * c) by ring,
        abs_mul, abs_of_nonneg (hH ω)]
      calc _ ≤ H ω * ((Λ : ℝ) ^ 2 * e) := mul_le_mul_of_nonneg_left (h2 ω) (hH ω)
        _ = _ := by ring
    have e3 : |∑ ω, F k ω * H ω - c * ∑ ω, H ω| ≤ e * ∑ ω, H ω := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Λ : ℝ) ^ 2)] at e2
      exact le_of_mul_le_mul_left e2 (by positivity)
    simp only [prod_insert hk, card_insert_of_notMem hk]
    change |∑ ω, H ω - _| ≤ _ at ih
    change |∑ ω, F k ω * H ω - _| ≤ _
    have i1 := abs_le.1 ih
    have i3 := abs_le.1 e3
    have i4 : e * ∑ ω, H ω ≤ e * ((Λ : ℝ) ^ Fintype.card ι * (c + e) ^ s.card) :=
      mul_le_mul_of_nonneg_left (by linarith) he
    have i5 := mul_le_mul_of_nonneg_left i1.1 hc
    have i6 := mul_le_mul_of_nonneg_left i1.2 hc
    rw [abs_le, pow_succ, pow_succ]
    constructor <;> linarith

/-! ### Splitting families along `P` -/

lemma sum_split (P : Finset ι) {r : ℕ} (F : (Fin r → Finset ι) → ℝ) :
    ∑ v, F v = ∑ u ∈ Fintype.piFinset fun _ : Fin r => P.powerset,
      ∑ D ∈ Fintype.piFinset fun _ : Fin r => Pᶜ.powerset, F fun k => u k ∪ D k := by
  refine Eq.trans ?_ (sum_product' _ _ fun u D : Fin r → Finset ι => F fun k => u k ∪ D k)
  symm
  refine sum_nbij' (fun x k => x.1 k ∪ x.2 k) (fun v => (fun k => v k ∩ P, fun k => v k ∩ Pᶜ))
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro v _
    simp only [mem_product, Fintype.mem_piFinset, mem_powerset]
    exact ⟨fun k => inter_subset_right, fun k => inter_subset_right⟩
  · rintro ⟨u, D⟩ h
    simp only [mem_product, Fintype.mem_piFinset, mem_powerset] at h
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · ext i
      have a1 := h.1 k
      have a2 := h.2 k
      have h1 := @a1 i
      have h2 := @a2 i
      simp only [mem_compl] at h2
      simp only [mem_inter, mem_union]; tauto
    · ext i
      have a1 := h.1 k
      have a2 := h.2 k
      have h1 := @a1 i
      have h2 := @a2 i
      simp only [mem_compl] at h2
      simp only [mem_inter, mem_union, mem_compl]; tauto
  · intro v _
    funext k; ext i
    simp only [mem_inter, mem_union, mem_compl]; tauto
  · intro _ _; rfl

lemma good_union {P : Finset ι} {r : ℕ} (u D : Fin r → Finset ι) (hD : ∀ k, D k ⊆ Pᶜ) :
    Good P (fun k => u k ∪ D k) ↔ Good P u := by
  unfold Good
  refine forall_congr' fun c => ?_
  have : (P.filter fun i => col (fun k => u k ∪ D k) i = c) = P.filter fun i => col u i = c := by
    refine filter_congr fun i hi => ?_
    have : col (fun k => u k ∪ D k) i = col u i := by
      funext k
      have : i ∉ D k := fun h => by simpa [hi] using hD k h
      simp [col, this]
    rw [this]
  rw [this]

/-- The typical families inside `P`. -/
def goodIn (P : Finset ι) (r : ℕ) : Finset (Fin r → Finset ι) :=
  (Fintype.piFinset fun _ => P.powerset).filter (Good P)

omit [Fintype ι] in
lemma card_goodIn_le (P : Finset ι) (r : ℕ) : ((goodIn P r).card : ℝ) ≤ (2 ^ P.card) ^ r := by
  have := card_filter_le (Fintype.piFinset fun _ : Fin r => P.powerset) (Good P)
  rw [Fintype.card_piFinset] at this
  simp only [card_powerset, prod_const, card_univ, Fintype.card_fin] at this
  exact_mod_cast this

lemma card_goodIn_ge (P : Finset ι) (r : ℕ) (hP : 1 ≤ P.card) :
    ((2 : ℝ) ^ P.card) ^ r * (1 - dlt P.card r) ≤ (goodIn P r).card := by
  have h1 := card_not_good' P r hP
  have h2 : ((univ.filter fun v : Fin r → Finset ι => Good P v).card : ℝ) =
      (goodIn P r).card * (2 ^ Pᶜ.card) ^ r := by
    rw [card_filter]
    push_cast
    rw [sum_split P]
    have : ∀ u ∈ Fintype.piFinset fun _ : Fin r => P.powerset,
        ∑ D ∈ Fintype.piFinset fun _ : Fin r => Pᶜ.powerset,
          (if Good P (fun k => u k ∪ D k) then (1 : ℝ) else 0) =
        if Good P u then ((2 : ℝ) ^ Pᶜ.card) ^ r else 0 := by
      intro u _
      rw [sum_congr rfl fun D hD => ite_congr
        (propext (good_union u D fun k => mem_powerset.1 (Fintype.mem_piFinset.1 hD k)))
        (fun _ => rfl) (fun _ => rfl)]
      split_ifs
      · rw [sum_const, Fintype.card_piFinset]
        simp
      · simp
    rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin r → Finset ι))) (Good P)
  have h4 : ((univ.filter fun v : Fin r → Finset ι => Good P v).card : ℝ) +
      (univ.filter fun v : Fin r → Finset ι => ¬ Good P v).card = (2 ^ Fintype.card ι) ^ r := by
    rw [← Nat.cast_add, h3]; simp
  have h5 : ((2 : ℝ) ^ Fintype.card ι) ^ r = (2 ^ P.card) ^ r * (2 ^ Pᶜ.card) ^ r := by
    rw [← mul_pow, ← pow_add, card_add_card_compl]
  have h6 : (0 : ℝ) < (2 ^ Pᶜ.card) ^ r := by positivity
  refine le_of_mul_le_mul_right ?_ h6
  rw [← h2]
  rw [h5] at h1 h4
  linarith

/-! ### Factorial moments -/

section moments

variable (P : Finset ι) (q τ : ℕ) (T : Finset ι)

/-- The number of nonempty toggles that preserve the sum. -/
def R (P : Finset ι) (q Λ : ℕ) (T : Finset ι) (ω : ι → Fin Λ) : ℕ :=
  (univ.filter fun D : Finset ι => D ≠ ∅ ∧ Y P q Λ T ω D = 0).card

lemma descFactorial_R {Λ : ℕ} (ω : ι → Fin Λ) (r : ℕ) :
    ((R P q Λ T ω).descFactorial r : ℝ) = ∑ v : Fin r → Finset ι with Nice v,
      if ∀ k, Y P q Λ T ω (v k) = 0 then (1 : ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
  congr 1
  have h1 := Fintype.card_embedding_eq (α := Fin r)
    (β := {D : Finset ι // D ≠ ∅ ∧ Y P q Λ T ω D = 0})
  rw [Fintype.card_fin, Fintype.card_subtype] at h1
  unfold R
  rw [← h1, ← card_univ]
  refine card_bij (fun f _ k => (f k).1) ?_ ?_ ?_
  · intro f _
    refine mem_filter.2 ⟨mem_univ _, ⟨?_, fun k => (f k).2.1⟩, fun k => (f k).2.2⟩
    exact Subtype.val_injective.comp f.injective
  · intro f _ f' _ h
    ext k : 2
    exact congrFun h k
  · intro v hv
    obtain ⟨_, ⟨h1, h2⟩, h3⟩ := mem_filter.1 hv
    exact ⟨⟨fun k => ⟨v k, h2 k, h3 k⟩, fun k l h => h1 (Subtype.mk.inj h)⟩, mem_univ _, rfl⟩

lemma rk_le_card {r : ℕ} (v : Fin r → Finset ι) : rk v ≤ Fintype.card ι := by
  obtain ⟨C, hC, _⟩ := exists_coords (spn v)
  have := card_le_univ C
  unfold rk; omega

variable {q τ}

lemma prob_le (hq : 0 < q) (hτ : 0 < τ) {r : ℕ} (v : Fin r → Finset ι) :
    ((univ.filter fun ω : ι → Fin (q * τ) => ∀ k, Y P q (q * τ) T ω (v k) = 0).card : ℝ) ≤
      ((q * τ : ℕ) : ℝ) ^ Fintype.card ι * (1 / q) ^ rk v := by
  have h := card_solutions v (fun i y => sgn T i * off P q (q * τ) i y)
    (fun i y => if i ∈ P then (⟨0, hτ⟩ : Fin τ) else ⟨(y : ℕ) / q, Nat.div_lt_of_lt_mul y.2⟩) (by
      intro i y y' h1 h2
      have h3 : off P q (q * τ) i y = off P q (q * τ) i y' := by
        rcases sgn_cases T i with h | h <;> rw [h] at h1 <;> omega
      unfold off at h3
      split_ifs at h2 h3 with hi
      · exact Fin.ext (by omega)
      · have h4 := congrArg Fin.val h2
        simp only at h4
        have h5 := Nat.div_add_mod (y : ℕ) q
        have h6 := Nat.div_add_mod (y' : ℕ) q
        rw [h4] at h5
        exact Fin.ext (by omega))
  have h' := (Nat.cast_le (α := ℝ)).2 h
  refine h'.trans (le_of_eq ?_)
  have h1 := rk_le_card v
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  push_cast
  rw [← Nat.sub_add_cancel h1, pow_add ((q : ℝ) * τ), Nat.add_sub_cancel, one_div, inv_pow,
    mul_pow (q : ℝ) τ (rk v)]
  field_simp

/-- The number `λ` whose powers approximate the factorial moments. -/
noncomputable def lam (m p Λ u : ℕ) : ℝ := 2 ^ p * m.choose u / Λ

/-- The error in averaging one relation. -/
noncomputable def ee (m p q Λ : ℕ) (Dm : ℝ) : ℝ :=
  (p * Dm + 6 * ((m * q : ℕ) / Λ) * m.choose (m / 2)) / Λ

lemma ee_nonneg (m p q Λ : ℕ) {Dm : ℝ} (hD : 0 ≤ Dm) : 0 ≤ ee m p q Λ Dm := by
  unfold ee; positivity

lemma good_part (hq : 0 < q) (hτ : 0 < τ) (hw : Pᶜ.card ≤ τ) {Dm : ℝ}
    (hD : ∀ z : ℤ, |cz Pᶜ.card (z + 1) - cz Pᶜ.card z| ≤ Dm) {r : ℕ} (u : Fin r → Finset ι)
    (hu : u ∈ goodIn P r) :
    |∑ ω : ι → Fin (q * τ), ∑ D ∈ Fintype.piFinset fun _ : Fin r => Pᶜ.powerset,
        (if ∀ k, Y P q (q * τ) T ω (u k ∪ D k) = 0 then (1 : ℝ) else 0) -
      ((q * τ : ℕ) : ℝ) ^ Fintype.card ι *
        ((Pᶜ.card.choose (T ∩ Pᶜ).card : ℝ) / (q * τ : ℕ)) ^ r| ≤
      ((q * τ : ℕ) : ℝ) ^ Fintype.card ι *
        (((Pᶜ.card.choose (T ∩ Pᶜ).card : ℝ) / (q * τ : ℕ) + ee Pᶜ.card P.card q (q * τ) Dm) ^ r -
          ((Pᶜ.card.choose (T ∩ Pᶜ).card : ℝ) / (q * τ : ℕ)) ^ r) := by
  obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
  have hu1 : ∀ k, u k ⊆ P := fun k => mem_powerset.1 (Fintype.mem_piFinset.1 hu1 k)
  have hDm : 0 ≤ Dm := (abs_nonneg _).trans (hD 0)
  set Λ := q * τ
  have hΛ : 0 < Λ := Nat.mul_pos hq hτ
  have hΛ' : (0 : ℝ) < Λ := by exact_mod_cast hΛ
  have hw' : Pᶜ.card * q ≤ Λ := by rw [mul_comm]; exact Nat.mul_le_mul_left q hw
  have e1 : ∀ ω : ι → Fin Λ, ∑ D ∈ Fintype.piFinset fun _ : Fin r => Pᶜ.powerset,
      (if ∀ k, Y P q Λ T ω (u k ∪ D k) = 0 then (1 : ℝ) else 0) =
      ∏ k ∈ (univ : Finset (Fin r)), (A P q Λ T ω (-Y P q Λ T ω (u k)) : ℝ) := by
    intro ω
    unfold A
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [prod_univ_sum]
    refine sum_congr rfl fun D hD => ?_
    have h1 : ∀ k, Y P q Λ T ω (u k ∪ D k) = 0 ↔ Y P q Λ T ω (D k) = -Y P q Λ T ω (u k) := by
      intro k
      have hdis : Disjoint (u k) (D k) := by
        rw [disjoint_left]; intro i hi hi'
        have := mem_powerset.1 (Fintype.mem_piFinset.1 hD k) hi'
        exact (mem_compl.1 this) (hu1 k hi)
      unfold Y
      rw [sum_union hdis]
      constructor <;> intro h <;> linarith
    simp only [h1]
    rw [prod_ite_zero]
    simp
  simp only [e1]
  have := prod_average hΛ (fun k ω => (A P q Λ T ω (-Y P q Λ T ω (u k)) : ℝ))
    (fun _ _ => by positivity) (c := (Pᶜ.card.choose (T ∩ Pᶜ).card : ℝ) / Λ)
    (e := ee Pᶜ.card P.card q Λ Dm) (by positivity) (ee_nonneg _ _ _ _ hDm) (fun k => by
      have h2 := hu2 (fun l => decide (l = k))
      obtain ⟨i, hi, i', hi', hii⟩ := one_lt_card.1 (show 1 < _ from h2)
      obtain ⟨hiP, hi⟩ := mem_filter.1 hi
      obtain ⟨hiP', hi'⟩ := mem_filter.1 hi'
      have mi : ∀ l, i ∈ u l ↔ l = k := fun l => by simpa [col] using congrFun hi l
      have mi' : ∀ l, i' ∈ u l ↔ l = k := fun l => by simpa [col] using congrFun hi' l
      refine ⟨i, i', ?_, ?_⟩
      · intro l hl ω y y'
        have hY : Y P q Λ T (Function.update (Function.update ω i y) i' y') (u l) =
            Y P q Λ T ω (u l) := by
          unfold Y
          refine sum_congr rfl fun j hj => ?_
          rw [Function.update_of_ne, Function.update_of_ne]
          · rintro rfl; exact hl ((mi l).1 hj)
          · rintro rfl; exact hl ((mi' l).1 hj)
        simp only [hY]
        rw [A_congr]
        intro j hj
        rw [Function.update_of_ne, Function.update_of_ne]
        · rintro rfl; exact hj hiP
        · rintro rfl; exact hj hiP'
      · intro ω
        have h3 := two_step (T := T) hq hΛ hw' hD ω (hu1 k) hii ((mi k).2 rfl) ((mi' k).2 rfl)
        rw [show (Λ : ℝ) ^ 2 * ((Pᶜ.card.choose (T ∩ Pᶜ).card : ℝ) / Λ) =
          Λ * Pᶜ.card.choose (T ∩ Pᶜ).card by field_simp]
        refine h3.trans (le_of_eq ?_)
        unfold ee
        push_cast
        field_simp
        ring) univ
  simpa using this

/-- The error in the `r`-th factorial moment. -/
noncomputable def err (P : Finset ι) (q Λ : ℕ) (Dm lm : ℝ) (r : ℕ) : ℝ :=
  badSum P (1 / q) r + ((lm + 2 ^ P.card * ee Pᶜ.card P.card q Λ Dm) ^ r - lm ^ r) +
    lm ^ r * dlt P.card r

lemma moment (hq : 0 < q) (hτ : 0 < τ) (hw : Pᶜ.card ≤ τ) (hP : 1 ≤ P.card) {Dm : ℝ}
    (hD : ∀ z : ℤ, |cz Pᶜ.card (z + 1) - cz Pᶜ.card z| ≤ Dm) (r : ℕ) :
    |(∑ ω : ι → Fin (q * τ), ((R P q (q * τ) T ω).descFactorial r : ℝ)) /
        ((q * τ : ℕ) : ℝ) ^ Fintype.card ι -
      lam Pᶜ.card P.card (q * τ) (T ∩ Pᶜ).card ^ r| ≤
    err P q (q * τ) Dm (lam Pᶜ.card P.card (q * τ) (T ∩ Pᶜ).card) r := by
  have hDm : 0 ≤ Dm := (abs_nonneg _).trans (hD 0)
  set Λ := q * τ
  have hΛ : 0 < Λ := Nat.mul_pos hq hτ
  have hΛ' : (0 : ℝ) < Λ := by exact_mod_cast hΛ
  set S : ℝ := (Λ : ℝ) ^ Fintype.card ι
  have hS : 0 < S := by positivity
  set c : ℝ := (Pᶜ.card.choose (T ∩ Pᶜ).card : ℝ) / Λ
  have hc : 0 ≤ c := by positivity
  set e := ee Pᶜ.card P.card q Λ Dm
  have he : 0 ≤ e := ee_nonneg _ _ _ _ hDm
  have hlam : lam Pᶜ.card P.card Λ (T ∩ Pᶜ).card = 2 ^ P.card * c := by
    simp only [lam, c]; ring
  let I : (Fin r → Finset ι) → (ι → Fin Λ) → ℝ := fun v ω =>
    if ∀ k, Y P q Λ T ω (v k) = 0 then 1 else 0
  have e1 : ∑ ω : ι → Fin Λ, ((R P q Λ T ω).descFactorial r : ℝ) =
      ∑ v : Fin r → Finset ι with Nice v ∧ ¬ Good P v, ∑ ω, I v ω +
      ∑ v : Fin r → Finset ι with Good P v, ∑ ω, I v ω := by
    simp only [descFactorial_R]
    rw [sum_comm, ← sum_filter_not_add_sum_filter _ (Good P), filter_filter, filter_filter]
    congr 2
    exact filter_congr fun v _ => ⟨fun h => h.2, fun h => ⟨h.nice, h⟩⟩
  have e2 : ∑ v : Fin r → Finset ι with Nice v ∧ ¬ Good P v, ∑ ω, I v ω ≤
      S * badSum P (1 / q) r := by
    unfold badSum
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    refine le_trans (le_of_eq ?_) (prob_le P T hq hτ v)
    simp only [I]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have e2' : 0 ≤ ∑ v : Fin r → Finset ι with Nice v ∧ ¬ Good P v, ∑ ω, I v ω :=
    sum_nonneg fun v _ => sum_nonneg fun ω _ => by simp only [I]; split_ifs <;> norm_num
  have e3 : ∑ v : Fin r → Finset ι with Good P v, ∑ ω, I v ω =
      ∑ u ∈ goodIn P r, ∑ ω, ∑ D ∈ Fintype.piFinset fun _ : Fin r => Pᶜ.powerset,
        I (fun k => u k ∪ D k) ω := by
    rw [sum_filter, sum_split P, goodIn, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_congr rfl fun D hD => ite_congr
      (propext (good_union u D fun k => mem_powerset.1 (Fintype.mem_piFinset.1 hD k)))
      (fun _ => rfl) (fun _ => rfl)]
    split_ifs
    · rw [sum_comm]
    · simp
  set n : ℝ := ((goodIn P r).card : ℝ)
  set X := ∑ v : Fin r → Finset ι with Good P v, ∑ ω, I v ω
  have e4 : |X - n * (S * c ^ r)| ≤ n * (S * ((c + e) ^ r - c ^ r)) := by
    rw [e3]
    have : n * (S * c ^ r) = ∑ u ∈ goodIn P r, S * c ^ r := by
      rw [sum_const, nsmul_eq_mul]
    rw [this, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun u hu =>
      good_part P T hq hτ hw hD u hu).trans ?_)
    rw [nsmul_eq_mul]
  have n1 : n ≤ (2 ^ P.card) ^ r := card_goodIn_le P r
  have n2 := card_goodIn_ge P r hP
  change _ ≤ n at n2
  have hdl := dlt_nonneg P.card r
  have hpow : 0 ≤ (c + e) ^ r - c ^ r :=
    sub_nonneg.2 (pow_le_pow_left₀ hc (by linarith) r)
  have hcr : 0 ≤ c ^ r := by positivity
  rw [e1, hlam]
  unfold err
  have g1 : (2 ^ P.card * c + 2 ^ P.card * e) ^ r - (2 ^ P.card * c) ^ r =
      (2 ^ P.card) ^ r * ((c + e) ^ r - c ^ r) := by
    rw [← mul_add, mul_pow, mul_pow]; ring
  change |_ / S - _| ≤ _ + ((2 ^ P.card * c + 2 ^ P.card * e) ^ r - (2 ^ P.card * c) ^ r) + _
  rw [g1, mul_pow, div_sub' hS.ne', abs_div, abs_of_pos hS, div_le_iff₀ hS]
  have i4 := abs_le.1 e4
  have j1 : n * (S * ((c + e) ^ r - c ^ r)) ≤ (2 ^ P.card) ^ r * (S * ((c + e) ^ r - c ^ r)) :=
    mul_le_mul_of_nonneg_right n1 (by positivity)
  have j2 : n * (S * c ^ r) ≤ (2 ^ P.card) ^ r * (S * c ^ r) :=
    mul_le_mul_of_nonneg_right n1 (by positivity)
  have j3 : (2 ^ P.card) ^ r * (1 - dlt P.card r) * (S * c ^ r) ≤ n * (S * c ^ r) :=
    mul_le_mul_of_nonneg_right n2 (by positivity)
  have j4 : 0 ≤ S * badSum P (1 / q) r := mul_nonneg hS.le (badSum_nonneg (by positivity))
  have j5 : 0 ≤ (2 ^ P.card) ^ r * dlt P.card r * (S * c ^ r) := by positivity
  rw [abs_le]
  constructor <;> linarith

lemma recip (R : ℕ) : ∀ k : ℕ, ∑ r ∈ range (k + 1), (-1 : ℝ) ^ r * R.choose r / (r + 1) =
    1 / (1 + R) + (-1) ^ k * R.choose (k + 1) / (R + 1)
  | 0 => by
    have : (0 : ℝ) < R + 1 := by positivity
    simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.choose_zero_right, Nat.cast_one,
      Nat.cast_zero, Nat.choose_one_right]
    field_simp; ring
  | k + 1 => by
    rw [sum_range_succ, recip R k]
    have h1 : ((R.choose (k + 2) : ℕ) : ℝ) * (k + 2) = R.choose (k + 1) * (R - (k + 1)) := by
      by_cases h : k + 1 ≤ R
      · have := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq R (k + 1))
        push_cast [Nat.cast_sub h] at this
        linarith
      · rw [Nat.choose_eq_zero_of_lt (by omega : R < k + 1),
          Nat.choose_eq_zero_of_lt (by omega : R < k + 2)]
        simp
    have h2 : (0 : ℝ) < R + 1 := by positivity
    have h3 : (0 : ℝ) < k + 2 := by positivity
    push_cast
    rw [show k + 1 + 1 = k + 2 by ring, show (k : ℝ) + 1 + 1 = k + 2 by ring, add_comm (1 : ℝ) R,
      pow_succ]
    field_simp
    linear_combination (-1 : ℝ) ^ k * h1

/-- The expectation of `1 / (1 + R)` is close to a partial sum of its limiting series. -/
lemma recip_moment (hq : 0 < q) (hτ : 0 < τ) (hw : Pᶜ.card ≤ τ) (hP : 1 ≤ P.card) {Dm : ℝ}
    (hD : ∀ z : ℤ, |cz Pᶜ.card (z + 1) - cz Pᶜ.card z| ≤ Dm) (k : ℕ) :
    |(∑ ω : ι → Fin (q * τ), 1 / (1 + (R P q (q * τ) T ω : ℝ))) /
        ((q * τ : ℕ) : ℝ) ^ Fintype.card ι -
      ∑ r ∈ range (k + 1), (-1) ^ r * lam Pᶜ.card P.card (q * τ) (T ∩ Pᶜ).card ^ r /
        (r + 1).factorial| ≤
    ∑ r ∈ range (k + 2), err P q (q * τ) Dm (lam Pᶜ.card P.card (q * τ) (T ∩ Pᶜ).card) r +
      lam Pᶜ.card P.card (q * τ) (T ∩ Pᶜ).card ^ (k + 1) / (k + 1).factorial := by
  have hm := moment P T hq hτ hw hP hD
  set lm := lam Pᶜ.card P.card (q * τ) (T ∩ Pᶜ).card
  set S : ℝ := ((q * τ : ℕ) : ℝ) ^ Fintype.card ι
  have hS : 0 < S := by
    have : 0 < q * τ := Nat.mul_pos hq hτ
    positivity
  set X : ℕ → ℝ := fun r => (∑ ω : ι → Fin (q * τ), ((R P q (q * τ) T ω).descFactorial r : ℝ)) / S
  have hch : ∀ (ω : ι → Fin (q * τ)) (r : ℕ), ((R P q (q * τ) T ω).choose r : ℝ) =
      (R P q (q * τ) T ω).descFactorial r / r.factorial := by
    intro ω r
    have : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; field_simp
  have e1 : ∀ ω : ι → Fin (q * τ), 1 / (1 + (R P q (q * τ) T ω : ℝ)) =
      ∑ r ∈ range (k + 1), (-1 : ℝ) ^ r / (r + 1).factorial *
        (R P q (q * τ) T ω).descFactorial r -
      (-1) ^ k * (R P q (q * τ) T ω).choose (k + 1) / (R P q (q * τ) T ω + 1) := by
    intro ω
    rw [eq_sub_iff_add_eq, ← recip]
    refine sum_congr rfl fun r _ => ?_
    rw [hch, Nat.factorial_succ]
    have : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    push_cast; field_simp
  have e2 : (∑ ω : ι → Fin (q * τ), 1 / (1 + (R P q (q * τ) T ω : ℝ))) / S =
      ∑ r ∈ range (k + 1), (-1 : ℝ) ^ r / (r + 1).factorial * X r -
      (∑ ω : ι → Fin (q * τ), (-1) ^ k * ((R P q (q * τ) T ω).choose (k + 1) : ℝ) /
        (R P q (q * τ) T ω + 1)) / S := by
    rw [sum_congr rfl fun ω _ => e1 ω, sum_sub_distrib, sub_div, sum_comm]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun r _ => ?_
    simp only [X]
    rw [← mul_sum, mul_div_assoc]
  have e3 : |(∑ ω : ι → Fin (q * τ), (-1) ^ k * ((R P q (q * τ) T ω).choose (k + 1) : ℝ) /
        (R P q (q * τ) T ω + 1)) / S| ≤ X (k + 1) / (k + 1).factorial := by
    rw [abs_div, abs_of_pos hS]
    simp only [X]
    rw [div_right_comm, sum_div]
    refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun ω _ => ?_)) hS.le
    rw [← hch, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith [(R P q (q * τ) T ω).cast_nonneg (α := ℝ)])
  have hf : ∀ r : ℕ, (1 : ℝ) ≤ (r.factorial : ℝ) := fun r => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 r.factorial_ne_zero
  have e4 : |∑ r ∈ range (k + 1), (-1 : ℝ) ^ r / (r + 1).factorial * X r -
      ∑ r ∈ range (k + 1), (-1) ^ r * lm ^ r / (r + 1).factorial| ≤
      ∑ r ∈ range (k + 1), err P q (q * τ) Dm lm r := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
    rw [show (-1 : ℝ) ^ r / (r + 1).factorial * X r - (-1) ^ r * lm ^ r / (r + 1).factorial =
      (-1) ^ r / (r + 1).factorial * (X r - lm ^ r) by ring, abs_mul, abs_div, abs_pow, abs_neg,
      abs_one, one_pow, abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hm r)
    rw [div_le_one (by linarith [hf (r + 1)])]
    exact hf _
  have e5 : X (k + 1) / (k + 1).factorial ≤
      err P q (q * τ) Dm lm (k + 1) + lm ^ (k + 1) / (k + 1).factorial := by
    have h1 := (abs_le.1 (hm (k + 1))).2
    have h2 : 0 ≤ err P q (q * τ) Dm lm (k + 1) := (abs_nonneg _).trans (hm (k + 1))
    have h3 : X (k + 1) ≤ err P q (q * τ) Dm lm (k + 1) + lm ^ (k + 1) := by
      simp only [X]; linarith
    refine (div_le_div_of_nonneg_right h3 (by positivity)).trans ?_
    rw [add_div]
    exact add_le_add_left (div_le_self h2 (hf _)) _
  rw [e2, sum_range_succ _ (k + 1)]
  have h4 := abs_le.1 e4
  have h3 := abs_le.1 e3
  rw [abs_le]
  constructor <;> linarith

end moments

/-- The number of distinct sums as a sum of reciprocal multiplicities. -/
lemma V_eq_sum (P : Finset ι) (q Λ : ℕ) (ω : ι → Fin Λ) :
    (V (fun i => off P q Λ i (ω i)) univ : ℝ) = ∑ T, 1 / (1 + (R P q Λ T ω : ℝ)) := by
  set f : Finset ι → ℕ := fun T => ∑ i ∈ T, off P q Λ i (ω i)
  have h1 : ∀ T, (univ.filter fun T' => f T' = f T).card = 1 + R P q Λ T ω := by
    intro T
    have hY : ∀ D, Y P q Λ T ω D = (f (symmDiff T D) : ℤ) - f T := by
      intro D
      have e1 : f (symmDiff T D) = ∑ i ∈ T \ D, off P q Λ i (ω i) +
          ∑ i ∈ D \ T, off P q Λ i (ω i) := by
        rw [← sum_union (by
          rw [disjoint_left]; intro i; simp only [mem_sdiff]; tauto)]
        rfl
      have e2 : f T = ∑ i ∈ T \ D, off P q Λ i (ω i) + ∑ i ∈ T ∩ D, off P q Λ i (ω i) := by
        rw [← sum_union (by
          rw [disjoint_left]; intro i; simp only [mem_sdiff, mem_inter]; tauto),
          sdiff_union_inter]
      have e3 : Y P q Λ T ω D = ∑ i ∈ D \ T, (off P q Λ i (ω i) : ℤ) -
          ∑ i ∈ T ∩ D, (off P q Λ i (ω i) : ℤ) := by
        unfold Y sgn
        simp only [ite_mul, one_mul, neg_mul]
        rw [sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, sum_neg_distrib, inter_comm]
        ring
      rw [e1, e2, e3]; push_cast; ring
    have h2 : (univ.filter fun T' => f T' = f T).card =
        (univ.filter fun D => Y P q Λ T ω D = 0).card := by
      refine card_nbij' (fun D => symmDiff T D) (fun D => symmDiff T D) ?_ ?_ ?_ ?_
      · intro D hD
        have := (mem_filter.1 (mem_coe.1 hD)).2
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [hY, symmDiff_symmDiff_cancel_left, this, sub_self]
      · intro D hD
        have := (mem_filter.1 (mem_coe.1 hD)).2
        rw [hY] at this
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by simp only; omega⟩)
      · intro D _; simp
      · intro D _; simp
    have h3 : (univ.filter fun D => Y P q Λ T ω D = 0) =
        insert ∅ (univ.filter fun D => D ≠ ∅ ∧ Y P q Λ T ω D = 0) := by
      ext D
      by_cases hD : D = ∅
      · subst hD
        exact iff_of_true (mem_filter.2 ⟨mem_univ _, by simp [Y]⟩) (mem_insert_self _ _)
      · simp [hD]
    rw [h2, h3, card_insert_of_notMem (by simp), add_comm]; rfl
  have h4 : ∀ T, 1 / (1 + (R P q Λ T ω : ℝ)) =
      1 / ((univ.filter fun T' => f T' = f T).card : ℝ) := by
    intro T; rw [h1 T]; push_cast; rfl
  unfold V
  rw [powerset_univ, sum_congr rfl fun T _ => h4 T,
    ← sum_fiberwise_of_maps_to (t := univ.image f) (g := f) fun T hT => mem_image_of_mem f hT,
    card_eq_sum_ones]
  push_cast
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨T, _, rfl⟩ := mem_image.1 hb
  rw [sum_congr rfl fun T' hT' => by rw [(mem_filter.1 hT').2], sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < (univ.filter fun T' => f T' = f T).card := by
    exact_mod_cast card_pos.2 ⟨T, by simp⟩
  field_simp

end GriffithsRestrictedSums
