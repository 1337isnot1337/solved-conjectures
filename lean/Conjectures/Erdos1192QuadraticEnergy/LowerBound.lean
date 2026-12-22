import Conjectures.Erdos1192QuadraticEnergy.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos1192QuadraticEnergy

open Finset MvPolynomial

section Moments

variable {F : Type*} [Field F] {r d : ℕ}

/-- First moment `s = ∑ xᵢ` of a tuple of points of `F^d`. -/
def mSum (x : Fin r → Fin d → F) (a : Fin d) : F := ∑ i, x i a

/-- Second moment `M = ∑ xᵢ xᵢᵀ`. -/
def mSecond (x : Fin r → Fin d → F) (a b : Fin d) : F := ∑ i, x i a * x i b

lemma eval_monomial_single (y : Fin d → F) (a : Fin d) :
    eval y (monomial (Finsupp.single a 1) (1 : F)) = y a := by
  rw [show monomial (Finsupp.single a 1) (1 : F) = X a from rfl, eval_X]

lemma eval_monomial_add_single (y : Fin d → F) (m : Fin d →₀ ℕ) (a : Fin d) :
    eval y (monomial (m + Finsupp.single a 1) (1 : F)) = eval y (monomial m 1) * y a := by
  rw [← mul_one (1 : F), ← monomial_mul_monomial, map_mul, eval_monomial_single, mul_one]

lemma exists_split_of_ne_zero (m : Fin d →₀ ℕ) (h0 : m ≠ 0) :
    ∃ a m', m = m' + Finsupp.single a 1 ∧ m'.degree + 1 = m.degree := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, m a ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (Finsupp.ext h)
  have hle : Finsupp.single a 1 ≤ m := by
    intro b
    rw [Finsupp.single_apply]
    split_ifs with hb
    · subst hb; omega
    · exact Nat.zero_le _
  refine ⟨a, m - Finsupp.single a 1, (tsub_add_cancel_of_le hle).symm, ?_⟩
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [map_add, Finsupp.degree_single]

/-- Moments of degree at most two are determined by `s` and `M`. -/
lemma sum_eval_monomial_eq {x x' : Fin r → Fin d → F} (hs : mSum x = mSum x')
    (hM : mSecond x = mSecond x') (m : Fin d →₀ ℕ) (hm : m.degree ≤ 2) :
    ∑ i, eval (x i) (monomial m (1 : F)) = ∑ i, eval (x' i) (monomial m 1) := by
  by_cases h0 : m = 0
  · subst h0; simp
  obtain ⟨a, m', rfl, hdeg⟩ := exists_split_of_ne_zero m h0
  simp only [eval_monomial_add_single]
  by_cases h0' : m' = 0
  · subst h0'
    have := congrFun hs a
    simpa [mSum] using this
  obtain ⟨b, m'', rfl, hdeg'⟩ := exists_split_of_ne_zero m' h0'
  have hm'' : m'' = 0 := by
    rw [← Finsupp.degree_eq_zero_iff]; omega
  subst hm''
  have := congrFun (congrFun hM b) a
  simpa [mSecond, eval_monomial_single] using this

lemma eval_eq_sum_monomial (y : Fin d → F) (P : MvPolynomial (Fin d) F) :
    eval y P = ∑ v ∈ P.support, P.coeff v * eval y (monomial v 1) := by
  rw [eval_eq]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [eval_monomial, Finsupp.prod]

/-- Sums of a polynomial of total degree at most two over a tuple are determined by the first
two moments of the tuple. -/
lemma sum_eval_eq_of_moments (P : MvPolynomial (Fin d) F) (hP : P.totalDegree ≤ 2)
    {x x' : Fin r → Fin d → F} (hs : mSum x = mSum x') (hM : mSecond x = mSecond x') :
    ∑ i, eval (x i) P = ∑ i, eval (x' i) P := by
  have e : ∀ y, eval y P = ∑ v ∈ P.support, P.coeff v * eval y (monomial v 1) :=
    fun y => eval_eq_sum_monomial y P
  rw [Finset.sum_congr rfl fun i _ => e (x i), Finset.sum_congr rfl fun i _ => e (x' i)]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  refine sum_eval_monomial_eq hs hM v ?_
  have := le_totalDegree hv
  have h2 : v.degree = v.sum fun _ e => e := rfl
  omega

/-- The centred second moment `M - s sᵀ / r`. -/
def cMat (x : Fin r → Fin d → F) (a b : Fin d) : F :=
  ∑ i, (x i a - mSum x a / r) * (x i b - mSum x b / r)

lemma mSecond_eq (hr : (r : F) ≠ 0) (x : Fin r → Fin d → F) (a b : Fin d) :
    mSecond x a b = cMat x a b + mSum x a * mSum x b / r := by
  simp only [cMat, mSecond, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsa : ∑ i, x i a = mSum x a := rfl
  have hsb : ∑ i, x i b = mSum x b := rfl
  rw [hsa, hsb]
  field_simp
  ring

end Moments

section Good

variable {F : Type*} [Field F] {d : ℕ}

/-- every column of `C` is a combination of the columns in `I`. -/
def SpannedBy (I : Finset (Fin d)) (C : Fin d → Fin d → F) : Prop :=
  ∀ b, ∃ α : Fin d → F, ∀ a, C a b = ∑ i ∈ I, α i * C a i

/-- A symmetric matrix all of whose columns are combinations of the columns indexed by a set
`I` of size at most `k`. -/
def GoodFor (k : ℕ) (C : Fin d → Fin d → F) : Prop :=
  (∀ a b, C a b = C b a) ∧ ∃ I : Finset (Fin d), #I ≤ k ∧ SpannedBy I C

lemma zero_of_spanned {I : Finset (Fin d)} {C : Fin d → Fin d → F}
    (hsym : ∀ a b, C a b = C b a) (hI : SpannedBy I C) (w γ : Fin d → F)
    (hw : ∀ a, w a = ∑ i ∈ I, γ i * C a i) (hwI : ∀ i ∈ I, w i = 0) : w = 0 := by
  funext a
  obtain ⟨β, hβ⟩ := hI a
  calc w a = ∑ i ∈ I, γ i * C a i := hw a
    _ = ∑ i ∈ I, γ i * ∑ i' ∈ I, β i' * C i i' := by
        refine sum_congr rfl fun i _ => ?_
        rw [hsym a i, hβ i]
    _ = ∑ i' ∈ I, β i' * ∑ i ∈ I, γ i * C i' i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i' _ => sum_congr rfl fun i _ => ?_
        rw [hsym i i']
        ring
    _ = ∑ i' ∈ I, β i' * w i' := by
        refine sum_congr rfl fun i' _ => ?_
        rw [hw i']
    _ = 0 := sum_eq_zero fun i' hi' => by rw [hwI i' hi', mul_zero]

lemma eq_of_spanned_agree {I : Finset (Fin d)} {C C' : Fin d → Fin d → F}
    (hsym : ∀ a b, C a b = C b a) (hsym' : ∀ a b, C' a b = C' b a)
    (hI : SpannedBy I C) (hI' : SpannedBy I C') (hag : ∀ a, ∀ i ∈ I, C a i = C' a i) :
    C = C' := by
  funext a' b
  obtain ⟨α, hα⟩ := hI b
  obtain ⟨α', hα'⟩ := hI' b
  have h := zero_of_spanned hsym hI (fun a => C a b - C' a b) (fun i => α i - α' i) ?_ ?_
  · have := congrFun h a'
    simpa [sub_eq_zero] using this
  · intro a
    rw [hα a, hα' a, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hag a i hi]
    ring
  · intro i hi
    rw [hsym i b, hsym' i b, hag b i hi, sub_self]

/-- The entries used to encode a symmetric matrix spanned by the columns in `I`. -/
def dom (I : Finset (Fin d)) : Finset (Fin d × Fin d) :=
  (univ ×ˢ I).filter fun q => q.1 ∈ I → q.1 ≤ q.2

omit [Field F] in
lemma agree_of_dom {I : Finset (Fin d)} {C C' : Fin d → Fin d → F}
    (hsym : ∀ a b, C a b = C b a) (hsym' : ∀ a b, C' a b = C' b a)
    (h : ∀ q ∈ dom I, C q.1 q.2 = C' q.1 q.2) : ∀ a, ∀ i ∈ I, C a i = C' a i := by
  intro a i hi
  by_cases ha : a ∈ I → a ≤ i
  · exact h (a, i) (by simp only [dom, mem_filter, mem_product, mem_univ, true_and]; exact ⟨hi, ha⟩)
  · push Not at ha
    rw [hsym, hsym']
    exact h (i, a) (by simp only [dom, mem_filter, mem_product, mem_univ, true_and]; exact ⟨ha.1, fun _ => ha.2.le⟩)

open scoped Classical in
lemma card_spanned_le [Fintype F] (I : Finset (Fin d)) :
    #{C : Fin d → Fin d → F | (∀ a b, C a b = C b a) ∧ SpannedBy I C} ≤
      Fintype.card F ^ #(dom I) := by
  have : Fintype.card F ^ #(dom I) = #(univ : Finset (dom I → F)) := by simp
  rw [this]
  refine card_le_card_of_injOn (fun C (z : dom I) => C z.1.1 z.1.2) (fun _ _ => mem_univ _) ?_
  intro C hC C' hC' heq
  simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hC hC'
  refine eq_of_spanned_agree hC.1 hC'.1 hC.2 hC'.2 (agree_of_dom hC.1 hC'.1 fun q hq => ?_)
  exact congrFun heq ⟨q, hq⟩

omit [Field F] in
lemma two_mul_card_dom (I : Finset (Fin d)) :
    2 * #(dom I) = 2 * ((d - #I) * #I) + (#I * #I + #I) := by
  classical
  set L := (I ×ˢ I).filter fun q : Fin d × Fin d => q.1 ≤ q.2
  set U := (I ×ˢ I).filter fun q : Fin d × Fin d => q.2 ≤ q.1
  have hdom : dom I = (Iᶜ ×ˢ I) ∪ L := by
    ext ⟨a, i⟩
    simp only [dom, L, mem_filter, mem_product, mem_univ, true_and, mem_union, mem_compl]
    by_cases ha : a ∈ I <;> simp [ha]
  have hdisj : Disjoint (Iᶜ ×ˢ I) L := by
    rw [Finset.disjoint_left]
    rintro ⟨a, i⟩ h1 h2
    simp only [mem_product, mem_compl, L, mem_filter] at h1 h2
    exact h1.1 h2.1.1
  have hLU : #L = #U := by
    refine card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [L, U, mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · rintro ⟨a, b⟩ _ ⟨c, e⟩ _ h
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
      rw [h.1, h.2]
    · rintro ⟨a, b⟩ h
      refine ⟨(b, a), ?_, rfl⟩
      simp only [L, U, mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  have hunion : L ∪ U = I ×ˢ I := by
    ext ⟨a, b⟩
    simp only [L, U, mem_union, mem_filter, mem_product]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases le_total a b with hab | hab
      · exact Or.inl ⟨h, hab⟩
      · exact Or.inr ⟨h, hab⟩
  have hinter : L ∩ U = I.image fun i => (i, i) := by
    ext ⟨a, b⟩
    simp only [L, U, mem_inter, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, h1⟩, ⟨_, h2⟩⟩
      exact ⟨a, ha, rfl, le_antisymm h1 h2⟩
    · rintro ⟨i, hi, rfl, rfl⟩
      exact ⟨⟨⟨hi, hi⟩, le_rfl⟩, ⟨⟨hi, hi⟩, le_rfl⟩⟩
  have h1 := card_union_add_card_inter L U
  rw [hunion, hinter, card_product, card_image_of_injective _ (fun i j h => by simpa using h)] at h1
  rw [hdom, card_union_of_disjoint hdisj, card_product, card_compl, Fintype.card_fin]
  rw [← hLU] at h1
  linarith

lemma dom_exponent_mono {j k d : ℕ} (hjk : j ≤ k) (hkd : k ≤ d) :
    2 * ((d - j) * j) + (j * j + j) ≤ 2 * ((d - k) * k) + (k * k + k) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hkd
  have h1 : j + t + e - j = t + e := by omega
  have h2 : j + t + e - (j + t) = e := by omega
  rw [h1, h2]
  nlinarith

lemma cMat_good {r : ℕ} (hr1 : 1 ≤ r) (hr : (r : F) ≠ 0) (x : Fin r → Fin d → F) :
    GoodFor (r - 1) (cMat x) := by
  refine ⟨fun a b => by simp only [cMat]; exact sum_congr rfl fun i _ => mul_comm _ _, ?_⟩
  set y : Fin r → Fin d → F := fun i a => x i a - mSum x a / r with hy
  have hy0 : ∑ i, y i = 0 := by
    funext a
    simp only [y, Finset.sum_apply, Pi.zero_apply, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : ∑ i, x i a = mSum x a := rfl
    rw [this]
    field_simp
    ring
  set col : Fin d → (Fin d → F) := fun b a => cMat x a b with hcoldef
  have hcol : ∀ b, col b ∈ Submodule.span F (Set.range y) := by
    intro b
    have : col b = ∑ i, (y i b) • y i := by
      funext a
      simp only [col, cMat, y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hW : Module.finrank F (Submodule.span F (Set.range y)) ≤ r - 1 := by
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have hsub : Submodule.span F (Set.range y) ≤
        Submodule.span F (Set.range (fun i : Fin n => y i.succ)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun j => Submodule.subset_span ⟨j, rfl⟩) i
      have : y 0 = -∑ j : Fin n, y j.succ := by
        rw [Fin.sum_univ_succ] at hy0
        exact eq_neg_of_add_eq_zero_left hy0
      rw [this]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩)
    calc _ ≤ Module.finrank F (Submodule.span F (Set.range fun i : Fin n => y i.succ)) :=
          Submodule.finrank_mono hsub
      _ ≤ Fintype.card (Fin n) := finrank_range_le_card _
      _ = n + 1 - 1 := by simp
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ ≤ r - 1 := by
    rw [← finrank_span_eq_card hli, hspan]
    refine le_trans (Submodule.finrank_mono ?_) hW
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact hcol b
  classical
  refine ⟨univ.image a, card_image_le.trans (by simpa using hcard), fun b => ?_⟩
  have hb : col b ∈ Submodule.span F (Set.range (col ∘ a)) :=
    hspan ▸ Submodule.subset_span ⟨b, rfl⟩
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hb
  refine ⟨Function.extend a β 0, fun a' => ?_⟩
  rw [sum_image (fun i _ j _ h => ha h)]
  have := congrFun hβ a'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, col] at this
  rw [← this]
  refine sum_congr rfl fun j _ => ?_
  rw [ha.extend_apply]

end Good

section Count

variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

/-- The exponent `E = (d-k)k + k(k+1)/2`; there are `O(p^E)` centred second moments. -/
def eexp (r d : ℕ) : ℕ := (d - kk r d) * kk r d + kk r d * (kk r d + 1) / 2

lemma two_mul_half (k : ℕ) : 2 * (k * (k + 1) / 2) = k * k + k := by
  rw [Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)]
  ring

lemma card_dom_le {I : Finset (Fin d)} (r : ℕ) (hI : #I ≤ r - 1) : #(dom I) ≤ eexp r d := by
  have h1 := two_mul_card_dom I
  have hj : #I ≤ kk r d := le_min (by simpa using card_le_univ I) hI
  have h2 := dom_exponent_mono hj (min_le_left _ _ : kk r d ≤ d)
  have h3 := two_mul_half (kk r d)
  unfold eexp
  omega

lemma exponent_identity (r d : ℕ) (hr : 1 ≤ r) : d + eexp r d + delta r d = r * d := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  unfold eexp delta kk
  simp only [Nat.add_sub_cancel]
  have h3 := two_mul_half (min d n)
  rcases le_total d n with hdn | hnd
  · rw [min_eq_left hdn] at h3 ⊢
    have hT : d * (d + 1) / 2 ≤ d * n := by nlinarith
    rw [Nat.sub_self, zero_mul, zero_add]
    have : d + d * (d + 1) / 2 + (d * n - d * (d + 1) / 2) = d + d * n := by omega
    rw [this]; ring
  · rw [min_eq_right hnd] at h3 ⊢
    have hT : n * (n + 1) / 2 ≤ n * n := by nlinarith
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hnd
    rw [show n + e - n = e by omega]
    have : n + e + (e * n + n * (n + 1) / 2) + (n * n - n * (n + 1) / 2) =
        n + e + e * n + n * n := by omega
    rw [this]; ring

open scoped Classical in
/-- Symmetric matrices of "column rank" at most `r - 1`. -/
noncomputable def goodSet (r d : ℕ) : Finset (Fin d → Fin d → F) := univ.filter (GoodFor (r - 1))

open scoped Classical in
lemma card_goodSet_le (r : ℕ) :
    #(goodSet (F := F) r d) ≤ 2 ^ d * Fintype.card F ^ eexp r d := by
  set S := (univ : Finset (Finset (Fin d))).filter fun I => #I ≤ r - 1
  have hsub : goodSet (F := F) r d ⊆ S.biUnion fun I =>
      univ.filter fun C : Fin d → Fin d → F => (∀ a b, C a b = C b a) ∧ SpannedBy I C := by
    intro C hC
    simp only [goodSet, mem_filter, mem_univ, true_and, GoodFor] at hC
    obtain ⟨hsym, I, hI, hsp⟩ := hC
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, S]
    exact ⟨I, hI, hsym, hsp⟩
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  calc #(goodSet (F := F) r d) ≤ _ := card_le_card hsub
    _ ≤ ∑ I ∈ S, #(univ.filter fun C : Fin d → Fin d → F =>
          (∀ a b, C a b = C b a) ∧ SpannedBy I C) := card_biUnion_le
    _ ≤ ∑ I ∈ S, Fintype.card F ^ eexp r d := by
        refine sum_le_sum fun I hI => (card_spanned_le I).trans ?_
        simp only [S, mem_filter] at hI
        exact Nat.pow_le_pow_right hq (card_dom_le r hI.2)
    _ = #S * Fintype.card F ^ eexp r d := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 ^ d * Fintype.card F ^ eexp r d := by
        refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
        simp

lemma card_statImage_le [DecidableEq F] {r : ℕ} (hr1 : 1 ≤ r) (hr : (r : F) ≠ 0) :
    #((univ : Finset (Fin r → Fin d → F)).image fun x => (mSum x, cMat x)) ≤
      Fintype.card F ^ d * (2 ^ d * Fintype.card F ^ eexp r d) := by
  have hsub : (univ : Finset (Fin r → Fin d → F)).image (fun x => (mSum x, cMat x)) ⊆
      (univ : Finset (Fin d → F)) ×ˢ goodSet r d := by
    intro z hz
    simp only [mem_image, mem_univ, true_and] at hz
    obtain ⟨x, rfl⟩ := hz
    simp only [mem_product, mem_univ, true_and, goodSet, mem_filter]
    exact cMat_good hr1 hr x
  refine (card_le_card hsub).trans ?_
  rw [card_product]
  refine Nat.mul_le_mul ?_ (card_goodSet_le r)
  simp

end Count

/-- **Theorem (A), part 1 (energy lower bound).** Let `r ≥ 3`, `c > 0`. There is a constant
`C > 0` depending only on `r`, `d`, `c` such that for every prime `p > r`, every `m`, `h`,
every family `Q` of `m` polynomials in `d` variables over `𝔽_p` of total degree at most two,
every error set `T ⊆ 𝔽_p^m` with `|rT| ≤ p^h`, and every `B ⊆ 𝔽_p^m` containing at least
`c p^d` distinct points of the form `Q(x) + e` with `x ∈ 𝔽_p^d`, `e ∈ T`, we have
`E_r(B) ≥ C p^(rd) (1 + p^(δ - h))`. -/
theorem energy_lower_bound (r d : ℕ) (hr : 3 ≤ r) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], r < p →
      ∀ (m h : ℕ) (Q : Fin m → MvPolynomial (Fin d) (ZMod p)), (∀ j, (Q j).totalDegree ≤ 2) →
      ∀ (T B : Finset (Fin m → ZMod p)), #(sumset r T) ≤ p ^ h →
      c * (p : ℝ) ^ d ≤ #{y ∈ B | ∃ x : Fin d → ZMod p, ∃ e ∈ T,
          y = (fun j => eval x (Q j)) + e} →
      C * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤ energy r B := by
  refine ⟨min (c ^ r) (c ^ (2 * r) / 2 ^ d) / 2, by positivity, ?_⟩
  intro p _ hrp m h Q hQ T B hT hP
  classical
  set P := B.filter fun y => ∃ x : Fin d → ZMod p, ∃ e ∈ T, y = (fun j => eval x (Q j)) + e
    with hPdef
  have hr1 : 1 ≤ r := by omega
  have hrF : ((r : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  let Qv : (Fin d → ZMod p) → (Fin m → ZMod p) := fun x j => eval x (Q j)
  let xf : (Fin m → ZMod p) → (Fin d → ZMod p) := fun y =>
    if hy : ∃ x : Fin d → ZMod p, ∃ e ∈ T, y = Qv x + e then hy.choose else 0
  let ef : (Fin m → ZMod p) → (Fin m → ZMod p) := fun y =>
    if hy : ∃ x : Fin d → ZMod p, ∃ e ∈ T, y = Qv x + e then hy.choose_spec.choose else 0
  have hxe : ∀ y ∈ P, ef y ∈ T ∧ y = Qv (xf y) + ef y := by
    intro y hy
    simp only [hPdef, mem_filter] at hy
    have hy' : ∃ x : Fin d → ZMod p, ∃ e ∈ T, y = Qv x + e := hy.2
    simp only [xf, ef, hy', ↓reduceDIte]
    exact hy'.choose_spec.choose_spec
  let g : (Fin r → (Fin m → ZMod p)) → ((Fin d → ZMod p) × (Fin d → Fin d → ZMod p)) ×
      (Fin m → ZMod p) :=
    fun t => ((mSum fun i => xf (t i), cMat fun i => xf (t i)), ∑ i, ef (t i))
  have hsumt : ∀ t ∈ Fintype.piFinset (fun _ : Fin r => P),
      ∑ i, t i = (fun j => ∑ i, eval (xf (t i)) (Q j)) + ∑ i, ef (t i) := by
    intro t ht
    rw [Fintype.mem_piFinset] at ht
    calc ∑ i, t i = ∑ i, (Qv (xf (t i)) + ef (t i)) :=
          sum_congr rfl fun i _ => (hxe _ (ht i)).2
      _ = _ := by
        rw [sum_add_distrib]
        congr 1
        funext j
        simp [Qv, Finset.sum_apply]
  have hg : ∀ t ∈ Fintype.piFinset (fun _ : Fin r => P),
      ∀ t' ∈ Fintype.piFinset (fun _ : Fin r => P), g t = g t' → ∑ i, t i = ∑ i, t' i := by
    intro t ht t' ht' hgt
    simp only [g, Prod.mk.injEq] at hgt
    obtain ⟨⟨hs, hc⟩, he⟩ := hgt
    rw [hsumt t ht, hsumt t' ht', he]
    congr 1
    funext j
    refine sum_eval_eq_of_moments (Q j) (hQ j) hs ?_
    funext a b
    rw [mSecond_eq hrF, mSecond_eq hrF, hs, hc]
  have key := energy_lower_of_statistic r B P (filter_subset _ _) g hg
  -- bound the image
  have himg : (Fintype.piFinset (fun _ : Fin r => P)).image g ⊆
      ((univ : Finset (Fin r → Fin d → ZMod p)).image fun x => (mSum x, cMat x)) ×ˢ
        sumset r T := by
    intro z hz
    simp only [mem_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    simp only [mem_product, mem_image, mem_univ, true_and, g, sumset]
    refine ⟨⟨fun i => xf (t i), rfl⟩, fun i => ef (t i), ?_, rfl⟩
    rw [Fintype.mem_piFinset] at ht ⊢
    exact fun i => (hxe _ (ht i)).1
  have hL : #((Fintype.piFinset (fun _ : Fin r => P)).image g) ≤
      p ^ d * (2 ^ d * p ^ eexp r d) * p ^ h := by
    refine (card_le_card himg).trans ?_
    rw [card_product]
    have := card_statImage_le (F := ZMod p) (d := d) hr1 hrF
    rw [ZMod.card] at this
    exact Nat.mul_le_mul this hT
  have hEP : #P ^ r ≤ energy r B :=
    (Nat.pow_le_pow_left (card_le_card (filter_subset _ _)) r).trans (card_pow_le_energy r B)
  -- real arithmetic
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hkeyR : ((#P : ℕ) : ℝ) ^ (2 * r) ≤
      (p : ℝ) ^ d * (2 ^ d * (p : ℝ) ^ eexp r d) * (p : ℝ) ^ h * ((energy r B : ℕ) : ℝ) := by
    have := (key.trans (Nat.mul_le_mul_right _ hL))
    exact_mod_cast this
  have hEPR : ((#P : ℕ) : ℝ) ^ r ≤ ((energy r B : ℕ) : ℝ) := by exact_mod_cast hEP
  set N : ℝ := ((#P : ℕ) : ℝ)
  set E : ℝ := ((energy r B : ℕ) : ℝ)
  have hN : c * (p : ℝ) ^ d ≤ N := hP
  have hcp : 0 < c * (p : ℝ) ^ d := by positivity
  have hA : c ^ r * (p : ℝ) ^ (r * d) ≤ E := by
    calc c ^ r * (p : ℝ) ^ (r * d) = (c * (p : ℝ) ^ d) ^ r := by rw [mul_pow, ← pow_mul, mul_comm d r]
      _ ≤ N ^ r := pow_le_pow_left₀ hcp.le hN r
      _ ≤ E := hEPR
  have hid := exponent_identity r d hr1
  have hzp : (p : ℝ) ^ (r * d) * (p : ℝ) ^ ((delta r d : ℤ) - h) *
      ((p : ℝ) ^ d * (p : ℝ) ^ eexp r d * (p : ℝ) ^ h) = (p : ℝ) ^ (2 * (r * d)) := by
    have hp0' : (p : ℝ) ≠ 0 := hp0.ne'
    simp only [← zpow_natCast]
    rw [← zpow_add₀ hp0', ← zpow_add₀ hp0', ← zpow_add₀ hp0', ← zpow_add₀ hp0']
    congr 1
    have : ((d + eexp r d + delta r d : ℕ) : ℤ) = ((r * d : ℕ) : ℤ) := by rw [hid]
    push_cast at this ⊢
    linarith
  have hB : c ^ (2 * r) / 2 ^ d * ((p : ℝ) ^ (r * d) * (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤ E := by
    have hpos : 0 < (p : ℝ) ^ d * (p : ℝ) ^ eexp r d * (p : ℝ) ^ h := by positivity
    have h2 : c ^ (2 * r) * (p : ℝ) ^ (2 * (r * d)) ≤
        (p : ℝ) ^ d * (2 ^ d * (p : ℝ) ^ eexp r d) * (p : ℝ) ^ h * E := by
      calc c ^ (2 * r) * (p : ℝ) ^ (2 * (r * d)) = (c * (p : ℝ) ^ d) ^ (2 * r) := by
            rw [mul_pow, ← pow_mul, show d * (2 * r) = 2 * (r * d) by ring]
        _ ≤ N ^ (2 * r) := pow_le_pow_left₀ hcp.le hN _
        _ ≤ _ := hkeyR
    rw [← hzp] at h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (p : ℝ) ^ d * (2 ^ d * (p : ℝ) ^ eexp r d) * (p : ℝ) ^ h * E =
        2 ^ d * E * ((p : ℝ) ^ d * (p : ℝ) ^ eexp r d * (p : ℝ) ^ h) := by ring
    rw [this] at h2
    nlinarith
  have hm1 : min (c ^ r) (c ^ (2 * r) / 2 ^ d) ≤ c ^ r := min_le_left _ _
  have hm2 : min (c ^ r) (c ^ (2 * r) / 2 ^ d) ≤ c ^ (2 * r) / 2 ^ d := min_le_right _ _
  have hX : 0 ≤ (p : ℝ) ^ (r * d) := by positivity
  have hY : 0 ≤ (p : ℝ) ^ (r * d) * (p : ℝ) ^ ((delta r d : ℤ) - h) := by positivity
  have e1 : min (c ^ r) (c ^ (2 * r) / 2 ^ d) * (p : ℝ) ^ (r * d) ≤ E :=
    (mul_le_mul_of_nonneg_right hm1 hX).trans hA
  have e2 : min (c ^ r) (c ^ (2 * r) / 2 ^ d) *
      ((p : ℝ) ^ (r * d) * (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤ E :=
    (mul_le_mul_of_nonneg_right hm2 hY).trans hB
  have : min (c ^ r) (c ^ (2 * r) / 2 ^ d) / 2 * (p : ℝ) ^ (r * d) *
      (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) =
      (min (c ^ r) (c ^ (2 * r) / 2 ^ d) * (p : ℝ) ^ (r * d) +
        min (c ^ r) (c ^ (2 * r) / 2 ^ d) *
          ((p : ℝ) ^ (r * d) * (p : ℝ) ^ ((delta r d : ℤ) - h))) / 2 := by ring
  rw [this]
  linarith

end Erdos1192QuadraticEnergy
