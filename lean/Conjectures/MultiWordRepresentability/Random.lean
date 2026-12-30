import Conjectures.MultiWordRepresentability.Expansion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Sym.Card

/-!
# The random graph

The random graph has vertex set `Fin n`, and every pair is an edge with probability `1 / q`,
independently. It is modelled by the uniform choice of a function `ω` from the pairs to
`Fin q`; the pair `e` is an edge when `ω e = 0`.
-/

namespace MultiWordRepresentability

open Finset SimpleGraph

/-! ## Counting -/

section Pr

variable {E : Type} [Fintype E] [DecidableEq E] {q : ℕ}

open Classical in
/-- The probability of an event under the uniform choice of `ω : E → Fin q`. -/
noncomputable def pr (A : (E → Fin q) → Prop) : ℝ :=
  (#(univ.filter A) : ℝ) / (q : ℝ) ^ Fintype.card E

theorem pr_def (A : (E → Fin q) → Prop) [DecidablePred A] :
    pr A = (#(univ.filter A) : ℝ) / (q : ℝ) ^ Fintype.card E := by
  unfold pr
  congr!

theorem pr_false {A : (E → Fin q) → Prop} (h : ∀ ω, ¬ A ω) : pr A = 0 := by
  classical
  rw [pr_def, filter_false_of_mem fun ω _ => h ω]
  simp

theorem pr_mono {A B : (E → Fin q) → Prop} (h : ∀ ω, A ω → B ω) : pr A ≤ pr B := by
  classical
  rw [pr_def, pr_def]
  gcongr
  exact h _

theorem pr_le_sum {ι : Type*} (S : Finset ι) (A : (E → Fin q) → Prop)
    (B : ι → (E → Fin q) → Prop) (h : ∀ ω, A ω → ∃ i ∈ S, B i ω) :
    pr A ≤ ∑ i ∈ S, pr (B i) := by
  classical
  simp only [pr_def]
  rw [← sum_div]
  gcongr
  rw [← Nat.cast_sum, Nat.cast_le]
  refine (card_le_card (t := S.biUnion fun i => univ.filter (B i)) ?_).trans card_biUnion_le
  intro ω hω
  simpa using h ω (mem_filter.1 hω).2

/-- Markov's inequality for the number of events that occur. -/
theorem pr_markov {ι : Type*} (S : Finset ι) (B : ι → (E → Fin q) → Prop) (n : ℕ)
    (A : (E → Fin q) → Prop) (h : ∀ ω, A ω → ∃ T ⊆ S, (∀ i ∈ T, B i ω) ∧ n ≤ 2 * #T) :
    pr A * n ≤ 2 * ∑ i ∈ S, pr (B i) := by
  classical
  simp only [pr_def]
  rw [← sum_div, div_mul_eq_mul_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : ∑ i ∈ S, #(univ.filter (B i)) = ∑ ω, #(S.filter fun i => B i ω) := by
    simp only [card_filter]
    exact sum_comm
  have h2 : #(univ.filter A) * n ≤ 2 * ∑ i ∈ S, #(univ.filter (B i)) := by
    rw [h1, mul_sum]
    calc #(univ.filter A) * n = ∑ ω with A ω, n := by simp
      _ ≤ ∑ ω with A ω, 2 * #(S.filter fun i => B i ω) := by
          refine sum_le_sum fun ω hω => ?_
          obtain ⟨T, hT, hB, hn⟩ := h ω (mem_filter.1 hω).2
          exact hn.trans (Nat.mul_le_mul_left _ (card_le_card fun i hi =>
            mem_filter.2 ⟨hT hi, hB i hi⟩))
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  exact_mod_cast h2

theorem pr_forall (hq : 0 < q) (F : Finset E) (T : Finset (Fin q)) :
    pr (fun ω : E → Fin q => ∀ e ∈ F, ω e ∈ T) = ((#T : ℝ) / q) ^ #F := by
  classical
  rw [pr_def]
  have h1 : (univ.filter fun ω : E → Fin q => ∀ e ∈ F, ω e ∈ T) =
      Fintype.piFinset fun e => if e ∈ F then T else univ := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h e => ?_, fun h e he => by simpa [he] using h e⟩
    split_ifs with he
    · exact h e he
    · exact mem_univ _
  have h2 : ∀ e, #(if e ∈ F then T else (univ : Finset (Fin q))) = if e ∈ F then #T else q := by
    intro e
    split_ifs <;> simp
  rw [h1, Fintype.card_piFinset]
  simp only [h2]
  rw [prod_ite, prod_const, prod_const, div_pow]
  have h3 : #(univ.filter (· ∈ F)) = #F := by congr 1; ext; simp
  have h4 : #(univ.filter fun e : E => e ∉ F) + #F = Fintype.card E := by
    rw [← h3, add_comm, card_filter_add_card_filter_not, card_univ]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [h3, ← h4, pow_add]
  push_cast
  field_simp

theorem pr_zero (hq : 0 < q) (F : Finset E) :
    pr (fun ω : E → Fin q => ∀ e ∈ F, (ω e).val = 0) = (1 / (q : ℝ)) ^ #F := by
  have := pr_forall hq F {⟨0, hq⟩}
  simpa [Fin.ext_iff] using this

theorem pr_ne_zero (hq : 0 < q) (F : Finset E) :
    pr (fun ω : E → Fin q => ∀ e ∈ F, (ω e).val ≠ 0) = (1 - 1 / (q : ℝ)) ^ #F := by
  have := pr_forall hq F (univ.erase ⟨0, hq⟩)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub hq,
    sub_div, Nat.cast_one, div_self (by exact_mod_cast hq.ne')] at this
  simpa [Fin.ext_iff] using this

theorem exists_of_pr (hq : 0 < q) (A B C : (E → Fin q) → Prop) (h : pr A + pr B + pr C < 1) :
    ∃ ω, ¬ A ω ∧ ¬ B ω ∧ ¬ C ω := by
  classical
  by_contra hc
  push Not at hc
  have h1 := pr_le_sum (univ : Finset (Fin 3)) (fun _ : E → Fin q => True) ![A, B, C] (by
    intro ω _
    by_cases ha : A ω
    · exact ⟨0, mem_univ _, ha⟩
    by_cases hb : B ω
    · exact ⟨1, mem_univ _, hb⟩
    exact ⟨2, mem_univ _, hc ω ha hb⟩)
  have h2 : pr (fun _ : E → Fin q => True) = 1 := by
    have := pr_zero (E := E) hq ∅
    simpa using this
  rw [h2, Fin.sum_univ_three] at h1
  exact absurd h (not_lt.2 h1)

end Pr

/-! ## The three events -/

section Graph

variable {n q : ℕ}

/-- The random graph. -/
def gr (ω : Sym2 (Fin n) → Fin q) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (ω s(x, y)).val = 0
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two disjoint sets of `s` vertices without edges between them. -/
theorem pr_not_edgeDense (hq : 0 < q) (s : ℕ) :
    pr (fun ω : Sym2 (Fin n) → Fin q => ¬ EdgeDense (gr ω) s) ≤
      (n.choose s : ℝ) ^ 2 * (1 - 1 / (q : ℝ)) ^ (s * s) := by
  classical
  have hq1 : (0 : ℝ) ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hq)]
    exact_mod_cast hq
  let I := (univ : Finset (Fin n)).powersetCard s
  refine (pr_le_sum (I ×ˢ I) _ (fun XY ω => Disjoint XY.1 XY.2 ∧
    ∀ e ∈ (XY.1 ×ˢ XY.2).image fun z => s(z.1, z.2), (ω e).val ≠ 0) ?_).trans ?_
  · intro ω h
    unfold EdgeDense at h
    push Not at h
    obtain ⟨X, Y, hXY, hX, hY, h⟩ := h
    obtain ⟨X', hX', hXc⟩ := exists_subset_card_eq hX
    obtain ⟨Y', hY', hYc⟩ := exists_subset_card_eq hY
    refine ⟨(X', Y'), mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hXc⟩,
      mem_powersetCard.2 ⟨subset_univ _, hYc⟩⟩, hXY.mono hX' hY', ?_⟩
    intro e he h0
    obtain ⟨⟨x, y⟩, hz, rfl⟩ := mem_image.1 he
    obtain ⟨hx, hy⟩ := mem_product.1 hz
    refine h x (hX' hx) y (hY' hy) ⟨?_, h0⟩
    rintro rfl
    exact disjoint_left.1 hXY (hX' hx) (hY' hy)
  · have : ∀ XY ∈ I ×ˢ I, pr (fun ω : Sym2 (Fin n) → Fin q => Disjoint XY.1 XY.2 ∧
        ∀ e ∈ (XY.1 ×ˢ XY.2).image fun z => s(z.1, z.2), (ω e).val ≠ 0)
          ≤ (1 - 1 / (q : ℝ)) ^ (s * s) := by
      rintro ⟨X, Y⟩ h
      obtain ⟨hX, hY⟩ := mem_product.1 h
      have hX := (mem_powersetCard.1 hX).2
      have hY := (mem_powersetCard.1 hY).2
      by_cases hXY : Disjoint X Y
      · refine (pr_mono fun ω h => h.2).trans ?_
        rw [pr_ne_zero hq, card_image_of_injOn, card_product, hX, hY]
        rintro ⟨x, y⟩ hz ⟨x', y'⟩ hz' h
        simp only [coe_product, Set.mem_prod, mem_coe] at hz hz'
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · have h1 : x = y' := h1
          subst h1
          exact absurd hz'.2 (disjoint_left.1 hXY hz.1)
      · rw [pr_false fun ω h => hXY h.1]
        positivity
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_product, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- `S` has at least `τ |S|` edges, in the form that every vertex of `S` has at least `2 τ`
neighbours in `S`. -/
def Heavy (ω : Sym2 (Fin n) → Fin q) (τ : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, 2 * τ ≤ #(S.filter fun y => x ≠ y ∧ (ω s(x, y)).val = 0)

theorem pr_heavy (hq : 0 < q) (τ : ℕ) (S : Finset (Fin n)) :
    pr (fun ω : Sym2 (Fin n) → Fin q => Heavy ω τ S) ≤
      ((#S).choose 2).choose (τ * #S) * (1 / (q : ℝ)) ^ (τ * #S) := by
  classical
  let K : Finset (Sym2 (Fin n)) := S.offDiag.image Sym2.mk.uncurry
  refine (pr_le_sum (K.powersetCard (τ * #S)) _ (fun F ω => ∀ e ∈ F, (ω e).val = 0) ?_).trans ?_
  · intro ω h
    let A : Finset (Fin n × Fin n) := S.offDiag.filter fun z => (ω s(z.1, z.2)).val = 0
    have h1 : 2 * τ * #S ≤ #A := by
      have : #A = ∑ x ∈ S, #(A.filter fun z => z.1 = x) :=
        card_eq_sum_card_fiberwise fun z hz => (mem_offDiag.1 (mem_filter.1 hz).1).1
      rw [this, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => (h x hx).trans ?_
      refine card_le_card_of_injOn (fun y => (x, y)) (fun y hy => ?_) fun y _ y' _ h => by
        simpa using h
      obtain ⟨hy, h1, h2⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_offDiag.2 ⟨hx, hy, h1⟩, h2⟩, rfl⟩
    have h2 : #A ≤ 2 * #(A.image Sym2.mk.uncurry) := by
      refine card_le_mul_card_image _ _ fun e _ => ?_
      induction e with
      | _ a b =>
        refine (card_le_card (t := {(a, b), (b, a)}) fun z hz => ?_).trans card_le_two
        have := (mem_filter.1 hz).2
        rcases Sym2.eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_insert.2 (.inl (Prod.ext h1 h2))
        · exact mem_insert.2 (.inr (mem_singleton.2 (Prod.ext h1 h2)))
    obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq (s := A.image Sym2.mk.uncurry) (n := τ * #S) (by
      rw [mul_assoc] at h1; omega)
    refine ⟨F, mem_powersetCard.2 ⟨hF.trans (image_subset_image (filter_subset _ _)), hFc⟩, ?_⟩
    intro e he
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (hF he)
    exact (mem_filter.1 hz).2
  · refine (sum_le_sum fun F hF => le_of_eq (pr_zero hq F)).trans (le_of_eq ?_)
    rw [sum_congr rfl fun F hF => by rw [(mem_powersetCard.1 hF).2], sum_const, card_powersetCard,
      nsmul_eq_mul, Sym2.card_image_offDiag]

/-- The successor on a cycle of length `l`. -/
def nxt {l : ℕ} (i : Fin l) : Fin l :=
  if h : i.val + 1 < l then ⟨i.val + 1, h⟩ else ⟨0, i.pos⟩

/-- The vertices `v 0, …, v (l - 1)` form a cycle of `G`. -/
def IsCyc {V : Type*} (G : SimpleGraph V) {l : ℕ} (v : Fin l → V) : Prop :=
  Function.Injective v ∧ ∀ i, G.Adj (v i) (v (nxt i))

theorem pr_isCyc (hq : 0 < q) {l : ℕ} (hl : 3 ≤ l) (v : Fin l → Fin n) :
    pr (fun ω : Sym2 (Fin n) → Fin q => IsCyc (gr ω) v) ≤ (1 / (q : ℝ)) ^ l := by
  classical
  by_cases hv : Function.Injective v
  · let F := (univ : Finset (Fin l)).image fun i => s(v i, v (nxt i))
    have hF : #F = l := by
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro i j h
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hv h1
      · have h1 := congrArg Fin.val (hv h1)
        have h2 := congrArg Fin.val (hv h2)
        unfold nxt at h1 h2
        ext
        split_ifs at h1 h2 <;> simp only at h1 h2 <;> omega
    refine (pr_mono (B := fun ω => ∀ e ∈ F, (ω e).val = 0) fun ω h e he => ?_).trans
      (le_of_eq ((pr_zero hq F).trans (by rw [hF])))
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    exact (h.2 i).2
  · rw [pr_false fun ω h => hv h.1]
    positivity

end Graph

/-! ## Estimates -/

theorem choose_le_three (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (3 * n / k) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / k.factorial ≤ 3 ^ k := by
    refine (Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k).trans ?_
    rw [← Real.exp_one_pow]
    gcongr
    exact Real.exp_one_lt_three.le
  refine h1.trans ?_
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_pow, mul_pow]
  rw [div_le_div_iff₀ hf (by positivity)]
  rw [div_le_iff₀ hf] at h2
  calc (n : ℝ) ^ k * k ^ k ≤ n ^ k * (3 ^ k * k.factorial) := by gcongr
    _ = _ := by ring

theorem estimate_dense {D q t : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t)
    (h : 9 * (D : ℝ) ^ 2 * Real.exp (-t) ≤ 1 / 4) :
    ((D * q).choose (t * q) : ℝ) ^ 2 * (1 - 1 / (q : ℝ)) ^ (t * q * (t * q)) ≤ 1 / 4 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hs : 1 ≤ t * q := Nat.mul_pos ht hq
  have h1 : ((D * q).choose (t * q) : ℝ) ≤ (3 * D) ^ (t * q) := by
    refine (choose_le_three _ hs).trans ?_
    gcongr
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (sub_nonneg.2 ht'),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (sub_nonneg.2 ht'))
        (by linarith : (0 : ℝ) ≤ q)]
  have h2 : (1 - 1 / (q : ℝ)) ^ (t * q * (t * q)) ≤ Real.exp (-t) ^ (t * q) := by
    have h3 : (1 - 1 / (q : ℝ)) ≤ Real.exp (-(1 / q)) := Real.one_sub_le_exp_neg _
    have h4 : (0 : ℝ) ≤ 1 - 1 / q := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hq'
    refine (pow_le_pow_left₀ h4 h3 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  calc _ ≤ ((3 * (D : ℝ)) ^ (t * q)) ^ 2 * Real.exp (-t) ^ (t * q) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) h2
          (pow_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; exact hq') _) (by positivity)
    _ = (9 * (D : ℝ) ^ 2 * Real.exp (-t)) ^ (t * q) := by
        rw [← pow_mul, mul_comm (t * q) 2, pow_mul, ← mul_pow]; congr 1; ring
    _ ≤ (9 * (D : ℝ) ^ 2 * Real.exp (-t)) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (h.trans (by norm_num)) hs
    _ ≤ 1 / 4 := by rwa [pow_one]

theorem estimate_heavy_term {D q τ a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a) (hτ : 1 ≤ τ)
    (h : 4 * a ≤ τ * q) :
    ((D * q).choose a : ℝ) * ((a.choose 2).choose (τ * a) * (1 / (q : ℝ)) ^ (τ * a)) ≤
      (9 * D / 2 ^ τ) ^ a := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hτ' : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have h' : 4 * (a : ℝ) ≤ τ * q := by exact_mod_cast h
  have h1 := choose_le_three (D * q) ha
  have h2 : ((a.choose 2).choose (τ * a) : ℝ) ≤ (3 * a / (2 * τ)) ^ (τ * a) := by
    refine (choose_le_three _ (Nat.mul_pos hτ ha)).trans
      (pow_le_pow_left₀ (by positivity) ?_ _)
    have h3 : ((a.choose 2 : ℕ) : ℝ) ≤ a ^ 2 / 2 := by
      rw [Nat.cast_choose_two]
      nlinarith
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ τ)]
  set w : ℝ := 3 * a / (2 * τ * q) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 / 2 := by
    rw [hw, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨σ, rfl⟩ : ∃ σ, τ = σ + 1 := ⟨τ - 1, by omega⟩
  calc _ ≤ (3 * ((D * q : ℕ) : ℝ) / a) ^ a *
        ((3 * a / (2 * ((σ + 1 : ℕ) : ℝ))) ^ ((σ + 1) * a) * (1 / (q : ℝ)) ^ ((σ + 1) * a)) := by
          gcongr
    _ = (3 * ((D * q : ℕ) : ℝ) / a * w ^ (σ + 1)) ^ a := by
        rw [← mul_pow, pow_mul, ← mul_pow]
        congr 3
        rw [hw]
        field_simp
    _ ≤ _ := by
        gcongr
        rw [pow_succ']
        have h3 : 3 * ((D * q : ℕ) : ℝ) / a * w = 9 * D / (2 * ((σ + 1 : ℕ) : ℝ)) := by
          rw [hw]
          push_cast
          field_simp
          ring
        rw [← mul_assoc, h3]
        calc 9 * (D : ℝ) / (2 * ((σ + 1 : ℕ) : ℝ)) * w ^ σ ≤ 9 * D / (2 * 1) * (1 / 2) ^ σ := by
              gcongr
          _ = 9 * D / 2 ^ (σ + 1) := by
              rw [one_div, inv_pow, pow_succ]; field_simp

end MultiWordRepresentability
