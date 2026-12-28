import Conjectures.GorensteinHilbertMinima.GenericRank

/-!
# Linear matrices with noncommuting coefficients

Let `M a` be finitely many matrices over a field `k` acting on row vectors, such that
`dim ∑ a, U * M a ≥ dim U` for every subspace `U`. Then there are `z a` in the division
ring `E k` for which `∑ a, z a * M a` is injective on row vectors over `E k`.

This replaces the use of the theorem of Fortin and Reutenauer on the rank over the free skew field.
The proof takes `z` of largest rank. The bound on blow-ups shows that every chain
`y 0 * A = 0`, `y (i + 1) * A = - y i * B i` can be continued, for all `B i` in the span of the
`M a` over `E k`. The vectors that occur in such chains span a space defined over `k`, and it
violates the hypothesis unless the kernel is zero.
-/

namespace GorensteinHilbertMinima

open Module

universe u

variable {k : Type u} [Field k] {P Q : Type} [Fintype P] (b : ℕ) (M : ℕ → P → Q → k)

/-- The action of `∑ a, c a * M a` on row vectors over `E k`. -/
noncomputable def act (c : ℕ → E k) : (P → E k) →ₗ[E k] (Q → E k) where
  toFun u j := ∑ i, ∑ a ∈ Finset.range b, u i * (c a * algebraMap k (E k) (M a i j))
  map_add' u v := by
    funext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' e u := by
    funext j
    simp [mul_assoc, Finset.mul_sum]

lemma act_apply (c : ℕ → E k) (u : P → E k) (j : Q) : act b M c u j =
    ∑ i, ∑ a ∈ Finset.range b, u i * (c a * algebraMap k (E k) (M a i j)) := rfl

/-- The action of a block matrix with entries in the span of the `M a`. -/
noncomputable def blockAct {d : ℕ} (γ : Fin d → Fin d → ℕ → E k) :
    (Fin d → P → E k) →ₗ[E k] (Fin d → Q → E k) :=
  LinearMap.pi fun w ↦ ∑ x, (act b M (γ x w)).comp (LinearMap.proj x)

lemma blockAct_apply {d : ℕ} (γ : Fin d → Fin d → ℕ → E k) (y : Fin d → P → E k) (w : Fin d) :
    blockAct b M γ y w = ∑ x, act b M (γ x w) (y x) := by
  simp [blockAct]

/-- The bound for blow-ups, for coefficients in the division ring. -/
theorem finrank_range_blockAct_le [Fintype Q] {r : ℕ}
    (hr : ∀ J, rankE (lin b M (gen J)) ≤ r) {d : ℕ} (γ : Fin d → Fin d → ℕ → E k) :
    finrank (E k) (LinearMap.range (blockAct b M γ)) ≤ r * d := by
  classical
  have h1 : ∀ x : Fin d, ∃ q : R k, q ≠ 0 ∧ ∀ w : Fin d, ∀ a, ∃ g,
      a < b → ιE q * γ x w a = ιE g := by
    intro x
    obtain ⟨q, hq, h⟩ := exists_common_denominator
      ((Finset.univ : Finset (Fin d)) ×ˢ Finset.range b) fun wa ↦ γ x wa.1 wa.2
    refine ⟨q, hq, fun w a ↦ ?_⟩
    by_cases ha : a < b
    · obtain ⟨g, hg⟩ := h (w, a) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 ha⟩)
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨0, fun h ↦ absurd h ha⟩
  choose q hq c hc using h1
  refine le_trans ?_ (rankE_blowR_le b M hr d c)
  rw [← LinearEquiv.finrank_map_eq (LinearEquiv.curry (E k) (E k) (Fin d) Q).symm]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  have h2 : (LinearEquiv.curry (E k) (E k) (Fin d) Q).symm (blockAct b M γ y)
      = ∑ x : Fin d × P, (y x.1 x.2 * (ιE (q x.1))⁻¹) •
          (fun w : Fin d × Q ↦ ιE (blowR b M c x w)) := by
    funext ⟨w, j⟩
    change blockAct b M γ y w j = _
    rw [blockAct_apply, Finset.sum_apply, Finset.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [act_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, blowR, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [map_mul, ← hc x w a (Finset.mem_range.1 ha), ιE_cst, mul_assoc, mul_assoc,
      inv_mul_cancel_left₀ (ιE_ne_zero (hq x))]
  refine (congrArg (· ∈ _) h2).mpr ?_
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- Block matrices with `z` on the diagonal and `c x` to the right of it. -/
noncomputable def chainCoeff (z : ℕ → E k) (c : ℕ → ℕ → E k) (d : ℕ) : Fin d → Fin d → ℕ → E k :=
  fun x w ↦ if w = x then z else if (w : ℕ) = x + 1 then c x else 0

lemma act_zero (u : P → E k) : act b M 0 u = 0 := by
  funext j
  simp [act_apply]

/-- The chains of length `n + 1`. -/
noncomputable def chains (z : ℕ → E k) (c : ℕ → ℕ → E k) (n : ℕ) :
    Submodule (E k) (Fin (n + 1) → P → E k) :=
  LinearMap.ker (blockAct b M (chainCoeff z c (n + 1)))

lemma mem_chains {z : ℕ → E k} {c : ℕ → ℕ → E k} {n : ℕ} {y : Fin (n + 1) → P → E k} :
    y ∈ chains b M z c n ↔ act b M z (y 0) = 0 ∧
      ∀ i : Fin n, act b M z (y i.succ) + act b M (c i) (y i.castSucc) = 0 := by
  have h0 : blockAct b M (chainCoeff z c (n + 1)) y 0 = act b M z (y 0) := by
    rw [blockAct_apply, Finset.sum_eq_single 0]
    · simp [chainCoeff]
    · intro x _ hx
      rw [chainCoeff, ite_eq_right (Ne.symm hx), ite_eq_right (by simp), act_zero]
    · simp
  have hs : ∀ i : Fin n, blockAct b M (chainCoeff z c (n + 1)) y i.succ
      = act b M z (y i.succ) + act b M (c i) (y i.castSucc) := by
    intro i
    rw [blockAct_apply, Finset.sum_eq_add_of_mem i.succ i.castSucc (Finset.mem_univ _)
      (Finset.mem_univ _) (Fin.castSucc_lt_succ).ne']
    · congr 1
      · simp [chainCoeff]
      · rw [chainCoeff, ite_eq_right (Fin.castSucc_lt_succ).ne', ite_eq_left (by simp)]
        rfl
    · rintro x - ⟨h1, h2⟩
      rw [chainCoeff, ite_eq_right (Ne.symm h1), ite_eq_right, act_zero]
      intro h
      apply h2
      ext
      simpa using h.symm
  rw [chains, LinearMap.mem_ker, funext_iff, Fin.forall_fin_succ, h0]
  simp only [hs, Pi.zero_apply]

variable [Fintype Q]

/-- For `z` of largest rank, chains can be continued. -/
theorem chain_continue {r : ℕ} (hr : ∀ J, rankE (lin b M (gen J)) ≤ r) (z : ℕ → E k)
    (hz : finrank (E k) (LinearMap.range (act b M z)) = r) (c : ℕ → ℕ → E k) (n : ℕ) :
    ∀ y ∈ chains b M z c n, ∃ v, act b M z v + act b M (c n) (y (Fin.last n)) = 0 := by
  classical
  set κ := finrank (E k) (LinearMap.ker (act b M z)) with hκ
  have hrn : r + κ = Fintype.card P := by
    have := LinearMap.finrank_range_add_finrank_ker (act b M z)
    rwa [hz, Module.finrank_fintype_fun_eq_card] at this
  have lower : ∀ n, (n + 1) * κ ≤ finrank (E k) (chains b M z c n) := by
    intro n
    have h1 := LinearMap.finrank_range_add_finrank_ker (blockAct b M (chainCoeff z c (n + 1)))
    have h2 := finrank_range_blockAct_le b M hr (chainCoeff z c (n + 1))
    rw [Module.finrank_pi_fintype] at h1
    simp only [Module.finrank_fintype_fun_eq_card, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← hrn] at h1
    rw [chains]
    nlinarith
  let res : ∀ n, chains b M z c (n + 1) →ₗ[E k] chains b M z c n := fun n ↦
    { toFun := fun y ↦ ⟨fun i ↦ y.1 i.castSucc, (mem_chains b M).2
        ⟨((mem_chains b M).1 y.2).1, fun i ↦ ((mem_chains b M).1 y.2).2 i.castSucc⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : ∀ n, finrank (E k) (LinearMap.ker (res n)) ≤ κ := by
    intro n
    have h0 : ∀ y : LinearMap.ker (res n), ∀ i : Fin (n + 1), y.1.1 i.castSucc = 0 :=
      fun y i ↦ congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 y.2)) i
    refine LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict (LinearMap.ker (act b M z))
        ((LinearMap.proj (Fin.last (n + 1))).comp
          ((Submodule.subtype _).comp (Submodule.subtype _))) fun y ↦ ?_) fun y y' h ↦ ?_
    · have := ((mem_chains b M).1 y.1.2).2 (Fin.last n)
      rw [h0 y, map_zero, add_zero] at this
      exact this
    · refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
      induction i using Fin.lastCases with
      | last => exact congrArg (fun v : LinearMap.ker (act b M z) ↦ (v : P → E k)) h
      | cast i => rw [h0, h0]
  have dim : ∀ n, finrank (E k) (chains b M z c n) ≤ (n + 1) * κ := by
    intro n
    induction n with
    | zero =>
      refine le_trans ?_ (Nat.le_mul_of_pos_left κ (Nat.succ_pos 0))
      refine LinearMap.finrank_le_finrank_of_injective
        (f := LinearMap.codRestrict (LinearMap.ker (act b M z))
          ((LinearMap.proj 0).comp (Submodule.subtype _)) fun y ↦ ((mem_chains b M).1 y.2).1)
          fun y y' h ↦ Subtype.ext (funext fun i ↦ ?_)
      rw [show i = 0 from Fin.ext (by omega)]
      exact congrArg (fun v : LinearMap.ker (act b M z) ↦ (v : P → E k)) h
    | succ n ih =>
      have h1 := LinearMap.finrank_range_add_finrank_ker (res n)
      have h2 := Submodule.finrank_le (LinearMap.range (res n))
      have h3 := hker n
      rw [add_mul _ 1, one_mul]
      omega
  have hsurj : LinearMap.range (res n) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := LinearMap.finrank_range_add_finrank_ker (res n)
    have h2 := Submodule.finrank_le (LinearMap.range (res n))
    have h3 := hker n
    have h4 := lower (n + 1)
    have h5 := dim n
    rw [add_mul _ 1, one_mul] at h4
    omega
  intro y hy
  obtain ⟨y', hy'⟩ := LinearMap.range_eq_top.1 hsurj ⟨y, hy⟩
  refine ⟨y'.1 (Fin.last (n + 1)), ?_⟩
  have h1 := ((mem_chains b M).1 y'.2).2 (Fin.last n)
  have h2 : y'.1 (Fin.last n).castSucc = y (Fin.last n) :=
    congrFun (congrArg Subtype.val hy') (Fin.last n)
  rw [h2] at h1
  exact h1

/-- The last vectors of chains. -/
def Reach (z : ℕ → E k) (u : P → E k) : Prop :=
  ∃ n c, ∃ y ∈ chains b M z c n, y (Fin.last n) = u

omit [Fintype Q] in
lemma reach_of_ker {z : ℕ → E k} {u : P → E k} (h : act b M z u = 0) : Reach b M z u :=
  ⟨0, 0, fun _ ↦ u, (mem_chains b M).2 ⟨h, fun i ↦ i.elim0⟩, rfl⟩

omit [Fintype Q] in
lemma mem_chains_update {z : ℕ → E k} {c : ℕ → ℕ → E k} {n : ℕ} {y : Fin (n + 1) → P → E k}
    (h : y ∈ chains b M z c n) (e : ℕ → E k) : y ∈ chains b M z (Function.update c n e) n := by
  rw [mem_chains] at h ⊢
  refine ⟨h.1, fun i ↦ ?_⟩
  rw [Function.update_of_ne i.2.ne]
  exact h.2 i

lemma reach_continue {r : ℕ} (hr : ∀ J, rankE (lin b M (gen J)) ≤ r) {z : ℕ → E k}
    (hz : finrank (E k) (LinearMap.range (act b M z)) = r) {u : P → E k} (hu : Reach b M z u)
    (e : ℕ → E k) : ∃ v, Reach b M z v ∧ act b M z v + act b M e u = 0 := by
  obtain ⟨n, c, y, hy, rfl⟩ := hu
  have h1 := mem_chains_update b M hy e
  obtain ⟨v, hv⟩ := chain_continue b M hr z hz _ n y h1
  rw [Function.update_self] at hv
  refine ⟨v, ⟨n + 1, Function.update c n e, Fin.snoc y v, (mem_chains b M).2 ⟨?_, fun i ↦ ?_⟩,
    Fin.snoc_last _ _⟩, hv⟩
  · have := ((mem_chains b M).1 h1).1
    rwa [← Fin.castSucc_zero, Fin.snoc_castSucc]
  · induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Function.update_self]
      exact hv
    | cast i =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact ((mem_chains b M).1 h1).2 i

omit [Fintype P] [Fintype Q] in
/-- A left subspace of `E k ^ P` that is stable under multiplication on the right is spanned by
its vectors with entries in `k`. -/
theorem le_span_const [Finite P] (W : Submodule (E k) (P → E k))
    (hW : ∀ w ∈ W, ∀ e : E k, (fun i ↦ w i * e) ∈ W) :
    ∀ w ∈ W, w ∈ Submodule.span (E k)
      {x | x ∈ W ∧ ∃ u : P → k, x = fun i ↦ algebraMap k (E k) (u i)} := by
  classical
  cases nonempty_fintype P
  set X := Submodule.span (E k) {x | x ∈ W ∧ ∃ u : P → k, x = fun i ↦ algebraMap k (E k) (u i)}
  let supp : (P → E k) → Finset P := fun w ↦ Finset.univ.filter fun i ↦ w i ≠ 0
  have hsupp : ∀ w i, i ∈ supp w ↔ w i ≠ 0 := by simp [supp]
  have main : ∀ n, ∀ w ∈ W, (supp w).card = n → w ∈ X := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih
    intro w hw hn
    by_cases h0 : w = 0
    · rw [h0]; exact X.zero_mem
    obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h
      exact h0 (funext h)
    by_cases hmin : ∃ w₀ ∈ W, w₀ ≠ 0 ∧ supp w₀ ⊂ supp w
    · obtain ⟨w₀, hw₀, hne, hss⟩ := hmin
      obtain ⟨i₁, hi₁⟩ : ∃ i, w₀ i ≠ 0 := by
        by_contra! h
        exact hne (funext h)
      have h1 : w₀ ∈ X := ih _ (hn ▸ Finset.card_lt_card hss) w₀ hw₀ rfl
      set e := w i₁ * (w₀ i₁)⁻¹
      have h2 : w - e • w₀ ∈ X := by
        refine ih _ (hn ▸ Finset.card_lt_card ?_) _ (W.sub_mem hw (W.smul_mem e hw₀)) rfl
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi ↦ ?_, fun h ↦ ?_⟩
        · rw [hsupp] at hi ⊢
          intro h
          have : w₀ i = 0 := by
            by_contra h'
            exact (hsupp w i).1 (hss.1 ((hsupp w₀ i).2 h')) h
          exact hi (by simp [h, this])
        · have h3 := (hsupp w i₁).1 (hss.1 ((hsupp w₀ i₁).2 hi₁))
          have h4 := (hsupp w i₁).2 h3
          rw [← h, hsupp] at h4
          exact h4 (by simp [e, hi₁])
      have := X.add_mem h2 (X.smul_mem e h1)
      rwa [sub_add_cancel] at this
    · push Not at hmin
      set w₁ := (w i₀)⁻¹ • w with hw₁
      have hw₁W : w₁ ∈ W := W.smul_mem _ hw
      have h1 : w₁ i₀ = 1 := by simp [hw₁, hi₀]
      have hs1 : ∀ i, w i = 0 → w₁ i = 0 := fun i h ↦ by simp [hw₁, h]
      have hcomm : ∀ e : E k, e • w₁ - (fun i ↦ w₁ i * e) = 0 := by
        intro e
        by_contra hne
        refine hmin _ (W.sub_mem (W.smul_mem e hw₁W) (hW _ hw₁W e)) hne ?_
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi ↦ ?_, fun h ↦ ?_⟩
        · rw [hsupp] at hi ⊢
          intro h
          exact hi (by simp [hs1 i h])
        · have := (hsupp w i₀).2 hi₀
          rw [← h, hsupp] at this
          exact this (by simp [h1])
      have hc : ∀ i, ∃ c : k, algebraMap k (E k) c = w₁ i := fun i ↦
        mem_of_commute fun r ↦ sub_eq_zero.1 (congrFun (hcomm (ιE r)) i)
      choose u hu using hc
      have h2 : w₁ ∈ X := Submodule.subset_span ⟨hw₁W, u, funext fun i ↦ (hu i).symm⟩
      have h3 : w = w i₀ • w₁ := by
        rw [hw₁, smul_smul, mul_inv_cancel₀ hi₀, one_smul]
      rw [h3]
      exact X.smul_mem _ h2
  exact fun w hw ↦ main _ w hw rfl

/-- The vectors over `k` in a left subspace. -/
def constPart {A : Type} (W : Submodule (E k) (A → E k)) : Submodule k (A → k) where
  carrier := {u | (fun i ↦ algebraMap k (E k) (u i)) ∈ W}
  zero_mem' := by
    change (fun i : A ↦ algebraMap k (E k) ((0 : A → k) i)) ∈ W
    simp only [Pi.zero_apply, map_zero]
    exact W.zero_mem
  add_mem' {u v} hu hv := by
    change (fun i : A ↦ algebraMap k (E k) ((u + v) i)) ∈ W
    simp only [Pi.add_apply, map_add]
    exact W.add_mem hu hv
  smul_mem' c u hu := by
    change (fun i : A ↦ algebraMap k (E k) ((c • u) i)) ∈ W
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact W.smul_mem (algebraMap k (E k) c) hu

omit [Fintype P] in
lemma finrank_le_constPart [Finite P] (W : Submodule (E k) (P → E k))
    (hW : ∀ w ∈ W, ∀ e : E k, (fun i ↦ w i * e) ∈ W) :
    finrank (E k) W ≤ finrank k (constPart W) := by
  cases nonempty_fintype P
  let β := Module.finBasis k (constPart W)
  let f : Fin (finrank k (constPart W)) → P → E k := fun x i ↦ algebraMap k (E k) ((β x).1 i)
  have h : W ≤ Submodule.span (E k) (Set.range f) := by
    intro w hw
    refine Submodule.span_le.2 ?_ (le_span_const W hW w hw)
    rintro _ ⟨hx, u, rfl⟩
    have h1 := β.sum_repr ⟨u, hx⟩
    have h2 : (fun i ↦ algebraMap k (E k) (u i))
        = ∑ x, algebraMap k (E k) (β.repr ⟨u, hx⟩ x) • f x := by
      funext i
      have h3 := congrFun (congrArg Subtype.val h1) i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, f, ← map_mul, ← map_sum]
      congr 1
      refine h3.symm.trans ?_
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [h2]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  refine (Submodule.finrank_mono h).trans ((finrank_range_le_card f).trans_eq ?_)
  exact Fintype.card_fin _

lemma constPart_finrank_le (Z : Submodule (E k) (Q → E k)) :
    finrank k (constPart Z) ≤ finrank (E k) Z := by
  classical
  let β := Module.finBasis k (constPart Z)
  let v : Fin (finrank k (constPart Z)) → Q → k := fun x ↦ (β x).1
  have hv : LinearIndependent k v := 
    β.linearIndependent.map' (constPart Z).subtype (Submodule.ker_subtype _)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination k v)
    (by
      rw [LinearMap.ker_eq_bot]
      refine (injective_iff_map_eq_zero _).2 fun e he ↦ funext ?_
      exact Fintype.linearIndependent_iff.1 hv e he)
  have hgv : ∀ x y, ∑ j, v x j * g (Pi.single j 1) y = if x = y then 1 else 0 := by
    intro x y
    have h1 := congrFun (LinearMap.congr_fun hg (Pi.single x 1)) y
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
      LinearMap.pi_apply_eq_sum_univ g] at h1
    have e : ∀ i : Q, (fun j ↦ if i = j then (1 : k) else 0) = Pi.single i 1 := fun i ↦ by
      funext j
      simp [Pi.single_apply, eq_comm]
    simp only [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    simp [Pi.single_apply, eq_comm]
  let f : Fin (finrank k (constPart Z)) → Z := fun x ↦
    ⟨fun j ↦ algebraMap k (E k) (v x j), (β x).2⟩
  have hf : LinearIndependent (E k) f := by
    refine Fintype.linearIndependent_iff.2 fun e he y ↦ ?_
    have h1 : ∀ j, ∑ x, e x * algebraMap k (E k) (v x j) = 0 := by
      intro j
      have := congrFun (congrArg Subtype.val he) j
      simpa [f] using this
    have h2 : ∑ j, (∑ x, e x * algebraMap k (E k) (v x j)) *
        algebraMap k (E k) (g (Pi.single j 1) y) = e y := by
      simp_rw [Finset.sum_mul, mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← map_sum, hgv]
      simp
    rw [← h2]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [h1, zero_mul]
  simpa using hf.fintype_card_le_finrank

/-- **Linear matrices with noncommuting coefficients.** If no subspace is mapped by the `M a`
into a space of smaller dimension, some linear combination with coefficients in `E k` is
injective. -/
theorem exists_injective_act
    (hall : ∀ U : Submodule k (P → k), finrank k U ≤
      finrank k (Submodule.span k {v : Q → k | ∃ u ∈ U, ∃ a < b, v = fun j ↦ ∑ i, u i * M a i j})) :
    ∃ z : ℕ → E k, Function.Injective (act b M z) := by
  classical
  have hbdd : ∀ J, rankE (lin b M (gen J)) ≤ Fintype.card P := fun J ↦ finrank_range_le_card _
  obtain ⟨r, ⟨J₀, hJ₀⟩, hmax⟩ : ∃ r, (∃ J, rankE (lin b M (gen (k := k) J)) = r) ∧
      ∀ J, rankE (lin b M (gen (k := k) J)) ≤ r := by
    have hex : ∃ r, ∀ J, rankE (lin b M (gen (k := k) J)) ≤ r := ⟨_, hbdd⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    by_contra! h
    have h1 : ∀ J, rankE (lin b M (gen (k := k) J)) < Nat.find hex :=
      fun J ↦ lt_of_le_of_ne (Nat.find_spec hex J) (h J)
    have h0 := h1 0
    exact Nat.find_min hex (m := Nat.find hex - 1) (by omega) fun J ↦ by have := h1 J; omega
  let z : ℕ → E k := fun a ↦ ιE (gen J₀ a)
  have hz : finrank (E k) (LinearMap.range (act b M z)) = r := by
    rw [← hJ₀, rankE]
    have h1 : ∀ u, act b M z u = ∑ i, u i • fun j ↦ ιE (lin b M (gen J₀) i j) := by
      intro u
      funext j
      rw [act_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, lin, map_sum, Finset.mul_sum, map_mul, ιE_cst, z]
    have h2 : LinearMap.range (act b M z)
        = Submodule.span (E k) (Set.range fun i j ↦ ιE (lin b M (gen J₀) i j)) := by
      ext x
      rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
      simp only [h1]
    rw [h2]
  refine ⟨z, ?_⟩
  let Z : Submodule (E k) (Q → E k) :=
    Submodule.span (E k) {x | ∃ u c, Reach b M z u ∧ x = act b M c u}
  let W := Z.comap (act b M z)
  have hZ : ∀ x ∈ Z, ∃ y, act b M z y = x ∧ ∀ c, act b M c y ∈ Z := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨u, c, hu, rfl⟩ := h
      obtain ⟨v, hv, h⟩ := reach_continue b M hmax hz hu c
      refine ⟨-v, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right h).symm, fun c' ↦ ?_⟩
      rw [map_neg]
      exact Z.neg_mem (Submodule.subset_span ⟨v, c', hv, rfl⟩)
    | zero => exact ⟨0, map_zero _, fun c ↦ by rw [map_zero]; exact Z.zero_mem⟩
    | add x x' _ _ h h' =>
      obtain ⟨y, hy, hy'⟩ := h
      obtain ⟨w, hw, hw'⟩ := h'
      exact ⟨y + w, by rw [map_add, hy, hw], fun c ↦ by
        rw [map_add]; exact Z.add_mem (hy' c) (hw' c)⟩
    | smul e x _ h =>
      obtain ⟨y, hy, hy'⟩ := h
      exact ⟨e • y, by rw [map_smul, hy], fun c ↦ by rw [map_smul]; exact Z.smul_mem e (hy' c)⟩
  have hWZ : ∀ w ∈ W, ∀ c, act b M c w ∈ Z := by
    intro w hw c
    obtain ⟨y, hy, hy'⟩ := hZ _ hw
    have h1 : act b M z (w - y) = 0 := by rw [map_sub, hy, sub_self]
    have h2 : act b M c (w - y) ∈ Z := Submodule.subset_span ⟨_, c, reach_of_ker b M h1, rfl⟩
    have := Z.add_mem h2 (hy' c)
    rwa [← map_add, sub_add_cancel] at this
  have hWr : ∀ w ∈ W, ∀ e : E k, (fun i ↦ w i * e) ∈ W := by
    intro w hw e
    have h1 : act b M z (fun i ↦ w i * e) = act b M (fun a ↦ e * z a) w := by
      funext j
      simp only [act_apply, mul_assoc]
    change act b M z _ ∈ Z
    rw [h1]
    exact hWZ w hw _
  have h1 := finrank_le_constPart W hWr
  have h2 := hall (constPart W)
  have h3 : Submodule.span k {v : Q → k | ∃ u ∈ constPart W, ∃ a < b,
      v = fun j ↦ ∑ i, u i * M a i j} ≤ constPart Z := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, a, ha, rfl⟩
    have h4 := hWZ _ hu (Pi.single a 1)
    have h5 : act b M (Pi.single a 1) (fun i ↦ algebraMap k (E k) (u i))
        = fun j ↦ algebraMap k (E k) (∑ i, u i * M a i j) := by
      funext j
      rw [act_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc
        simp [hc]
      · exact fun h ↦ absurd (Finset.mem_range.2 ha) h
    rw [h5] at h4
    exact h4
  have h4 := (Submodule.finrank_mono h3).trans (constPart_finrank_le Z)
  have h5 := LinearMap.finrank_range_add_finrank_ker ((act b M z).domRestrict W)
  have h6 : LinearMap.range ((act b M z).domRestrict W) = Z := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact w.2
    · intro hx
      obtain ⟨y, hy, -⟩ := hZ x hx
      exact ⟨⟨y, by change act b M z y ∈ Z; rwa [hy]⟩, hy⟩
  rw [h6] at h5
  have h7 : LinearMap.ker ((act b M z).domRestrict W) = ⊥ := by
    apply Submodule.finrank_eq_zero.1
    omega
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  have hu' : u ∈ W := by
    change act b M z u ∈ Z
    rw [hu]
    exact Z.zero_mem
  have h8 : (⟨u, hu'⟩ : W) ∈ LinearMap.ker ((act b M z).domRestrict W) := hu
  rw [h7] at h8
  exact congrArg Subtype.val ((Submodule.mem_bot _).1 h8)

end GorensteinHilbertMinima
