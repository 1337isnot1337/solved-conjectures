import Conjectures.ErdosNathansonSimultaneousOrders.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-!
# Counting choices: auxiliary elements and groups with a prescribed sum

The written proof draws the new labels at random. Here they are chosen by counting the values
which violate one of the finitely many tests.
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter

/-- A nonconstant linear form on a box takes values in `V` at few points. -/
lemma card_box_bad {d M : ℕ} (a : Fin d → ℤ) (ha : ∃ i, a i ≠ 0) (b : ℤ) (V : Finset ℤ) :
    ((Fintype.piFinset fun _ : Fin d => range M).filter
      fun f => b + ∑ i, a i * (f i : ℤ) ∈ V).card ≤ V.card * M ^ (d - 1) := by
  classical
  obtain ⟨i0, hi0⟩ := ha
  set S := (Fintype.piFinset fun _ : Fin d => range M).filter
      fun f => b + ∑ i, a i * (f i : ℤ) ∈ V with hS
  have hinj : Set.InjOn (fun f : Fin d → ℕ =>
      (b + ∑ i, a i * (f i : ℤ), fun j : {j : Fin d // j ≠ i0} => f j)) S := by
    intro f _ g _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 := add_left_cancel h1
    rw [← add_sum_erase _ _ (mem_univ i0), ← add_sum_erase _ _ (mem_univ i0)] at h3
    have h4 : ∑ j ∈ univ.erase i0, a j * (f j : ℤ) = ∑ j ∈ univ.erase i0, a j * (g j : ℤ) :=
      sum_congr rfl fun j hj => by
        rw [show f j = g j from congrFun h2 ⟨j, ne_of_mem_erase hj⟩]
    rw [h4] at h3
    have h5 := mul_left_cancel₀ hi0 (add_right_cancel h3)
    funext j
    by_cases hj : j = i0
    · rw [hj]; exact_mod_cast h5
    · exact congrFun h2 ⟨j, hj⟩
  refine (card_le_card_of_injOn _ (t := V ×ˢ Fintype.piFinset fun _ => range M) (fun f hf => ?_)
    hinj).trans_eq ?_
  · obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
    exact mem_product.2 ⟨hf2, Fintype.mem_piFinset.2 fun j => Fintype.mem_piFinset.1 hf1 j⟩
  · rw [card_product, Fintype.card_piFinset, prod_const, card_range, card_univ,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

/-- Finitely many nonconstant tests can be passed simultaneously. -/
lemma exists_box {d M : ℕ} {τ : Type*} (T : Finset τ) (a : τ → Fin d → ℤ) (b : τ → ℤ)
    (V : τ → Finset ℤ) (ha : ∀ t ∈ T, ∃ i, a t i ≠ 0) (hM : ∑ t ∈ T, (V t).card < M) :
    ∃ f : Fin d → ℕ, (∀ i, f i < M) ∧ ∀ t ∈ T, b t + ∑ i, a t i * (f i : ℤ) ∉ V t := by
  classical
  have hM0 : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun i => i.elim0, fun i => i.elim0, fun t ht => ?_⟩
    obtain ⟨i, -⟩ := ha t ht
    exact i.elim0
  set box := Fintype.piFinset fun _ : Fin d => range M with hbox
  set bad := T.biUnion fun t => box.filter fun f => b t + ∑ i, a t i * (f i : ℤ) ∈ V t with hbad
  have hlt : bad.card < box.card := by
    rw [hbox, Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun t ht =>
      card_box_bad (a t) (ha t ht) (b t) (V t))) ?_
    rw [← sum_mul]
    calc (∑ t ∈ T, (V t).card) * M ^ (d - 1) < M * M ^ (d - 1) :=
          Nat.mul_lt_mul_of_pos_right hM (pow_pos hM0 _)
      _ = M ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  obtain ⟨f, hf, hfb⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨f, fun i => mem_range.1 (Fintype.mem_piFinset.1 hf i), fun t ht h => hfb ?_⟩
  exact mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨hf, h⟩⟩

/-- A linear form on the labels which is not constant on some group. -/
def Nonuniform {m : ℕ} {k : Fin m → ℕ} (lam : (Σ g, Fin (k g)) → ℤ) : Prop :=
  ∃ g, ∃ i j : Fin (k g), lam ⟨g, i⟩ ≠ lam ⟨g, j⟩

/-- **Groups with prescribed sums.** Group `g` consists of `k g` integers in the class `c` with
sum `σ g`, each of order `σ g / k g`, and finitely many nonconstant tests are passed. -/
lemma exists_groups {Q c K M m : ℕ} (hQ : 0 < Q) (k σ : Fin m → ℕ) (hk : ∀ g, 0 < k g)
    (hkK : ∀ g, k g ≤ K) (hσ : ∀ g, σ g ≡ k g * c [MOD Q])
    (hbig : ∀ g, 8 * K ^ 2 * Q * (M + 2) ≤ σ g) {τ : Type*} (T : Finset τ)
    (lam : τ → (Σ g, Fin (k g)) → ℤ) (V : τ → Finset ℤ) (hlam : ∀ t ∈ T, Nonuniform (lam t))
    (hM : ∑ t ∈ T, (V t).card < M) :
    ∃ val : (Σ g, Fin (k g)) → ℕ, (∀ g, ∑ i, val ⟨g, i⟩ = σ g) ∧ (∀ l, val l % Q = c % Q) ∧
      (∀ g i, σ g ≤ 2 * k g * val ⟨g, i⟩ ∧ k g * val ⟨g, i⟩ ≤ 2 * σ g) ∧
      ∀ t ∈ T, ∑ l, lam t l * (val l : ℤ) ∉ V t := by
  classical
  have hk' : ∀ g, k g - 1 + 1 = k g := fun g => Nat.sub_add_cancel (hk g)
  set base : Fin m → ℕ := fun g => σ g / k g + (c % Q + Q - (σ g / k g) % Q) % Q with hbase
  have hbase_mod : ∀ g, base g % Q = c % Q := by
    intro g
    have h1 : (σ g / k g) % Q ≤ c % Q + Q := le_trans (Nat.mod_lt _ hQ).le (Nat.le_add_left _ _)
    have : base g ≡ c % Q + Q [MOD Q] := by
      have h2 : base g ≡ (σ g / k g) % Q + (c % Q + Q - (σ g / k g) % Q) [MOD Q] :=
        Nat.ModEq.add (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _)
      rwa [Nat.add_sub_cancel' h1] at h2
    rw [this, Nat.add_mod_right, Nat.mod_mod]
  have hbase_lt : ∀ g, base g < σ g / k g + Q := fun g =>
    Nat.add_lt_add_left (Nat.mod_lt _ hQ) _
  -- the free variables
  set D := Fintype.card (Σ g, Fin (k g - 1)) with hD
  set e : (Σ g, Fin (k g - 1)) ≃ Fin D := Fintype.equivFin _ with he
  set x : (Fin D → ℕ) → (g : Fin m) → Fin (k g - 1) → ℕ :=
    fun f g j => base g + Q * f (e ⟨g, j⟩) with hx
  set val : (Fin D → ℕ) → (Σ g, Fin (k g)) → ℕ := fun f l =>
    (Fin.snoc (x f l.1) (σ l.1 - ∑ j, x f l.1 j) : Fin (k l.1 - 1 + 1) → ℕ)
      (Fin.cast (hk' l.1).symm l.2) with hval
  -- sizes
  have hsize : ∀ g, ∀ f : Fin D → ℕ, (∀ i, f i < M) → ∀ j : Fin (k g - 1),
      σ g / k g ≤ x f g j ∧ x f g j < σ g / k g + Q * (M + 1) := by
    intro g f hf j
    refine ⟨le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), ?_⟩
    have h1 := hbase_lt g
    have h2 : Q * f (e ⟨g, j⟩) ≤ Q * M := Nat.mul_le_mul_left _ (hf _).le
    simp only [hx]
    rw [Nat.mul_add, mul_one]
    omega
  have hslack : ∀ g, 4 * k g * (Q * (M + 2)) * k g ≤ σ g := by
    intro g
    refine le_trans ?_ (hbig g)
    have h1 := Nat.mul_le_mul (hkK g) (hkK g)
    have : 4 * k g * (Q * (M + 2)) * k g = 4 * (k g * k g) * (Q * (M + 2)) := by ring
    rw [this, sq, show 8 * (K * K) * Q * (M + 2) = 8 * (K * K) * (Q * (M + 2)) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsum_le : ∀ g, ∀ f : Fin D → ℕ, (∀ i, f i < M) →
      (k g - 1) * (σ g / k g) ≤ ∑ j, x f g j ∧
      ∑ j, x f g j ≤ (k g - 1) * (σ g / k g + Q * (M + 1)) := by
    intro g f hf
    constructor
    · refine le_trans (by simp) (sum_le_sum (f := fun _ : Fin (k g - 1) => σ g / k g)
        fun j _ => (hsize g f hf j).1)
    · refine le_trans (sum_le_sum (g := fun _ : Fin (k g - 1) => σ g / k g + Q * (M + 1))
        fun j _ => (hsize g f hf j).2.le) (by simp)
  have hlast : ∀ g, ∀ f : Fin D → ℕ, (∀ i, f i < M) →
      ∑ j, x f g j ≤ σ g ∧ σ g ≤ 2 * k g * (σ g - ∑ j, x f g j) ∧
        k g * (σ g - ∑ j, x f g j) ≤ 2 * σ g := by
    intro g f hf
    obtain ⟨h1, h2⟩ := hsum_le g f hf
    set a := σ g / k g with ha
    set E := Q * (M + 1) with hE
    have hdiv : k g * a ≤ σ g := Nat.mul_div_le _ _
    have hdiv2 : σ g < k g * a + k g := by
      have := Nat.lt_mul_div_succ (σ g) (hk g)
      rwa [← ha, Nat.mul_add, mul_one] at this
    have hE1 : E + 1 ≤ Q * (M + 2) := by
      rw [hE, Nat.mul_add Q M 2, Nat.mul_add Q M 1]; omega
    have hbig' : 4 * k g * (E + 1) * k g ≤ σ g :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hE1)) (hslack g)
    generalize hS : ∑ j, x f g j = S at h1 h2 ⊢
    obtain ⟨n, hn⟩ : ∃ n, k g = n + 1 := ⟨k g - 1, (hk' g).symm⟩
    have hn' : k g - 1 = n := by omega
    rw [hn'] at h1 h2
    rw [hn] at hdiv hdiv2 hbig' ⊢
    have hnE : 4 * (n + 1) * (n + 1) * E + 4 * (n + 1) ≤ σ g := by
      refine le_trans ?_ hbig'
      have : 4 * (n + 1) * (E + 1) * (n + 1) =
          4 * (n + 1) * (n + 1) * E + 4 * (n + 1) * (n + 1) := by ring
      rw [this]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) _
    have hnE' : n * E * (4 * (n + 1)) ≤ σ g := by
      refine le_trans ?_ (le_trans (Nat.le_add_right _ _) hnE)
      have : n * E * (4 * (n + 1)) = 4 * (n + 1) * n * E := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ n))
    rw [Nat.mul_add] at h2
    have hSle : S ≤ σ g := by
      have h3 : n * a + n * E ≤ σ g := by
        have h4 : (n + 1) * a = n * a + a := by ring
        have h5 : n * E ≤ a := by
          have h6 : n * E * (n + 1) < a * (n + 1) + (n + 1) - n * E * (n + 1) := by
            have : n * E * (4 * (n + 1)) = 4 * (n * E * (n + 1)) := by ring
            have h7 : a * (n + 1) = (n + 1) * a := mul_comm _ _
            have h8 : 4 * (n + 1) ≤ σ g := le_trans (Nat.le_add_left _ _) hnE
            omega
          have h9 : n * E * (n + 1) < (a + 1) * (n + 1) := by
            rw [Nat.add_mul, one_mul]; omega
          exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h9)
        omega
      omega
    refine ⟨hSle, ?_, ?_⟩
    · -- the last entry is at least half the average
      have h3 : σ g + 2 * (n + 1) * S ≤ 2 * (n + 1) * σ g := by
        have h4 := Nat.mul_le_mul_left (2 * (n + 1)) h2
        have h5 : 2 * (n + 1) * (n * a) = 2 * n * ((n + 1) * a) := by ring
        have h6 : 2 * n * ((n + 1) * a) ≤ 2 * n * σ g := Nat.mul_le_mul_left _ hdiv
        have h7 : 2 * (n + 1) * (n * E) * 2 ≤ σ g := by
          have : 2 * (n + 1) * (n * E) * 2 = n * E * (4 * (n + 1)) := by ring
          omega
        have h8 : 2 * (n + 1) * σ g = 2 * n * σ g + σ g + σ g := by ring
        nlinarith only [h4, h6, h7, h8]
      rw [Nat.mul_sub]; exact Nat.le_sub_of_add_le h3
    · have h3 : n * a ≤ S := h1
      have h4 : (n + 1) * (σ g - S) ≤ (n + 1) * (σ g - n * a) :=
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h3 _)
      refine h4.trans ?_
      have h5 : σ g - n * a ≤ a + n := by
        have : (n + 1) * a = n * a + a := by ring
        omega
      refine (Nat.mul_le_mul_left _ h5).trans ?_
      have h6 : (n + 1) * (a + n) = (n + 1) * a + (n + 1) * n := by ring
      have h7 : (n + 1) * n ≤ σ g := by
        have h8 : (n + 1) * n ≤ 4 * (n + 1) * (n + 1) * E := by
          have h9 : 0 < E := Nat.mul_pos hQ (Nat.succ_pos M)
          have h10 : (n + 1) * n ≤ 4 * (n + 1) * (n + 1) := by
            rw [show 4 * (n + 1) * (n + 1) = (n + 1) * (4 * (n + 1)) by ring]
            exact Nat.mul_le_mul_left _ (by omega)
          exact h10.trans (Nat.le_mul_of_pos_right _ h9)
        omega
      omega
  -- the tests as linear forms in the free variables
  set coef : τ → Fin D → ℤ := fun t i =>
    (Q : ℤ) * (lam t ⟨(e.symm i).1, Fin.cast (hk' _) (e.symm i).2.castSucc⟩ -
      lam t ⟨(e.symm i).1, Fin.cast (hk' _) (Fin.last _)⟩) with hcoef
  set cons : τ → ℤ := fun t => ∑ l, lam t l * (val 0 l : ℤ) with hcons
  have hcoef0 : ∀ t ∈ T, ∃ i, coef t i ≠ 0 := by
    intro t ht
    obtain ⟨g, i, j, hij⟩ := hlam t ht
    by_contra h
    push Not at h
    have key : ∀ i : Fin (k g), lam t ⟨g, i⟩ = lam t ⟨g, Fin.cast (hk' g) (Fin.last _)⟩ := by
      intro i
      obtain ⟨i', rfl⟩ : ∃ i', i = Fin.cast (hk' g) i' := ⟨Fin.cast (hk' g).symm i, by simp⟩
      induction i' using Fin.lastCases with
      | last => rfl
      | cast j =>
        have h1 := h (e ⟨g, j⟩)
        simp only [hcoef] at h1
        rw [Equiv.symm_apply_apply] at h1
        have h2 := (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hQ.ne')
        exact sub_eq_zero.1 h2
    exact hij ((key i).trans (key j).symm)
  obtain ⟨f, hf, hfT⟩ := exists_box T coef cons V hcoef0 hM
  have h0M : ∀ _i : Fin D, (0 : ℕ) < M := fun _ => lt_of_le_of_lt (Nat.zero_le _) hM
  have hval_cast : ∀ f : Fin D → ℕ, ∀ g (i : Fin (k g - 1 + 1)),
      val f ⟨g, Fin.cast (hk' g) i⟩ =
        (Fin.snoc (x f g) (σ g - ∑ j, x f g j) : Fin (k g - 1 + 1) → ℕ) i := by
    intro f g i
    simp [hval]
  have hsum_val : ∀ f : Fin D → ℕ, ∀ g (G : Fin (k g) → ℤ),
      ∑ i, G i = ∑ i : Fin (k g - 1 + 1), G (Fin.cast (hk' g) i) := by
    intro _ g G
    exact (Fintype.sum_equiv (finCongr (hk' g)) _ _ fun _ => rfl).symm
  have hgsum : ∀ g, ∑ i, val f ⟨g, i⟩ = σ g := by
    intro g
    rw [show ∑ i, val f ⟨g, i⟩ = ∑ i : Fin (k g - 1 + 1), val f ⟨g, Fin.cast (hk' g) i⟩ from
      (Fintype.sum_equiv (finCongr (hk' g)) _ _ fun _ => rfl).symm]
    simp only [hval_cast, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have := (hlast g f hf).1
    omega
  have hentry : ∀ g (i : Fin (k g - 1 + 1)),
      val f ⟨g, Fin.cast (hk' g) i⟩ % Q = c % Q ∧
      σ g ≤ 2 * k g * val f ⟨g, Fin.cast (hk' g) i⟩ ∧
      k g * val f ⟨g, Fin.cast (hk' g) i⟩ ≤ 2 * σ g := by
    intro g i
    rw [hval_cast]
    have hxmod : ∀ j, x f g j % Q = c % Q := by
      intro j
      simp only [hx]
      rw [Nat.add_mul_mod_self_left, hbase_mod]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      obtain ⟨h1, h2, h3⟩ := hlast g f hf
      refine ⟨?_, h2, h3⟩
      have h4 : ∑ j, x f g j ≡ (k g - 1) * c [MOD Q] := by
        have h5 : ∑ j, x f g j ≡ ∑ _j : Fin (k g - 1), c [MOD Q] :=
          (Finset.sum_nat_mod _ _ _).trans
            ((congrArg (· % Q) (sum_congr rfl fun j _ => hxmod j)).trans
              (Finset.sum_nat_mod _ _ _).symm)
        simpa using h5
      have h6 : (σ g - ∑ j, x f g j) + ∑ j, x f g j ≡ c + (k g - 1) * c [MOD Q] := by
        rw [Nat.sub_add_cancel h1]
        have h7 : c + (k g - 1) * c = k g * c := by
          conv_rhs => rw [← hk' g]
          ring
        rw [h7]; exact hσ g
      exact Nat.ModEq.add_right_cancel h4 h6
    | cast j =>
      rw [Fin.snoc_castSucc]
      refine ⟨hxmod j, ?_⟩
      obtain ⟨h1, h2⟩ := hsize g f hf j
      have hdiv : k g * (σ g / k g) ≤ σ g := Nat.mul_div_le _ _
      have hdiv2 : σ g < k g * (σ g / k g) + k g := by
        have := Nat.lt_mul_div_succ (σ g) (hk g)
        rwa [Nat.mul_add, mul_one] at this
      have hsl := hslack g
      have hk1 := hk g
      have h4k : 4 * (Q * (M + 2)) * k g ≤ σ g := by
        refine le_trans (Nat.mul_le_mul_right _ ?_) hsl
        exact Nat.mul_le_mul_right _ (by omega)
      have h2k : 2 * k g ≤ σ g := by
        refine le_trans (Nat.mul_le_mul_right _ ?_) h4k
        have : 1 ≤ Q * (M + 2) := Nat.mul_pos hQ (by omega)
        omega
      constructor
      · have h3 := Nat.mul_le_mul_left (2 * k g) h1
        have h4 : 2 * k g * (σ g / k g) = 2 * (k g * (σ g / k g)) := by ring
        omega
      · have h3 := Nat.mul_le_mul_left (k g) h2.le
        have h4 : k g * (Q * (M + 1)) ≤ σ g := by
          refine le_trans ?_ h4k
          rw [mul_comm]
          exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left Q (Nat.le_succ (M + 1))).trans
            (Nat.le_mul_of_pos_left _ (by norm_num)))
        rw [Nat.mul_add] at h3
        show k g * (base g + Q * f (e ⟨g, j⟩)) ≤ 2 * σ g
        rw [Nat.mul_add]
        linarith only [h3, h4, hdiv]
  refine ⟨val f, hgsum, fun l => ?_, fun g i => ?_, fun t ht h => hfT t ht ?_⟩
  · obtain ⟨g, i⟩ := l
    have := (hentry g (Fin.cast (hk' g).symm i)).1
    simpa using this
  · have := (hentry g (Fin.cast (hk' g).symm i)).2
    simpa using this
  · -- the value of the form is the affine function of `f`
    have key : ∀ f' : Fin D → ℕ, (∀ i, f' i < M) → ∑ l, lam t l * (val f' l : ℤ) =
        (∑ g, lam t ⟨g, Fin.cast (hk' g) (Fin.last _)⟩ * (σ g : ℤ)) +
          ∑ g, ∑ j : Fin (k g - 1), (lam t ⟨g, Fin.cast (hk' g) j.castSucc⟩ -
            lam t ⟨g, Fin.cast (hk' g) (Fin.last _)⟩) * (x f' g j : ℤ) := by
      intro f' hf'
      rw [Fintype.sum_sigma, ← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [show ∑ i, lam t ⟨g, i⟩ * (val f' ⟨g, i⟩ : ℤ) =
          ∑ i : Fin (k g - 1 + 1), lam t ⟨g, Fin.cast (hk' g) i⟩ *
            (val f' ⟨g, Fin.cast (hk' g) i⟩ : ℤ) from
        (Fintype.sum_equiv (finCongr (hk' g)) _ _ fun _ => rfl).symm]
      simp only [hval_cast, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      rw [Nat.cast_sub (hlast g f' hf').1, Nat.cast_sum]
      simp only [sub_mul, sum_sub_distrib, mul_sub, mul_sum]
      ring
    have h1 : ∑ l, lam t l * (val f l : ℤ) = cons t + ∑ i, coef t i * (f i : ℤ) := by
      rw [hcons]
      dsimp only
      rw [key f hf, key 0 h0M, add_assoc]
      congr 1
      have h2 : ∑ i, coef t i * (f i : ℤ) = ∑ p : (Σ g, Fin (k g - 1)), coef t (e p) * (f (e p) : ℤ) :=
        (Equiv.sum_comp e fun i => coef t i * (f i : ℤ)).symm
      rw [h2, Fintype.sum_sigma, ← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have hc : coef t (e ⟨g, j⟩) = (Q : ℤ) * (lam t ⟨g, Fin.cast (hk' g) j.castSucc⟩ -
          lam t ⟨g, Fin.cast (hk' g) (Fin.last _)⟩) :=
        congrArg (fun p : Σ g, Fin (k g - 1) => (Q : ℤ) *
          (lam t ⟨p.1, Fin.cast (hk' _) p.2.castSucc⟩ -
            lam t ⟨p.1, Fin.cast (hk' _) (Fin.last _)⟩)) (e.symm_apply_apply ⟨g, j⟩)
      rw [hc]
      simp only [hx, Pi.zero_apply]
      push_cast
      ring
    rwa [h1] at h

end ErdosNathansonSimultaneousOrders
