import Mathlib.Order.Preorder.Chain
import Mathlib.Order.UpperLower.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The chain product `Λ` of a family of positive integers over a partial order

For a family `κ` of positive integers indexed by a finite partially ordered set `I`, `chainProduct κ`
is `∏ p ^ m_p`, where `m_p` is the largest sum of the exponents `v_p (κ i)` along a chain of `I`.
-/

open Finset

noncomputable section

namespace ParkerVectorsWreath

variable {I : Type*} [Fintype I] [PartialOrder I]

open scoped Classical in
/-- The maximum of `∑ i ∈ C, a i` over all chains `C ⊆ J`; the empty set is a chain. -/
def chainMax (a : I → ℕ) (J : Finset I) : ℕ :=
  (J.powerset.filter fun C : Finset I => IsChain (· ≤ ·) (C : Set I)).sup fun C => ∑ i ∈ C, a i

/-- `Λ(κ) = ∏ p ^ m_p`, where `m_p` is the maximum of `∑ i ∈ C, v_p (κ i)` over all chains `C` of `I`.
Only primes that divide some `κ i` are listed, since `m_p = 0` for all others. -/
def chainProduct (κ : I → ℕ) : ℕ :=
  ∏ p ∈ (∏ i, κ i).primeFactors, p ^ chainMax (fun i => (κ i).factorization p) univ

omit [Fintype I] in
theorem le_chainMax (a : I → ℕ) {J C : Finset I} (hC : C ⊆ J)
    (hc : IsChain (· ≤ ·) (C : Set I)) : ∑ i ∈ C, a i ≤ chainMax a J := by
  classical
  exact le_sup (f := fun C : Finset I => ∑ i ∈ C, a i) (by simp [hC, hc])

omit [Fintype I] in
theorem chainMax_le_iff (a : I → ℕ) (J : Finset I) (n : ℕ) :
    chainMax a J ≤ n ↔ ∀ C ⊆ J, IsChain (· ≤ ·) (C : Set I) → ∑ i ∈ C, a i ≤ n := by
  classical
  simp [chainMax]

/-- The recursion behind formula (2) of the proof. If `b i = a i + max_{j > i} b j` for all `i`, then on
every up-set the maximum of `b` is the largest sum of `a` along a chain. -/
theorem sup_eq_chainMax [DecidableLT I] (a b : I → ℕ)
    (hb : ∀ i, b i = a i + (univ.filter (i < ·)).sup b) (J : Finset I)
    (hJ : IsUpperSet (J : Set I)) : J.sup b = chainMax a J := by
  classical
  have h1 : ∀ i, ∃ C : Finset I, IsChain (· ≤ ·) (C : Set I) ∧ (∀ j ∈ C, i ≤ j) ∧
      ∑ j ∈ C, a j = b i := by
    intro i
    induction i using WellFoundedGT.induction with
    | _ i ih =>
      rcases (univ.filter (i < ·)).eq_empty_or_nonempty with he | hne
      · exact ⟨{i}, by simp, by simp, by rw [hb i, he]; simp⟩
      · obtain ⟨j, hj, hj'⟩ := exists_mem_eq_sup _ hne b
        have hij : i < j := by simpa using hj
        obtain ⟨C, hC, hCj, hs⟩ := ih j hij
        have hi : i ∉ C := fun h => absurd (hCj i h) (not_le_of_gt hij)
        refine ⟨insert i C, ?_, ?_, ?_⟩
        · rw [coe_insert]
          exact hC.insert fun x hx _ => Or.inl (hij.le.trans (hCj x hx))
        · intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · exact le_rfl
          · exact hij.le.trans (hCj x hx)
        · rw [sum_insert hi, hs, hb i, hj']
  have h2 : ∀ n, ∀ C : Finset I, C.card = n → IsChain (· ≤ ·) (C : Set I) → C.Nonempty →
      ∃ i ∈ C, ∑ j ∈ C, a j ≤ b i ∧ ∀ j ∈ C, i ≤ j := by
    intro n
    induction n with
    | zero => intro C hC _ hne; simp_all
    | succ n ih =>
      intro C hn hC hne
      obtain ⟨i, hi, hmin⟩ := C.exists_minimal hne
      have hleast : ∀ j ∈ C, i ≤ j := fun j hj =>
        (hC.total hi hj).elim id fun h => hmin hj h
      refine ⟨i, hi, ?_, hleast⟩
      rw [← add_sum_erase _ _ hi, hb i]
      refine Nat.add_le_add_left ?_ _
      rcases (C.erase i).eq_empty_or_nonempty with he | hne'
      · simp [he]
      · obtain ⟨j, hj, hs, -⟩ := ih (C.erase i) (by rw [card_erase_of_mem hi, hn]; rfl)
          (hC.mono (by simp)) hne'
        refine hs.trans (le_sup (f := b) ?_)
        rw [mem_erase] at hj
        simpa using lt_of_le_of_ne (hleast j hj.2) hj.1.symm
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    obtain ⟨C, hC, hCi, hs⟩ := h1 i
    rw [← hs]
    exact le_chainMax a (fun j hj => hJ (hCi j hj) hi) hC
  · rw [chainMax_le_iff]
    intro C hCJ hC
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨i, hi, hs, -⟩ := h2 _ C rfl hC hne
      exact hs.trans (le_sup (f := b) (hCJ hi))

omit [Fintype I] in
theorem chainMax_le_sum (a : I → ℕ) (J : Finset I) : chainMax a J ≤ ∑ i ∈ J, a i :=
  (chainMax_le_iff _ _ _).2 fun _ hC _ => sum_le_sum_of_subset hC

omit [PartialOrder I] in
theorem factorization_prod_univ {κ : I → ℕ} (h : ∀ i, 0 < κ i) (p : ℕ) :
    (∏ i, κ i).factorization p = ∑ i, (κ i).factorization p := by
  rw [Nat.factorization_prod fun i _ => (h i).ne', Finsupp.finsetSum_apply]

/-- The exponent of a prime `p` in `Λ(κ)` is `m_p`. (If `p` is not prime, both numbers are `0`.) -/
theorem factorization_chainProduct {κ : I → ℕ} (h : ∀ i, 0 < κ i) (p : ℕ) :
    (chainProduct κ).factorization p = chainMax (fun i => (κ i).factorization p) univ := by
  rw [chainProduct, Nat.factorization_prod fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero, Finsupp.finsetSum_apply]
  have e : ∀ q ∈ (∏ i, κ i).primeFactors,
      (q ^ chainMax (fun i => (κ i).factorization q) univ).factorization p =
        if q = p then chainMax (fun i => (κ i).factorization p) univ else 0 := by
    intro q hq
    rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_apply]
    split_ifs with hqp
    · rw [hqp]
    · rfl
  rw [sum_congr rfl e, sum_ite_eq']
  split_ifs with hm
  · rfl
  · have h0 : (∏ i, κ i).factorization p = 0 :=
      Finsupp.notMem_support_iff.1 (by simpa using hm)
    have := chainMax_le_sum (fun i => (κ i).factorization p) univ
    rw [← factorization_prod_univ h, h0] at this
    omega

theorem chainProduct_pos (κ : I → ℕ) : 0 < chainProduct κ :=
  prod_pos fun _ hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _

/-- A positive integer whose exponents are the numbers `m_p` is `Λ(κ)`. -/
theorem eq_chainProduct {κ : I → ℕ} (h : ∀ i, 0 < κ i) {n : ℕ} (hn : 0 < n)
    (H : ∀ p, p.Prime → n.factorization p = chainMax (fun i => (κ i).factorization p) univ) :
    n = chainProduct κ := by
  refine Nat.eq_of_factorization_eq hn.ne' (chainProduct_pos κ).ne' fun p => ?_
  by_cases hp : p.Prime
  · rw [H p hp, factorization_chainProduct h]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- `Λ(κ)` divides the product of the `κ i`. -/
theorem chainProduct_dvd_prod {κ : I → ℕ} (h : ∀ i, 0 < κ i) : chainProduct κ ∣ ∏ i, κ i := by
  rw [← Nat.factorization_le_iff_dvd (chainProduct_pos κ).ne' (prod_pos fun i _ => h i).ne']
  intro p
  rw [factorization_chainProduct h, factorization_prod_univ h]
  exact chainMax_le_sum _ _

/-- Every `κ i` divides `Λ(κ)`. -/
theorem dvd_chainProduct {κ : I → ℕ} (h : ∀ i, 0 < κ i) (i : I) : κ i ∣ chainProduct κ := by
  rw [← Nat.factorization_le_iff_dvd (h i).ne' (chainProduct_pos κ).ne']
  intro p
  rw [factorization_chainProduct h]
  simpa using le_chainMax (fun i => (κ i).factorization p) (subset_univ {i}) (by simp)

/-- If for every prime `p` the indices `i` with `p ∣ κ i` form a chain, then `Λ(κ) = ∏ κ i`. -/
theorem chainProduct_eq_prod {κ : I → ℕ} (h : ∀ i, 0 < κ i)
    (hc : ∀ p, p.Prime → ∀ i j, p ∣ κ i → p ∣ κ j → i ≤ j ∨ j ≤ i) :
    chainProduct κ = ∏ i, κ i := by
  classical
  refine (eq_chainProduct h (prod_pos fun i _ => h i) fun p hp => ?_).symm
  rw [factorization_prod_univ h]
  refine le_antisymm ?_ (chainMax_le_sum _ _)
  have : ∑ i, (κ i).factorization p = ∑ i ∈ univ.filter (fun i => p ∣ κ i), (κ i).factorization p := by
    refine (sum_filter_of_ne fun i _ hi => ?_).symm
    by_contra hd
    exact hi (Nat.factorization_eq_zero_of_not_dvd hd)
  rw [this]
  refine le_chainMax (fun i => (κ i).factorization p) (subset_univ _) ?_
  intro i hi j hj _
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
  exact hc p hp i j hi hj

/-- If `I` is a chain, `Λ(κ)` is the product of the `κ i`. -/
theorem chainProduct_of_total (hI : ∀ i j : I, i ≤ j ∨ j ≤ i) {κ : I → ℕ} (h : ∀ i, 0 < κ i) :
    chainProduct κ = ∏ i, κ i :=
  chainProduct_eq_prod h fun _ _ i j _ _ => hI i j

/-- If no two elements of `I` are comparable, `Λ(κ)` is the least common multiple of the `κ i`. -/
theorem chainProduct_of_antichain (hI : ∀ i j : I, i ≤ j → i = j) {κ : I → ℕ} (h : ∀ i, 0 < κ i) :
    chainProduct κ = univ.lcm κ := by
  classical
  have hl : univ.lcm κ ≠ 0 := by
    rw [Ne, Finset.lcm_eq_zero_iff]; simpa using fun i => (h i).ne'
  refine (eq_chainProduct h (Nat.pos_of_ne_zero hl) fun p hp => ?_).symm
  apply le_antisymm
  · rw [Finset.factorization_lcm fun i _ => (h i).ne']
    refine Finset.sup_le fun i hi => ?_
    simpa using le_chainMax (fun i => (κ i).factorization p) (subset_univ {i}) (by simp)
  · rw [chainMax_le_iff]
    intro C _ hC
    rcases C.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have : C = {i} := by
        refine eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => ?_⟩
        exact (hC.total hj hi).elim (hI j i) fun hh => (hI i j hh).symm
      rw [this, sum_singleton]
      exact (Nat.factorization_le_iff_dvd (h i).ne' hl).2 (dvd_lcm (mem_univ i)) p

/-- If `a` and `b` are incomparable, `p` is prime, `κ a = κ b = p` and `κ i = 1` otherwise, then
`Λ(κ) < ∏ κ i`. -/
theorem chainProduct_lt_prod [DecidableEq I] {a b : I} (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) {p : ℕ}
    (hp : p.Prime) :
    chainProduct (fun i => if i = a ∨ i = b then p else 1) <
      ∏ i, if i = a ∨ i = b then p else 1 := by
  set κ : I → ℕ := fun i => if i = a ∨ i = b then p else 1 with hκ
  have h : ∀ i, 0 < κ i := by intro i; simp only [hκ]; split_ifs; exacts [hp.pos, one_pos]
  have hne : a ≠ b := fun e => hab e.le
  refine lt_of_le_of_ne (Nat.le_of_dvd (prod_pos fun i _ => h i) (chainProduct_dvd_prod h)) ?_
  intro e
  have e' := congrArg (fun n => n.factorization p) e
  change (chainProduct κ).factorization p = (∏ i, κ i).factorization p at e'
  rw [factorization_chainProduct h, factorization_prod_univ h] at e'
  have hf : ∀ i, (κ i).factorization p = if i ∈ ({a, b} : Finset I) then 1 else 0 := by
    intro i
    simp only [hκ, mem_insert, mem_singleton]
    split_ifs
    · exact hp.factorization_self
    · simp
  have hs : ∑ i, (κ i).factorization p = 2 := by
    simp_rw [hf]
    rw [sum_ite_mem, univ_inter, sum_const, card_pair hne]; rfl
  have hm : chainMax (fun i => (κ i).factorization p) univ ≤ 1 := by
    rw [chainMax_le_iff]
    intro C _ hC
    simp_rw [hf]
    rw [sum_ite_mem, sum_const, smul_eq_mul, mul_one, card_le_one]
    have key : ∀ x ∈ C ∩ {a, b}, ∀ y ∈ C ∩ {a, b}, x = y := by
      intro x hx y hy
      simp only [mem_inter, mem_insert, mem_singleton] at hx hy
      have := hC.total hx.1 hy.1
      rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl <;> tauto
    exact key
  omega

end ParkerVectorsWreath
