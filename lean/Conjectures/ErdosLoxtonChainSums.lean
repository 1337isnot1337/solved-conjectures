import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.Permutation
import Mathlib.Tactic


/-!
# Erdős–Loxton: powers of a primorial among sums of divisibility chains

Let `m` be the product of the first `h` primes and let `R(m)` (`chainSumCount m`) be the number of
integers `1 ≤ n ≤ m` that are sums `a₁ + ⋯ + a_k` of strictly increasing positive integers with
`a₁ ∣ a₂ ∣ ⋯ ∣ a_k ∣ m`.

Main theorem `ErdosLoxtonChainSums.primorial_power_lower_bound`: for every real `0 < δ < 1` there is
`H` such that `m ^ δ ≤ R(m)` for every `h ≥ H`.

Proof outline. For an ordering `u` of the first `h` primes, the products of the proper suffixes of `u`
form a divisibility chain, whose sum is `csum u`. Orderings whose groups (`grp`: the prime `2`
alone, every other prime `p` in the dyadic group `⌊log₂ p⌋`) are weakly increasing have pairwise
different sums (`csum_inj`). Their number is at least `h! / J ^ h` where `J` is the number of
groups (`card_sortedOrders`). Mathlib's Chebyshev bound `Chebyshev.pi_ge'` gives that the first `h` primes are
at most `h ^ θ` for any fixed `θ > 1`, so `J = O(log h)`, and `m ≤ (h ^ θ) ^ h`.

Not covered: the estimate for `log (m / R(m))`, the maximum-length count `R_h(m)`, and the
asymptotic `R(m) ^ (1 / h) ~ h / (e log 2)`.
-/

namespace ErdosLoxtonChainSums

open scoped Nat

noncomputable def firstPrimeProduct (h : ℕ) : ℕ :=
  ∏ i ∈ Finset.range h, Nat.nth Nat.Prime i

def HasChainSum (m n : ℕ) : Prop :=
  ∃ (k : ℕ) (a : Fin (k + 1) → ℕ),
    (∀ i, 0 < a i) ∧ StrictMono a ∧
    (∀ i j : Fin (k + 1), i < j → a i ∣ a j) ∧
    a (Fin.last k) ∣ m ∧ (∑ i, a i) = n

noncomputable def chainSumCount (m : ℕ) : ℕ :=
  Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ m ∧ HasChainSum m n}

/-- Products of the proper suffixes of `u`, from the longest down to the empty product. -/
def chainList : List ℕ → List ℕ
  | [] => []
  | _ :: u => u.prod :: chainList u

def csum (u : List ℕ) : ℕ := (chainList u).sum

theorem csum_cons (p : ℕ) (u : List ℕ) : csum (p :: u) = u.prod + csum u := by
  simp [csum, chainList]

theorem mem_chainList {u : List ℕ} (hu : ∀ x ∈ u, 2 ≤ x) :
    ∀ y ∈ chainList u, y ∣ u.prod ∧ y < u.prod := by
  induction u with
  | nil => simp [chainList]
  | cons q w ih =>
    have hw : ∀ x ∈ w, 2 ≤ x := fun x hx => hu x (List.mem_cons_of_mem _ hx)
    have hq : 2 ≤ q := hu q (List.mem_cons_self ..)
    have hpos : 0 < w.prod := List.prod_pos (fun x hx => by have := hw x hx; omega)
    have hlt : w.prod < (q :: w).prod := by
      rw [List.prod_cons]; nlinarith
    have hdvd : w.prod ∣ (q :: w).prod := by rw [List.prod_cons]; exact dvd_mul_left _ _
    intro y hy
    simp only [chainList, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨hdvd, hlt⟩
    · obtain ⟨h1, h2⟩ := ih hw y hy
      exact ⟨h1.trans hdvd, h2.trans hlt⟩

theorem chainList_pairwise {u : List ℕ} (hu : ∀ x ∈ u, 2 ≤ x) :
    (chainList u).Pairwise (fun x y => y < x ∧ y ∣ x) := by
  induction u with
  | nil => simp [chainList]
  | cons q w ih =>
    have hw : ∀ x ∈ w, 2 ≤ x := fun x hx => hu x (List.mem_cons_of_mem _ hx)
    simp only [chainList, List.pairwise_cons]
    exact ⟨fun y hy => ⟨(mem_chainList hw y hy).2, (mem_chainList hw y hy).1⟩, ih hw⟩

theorem chainList_pos {u : List ℕ} (hu : ∀ x ∈ u, 2 ≤ x) : ∀ y ∈ chainList u, 0 < y := by
  intro y hy
  have hpos : 0 < u.prod := List.prod_pos (fun x hx => by have := hu x hx; omega)
  exact Nat.pos_of_dvd_of_pos (mem_chainList hu y hy).1 hpos

theorem hasChainSum_snoc (l : List ℕ) (z m : ℕ) (hpos : ∀ x ∈ l ++ [z], 0 < x)
    (hpw : (l ++ [z]).Pairwise (fun x y => x < y ∧ x ∣ y)) (hz : z ∣ m) :
    HasChainSum m (l ++ [z]).sum := by
  have hlen : (l ++ [z]).length = l.length + 1 := by simp
  refine ⟨l.length, fun i => (l ++ [z])[i.1]'(by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact hpos _ (List.getElem_mem _)
  · intro i j hij
    exact (List.pairwise_iff_getElem.1 hpw i.1 j.1 (by omega) (by omega) hij).1
  · intro i j hij
    exact (List.pairwise_iff_getElem.1 hpw i.1 j.1 (by omega) (by omega) hij).2
  · simpa using hz
  · have := Fin.sum_univ_getElem (l ++ [z])
    rw [← this]
    exact Finset.sum_equiv (finCongr hlen.symm) (by simp) (by intros; rfl)


/-- Dyadic group of a prime, with the prime `2` in a group of its own. -/
def grp (p : ℕ) : ℕ := if p = 2 then 0 else Nat.log 2 p

theorem grp_pos {x : ℕ} (hx : x.Prime) (h2 : x ≠ 2) : 1 ≤ grp x := by
  have : 3 ≤ x := by have := hx.two_le; omega
  simp only [grp, h2, ite_false]
  exact Nat.log_pos (by norm_num) (by omega)

theorem grp_bounds {x : ℕ} (hx : x.Prime) (h2 : x ≠ 2) :
    2 ^ grp x ≤ x ∧ x < 2 ^ (grp x + 1) := by
  simp only [grp, h2, ite_false]
  exact ⟨Nat.pow_log_le_self 2 hx.ne_zero, Nat.lt_pow_succ_log_self (by norm_num) x⟩

theorem eq_two_of_grp_zero {x : ℕ} (hx : x.Prime) (h : grp x = 0) : x = 2 := by
  by_contra h2
  have := grp_pos hx h2
  omega

theorem csum_tail (b : ℕ) : ∀ w : List ℕ, (∀ x ∈ w, b + 1 ≤ x) → b * csum w < w.prod := by
  intro w
  induction w with
  | nil => intro _; simp [csum, chainList]
  | cons q w ih =>
    intro hw
    have hq : b + 1 ≤ q := hw q (List.mem_cons_self ..)
    have := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    rw [csum_cons, List.prod_cons]
    have h2 : (b + 1) * w.prod ≤ q * w.prod := Nat.mul_le_mul_right _ hq
    nlinarith

theorem csum_lt_of_lt {p r : ℕ} {u' v' : List ℕ} (hperm : (p :: u').Perm (r :: v'))
    (hu : ∀ x ∈ p :: u', x.Prime) (hv : ∀ x ∈ r :: v', x.Prime)
    (hsv : (r :: v').Pairwise (fun x y => grp x ≤ grp y)) (hpr : p < r) :
    csum (r :: v') < csum (p :: u') := by
  have hpv : p ∈ v' := by
    have : p ∈ r :: v' := hperm.subset (List.mem_cons_self ..)
    rcases List.mem_cons.1 this with h | h
    · omega
    · exact h
  have hprime_p : p.Prime := hu p (List.mem_cons_self ..)
  have hprime_r : r.Prime := hv r (List.mem_cons_self ..)
  have hgr : grp r ≤ grp p := (List.pairwise_cons.1 hsv).1 p hpv
  have hp2 : p ≠ 2 := by
    intro h
    have : grp p = 0 := by simp [grp, h]
    have := eq_two_of_grp_zero hprime_r (by omega)
    omega
  have hr2 : r ≠ 2 := by have := hprime_p.two_le; omega
  have hr_ge : p + 2 ≤ r := by
    rcases hprime_p.eq_two_or_odd' with h | ⟨s, hs⟩
    · exact absurd h hp2
    rcases hprime_r.eq_two_or_odd' with h | ⟨t, ht⟩
    · exact absurd h hr2
    omega
  obtain ⟨hr_lo, hr_hi⟩ := grp_bounds hprime_r hr2
  have hj : 1 ≤ grp r := grp_pos hprime_r hr2
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ grp r = b + 1 := ⟨2 ^ grp r - 1, by have := Nat.one_le_two_pow (n := grp r); omega⟩
  have hb1 : 1 ≤ b := by
    have : 2 ^ 1 ≤ 2 ^ grp r := Nat.pow_le_pow_right (by norm_num) hj
    omega
  have hr_hi' : r < 2 * (b + 1) := by rw [← hb]; rw [pow_succ] at hr_hi; omega
  have hall : ∀ x ∈ v', b + 1 ≤ x := by
    intro x hx
    have hxp : x.Prime := hv x (List.mem_cons_of_mem _ hx)
    have hgx : grp r ≤ grp x := (List.pairwise_cons.1 hsv).1 x hx
    have hx2 : x ≠ 2 := by
      intro h
      have : grp x = 0 := by simp [grp, h]
      omega
    rw [← hb]
    exact (Nat.pow_le_pow_right (by norm_num) hgx).trans (grp_bounds hxp hx2).1
  have htail := csum_tail b v' hall
  have hprod : p * u'.prod = r * v'.prod := by
    have := hperm.prod_eq
    simpa [List.prod_cons] using this
  have hYpos : 0 < v'.prod := List.prod_pos (fun x hx => (hv x (List.mem_cons_of_mem _ hx)).pos)
  have hap : (b + 1) * p ≤ b * r := by nlinarith
  have hkey : (b + 1) * v'.prod ≤ b * u'.prod := by
    have h1 : p * ((b + 1) * v'.prod) ≤ p * (b * u'.prod) := by
      calc p * ((b + 1) * v'.prod) = ((b + 1) * p) * v'.prod := by ring
        _ ≤ (b * r) * v'.prod := Nat.mul_le_mul_right _ hap
        _ = b * (r * v'.prod) := by ring
        _ = p * (b * u'.prod) := by rw [← hprod]; ring
    exact Nat.le_of_mul_le_mul_left h1 hprime_p.pos
  rw [csum_cons, csum_cons]
  have : b * (v'.prod + csum v') < b * u'.prod := by nlinarith
  have := Nat.lt_of_mul_lt_mul_left this
  omega

theorem csum_inj : ∀ (u v : List ℕ), u.Perm v → (∀ x ∈ u, x.Prime) →
    u.Pairwise (fun x y => grp x ≤ grp y) → v.Pairwise (fun x y => grp x ≤ grp y) →
    csum u = csum v → u = v := by
  intro u
  induction u with
  | nil =>
    intro v hperm _ _ _ _
    exact (List.perm_nil.1 hperm.symm).symm
  | cons p u' ih =>
    intro v hperm hu hsu hsv hs
    cases v with
    | nil => exact absurd hperm.length_eq (by simp)
    | cons r v' =>
      have hv : ∀ x ∈ r :: v', x.Prime := fun x hx => hu x (hperm.symm.subset hx)
      by_cases hpr : p = r
      · subst hpr
        have hp' := hperm.cons_inv
        have hprod := hp'.prod_eq
        rw [csum_cons, csum_cons, hprod] at hs
        have hs' : csum u' = csum v' := by omega
        have := ih v' hp' (fun x hx => hu x (List.mem_cons_of_mem _ hx))
          (List.pairwise_cons.1 hsu).2 (List.pairwise_cons.1 hsv).2 hs'
        rw [this]
      · exfalso
        rcases lt_or_gt_of_ne hpr with h | h
        · have := csum_lt_of_lt hperm hu hv hsv h
          omega
        · have := csum_lt_of_lt hperm.symm hv hu hsu h
          omega


open scoped Classical in
/-- The orders of `P` whose groups are weakly increasing. -/
noncomputable def sortedOrders (P : List ℕ) : Finset (List ℕ) :=
  P.permutations.toFinset.filter (fun u => u.Pairwise (fun x y => grp x ≤ grp y))

theorem mem_sortedOrders {P u : List ℕ} :
    u ∈ sortedOrders P ↔ u.Perm P ∧ u.Pairwise (fun x y => grp x ≤ grp y) := by
  classical
  simp [sortedOrders, List.mem_permutations]

theorem choose_mul_pow_le (a b J : ℕ) : (a + b).choose b * J ^ b ≤ (J + 1) ^ (a + b) := by
  have h := add_pow J 1 (a + b)
  rw [h]
  have := Finset.single_le_sum (f := fun m => J ^ m * 1 ^ (a + b - m) * ((a + b).choose m : ℕ))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show b < a + b + 1 by omega))
  simpa [mul_comm] using this

theorem card_sortedOrders (J : ℕ) : ∀ (j0 : ℕ) (P : List ℕ), P.Nodup →
    (∀ x ∈ P, j0 ≤ grp x ∧ grp x < j0 + J) →
    P.length ! ≤ J ^ P.length * (sortedOrders P).card := by
  induction J with
  | zero =>
    intro j0 P _ hP
    have : P = [] := by
      cases P with
      | nil => rfl
      | cons x t => have := hP x (List.mem_cons_self ..); omega
    subst this
    have h0 : sortedOrders [] = {[]} := by
      ext u; simp [mem_sortedOrders, List.perm_nil]; rintro rfl; simp
    rw [h0]; simp
  | succ J ih =>
    intro j0 P hnd hP
    classical
    set P0 := P.filter (fun x => decide (grp x = j0)) with hP0
    set P1 := P.filter (fun x => !decide (grp x = j0)) with hP1
    have hperm : (P0 ++ P1).Perm P := List.filter_append_perm _ _
    have hnd0 : P0.Nodup := hnd.filter _
    have hnd1 : P1.Nodup := hnd.filter _
    have hm0 : ∀ x ∈ P0, grp x = j0 := by
      intro x hx; simpa [hP0] using (List.mem_filter.1 hx).2
    have hm1 : ∀ x ∈ P1, j0 + 1 ≤ grp x ∧ grp x < (j0 + 1) + J := by
      intro x hx
      obtain ⟨hxP, hxd⟩ := List.mem_filter.1 hx
      have hne : grp x ≠ j0 := by simpa using hxd
      have := hP x hxP
      omega
    have ih1 := ih (j0 + 1) P1 hnd1 hm1
    have hlen : P0.length + P1.length = P.length := by simpa using hperm.length_eq
    have hcard : P0.length ! * (sortedOrders P1).card ≤ (sortedOrders P).card := by
      have hc : (P0.permutations.toFinset ×ˢ sortedOrders P1).card = P0.length ! * (sortedOrders P1).card := by
        rw [Finset.card_product, List.toFinset_card_of_nodup (List.nodup_permutations _ hnd0),
          List.length_permutations]
      rw [← hc]
      refine Finset.card_le_card_of_injOn (fun q => q.1 ++ q.2) ?_ ?_
      · intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
        have hL : q.1.Perm P0 := List.mem_permutations.1 (List.mem_toFinset.1 hq1)
        obtain ⟨hw, hws⟩ := mem_sortedOrders.1 hq2
        show q.1 ++ q.2 ∈ sortedOrders P
        rw [mem_sortedOrders]
        refine ⟨(hL.append hw).trans hperm, ?_⟩
        refine List.pairwise_append.2 ⟨?_, hws, ?_⟩
        · exact List.pairwise_of_forall_mem_list (fun a ha b hb => by
            rw [hm0 a (hL.subset ha), hm0 b (hL.subset hb)])
        · intro a ha b hb
          have h1 := hm0 a (hL.subset ha)
          have h2 := (hm1 b (hw.subset hb)).1
          omega
      · intro q hq q' hq' heq
        obtain ⟨hq1, _⟩ := Finset.mem_product.1 hq
        obtain ⟨hq1', _⟩ := Finset.mem_product.1 hq'
        have hL : q.1.Perm P0 := List.mem_permutations.1 (List.mem_toFinset.1 hq1)
        have hL' : q'.1.Perm P0 := List.mem_permutations.1 (List.mem_toFinset.1 hq1')
        have := List.append_inj heq (hL.length_eq.trans hL'.length_eq.symm)
        exact Prod.ext this.1 this.2
    have hfac := Nat.add_choose_mul_factorial_mul_factorial P0.length P1.length
    have hchoose := choose_mul_pow_le P0.length P1.length J
    rw [← hlen]
    calc (P0.length + P1.length) !
        = (P0.length + P1.length).choose P1.length * P0.length ! * P1.length ! := hfac.symm
      _ ≤ (P0.length + P1.length).choose P1.length * P0.length ! *
            (J ^ P1.length * (sortedOrders P1).card) := Nat.mul_le_mul_left _ ih1
      _ = ((P0.length + P1.length).choose P1.length * J ^ P1.length) *
            (P0.length ! * (sortedOrders P1).card) := by ring
      _ ≤ (J + 1) ^ (P0.length + P1.length) * (sortedOrders P).card :=
          Nat.mul_le_mul hchoose hcard


/-- The first `h` primes, in increasing order. -/
noncomputable def primeList (h : ℕ) : List ℕ := (List.range h).map (Nat.nth Nat.Prime)

theorem primeList_prod (h : ℕ) : (primeList h).prod = firstPrimeProduct h := by
  induction h with
  | zero => simp [primeList, firstPrimeProduct]
  | succ k ih =>
    simp only [primeList, List.range_succ, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [ih]; unfold firstPrimeProduct; rw [Finset.prod_range_succ]

theorem primeList_nodup (h : ℕ) : (primeList h).Nodup :=
  (List.nodup_range).map (Nat.nth_injective Nat.infinite_setOfPred_prime)

theorem primeList_prime {h : ℕ} {x : ℕ} (hx : x ∈ primeList h) : x.Prime := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact Nat.prime_nth_prime i

theorem primeList_length (h : ℕ) : (primeList h).length = h := by simp [primeList]

theorem hasChainSum_csum {m : ℕ} {u : List ℕ} (hne : u ≠ []) (hu : ∀ x ∈ u, x.Prime)
    (hprod : u.prod = m) : HasChainSum m (csum u) := by
  obtain ⟨p, w, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hu2 : ∀ x ∈ p :: w, 2 ≤ x := fun x hx => (hu x hx).two_le
  have hw2 : ∀ x ∈ w, 2 ≤ x := fun x hx => hu2 x (List.mem_cons_of_mem _ hx)
  have hwpos : 0 < w.prod := List.prod_pos (fun x hx => by have := hw2 x hx; omega)
  have hc := chainList_pairwise hu2
  have hrev : (chainList (p :: w)).reverse = (chainList w).reverse ++ [w.prod] := by
    simp [chainList]
  have hsum : csum (p :: w) = ((chainList w).reverse ++ [w.prod]).sum := by
    rw [← hrev, List.sum_reverse]; rfl
  rw [hsum]
  refine hasChainSum_snoc _ _ _ ?_ ?_ ?_
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact chainList_pos hw2 x (List.mem_reverse.1 hx)
    · simp at hx; omega
  · rw [← hrev]; exact List.pairwise_reverse.2 hc
  · rw [← hprod, List.prod_cons]; exact dvd_mul_left _ _

theorem card_sortedOrders_le (h : ℕ) (hh : 1 ≤ h) :
    (sortedOrders (primeList h)).card ≤ chainSumCount (firstPrimeProduct h) := by
  set m := firstPrimeProduct h with hm
  set S : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ m ∧ HasChainSum m n} with hS
  have hfin : S.Finite := (Set.finite_Iic m).subset (fun n hn => hn.2.1)
  have hmem : ∀ u ∈ sortedOrders (primeList h), csum u ∈ S := by
    intro u hu
    obtain ⟨hperm, _⟩ := mem_sortedOrders.1 hu
    have hprime : ∀ x ∈ u, x.Prime := fun x hx => primeList_prime (hperm.subset hx)
    have hprod : u.prod = m := by rw [hperm.prod_eq, primeList_prod]
    have hne : u ≠ [] := by
      intro e; subst e
      have := hperm.length_eq; simp [primeList_length] at this; omega
    refine ⟨?_, ?_, hasChainSum_csum hne hprime hprod⟩
    · obtain ⟨p, w, rfl⟩ := List.exists_cons_of_ne_nil hne
      rw [csum_cons]
      have : 0 < w.prod := List.prod_pos (fun x hx => (hprime x (List.mem_cons_of_mem _ hx)).pos)
      omega
    · have := csum_tail 1 u (fun x hx => (hprime x hx).two_le)
      omega
  have hinj : Set.InjOn csum (sortedOrders (primeList h) : Set (List ℕ)) := by
    intro u hu v hv huv
    obtain ⟨hpu, hsu⟩ := mem_sortedOrders.1 hu
    obtain ⟨hpv, hsv⟩ := mem_sortedOrders.1 hv
    exact csum_inj u v (hpu.trans hpv.symm) (fun x hx => primeList_prime (hpu.subset hx)) hsu hsv huv
  have himg : ((sortedOrders (primeList h)).image csum : Set ℕ) ⊆ S := by
    intro n hn
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn)
    exact hmem u hu
  calc (sortedOrders (primeList h)).card
      = ((sortedOrders (primeList h)).image csum).card := (Finset.card_image_of_injOn hinj).symm
    _ = (((sortedOrders (primeList h)).image csum : Finset ℕ) : Set ℕ).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ S.ncard := Set.ncard_le_ncard himg hfin

/-- Combinatorial lower bound: if every one of the first `h` primes is at most `n`,
then `h! ≤ (⌊log₂ n⌋ + 1)^h * R(m)`. -/
theorem factorial_le_mul_chainSumCount (h : ℕ) (hh : 1 ≤ h) (n : ℕ)
    (hn : ∀ i < h, Nat.nth Nat.Prime i ≤ n) :
    h ! ≤ (Nat.log 2 n + 1) ^ h * chainSumCount (firstPrimeProduct h) := by
  have hgrp : ∀ x ∈ primeList h, 0 ≤ grp x ∧ grp x < 0 + (Nat.log 2 n + 1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi' := List.mem_range.1 hi
    refine ⟨Nat.zero_le _, ?_⟩
    by_cases h2 : Nat.nth Nat.Prime i = 2
    · simp [grp, h2]
    · simp only [grp, h2, ite_false]
      have := Nat.log_mono_right (b := 2) (hn i hi')
      omega
  have h1 := card_sortedOrders (Nat.log 2 n + 1) 0 (primeList h) (primeList_nodup h) hgrp
  rw [primeList_length] at h1
  exact h1.trans (Nat.mul_le_mul_left _ (card_sortedOrders_le h hh))


open Real Filter in
theorem exists_log_le {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y → Real.log y ≤ ε * y ^ r := by
  have h := ((isLittleO_log_rpow_atTop hr).def hε)
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1 h
  refine ⟨max Y 1, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := le_trans (le_max_right _ _) hy
  have := hY y (le_trans (le_max_left _ _) hy)
  have hl : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hp : 0 ≤ y ^ r := Real.rpow_nonneg (by linarith) r
  simpa [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hp] using this

open Real Filter in
theorem exists_le_rpow {r : ℝ} (C : ℝ) (hr : 0 < r) : ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y → C ≤ y ^ r := by
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop hr).eventually_ge_atTop C)
  exact ⟨Y, hY⟩


theorem nth_prime_le {θ : ℝ} (hθ : 1 < θ) :
    ∃ Y : ℝ, ∀ h : ℕ, Y ≤ h → 4 ≤ h → ∀ i < h, Nat.nth Nat.Prime i ≤ ⌊(h : ℝ) ^ θ⌋₊ := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ0 : 0 < θ := by linarith
  obtain ⟨Y, hY⟩ := exists_log_le (r := θ - 1) (ε := Real.log 2 / (8 * θ)) (by linarith)
    (by positivity)
  refine ⟨Y, fun h hYh hh4 i hi => ?_⟩
  have hh : (4 : ℝ) ≤ h := by exact_mod_cast hh4
  have hhpos : (0 : ℝ) < h := by linarith
  set x : ℝ := (h : ℝ) ^ θ with hx
  have hxh : (h : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ h by linarith) hθ.le
    simpa [hx] using this
  have hx4 : 4 ≤ x := by linarith
  have hlogx : Real.log x = θ * Real.log h := Real.log_rpow hhpos θ
  have hlh : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  have hl := hY h hYh
  have hxe : x = h * (h : ℝ) ^ (θ - 1) := by
    rw [Real.rpow_sub_one hhpos.ne']; field_simp; exact hx
  have h1 : θ * h * Real.log h ≤ Real.log 2 / 8 * x := by
    have : θ * h * Real.log h ≤ θ * h * (Real.log 2 / (8 * θ) * (h : ℝ) ^ (θ - 1)) := by
      apply mul_le_mul_of_nonneg_left hl; positivity
    calc θ * h * Real.log h ≤ _ := this
      _ = Real.log 2 / 8 * x := by rw [hxe]; field_simp
  have h2 : Real.log (x + 2) ≤ 2 * Real.log x := by
    rw [← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    norm_num; nlinarith
  have h3 : 2 * Real.log x ≤ θ * h * Real.log h := by
    rw [hlogx]; nlinarith [mul_nonneg hθ0.le hlh]
  have hmain : (h : ℝ) * Real.log x ≤ (x - 1) * Real.log 2 - Real.log (x + 2) := by
    rw [hlogx]; nlinarith
  have hpi := Chebyshev.pi_ge' (x := x) (by linarith)
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hle : (h : ℝ) ≤ ((x - 1) * Real.log 2 - Real.log (x + 2)) / Real.log x := by
    rw [le_div_iff₀ hlx]; linarith
  have hhn : h ≤ Nat.primeCounting ⌊x⌋₊ := by exact_mod_cast hle.trans hpi
  have hlt : i < Nat.count Nat.Prime (⌊x⌋₊ + 1) := lt_of_lt_of_le hi hhn
  have := Nat.nth_lt_of_lt_count hlt
  omega


/-- **Erdős–Loxton primorial question.** Let `m` be the product of the first `h` primes. For every
fixed `0 < δ < 1` and all large `h`, at least `m ^ δ` different integers `1 ≤ n ≤ m` are sums of a
strictly increasing divisibility chain of divisors of `m`. -/
theorem primorial_power_lower_bound (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      (firstPrimeProduct h : ℝ) ^ δ ≤ (chainSumCount (firstPrimeProduct h) : ℝ) := by
  set γ : ℝ := (1 + δ) / 2 with hγ
  set θ : ℝ := γ / δ with hθdef
  have hγ1 : γ < 1 := by rw [hγ]; linarith
  have hγδ : δ < γ := by rw [hγ]; linarith
  have hθ : 1 < θ := by rw [hθdef, lt_div_iff₀ hδ₀]; linarith
  have hθ0 : 0 < θ := by linarith
  have hθδ : θ * δ = γ := by rw [hθdef]; field_simp
  have hγ0 : 0 < γ := by linarith
  set e : ℝ := Real.exp 1 with he
  have he0 : 0 < e := Real.exp_pos 1
  obtain ⟨Y1, hY1⟩ := nth_prime_le hθ
  obtain ⟨Y2, hY2⟩ := exists_log_le (r := 1 - γ) (ε := 1 / (4 * e * θ)) (by linarith) (by positivity)
  obtain ⟨Y3, hY3⟩ := exists_le_rpow (r := 1 - γ) (2 * e) (by linarith)
  refine ⟨⌈max (max Y1 Y2) Y3⌉₊ + 4, fun h hH => ?_⟩
  have hh4 : 4 ≤ h := by omega
  have hmax : max (max Y1 Y2) Y3 ≤ h := by
    have := Nat.le_ceil (max (max Y1 Y2) Y3)
    have h2 : ((⌈max (max Y1 Y2) Y3⌉₊ : ℕ) : ℝ) ≤ h := by exact_mod_cast (by omega : ⌈max (max Y1 Y2) Y3⌉₊ ≤ h)
    linarith
  have hy1 : Y1 ≤ h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
  have hy2 : Y2 ≤ h := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
  have hy3 : Y3 ≤ h := le_trans (le_max_right _ _) hmax
  have hh : (4 : ℝ) ≤ h := by exact_mod_cast hh4
  have hhpos : (0 : ℝ) < h := by linarith
  have hlh : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  set x : ℝ := (h : ℝ) ^ θ with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hhpos θ
  have hxh : (h : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ h by linarith) hθ.le
    simpa [hx] using this
  set n : ℕ := ⌊x⌋₊ with hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hnth : ∀ i < h, Nat.nth Nat.Prime i ≤ n := hY1 h hy1 hh4
  have hfac := factorial_le_mul_chainSumCount h (by omega) n hnth
  set R : ℝ := (chainSumCount (firstPrimeProduct h) : ℝ) with hR
  set J : ℝ := ((Nat.log 2 n + 1 : ℕ) : ℝ) with hJ
  have hfacR : (h ! : ℝ) ≤ J ^ h * R := by
    have := (Nat.cast_le (α := ℝ)).2 hfac
    rw [Nat.cast_mul, Nat.cast_pow] at this
    exact this
  -- bound on J
  have hlogn : (Nat.log 2 n : ℝ) * Real.log 2 ≤ θ * Real.log h := by
    have h1 : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hn1) hnx
    rw [Real.log_rpow hhpos] at h3
    linarith
  have hJle : J ≤ 1 + 2 * θ * Real.log h := by
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at this ⊢; linarith
    have : (Nat.log 2 n : ℝ) ≤ 2 * (θ * Real.log h) := by
      have hp : 0 ≤ θ * Real.log h := mul_nonneg hθ0.le hlh
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
    rw [hJ]; push_cast; linarith
  have hlogh := hY2 h hy2
  have hpow3 := hY3 h hy3
  have hkey : e * J * (h : ℝ) ^ γ ≤ h := by
    have hs : (0 : ℝ) < (h : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos hhpos _
    have h1 : 2 * θ * Real.log h ≤ (h : ℝ) ^ (1 - γ) / (2 * e) := by
      have : 2 * θ * Real.log h ≤ 2 * θ * (1 / (4 * e * θ) * (h : ℝ) ^ (1 - γ)) :=
        mul_le_mul_of_nonneg_left hlogh (by positivity)
      calc 2 * θ * Real.log h ≤ _ := this
        _ = (h : ℝ) ^ (1 - γ) / (2 * e) := by field_simp; ring
    have h2 : e * J ≤ (h : ℝ) ^ (1 - γ) := by
      have : e * J ≤ e * (1 + (h : ℝ) ^ (1 - γ) / (2 * e)) :=
        mul_le_mul_of_nonneg_left (by linarith) he0.le
      have h3 : e * (1 + (h : ℝ) ^ (1 - γ) / (2 * e)) = e + (h : ℝ) ^ (1 - γ) / 2 := by
        field_simp
      linarith
    have h4 : (h : ℝ) ^ γ * (h : ℝ) ^ (1 - γ) = h := by
      rw [← Real.rpow_add hhpos]; simp
    calc e * J * (h : ℝ) ^ γ ≤ (h : ℝ) ^ (1 - γ) * (h : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hhpos.le _)
      _ = h := by rw [mul_comm]; exact h4
  -- h^h ≤ e^h h!
  have hexp : (h : ℝ) ^ h ≤ e ^ h * (h ! : ℝ) := by
    have := Real.pow_div_factorial_le_exp (h : ℝ) hhpos.le h
    have hf : (0 : ℝ) < (h ! : ℝ) := by exact_mod_cast Nat.factorial_pos h
    rw [div_le_iff₀ hf] at this
    have h5 : Real.exp (h : ℝ) = e ^ h := by
      rw [he, ← Real.exp_nat_mul]; simp
    rw [h5] at this
    linarith
  have hJ0 : 0 < J := by rw [hJ]; positivity
  have hEJ : 0 < e * J := by positivity
  have hmain : ((h : ℝ) ^ γ) ^ h ≤ R := by
    have h1 : ((h : ℝ) ^ γ) ^ h * (e * J) ^ h ≤ (e * J) ^ h * R := by
      calc ((h : ℝ) ^ γ) ^ h * (e * J) ^ h = ((h : ℝ) ^ γ * (e * J)) ^ h := (mul_pow _ _ _).symm
        _ ≤ (h : ℝ) ^ h := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [hkey]
        _ ≤ e ^ h * (h ! : ℝ) := hexp
        _ ≤ e ^ h * (J ^ h * R) := mul_le_mul_of_nonneg_left hfacR (by positivity)
        _ = (e * J) ^ h * R := by rw [mul_pow]; ring
    have h2 : 0 < (e * J) ^ h := by positivity
    nlinarith
  -- m ≤ n^h
  have hm : (firstPrimeProduct h : ℝ) ≤ x ^ h := by
    have h1 : firstPrimeProduct h ≤ n ^ h := by
      have := Finset.prod_le_pow_card (Finset.range h) (fun i => Nat.nth Nat.Prime i) n
        (fun i hi => hnth i (Finset.mem_range.1 hi))
      simpa [firstPrimeProduct] using this
    calc (firstPrimeProduct h : ℝ) ≤ ((n ^ h : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ x ^ h := by push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnx h
  have hmδ : (firstPrimeProduct h : ℝ) ^ δ ≤ ((h : ℝ) ^ γ) ^ h := by
    calc (firstPrimeProduct h : ℝ) ^ δ ≤ (x ^ h) ^ δ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hm hδ₀.le
      _ = ((h : ℝ) ^ γ) ^ h := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, mul_comm, Real.rpow_mul hx0.le,
            Real.rpow_natCast, hx, ← Real.rpow_mul hhpos.le, hθδ]
  exact hmδ.trans hmain

end ErdosLoxtonChainSums
