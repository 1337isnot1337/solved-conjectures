import Conjectures.AbelianPlanarDifferenceSets.Bridge
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Fixed subgroups of scalars of prime order

The product formula and coprimality for the subgroups fixed by the lines of a noncyclic scalar
group of exponent `ℓ`, and the impossibility of exactly two nontrivial kernels.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

universe u
variable {G : Type u} [AddCommGroup G]

/-- `x` has order a power of `p`. -/
def Primary (p : ℕ) (x : G) : Prop := ∃ k : ℕ, p ^ k • x = 0

theorem factorization_le_of_primary [Finite G] {A B : AddSubgroup G} {p : ℕ} (hp : p.Prime)
    (h : ∀ x ∈ A, Primary p x → x ∈ B) :
    (Nat.card A).factorization p ≤ (Nat.card B).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative A) p
    (n := (Nat.card A).factorization p) (by
      rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative A ≃ A)]
      exact Nat.ordProj_dvd _ _)
  let f : K → B := fun k => ⟨(Multiplicative.toAdd k.1 : A), by
    refine h _ (Multiplicative.toAdd k.1).2 ⟨(Nat.card A).factorization p, ?_⟩
    have h1 : k ^ Nat.card K = 1 := pow_card_eq_one'
    rw [hK] at h1
    have h2 := congrArg (fun z : K => ((Multiplicative.toAdd z.1 : A) : G)) h1
    simpa using h2⟩
  let F : Additive K →+ B :=
    { toFun := fun k => f k.toMul
      map_zero' := Subtype.ext (by simp [f])
      map_add' := fun a b => Subtype.ext (by simp [f]) }
  have h1 : Nat.card (Additive K) ∣ Nat.card B := by
    apply AddSubgroup.card_dvd_of_injective F
    intro a b hab
    have h2 := congrArg Subtype.val hab
    have h3 : Multiplicative.toAdd a.toMul.1 = Multiplicative.toAdd b.toMul.1 := Subtype.ext h2
    exact Subtype.ext h3
  rw [Nat.card_congr (Additive.toMul : Additive K ≃ K), hK] at h1
  exact (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 h1

theorem eq_top_of_primary [Finite G] {B : AddSubgroup G}
    (h : ∀ p : ℕ, p.Prime → ∀ x : G, Primary p x → x ∈ B) : B = ⊤ := by
  apply AddSubgroup.eq_top_of_le_card
  rw [← AddSubgroup.card_top (G := G)]
  apply Nat.le_of_dvd Nat.card_pos
  rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
  intro p
  by_cases hp : p.Prime
  · exact factorization_le_of_primary hp fun x _ hx => h p hp x hx
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-- Product formula and coprimality for subgroups of `T` which meet pairwise in `C` and such that
each primary component of `T` lies in one of them. -/
theorem lattice_card [Finite G] {ι : Type*} [Fintype ι] (T C : AddSubgroup G)
    (U : ι → AddSubgroup G) (hCU : ∀ i, C ≤ U i) (hUT : ∀ i, U i ≤ T)
    (hinf : ∀ i j, i ≠ j → U i ⊓ U j ≤ C)
    (hp : ∀ p : ℕ, p.Prime → ∃ i, ∀ x ∈ T, Primary p x → x ∈ U i) :
    ∃ h : ι → ℕ, (∀ i, Nat.card (U i) = Nat.card C * h i) ∧
      Nat.card T = Nat.card C * ∏ i, h i ∧ ∀ i j, i ≠ j → (h i).Coprime (h j) := by
  choose h hh using fun i => AddSubgroup.card_dvd_of_le (hCU i)
  have hC : Nat.card C ≠ 0 := Nat.card_pos.ne'
  have h0 : ∀ i, h i ≠ 0 := fun i h0 => by
    have := hh i
    rw [h0, mul_zero] at this
    exact Nat.card_pos.ne' this
  have key : ∀ p : ℕ, p.Prime → ∃ i, (h i).factorization p + (Nat.card C).factorization p =
      (Nat.card T).factorization p ∧ ∀ j, j ≠ i → (h j).factorization p = 0 := by
    intro p hpp
    obtain ⟨i, hi⟩ := hp p hpp
    refine ⟨i, ?_, fun j hj => ?_⟩
    · have h1 := factorization_le_of_primary (A := T) hpp hi
      have h2 : (Nat.card (U i)).factorization p ≤ (Nat.card T).factorization p :=
        (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').2
          (AddSubgroup.card_dvd_of_le (hUT i)) p
      have h3 := le_antisymm h1 h2
      rw [h3, hh i, Nat.factorization_mul hC (h0 i), Finsupp.add_apply, add_comm]
    · have h1 := factorization_le_of_primary (A := U j) (B := C) hpp
        (fun x hx hx' => hinf i j hj.symm ⟨hi x (hUT j hx) hx', hx⟩)
      rw [hh j, Nat.factorization_mul hC (h0 j), Finsupp.add_apply] at h1
      omega
  refine ⟨h, hh, ?_, ?_⟩
  · apply Nat.eq_of_factorization_eq Nat.card_pos.ne'
      (mul_ne_zero hC (prod_ne_zero_iff.2 fun i _ => h0 i))
    intro p
    by_cases hpp : p.Prime
    · obtain ⟨i, h1, h2⟩ := key p hpp
      rw [Nat.factorization_mul hC (prod_ne_zero_iff.2 fun i _ => h0 i), Finsupp.add_apply,
        Nat.factorization_prod (fun i _ => h0 i), Finsupp.finsetSum_apply,
        sum_eq_single i (fun j _ hj => h2 j hj) (fun h => absurd (mem_univ i) h), ← h1, add_comm]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hpp,
        Nat.factorization_eq_zero_of_not_prime _ hpp]
  · intro i j hij
    apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro p hpp h1 h2
    obtain ⟨k, -, h3⟩ := key p hpp
    have h4 := hpp.factorization_pos_of_dvd (h0 i) h2
    have h5 := hpp.factorization_pos_of_dvd (h0 j) h1
    have h6 : i = k := by by_contra h; have := h3 i h; omega
    have h7 : j = k := by by_contra h; have := h3 j h; omega
    exact hij (h6.trans h7.symm)

theorem smul_of_coprime {s a b : ℕ} (hab : a.Coprime b) {x : G} (ha : s ^ a • x = x)
    (hb : s ^ b • x = x) : s • x = x := by
  have key : ∀ k : ℕ, (fun y : G => s • y)^[k] x = s ^ k • x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, smul_smul, ← pow_succ']
  have h1 : Function.IsPeriodicPt (fun y : G => s • y) a x := (key a).trans ha
  have h2 : Function.IsPeriodicPt (fun y : G => s • y) b x := (key b).trans hb
  have h3 := h1.gcd h2
  rw [hab] at h3
  exact h3

theorem smul_pow_of_fix {s : ℕ} {x : G} (h : s • x = x) (i : ℕ) : s ^ i • x = x := by
  induction i with
  | zero => rw [pow_zero, one_smul]
  | succ i ih => rw [pow_succ, mul_smul, h, ih]

/-- On a primary component of odd order two scalars of order dividing `ℓ` generate a cyclic group:
either `s` is trivial or some `s ^ i * t` is trivial. -/
theorem primary_dichotomy [Finite G] (hodd : ¬ 2 ∣ Nat.card G) {ℓ : ℕ} (hℓ : ℓ.Prime) {s t : ℕ}
    (hs : ∀ x : G, s ^ ℓ • x = x) (ht : ∀ x : G, t ^ ℓ • x = x) {p : ℕ} (hp : p.Prime) :
    (∀ x : G, Primary p x → s • x = x) ∨
      ∃ i < ℓ, ∀ x : G, Primary p x → (s ^ i * t) • x = x := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hE := AddMonoid.exponent_ne_zero_of_finite (G := G)
  by_cases h2 : p = 2
  · subst h2
    left
    rintro x ⟨k, hk⟩
    have h3 : Nat.Coprime (Nat.card G) (2 ^ k) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd).symm.pow_right k
    have h4 : x = 0 := (nsmulCoprime h3).injective (by
      change 2 ^ k • x = 2 ^ k • (0 : G)
      rw [hk, smul_zero])
    rw [h4, smul_zero]
  set a := (AddMonoid.exponent G).factorization p with ha
  have hdvd : p ^ a ∣ AddMonoid.exponent G := Nat.ordProj_dvd _ _
  -- the component is killed by `p ^ a`
  have hkill : ∀ x : G, Primary p x → p ^ a • x = 0 := by
    rintro x ⟨k, hk⟩
    have h1 : addOrderOf x ∣ p ^ k := addOrderOf_dvd_of_nsmul_eq_zero hk
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h1
    have h3 : p ^ j ∣ AddMonoid.exponent G := hj ▸ AddMonoid.addOrder_dvd_exponent x
    have h4 : j ≤ a := (hp.pow_dvd_iff_le_factorization hE).1 h3
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (hj ▸ pow_dvd_pow p h4)
  have htriv : ∀ k : ℕ, (k : ZMod (p ^ a)) = 1 → ∀ x : G, Primary p x → k • x = x := by
    intro k hk x hx
    have h1 : k ≡ 1 [MOD p ^ a] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using hk)
    have h2 : addOrderOf x ∣ p ^ a := addOrderOf_dvd_of_nsmul_eq_zero (hkill x hx)
    have h3 : k ≡ 1 [MOD addOrderOf x] := h1.of_dvd h2
    have := nsmul_eq_nsmul_iff_modEq.2 h3
    rwa [one_smul] at this
  have hunit : ∀ k : ℕ, (∀ x : G, k ^ ℓ • x = x) →
      ∃ u : (ZMod (p ^ a))ˣ, (u : ZMod (p ^ a)) = k ∧ u ^ ℓ = 1 := by
    intro k hk
    have h1 := (coprime_of_pow_smul hℓ.ne_zero hk).coprime_dvd_right hdvd
    refine ⟨ZMod.unitOfCoprime k h1, rfl, Units.ext ?_⟩
    have h2 : k ^ ℓ ≡ 1 [MOD AddMonoid.exponent G] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).1 (smul_eq_iff.1 fun x => by rw [hk, one_smul])
    have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h2.of_dvd hdvd)
    simpa using h3
  obtain ⟨u, hu, hu1⟩ := hunit s hs
  obtain ⟨w, hw, hw1⟩ := hunit t ht
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcyc : IsCyclic (ZMod (p ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp h2 a
  by_cases h1 : u = 1
  · left
    exact htriv s (by rw [← hu, h1]; simp)
  · right
    have h3 : w⁻¹ ∈ Subgroup.zpowers u := by
      by_contra hcon
      obtain ⟨P⟩ : Nonempty (Sylow ℓ (ZMod (p ^ a))ˣ) := inferInstance
      exact not_isCyclic_sylow_of_independent hu1 (by rw [inv_pow, hw1, inv_one]) h1 hcon P
        inferInstance
    obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.2 h3
    have hi : u ^ i = w⁻¹ := hi
    refine ⟨i % ℓ, Nat.mod_lt _ hℓ.pos, htriv _ ?_⟩
    have h4 : u ^ (i % ℓ) * w = 1 := by
      rw [← orderOf_eq_prime hu1 h1, pow_mod_orderOf, hi, inv_mul_cancel]
    have h5 := congrArg Units.val h4
    rw [Units.val_mul, Units.val_pow_eq_pow_val, hu, hw] at h5
    simpa using h5

/-- Counting a set preserved by a scalar of prime order modulo that prime. -/
theorem card_modEq_fixed {ℓ : ℕ} (hℓ : ℓ.Prime) {b : ℕ} (hb : ∀ x : G, b ^ ℓ • x = x)
    (S : Finset G) (hS : ∀ x ∈ S, b • x ∈ S) :
    #S ≡ #(S.filter (fun x => b • x = x)) [MOD ℓ] := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let f : Function.End S := fun x => ⟨b • x.1, hS x.1 x.2⟩
  have hf : ∀ k : ℕ, ∀ x : S, ((f ^ k) x).1 = b ^ k • x.1 := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, one_smul]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ']
      change b • ((f ^ k) x).1 = _
      rw [ih, smul_smul, ← pow_succ']
  have h1 : f ^ ℓ ^ 1 = 1 := by
    funext x
    apply Subtype.ext
    rw [pow_one, hf, hb]; rfl
  have h2 := Equiv.Perm.card_fixedPoints_modEq h1
  rw [Fintype.card_coe] at h2
  suffices h3 : Fintype.card (Function.fixedPoints f) = #(S.filter (fun x => b • x = x)) from
    h3 ▸ h2
  rw [Fintype.card_subtype]
  apply card_bij (fun x _ => x.1)
  · intro x hx
    exact mem_filter.2 ⟨x.2, congrArg Subtype.val (mem_filter.1 hx).2⟩
  · intro x _ y _ h; exact Subtype.ext h
  · intro x hx
    obtain ⟨h3, h4⟩ := mem_filter.1 hx
    exact ⟨⟨x, h3⟩, mem_filter.2 ⟨mem_univ _, Subtype.ext h4⟩, rfl⟩

theorem closed_and {D : Finset G} (h : UniqueDifferences D) {a b : ℕ} (ha : Inv D a)
    (hb : Inv D b) : Closed D (Fix G a ⊓ Fix G b) := (closed_Fix h ha).inf (closed_Fix h hb)

/-- The arithmetic excluding two kernels. -/
theorem two_kernel_arith {ℓ c r t : ℕ} (hℓ : ℓ.Prime) (hdr : ℓ ∣ r) (hdt : ℓ ∣ t) (hr1 : 1 ≤ r)
    (ht1 : 1 ≤ t) (key : ((r : ℤ) - 1 + 2 * c) * (t - 1 + 2 * c) = 2 * (c ^ 2 - c + 1)) :
    False := by
  have hℓr := Nat.le_of_dvd hr1 hdr
  have hℓt := Nat.le_of_dvd ht1 hdt
  have hℓ2 := hℓ.two_le
  have hr2 : (2 : ℤ) ≤ r := by exact_mod_cast hℓ2.trans hℓr
  have ht2 : (2 : ℤ) ≤ t := by exact_mod_cast hℓ2.trans hℓt
  rcases Nat.eq_zero_or_pos c with hc | hc
  · rw [hc] at key
    push_cast at key
    have b0 := mul_nonneg (sub_nonneg.2 hr2) (sub_nonneg.2 ht2)
    have b1 : (r : ℤ) ≤ 3 := by linarith
    have b2 : (t : ℤ) ≤ 3 := by linarith
    have b1' : r ≤ 3 := by exact_mod_cast b1
    have b2' : t ≤ 3 := by exact_mod_cast b2
    have b3 : 2 ≤ r := by omega
    have b4 : 2 ≤ t := by omega
    have b5 : ℓ ∣ 1 := by
      interval_cases r <;> interval_cases t
      · norm_num at key
      · exact (Nat.dvd_add_right hdr).1 hdt
      · exact (Nat.dvd_add_right hdt).1 hdr
      · norm_num at key
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 b5)
  · have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
    have h1 : (2 * (c : ℤ) + 1) * (2 * c + 1) ≤ (r - 1 + 2 * c) * (t - 1 + 2 * c) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 := sq_nonneg (c : ℤ)
    linarith

/-- Two nontrivial commuting scalars of prime order `ℓ` preserving `D` cannot have the property that
every primary component is fixed by one of them. -/
theorem no_two_kernels [Finite G] {D : Finset G} (h : UniqueDifferences D) {ℓ : ℕ}
    (hℓ : ℓ.Prime) {a b : ℕ} (ha : Inv D a) (hb : Inv D b) (ha1 : ∀ x : G, a ^ ℓ • x = x)
    (hb1 : ∀ x : G, b ^ ℓ • x = x) (ha2 : ∃ x : G, a • x ≠ x) (hb2 : ∃ x : G, b • x ≠ x)
    (hp : ∀ p : ℕ, p.Prime → (∀ x : G, Primary p x → a • x = x) ∨
      ∀ x : G, Primary p x → b • x = x) : False := by
  -- every element satisfies the parallelogram identity
  have h1 : ∀ x : G, a • b • x + x = a • x + b • x := by
    let K : AddSubgroup G :=
      { carrier := {x | a • b • x + x = a • x + b • x}
        zero_mem' := by simp
        add_mem' := by
          intro x y hx hy
          simp only [Set.mem_ofPred_eq, smul_add] at hx hy ⊢
          calc _ = (a • b • x + x) + (a • b • y + y) := by abel
            _ = _ := by rw [hx, hy]; abel
        neg_mem' := by
          intro x hx
          simp only [Set.mem_ofPred_eq, smul_neg] at hx ⊢
          rw [← neg_add, hx, neg_add] }
    have : K = ⊤ := eq_top_of_primary fun p hpp x hx => by
      change a • b • x + x = a • x + b • x
      rcases hp p hpp with h2 | h2
      · rw [smul_comm, h2 x hx, add_comm]
      · rw [h2 x hx]
    intro x
    have hx : x ∈ K := this ▸ AddSubgroup.mem_top x
    exact hx
  have hcov : ∀ d ∈ D, d ∈ Fix G a ∨ d ∈ Fix G b := fun d hd => parallelogram h ha hb hd (h1 d)
  have hpr : ∀ p : ℕ, p.Prime → ∃ i : Bool, ∀ x ∈ (⊤ : AddSubgroup G), Primary p x →
      x ∈ (fun i : Bool => if i then Fix G a else Fix G b) i := by
    intro p hpp
    rcases hp p hpp with h2 | h2
    · exact ⟨true, fun x _ hx => h2 x hx⟩
    · exact ⟨false, fun x _ hx => h2 x hx⟩
  obtain ⟨f, hf1, hf2, -⟩ := lattice_card (⊤ : AddSubgroup G) (Fix G a ⊓ Fix G b)
    (fun i : Bool => if i then Fix G a else Fix G b)
    (by intro i; cases i; exacts [inf_le_right, inf_le_left]) (fun _ => le_top)
    (by
      intro i j hij
      cases i <;> cases j
      · exact absurd rfl hij
      · exact (inf_comm _ _).le
      · exact le_rfl
      · exact absurd rfl hij) hpr
  have hfa : Nat.card (Fix G a) = _ := hf1 true
  have hfb : Nat.card (Fix G b) = _ := hf1 false
  rw [Fintype.prod_bool, AddSubgroup.card_top] at hf2
  have hcA := (h.res (closed_Fix h ha)).card
  have hcB := (h.res (closed_Fix h hb)).card
  have hcC := (h.res (closed_and h ha hb)).card
  have hcG := h.card
  have hprod : Nat.card (Fix G a) * Nat.card (Fix G b) =
      Nat.card G * Nat.card (Fix G a ⊓ Fix G b : AddSubgroup G) := by
    rw [hfa, hfb, hf2]; ring
  rw [card_res] at hcA hcB hcC
  -- sizes
  have e1 : #D + #(D.filter (· ∈ Fix G a ⊓ Fix G b)) =
      #(D.filter (· ∈ Fix G a)) + #(D.filter (· ∈ Fix G b)) := by
    have u1 : D.filter (· ∈ Fix G a) ∪ D.filter (· ∈ Fix G b) = D := by
      ext x
      rw [mem_union, mem_filter, mem_filter]
      exact ⟨fun hx => hx.elim (fun h => h.1) (fun h => h.1),
        fun hx => (hcov x hx).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
    have u2 : D.filter (· ∈ Fix G a) ∩ D.filter (· ∈ Fix G b) =
        D.filter (· ∈ Fix G a ⊓ Fix G b) := by
      ext x
      rw [mem_inter, mem_filter, mem_filter, mem_filter, AddSubgroup.mem_inf]
      tauto
    rw [← card_union_add_card_inter (D.filter (· ∈ Fix G a)), u1, u2]
  have hlt : ∀ c : ℕ, Inv D c → (∃ x : G, c • x ≠ x) → #(D.filter (· ∈ Fix G c)) < #D := by
    intro c hc hc2
    refine lt_of_le_of_ne (card_filter_le _ _) fun he => ?_
    have h3 := (h.res (closed_Fix h hc)).card
    rw [card_res, he] at h3
    obtain ⟨x, hx⟩ := hc2
    have : Fix G c = ⊤ := AddSubgroup.eq_top_of_le_card _ (by omega)
    exact hx (this ▸ AddSubgroup.mem_top x : x ∈ Fix G c)
  have hl1 := hlt a ha ha2
  have hl2 := hlt b hb hb2
  have hm1 := card_modEq_fixed hℓ hb1 (D.filter (· ∈ Fix G a)) (fun x hx => by
    obtain ⟨h3, h4⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨hb x h3, ?_⟩
    rw [mem_Fix, smul_comm, mem_Fix.1 h4])
  have hm2 := card_modEq_fixed hℓ ha1 (D.filter (· ∈ Fix G b)) (fun x hx => by
    obtain ⟨h3, h4⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨ha x h3, ?_⟩
    rw [mem_Fix, smul_comm, mem_Fix.1 h4])
  have e2 : (D.filter (· ∈ Fix G a)).filter (fun x => b • x = x) =
      D.filter (· ∈ Fix G a ⊓ Fix G b) := by
    rw [filter_filter]
    exact filter_congr fun x _ => by rw [AddSubgroup.mem_inf, mem_Fix (k := b)]
  have e3 : (D.filter (· ∈ Fix G b)).filter (fun x => a • x = x) =
      D.filter (· ∈ Fix G a ⊓ Fix G b) := by
    rw [filter_filter, inf_comm]
    exact filter_congr fun x _ => by rw [AddSubgroup.mem_inf, mem_Fix (k := a)]
  rw [e2] at hm1
  rw [e3] at hm2
  set c := #(D.filter (· ∈ Fix G a ⊓ Fix G b))
  obtain ⟨r, hr⟩ : ∃ r, #(D.filter (· ∈ Fix G a)) = c + r :=
    ⟨_, (Nat.add_sub_of_le (by omega)).symm⟩
  obtain ⟨t, ht⟩ : ∃ t, #(D.filter (· ∈ Fix G b)) = c + t :=
    ⟨_, (Nat.add_sub_of_le (by omega)).symm⟩
  rw [hr] at hcA hm1 hl1 e1
  rw [ht] at hcB hm2 hl2 e1
  have hr1 : 1 ≤ r := by omega
  have ht1 : 1 ≤ t := by omega
  have hN : #D = c + r + t := by omega
  rw [hN] at hcG
  have hdr : ℓ ∣ r := by
    have := (Nat.modEq_iff_dvd' (Nat.le_add_right c r)).1 hm1.symm
    rwa [Nat.add_sub_cancel_left] at this
  have hdt : ℓ ∣ t := by
    have := (Nat.modEq_iff_dvd' (Nat.le_add_right c t)).1 hm2.symm
    rwa [Nat.add_sub_cancel_left] at this
  have key : ((r : ℤ) - 1 + 2 * c) * (t - 1 + 2 * c) = 2 * (c ^ 2 - c + 1) := by
    have a1 : (Nat.card (Fix G a) : ℤ) = (c + r) ^ 2 + 1 - (c + r) := by
      have : (Nat.card (Fix G a) : ℤ) + (c + r) = (c + r) ^ 2 + 1 := by exact_mod_cast hcA
      linarith
    have a2 : (Nat.card (Fix G b) : ℤ) = (c + t) ^ 2 + 1 - (c + t) := by
      have : (Nat.card (Fix G b) : ℤ) + (c + t) = (c + t) ^ 2 + 1 := by exact_mod_cast hcB
      linarith
    have a3 : (Nat.card (Fix G a ⊓ Fix G b : AddSubgroup G) : ℤ) = c ^ 2 + 1 - c := by
      have : (Nat.card (Fix G a ⊓ Fix G b : AddSubgroup G) : ℤ) + c = c ^ 2 + 1 := by
        exact_mod_cast hcC
      linarith
    have a4 : (Nat.card G : ℤ) = (c + r + t) ^ 2 + 1 - (c + r + t) := by
      have : (Nat.card G : ℤ) + (c + r + t) = (c + r + t) ^ 2 + 1 := by exact_mod_cast hcG
      linarith
    have a5 : (Nat.card (Fix G a) : ℤ) * Nat.card (Fix G b) =
      Nat.card G * Nat.card (Fix G a ⊓ Fix G b : AddSubgroup G) := by exact_mod_cast hprod
    rw [a1, a2, a3, a4] at a5
    have h3 : (r : ℤ) * t ≠ 0 := by positivity
    apply mul_left_cancel₀ h3
    linear_combination a5
  exact two_kernel_arith hℓ hdr hdt hr1 ht1 key

end AbelianPlanarDifferenceSets
