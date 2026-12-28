import Conjectures.ParkerVectorsWreath.Parker
import Conjectures.ParkerVectorsWreath.Chains

/-!
# Generalised wreath products and the cycle through a point

`I` is a finite partially ordered set and `G i` is a permutation group on a finite set `X i`.
An element of the generalised wreath product is given by a family of arbitrary functions
`f i : (∏ j > i, X j) → G i` and moves the point `x` to the point with coordinates
`f i (x restricted to {j | i < j}) (x i)`.

The file computes the length of the cycle through a point (Lemma 2 and formula (2) of the written
proof) and shows that the cycle products `h i` are independent and uniform (Lemma 1).
Permutations act on the left here and on the right in the written proof, so products of group
elements appear in the opposite order.
-/

open Equiv Function

noncomputable section

namespace ParkerVectorsWreath

variable {I : Type*} [PartialOrder I] {X : I → Type*}

/-- The families `(f i)` of functions `f i : (∏ j > i, X j) → G i`. -/
abbrev Family (G : ∀ i, Subgroup (Perm (X i))) := ∀ i, (∀ j : Set.Ioi i, X j) → G i

variable {G : ∀ i, Subgroup (Perm (X i))}

/-- The action of a family on `∏ i, X i`: the coordinate `x i` is moved by the value of `f i` at the
coordinates of `x` above `i`. -/
def Family.act (f : Family G) (x : ∀ i, X i) : ∀ i, X i :=
  fun i => (f i (fun j => x j) : Perm (X i)) (x i)

/-- The action of a family on `∏ j ∈ J, X j` for an up-set `J`. -/
def Family.actOn (f : Family G) (J : Set I) (hJ : IsUpperSet J) (y : ∀ j : J, X j) : ∀ j : J, X j :=
  fun j => (f j (fun l => y ⟨l, hJ (le_of_lt l.2) j.2⟩) : Perm (X j)) (y j)

theorem Family.semiconj (f : Family G) (J : Set I) (hJ : IsUpperSet J) :
    Semiconj (fun (x : ∀ i, X i) (j : J) => x j) f.act (f.actOn J hJ) := fun _ => rfl

theorem Family.restrict_iterate (f : Family G) (J : Set I) (hJ : IsUpperSet J) (n : ℕ)
    (x : ∀ i, X i) : (fun j : J => (f.act^[n] x) j) = (f.actOn J hJ)^[n] fun j => x j :=
  ((f.semiconj J hJ).iterate_right n).eq x

section Finite

variable [Finite I]

theorem Family.actOn_injective (f : Family G) (J : Set I) (hJ : IsUpperSet J) :
    Injective (f.actOn J hJ) := by
  intro y y' h
  have key : ∀ i (hi : i ∈ J), y ⟨i, hi⟩ = y' ⟨i, hi⟩ := by
    intro i
    induction i using WellFoundedGT.induction with
    | _ i ih =>
      intro hi
      have h1 := congrFun h ⟨i, hi⟩
      have h2 : (fun l : Set.Ioi i => y ⟨l, hJ (le_of_lt l.2) hi⟩) =
          fun l : Set.Ioi i => y' ⟨l, hJ (le_of_lt l.2) hi⟩ :=
        funext fun l => ih l l.2 _
      simp only [Family.actOn] at h1
      rw [h2] at h1
      exact (Equiv.injective _) h1
  exact funext fun j => key j j.2

theorem Family.act_injective (f : Family G) : Injective f.act := by
  intro x x' h
  have := f.actOn_injective Set.univ isUpperSet_univ
    (a₁ := fun j => x j) (a₂ := fun j => x' j) (funext fun j => congrFun h j)
  exact funext fun i => congrFun this ⟨i, trivial⟩

variable [∀ i, Finite (X i)]

/-- The permutation of `∏ i, X i` given by a family. -/
def Family.toPerm (f : Family G) : Perm (∀ i, X i) :=
  Equiv.ofBijective f.act (Finite.injective_iff_bijective.1 f.act_injective)

@[simp] theorem Family.coe_toPerm (f : Family G) : ⇑f.toPerm = f.act := rfl

variable (G) in
/-- The **generalised wreath product** of the permutation groups `G i` over the partially ordered set
`I`, as a permutation group on `∏ i, X i`. It consists of all permutations of the form
`x ↦ (f i (x restricted to {j | i < j}) (x i))_i`, where the functions `f i` with values in `G i` are
arbitrary. -/
def genWreath : Subgroup (Perm (∀ i, X i)) :=
  let M : Submonoid (Perm (∀ i, X i)) :=
    { carrier := {σ | ∃ f : Family G, ∀ x, σ x = f.act x}
      one_mem' := ⟨fun _ _ => 1, fun _ => rfl⟩
      mul_mem' := by
        rintro σ τ ⟨f, hf⟩ ⟨f', hf'⟩
        refine ⟨fun i y => f i (f'.actOn (Set.Ioi i) (isUpperSet_Ioi i) y) * f' i y, fun x => ?_⟩
        rw [Perm.mul_apply, hf, hf']
        rfl }
  { M with
    inv_mem' := by
      intro σ hσ
      have h : σ⁻¹ ∈ Submonoid.powers σ :=
        mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers σ))
      exact (Submonoid.powers_le.2 hσ : Submonoid.powers σ ≤ M) h }

theorem mem_genWreath {σ : Perm (∀ i, X i)} :
    σ ∈ genWreath G ↔ ∃ f : Family G, ∀ x, σ x = f.act x := Iff.rfl

theorem Family.toPerm_injective [∀ i, Nonempty (X i)] :
    Injective (Family.toPerm : Family G → Perm (∀ i, X i)) := by
  classical
  intro f f' h
  funext i y
  apply Subtype.ext
  ext a
  let x : ∀ j, X j := fun j =>
    if hj : i < j then y ⟨j, hj⟩ else if hj : i = j then hj ▸ a else Classical.arbitrary _
  have hy : (fun j : Set.Ioi i => x j) = y := by
    funext j
    have : i < (j : I) := j.2
    simp [x, this]
  have ha : x i = a := by simp [x]
  have := congrFun (congrArg (fun σ : Perm (∀ i, X i) => (σ : (∀ i, X i) → ∀ i, X i) x) h) i
  simpa only [Family.coe_toPerm, Family.act, hy, ha] using this

/-- Different families give different permutations, so the generalised wreath product is in bijection
with the families. -/
def familyEquiv [∀ i, Nonempty (X i)] : Family G ≃ genWreath G :=
  Equiv.ofBijective (fun f => ⟨f.toPerm, f, fun _ => rfl⟩)
    ⟨fun _ _ h => Family.toPerm_injective (congrArg Subtype.val h), by
      rintro ⟨σ, f, hf⟩
      exact ⟨f, Subtype.ext (Equiv.ext fun x => (hf x).symm)⟩⟩

end Finite

/-! ### The cycle through a point -/

/-- The product `f i (y_{n-1}) * ⋯ * f i (y_1) * f i (y_0)`, where `y_0 = y, y_1, …` are the successive
images of `y` under the action of `f` on `∏ j > i, X j`. -/
def Family.cocycle (f : Family G) (i : I) (y : ∀ j : Set.Ioi i, X j) : ℕ → G i
  | 0 => 1
  | n + 1 => f i ((f.actOn (Set.Ioi i) (isUpperSet_Ioi i))^[n] y) * f.cocycle i y n

/-- `L_J`: the length of the cycle through the projection of `x` to `∏ j ∈ J, X j`. -/
def Family.upLength (f : Family G) (x : ∀ i, X i) (J : Set I) (hJ : IsUpperSet J) : ℕ :=
  minimalPeriod (f.actOn J hJ) fun j => x j

/-- `M_i = L_{U(i)}`, where `U(i) = {j | i < j}`. -/
def Family.aboveLength (f : Family G) (x : ∀ i, X i) (i : I) : ℕ :=
  f.upLength x (Set.Ioi i) (isUpperSet_Ioi i)

/-- `h_i`: the product of the values of `f i` along the cycle through the projection of `x` to
`∏ j > i, X j`. -/
def Family.cycleProduct (f : Family G) (x : ∀ i, X i) (i : I) : G i :=
  f.cocycle i (fun j => x j) (f.aboveLength x i)

/-- `ℓ_i`: the length of the cycle of `h_i` through `x i`. -/
def Family.localLength (f : Family G) (x : ∀ i, X i) (i : I) : ℕ :=
  cycleLength (f.cycleProduct x i : Perm (X i)) (x i)

theorem Family.iterate_apply (f : Family G) (x : ∀ i, X i) (i : I) (n : ℕ) :
    (f.act^[n] x) i = (f.cocycle i (fun j => x j) n : Perm (X i)) (x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', Family.act, ih, Family.cocycle, ← f.restrict_iterate]
    rfl

theorem Family.cocycle_add (f : Family G) (i : I) (y : ∀ j : Set.Ioi i, X j) (m n : ℕ) :
    f.cocycle i y (m + n) =
      f.cocycle i ((f.actOn (Set.Ioi i) (isUpperSet_Ioi i))^[n] y) m * f.cocycle i y n := by
  induction m with
  | zero => simp [Family.cocycle]
  | succ m ih =>
    rw [Nat.succ_add, Family.cocycle, ih, Family.cocycle, iterate_add_apply, mul_assoc]

theorem Family.cocycle_mul (f : Family G) (x : ∀ i, X i) (i : I) (r : ℕ) :
    f.cocycle i (fun j => x j) (f.aboveLength x i * r) = f.cycleProduct x i ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm, Family.cocycle_add, ih, pow_succ', Family.cycleProduct]
    congr 2
    exact (isPeriodicPt_minimalPeriod _ _).mul_const r

theorem Family.upLength_dvd_iff (f : Family G) (x : ∀ i, X i) (J : Set I) (hJ : IsUpperSet J)
    (t : ℕ) : f.upLength x J hJ ∣ t ↔ ∀ j ∈ J, (f.act^[t] x) j = x j := by
  rw [Family.upLength, ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt,
    ← f.restrict_iterate]
  exact ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun j => h j j.2⟩

/-- `f ^ t` fixes the coordinates `x j`, `j ≥ i`, if and only if `M_i * ℓ_i` divides `t`. -/
theorem Family.dvd_iff (f : Family G) (x : ∀ i, X i) (i : I) (t : ℕ) :
    f.aboveLength x i * f.localLength x i ∣ t ↔ ∀ j, i ≤ j → (f.act^[t] x) j = x j := by
  have key : ∀ r, f.localLength x i ∣ r ↔
      (f.act^[f.aboveLength x i * r] x) i = x i := by
    intro r
    rw [Family.iterate_apply, Family.cocycle_mul, Family.localLength, cycleLength,
      ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, Subgroup.coe_pow, Perm.coe_pow]
  constructor
  · intro h j hij
    rcases hij.eq_or_lt with rfl | hlt
    · obtain ⟨s, rfl⟩ := h
      rw [mul_assoc]
      exact (key _).1 (dvd_mul_right _ _)
    · exact (f.upLength_dvd_iff x _ (isUpperSet_Ioi i) t).1 ((dvd_mul_right _ _).trans h) j hlt
  · intro h
    obtain ⟨r, rfl⟩ : f.aboveLength x i ∣ t :=
      (f.upLength_dvd_iff x _ (isUpperSet_Ioi i) t).2 fun j hj => h j (le_of_lt hj)
    exact Nat.mul_dvd_mul_left _ ((key r).2 (h i le_rfl))

theorem Family.upLength_dvd_iff' (f : Family G) (x : ∀ i, X i) (J : Set I) (hJ : IsUpperSet J)
    (t : ℕ) : f.upLength x J hJ ∣ t ↔ ∀ j ∈ J, f.aboveLength x j * f.localLength x j ∣ t := by
  rw [f.upLength_dvd_iff]
  simp_rw [f.dvd_iff]
  exact ⟨fun h j hj l hl => h l (hJ hl hj), fun h j hj => h j hj j le_rfl⟩

/-- **Lemma 2.** Let `J` be an up-set and let `i ∉ J` be such that all elements above `i` lie in `J`.
Then `M_i ∣ L_J` and `L_{J ∪ {i}} = lcm(L_J, M_i * ℓ_i)`. (The condition `i ∉ J` is not needed.) -/
theorem Family.upLength_insert (f : Family G) (x : ∀ i, X i) (J : Set I) (hJ : IsUpperSet J) (i : I)
    (hi : Set.Ioi i ⊆ J) (hJi : IsUpperSet (insert i J)) :
    f.aboveLength x i ∣ f.upLength x J hJ ∧
      f.upLength x (insert i J) hJi =
        Nat.lcm (f.upLength x J hJ) (f.aboveLength x i * f.localLength x i) := by
  constructor
  · exact (f.upLength_dvd_iff x _ _ _).2 fun j hj =>
      (f.upLength_dvd_iff x J hJ _).1 dvd_rfl j (hi hj)
  · have key : ∀ t, f.upLength x (insert i J) hJi ∣ t ↔
        Nat.lcm (f.upLength x J hJ) (f.aboveLength x i * f.localLength x i) ∣ t := by
      intro t
      rw [f.upLength_dvd_iff', Nat.lcm_dvd_iff, f.upLength_dvd_iff' x J]
      simp [and_comm]
    exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)

section Lengths

variable [Fintype I] [∀ i, Finite (X i)]

theorem Family.upLength_pos (f : Family G) (x : ∀ i, X i) (J : Set I) (hJ : IsUpperSet J) :
    0 < f.upLength x J hJ := by
  refine minimalPeriod_pos_of_mem_periodicPts ?_
  exact (f.actOn_injective J hJ).mem_periodicPts _

omit [PartialOrder I] [Fintype I] in
theorem cycleLength_pos {i : I} (g : Perm (X i)) (x : X i) : 0 < cycleLength g x :=
  minimalPeriod_pos_of_mem_periodicPts (g.injective.mem_periodicPts x)

omit [Fintype I] in
theorem Family.localLength_pos (f : Family G) (x : ∀ i, X i) (i : I) : 0 < f.localLength x i :=
  cycleLength_pos _ _

/-- **Formula (2).** For an up-set `J` and a prime `p`, the exponent of `p` in `L_J` is the largest
sum of the exponents of `p` in the numbers `ℓ_j` along a chain contained in `J`. -/
theorem Family.factorization_upLength (f : Family G) (x : ∀ i, X i) (J : Finset I)
    (hJ : IsUpperSet (J : Set I)) (p : ℕ) :
    (f.upLength x J hJ).factorization p =
      chainMax (fun i => (f.localLength x i).factorization p) J := by
  classical
  have hN : ∀ i, f.aboveLength x i * f.localLength x i ≠ 0 := fun i =>
    (Nat.mul_pos (f.upLength_pos x _ _) (f.localLength_pos x i)).ne'
  have hl : ∀ (S : Set I) (hS : IsUpperSet S) (T : Finset I), (∀ j, j ∈ T ↔ j ∈ S) →
      (f.upLength x S hS).factorization p =
        T.sup fun j => (f.aboveLength x j * f.localLength x j).factorization p := by
    intro S hS T hT
    rw [← Finset.factorization_lcm fun j _ => hN j]
    congr 2
    refine Nat.dvd_antisymm ?_ ?_
    · rw [f.upLength_dvd_iff']
      exact fun j hj => Finset.dvd_lcm ((hT j).2 hj)
    · exact Finset.lcm_dvd fun j hj => (f.upLength_dvd_iff' x S hS _).1 dvd_rfl j ((hT j).1 hj)
  rw [hl _ hJ J fun j => by simp]
  refine sup_eq_chainMax _ _ (fun i => ?_) J hJ
  have hM : f.aboveLength x i ≠ 0 := (f.upLength_pos x _ _).ne'
  rw [Nat.factorization_mul hM (f.localLength_pos x i).ne',
    Finsupp.add_apply, add_comm]
  congr 1
  exact hl _ _ _ fun j => by simp

/-- The cycle through `x` has length `Λ(ℓ)`. -/
theorem Family.cycleLength_toPerm (f : Family G) (x : ∀ i, X i) :
    cycleLength f.toPerm x = chainProduct (f.localLength x) := by
  classical
  have e : cycleLength f.toPerm x =
      f.upLength x ((Finset.univ : Finset I) : Set I) (by simpa using isUpperSet_univ) := by
    have key : ∀ t, cycleLength f.toPerm x ∣ t ↔
        f.upLength x ((Finset.univ : Finset I) : Set I) (by simpa using isUpperSet_univ) ∣ t := by
      intro t
      rw [f.upLength_dvd_iff, cycleLength, ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt,
        IsFixedPt, funext_iff]
      simp
    exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)
  rw [e]
  exact eq_chainProduct (f.localLength_pos x) (f.upLength_pos x _ _) fun p _ =>
    f.factorization_upLength x _ _ p

end Lengths

/-! ### Independence of the cycle products -/

open scoped Classical in
/-- Replace the value of `f i` at the projection of `x` by the cycle product `h_i`. -/
def Family.twist (x : ∀ i, X i) (f : Family G) : Family G :=
  fun i y => if y = (fun j : Set.Ioi i => x j) then f.cycleProduct x i else f i y

theorem Family.twist_apply_self (x : ∀ i, X i) (f : Family G) (i : I) :
    f.twist x i (fun j => x j) = f.cycleProduct x i := by simp [Family.twist]

/-- The family can be recovered from its twist, from the top of `I` downwards. -/
theorem Family.twist_injective [Finite I] [∀ i, Finite (X i)] (x : ∀ i, X i) :
    Injective (Family.twist (G := G) x) := by
  classical
  intro f f' h
  funext i
  induction i using WellFoundedGT.induction with
  | _ i ih =>
    have hA : f.actOn (Set.Ioi i) (isUpperSet_Ioi i) = f'.actOn (Set.Ioi i) (isUpperSet_Ioi i) := by
      funext y j
      simp only [Family.actOn]
      rw [ih j j.2]
    have hne : ∀ y, y ≠ (fun j : Set.Ioi i => x j) → f i y = f' i y := by
      intro y hy
      have := congrFun (congrFun h i) y
      simpa [Family.twist, hy] using this
    have hM : f.aboveLength x i = f'.aboveLength x i := by
      simp only [Family.aboveLength, Family.upLength, hA]
    have hp : f.cycleProduct x i = f'.cycleProduct x i := by
      rw [← Family.twist_apply_self, ← Family.twist_apply_self, h]
    cases nonempty_fintype I
    obtain ⟨m, hm⟩ : ∃ m, f.aboveLength x i = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (f.upLength_pos x _ _).ne'
    have hc : ∀ n ≤ m, f.cocycle i (f.actOn (Set.Ioi i) (isUpperSet_Ioi i) fun j => x j) n =
        f'.cocycle i (f'.actOn (Set.Ioi i) (isUpperSet_Ioi i) fun j => x j) n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ihn =>
        intro hn
        rw [Family.cocycle, Family.cocycle, ihn (by omega), ← hA, hne]
        rw [← iterate_succ_apply]
        exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero n)
          (by change n + 1 < f.aboveLength x i; omega)
    rw [Family.cycleProduct, Family.cycleProduct, ← hM, hm, Family.cocycle_add,
      Family.cocycle_add] at hp
    simp only [iterate_one] at hp
    rw [hc m le_rfl] at hp
    have h0 := mul_left_cancel hp
    simp only [Family.cocycle, mul_one, iterate_zero, id] at h0
    funext y
    by_cases hy : y = fun j : Set.Ioi i => x j
    · rw [hy, h0]
    · exact hne y hy

/-- A surjective homomorphism of finite groups maps the uniform distribution to the uniform
distribution. -/
theorem card_preimage {A B : Type*} [Group A] [Group B] (φ : A →* B)
    (hφ : Surjective φ) (P : B → Prop) :
    Nat.card {a // P (φ a)} * Nat.card B = Nat.card A * Nat.card {b // P b} := by
  choose s hs using hφ
  rw [← Nat.card_prod, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun p => ⟨p.1.1 * (s p.2)⁻¹, ⟨φ p.1.1, p.1.2⟩⟩
      invFun := fun p => ⟨⟨p.1 * s ((φ p.1)⁻¹ * p.2.1), by simpa [hs] using p.2.2⟩,
        (φ p.1)⁻¹ * p.2.1⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨a, ha⟩, b⟩
    simp [hs]
  · rintro ⟨a, ⟨b, hb⟩⟩
    simp [hs]

/-- **Lemma 1.** For fixed `x` and a uniformly random family `f`, the cycle products `h_i` are
independent and `h_i` is uniform in `G i`: every property `P` of `(h_i)` holds with the same
probability as for a uniformly random element of `∏ i, G i`. -/
theorem card_cycleProduct [Finite I] [∀ i, Finite (X i)] (x : ∀ i, X i)
    (P : (∀ i, G i) → Prop) :
    Nat.card {f : Family G // P (f.cycleProduct x)} * Nat.card (∀ i, G i) =
      Nat.card (Family G) * Nat.card {t : ∀ i, G i // P t} := by
  let φ : Family G →* ∀ i, G i :=
    { toFun := fun f i => f i fun j => x j
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Surjective φ := fun t => ⟨fun i _ => t i, rfl⟩
  rw [← card_preimage φ hφ P]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (Family.twist_injective x))) fun f => ?_)
  have : φ (f.twist x) = f.cycleProduct x := funext fun i => f.twist_apply_self x i
  simp only [Equiv.ofBijective_apply, this]

end ParkerVectorsWreath
