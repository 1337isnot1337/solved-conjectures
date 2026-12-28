import Conjectures.WreathCycleIndex.Expansion
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.ZMod.Basic

/-!
# Parker vectors

For a permutation group `G` on a finite set, `parker G k` is the average over `g ∈ G` of the number of
points on `k`-cycles of `g`. By Parker's lemma this is the `k`-th entry of the Parker vector. It is
`M_τ(G)` for a cycle `τ` of length `k`, and Theorem 2 for a single cycle gives the Parker vector of a
generalised wreath product as a sum over families of divisors of `k`.

The cycle `τ` is `rot k`, the map `a ↦ a + 1` on `ZMod k`.
-/

open Equiv Function Finset
open scoped Pointwise

noncomputable section

namespace WreathCycleIndex

attribute [local instance] Fintype.ofFinite

/-- The cycle `a ↦ a + 1` on `ZMod k`. -/
def rot (k : ℕ) : Perm (ZMod k) := Equiv.addRight 1

theorem rot_pow (k n : ℕ) (a : ZMod k) : (rot k ^ n) a = a + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    change a + n + 1 = _
    push_cast; ring

/-- A permutation with one cycle. -/
theorem cyc_of_transitive {N : Type*} [Finite N] (σ : Perm N) (x : N) (h : ∀ y, σ.SameCycle x y) :
    cyc σ = Finsupp.single ⟨cycSize σ x, cycSize_pos σ x⟩ 1 := by
  rw [cyc, sum_eq_single (Quotient.mk _ x)]
  · rfl
  · intro c _ hc
    induction c using Quotient.inductionOn with | _ y => ?_
    exact absurd (Quotient.sound (h y).symm) hc
  · intro hn; exact absurd (mem_univ _) hn

variable {k : ℕ} [NeZero k]

instance : Finite (ZMod k) := Finite.of_equiv _ (ZMod.finEquiv k).toEquiv

theorem sameCycle_rot (a b : ZMod k) : (rot k).SameCycle a b := by
  refine ⟨((b - a).val : ℕ), ?_⟩
  rw [zpow_natCast, rot_pow, ZMod.natCast_zmod_val, add_sub_cancel]

theorem cycSize_rot (a : ZMod k) : cycSize (rot k) a = k := by
  refine Nat.dvd_right_iff_eq.1 fun m => ?_
  rw [← pow_eq_iff, rot_pow, add_eq_left, ZMod.natCast_eq_zero_iff]

theorem cyc_rot : cyc (rot k) = Finsupp.single ⟨k, Nat.pos_of_neZero k⟩ 1 := by
  rw [cyc_of_transitive (rot k) 0 (sameCycle_rot 0)]
  congr 1
  exact PNat.eq (cycSize_rot 0)

/-! ### The Parker vector -/

/-- The `k`-th entry of the **Parker vector**: the average over `g ∈ G` of the number of points that lie
on `k`-cycles of `g`. -/
def parker {X : Type*} [Finite X] (G : Subgroup (Perm X)) (k : ℕ) : ℚ :=
  (∑ g : G, (Nat.card {x // cycSize (g : Perm X) x = k} : ℚ)) / Nat.card G

/-- An equivariant injective map from the cycle `rot k` is determined by the image of `0`, which can be
any point on a `k`-cycle. -/
theorem card_eqMaps_rot {X : Type*} [Finite X] (g : Perm X) :
    Nat.card (EqMaps (rot k) g) = Nat.card {x // cycSize g x = k} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun u => ⟨u.1 0, (cycSize_map u.1 u.2 0).trans (cycSize_rot 0)⟩) ⟨?_, ?_⟩)
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    have h0 : u 0 = v 0 := congrArg Subtype.val h
    refine Subtype.ext (Embedding.ext fun a => ?_)
    obtain ⟨n, rfl⟩ := sameCycle_rot 0 a
    rw [sameCycle_map u hu, sameCycle_map v hv, h0]
  · rintro ⟨x, hx⟩
    let S : Finset (Cyc g) := {Quotient.mk _ x}
    have hc : cyc (rot k) = cyc (restrict g S) := by
      rw [cyc_rot, cyc_restrict, cycOf, sum_singleton]
      congr 1
      exact PNat.eq hx.symm
    obtain ⟨u, hu⟩ := exists_conj hc
    let n := u.symm ⟨x, mem_singleton_self _⟩
    refine ⟨⟨((Equiv.addRight n).trans u).toEmbedding.trans (Embedding.subtype _), fun a => ?_⟩,
      Subtype.ext ?_⟩
    · have h1 := congrArg Subtype.val (hu (a + n))
      refine Eq.trans ?_ h1
      change ((u (a + 1 + n) : Covered g S) : X) = u (a + n + 1)
      rw [add_right_comm]
    · change ((u (0 + n) : Covered g S) : X) = x
      rw [zero_add]
      exact congrArg Subtype.val (u.apply_symm_apply _)

/-- The Parker vector lists the numbers `M_τ(G)` for the cycles `τ`. -/
theorem parker_eq_fixedCount {X : Type*} [Finite X] (G : Subgroup (Perm X)) :
    parker G k = fixedCount G (rot k) := by
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h := sum_card_eqMaps G (rot k)
  simp_rw [card_eqMaps_rot] at h
  rw [parker, div_eq_iff hG, mul_comm (fixedCount _ _ : ℚ)]
  exact_mod_cast (sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans h

omit [NeZero k] in
/-- `P_k(G) = k * ∂Z(G)/∂s_k` at `s_1 = s_2 = ⋯ = 1`. -/
theorem parker_eq_deriv {X : Type*} [Finite X] (G : Subgroup (Perm X)) (k : ℕ+) :
    parker G k = k * MvPolynomial.eval (fun _ => 1) (MvPolynomial.pderiv k (cycleIndex G)) := by
  have : NeZero (k : ℕ) := ⟨k.ne_zero⟩
  rw [parker_eq_fixedCount, fixedCount_eq_numFixed,
    show cyc (rot (k : ℕ)) = Finsupp.single k 1 from cyc_rot, numFixed_eq_deriv, map_mul,
    MvPolynomial.eval_C, mixedDeriv, Finsupp.toMultiset_single, one_nsmul, Multiset.foldr_singleton,
    Finsupp.prod_single_index (by simp), pow_one]

/-! ### Invariant partitions of a cycle -/

/-- The partition of `ZMod k` is invariant under the rotation. -/
abbrev RotInv (r : Setoid (ZMod k)) : Prop := ∀ a b, r (rot k a) (rot k b) ↔ r a b

/-- The number of blocks of an invariant partition, given as the length of the cycle of the block of
`0`. -/
def period (r : Setoid (ZMod k)) (h : RotInv r) : ℕ := cycSize (quotPerm (rot k) r h) (Quotient.mk _ 0)

theorem RotInv.add {r : Setoid (ZMod k)} (h : RotInv r) (a b c : ZMod k) :
    r (a + c) (b + c) ↔ r a b := by
  have key : ∀ n : ℕ, r (a + n) (b + n) ↔ r a b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← h (a + n) (b + n)]
      change _ ↔ r (a + n + 1) (b + n + 1)
      push_cast
      rw [add_assoc, add_assoc]
  rw [← ZMod.natCast_zmod_val c]
  exact key _

theorem period_dvd_iff {r : Setoid (ZMod k)} (h : RotInv r) (n : ℕ) :
    period r h ∣ n ↔ r n 0 := by
  rw [period, ← pow_eq_iff, quotPerm_pow_mk, rot_pow, zero_add]
  exact Quotient.eq

theorem rel_iff_period {r : Setoid (ZMod k)} (h : RotInv r) (a b : ZMod k) :
    r a b ↔ period r h ∣ (a - b).val := by
  rw [period_dvd_iff, ZMod.natCast_zmod_val, ← h.add (a - b) 0 b, sub_add_cancel, zero_add]

theorem period_dvd {r : Setoid (ZMod k)} (h : RotInv r) : period r h ∣ k := by
  rw [period_dvd_iff, ZMod.natCast_self]

/-- Any block can be used to find the period. -/
theorem quotPerm_rot_pow_iff {r : Setoid (ZMod k)} (h : RotInv r) (b : Quotient r) (n : ℕ) :
    (quotPerm (rot k) r h ^ n) b = b ↔ period r h ∣ n := by
  induction b using Quotient.inductionOn with | _ a => ?_
  rw [quotPerm_pow_mk, rot_pow, period_dvd_iff, ← h.add n 0 a, zero_add, add_comm]
  exact Quotient.eq

/-- Refinement corresponds to divisibility. -/
theorem le_iff_period {r s : Setoid (ZMod k)} (hr : RotInv r) (hs : RotInv s) :
    r ≤ s ↔ period s hs ∣ period r hr := by
  constructor
  · intro h
    rw [period_dvd_iff]
    exact h ((period_dvd_iff hr _).1 dvd_rfl)
  · intro h a b hab
    rw [rel_iff_period hs]
    exact h.trans ((rel_iff_period hr a b).1 hab)

/-- The partition of `ZMod k` into residue classes modulo a divisor `d` of `k`. -/
def residues (d : ℕ) (hd : d ∣ k) : Setoid (ZMod k) := Setoid.ker (ZMod.castHom hd (ZMod d))

omit [NeZero k] in
theorem residues_rotInv (d : ℕ) (hd : d ∣ k) : RotInv (residues d hd) := fun a b => by
  change ZMod.castHom hd (ZMod d) (a + 1) = ZMod.castHom hd (ZMod d) (b + 1) ↔
    ZMod.castHom hd (ZMod d) a = ZMod.castHom hd (ZMod d) b
  rw [map_add, map_add, add_left_inj]

theorem period_residues (d : ℕ) (hd : d ∣ k) :
    period (residues d hd) (residues_rotInv d hd) = d := by
  refine Nat.dvd_right_iff_eq.1 fun n => ?_
  rw [period_dvd_iff]
  change ZMod.castHom hd (ZMod d) n = ZMod.castHom hd (ZMod d) 0 ↔ _
  rw [map_natCast, map_zero, ZMod.natCast_eq_zero_iff]

/-! ### The formula -/

variable {I : Type*} [PartialOrder I] [Finite I]

open scoped Classical in
/-- `e_i = lcm {d_j : j > i}`. -/
def lcmAbove (d : I → ℕ) (i : I) : ℕ := (univ.filter (i < ·)).lcm d

/-- The families of divisors of `k` in the formula for the Parker vector: `d_i ∣ k` and `e_i ∣ d_i` for
all `i`, and the least common multiple of all `d_i` is `k`. -/
abbrev DivisorFamilies (I : Type*) [PartialOrder I] [Finite I] (k : ℕ) :=
  {d : I → ℕ // (∀ i, d i ∣ k) ∧ (∀ i, lcmAbove d i ∣ d i) ∧ univ.lcm d = k}

instance : Finite (DivisorFamilies I k) :=
  Finite.of_injective (β := I → Fin (k + 1))
    (fun d i => ⟨d.1 i, Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_neZero k) (d.2.1 i))⟩)
    fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

theorem period_iInf {φ : I →o Setoid (ZMod k)} (h : Invariant (rot k) φ)
    (h' : RotInv (⨅ i, φ i)) : period _ h' = univ.lcm fun i => period (φ i) (h i) := by
  refine Nat.dvd_right_iff_eq.1 fun n => ?_
  rw [period_dvd_iff, iInf_rel, Finset.lcm_dvd_iff]
  simp [period_dvd_iff]

theorem period_above {φ : I →o Setoid (ZMod k)} (h : Invariant (rot k) φ) (i : I) :
    period _ (h.above i) = lcmAbove (fun i => period (φ i) (h i)) i := by
  refine Nat.dvd_right_iff_eq.1 fun n => ?_
  rw [period_dvd_iff, above_rel, lcmAbove, Finset.lcm_dvd_iff]
  simp [period_dvd_iff]

omit [NeZero k] [Finite I] in
theorem Invariant.iInf {φ : I →o Setoid (ZMod k)} (h : Invariant (rot k) φ) :
    RotInv (⨅ i, φ i) := fun a b => by
  rw [iInf_rel, iInf_rel]
  exact forall_congr' fun i => h i a b

theorem eq_bot_iff_period {r : Setoid (ZMod k)} (h : RotInv r) : r = ⊥ ↔ period r h = k := by
  constructor
  · rintro rfl
    refine Nat.dvd_antisymm (period_dvd h) ?_
    have h1 : ((period ⊥ h : ℕ) : ZMod k) = 0 := (period_dvd_iff h _).1 dvd_rfl
    exact (ZMod.natCast_eq_zero_iff _ _).1 h1
  · intro hk
    refine le_antisymm (fun a b hab => ?_) bot_le
    rw [rel_iff_period h, hk] at hab
    have h1 : (a - b).val = 0 := Nat.eq_zero_of_dvd_of_lt hab (ZMod.val_lt _)
    exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h1)

/-- The maps in Theorem 2 correspond to the families of divisors. -/
def divisorEquiv : InvariantMaps I (rot k) ≃ DivisorFamilies I k :=
  Equiv.ofBijective
    (fun φ => ⟨fun i => period (φ.1 i) (φ.2.1 i), fun i => period_dvd _, fun i => by
        rw [← period_above φ.2.1, ← le_iff_period]; exact le_above φ.1 i, by
        rw [← period_iInf φ.2.1 φ.2.1.iInf]; exact (eq_bot_iff_period _).1 φ.2.2⟩)
    ⟨fun φ ψ h => by
      have h1 : ∀ i, period (φ.1 i) (φ.2.1 i) = period (ψ.1 i) (ψ.2.1 i) := fun i =>
        congrFun (congrArg Subtype.val h) i
      refine Subtype.ext (OrderHom.ext _ _ (funext fun i => le_antisymm ?_ ?_))
      · rw [le_iff_period (φ.2.1 i) (ψ.2.1 i), h1]
      · rw [le_iff_period (ψ.2.1 i) (φ.2.1 i), h1], fun d => by
      let φ : I →o Setoid (ZMod k) :=
        { toFun := fun i => residues (d.1 i) (d.2.1 i)
          monotone' := fun i j hij => by
            rcases hij.eq_or_lt with rfl | hlt
            · exact le_rfl
            · rw [le_iff_period (residues_rotInv _ _) (residues_rotInv _ _), period_residues,
                period_residues]
              exact (Finset.dvd_lcm (by simpa using hlt)).trans (d.2.2.1 i) }
      have hφ : Invariant (rot k) φ := fun i => residues_rotInv _ _
      have hp : ∀ i, period (φ i) (hφ i) = d.1 i := fun i => period_residues _ _
      refine ⟨⟨φ, hφ, (eq_bot_iff_period hφ.iInf).2 ?_⟩, Subtype.ext (funext hp)⟩
      rw [period_iInf hφ, funext hp]
      exact d.2.2.2⟩

/-- For a single cycle, the permutations in Theorem 2 are single cycles. -/
theorem cyc_inducedPerm_rot {φ : I →o Setoid (ZMod k)} (h : Invariant (rot k) φ) (i : I)
    (B : Quotient (above φ i))
    (hpos : 0 < period (φ i) (h i) / lcmAbove (fun i => period (φ i) (h i)) i) :
    cyc (inducedPerm h i B) =
      Finsupp.single ⟨period (φ i) (h i) / lcmAbove (fun i => period (φ i) (h i)) i, hpos⟩ 1 := by
  have hed : lcmAbove (fun i => period (φ i) (h i)) i ∣ period (φ i) (h i) := by
    rw [← period_above h i, ← le_iff_period]; exact le_above φ i
  set d := period (φ i) (h i)
  have he : cycSize (blockPerm h i) B = lcmAbove (fun i => period (φ i) (h i)) i := by
    rw [← period_above h i]
    refine Nat.dvd_right_iff_eq.1 fun n => ?_
    rw [← pow_eq_iff, quotPerm_rot_pow_iff]
  set e := lcmAbove (fun i => period (φ i) (h i)) i
  have he0 : 0 < e := he ▸ cycSize_pos _ _
  induction B using Quotient.inductionOn with | _ a => ?_
  let b : Blocks φ i (Quotient.mk _ a) := ⟨Quotient.mk _ a, rfl⟩
  have hpow : ∀ (n : ℕ) (c : Blocks φ i (Quotient.mk _ a)),
      (((inducedPerm h i (Quotient.mk _ a)) ^ n) c : Quotient (φ i)) =
        (quotPerm (rot k) (φ i) (h i) ^ (e * n)) c := by
    intro n c
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, Nat.mul_succ, add_comm, pow_add, Perm.mul_apply, ← ih, ← he]
      rfl
  have ht : ∀ c, (inducedPerm h i (Quotient.mk _ a)).SameCycle b c := by
    rintro ⟨c, hc⟩
    induction c using Quotient.inductionOn with | _ a' => ?_
    have h1 : above φ i a' a := Quotient.exact hc
    rw [rel_iff_period (h.above i), period_above h i] at h1
    obtain ⟨n, hn⟩ := h1
    refine ⟨(n : ℕ), Subtype.ext ?_⟩
    rw [zpow_natCast, hpow, ← hn]
    change (quotPerm (rot k) (φ i) (h i) ^ (a' - a).val) (Quotient.mk _ a) = Quotient.mk _ a'
    rw [quotPerm_pow_mk, rot_pow, ZMod.natCast_zmod_val, add_sub_cancel]
  rw [cyc_of_transitive _ b ht]
  congr 1
  refine PNat.eq ?_
  change cycSize _ b = d / e
  refine Nat.dvd_right_iff_eq.1 fun n => ?_
  rw [← pow_eq_iff, Subtype.ext_iff, hpow, quotPerm_rot_pow_iff, Nat.div_dvd_iff_dvd_mul hed he0]

/-- **The Parker vector of a generalised wreath product.** For finite sets `X i` and `k ≥ 1`,
`P_k(W) = ∑ ∏ i, P_{d_i / e_i}(G i)`, where the sum runs over all families of divisors `d_i` of `k` with
`e_i = lcm {d_j : j > i} ∣ d_i` for all `i` and `lcm {d_i} = k`. -/
theorem parker_genWreath {X : I → Type*} [∀ i, Nonempty (X i)] [∀ i, Finite (X i)]
    (G : ∀ i, Subgroup (Perm (X i))) :
    parker (genWreath G) k =
      ∑ d : DivisorFamilies I k, ∏ i, parker (G i) (d.1 i / lcmAbove d.1 i) := by
  rw [parker_eq_fixedCount, fixedCount_genWreath (fun i => isOligomorphic_of_finite (G i)) (rot k)
    (fun _ _ O => O.out) (fun _ _ O => Quotient.out_eq O), Nat.cast_sum]
  refine Fintype.sum_equiv divisorEquiv _ _ fun φ => ?_
  rw [Nat.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  have hO : ∀ O O' : Cyc (blockPerm φ.2.1 i), O = O' := fun O O' => by
    induction O using Quotient.inductionOn with | _ B => ?_
    induction O' using Quotient.inductionOn with | _ B' => ?_
    induction B using Quotient.inductionOn with | _ a => ?_
    induction B' using Quotient.inductionOn with | _ a' => ?_
    refine Quotient.sound ⟨((a' - a).val : ℕ), ?_⟩
    rw [zpow_natCast, quotPerm_pow_mk, rot_pow, ZMod.natCast_zmod_val, add_sub_cancel]
  let O₀ : Cyc (blockPerm φ.2.1 i) := Quotient.mk _ (Quotient.mk _ 0)
  rw [prod_eq_single O₀ (fun O _ hne => absurd (hO _ _) hne) fun hn => absurd (mem_univ _) hn]
  change _ = parker (G i) (period (φ.1 i) (φ.2.1 i) /
    lcmAbove (fun i => period (φ.1 i) (φ.2.1 i)) i)
  have hpos : 0 < period (φ.1 i) (φ.2.1 i) / lcmAbove (fun i => period (φ.1 i) (φ.2.1 i)) i := by
    have h1 : lcmAbove (fun i => period (φ.1 i) (φ.2.1 i)) i ∣ period (φ.1 i) (φ.2.1 i) := by
      rw [← period_above φ.2.1 i, ← le_iff_period]; exact le_above φ.1 i
    exact Nat.div_pos (Nat.le_of_dvd (cycSize_pos _ _) h1)
      (Nat.pos_of_dvd_of_pos h1 (cycSize_pos _ _))
  have : NeZero (period (φ.1 i) (φ.2.1 i) / lcmAbove (fun i => period (φ.1 i) (φ.2.1 i)) i) :=
    ⟨hpos.ne'⟩
  rw [parker_eq_fixedCount, fixedCount_eq (G i) ((cyc_inducedPerm_rot φ.2.1 i _ hpos).trans cyc_rot.symm)]

end WreathCycleIndex
