import Conjectures.PolynomialRemovalThresholdsDense.Arcs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Extendable partial colourings

The first part of the proof of Theorem 2: a bounded set of vertices is coloured so that the
colouring still extends to every small set, and so that no small extension restricts the colours of
the other vertices much further. This gives the property (4) of the written proof.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

variable {V : Type*} {p q : ℕ} [NeZero p]

/-- `φ` is a homomorphism from `G[S]` to `K_{p/q}`. (Values outside `S` play no role.) -/
def IsPartial (G : SimpleGraph V) (q : ℕ) (S : Set V) (φ : V → ZMod p) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (circularClique p q).Adj (φ u) (φ v)

/-- `φ` extends from `S` to a homomorphism on `S ∪ W` for all `W` with at most `k` elements. -/
def Extendable (G : SimpleGraph V) (q k : ℕ) (S : Set V) (φ : V → ZMod p) : Prop :=
  ∀ U : Finset V, U.card ≤ k → ∃ φ' : V → ZMod p, (∀ v ∈ S, φ' v = φ v) ∧
    IsPartial G q (S ∪ U) φ'

/-- The numbers `K_i`. -/
def extNumber (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (p + 1) + p ^ (p + 1) * extNumber p i

theorem extNumber_mono (p : ℕ) [NeZero p] : Monotone (extNumber p) := by
  have hp : 0 < p := NeZero.pos p
  refine monotone_nat_of_le_succ fun i => ?_
  rw [extNumber]
  exact (Nat.le_mul_of_pos_left _ (pow_pos hp _)).trans (Nat.le_add_left _ _)

theorem Extendable.mono {G : SimpleGraph V} {k k' : ℕ} (h : k ≤ k') {S : Set V} {φ : V → ZMod p}
    (hφ : Extendable G q k' S φ) : Extendable G q k S φ := fun U hU => hφ U (hU.trans h)

/-- Property (3) of the written proof. -/
theorem Extendable.step {G : SimpleGraph V} {i : ℕ} {S : Set V} {φ : V → ZMod p}
    (hφ : Extendable G q (extNumber p (i + 1)) S φ) (U : Finset V) (hU : U.card ≤ p + 1) :
    ∃ φ' : V → ZMod p, (∀ v ∈ S, φ' v = φ v) ∧
      Extendable G q (extNumber p i) (S ∪ U) φ' := by
  classical
  by_contra hne
  push Not at hne
  let e : (U → ZMod p) → V → ZMod p := fun f v =>
    if v ∈ S then φ v else if h : v ∈ U then f ⟨v, h⟩ else 0
  have he : ∀ f, ∀ v ∈ S, e f v = φ v := fun f v hv => by simp [e, hv]
  have h1 : ∀ f, ∃ T : Finset V, T.card ≤ extNumber p i ∧ ∀ φ' : V → ZMod p,
      (∀ v ∈ S ∪ U, φ' v = e f v) → ¬ IsPartial G q (S ∪ U ∪ T) φ' := by
    intro f
    have := hne (e f) (he f)
    unfold Extendable at this
    push Not at this
    obtain ⟨T, hT, h⟩ := this
    exact ⟨T, hT, h⟩
  choose T hT1 hT2 using h1
  have hcard : (U ∪ univ.biUnion T).card ≤ extNumber p (i + 1) := by
    refine (card_union_le _ _).trans (Nat.add_le_add hU ?_)
    refine (card_biUnion_le_card_mul _ _ _ fun f _ => hT1 f).trans (Nat.mul_le_mul_right _ ?_)
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]
    exact Nat.pow_le_pow_right (NeZero.pos p) hU
  obtain ⟨φ', h1, h2⟩ := hφ _ hcard
  refine hT2 (fun u => φ' u) φ' (fun v hv => ?_) fun u hu v hv => h2 u ?_ v ?_
  · by_cases hS : v ∈ S
    · exact (h1 v hS).trans (he (fun u => φ' u) v hS).symm
    · have hvU : v ∈ U := by simpa [hS] using hv
      simp [e, hS, hvU]
  all_goals
    simp only [Set.mem_union, mem_coe, mem_union, mem_biUnion, mem_univ, true_and] at *
    tauto

variable [Fintype V]

/-- The hull of the colours of the coloured neighbours of `v`. -/
def nbrHull (G : SimpleGraph V) (q : ℕ) (S : Set V) (φ : V → ZMod p) (v : V) : Set (ZMod p) :=
  hull q (φ '' {u | u ∈ S ∧ G.Adj v u})

/-- `n Φ(S, φ)`: the sum of the sizes of the hulls. -/
noncomputable def potential (G : SimpleGraph V) (q : ℕ) (S : Set V) (φ : V → ZMod p) : ℕ :=
  ∑ v, (nbrHull G q S φ v).ncard

omit [Fintype V] in
/-- If `φ` extends to every further vertex, the coloured neighbours of `v` have a common
neighbour in `K_{p/q}`. -/
theorem Extendable.comNbr_nonempty {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) {S : Set V}
    {φ : V → ZMod p} (h : Extendable G q k S φ) (v : V) :
    (comNbr q (φ '' {u | u ∈ S ∧ G.Adj v u})).Nonempty := by
  obtain ⟨φ', h1, h2⟩ := h {v} (by simpa using hk)
  refine ⟨φ' v, ?_⟩
  rintro _ ⟨u, ⟨hu, hvu⟩, rfl⟩
  rw [← h1 u hu]
  exact h2 v (by simp) u (by simp [hu]) hvu

theorem Extendable.potential_le {G : SimpleGraph V} (hq : 0 < q) (hpq : 2 * q < p) {k : ℕ}
    (hk : 1 ≤ k) {S : Set V} {φ : V → ZMod p} (h : Extendable G q k S φ) :
    potential G q S φ ≤ (p - 2 * q + 1) * Fintype.card V := by
  refine (sum_le_card_nsmul univ _ (p - 2 * q + 1) fun v _ =>
    card_hull_le hq hpq (h.comNbr_nonempty hk v)).trans ?_
  rw [card_univ, smul_eq_mul, mul_comm]

omit [Fintype V] in
theorem nbrHull_mono {G : SimpleGraph V} {S S' : Set V} {φ φ' : V → ZMod p} (hS : S ⊆ S')
    (h : ∀ v ∈ S, φ' v = φ v) (v : V) : nbrHull G q S φ v ⊆ nbrHull G q S' φ' v := by
  refine hull_mono ?_
  rintro _ ⟨u, ⟨hu, hvu⟩, rfl⟩
  exact ⟨u, ⟨hS hu, hvu⟩, h u hu⟩

/-- The number of vertices whose hull grows is at most the growth of the potential. -/
theorem card_grow_le {G : SimpleGraph V} {S S' : Set V} {φ φ' : V → ZMod p} (hS : S ⊆ S')
    (h : ∀ v ∈ S, φ' v = φ v) (P : V → Prop) [DecidablePred P]
    (hP : ∀ v, P v → ∃ x ∈ nbrHull G q S' φ' v, x ∉ nbrHull G q S φ v) :
    (univ.filter P).card + potential G q S φ ≤ potential G q S' φ' := by
  rw [card_filter, potential, potential, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have h1 := nbrHull_mono (G := G) (q := q) hS h v
  split_ifs with hv
  · obtain ⟨x, hx, hx'⟩ := hP v hv
    rw [add_comm]
    exact Set.ncard_lt_ncard (Set.ssubset_iff_exists.2 ⟨h1, x, hx, hx'⟩) (Set.toFinite _)
  · rw [zero_add]
    exact Set.ncard_le_ncard h1 (Set.toFinite _)

/-- Property (4) of the written proof, for the partial colouring `(S, φ)`. -/
def Saturated (G : SimpleGraph V) (q : ℕ) (η : ℝ) (S : Set V) (φ : V → ZMod p) : Prop :=
  ∀ U : Finset V, U.card ≤ p + 1 → ∃ φ' : V → ZMod p, (∀ v ∈ S, φ' v = φ v) ∧
    Extendable G q (extNumber p 1) (S ∪ U) φ' ∧
    (potential G q (S ∪ U) φ' : ℝ) < potential G q S φ + η * Fintype.card V

theorem exists_saturated_aux {G : SimpleGraph V} (hq : 0 < q) (hpq : 2 * q < p) {η : ℝ} (t : ℕ) :
    ∀ (S : Set V) (φ : V → ZMod p), Extendable G q (extNumber p (t + 2)) S φ →
      ((p - 2 * q + 1 : ℕ) : ℝ) * Fintype.card V <
        potential G q S φ + (t + 1) * (η * Fintype.card V) →
      ∃ (S : Set V) (φ : V → ZMod p), Extendable G q (extNumber p 1) S φ ∧
        Saturated G q η S φ := by
  have hK : 1 ≤ extNumber p 1 := by rw [extNumber]; omega
  induction t with
  | zero =>
    intro S φ h1 h2
    refine ⟨S, φ, h1.mono (extNumber_mono p (by omega)), fun U hU => ?_⟩
    obtain ⟨φ', h3, h4⟩ := h1.step U hU
    refine ⟨φ', h3, h4, ?_⟩
    have h5 : (potential G q (S ∪ U) φ' : ℝ) ≤ ((p - 2 * q + 1 : ℕ) : ℝ) * Fintype.card V := by
      exact_mod_cast h4.potential_le hq hpq hK
    push_cast at h2 h5 ⊢
    linarith
  | succ t ih =>
    intro S φ h1 h2
    by_cases hsat : Saturated G q η S φ
    · exact ⟨S, φ, h1.mono (extNumber_mono p (by omega)), hsat⟩
    unfold Saturated at hsat
    push Not at hsat
    obtain ⟨U, hU, h3⟩ := hsat
    obtain ⟨φ', h4, h5⟩ := h1.step U hU
    refine ih (S ∪ U) φ' h5 ?_
    have h6 := h3 φ' h4 (h5.mono (extNumber_mono p (by omega)))
    push_cast at h2 ⊢
    linarith

/-- There is a partial colouring with property (4). -/
theorem exists_saturated [Nonempty V] {G : SimpleGraph V} (hq : 0 < q) (hpq : 2 * q < p) {η : ℝ}
    (hη : 0 < η)
    (h : ∀ U : Finset V, U.card ≤ extNumber p (⌊((p - 2 * q + 1 : ℕ) : ℝ) / η⌋₊ + 2) →
      ∃ φ : V → ZMod p, IsPartial G q (U : Set V) φ) :
    ∃ (S : Set V) (φ : V → ZMod p), Extendable G q (extNumber p 1) S φ ∧
      Saturated G q η S φ := by
  refine exists_saturated_aux hq hpq ⌊((p - 2 * q + 1 : ℕ) : ℝ) / η⌋₊ ∅ (fun _ => 0)
    (fun U hU => ?_) ?_
  · obtain ⟨φ, hφ⟩ := h U hU
    exact ⟨φ, fun v hv => absurd hv (Set.notMem_empty v), by rwa [Set.empty_union]⟩
  · have h1 := Nat.lt_floor_add_one (((p - 2 * q + 1 : ℕ) : ℝ) / η)
    rw [div_lt_iff₀ hη] at h1
    have h2 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have h3 := mul_lt_mul_of_pos_right h1 h2
    have h4 : (0 : ℝ) ≤ potential G q (∅ : Set V) fun _ => (0 : ZMod p) := Nat.cast_nonneg _
    rw [mul_assoc] at h3
    linarith

end PolynomialRemovalThresholdsDense
