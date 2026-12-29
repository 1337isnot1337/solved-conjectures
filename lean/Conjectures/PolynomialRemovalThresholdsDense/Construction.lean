import Conjectures.PolynomialRemovalThresholdsDense.Density
import Conjectures.PolynomialRemovalThresholdsDense.Tight
import Conjectures.PolynomialRemovalThresholdsDense.Behrend
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# The construction for the lower bound

The graphs `J` and `G` of Section 3 of the written proof. In place of an arbitrary share `α` of the
vertices of `J` we take `N` sets `B_t`, each of the size of `J`. A vertex of `G` is a pair of an
element of `V(J)` and an element of `Option (Fin N)`: `none` marks `J` itself and `some t` marks
`B_t`. We prove (J1), (J2), the degree bound and the bound for the number of copies of `H`.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

variable {W Z : Type*}

/-- Adjacency in `J`: the edges of the copies `H_{a,s}`. -/
def JAdj (H : SimpleGraph W) (lam : Z → W → ℕ) (X : Finset ℕ) {M : ℕ}
    (x y : W × (Z → Fin M)) : Prop :=
  H.Adj x.1 y.1 ∧ ∃ a s : Z → ℕ, (∀ ζ, s ζ ∈ X) ∧
    ∀ ζ, (x.2 ζ : ℕ) = a ζ + lam ζ x.1 * s ζ ∧ (y.2 ζ : ℕ) = a ζ + lam ζ y.1 * s ζ

/-- The position of a vertex of `G` on the circle. -/
noncomputable def pos {P : Type*} (θ : W → UnitAddCircle) {N : ℕ} :
    (W × P) × Option (Fin N) → UnitAddCircle
  | (x, none) => θ x.1
  | (_, some t) => (((t : ℕ) : ℝ) / N : ℝ)

/-- The graph `G`. -/
def host (H : SimpleGraph W) (r : ℝ) (θ : W → UnitAddCircle) (lam : Z → W → ℕ) (X : Finset ℕ)
    (M N : ℕ) (hr : 0 < r) : SimpleGraph ((W × (Z → Fin M)) × Option (Fin N)) where
  Adj x y := (x.2 = none ∧ y.2 = none ∧ JAdj H lam X x.1 y.1) ∨
    (¬ (x.2 = none ∧ y.2 = none) ∧ 1 / r < ‖pos θ y - pos θ x‖)
  symm.symm x y := by
    rintro (⟨h1, h2, h3, a, s, h4, h5⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨h2, h1, h3.symm, a, s, h4, fun ζ => (h5 ζ).symm⟩
    · exact .inr ⟨fun h => h1 h.symm, by rwa [norm_sub_rev]⟩
  loopless.irrefl x := by
    rintro (⟨-, -, h, -⟩ | ⟨-, h⟩)
    · exact h.ne rfl
    · rw [sub_self, norm_zero] at h
      exact absurd h (not_lt.2 (by positivity))

/-! ## Minimum degree -/

/-- A closed arc of length `2/r` contains at most `2N/r + 1` of the points `t/N`. -/
theorem card_arc_le {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N) (x : UnitAddCircle) :
    ((univ.filter fun t : Fin N => ‖(((t : ℕ) : ℝ) / N : ℝ) - x‖ ≤ 1 / r).card : ℝ) ≤
      2 * N / r + 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let f : Fin N → ℤ := fun t => (t : ℕ) - N * round (((t : ℕ) : ℝ) / N - rep x)
  have hf : Function.Injective f := by
    intro s t h
    have h1 := congrArg (· % (N : ℤ)) h
    simp only [f, Int.sub_mul_emod_self_left] at h1
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast s.2),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast t.2)] at h1
    exact Fin.ext (by exact_mod_cast h1)
  set A := N * rep x - N / r
  set B := N * rep x + N / r
  have hsub : (univ.filter fun t : Fin N => ‖(((t : ℕ) : ℝ) / N : ℝ) - x‖ ≤ 1 / r).image f ⊆
      Icc ⌈A⌉ ⌊B⌋ := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
    have h1 := (mem_filter.1 ht).2
    rw [← coe_rep x, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, abs_le] at h1
    set k := round (((t : ℕ) : ℝ) / N - rep x) with hk
    have h2 : ((t : ℕ) : ℝ) = N * (((t : ℕ) : ℝ) / N) := by field_simp
    have h3 : (N : ℝ) / r = N * (1 / r) := by ring
    have h4 : ((f t : ℤ) : ℝ) = N * (((t : ℕ) : ℝ) / N) - N * k := by
      rw [← h2]
      simp [f, hk]
    rw [mem_Icc, Int.ceil_le, Int.le_floor, h4]
    constructor
    · have := mul_le_mul_of_nonneg_left h1.1 hN'.le
      simp only [A]; rw [h3]; linarith
    · have := mul_le_mul_of_nonneg_left h1.2 hN'.le
      simp only [B]; rw [h3]; linarith
  have h5 := card_le_card hsub
  rw [card_image_of_injective _ hf, Int.card_Icc] at h5
  have h6 : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℝ) ≤ 2 * N / r + 1 := by
    have e : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℝ) = (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℤ) : ℝ) := by
      push_cast; rfl
    have hAB : B - A = 2 * N / r := by simp only [A, B]; ring
    rw [e, Int.toNat_eq_max, Int.cast_max, max_le_iff]
    refine ⟨?_, by rw [Int.cast_zero]; positivity⟩
    push_cast
    linarith [Int.floor_le B, Int.le_ceil A]
  exact (by exact_mod_cast h5 : _ ≤ _).trans h6

variable [Fintype W] [Fintype Z] {H : SimpleGraph W} {r : ℝ} {θ : W → UnitAddCircle}
  {lam : Z → W → ℕ} {X : Finset ℕ} {M N : ℕ}

open Classical in
theorem host_degree (hr : 0 < r) (hN : 0 < N) (x : (W × (Z → Fin M)) × Option (Fin N)) :
    (Fintype.card (W × (Z → Fin M)) : ℝ) * (N - (2 * N / r + 1)) ≤
      (host H r θ lam X M N hr).degree x := by
  let S : Finset (Fin N) := univ.filter fun t => ¬ ‖(((t : ℕ) : ℝ) / N : ℝ) - pos θ x‖ ≤ 1 / r
  have hS : (N : ℝ) - (2 * N / r + 1) ≤ S.card := by
    have h1 := card_arc_le hr hN (pos θ x)
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (fun t => ‖(((t : ℕ) : ℝ) / N : ℝ) - pos θ x‖ ≤ 1 / r)
    rw [card_univ, Fintype.card_fin] at h2
    have h3 : ((univ.filter fun t : Fin N => ‖(((t : ℕ) : ℝ) / N : ℝ) - pos θ x‖ ≤ 1 / r).card : ℝ)
      + S.card = N := by exact_mod_cast h2
    linarith
  have hsub : (univ ×ˢ S.map .some : Finset ((W × (Z → Fin M)) × Option (Fin N))) ⊆
      (host H r θ lam X M N hr).neighborFinset x := by
    rintro ⟨p, o⟩ h
    simp only [mem_product, mem_univ, true_and, mem_map, Function.Embedding.some_apply] at h
    obtain ⟨t, ht, rfl⟩ := h
    rw [mem_neighborFinset]
    exact .inr ⟨by simp, not_le.1 (mem_filter.1 ht).2⟩
  have h := card_le_card hsub
  rw [card_product, card_map, card_univ, card_neighborFinset_eq_degree] at h
  calc _ ≤ (Fintype.card (W × (Z → Fin M)) : ℝ) * S.card := by gcongr
    _ ≤ _ := by exact_mod_cast h

/-! ## Edge-disjoint copies -/

/-- (J1) The copies `H_{a,s}` are pairwise edge-disjoint. -/
theorem host_disjointCopies (hr : 0 < r) {m : ℕ} (hX : X ⊆ Icc 1 m)
    (hlam : ∀ ζ, Function.Injective (lam ζ)) (hlam1 : ∀ ζ v, lam ζ v ≤ Fintype.card W)
    (hM : M = (Fintype.card W + 1) * m + 1) (hE : ∃ u v, H.Adj u v) :
    HasDisjointCopies H (host H r θ lam X M N hr) (((m * X.card) ^ Fintype.card Z : ℕ) : ℝ) := by
  classical
  have hlt : ∀ (a : Z → Fin m) (s : Z → X) v ζ, (a ζ : ℕ) + lam ζ v * s ζ < M := by
    intro a s v ζ
    have h1 := (a ζ).2
    have h2 := (mem_Icc.1 (hX (s ζ).2)).2
    have h3 := Nat.mul_le_mul (hlam1 ζ v) h2
    rw [hM, add_mul]
    omega
  let F : (Z → Fin m) × (Z → X) → Copy H (host H r θ lam X M N hr) := fun p =>
    Hom.toCopy ⟨fun v => ((v, fun ζ => ⟨(p.1 ζ : ℕ) + lam ζ v * p.2 ζ, hlt p.1 p.2 v ζ⟩), none),
      fun {u v} h => .inl ⟨rfl, rfl, h, fun ζ => p.1 ζ, fun ζ => p.2 ζ, fun ζ => (p.2 ζ).2,
        fun ζ => ⟨rfl, rfl⟩⟩⟩ fun u v h => (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).1
  have hF : ∀ p v, F p v =
    ((v, fun ζ => ⟨(p.1 ζ : ℕ) + lam ζ v * p.2 ζ, hlt p.1 p.2 v ζ⟩), none) := fun p v => rfl
  have key : ∀ p q u v, u ≠ v → F p u = F q u → F p v = F q v → p = q := by
    intro p q u v huv h1 h2
    rw [hF, hF] at h1 h2
    have e1 := (Prod.ext_iff.1 (Prod.ext_iff.1 h1).1).2
    have e2 := (Prod.ext_iff.1 (Prod.ext_iff.1 h2).1).2
    have e : ∀ ζ, p.1 ζ = q.1 ζ ∧ p.2 ζ = q.2 ζ := by
      intro ζ
      have f1 := congrArg Fin.val (congrFun e1 ζ)
      have f2 := congrArg Fin.val (congrFun e2 ζ)
      simp only at f1 f2
      have hne : (lam ζ u : ℤ) - lam ζ v ≠ 0 := fun h => huv (hlam ζ (by omega))
      have f1' : ((p.1 ζ : ℕ) : ℤ) + lam ζ u * (p.2 ζ : ℕ) = (q.1 ζ : ℕ) + lam ζ u * (q.2 ζ : ℕ) := by
        exact_mod_cast f1
      have f2' : ((p.1 ζ : ℕ) : ℤ) + lam ζ v * (p.2 ζ : ℕ) = (q.1 ζ : ℕ) + lam ζ v * (q.2 ζ : ℕ) := by
        exact_mod_cast f2
      have f3 : ((lam ζ u : ℤ) - lam ζ v) * (((p.2 ζ : ℕ) : ℤ) - (q.2 ζ : ℕ)) = 0 := by
        linear_combination f1' - f2'
      have f4 := (mul_eq_zero.1 f3).resolve_left hne
      have f5 : ((p.2 ζ : ℕ) : ℤ) = (q.2 ζ : ℕ) := by omega
      rw [f5] at f1'
      exact ⟨Fin.ext (by omega), Subtype.ext (by omega)⟩
    exact Prod.ext (funext fun ζ => (e ζ).1) (funext fun ζ => (e ζ).2)
  have hdis : ∀ p q, p ≠ q → Disjoint (copyEdges (F p)) (copyEdges (F q)) := by
    intro p q hpq
    rw [Set.disjoint_left]
    rintro _ ⟨e, he, rfl⟩ ⟨e', he', h⟩
    induction e with | _ u v => ?_
    induction e' with | _ u' v' => ?_
    have fst : ∀ {p q u v}, F p u = F q v → u = v := fun h =>
      (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).1
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
    have huv : u ≠ v := (show H.Adj u v from he).ne
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl := fst h1
      obtain rfl := fst h2
      exact hpq (key p q _ _ huv h1.symm h2.symm)
    · obtain rfl := fst h1
      obtain rfl := fst h2
      exact hpq (key p q _ _ huv h2.symm h1.symm)
  have hinj : Function.Injective F := by
    intro p q h
    by_contra hpq
    obtain ⟨u, v, huv⟩ := hE
    have := hdis p q hpq
    rw [h, disjoint_self] at this
    exact Set.notMem_empty _ (this ▸ ⟨s(u, v), huv, rfl⟩ : Sym2.map (F q) s(u, v) ∈ (⊥ : Set _))
  refine ⟨univ.image F, ?_, ?_⟩
  · rw [coe_image]
    rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hne
    exact hdis p q fun h => hne (h ▸ rfl)
  · rw [card_image_of_injective _ hinj, card_univ]
    simp [mul_pow]

/-! ## Few cycles -/

/-- The tuples of (J2): closed walks of `J` of length `g` over the cycle `c`. -/
def CycTuple (H : SimpleGraph W) (lam : Z → W → ℕ) (X : Finset ℕ) {M : ℕ} (c : ℕ → W) (g : ℕ)
    (y : ℕ → Z → Fin M) : Prop :=
  ∀ i < g, JAdj H lam X (c i, y i) (c (i + 1), y (i + 1))

omit [Fintype W] [Fintype Z] in
/-- In the coordinate of the cycle `c` a closed walk is an arithmetic progression. -/
theorem cycTuple_coord {h : ℕ} (hX : MeanFree h X) {c : ℕ → W} {g : ℕ} (hg : 3 ≤ g) (hgh : g ≤ h)
    {ζ : Z} (hc : c g = c 0) (hl : ∀ i < g, lam ζ (c i) = i + 1) {y : ℕ → Z → Fin M}
    (hy0 : y g = y 0) (hy : CycTuple H lam X c g y) :
    ∃ s : ℕ, ∀ i < g, (y i ζ : ℕ) = y 0 ζ + i * s := by
  have h1 : ∀ i : Fin (g - 1), ∃ x ∈ X, (y (i + 1) ζ : ℕ) = y i ζ + x := by
    intro i
    obtain ⟨-, a, s, hs, h⟩ := hy i (by omega)
    refine ⟨s ζ, hs ζ, ?_⟩
    have := h ζ
    simp only at this
    rw [hl i (by omega), hl (i + 1) (by omega)] at this
    rw [this.1, this.2]
    ring
  choose x hx hx' using h1
  obtain ⟨-, a, s, hs, hlast⟩ := hy (g - 1) (by omega)
  have h2 := hlast ζ
  simp only at h2
  rw [Nat.sub_add_cancel (by omega), hc, hy0, hl 0 (by omega), hl (g - 1) (by omega)] at h2
  have h3 : (y (g - 1) ζ : ℕ) = y 0 ζ + (g - 1) * s ζ := by
    rw [h2.1, h2.2]; ring
  have h4 : ∀ i ≤ g - 1, (y i ζ : ℕ) = y 0 ζ + ∑ j ∈ univ.filter fun j : Fin (g - 1) => (j : ℕ) < i,
      x j := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [hx' ⟨i, by omega⟩, ih (by omega), add_assoc]
      congr 1
      have : (univ.filter fun j : Fin (g - 1) => (j : ℕ) < i + 1) =
          insert ⟨i, by omega⟩ (univ.filter fun j : Fin (g - 1) => (j : ℕ) < i) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [this, sum_insert (by simp), add_comm]
  have h5 : ∑ j, x j = (g - 1) * s ζ := by
    have := h4 (g - 1) le_rfl
    rw [h3, filter_true_of_mem fun j _ => j.2] at this
    omega
  have h6 := hX (g - 1) (fun _ => 1) x (s ζ) (fun _ => one_pos) (by simp; omega) hx (hs ζ)
    (by simpa using h5)
  refine ⟨s ζ, fun i hi => ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    rw [hx' ⟨i, by omega⟩, ih (by omega), h6]
    ring

omit [Fintype W] in
open Classical in
/-- (J2) There are at most `M^{gk - 1}` such tuples; here the bound is multiplied by `M`. -/
theorem card_cycTuple {h : ℕ} (hX : MeanFree h X) {c : ℕ → W} {g : ℕ} (hg : 3 ≤ g) (hgh : g ≤ h)
    {ζ : Z} (hc : c g = c 0) (hl : ∀ i < g, lam ζ (c i) = i + 1) (hM : 0 < M) :
    (univ.filter fun y : Fin g → Z → Fin M => ∃ y' : ℕ → Z → Fin M, y' g = y' 0 ∧
      CycTuple H lam X c g y' ∧ ∀ i : Fin g, y i = y' i).card * M ≤ M ^ (g * Fintype.card Z) := by
  set T := univ.filter fun y : Fin g → Z → Fin M => ∃ y' : ℕ → Z → Fin M, y' g = y' 0 ∧
      CycTuple H lam X c g y' ∧ ∀ i : Fin g, y i = y' i with hT
  let F : (Fin g → Z → Fin M) → (Fin M × Fin M) × (Fin g → {ζ' // ζ' ≠ ζ} → Fin M) := fun y =>
    ((y ⟨0, by omega⟩ ζ, y ⟨1, by omega⟩ ζ), fun i ζ' => y i ζ')
  have hF : Set.InjOn F T := by
    intro y hy z hz he
    obtain ⟨y', hy1, hy2, hy3⟩ := (mem_filter.1 hy).2
    obtain ⟨z', hz1, hz2, hz3⟩ := (mem_filter.1 hz).2
    obtain ⟨s, hs⟩ := cycTuple_coord hX hg hgh hc hl hy1 hy2
    obtain ⟨t, ht⟩ := cycTuple_coord hX hg hgh hc hl hz1 hz2
    have e0 : y ⟨0, by omega⟩ ζ = z ⟨0, by omega⟩ ζ := congrArg (·.1.1) he
    have e1 : y ⟨1, by omega⟩ ζ = z ⟨1, by omega⟩ ζ := congrArg (·.1.2) he
    rw [hy3, hz3] at e0 e1
    simp only at e0 e1
    have hst : s = t := by
      have a1 := hs 1 (by omega)
      have a2 := ht 1 (by omega)
      rw [e1, e0] at a1
      omega
    funext i ζ'
    by_cases h : ζ' = ζ
    · subst h
      rw [hy3, hz3]
      exact Fin.ext (by rw [hs i i.2, ht i i.2, e0, hst])
    · exact congrFun (congrFun (congrArg (·.2) he) i) ⟨ζ', h⟩
  have h1 := card_le_card_of_injOn (t := univ) F (fun _ _ => by simp) hF
  have hk : 0 < Fintype.card Z := Fintype.card_pos_iff.2 ⟨ζ⟩
  have h2 : Fintype.card {ζ' // ζ' ≠ ζ} = Fintype.card Z - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, h2,
    Fintype.card_fin, Fintype.card_fin] at h1
  calc T.card * M ≤ M * M * (M ^ (Fintype.card Z - 1)) ^ g * M := Nat.mul_le_mul_right _ h1
    _ = M ^ ((Fintype.card Z - 1) * g + 3) := by rw [pow_add, pow_mul]; ring
    _ ≤ M ^ (g * Fintype.card Z) := by
        refine Nat.pow_le_pow_right hM ?_
        obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        rw [hk']
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        rw [mul_add, mul_comm g k]
        omega

omit [Fintype W] [Fintype Z] in
/-- Every copy of `H` in `G` contains one of the cycles of (J2). -/
theorem copy_contains_cycle {g : ℕ} (hr : 2 < r) (hθ : IsCircularColouring H r θ)
    (hmin : ∀ ℓ c, IsDiwalk (Tight H r θ) ℓ c → g ≤ ℓ)
    (hmax : ∀ φ, IsCircularColouring H r φ → ∃ ℓ ≤ g, ∃ c, IsDiwalk (Tight H r φ) ℓ c)
    {cyc : Z → ℕ → W} (hcyc : ∀ c, IsDicycle (Tight H r θ) g c → ∃ ζ, ∀ i ≤ g, cyc ζ i = c i)
    (ψ : Copy H (host H r θ lam X M N (by linarith))) :
    ∃ (v : ℕ → W) (ζ : Z) (y : ℕ → Z → Fin M), Set.InjOn v {i | i < g} ∧ y g = y 0 ∧
      CycTuple H lam X (cyc ζ) g y ∧ ∀ i < g, ψ (v i) = ((cyc ζ i, y i), none) := by
  have hr0 : 0 < 1 / r := by positivity
  have hrh : 1 / r < 1 / 2 := one_div_lt_one_div_of_lt two_pos hr
  have hadj : ∀ u v, H.Adj u v → (host H r θ lam X M N (by linarith)).Adj (ψ u) (ψ v) :=
    fun u v h => ψ.toHom.map_adj h
  have hφ : IsCircularColouring H r fun v => pos θ (ψ v) := by
    intro u v huv
    rcases hadj u v huv with ⟨h1, h2, h3⟩ | ⟨-, h⟩
    · have e : ∀ w, (ψ w).2 = none → pos θ (ψ w) = θ (ψ w).1.1 := by
        intro w hw
        rw [← Prod.mk.eta (p := ψ w), hw]
        rfl
      change 1 / r ≤ ‖pos θ (ψ v) - pos θ (ψ u)‖
      rw [e u h1, e v h2]
      exact hθ _ _ h3.1
    · exact h.le
  obtain ⟨ℓ, hℓ, v, hv0, hv1, hv2⟩ := hmax _ hφ
  have hstep : ∀ i < ℓ, (ψ (v i)).2 = none ∧ (ψ (v (i + 1))).2 = none ∧
      JAdj H lam X (ψ (v i)).1 (ψ (v (i + 1))).1 := by
    intro i hi
    obtain ⟨h1, h2⟩ := hv2 i hi
    refine (hadj _ _ h1).resolve_right fun h => ?_
    have h3 := h.2
    simp only at h2
    rw [h2, add_sub_cancel_left, norm_coe_eq_abs, abs_of_pos hr0] at h3
    · exact lt_irrefl _ h3
    · rw [abs_of_pos hr0]; exact hrh.le
  have hnone : ∀ i ≤ ℓ, (ψ (v i)).2 = none := by
    intro i hi
    rcases hi.lt_or_eq with h | rfl
    · exact (hstep i h).1
    · rw [hv1]; exact (hstep 0 hv0).1
  have hpos : ∀ i ≤ ℓ, pos θ (ψ (v i)) = θ (ψ (v i)).1.1 := by
    intro i hi
    rw [← Prod.mk.eta (p := ψ (v i)), hnone i hi]
    rfl
  let u : ℕ → W := fun i => (ψ (v i)).1.1
  have hu : IsDiwalk (Tight H r θ) ℓ u := by
    refine ⟨hv0, by simp only [u, hv1], fun i hi => ⟨(hstep i hi).2.2.1, ?_⟩⟩
    have := (hv2 i hi).2
    simp only at this
    rwa [hpos i hi.le, hpos (i + 1) hi] at this
  obtain rfl : ℓ = g := le_antisymm hℓ (hmin ℓ u hu)
  have hu' := hu.injOn hmin
  obtain ⟨ζ, hζ⟩ := hcyc u hu'
  refine ⟨v, ζ, fun i => (ψ (v i)).1.2, ?_, by simp only [hv1], ?_, ?_⟩
  · intro i hi j hj h
    exact hu'.2 hi hj (by simp only [u, h])
  · intro i hi
    rw [hζ i hi.le, hζ (i + 1) hi]
    exact (hstep i hi).2.2
  · intro i hi
    rw [hζ i hi.le, ← hnone i hi.le]

open Classical in
/-- The number of copies of `H` in `G` is at most `(h^g k / M) n^h`. -/
theorem card_copies_le {g : ℕ} (hr : 2 < r) (hθ : IsCircularColouring H r θ)
    (hmin : ∀ ℓ c, IsDiwalk (Tight H r θ) ℓ c → g ≤ ℓ)
    (hmax : ∀ φ, IsCircularColouring H r φ → ∃ ℓ ≤ g, ∃ c, IsDiwalk (Tight H r φ) ℓ c)
    {cyc : Z → ℕ → W} (hcyc : ∀ c, IsDicycle (Tight H r θ) g c → ∃ ζ, ∀ i ≤ g, cyc ζ i = c i)
    (hcyc0 : ∀ ζ, cyc ζ g = cyc ζ 0) (hl : ∀ ζ, ∀ i < g, lam ζ (cyc ζ i) = i + 1)
    (hg : 3 ≤ g) (hgh : g ≤ Fintype.card W) (hX : MeanFree (Fintype.card W) X) (hM : 0 < M) :
    (host H r θ lam X M N (by linarith)).labelledCopyCount H * M ≤
      Fintype.card W ^ g * Fintype.card Z *
        Fintype.card ((W × (Z → Fin M)) × Option (Fin N)) ^ Fintype.card W := by
  set V := (W × (Z → Fin M)) × Option (Fin N)
  let T : Z → Finset (Fin g → Z → Fin M) := fun ζ =>
    univ.filter fun y => ∃ y' : ℕ → Z → Fin M, y' g = y' 0 ∧
      CycTuple H lam X (cyc ζ) g y' ∧ ∀ i : Fin g, y i = y' i
  let e : Z → (Fin g → Z → Fin M) → (Fin g → V) := fun ζ y i => ((cyc ζ i, y i), none)
  let S : (Fin g → W) × Z → Finset (W → V) := fun p =>
    if Function.Injective p.1 then
      univ.filter fun ψ => (fun z => z ∈ (T p.2).image (e p.2)) (ψ ∘ p.1) else ∅
  have hsub : ∀ ψ : Copy H (host H r θ lam X M N (by linarith)),
      (ψ : W → V) ∈ univ.biUnion S := by
    intro ψ
    obtain ⟨v, ζ, y, h1, h2, h3, h4⟩ := copy_contains_cycle hr hθ hmin hmax hcyc ψ
    rw [mem_biUnion]
    refine ⟨(fun i => v i, ζ), mem_univ _, ?_⟩
    have hinj : Function.Injective fun i : Fin g => v i := fun i j h => Fin.ext (h1 i.2 j.2 h)
    simp only [S, hinj, ite_true, mem_filter, mem_univ, true_and]
    refine mem_image.2 ⟨fun i => y i, mem_filter.2 ⟨mem_univ _, y, h2, h3, fun _ => rfl⟩, ?_⟩
    funext i
    exact (h4 i i.2).symm
  have hcard : (host H r θ lam X M N (by linarith)).labelledCopyCount H ≤
      (univ.biUnion S).card := by
    rw [labelledCopyCount]
    let F : Copy H (host H r θ lam X M N (by linarith)) → ↥(univ.biUnion S) := fun ψ => ⟨ψ, hsub ψ⟩
    have hF : Function.Injective F := fun ψ ψ' h => DFunLike.coe_injective (congrArg Subtype.val h)
    have := Fintype.card_le_of_injective F hF
    rw [Fintype.card_coe] at this
    convert this
  have hVpos : M ^ Fintype.card Z * 1 ≤ Fintype.card V := by
    have hW : 0 < Fintype.card W := by omega
    simp only [V, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc M ^ Fintype.card Z * 1 = 1 * M ^ Fintype.card Z * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hW) (by omega)
  have hS : ∀ p, (S p).card * M ≤ Fintype.card V ^ Fintype.card W := by
    rintro ⟨v, ζ⟩
    by_cases hv : Function.Injective v
    · simp only [S, hv, ite_true]
      have h0 := card_filter_comp v hv fun z => z ∈ (T ζ).image (e ζ)
      rw [Fintype.card_fin] at h0
      refine (congrArg (· * M) h0).trans_le ?_
      have h1 : (univ.filter fun z => z ∈ (T ζ).image (e ζ)).card ≤ (T ζ).card := by
        rw [filter_mem_eq_inter, univ_inter]
        exact card_image_le
      have h2 := card_cycTuple (H := H) hX hg hgh (hcyc0 ζ) (hl ζ) hM
      calc _ ≤ (T ζ).card * Fintype.card V ^ (Fintype.card W - g) * M := by gcongr
        _ = (T ζ).card * M * Fintype.card V ^ (Fintype.card W - g) := by ring
        _ ≤ (M ^ Fintype.card Z * 1) ^ g * Fintype.card V ^ (Fintype.card W - g) := by
            refine Nat.mul_le_mul_right _ (h2.trans (le_of_eq ?_))
            rw [mul_one, ← pow_mul, mul_comm]
        _ ≤ Fintype.card V ^ g * Fintype.card V ^ (Fintype.card W - g) := by gcongr
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hgh]
    · simp [S, hv]
  calc _ ≤ (∑ p, (S p).card) * M := Nat.mul_le_mul_right _ (hcard.trans card_biUnion_le)
    _ = ∑ p, (S p).card * M := sum_mul _ _ _
    _ ≤ ∑ _p : (Fin g → W) × Z, Fintype.card V ^ Fintype.card W := sum_le_sum fun p _ => hS p
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          smul_eq_mul]

end PolynomialRemovalThresholdsDense
