import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Trees whose edges carry sets with a large intersection

Suppose that every edge of a graph carries a subset of density at least `c` of a finite set `Ω`. If
the graph has large average degree, then it contains a copy of any given tree for which the sets of
all edges have an intersection of positive density. This elementary lemma replaces the paired
VC-dimension arguments in the literature on chromatic thresholds.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

/-- Among many sets of density `c`, two have an intersection of density `c² / 2`, also if every set
excludes at most `k` partners. -/
theorem exists_pair_inter {ι Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [DecidableEq ι]
    (I : Finset ι) (R : ι → Finset Ω) (B : ι → Finset ι) {c : ℝ} (hc : 0 < c) {k : ℕ}
    (hR : ∀ i ∈ I, c * Fintype.card Ω ≤ (R i).card) (hB : ∀ i ∈ I, (B i).card ≤ k)
    (hI : 2 * k < c ^ 2 * I.card) :
    ∃ i ∈ I, ∃ j ∈ I, j ∉ B i ∧ c ^ 2 / 2 * Fintype.card Ω ≤ ((R i ∩ R j).card : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card Ω : ℝ) with hndef
  have hI0 : (0 : ℝ) < I.card := by
    by_contra h
    have h1 : (I.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h1] at hI
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  by_contra! hcon
  let d : Ω → ℝ := fun ω => ∑ i ∈ I, if ω ∈ R i then 1 else 0
  have h1 : c * n * I.card ≤ ∑ ω, d ω := by
    simp only [d]
    rw [sum_comm]
    calc c * n * I.card = ∑ i ∈ I, c * n := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun i hi => by simpa using hR i hi
  have h2 : (∑ ω, d ω) ^ 2 ≤ n * ∑ ω, d ω ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset Ω)) (f := d)
  have h3 : ∑ ω, d ω ^ 2 = ∑ i ∈ I, ∑ j ∈ I, ((R i ∩ R j).card : ℝ) := by
    simp only [d, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ← ite_and, sum_boole, Nat.cast_inj]
    congr 1
    ext ω
    simp [and_comm]
  have h4 : ∀ i ∈ I, ∑ j ∈ I, ((R i ∩ R j).card : ℝ) ≤ k * n + I.card * (c ^ 2 / 2 * n) := by
    intro i hi
    have h5 : ∀ j ∈ I, ((R i ∩ R j).card : ℝ) ≤ (if j ∈ B i then n else 0) + c ^ 2 / 2 * n := by
      intro j hj
      split_ifs with h
      · have : ((R i ∩ R j).card : ℝ) ≤ n := by rw [hndef]; exact_mod_cast card_le_univ _
        have : 0 ≤ c ^ 2 / 2 * n := by positivity
        linarith
      · linarith [hcon i hi j hj h]
    refine (sum_le_sum h5).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    have h6 : ((I.filter fun j => j ∈ B i).card : ℝ) ≤ k := by
      exact_mod_cast (card_le_card fun j hj => (mem_filter.1 hj).2).trans (hB i hi)
    gcongr
  have h7 : ∑ i ∈ I, ∑ j ∈ I, ((R i ∩ R j).card : ℝ) ≤
      I.card * (k * n + I.card * (c ^ 2 / 2 * n)) := by
    refine (sum_le_sum h4).trans ?_
    rw [sum_const, nsmul_eq_mul]
  have h8 : (c * n * I.card) ^ 2 ≤ n * (I.card * (k * n + I.card * (c ^ 2 / 2 * n))) := by
    calc _ ≤ (∑ ω, d ω) ^ 2 := by gcongr
      _ ≤ _ := h2
      _ ≤ _ := by rw [h3]; gcongr
  have h9 : 0 < n ^ 2 * I.card := by positivity
  nlinarith

/-- For large average degree there is a copy of the tree `T` with parts given by `s`, whose edges
carry sets with an intersection of positive density. -/
def TreeGood {U : Type} (T : SimpleGraph U) (s : U → Bool) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ D : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∀ (V Ω : Type) [Fintype V] [Fintype Ω]
    [Nonempty Ω] (E : Finset (V × V)) (K : V → V → Finset Ω), (∀ x y, (x, y) ∈ E → x ≠ y) →
    (∀ x y, (x, y) ∈ E → c * Fintype.card Ω ≤ (K x y).card) →
    D * Fintype.card V < E.card →
    ∃ φ : U → V, Function.Injective φ ∧ ∃ R : Finset Ω, c' * Fintype.card Ω ≤ R.card ∧
      ∀ u v, T.Adj u v → s u = false → (φ u, φ v) ∈ E ∧ R ⊆ K (φ u) (φ v)

theorem TreeGood.swap {U : Type} {T : SimpleGraph U} {s : U → Bool}
    (hs : ∀ u v, T.Adj u v → s u ≠ s v) (h : TreeGood T s) : TreeGood T fun u => !s u := by
  classical
  intro c hc
  obtain ⟨D, c', hc', h⟩ := h c hc
  refine ⟨D, c', hc', fun V Ω _ _ _ E K hE hK hD => ?_⟩
  obtain ⟨φ, hφ, R, hR, h1⟩ := h V Ω (E.map (Equiv.prodComm V V).toEmbedding) (fun x y => K y x)
    (fun x y hxy => (hE y x (by simpa using hxy)).symm) (fun x y hxy => hK y x (by simpa using hxy))
    (by simpa using hD)
  refine ⟨φ, hφ, R, hR, fun u v huv hu => ?_⟩
  have h2 := hs u v huv
  have := h1 v u huv.symm (by cases h3 : s u <;> cases h4 : s v <;> simp_all)
  simpa using this

theorem treeGood_of_subsingleton {U : Type} [Subsingleton U] (T : SimpleGraph U) (s : U → Bool) :
    TreeGood T s := by
  intro c _
  refine ⟨0, 1, one_pos, fun V Ω _ _ _ E K _ _ hD => ?_⟩
  obtain ⟨⟨x, y⟩, -⟩ := card_pos.1 (by simpa using hD)
  exact ⟨fun _ => x, fun u v _ => Subsingleton.elim u v, univ, by simp,
    fun u v huv => absurd (Subsingleton.elim u v) huv.ne⟩

/-- Adding a leaf `l` at a vertex `a` of the part `false`. -/
theorem TreeGood.step {U : Type} [Fintype U] {T : SimpleGraph U} {s : U → Bool} {l a : U}
    (hla : T.Adj a l) (hl : ∀ u, T.Adj l u → u = a) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    (ha : s a = false) {b : U} (hb : T.Adj a b) (hbl : b ≠ l)
    (h : TreeGood (T.induce {l}ᶜ) fun u => s u) : TreeGood T s := by
  classical
  intro c hc
  obtain ⟨D, c₁, hc₁, h⟩ := h c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (Fintype.card U : ℝ) / c₁ ^ 2)
  rw [div_lt_iff₀ (by positivity)] at hN
  refine ⟨D + N, c₁ ^ 2 / 2, by positivity, fun V Ω _ _ _ E K hE hK hD => ?_⟩
  have hsl : s l = true := by
    have := hs a l hla
    rw [ha] at this
    simpa using this.symm
  let A : ({l}ᶜ : Set U) := ⟨a, hla.ne⟩
  let B : ({l}ᶜ : Set U) := ⟨b, hbl⟩
  -- the pairs that are the image of the edge `ab` in a good copy of the smaller tree
  let P : V → V → (({l}ᶜ : Set U) → V) → Finset Ω → Prop := fun x y φ R =>
    Function.Injective φ ∧ c₁ * Fintype.card Ω ≤ R.card ∧ φ A = x ∧ φ B = y ∧
      ∀ u v, (T.induce {l}ᶜ).Adj u v → s u = false → (φ u, φ v) ∈ E ∧ R ⊆ K (φ u) (φ v)
  let G := E.filter fun p => ∃ φ R, P p.1 p.2 φ R
  have hbad : (E \ G).card ≤ D * Fintype.card V := by
    by_contra! hlt
    obtain ⟨φ, hφ, R, hR, h1⟩ := h V Ω (E \ G) K (fun x y hxy => hE x y (mem_sdiff.1 hxy).1)
      (fun x y hxy => hK x y (mem_sdiff.1 hxy).1) hlt
    have h2 := (h1 A B hb ha).1
    rw [mem_sdiff] at h2
    refine h2.2 (mem_filter.2 ⟨h2.1, φ, R, hφ, hR, rfl, rfl, fun u v huv hu => ?_⟩)
    exact ⟨(mem_sdiff.1 (h1 u v huv hu).1).1, (h1 u v huv hu).2⟩
  have hG : N * Fintype.card V < G.card := by
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun p => ∃ φ R, P p.1 p.2 φ R) E)
    change (E \ G).card + G.card = E.card at h1
    rw [add_mul] at hD
    omega
  -- a vertex `x` with many good neighbours
  obtain ⟨x, hx⟩ : ∃ x, N < (univ.filter fun y => (x, y) ∈ G).card := by
    by_contra! hcon
    have h1 : G.card = ∑ x, (univ.filter fun y => (x, y) ∈ G).card := by
      simp_rw [card_filter]
      rw [← Fintype.sum_prod_type (f := fun p : V × V => if p ∈ G then 1 else 0)]
      simp
    have h2 := sum_le_card_nsmul univ _ N fun x _ => hcon x
    rw [← h1, card_univ, smul_eq_mul, mul_comm] at h2
    omega
  set I := univ.filter fun y => (x, y) ∈ G with hI
  have hgood : ∀ y : V, ∃ φ R, y ∈ I → P x y φ R := by
    intro y
    by_cases hy : y ∈ I
    · obtain ⟨φ, R, h1⟩ := (mem_filter.1 (mem_filter.1 hy).2).2
      exact ⟨φ, R, fun _ => h1⟩
    · exact ⟨fun _ => x, ∅, fun h => absurd h hy⟩
  choose φ R hP using hgood
  obtain ⟨y, hy, y', hy', hne, hR⟩ := exists_pair_inter I R
    (fun y => univ.image (φ y)) hc₁ (k := Fintype.card U) (fun y hy => (hP y hy).2.1)
    (fun y _ => card_image_le.trans (by
      rw [card_univ]
      exact Fintype.card_subtype_le _)) (by
      have : (N : ℝ) ≤ I.card := by exact_mod_cast hx.le
      nlinarith [sq_nonneg c₁, pow_pos hc₁ 2])
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP y hy
  obtain ⟨-, -, h3', h4', h5'⟩ := hP y' hy'
  have hne' : ∀ u, φ y u ≠ y' := fun u h => hne (h ▸ mem_image_of_mem _ (mem_univ u))
  let ψ : U → V := fun u => if h : u = l then y' else φ y ⟨u, h⟩
  have hψ : ∀ u (h : u ≠ l), ψ u = φ y ⟨u, h⟩ := fun u h => by simp [ψ, h]
  have hψl : ψ l = y' := by simp [ψ]
  refine ⟨ψ, fun u v huv => ?_, R y ∩ R y', hR, fun u v huv hu => ?_⟩
  · by_cases hu : u = l <;> by_cases hv : v = l
    · rw [hu, hv]
    · rw [hu, hψl, hψ v hv] at huv; exact absurd huv.symm (hne' _)
    · rw [hv, hψl, hψ u hu] at huv; exact absurd huv (hne' _)
    · rw [hψ u hu, hψ v hv] at huv
      exact congrArg Subtype.val (h1 huv)
  · have hul : u ≠ l := fun h => by rw [h, hsl] at hu; exact absurd hu (by simp)
    by_cases hv : v = l
    · have hua : u = a := hl u (hv ▸ huv.symm)
      subst hua
      rw [hv, hψl, hψ u hul]
      have h6 := h5' A B hb ha
      rw [h3', h4'] at h6
      rw [show φ y ⟨u, hul⟩ = x from h3]
      exact ⟨h6.1, inter_subset_right.trans h6.2⟩
    · rw [hψ u hul, hψ v hv]
      exact ⟨(h5 ⟨u, hul⟩ ⟨v, hv⟩ huv hu).1, inter_subset_left.trans (h5 ⟨u, hul⟩ ⟨v, hv⟩ huv hu).2⟩

theorem treeGood_edge {U : Type} {T : SimpleGraph U} {s : U → Bool} {l a : U} (hla : l ≠ a)
    (hU : ∀ u, u = a ∨ u = l) (hsl : s l = true) (ha : s a = false) : TreeGood T s := by
  classical
  intro c hc
  refine ⟨0, c, hc, fun V Ω _ _ _ E K hE hK hD => ?_⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.1 (by simpa using hD)
  refine ⟨fun u => if u = l then y else x, fun u v huv => ?_, K x y, hK x y hxy,
    fun u v huv hu => ?_⟩
  · have := hE x y hxy
    rcases hU u with rfl | rfl <;> rcases hU v with rfl | rfl <;>
      first | rfl | (exfalso; simp [hla.symm] at huv; exact this (by first | exact huv | exact huv.symm))
  · have h1 : u = a := (hU u).resolve_right fun h => by simp_all
    have h2 : v = l := (hU v).resolve_left fun h => huv.ne (h1.trans h.symm)
    simpa [h1, h2, hla.symm] using hxy

/-- The tree lemma. -/
theorem treeGood_of_isTree (n : ℕ) : ∀ (U : Type) [Fintype U] (T : SimpleGraph U) (s : U → Bool),
    Fintype.card U = n → T.IsTree → (∀ u v, T.Adj u v → s u ≠ s v) → TreeGood T s := by
  classical
  induction n with
  | zero =>
    intro U _ T s hn _ _
    have := Fintype.card_eq_zero_iff.1 hn
    exact treeGood_of_subsingleton T s
  | succ n ih =>
    intro U _ T s hn hT hs
    rcases subsingleton_or_nontrivial U with hU | hU
    · exact treeGood_of_subsingleton T s
    obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨a, hla, hla'⟩ := degree_eq_one_iff_existsUnique_adj.1 hl
    have hc := hT.1.induce_compl_singleton_of_degree_eq_one hl
    have hT' : (T.induce {l}ᶜ).IsTree := ⟨hc, hT.2.induce _⟩
    -- it is enough to treat the case that `a` is in the part `false`
    have key : ∀ s : U → Bool, (∀ u v, T.Adj u v → s u ≠ s v) → s a = false → TreeGood T s := by
      intro s hs ha
      by_cases hb : ∃ b, T.Adj a b ∧ b ≠ l
      · obtain ⟨b, hb, hbl⟩ := hb
        refine TreeGood.step hla.symm hla' hs ha hb hbl (ih _ _ _ ?_ hT' fun u v huv => hs _ _ huv)
        rw [Fintype.card_compl_set, hn]
        simp
      · push Not at hb
        refine treeGood_edge hla.ne (fun u => ?_) ?_ ha
        · by_contra! hu
          have : Nontrivial ({l}ᶜ : Set U) :=
            ⟨⟨u, hu.2⟩, ⟨a, hla.ne'⟩, fun h => hu.1 (congrArg Subtype.val h)⟩
          obtain ⟨w, hw⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨a, hla.ne'⟩
          exact w.2 (hb w hw)
        · have := hs a l hla.symm
          rw [ha] at this
          simpa using this.symm
    cases ha : s a with
    | false => exact key s hs ha
    | true =>
      have hs' : ∀ u v, T.Adj u v → (!s u) ≠ (!s v) := fun u v huv h => hs u v huv (by simpa using h)
      have := (key (fun u => !s u) hs' (by simp [ha])).swap hs'
      simpa using this

end FoxWigdersonRemovalThresholds
