import Conjectures.GorensteinHilbertMinima.Compressed
import Conjectures.GorensteinHilbertMinima.CyclicAlgebra
import Conjectures.GorensteinHilbertMinima.Formula

/-!
# Algebras with the least dimensions of the powers

For every `s ≥ 1` and `j ≥ 1` there is a commutative algebra of dimension `s` with a nondegenerate
functional and a generating subspace `V ∋ 1` with `V ^ j = ⊤`, in which every power `V ^ d` has the
least dimension that Macaulay's bound allows. The algebra is built as a product, one variable at a
time.
-/

namespace GorensteinHilbertMinima

open Module Submodule

universe u

local notation "mc" => Nat.multichoose

section Powers

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

lemma sup_span_pow_succ (H : Submodule k A) (z : A) (d : ℕ) :
    (H ⊔ span k {z}) ^ (d + 1) = H ^ (d + 1) ⊔ span k {z} * (H ⊔ span k {z}) ^ d := by
  induction d with
  | zero => rw [zero_add, pow_one, pow_one, pow_zero, mul_one]
  | succ d ih =>
    apply le_antisymm
    · rw [pow_succ', Submodule.sup_mul]
      refine sup_le ?_ le_sup_right
      refine (mul_le_mul' le_rfl ih.le).trans ?_
      rw [Submodule.mul_sup, ← pow_succ']
      refine sup_le_sup le_rfl ?_
      rw [mul_left_comm, pow_succ' (H ⊔ span k {z}) d]
      exact mul_le_mul' le_rfl (mul_le_mul' le_sup_left le_rfl)
    · refine sup_le (pow_le_pow_left' le_sup_left _) ?_
      rw [pow_succ' _ (d + 1)]
      exact mul_le_mul' le_sup_right le_rfl

variable [Module.Finite k A]

lemma finrank_span_mul_le (z : A) (W : Submodule k A) : finrank k (span k {z} * W : Submodule k A) ≤ finrank k W := by
  have h : span k {z} * W = W.map (LinearMap.mulLeft k z) := by
    ext y
    rw [mem_span_singleton_mul]
    rfl
  rw [h]
  exact Submodule.finrank_map_le _ _

lemma finrank_sup_span_pow_le (H : Submodule k A) (z c : A) (d : ℕ) :
    finrank k (span k {c} * (H ⊔ span k {z}) ^ (d + 1) : Submodule k A) ≤ finrank k ↥(H ^ (d + 1)) +
      finrank k (span k {c * z} * (H ⊔ span k {z}) ^ d : Submodule k A) := by
  rw [sup_span_pow_succ, Submodule.mul_sup, ← mul_assoc, span_mul_span, Set.singleton_mul_singleton]
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_right (finrank_span_mul_le c _) _)

/-- The number of monomials bounds the dimensions of the powers. -/
lemma finrank_span_range_pow_le {n : ℕ} (x : Fin n → A) (d : ℕ) :
    finrank k ↥(span k (Set.range x) ^ d) ≤ mc n d := by
  have h0 : finrank k ↥(1 : Submodule k A) ≤ 1 := by
    rw [Submodule.one_eq_span]
    exact (finrank_span_le_card _).trans (by simp)
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => rw [pow_zero, Nat.multichoose_zero_right]; exact h0
    | succ d =>
      rw [Set.range_eq_empty, span_empty, pow_succ', Submodule.bot_mul, finrank_bot]
      exact Nat.zero_le _
  | succ n ihn =>
    have h1 : span k (Set.range x) = span k (Set.range (Fin.tail x)) ⊔ span k {x 0} := by
      rw [← span_union, Set.union_singleton, ← Fin.range_cons, Fin.cons_self_tail]
    induction d with
    | zero => rw [pow_zero, Nat.multichoose_zero_right]; exact h0
    | succ d ihd =>
      rw [mc_succ, h1, sup_span_pow_succ]
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add (ihn _ _) ?_)
      rw [← h1]
      exact (finrank_span_mul_le _ _).trans ihd

end Powers

/-- Adding `a` full blocks: the block `c` counts the monomials of degree `N + c` in `v` variables. -/
def blocks (v N s : ℕ) : ℕ → ℕ
  | 0 => s
  | c + 1 => mc v (N + c + 1) + blocks v N s c

lemma blocks_add (v N s a : ℕ) :
    blocks v N s a + mc (v + 1) N = s + mc (v + 1) (N + a) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [blocks, ← Nat.add_assoc N, mc_succ]; omega

lemma blocks_le {v N s : ℕ} (hs : s ≤ mc (v + 1) N) (a : ℕ) :
    blocks v N s a ≤ mc (v + 1) (N + a) := by
  have := blocks_add v N s a
  omega

lemma exists_blocks {v : ℕ} (j : ℕ) : ∀ s, 1 ≤ s → s ≤ mc (v + 1) j →
    ∃ N a s', j = N + a ∧ 1 ≤ s' ∧ s' ≤ mc v N ∧ s = blocks v N s' a := by
  induction j with
  | zero => exact fun s h1 h2 ↦ ⟨0, 0, s, rfl, h1, by simpa using h2, rfl⟩
  | succ j ih =>
    intro s h1 h2
    by_cases h : s ≤ mc v (j + 1)
    · exact ⟨j + 1, 0, s, rfl, h1, h, rfl⟩
    · rw [mc_succ] at h2
      obtain ⟨N, a, s', rfl, h3, h4, h5⟩ := ih (s - mc v (j + 1)) (by omega) (by omega)
      refine ⟨N, a + 1, s', rfl, h3, h4, ?_⟩
      rw [blocks, ← h5]
      omega

/-- The dimensions of the powers, block by block. -/
lemma finrank_blocks_le {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Module.Finite k A]
    {H : Submodule k A} {z : A} {v N s a : ℕ} (hH : ∀ d, finrank k ↥(H ^ d) ≤ mc v d)
    (hs : 1 ≤ s) (hsN : s ≤ mc (v + 1) N)
    (hz : ∀ d ≤ N, finrank k (span k {z ^ a} * (H ⊔ span k {z}) ^ d : Submodule k A) ≤
      divs d (N - d) s) (c : ℕ) : ∀ b, b + c = a → ∀ d ≤ N + c,
      finrank k (span k {z ^ b} * (H ⊔ span k {z}) ^ d : Submodule k A) ≤
        divs d (N + c - d) (blocks v N s c) := by
  induction c with
  | zero => rintro b rfl d hd; exact hz d hd
  | succ c ih =>
    intro b hb d hd
    cases d with
    | zero =>
      have h1 : 1 ≤ blocks v N s (c + 1) := by
        have h2 : ∀ c, 1 ≤ blocks v N s c := fun c ↦ by
          induction c with
          | zero => exact hs
          | succ c ih => rw [blocks]; omega
        exact h2 _
      rw [Nat.sub_zero, ← Nat.add_assoc, divs_zero_left h1, pow_zero, mul_one]
      exact (finrank_span_le_card _).trans (by simp)
    | succ d =>
      refine (finrank_sup_span_pow_le H z (z ^ b) d).trans ?_
      rw [← pow_succ]
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show d ≤ N + c by omega)
      have h1 := ih (b + 1) (by omega) d (by omega)
      have h2 := divs_step (l := d) (n := n) (v := v) (s := blocks v N s c)
        (by rw [← hn]; exact blocks_le hsN c)
      rw [show N + c - d = n by omega] at h1
      rw [blocks, show N + (c + 1) - (d + 1) = n by omega, show N + c + 1 = d + 1 + n by omega, h2]
      exact Nat.add_le_add (hH _) h1

/-- There is an algebra of dimension `s` with a nondegenerate functional, generated in degree `j` by
`r + 1` elements, one of which is `1`, with the least dimensions of the powers. -/
def HasModel (k : Type u) [Field k] (r j s : ℕ) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Module.Finite k A) (τ : A →ₗ[k] k)
    (x : Fin (r + 1) → A), (∀ b, (∀ c, τ (b * c) = 0) → b = 0) ∧ x (Fin.last r) = 1 ∧
    span k (Set.range x) ^ j = ⊤ ∧ s ≤ finrank k A ∧
    ∀ d ≤ j, finrank k ↥(span k (Set.range x) ^ d) ≤ divs d (j - d) s

variable (k : Type u) [Field k]

/-- Glue the first piece and an algebra with one variable less. -/
lemma HasModel.glue {r N s : ℕ} (hs : 1 ≤ s) (hsN : s ≤ mc (r + 1) N) (h : HasModel k r N s)
    (a : ℕ) : HasModel k (r + 1) (N + a) (blocks (r + 1) N s a) := by
  obtain ⟨A₂, _, _, _, τ₂, u, hτ₂, hu, hu', hdim, hbound⟩ := h
  obtain ⟨A₁, _, _, _, τ₁, x, z, hτ₁, hx, hz, hx', hdim₁⟩ :=
    exists_compressed k a (r + 1 + N) r (N + a) (by omega)
  let y : Fin (r + 1) → A₁ × A₂ := fun i ↦ (x i, u i)
  let w : A₁ × A₂ := (z, 1)
  have hw : w ^ a = (0, 1) := by rw [Prod.pow_mk, hz, one_pow]
  set U := span k (Set.range y) ⊔ span k {w} with hU
  have hrange : span k (Set.range (Fin.cons w y : Fin (r + 2) → A₁ × A₂)) = U := by
    rw [Fin.range_cons, ← Set.union_singleton, span_union]
  have hfst : U.map (AlgHom.fst k A₁ A₂).toLinearMap = span k (Set.range x) ⊔ span k {z} := by
    rw [hU, Submodule.map_sup, Submodule.map_span, Submodule.map_span, ← Set.range_comp,
      Set.image_singleton]
    rfl
  have hsnd : U.map (AlgHom.snd k A₁ A₂).toLinearMap = span k (Set.range u) := by
    rw [hU, Submodule.map_sup, Submodule.map_span, Submodule.map_span, ← Set.range_comp,
      Set.image_singleton]
    refine sup_eq_left.2 (span_le.2 ?_)
    rintro _ rfl
    exact subset_span ⟨Fin.last r, hu⟩
  have hinr : ∀ d, span k {w ^ a} * U ^ d =
      (span k (Set.range u) ^ d).map (LinearMap.inr k A₁ A₂) := by
    intro d
    rw [← hsnd, ← Submodule.map_pow]
    ext b
    rw [mem_span_singleton_mul]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c.2, mem_map_of_mem hc, ?_⟩
      rw [hw]
      exact Prod.ext (zero_mul _).symm (one_mul _).symm
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨c, hc, ?_⟩
      rw [hw]
      exact Prod.ext (zero_mul _) (one_mul _)
  refine ⟨A₁ × A₂, inferInstance, inferInstance, inferInstance, τ₁.coprod τ₂, Fin.cons w y, ?_, ?_, ?_,
    ?_, ?_⟩
  · rintro ⟨b₁, b₂⟩ hb
    refine Prod.ext (hτ₁ _ fun c ↦ ?_) (hτ₂ _ fun c ↦ ?_)
    · simpa using hb (c, 0)
    · simpa using hb (0, c)
  · rw [← Fin.succ_last, Fin.cons_succ]
    exact Prod.ext hx hu
  · rw [hrange, eq_top_iff]
    rintro ⟨b₁, b₂⟩ -
    have h1 : b₁ ∈ (U ^ (N + a)).map (AlgHom.fst k A₁ A₂).toLinearMap := by
      rw [Submodule.map_pow, hfst, hx']
      exact mem_top
    obtain ⟨c, hc, rfl⟩ := h1
    have h2 : ((0, b₂ - c.2) : A₁ × A₂) ∈ U ^ (N + a) := by
      have h3 : ((0, b₂ - c.2) : A₁ × A₂) ∈ span k {w ^ a} * U ^ N := by
        rw [hinr, hu']
        exact ⟨_, mem_top, rfl⟩
      rw [add_comm N a, pow_add]
      have h4 : span k {w ^ a} ≤ U ^ a := by
        rw [span_singleton_le_iff_mem]
        exact pow_mem_pow _ (mem_sup_right (mem_span_singleton_self w)) a
      exact IsConcreteLE.le_iff.1 (mul_le_mul' h4 le_rfl) h3
    have h3 := add_mem hc h2
    rwa [show c + (0, b₂ - c.2) = ((AlgHom.fst k A₁ A₂).toLinearMap c, b₂) from
      Prod.ext (add_zero _) (add_sub_cancel _ _)] at h3
  · rw [finrank_prod]
    have h1 := blocks_add (r + 1) N s a
    have h2 : ∀ M, mc (r + 2) M = (r + 1 + M).choose (r + 1) := fun M ↦ by
      rw [Nat.multichoose_eq, show r + 2 + M - 1 = r + 1 + M by omega, Nat.choose_symm_add]
    rw [h2, h2] at h1
    rw [show a + (r + 1 + N) = r + 1 + (N + a) by omega] at hdim₁
    omega
  · intro d hd
    have h1 := finrank_blocks_le (H := span k (Set.range y)) (z := w) (v := r + 1) (N := N) (s := s)
      (a := a) (fun d ↦ finrank_span_range_pow_le y d) hs (hsN.trans (mc_mono (Nat.le_succ _) N))
      (fun d hd ↦ by
        rw [← hU, hinr]
        exact (Submodule.finrank_map_le _ _).trans (hbound d hd)) a 0 (zero_add a) d hd
    rw [pow_zero, ← Submodule.one_eq_span, one_mul] at h1
    rwa [hrange]

/-- **Algebras with the least dimensions of the powers.** -/
theorem hasModel (r : ℕ) : ∀ j s, 1 ≤ s → s ≤ mc (r + 1) j → HasModel k r j s := by
  induction r with
  | zero =>
    intro j s h1 h2
    obtain rfl : s = 1 := by
      rw [Nat.multichoose_one] at h2
      omega
    refine ⟨k, inferInstance, inferInstance, inferInstance, LinearMap.id, fun _ ↦ 1, fun b hb ↦ ?_, rfl,
      ?_, (finrank_self k).ge, fun d hd ↦ ?_⟩
    · simpa using hb 1
    · rw [Set.range_const, ← Submodule.one_eq_span, one_pow, eq_top_iff]
      exact fun b _ ↦ Submodule.mem_one.2 ⟨b, rfl⟩
    · refine ((Submodule.finrank_le _).trans (finrank_self k).le).trans ?_
      exact one_le_divs _ _ le_rfl
  | succ r ih =>
    intro j s h1 h2
    obtain ⟨N, a, s', rfl, h3, h4, rfl⟩ := exists_blocks j s h1 h2
    exact (ih N s' h3 h4).glue k h3 h4 a

end GorensteinHilbertMinima
