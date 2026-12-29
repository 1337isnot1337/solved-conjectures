import Conjectures.EdgeCriticalTreeTriples.Formula
import Conjectures.EdgeCriticalTreeTriples.GraphCore
import Conjectures.EdgeCriticalTreeTriples.GraphTemplate

/-!
# The eventual formula for triangles
-/

namespace EdgeCriticalTreeTriples

open Finset

/-- A concave quadratic has a largest value on the integers of given parity. -/
lemma exists_best_shift (t : ℕ) (ht : 1 ≤ t) (u r : ℤ) :
    ∃ j : ℤ, j % 2 = r % 2 ∧ ∀ j' : ℤ, j' % 2 = r % 2 → u * j' - t * j' ^ 2 ≤ u * j - t * j ^ 2 := by
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  obtain ⟨z, ⟨j, hj, rfl⟩, hz⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ j : ℤ, j % 2 = r % 2 ∧ z = u * j - t * j ^ 2)
    ⟨u ^ 2, by
      rintro z ⟨j, -, rfl⟩
      nlinarith [sq_nonneg (j - u), sq_nonneg j, sq_nonneg u, sq_nonneg (j + u)]⟩
    ⟨_, r, rfl, rfl⟩
  exact ⟨j, hj, fun j' hj' => hz _ ⟨j', hj', rfl⟩⟩

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} {t : ℕ}

set_option maxHeartbeats 800000 in
/-- Every large extremal graph has as many triangles as a template from a fixed finite list. -/
theorem exists_graph_template (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) {e : Sym2 α} (he : IsCriticalEdge T e) :
    ∃ A n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ a e₀ f₁ f₂ k₁ k₂ : ℕ, a ≤ A ∧ e₀ ≤ A ^ 3 ∧ f₁ ≤ A ^ 2 ∧
      f₂ ≤ A ^ 2 ∧ a + (k₁ + k₂) = n ∧
      exTriangles n T = e₀ + f₁ * k₁ + f₂ * k₂ + t * (k₁ * k₂) ∧
      ∀ l₁ l₂, e₀ + f₁ * l₁ + f₂ * l₂ + t * (l₁ * l₂) ≤ exTriangles (a + (l₁ + l₂)) T := by
  classical
  have hα : Nonempty α := hT.connected.nonempty
  let M := Fintype.card α + Fintype.card α * Fintype.card α
  have hM : Big α M := le_refl M
  have hM1 : 0 < M := by have := Fintype.card_pos (α := α); omega
  obtain ⟨b₀, n₀, hcore⟩ := graph_core.{0} hT ht hτ hσ he hM (t * t / 2 + t / 4)
  let h := Fintype.card α + #T.edgeFinset
  have hh : 0 < h := by have := Fintype.card_pos (α := α); omega
  let g : ℕ → ℕ := fun c => 2 * c ^ 3 + 32 * (c ^ 2 * h * 2 ^ c ^ 2)
  let m := (range (t + b₀ + 1)).sup g
  let g' : ℕ → ℕ := fun c => c + 2 * m + 2 * (2 ^ c ^ 2 * h)
  let A := (range (t + b₀ + 1)).sup g'
  let g'' : ℕ → ℕ := fun c => 32 * (c ^ 2 * h)
  let N := (range (t + b₀ + 1)).sup g''
  refine ⟨A, n₀ + 4 * A + N + t + 1, fun n hn => ?_⟩
  obtain ⟨G, hfree, hex⟩ := exists_card_eq_exTriangles (n := n) he.ne_bot
  set H := G.cliqueFinset 3 with hHdef
  have hcov : ∀ k₁ k₂, t + (k₁ + k₂) ≤ n → t * (k₁ * k₂) ≤ #H := by
    intro k₁ k₂ hk
    have h1 := graph_cover_lower hτ k₁ (n - t - k₁)
    rw [show t + (k₁ + (n - t - k₁)) = n by omega, ← hex] at h1
    refine le_trans ?_ h1
    gcongr; omega
  obtain ⟨W, Z₁, Z₂, hW, hdis, hY, hb, hi₁, hi₂, hbig₁, hbig₂⟩ := hcore (Fin n)
    (by rw [Fintype.card_fin]; omega) G ((expansionFree_triangles_iff G).2 hfree) (by
      have h1 := hcov ((n - t) / 2) (n - t - (n - t) / 2) (by omega)
      have h2 : (n - t) ^ 2 ≤ 4 * ((n - t) / 2 * (n - t - (n - t) / 2)) + 1 := by
        generalize n - t = s
        rcases Nat.even_or_odd' s with ⟨c, rfl | rfl⟩
        · rw [show 2 * c / 2 = c by omega, show 2 * c - c = c by omega]; nlinarith
        · rw [show (2 * c + 1) / 2 = c by omega, show 2 * c + 1 - c = c + 1 by omega]; nlinarith
      have h3 : t * (n - t) ^ 2 ≤ 4 * #H + t := by
        calc t * (n - t) ^ 2 ≤ t * (4 * ((n - t) / 2 * (n - t - (n - t) / 2)) + 1) := by gcongr
          _ = 4 * (t * ((n - t) / 2 * (n - t - (n - t) / 2))) + t := by ring
          _ ≤ _ := by omega
      have h3' : (t * ((n - t : ℕ) : ℝ) ^ 2 : ℝ) ≤ 4 * #H + t := by exact_mod_cast h3
      rw [Nat.cast_sub (by omega : t ≤ n)] at h3'
      rw [Fintype.card_fin]
      have h4 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have h5 : (0 : ℝ) ≤ t * (t * t) := by positivity
      have h6 : (t : ℝ) * 1 ≤ t * n := by gcongr
      linarith)
  rw [Fintype.card_fin] at hbig₁ hbig₂
  let C := (Z₁ ∪ Z₂)ᶜ
  have hmemC : ∀ v, v ∉ C ↔ v ∈ Z₁ ∨ v ∈ Z₂ := by
    intro v; simp only [C, mem_compl, not_not, mem_union]
  have hC : C = W ∪ (W ∪ (Z₁ ∪ Z₂))ᶜ := by
    ext v; simp only [C, mem_compl, mem_union]
    have := hY.notMem v; simp only [mem_union] at this; tauto
  have hWC : W ⊆ C := by rw [hC]; exact subset_union_left
  have hc : #C ≤ t + b₀ := by
    rw [hC]; exact (card_union_le _ _).trans (by omega)
  have hcr := mem_range.2 (Nat.lt_succ_of_le hc)
  have hfree' := (expansionFree_triangles_iff G).2 hfree
  have P : Sides G W C Z₁ Z₂ := by
    refine ⟨hWC, hmemC, hdis, hi₁, hi₂, fun w hw y hy => ?_, fun x z y hxy hz hy => ?_⟩
    · have h1 : 0 < codeg H y w := lt_of_lt_of_le hM1
        (hY.heavy y (mem_union.2 ((hmemC y).1 hy)) w hw)
      exact (mem_arcs.1 (oShadow_triangles_subset (mem_filter.2 ⟨mem_univ (y, w), h1⟩))).symm
    · by_contra hx
      exact no_two_good hT ht hτ hσ he hM hfree' hW hY hxy hx
        (mem_union.2 ((hmemC z).1 hz)) (mem_union.2 ((hmemC y).1 hy))
  have hex' : #H = exTriangles (Fintype.card (Fin n)) T := by rw [Fintype.card_fin, hex]
  have hPc := P.card
  rw [Fintype.card_fin] at hPc
  have hWle := card_le_card hWC
  have hN : g'' #C ≤ N := Finset.le_sup (f := g'') hcr
  have hmis := graph_missing_le P hfree hh (by omega) hex' (by
      rw [hW]; exact hcov _ _ (by omega)) (by rw [Fintype.card_fin]; exact hbig₁)
    (by rw [Fintype.card_fin]; exact hbig₂) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; change g'' #C ≤ n; omega)
  have hm := hmis.trans (Finset.le_sup (f := g) hcr)
  have hA : g' #C ≤ A := Finset.le_sup (f := g') hcr
  have hsize : ∀ Z : Finset (Fin n), (n : ℝ) / 4 ≤ #Z → 2 * m + 2 ^ #C ^ 2 * h < #Z := by
    intro Z hZ
    have h1 : (n : ℝ) ≤ (4 * #Z : ℕ) := by push_cast; linarith
    have h2 : n ≤ 4 * #Z := by exact_mod_cast h1
    have h3 : #C + 2 * m + 2 * (2 ^ #C ^ 2 * h) ≤ A := hA
    omega
  obtain ⟨a, e₀, f₁, f₂, k₁, k₂, h1, h2, h3, h3', h4, h5, h6⟩ :=
    graph_template_of P hfree hh hex' hm (hsize Z₁ hbig₁) (hsize Z₂ hbig₂)
  rw [Fintype.card_fin] at h4 h5
  rw [hW] at h5 h6
  have haA : a ≤ A := h1.trans hA
  exact ⟨a, e₀, f₁, f₂, k₁, k₂, haA, h2.trans (Nat.pow_le_pow_left haA 3),
    h3.trans (Nat.pow_le_pow_left haA 2), h3'.trans (Nat.pow_le_pow_left haA 2), h4, h5, h6⟩

/-- **The eventual formula for triangles.** Let `T` be a tree with a critical edge whose vertex
cover number and crosscut number are both `t + 1`, with `t ≥ 1`.  Then `ex(n, K₃, T^△)` equals
`(t/4) n² + c n + b` for all large `n`, where `c` depends only on `T` and `b` only on `T` and the
parity of `n`. -/
theorem exTriangles_formula (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) (he : ∃ e, IsCriticalEdge T e) :
    ∃ c b₀ b₁ : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (exTriangles n T : ℝ) = t / 4 * (n : ℝ) ^ 2 + c * n + if Even n then b₀ else b₁ := by
  classical
  obtain ⟨e, he⟩ := he
  obtain ⟨A, n₀, h⟩ := exists_graph_template hT ht hτ hσ he
  let S : Finset (ℕ × ℕ × ℕ × ℕ) :=
    {s ∈ range (A + 1) ×ˢ range (A ^ 3 + 1) ×ˢ range (A ^ 2 + 1) ×ˢ range (A ^ 2 + 1) |
      ∀ l₁ l₂, s.2.1 + s.2.2.1 * l₁ + s.2.2.2 * l₂ + t * (l₁ * l₂) ≤
        exTriangles (s.1 + (l₁ + l₂)) T}
  choose J hJ hJmax using fun (s : ℕ × ℕ × ℕ × ℕ) (r : ℕ) =>
    exists_best_shift t ht (2 * ((s.2.2.1 : ℤ) - s.2.2.2)) (r - s.1)
  let q : ℕ × ℕ × ℕ × ℕ → ℤ → ℤ := fun s j => 2 * ((s.2.2.1 : ℤ) - s.2.2.2) * j - t * j ^ 2
  let sl : ℕ × ℕ × ℕ × ℕ → ℝ := fun s => (s.2.2.1 + s.2.2.2) / 2 - t * s.1 / 2
  let co : ℕ → ℕ × ℕ × ℕ × ℕ → ℝ := fun r s =>
    t * (s.1 : ℝ) ^ 2 / 4 - (s.2.2.1 + s.2.2.2) * s.1 / 2 + s.2.1 + (q s (J s r) : ℤ) / 4
  have hval : ∀ (s : ℕ × ℕ × ℕ × ℕ) (r k₁ k₂ : ℕ),
      ((s.2.1 + s.2.2.1 * k₁ + s.2.2.2 * k₂ + t * (k₁ * k₂) : ℕ) : ℝ) =
      t / 4 * ((s.1 + (k₁ + k₂) : ℕ) : ℝ) ^ 2 + (sl s * (s.1 + (k₁ + k₂) : ℕ) + co r s) +
        ((q s (k₁ - k₂) : ℤ) - (q s (J s r) : ℤ)) / 4 := by
    intro s r k₁ k₂
    simp only [sl, co, q]
    push_cast; ring
  have hmem : ∀ r n, n₀ ≤ n → n % 2 = r % 2 → ∃ s ∈ S, (exTriangles n T : ℝ) ≤
      t / 4 * (n : ℝ) ^ 2 + (sl s * n + co r s) := by
    intro r n hn hr
    obtain ⟨a, e₀, f₁, f₂, k₁, k₂, h1, h2, h3, h3', h4, h5, h6⟩ := h n hn
    refine ⟨(a, e₀, f₁, f₂), mem_filter.2 ⟨by simp only [mem_product, mem_range]; omega, h6⟩, ?_⟩
    have h7 := hval (a, e₀, f₁, f₂) r k₁ k₂
    have h8 : q (a, e₀, f₁, f₂) (k₁ - k₂) ≤ q (a, e₀, f₁, f₂) (J (a, e₀, f₁, f₂) r) :=
      hJmax (a, e₀, f₁, f₂) r _ (by simp only; omega)
    have h8' : ((q (a, e₀, f₁, f₂) (k₁ - k₂) : ℤ) : ℝ) ≤
      (q (a, e₀, f₁, f₂) (J (a, e₀, f₁, f₂) r) : ℤ) := by exact_mod_cast h8
    simp only at h7
    rw [h4] at h7
    rw [h5, h7]
    linarith
  obtain ⟨s₀, hs₀, -⟩ := hmem n₀ n₀ le_rfl rfl
  have hbest : ∀ r : ℕ, ∃ s ∈ S, (∀ s' ∈ S, sl s' ≤ sl s) ∧ ∃ N : ℕ, ∀ n, N ≤ n → n % 2 = r % 2 →
      (exTriangles n T : ℝ) = t / 4 * (n : ℝ) ^ 2 + (sl s * n + co r s) := by
    intro r
    obtain ⟨s, hs, hsl, N, hN⟩ := exists_best S ⟨s₀, hs₀⟩ sl (co r)
    refine ⟨s, hs, hsl, n₀ + N + s.1 + (J s r).natAbs, fun n hn hr => le_antisymm ?_ ?_⟩
    · obtain ⟨s', hs', hv⟩ := hmem r n (by omega) hr
      have h1 := hN n (by omega) s' hs'
      linarith
    · -- realize the best shift
      have hj := hJ s r
      obtain ⟨k₁, k₂, hk, hkj⟩ : ∃ k₁ k₂ : ℕ, s.1 + (k₁ + k₂) = n ∧ (k₁ : ℤ) - k₂ = J s r :=
        ⟨((n - s.1 + J s r) / 2).toNat, ((n - s.1 - J s r) / 2).toNat, by omega, by omega⟩
      have h1 := (mem_filter.1 hs).2 k₁ k₂
      have h2 : ((s.2.1 + s.2.2.1 * k₁ + s.2.2.2 * k₂ + t * (k₁ * k₂) : ℕ) : ℝ) ≤
        exTriangles n T := by rw [hk] at h1; exact_mod_cast h1
      rw [hval s r, hk, hkj] at h2
      linarith
  obtain ⟨s, hs, hsl, N, hN⟩ := hbest 0
  obtain ⟨s', hs', hsl', N', hN'⟩ := hbest 1
  have heq : sl s' = sl s := le_antisymm (hsl s' hs') (hsl' s hs)
  refine ⟨sl s, co 0 s, co 1 s', N + N', fun n hn => ?_⟩
  split_ifs with hn2
  · rw [hN n (by omega) (by rw [Nat.even_iff.1 hn2]), add_assoc]
  · rw [hN' n (by omega) (by rw [Nat.not_even_iff.1 hn2]), add_assoc, heq]

end EdgeCriticalTreeTriples
