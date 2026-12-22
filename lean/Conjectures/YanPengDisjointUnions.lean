import Conjectures.YanPengDisjointUnions.Splitting
import Conjectures.YanPengDisjointUnions.SmallComponent

/-!
# Yan and Peng's disjoint-union conjecture

For every `r ≥ 3` there is `N₀` such that the disjoint union of two Lagrangian-perfect
`r`-uniform hypergraphs of orders `a, b ≥ r` with `a + b ≥ N₀` is Lagrangian-perfect
(Yan and Peng, arXiv:1810.13077v1, Conjecture 1.5(2)).  No condition relates the two orders.
The proof is that of `results/yan-peng-disjoint-unions/PROOF.md`; the random choices there are
replaced by functionals that do not increase along two-coordinate exchanges.
-/

open Finset

namespace YanPengDisjointUnions

/-- `r! λ(G) ≤ 1`. -/
theorem lagPoly_le_one {n r : ℕ} {G : Finset (Finset (Fin n))} (hG : IsUniform r G)
    {x : Fin n → ℝ} (hx : x ∈ simplex (Fin n)) : lagPoly r G x ≤ 1 := by
  refine (lagPoly_le_complete hG hx.1).trans ?_
  have := II_le_pow r (univ : Finset (Fin n)) (fun i _ => hx.1 i)
  rw [hx.2, one_pow] at this
  exact this

theorem lagrangian_le_one {n r : ℕ} {G : Finset (Finset (Fin n))} (hG : IsUniform r G) :
    lagrangian r G ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨x, hx, rfl⟩
  exact lagPoly_le_one hG hx

theorem lagrangian_le_density {α : Type*} {r n : ℕ} {F : Finset (Finset α)}
    {G : Finset (Finset (Fin n))} (hG : IsUniform r G) (hF : ¬ Embeds F G) :
    lagrangian r G ≤ lagrangianDensity r F := by
  refine le_csSup ⟨1, ?_⟩ ⟨n, G, hG, hF, rfl⟩
  rintro _ ⟨m, G', hG', -, rfl⟩
  exact lagrangian_le_one hG'

/-- A perfect pattern is found inside any vertex set with large Lagrangian. -/
theorem embeds_in {α : Type*} [Fintype α] {r : ℕ} (hr : 3 ≤ r) {F : Finset (Finset α)}
    (hα : r ≤ Fintype.card α) (hF : IsLagrangianPerfect r F) {V : Type} [Fintype V]
    [DecidableEq V] {G : Finset (Finset V)} (hG : IsUniform r G) {A : Finset V}
    (h : dval r (Fintype.card α - 1) < lagrangian r (G.filter (fun e => e ⊆ A))) :
    ∃ φ : α → V, Function.Injective φ ∧ (∀ i, φ i ∈ A) ∧ ∀ e ∈ F, e.image φ ∈ G := by
  have hdens : lagrangianDensity r F = dval r (Fintype.card α - 1) := by
    rw [hF, lagrangian_complete (by omega) (by omega)]
  have hd0 := dval_nonneg r (Fintype.card α - 1)
  set ψ : Fin A.card → V := fun j => (A.equivFin.symm j : V) with hψ
  have hψi : Function.Injective ψ := fun i j hij => A.equivFin.symm.injective (Subtype.ext hij)
  have hψA : univ.image ψ = A := by
    ext v; simp only [mem_image, mem_univ, true_and, hψ]
    constructor
    · rintro ⟨j, rfl⟩; exact (A.equivFin.symm j).2
    · intro hv; exact ⟨A.equivFin ⟨v, hv⟩, by simp⟩
  set G' : Finset (Finset (Fin A.card)) := univ.filter (fun f => f.image ψ ∈ G) with hG'
  have hGu : IsUniform r G' := fun f hf => by
    rw [← hG _ (mem_filter.1 hf).2, card_image_of_injective _ hψi]
  have hpull : ∀ y : V → ℝ, lagPoly r (G.filter (fun e => e ⊆ A)) y =
      lagPoly r G' (fun j => y (ψ j)) := by
    intro y
    unfold lagPoly
    congr 1
    symm
    refine sum_nbij (fun f => f.image ψ) ?_ ?_ ?_ ?_
    · intro f hf
      refine mem_filter.2 ⟨(mem_filter.1 hf).2, ?_⟩
      exact (image_subset_image (subset_univ f)).trans hψA.le
    · intro f _ g _ hfg
      exact image_injective hψi hfg
    · intro e he
      have he' := mem_filter.1 he
      obtain ⟨f, -, hf⟩ := subset_image_iff.1 (he'.2.trans hψA.ge)
      exact ⟨f, mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [hf]; exact he'.1⟩), hf⟩
    · intro f _
      rw [prod_image fun a _ b _ hab => hψi hab]
  by_cases hemb : Embeds F G'
  · obtain ⟨φ, h1, h2⟩ := hemb
    refine ⟨fun i => ψ (φ i), hψi.comp h1, fun i => (A.equivFin.symm (φ i)).2, fun e he => ?_⟩
    have := (mem_filter.1 (h2 e he)).2
    rwa [image_image] at this
  exfalso
  have h1 := lagrangian_le_density hGu hemb
  rw [hdens] at h1
  have h2 : lagrangian r (G.filter (fun e => e ⊆ A)) ≤ dval r (Fintype.card α - 1) := by
    refine Real.sSup_le ?_ hd0
    rintro _ ⟨y, hy, rfl⟩
    rw [hpull]
    set σ := ∑ j, y (ψ j) with hσ
    have hσ0 : 0 ≤ σ := sum_nonneg fun j _ => hy.1 _
    have hσ1 : σ ≤ 1 := by
      rw [hσ, ← sum_image (f := y) fun a _ b _ hab => hψi hab, hψA, ← hy.2]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hy.1 i
    rcases hσ0.eq_or_lt with h0 | h0
    · refine le_trans (le_of_eq ?_) hd0
      unfold lagPoly
      rw [sum_eq_zero, mul_zero]
      intro f hf
      obtain ⟨j, hj⟩ : f.Nonempty := by
        rw [← card_pos, hGu f hf]; omega
      exact prod_eq_zero hj
        ((sum_eq_zero_iff_of_nonneg fun j _ => hy.1 (ψ j)).1 h0.symm j (mem_univ j))
    · have hz : (fun j => 1 / σ * y (ψ j)) ∈ simplex (Fin A.card) := by
        refine ⟨fun j => mul_nonneg (by positivity) (hy.1 _), ?_⟩
        rw [← mul_sum, ← hσ]; field_simp
      have h3 := (lagPoly_le_lagrangian r G' hz).trans h1
      rw [lagPoly_scale hGu] at h3
      have h4 : 1 ≤ (1 / σ) ^ r := one_le_pow₀ (by rw [le_div_iff₀ h0]; linarith)
      have h5 : 0 ≤ lagPoly r G' (fun j => y (ψ j)) :=
        mul_nonneg (by positivity) (sum_nonneg fun f _ => prod_nonneg fun j _ => hy.1 _)
      nlinarith
  linarith

/-- Copies on disjoint vertex sets combine to a copy of the disjoint union. -/
theorem embeds_union {α β V : Type*} [Fintype V] [DecidableEq α] [DecidableEq β] [DecidableEq V]
    {F₁ : Finset (Finset α)} {F₂ : Finset (Finset β)} {G : Finset (Finset V)} {A B : Finset V}
    (hAB : Disjoint A B)
    (h₁ : ∃ φ : α → V, Function.Injective φ ∧ (∀ i, φ i ∈ A) ∧ ∀ e ∈ F₁, e.image φ ∈ G)
    (h₂ : ∃ φ : β → V, Function.Injective φ ∧ (∀ i, φ i ∈ B) ∧ ∀ e ∈ F₂, e.image φ ∈ G) :
    Embeds (disjointUnion F₁ F₂) G := by
  obtain ⟨φ, p1, p2, p3⟩ := h₁
  obtain ⟨χ, q1, q2, q3⟩ := h₂
  refine ⟨Sum.elim φ χ, p1.sumElim q1 fun i j hij =>
    disjoint_left.1 hAB (p2 i) (hij ▸ q2 j), ?_⟩
  intro e he
  rcases mem_union.1 he with h | h
  · obtain ⟨f, hf, rfl⟩ := mem_image.1 h
    rw [map_eq_image, image_image]
    exact p3 f hf
  · obtain ⟨f, hf, rfl⟩ := mem_image.1 h
    rw [map_eq_image, image_image]
    exact q3 f hf

/-- A pattern on `N + 1` vertices is perfect if every host with Lagrangian above that of the
complete graph on `N` vertices contains it. -/
theorem perfect_of_hosts {γ : Type*} [Fintype γ] {r N : ℕ} (hr : 3 ≤ r) (hN : r ≤ N)
    (hcard : Fintype.card γ = N + 1) {F : Finset (Finset γ)}
    (h : ∀ (n : ℕ) (G : Finset (Finset (Fin n))) (x : Fin n → ℝ), IsUniform r G →
      x ∈ simplex (Fin n) → IsMaxOn (lagPoly r G) (simplex (Fin n)) x →
      dval r N < lagPoly r G x → Embeds F G) :
    IsLagrangianPerfect r F ∧ lagrangianDensity r F = dval r N := by
  have key : lagrangianDensity r F = dval r N := by
    unfold lagrangianDensity
    apply IsGreatest.csSup_eq
    refine ⟨⟨N, complete r N, complete_uniform r _, ?_,
      lagrangian_complete (by omega) (by omega)⟩, ?_⟩
    · rintro ⟨φ, hφ, -⟩
      have := Fintype.card_le_of_injective φ hφ
      rw [hcard, Fintype.card_fin] at this
      omega
    rintro _ ⟨n, G, hG, hfree, rfl⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : simplex (Fin 0) = ∅ := by ext x; simp [simplex]
      unfold lagrangian
      rw [this, Set.image_empty, Real.sSup_empty]
      exact dval_nonneg r _
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨x, hx, hmax, heq⟩ := exists_maximizer r G
    rw [heq]
    by_contra hcon
    push Not at hcon
    exact hfree (h n G x hG hx hmax hcon)
  refine ⟨?_, key⟩
  unfold IsLagrangianPerfect
  rw [key, hcard, Nat.add_sub_cancel, lagrangian_complete (by omega) (by omega)]

/-- A weighting supported on `N` vertices has value at most that of the complete graph. -/
theorem lagPoly_le_of_support {n r N : ℕ} (hr : 3 ≤ r) {G : Finset (Finset (Fin n))}
    (hG : IsUniform r G) {x : Fin n → ℝ} (hx : x ∈ simplex (Fin n))
    (hS : (univ.filter (fun i => 0 < x i)).card = N) : lagPoly r G x ≤ dval r N := by
  have := (lagPoly_le_complete hG hx.1).trans (clique_bound (by omega) hx.1 hx.2)
  rwa [hS] at this

/-- **Equality.** A host avoiding the union whose Lagrangian attains the density has each optimal
weighting uniform on a clique with `a + b - 1` vertices. -/
theorem disjoint_union_extremal (r : ℕ) (hr : 3 ≤ r) : ∃ N₀ : ℕ,
    ∀ (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (F₁ : Finset (Finset α)) (F₂ : Finset (Finset β)),
      r ≤ Fintype.card α → r ≤ Fintype.card β →
      N₀ ≤ Fintype.card α + Fintype.card β →
      IsLagrangianPerfect r F₁ → IsLagrangianPerfect r F₂ →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Finset (Finset V)) (x : V → ℝ),
        IsUniform r G → ¬ Embeds (disjointUnion F₁ F₂) G → x ∈ simplex V →
        IsMaxOn (lagPoly r G) (simplex V) x →
        dval r (Fintype.card α + Fintype.card β - 1) ≤ lagPoly r G x →
        ∃ S : Finset V, S.card = Fintype.card α + Fintype.card β - 1 ∧ powersetCard r S ⊆ G ∧
          ∀ i, x i = if i ∈ S then
            1 / ((Fintype.card α + Fintype.card β - 1 : ℕ) : ℝ) else 0 := by
  obtain ⟨N₀, hN₀, hsplit⟩ := splitting hr
  refine ⟨N₀ + 1, ?_⟩
  intro α β _ _ _ _ F₁ F₂ ha hb hN h₁ h₂ V _ _ G x hG hfree hx hmax hP
  rcases hsplit G x _ _ hG hx hmax ha hb (by omega) hP with h | ⟨A, B, hAB, -, -, hA, hB⟩
  · exact h
  · exact absurd (embeds_union hAB (embeds_in hr ha h₁ hG hA) (embeds_in hr hb h₂ hG hB)) hfree

/-- **Yan and Peng's disjoint-union conjecture.** For every `r ≥ 3` there is `N₀` such that the
disjoint union of two Lagrangian-perfect `r`-uniform hypergraphs of orders `a, b ≥ r` with
`a + b ≥ N₀` is Lagrangian-perfect. -/
theorem disjoint_union_lagrangian_perfect (r : ℕ) (hr : 3 ≤ r) : ∃ N₀ : ℕ,
    ∀ (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (F₁ : Finset (Finset α)) (F₂ : Finset (Finset β)),
      IsUniform r F₁ → IsUniform r F₂ → r ≤ Fintype.card α → r ≤ Fintype.card β →
      N₀ ≤ Fintype.card α + Fintype.card β →
      IsLagrangianPerfect r F₁ → IsLagrangianPerfect r F₂ →
      IsLagrangianPerfect r (disjointUnion F₁ F₂) ∧
        lagrangianDensity r (disjointUnion F₁ F₂) =
          ((Fintype.card α + Fintype.card β - 1).descFactorial r : ℝ) /
            ((Fintype.card α + Fintype.card β - 1 : ℕ) : ℝ) ^ r := by
  obtain ⟨N₀, h⟩ := disjoint_union_extremal r hr
  refine ⟨N₀, ?_⟩
  intro α β _ _ _ _ F₁ F₂ _ _ ha hb hN h₁ h₂
  have hcrit := h α β F₁ F₂ ha hb hN h₁ h₂
  refine perfect_of_hosts hr (by omega) (by rw [Fintype.card_sum]; omega) ?_
  intro n G x hG hx hmax hcon
  by_contra hfree
  obtain ⟨S, hS, -, hxS⟩ := hcrit (Fin n) G x hG hfree hx hmax hcon.le
  refine absurd (lagPoly_le_of_support hr hG hx (N := Fintype.card α + Fintype.card β - 1) ?_)
    (not_le.2 hcon)
  rw [← hS]
  congr 1
  have hN0 : (0 : ℝ) < ((Fintype.card α + Fintype.card β - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card α + Fintype.card β - 1)
  ext i
  simp only [mem_filter, mem_univ, true_and]
  rw [hxS i]
  split_ifs with hi
  · exact ⟨fun _ => hi, fun _ => by positivity⟩
  · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hi⟩

/-- **A small component of arbitrary structure.** For every `r ≥ 3` there are `ε > 0` and `b₀`
such that the disjoint union of an arbitrary `r`-uniform hypergraph `F` of order `a ≥ 1` and a
Lagrangian-perfect hypergraph `H` of order `b ≥ b₀` is Lagrangian-perfect whenever `a` and the
maximum degree of `F` are at most `ε b`. -/
theorem small_component_lagrangian_perfect (r : ℕ) (hr : 3 ≤ r) : ∃ ε : ℝ, 0 < ε ∧ ∃ b₀ : ℕ,
    ∀ (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (F : Finset (Finset α)) (H : Finset (Finset β)),
      IsUniform r F → IsUniform r H → 1 ≤ Fintype.card α → b₀ ≤ Fintype.card β →
      (Fintype.card α : ℝ) ≤ ε * Fintype.card β →
      (∀ v, ((F.filter (fun e => v ∈ e)).card : ℝ) ≤ ε * Fintype.card β) →
      IsLagrangianPerfect r H →
      IsLagrangianPerfect r (disjointUnion F H) ∧
        lagrangianDensity r (disjointUnion F H) =
          ((Fintype.card α + Fintype.card β - 1).descFactorial r : ℝ) /
            ((Fintype.card α + Fintype.card β - 1 : ℕ) : ℝ) ^ r := by
  obtain ⟨c₀, N1, hc₀, -, hest⟩ := estimates' hr
  obtain ⟨ε, N2, hε, hplace⟩ := place_small hr hc₀
  refine ⟨ε, hε, ⌈N1⌉₊ + ⌈N2⌉₊ + r, ?_⟩
  intro α β _ _ _ _ F H hF _ ha hb hab hdeg hH
  set a := Fintype.card α with hadef
  set b := Fintype.card β with hbdef
  refine perfect_of_hosts hr (by omega) (by rw [Fintype.card_sum]; omega) ?_
  intro n G x hG hx hmax hcon
  have hcfg := cfg_of_max hr (by omega : r ≤ a + b - 1) hG hx hmax hcon.le
  set N : ℝ := ((a + b - 1 : ℕ) : ℝ) with hNdef
  have hbN : (b : ℝ) ≤ N := Nat.cast_le.2 (by omega)
  have hbR : ((⌈N1⌉₊ + ⌈N2⌉₊ + r : ℕ) : ℝ) ≤ b := Nat.cast_le.2 hb
  push_cast at hbR
  have g1 := Nat.le_ceil N1
  have g2 := Nat.le_ceil N2
  have g3 : (0 : ℝ) ≤ ⌈N1⌉₊ := Nat.cast_nonneg _
  have g4 : (0 : ℝ) ≤ ⌈N2⌉₊ := Nat.cast_nonneg _
  have g5 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hN0 : 0 < N := by linarith
  have hεb : ε * b ≤ ε * N := by gcongr
  rcases hest N _ _ _ hcfg (by linarith) with ⟨h1, -⟩ | hE
  · exfalso
    refine absurd (lagPoly_le_of_support hr hG hx (N := a + b - 1) ?_) (not_le.2 hcon)
    have h2 : ∀ i, x i = if 0 < x i then 1 / N else 0 := by
      intro i
      split_ifs with hi
      · rcases h1 i with h | h
        · exact absurd h (mul_pos hN0 hi).ne'
        · rw [eq_div_iff hN0.ne']; linarith
      · exact le_antisymm (not_lt.1 hi) (hx.1 i)
    have h3 := hx.2
    rw [sum_congr rfl fun i _ => h2 i, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div,
      div_eq_one_iff_eq hN0.ne'] at h3
    exact Nat.cast_injective (R := ℝ) h3
  have hpN : (a : ℝ) / N * N = a := by field_simp
  obtain ⟨φ, p1, p2, p3⟩ := hplace F N _ _ _ ((a : ℝ) / N) hF hcfg hE (by linarith) hpN.symm ha
    (by rw [div_le_iff₀ hN0]; linarith) (fun v => (hdeg v).trans hεb)
  have hu : (1 - (a : ℝ) / N) * N = ((b - 1 : ℕ) : ℝ) := by
    rw [sub_mul, hpN, hNdef, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hu] at p3
  have hdense := lagrangian_of_dense hG p3
  rw [← dval_eq_Dp (by omega) (by omega)] at hdense
  refine embeds_union (A := univ.image φ) (B := (univ.image φ)ᶜ) disjoint_compl_right
    ⟨φ, p1, fun i => mem_image_of_mem φ (mem_univ i), fun e he => ?_⟩
    (embeds_in hr (by omega) hH hG hdense)
  by_contra hc
  refine p2 e he (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, hc⟩)
  rw [card_image_of_injective _ p1, hF e he]

end YanPengDisjointUnions
