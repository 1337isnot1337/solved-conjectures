import Conjectures.SqucoChromaticNumber.Tables
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Push
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Square-complementary graphs with unbounded chromatic number

A graph is *square-complementary* (squco) if its square is isomorphic to its complement.
We formalize `results/squco-chromatic-number/PROOF.md`: for every prime power `q ≡ 3 (mod 4)`
with `q ≥ 43` there is a squco graph on `q ^ 3` vertices with chromatic number and clique number
both `q`. Hence neither number is bounded on squco graphs, which answers Problem 30 of the 2024
Barbados Graph Theory Workshop in the negative.

Main statements: `lemma_one`, `lemma_two`, `lemma_three`, `lemma_four`, `theorem_one`
(`q ≥ 191`, no computation), `theorem_two` (`q ≥ 43`), `squco_unbounded` and
`chromaticNumber_squco_not_bounded`.

In `lemma_one` a set of points of `PG(2,q)` is modelled by the cone of nonzero vectors over it
(`IsCone`), and `offSecant` is the cone of `S°`. `PG(1,q)` is `ℙ K (K × K)`.

The criterion `lemma_one` is due to idyllic47 (https://github.com/idyllic47/squco-chromatic-lean4),
who proved a form of it in Lean for primes. This file is an independent development.
-/

namespace SqucoChromaticNumber

open SimpleGraph Finset
open scoped LinearAlgebra.Projectivization

/-! ## Squares and squco graphs -/

section Square

variable {V W : Type*}

/-- The square of a graph: distinct vertices joined by a path of length one or two. -/
def square (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun a => a.symm)
    (fun ⟨w, a, b⟩ => ⟨w, b.symm, a.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `square` is the usual square: distinct vertices at distance at most two. -/
theorem square_adj_iff_edist (G : SimpleGraph V) (u v : V) :
    (square G).Adj u v ↔ u ≠ v ∧ G.edist u v ≤ 2 := by
  refine and_congr_right fun huv => ⟨?_, fun h => ?_⟩
  · rintro (h | ⟨w, h₁, h₂⟩)
    · exact (edist_le h.toWalk).trans (by simp [Adj.toWalk])
    · exact (edist_le (Walk.cons h₁ (Walk.cons h₂ Walk.nil))).trans (by simp)
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) h)
    rw [← hp] at h
    have hl : p.length ≤ 2 := by exact_mod_cast h
    match p, hl with
    | .nil, _ => exact absurd rfl huv
    | .cons h₁ .nil, _ => exact Or.inl h₁
    | .cons h₁ (.cons h₂ .nil), _ => exact Or.inr ⟨_, h₁, h₂⟩
    | .cons _ (.cons _ (.cons _ _)), hl => simp at hl

/-- A graph is square-complementary if its square is isomorphic to its complement. -/
def IsSquco (G : SimpleGraph V) : Prop := Nonempty (square G ≃g Gᶜ)

/-- There is a squco graph on `n` vertices with chromatic number and clique number `q`. -/
def HasSqucoGraph (n q : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), IsSquco G ∧ G.chromaticNumber = q ∧ G.cliqueNum = q

theorem hasSqucoGraph_of [Fintype V] {G : SimpleGraph V} {n q : ℕ} (hn : Fintype.card V = n)
    (h : IsSquco G) (hχ : G.chromaticNumber = q) (hω : G.cliqueNum = q) :
    HasSqucoGraph n q := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  let H : SimpleGraph (Fin n) := G.comap e.symm
  let f : H ≃g G := ⟨e.symm, Iff.rfl⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · obtain ⟨φ⟩ := h
    let s : square H ≃g square G := ⟨e.symm, fun {a b} => by
      refine and_congr e.symm.injective.ne_iff (or_congr Iff.rfl ?_)
      exact ⟨fun ⟨w, h₁, h₂⟩ => ⟨e w, by simpa [H] using h₁, by simpa [H] using h₂⟩,
        fun ⟨w, h₁, h₂⟩ => ⟨e.symm w, h₁, h₂⟩⟩⟩
    let c : Gᶜ ≃g Hᶜ := ⟨e, fun {a b} => by
      simp [H, compl_adj]⟩
    exact ⟨(s.trans φ).trans c⟩
  · rw [← hχ]
    exact le_antisymm (chromaticNumber_le_of_forall_imp fun _ h => h.of_hom f.toHom)
      (chromaticNumber_le_of_forall_imp fun _ h => h.of_hom f.symm.toHom)
  · rw [← hω]
    unfold cliqueNum
    congr 1
    ext m
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨_, (hs.map (f := e.symm.toEmbedding)).mono (map_le_iff_le_comap.2 le_rfl)⟩
    · rintro ⟨s, hs⟩
      refine ⟨_, (hs.map (f := e.toEmbedding)).mono ?_⟩
      exact map_le_iff_le_comap.2 fun a b hab => by simpa [H] using hab

end Square

/-! ## Point sets that give squco graphs (Lemma 1) -/

section Criterion

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The nonzero vectors over a set of projective points. -/
structure IsCone (K : Type*) [Field K] [Module K V] (D : Set V) : Prop where
  zero : (0 : V) ∉ D
  smul : ∀ c : K, c ≠ 0 → ∀ v ∈ D, c • v ∈ D

/-- The graph on `V` in which distinct `u, v` are adjacent when `u - v ∈ D`. -/
def cayley (D : Set V) : SimpleGraph V := SimpleGraph.fromRel fun u v => u - v ∈ D

/-- The cone of the points which are not in `D` and lie on no secant of `D`. -/
def offSecant (K : Type*) [Field K] [Module K V] (D : Set V) : Set V :=
  {w | w ≠ 0 ∧ w ∉ D ∧ ∀ a ∈ D, ∀ b ∈ D, b ∉ Submodule.span K {a} →
    w ∉ Submodule.span K {a, b}}

variable {D : Set V}

theorem IsCone.neg_mem (hD : IsCone K D) {v : V} (hv : v ∈ D) : -v ∈ D := by
  simpa using hD.smul (-1) (by simp) v hv

theorem cayley_adj (hD : IsCone K D) (u v : V) : (cayley D).Adj u v ↔ u - v ∈ D := by
  refine ⟨?_, fun h => ⟨?_, Or.inl h⟩⟩
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa using hD.neg_mem h
  · rintro rfl
    exact hD.zero (by simpa using h)

theorem offSecant_isCone (hD : IsCone K D) : IsCone K (offSecant K D) := by
  refine ⟨fun h => h.1 rfl, fun c hc w hw => ⟨smul_ne_zero hc hw.1, fun h => hw.2.1 ?_,
    fun a ha b hb hab h => hw.2.2 a ha b hb hab ?_⟩⟩
  · simpa [smul_smul, hc] using hD.smul c⁻¹ (inv_ne_zero hc) _ h
  · simpa [smul_smul, hc] using Submodule.smul_mem _ c⁻¹ h

/-- The complement of the square of `cayley D` is the graph of the points left over. -/
theorem compl_square_cayley (hD : IsCone K D) :
    (square (cayley D))ᶜ = cayley (offSecant K D) := by
  ext u v
  rw [compl_adj, cayley_adj (offSecant_isCone hD)]
  constructor
  · rintro ⟨huv, h⟩
    have hd : u - v ≠ 0 := sub_ne_zero.2 huv
    have h1 : u - v ∉ D := fun h1 => h ⟨huv, Or.inl ((cayley_adj hD _ _).2 h1)⟩
    refine ⟨hd, h1, fun a ha b hb _ hm => h ⟨huv, Or.inr ?_⟩⟩
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hm
    have hx : x ≠ 0 := by
      rintro rfl
      rw [zero_smul, zero_add] at hxy
      refine h1 (hxy ▸ hD.smul y ?_ b hb)
      rintro rfl
      exact hd (by simpa using hxy.symm)
    have hy : y ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at hxy
      exact h1 (hxy ▸ hD.smul x hx a ha)
    refine ⟨u - x • a, (cayley_adj hD _ _).2 (by simpa using hD.smul x hx a ha),
      (cayley_adj hD _ _).2 ?_⟩
    have : u - x • a - v = y • b := by rw [sub_right_comm, ← hxy]; abel
    exact this ▸ hD.smul y hy b hb
  · rintro ⟨hd, h1, h2⟩
    have huv : u ≠ v := sub_ne_zero.1 hd
    refine ⟨huv, fun ⟨_, h⟩ => ?_⟩
    rcases h with h | ⟨w, ha, hb⟩
    · exact h1 ((cayley_adj hD _ _).1 h)
    rw [cayley_adj hD] at ha hb
    have hsum : u - v = (u - w) + (w - v) := by abel
    by_cases hab : w - v ∈ Submodule.span K {u - w}
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hab
      have e : u - v = (1 + c) • (u - w) := by rw [hsum, ← hc, add_smul, one_smul]
      refine h1 (e ▸ hD.smul _ ?_ _ ha)
      intro h0
      exact hd (by rw [e, h0, zero_smul])
    · exact h2 _ ha _ hb hab (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩)

/-- If a linear automorphism maps `D` onto the points left over, `cayley D` is squco. -/
theorem isSquco_cayley (hD : IsCone K D) (L : V ≃ₗ[K] V)
    (hL : ∀ v, L v ∈ offSecant K D ↔ v ∈ D) : IsSquco (cayley D) := by
  refine ⟨⟨L.symm.toEquiv, fun {u v} => ?_⟩⟩
  show (cayley D)ᶜ.Adj (L.symm u) (L.symm v) ↔ (square (cayley D)).Adj u v
  rcases eq_or_ne u v with rfl | huv
  · simp
  have key : (cayley D).Adj (L.symm u) (L.symm v) ↔ (square (cayley D))ᶜ.Adj u v := by
    rw [compl_square_cayley hD, cayley_adj (offSecant_isCone hD), cayley_adj hD,
      ← map_sub, ← hL, L.apply_symm_apply]
  rw [compl_adj, key, compl_adj]
  simp [huv, L.symm.injective.ne huv]

/-- A point of `D` and a line missing `D` give clique number and chromatic number `q`. -/
theorem cayley_numbers [Fintype K] [Finite V] (hD : IsCone K D) (hne : D.Nonempty)
    (f : V →ₗ[K] K) (hf : ∀ v ∈ D, f v ≠ 0) :
    (cayley D).chromaticNumber = Fintype.card K ∧ (cayley D).cliqueNum = Fintype.card K := by
  classical
  obtain ⟨p, hp⟩ := hne
  have hp0 : p ≠ 0 := fun h => hD.zero (h ▸ hp)
  have hclique : (cayley D).IsClique (univ.image fun c : K => c • p : Set V) := by
    intro a ha b hb hab
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨c', rfl⟩ := hb
    rw [cayley_adj hD, ← sub_smul]
    exact hD.smul _ (sub_ne_zero.2 fun h => hab (by rw [h])) p hp
  have h1 : Fintype.card K ≤ (cayley D).cliqueNum := by
    have := hclique.card_le_cliqueNum
    rwa [card_image_of_injective _ (smul_left_injective K hp0), card_univ] at this
  have h2 : (cayley D).chromaticNumber ≤ Fintype.card K := by
    have C : (cayley D).Coloring K := Coloring.mk f fun {u v} h e =>
      hf _ ((cayley_adj hD u v).1 h) (by rw [map_sub, e, sub_self])
    exact C.colorable.chromaticNumber_le
  have h3 := cliqueNum_le_chromaticNumber (G := cayley D)
  have h4 : ((cayley D).cliqueNum : ℕ∞) ≤ Fintype.card K := h3.trans h2
  have h5 : (cayley D).cliqueNum = Fintype.card K := le_antisymm (by exact_mod_cast h4) h1
  exact ⟨le_antisymm h2 (h5 ▸ h3), h5⟩

/-- **Lemma 1.** If an invertible linear map maps `S` onto `S°`, then `G_S` is squco. If `S` is
nonempty, `G_S` has a clique of size `q`; if moreover some line misses `S`, then `χ = ω = q`. -/
theorem lemma_one [Fintype K] [Finite V] (hD : IsCone K D) (L : V ≃ₗ[K] V)
    (hL : L '' D = offSecant K D) :
    IsSquco (cayley D) ∧
    (D.Nonempty → ∃ s, (cayley D).IsNClique (Fintype.card K) s) ∧
    (D.Nonempty → (∃ f : V →ₗ[K] K, ∀ v ∈ D, f v ≠ 0) →
      (cayley D).chromaticNumber = Fintype.card K ∧ (cayley D).cliqueNum = Fintype.card K) := by
  classical
  refine ⟨isSquco_cayley hD L fun v => ?_, fun ⟨p, hp⟩ => ?_,
    fun hne ⟨f, hf⟩ => cayley_numbers hD hne f hf⟩
  · rw [← hL, L.injective.mem_set_image]
  · have hp0 : p ≠ 0 := fun h => hD.zero (h ▸ hp)
    refine ⟨univ.image fun c : K => c • p, ?_,
      by rw [card_image_of_injective _ (smul_left_injective K hp0), card_univ]⟩
    intro a ha b hb hab
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨c', rfl⟩ := hb
    rw [cayley_adj hD, ← sub_smul]
    exact hD.smul _ (sub_ne_zero.2 fun h => hab (by rw [h])) p hp

end Criterion

/-! ## Halves of a conic (Lemmas 2 and 3) -/

section Conic

variable {K : Type*} [Field K]

/-- The parametrisation `(s, t) ↦ (s², st, t²)` of the conic. -/
def vero (v : K × K) : K × K × K := (v.1 ^ 2, v.1 * v.2, v.2 ^ 2)

/-- The cone of the conic points `c(S)`. -/
def coneOf (S : Set (ℙ K (K × K))) : Set (K × K × K) :=
  {w | ∃ v, ∃ hv : v ≠ 0, Projectivization.mk K v hv ∈ S ∧ ∃ m : K, m ≠ 0 ∧ w = m • vero v}

theorem vero_ne_zero {v : K × K} (hv : v ≠ 0) : vero v ≠ 0 := by
  intro h
  simp only [vero, Prod.mk_eq_zero, pow_eq_zero_iff two_ne_zero] at h
  exact hv (Prod.ext h.1 h.2.2)

theorem mk_eq_mk_of_det {a b : K × K} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.1 * b.2 - a.2 * b.1 = 0) :
    Projectivization.mk K b hb = Projectivization.mk K a ha := by
  rw [Projectivization.mk_eq_mk_iff']
  by_cases h1 : a.1 = 0
  · have h2 : a.2 ≠ 0 := fun h2 => ha (Prod.ext h1 h2)
    have h3 : b.1 = 0 := by simpa [h1, h2] using h
    exact ⟨b.2 / a.2, Prod.ext (by simp [h1, h3]) (by simp [h2])⟩
  · refine ⟨b.1 / a.1, Prod.ext (by simp [h1]) ?_⟩
    simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    linear_combination -h

/-- `c` is injective. -/
theorem mk_eq_of_vero_mem {a b : K × K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : vero b ∈ Submodule.span K {vero a}) :
    Projectivization.mk K b hb = Projectivization.mk K a ha := by
  obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 h
  simp only [vero, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hm
  obtain ⟨h1, h2, h3⟩ := hm
  refine mk_eq_mk_of_det ha hb (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  linear_combination (-a.2 ^ 2) * h1 + (2 * a.1 * a.2) * h2 - a.1 ^ 2 * h3

/-- A line meets the conic in at most two points. -/
theorem mk_eq_of_vero_mem_pair {a b d : K × K} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : vero d ∈ Submodule.span K {vero a, vero b}) :
    Projectivization.mk K d hd = Projectivization.mk K a ha ∨
      Projectivization.mk K d hd = Projectivization.mk K b hb := by
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 h
  have key : x * y * (a.1 * b.2 - a.2 * b.1) ^ 2 = 0 := by
    simp only [vero, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2, h3⟩ := hxy
    linear_combination (y * b.2 ^ 2 + x * a.2 ^ 2) * h1 + d.1 ^ 2 * h3 -
      (x * a.1 * a.2 + y * b.1 * b.2 + d.1 * d.2) * h2
  rcases mul_eq_zero.1 key with h0 | h0
  · rcases mul_eq_zero.1 h0 with h0 | h0
    · refine Or.inr (mk_eq_of_vero_mem hb hd (Submodule.mem_span_singleton.2 ⟨y, ?_⟩))
      simpa [h0] using hxy
    · refine Or.inl (mk_eq_of_vero_mem ha hd (Submodule.mem_span_singleton.2 ⟨x, ?_⟩))
      simpa [h0] using hxy
  · have := mk_eq_mk_of_det ha hb (pow_eq_zero_iff two_ne_zero |>.1 h0)
    obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 this
    have hv : vero b = k ^ 2 • vero a := by
      subst hk
      simp only [vero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    refine Or.inl (mk_eq_of_vero_mem ha hd (Submodule.mem_span_singleton.2 ⟨x + y * k ^ 2, ?_⟩))
    rw [← hxy, hv, add_smul, mul_smul]

/-- The conic point `c(p)` of `PG(2,q)`. -/
noncomputable def conicPoint (p : ℙ K (K × K)) : ℙ K (K × K × K) :=
  Projectivization.mk K (vero p.rep) (vero_ne_zero p.rep_nonzero)

theorem conicPoint_injective : Function.Injective (conicPoint (K := K)) := by
  intro a b h
  obtain ⟨m, hm⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 h
  have := mk_eq_of_vero_mem b.rep_nonzero a.rep_nonzero
    (Submodule.mem_span_singleton.2 ⟨m, hm⟩)
  rwa [a.mk_rep, b.mk_rep] at this

/-- A nonzero vector represents a point of the conic if and only if `x z = y²`. -/
theorem mem_conic_iff {w : K × K × K} (hw : w ≠ 0) :
    w ∈ coneOf Set.univ ↔ w.1 * w.2.2 = w.2.1 ^ 2 := by
  obtain ⟨x, y, z⟩ := w
  constructor
  · rintro ⟨v, _, _, m, _, h⟩
    simp only [vero, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    ring
  · intro h
    dsimp only at h
    by_cases hx : x = 0
    · have hy : y = 0 := (pow_eq_zero_iff two_ne_zero).1 (by rw [← h, hx, zero_mul])
      have hz : z ≠ 0 := fun hz => hw (by simp [hx, hy, hz])
      exact ⟨(0, 1), by simp, trivial, z, hz, by simp [vero, hx, hy]⟩
    · refine ⟨(x, y), by simp [hx], trivial, x⁻¹, inv_ne_zero hx, ?_⟩
      simp only [vero, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      refine ⟨by field_simp, by field_simp, ?_⟩
      rw [← h]
      field_simp

theorem coneOf_isCone (S : Set (ℙ K (K × K))) : IsCone K (coneOf S) := by
  constructor
  · rintro ⟨v, hv, _, m, hm, h⟩
    exact smul_ne_zero hm (vero_ne_zero hv) h.symm
  · rintro c hc w ⟨v, hv, hS, m, hm, rfl⟩
    exact ⟨v, hv, hS, c * m, mul_ne_zero hc hm, by rw [mul_smul]⟩

theorem vero_mem_coneOf {S : Set (ℙ K (K × K))} {v : K × K} (hv : v ≠ 0)
    (h : Projectivization.mk K v hv ∈ S) : vero v ∈ coneOf S :=
  ⟨v, hv, h, 1, one_ne_zero, (one_smul _ _).symm⟩

/-- The map `g (s : t) = (s - t : s + t)`. -/
def gLin (h2 : (2 : K) ≠ 0) : (K × K) ≃ₗ[K] (K × K) where
  toFun v := (v.1 - v.2, v.1 + v.2)
  invFun v := ((v.1 + v.2) / 2, (v.2 - v.1) / 2)
  map_add' a b := Prod.ext (by simp; ring) (by simp; ring)
  map_smul' c a := Prod.ext (by simp; ring) (by simp; ring)
  left_inv v := Prod.ext (by simp; field_simp; ring) (by simp; field_simp; ring)
  right_inv v := Prod.ext (by simp; field_simp; ring) (by simp; field_simp; ring)

/-- The linear map of `K³` induced by `g` on the conic. -/
def coneMap (h2 : (2 : K) ≠ 0) : (K × K × K) ≃ₗ[K] (K × K × K) where
  toFun w := (w.1 - 2 * w.2.1 + w.2.2, w.1 - w.2.2, w.1 + 2 * w.2.1 + w.2.2)
  invFun w := (((w.1 + w.2.2) / 2 + w.2.1) / 2, (w.2.2 - w.1) / 2 / 2,
    ((w.1 + w.2.2) / 2 - w.2.1) / 2)
  map_add' a b := Prod.ext (by simp; ring) (Prod.ext (by simp; ring) (by simp; ring))
  map_smul' c a := Prod.ext (by simp; ring) (Prod.ext (by simp; ring) (by simp; ring))
  left_inv v := Prod.ext (by simp; field_simp; ring)
    (Prod.ext (by simp; field_simp; ring) (by simp; field_simp; ring))
  right_inv v := Prod.ext (by simp; field_simp; ring)
    (Prod.ext (by simp; field_simp; ring) (by simp; field_simp; ring))

theorem coneMap_vero (h2 : (2 : K) ≠ 0) (v : K × K) :
    coneMap h2 (vero v) = vero (gLin h2 v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [coneMap, gLin, vero] <;> ring

/-- The involution `ι_Q` for a point `Q = (x, y, z)` off the conic. -/
def iotaLin (x y z : K) (h : x * z ≠ y ^ 2) : (K × K) ≃ₗ[K] (K × K) :=
  have hD : y ^ 2 - x * z ≠ 0 := sub_ne_zero.2 h.symm
  { toFun := fun v => (y * v.1 - x * v.2, z * v.1 - y * v.2)
    invFun := fun v =>
      ((y * v.1 - x * v.2) / (y ^ 2 - x * z), (z * v.1 - y * v.2) / (y ^ 2 - x * z))
    map_add' := fun a b => Prod.ext (by simp; ring) (by simp; ring)
    map_smul' := fun c a => Prod.ext (by simp; ring) (by simp; ring)
    left_inv := fun v => Prod.ext (by dsimp only; rw [div_eq_iff hD]; ring)
      (by dsimp only; rw [div_eq_iff hD]; ring)
    right_inv := fun v => Prod.ext
      (by dsimp only; rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hD]; ring)
      (by dsimp only; rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hD]; ring) }

theorem iotaLin_apply (x y z : K) (h : x * z ≠ y ^ 2) (v : K × K) :
    iotaLin x y z h v = (y * v.1 - x * v.2, z * v.1 - y * v.2) := rfl

theorem iotaLin_sq (x y z : K) (h : x * z ≠ y ^ 2) (v : K × K) :
    iotaLin x y z h (iotaLin x y z h v) = (y ^ 2 - x * z) • v := by
  refine Prod.ext ?_ ?_ <;> simp [iotaLin_apply] <;> ring

theorem iota_iota (x y z : K) (h : x * z ≠ y ^ 2) (p : ℙ K (K × K)) :
    iotaLin x y z h • iotaLin x y z h • p = p := by
  induction p using Projectivization.ind with
  | _ v hv =>
    simp only [Projectivization.smul_mk, LinearEquiv.smul_def]
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨_, (iotaLin_sq x y z h v).symm⟩

/-- **Lemma 2.** If `b = ι_Q a ≠ a`, then `Q` is on the line through `c(a)` and `c(b)`. -/
theorem lemma_two (x y z : K) (h : x * z ≠ y ^ 2) (a : K × K) (ha : a ≠ 0)
    (hne : iotaLin x y z h • Projectivization.mk K a ha ≠ Projectivization.mk K a ha) :
    (x, y, z) ∈ Submodule.span K {vero a, vero (iotaLin x y z h a)} := by
  set b := iotaLin x y z h a with hb
  have hb0 : b ≠ 0 := by simpa [hb] using ha
  have hΔ : a.1 * b.2 - a.2 * b.1 ≠ 0 := fun h0 => hne (by
    rw [Projectivization.smul_mk]
    exact mk_eq_mk_of_det ha hb0 h0)
  have e : (a.1 * b.2 - a.2 * b.1) • (x, y, z) = vero b - (y ^ 2 - x * z) • vero a := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hb, iotaLin_apply, vero] <;> ring
  have := Submodule.sub_mem (Submodule.span K {vero a, vero b})
    (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    (Submodule.smul_mem _ (y ^ 2 - x * z) (Submodule.subset_span (Set.mem_insert _ _)))
  rw [← e] at this
  simpa [smul_smul, hΔ] using Submodule.smul_mem _ (a.1 * b.2 - a.2 * b.1)⁻¹ this

/-- A half for `g`: invariant under `g²` and mapped by `g` onto its complement. -/
def IsHalf {X : Type*} (g : X → X) (S : Set X) : Prop :=
  ∀ x, (g (g x) ∈ S ↔ x ∈ S) ∧ (g x ∈ S ↔ x ∉ S)

/-- `S` is bad for `ι` if no pair `a ≠ ι a` lies inside `S`. -/
def BadFor {X : Type*} (ι : X → X) (S : Set X) : Prop := ∀ a ∈ S, ι a ∈ S → ι a = a

/-- A half of `PG(1,q)`. -/
def Half (h2 : (2 : K) ≠ 0) (S : Set (ℙ K (K × K))) : Prop := IsHalf (gLin h2 • ·) S

/-- A half (or any set) is good if it is bad for no `ι_Q` with `Q` off the conic. -/
def Good (S : Set (ℙ K (K × K))) : Prop :=
  ∀ (x y z : K) (h : x * z ≠ y ^ 2), ¬ BadFor (iotaLin x y z h • ·) S

/-- `ι_Q` depends only on the point `Q`, so it is enough to test normalised `Q`. -/
theorem good_of_normalised {S : Set (ℙ K (K × K))}
    (h1 : ∀ (y z : K) (h : 1 * z ≠ y ^ 2), ¬ BadFor (iotaLin 1 y z h • ·) S)
    (h0 : ∀ (z : K) (h : 0 * z ≠ (1 : K) ^ 2), ¬ BadFor (iotaLin 0 1 z h • ·) S) : Good S := by
  intro x y z h hbad
  have scale : ∀ (c x' y' z' : K) (hc : c ≠ 0) (h' : x' * z' ≠ y' ^ 2),
      x = c * x' → y = c * y' → z = c * z' → ¬ BadFor (iotaLin x' y' z' h' • ·) S → False := by
    intro c x' y' z' hc h' ex ey ez hg
    have e : ∀ p : ℙ K (K × K), iotaLin x y z h • p = iotaLin x' y' z' h' • p := by
      intro p
      induction p using Projectivization.ind with
      | _ v hv =>
        simp only [Projectivization.smul_mk, LinearEquiv.smul_def]
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨c, ?_⟩
        subst ex ey ez
        refine Prod.ext ?_ ?_ <;> simp [iotaLin_apply] <;> ring
    refine hg fun a ha hb => ?_
    change iotaLin x' y' z' h' • a = a
    rw [← e]
    exact hbad a ha (show iotaLin x y z h • a ∈ S by rw [e]; exact hb)
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy => h (by simp [hx, hy])
    have hn : (0 : K) * (z / y) ≠ 1 ^ 2 := by simp
    exact scale y 0 1 (z / y) hy hn (by simp [hx]) (by simp) (by field_simp) (h0 _ hn)
  · have hn : (1 : K) * (z / x) ≠ (y / x) ^ 2 := by
      intro e
      apply h
      field_simp at e
      linear_combination e
    exact scale x 1 (y / x) (z / x) hx hn (by simp) (by field_simp) (by field_simp) (h1 _ _ hn)

/-- The conclusion of Lemma 3 for one half: the points left over are `c(P ∖ S)`. -/
theorem offSecant_coneOf {S : Set (ℙ K (K × K))} (hg : Good S) :
    offSecant K (coneOf S) = coneOf Sᶜ := by
  ext w
  constructor
  · rintro ⟨hw0, hwS, hsec⟩
    by_cases hc : w.1 * w.2.2 = w.2.1 ^ 2
    · obtain ⟨v, hv, _, m, hm, e⟩ := (mem_conic_iff hw0).2 hc
      exact ⟨v, hv, fun h => hwS ⟨v, hv, h, m, hm, e⟩, m, hm, e⟩
    · refine absurd (hg w.1 w.2.1 w.2.2 hc) (not_not_intro fun a ha hb => ?_)
      by_contra hne
      induction a using Projectivization.ind with
      | _ v hv =>
        have hv' : iotaLin _ _ _ hc v ≠ 0 := by simpa using hv
        have hb' : Projectivization.mk K _ hv' ∈ S := hb
        refine hsec _ (vero_mem_coneOf hv ha) _ (vero_mem_coneOf hv' hb') (fun hm => hne ?_)
          (lemma_two _ _ _ hc v hv hne)
        exact mk_eq_of_vero_mem hv hv' hm
  · rintro ⟨v, hv, hS, m, hm, rfl⟩
    have hmem : ∀ a, a ∈ coneOf S → ∃ u, ∃ hu : u ≠ 0, Projectivization.mk K u hu ∈ S ∧
        ∃ k : K, k ≠ 0 ∧ a = k • vero u := fun a ha => ha
    refine ⟨smul_ne_zero hm (vero_ne_zero hv), fun h => ?_, fun a ha b hb _ h => ?_⟩
    · obtain ⟨u, hu, huS, k, _, e⟩ := hmem _ h
      refine hS (mk_eq_of_vero_mem hu hv (Submodule.mem_span_singleton.2 ⟨m⁻¹ * k, ?_⟩) ▸ huS)
      rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ hm, one_smul]
    · obtain ⟨u, hu, huS, k, _, rfl⟩ := hmem _ ha
      obtain ⟨u', hu', huS', k', _, rfl⟩ := hmem _ hb
      obtain ⟨α, β, e⟩ := Submodule.mem_span_pair.1 h
      have : vero v ∈ Submodule.span K {vero u, vero u'} := by
        refine Submodule.mem_span_pair.2 ⟨m⁻¹ * (α * k), m⁻¹ * (β * k'), ?_⟩
        have e' := congrArg (m⁻¹ • ·) e
        simpa only [smul_add, smul_smul, inv_mul_cancel₀ hm, one_smul] using e'
      rcases mk_eq_of_vero_mem_pair hu hu' hv this with h | h
      · exact hS (h ▸ huS)
      · exact hS (h ▸ huS')

variable [Fintype K]

theorem two_ne_zero_of_card (hq : Fintype.card K % 4 = 3) : (2 : K) ≠ 0 := by
  refine Ring.two_ne_zero fun h => ?_
  have := FiniteField.even_card_iff_char_two.1 h
  omega

theorem not_neg_one_square (hq : Fintype.card K % 4 = 3) (a : K) : a ^ 2 ≠ -1 := by
  intro h
  exact FiniteField.isSquare_neg_one_iff.1 ⟨a, by rw [← h, sq]⟩ hq

/-- The line `x + z = 0` contains no point of the conic. -/
theorem vero_off_line (hq : Fintype.card K % 4 = 3) {v : K × K} (hv : v ≠ 0) :
    (vero v).1 + (vero v).2.2 ≠ 0 := by
  intro h
  simp only [vero] at h
  by_cases h1 : v.1 = 0
  · have h2 : v.2 = 0 := by simpa [h1] using h
    exact hv (Prod.ext h1 h2)
  · refine not_neg_one_square hq (v.2 / v.1) ?_
    field_simp
    linear_combination h

/-- The functional `x + z`. -/
def lineForm : (K × K × K) →ₗ[K] K :=
  LinearMap.fst K K (K × K) + (LinearMap.snd K K K).comp (LinearMap.snd K K (K × K))

omit [Field K] in
theorem card_cube : Fintype.card (K × K × K) = Fintype.card K ^ 3 := by
  simp [Fintype.card_prod]
  ring

/-- **Lemma 3.** A good half gives a squco graph on `q³` vertices with `χ = ω = q`. -/
theorem lemma_three (hq : Fintype.card K % 4 = 3) {S : Set (ℙ K (K × K))}
    (hS : Half (two_ne_zero_of_card hq) S) (hg : Good S) :
    IsSquco (cayley (coneOf S)) ∧
      (cayley (coneOf S)).chromaticNumber = Fintype.card K ∧
      (cayley (coneOf S)).cliqueNum = Fintype.card K := by
  set h2 := two_ne_zero_of_card hq
  have hD := coneOf_isCone S
  constructor
  · refine isSquco_cayley hD (coneMap h2) fun w => ?_
    rw [offSecant_coneOf hg]
    constructor
    · rintro ⟨u, hu, huS, m, hm, e⟩
      set v := (gLin h2).symm u with hv
      have hv0 : v ≠ 0 := by simpa [hv] using hu
      have hu' : u = gLin h2 v := by simp [hv]
      have hw : w = m • vero v := (coneMap h2).injective (by
        rw [e, map_smul, coneMap_vero, ← hu'])
      refine ⟨v, hv0, ?_, m, hm, hw⟩
      by_contra hvS
      refine huS ?_
      have := (hS (Projectivization.mk K v hv0)).2.2 hvS
      simpa only [Projectivization.smul_mk, LinearEquiv.smul_def, ← hu'] using this
    · rintro ⟨v, hv, hvS, m, hm, rfl⟩
      have hv' : gLin h2 v ≠ 0 := by simpa using hv
      refine ⟨gLin h2 v, hv', fun h => ?_, m, hm, by rw [map_smul, coneMap_vero]⟩
      exact (hS (Projectivization.mk K v hv)).2.1 h hvS
  · refine cayley_numbers hD ?_ lineForm ?_
    · have h10 : ((1, 0) : K × K) ≠ 0 := by simp
      by_cases h : Projectivization.mk K _ h10 ∈ S
      · exact ⟨_, vero_mem_coneOf h10 h⟩
      · have h' : gLin h2 ((1, 0) : K × K) ≠ 0 := by simp
        exact ⟨_, vero_mem_coneOf h' ((hS _).2.2 h)⟩
    · rintro w ⟨v, hv, _, m, hm, rfl⟩
      rw [map_smul]
      exact smul_ne_zero hm (vero_off_line hq hv)

/-- A good half of `PG(1,q)` gives the graph on `Fin (q³)`. -/
theorem hasSqucoGraph_of_good (hq : Fintype.card K % 4 = 3) {S : Set (ℙ K (K × K))}
    (hS : Half (two_ne_zero_of_card hq) S) (hg : Good S) :
    HasSqucoGraph (Fintype.card K ^ 3) (Fintype.card K) := by
  classical
  obtain ⟨h1, h2, h3⟩ := lemma_three hq hS hg
  exact hasSqucoGraph_of card_cube h1 h2 h3

end Conic

/-! ## Counting bad halves (Lemma 4) -/

section Count

/-- A permutation with `g⁴ = 1` and no point fixed by `g²` has only orbits of size four. -/
theorem exists_orbit_coords {X : Type*} [Finite X] (g : Equiv.Perm X) (h4 : g ^ 4 = 1)
    (h2 : ∀ x, (g ^ 2) x ≠ x) :
    ∃ (O : Type) (_ : Fintype O) (e : O × ZMod 4 ≃ X), ∀ o i, e (o, i + 1) = g (e (o, i)) := by
  classical
  let s := Equiv.Perm.SameCycle.setoid g
  let Q := Quotient s
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin Q
  have hmod : ∀ m : ℕ, g ^ m = g ^ (m % 4) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, h4, one_pow, one_mul]
  have hadd : ∀ i j : ZMod 4, g ^ (i + j).val = g ^ i.val * g ^ j.val := fun i j => by
    rw [ZMod.val_add, ← hmod, pow_add]
  have hfix : ∀ (i : ZMod 4) (x : X), (g ^ i.val) x = x → i = 0 := by
    intro i x h
    have h13 : ∀ y : X, g y ≠ y := fun y hy => h2 y (by simp [pow_two, hy])
    obtain rfl | rfl | rfl | rfl :=
      (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
    · rfl
    · exact absurd (by simpa [show (1 : ZMod 4).val = 1 from rfl] using h) (h13 x)
    · exact absurd (by simpa [show (2 : ZMod 4).val = 2 from rfl] using h) (h2 x)
    · refine absurd ?_ (h13 x)
      have h' : (g ^ 3) x = x := by simpa [show (3 : ZMod 4).val = 3 from rfl] using h
      have : (g ^ 4) x = g x := by
        rw [show (4 : ℕ) = 1 + 3 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply, h']
      simpa [h4, eq_comm] using this
  let e : Fin n × ZMod 4 → X := fun p => (g ^ p.2.val) (f.symm p.1).out
  have hinj : Function.Injective e := by
    rintro ⟨o, i⟩ ⟨o', j⟩ h
    simp only [e] at h
    have hs : s.r (f.symm o).out (f.symm o').out := by
      have a : g.SameCycle (f.symm o).out ((g ^ i.val) (f.symm o).out) :=
        ⟨i.val, by rw [zpow_natCast]⟩
      have b : g.SameCycle (f.symm o').out ((g ^ j.val) (f.symm o').out) :=
        ⟨j.val, by rw [zpow_natCast]⟩
      rw [h] at a
      exact a.trans b.symm
    have ho : f.symm o = f.symm o' := by
      have := Quotient.sound (s := s) hs
      rwa [Quotient.out_eq, Quotient.out_eq] at this
    have ho' : o = o' := f.symm.injective ho
    subst ho'
    have : i - j = 0 := by
      apply hfix (i - j) (f.symm o).out
      apply (g ^ j.val).injective
      rw [← Equiv.Perm.mul_apply, ← hadd, add_sub_cancel]
      exact h
    rw [sub_eq_zero.1 this]
  have hsurj : Function.Surjective e := by
    intro x
    have hs : g.SameCycle (f.symm (f (Quotient.mk s x))).out x := by
      rw [f.symm_apply_apply]
      exact Quotient.mk_out (s := s) x
    obtain ⟨m, hm⟩ := hs.exists_nat_pow_eq
    refine ⟨(f (Quotient.mk s x), (m : ZMod 4)), ?_⟩
    simp only [e, ZMod.val_natCast, ← hmod]
    exact hm
  refine ⟨Fin n, inferInstance, Equiv.ofBijective e ⟨hinj, hsurj⟩, fun o i => ?_⟩
  change (g ^ (i + 1).val) (f.symm o).out = g ((g ^ i.val) (f.symm o).out)
  rw [add_comm, hadd, show (1 : ZMod 4).val = 1 from rfl, pow_one, Equiv.Perm.mul_apply]

/-- The parity of an element of `ZMod 4`. -/
def par (i : ZMod 4) : Bool := i.val % 2 == 1

theorem par_add_one (i : ZMod 4) : par (i + 1) = !par i := by
  revert i; decide

variable {X O : Type*} (g : Equiv.Perm X) (e : O × ZMod 4 ≃ X)

/-- The half selected by the choices `σ`, one for each orbit. -/
def halfSet (σ : O → Bool) : Set X := {x | par (e.symm x).2 = σ (e.symm x).1}

theorem mem_halfSet (σ : O → Bool) (x : X) :
    x ∈ halfSet e σ ↔ par (e.symm x).2 = σ (e.symm x).1 := Iff.rfl

variable (he : ∀ o i, e (o, i + 1) = g (e (o, i)))
include he

theorem coords_g (x : X) : e.symm (g x) = ((e.symm x).1, (e.symm x).2 + 1) := by
  rw [e.symm_apply_eq, he]
  simp

theorem isHalf_halfSet (σ : O → Bool) : IsHalf g (halfSet e σ) := by
  intro x
  simp only [mem_halfSet, coords_g g e he, par_add_one]
  cases par (e.symm x).2 <;> cases σ (e.symm x).1 <;> simp

/-- Every half is selected by some choice of the orbits. -/
theorem exists_eq_halfSet {S : Set X} (hS : IsHalf g S) : ∃ σ, S = halfSet e σ := by
  classical
  refine ⟨fun o => decide (e (o, 0) ∉ S), ?_⟩
  ext x
  obtain ⟨⟨o, i⟩, rfl⟩ := e.surjective x
  have a0 : e (o, 1) = g (e (o, 0)) := by rw [← he]; rfl
  have a1 : e (o, 2) = g (g (e (o, 0))) := by rw [← a0, ← he]; rfl
  have a2 : e (o, 3) = g (g (g (e (o, 0)))) := by rw [← a1, ← he]; rfl
  obtain rfl | rfl | rfl | rfl :=
    (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
  all_goals rw [mem_halfSet, e.symm_apply_apply]
  · simp [show par 0 = false from rfl]
  · simp [show par 1 = true from rfl, a0, (hS (e (o, 0))).2]
  · simp [show par 2 = false from rfl, a1, (hS (e (o, 0))).1]
  · simp [show par 3 = true from rfl, a2, (hS (g (e (o, 0)))).1, (hS (e (o, 0))).2]

omit he in
theorem halfSet_injective : Function.Injective (halfSet e : (O → Bool) → Set X) := by
  intro σ τ h
  funext o
  have key : ∀ i, par i = σ o ↔ par i = τ o := fun i => by
    have := Set.ext_iff.1 h (e (o, i))
    simpa [mem_halfSet] using this
  have h0 := key 0
  rw [show par 0 = false from rfl] at h0
  cases hσ : σ o <;> cases hτ : τ o <;> simp [hσ, hτ] at h0 ⊢

omit he

/-- The graph on the orbits joining the orbits of `a` and `ι a` for `a ∉ T`. -/
def orbitGraph (ι : X → X) (T : Set X) : SimpleGraph O :=
  SimpleGraph.fromRel fun o o' => ∃ a ∉ T, (e.symm a).1 = o ∧ (e.symm (ι a)).1 = o'

/-- Choices with `a ∈ S ↔ ι a ∉ S` off `T` are determined on each component. -/
theorem card_solutions [Fintype O] [DecidableEq O] (ι : X → X) (T : Set X)
    (B : Finset (O → Bool))
    (hB : ∀ σ ∈ B, ∀ a ∉ T, ι a ≠ a → (a ∈ halfSet e σ ↔ ι a ∉ halfSet e σ)) :
    B.card ≤ 2 ^ Nat.card (orbitGraph e ι T).ConnectedComponent := by
  classical
  set H := orbitGraph e ι T
  have _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have step : ∀ σ ∈ B, ∀ τ ∈ B, ∀ u v, H.Adj u v → σ u = τ u → σ v = τ v := by
    rintro σ hσ τ hτ u v ⟨huv, h⟩ hu
    have key : ∀ a ∉ T, (e.symm a).1 ≠ (e.symm (ι a)).1 →
        (σ (e.symm a).1 = τ (e.symm a).1 ↔ σ (e.symm (ι a)).1 = τ (e.symm (ι a)).1) := by
      intro a ha hne
      have hfix : ι a ≠ a := fun h => hne (by rw [h])
      have h1 := hB σ hσ a ha hfix
      have h2 := hB τ hτ a ha hfix
      simp only [mem_halfSet] at h1 h2
      revert h1 h2
      cases par (e.symm a).2 <;> cases par (e.symm (ι a)).2 <;> cases σ (e.symm a).1 <;>
        cases τ (e.symm a).1 <;> cases σ (e.symm (ι a)).1 <;> cases τ (e.symm (ι a)).1 <;> simp
    rcases h with ⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩
    · exact (key a ha huv).1 hu
    · exact (key a ha huv.symm).2 hu
  have walk : ∀ σ ∈ B, ∀ τ ∈ B, ∀ u v, H.Walk u v → σ u = τ u → σ v = τ v := by
    intro σ hσ τ hτ u v p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (step σ hσ τ hτ _ _ h hu)
  have : B.card ≤ (univ : Finset (H.ConnectedComponent → Bool)).card := by
    refine card_le_card_of_injOn (fun σ c => σ c.out) (fun _ _ => mem_univ _) ?_
    intro σ hσ τ hτ h
    funext v
    have hr : H.Reachable (H.connectedComponentMk v).out v :=
      ConnectedComponent.exact (Quot.out_eq _)
    obtain ⟨p⟩ := hr
    exact walk σ hσ τ hτ _ _ p (congrFun h _)
  simpa [Nat.card_eq_fintype_card] using this

/-- Removing the pairs starting at `a` or `ι a` adds at most one component. -/
theorem card_components_remove [Finite O] (ι : X → X) (hι : ∀ x, ι (ι x) = x) (a : X) :
    Nat.card (orbitGraph e ι {a, ι a}).ConnectedComponent ≤
      Nat.card (orbitGraph e ι ∅).ConnectedComponent + 1 := by
  classical
  set H := orbitGraph e ι ∅
  set H' := orbitGraph e ι {a, ι a}
  set o₁ := (e.symm a).1
  set o₂ := (e.symm (ι a)).1
  have step : ∀ u v, H.Adj u v → H'.Adj u v ∨ u = o₁ ∨ u = o₂ := by
    rintro u v ⟨huv, h⟩
    rcases h with ⟨b, _, hu, hv⟩ | ⟨b, _, hv, hu⟩
    · by_cases hb : b ∈ ({a, ι a} : Set X)
      · rcases hb with rfl | rfl
        · exact Or.inr (Or.inl hu.symm)
        · exact Or.inr (Or.inr hu.symm)
      · exact Or.inl ⟨huv, Or.inl ⟨b, hb, hu, hv⟩⟩
    · by_cases hb : b ∈ ({a, ι a} : Set X)
      · rcases hb with rfl | rfl
        · exact Or.inr (Or.inr hu.symm)
        · exact Or.inr (Or.inl (by rw [← hu, hι]))
      · exact Or.inl ⟨huv, Or.inr ⟨b, hb, hv, hu⟩⟩
  have walk : ∀ u v, H.Walk u v → H'.Reachable u v ∨ H'.Reachable u o₁ ∨ H'.Reachable u o₂ := by
    intro u v p
    induction p with
    | nil => exact Or.inl (.refl _)
    | @cons u v w h _ ih =>
      rcases step u v h with h' | rfl | rfl
      · exact ih.imp h'.reachable.trans (Or.imp h'.reachable.trans h'.reachable.trans)
      · exact Or.inr (Or.inl (.refl _))
      · exact Or.inr (Or.inr (.refl _))
  have _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  set C := H.connectedComponentMk o₁
  let f : {c : H.ConnectedComponent // c ≠ C} ⊕ Bool → H'.ConnectedComponent :=
    Sum.elim (fun c => H'.connectedComponentMk c.1.out)
      (fun b => H'.connectedComponentMk (bif b then o₁ else o₂))
  have hf : Function.Surjective f := by
    intro d
    induction d using ConnectedComponent.ind with
    | _ v =>
      have h1 : H'.Reachable v o₁ → ∃ y, f y = H'.connectedComponentMk v := fun h =>
        ⟨.inr true, (ConnectedComponent.sound h).symm⟩
      have h2 : H'.Reachable v o₂ → ∃ y, f y = H'.connectedComponentMk v := fun h =>
        ⟨.inr false, (ConnectedComponent.sound h).symm⟩
      by_cases hc : H.connectedComponentMk v = C
      · obtain ⟨p⟩ := ConnectedComponent.exact hc
        rcases walk _ _ p with h | h | h
        exacts [h1 h, h1 h, h2 h]
      · have : H.Reachable v (H.connectedComponentMk v).out :=
          ConnectedComponent.exact (Quot.out_eq _).symm
        obtain ⟨p⟩ := this
        rcases walk _ _ p with h | h | h
        exacts [⟨.inl ⟨_, hc⟩, (ConnectedComponent.sound h).symm⟩, h1 h, h2 h]
  refine (Nat.card_le_card_of_surjective f hf).trans_eq ?_
  have : 0 < Fintype.card H.ConnectedComponent := Fintype.card_pos_iff.2 ⟨C⟩
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  omega

/-- A graph has at most `(vertices + isolated vertices) / 2` components. -/
theorem two_mul_card_components {O : Type*} [Fintype O] [DecidableEq O] (H : SimpleGraph O)
    [DecidableRel H.Adj] :
    2 * Nat.card H.ConnectedComponent ≤
      Fintype.card O + (univ.filter fun o => ∀ o', ¬ H.Adj o o').card := by
  classical
  have _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  set I := univ.filter fun o => ∀ o', ¬ H.Adj o o'
  have hfib : Fintype.card O =
      ∑ c : H.ConnectedComponent, (univ.filter fun o => H.connectedComponentMk o = c).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have hI : I.card =
      ∑ c : H.ConnectedComponent, (I.filter fun o => H.connectedComponentMk o = c).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  rw [hfib, hI, ← sum_add_distrib, Nat.card_eq_fintype_card, ← card_univ, mul_comm,
    ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun c _ => ?_
  induction c using ConnectedComponent.ind with
  | _ v =>
    by_cases hv : ∀ o', ¬ H.Adj v o'
    · have h1 : 0 < (univ.filter fun o => H.connectedComponentMk o =
          H.connectedComponentMk v).card := card_pos.2 ⟨v, by simp⟩
      have h2 : 0 < (I.filter fun o => H.connectedComponentMk o =
          H.connectedComponentMk v).card := card_pos.2 ⟨v, by simp [I, hv]⟩
      omega
    · push Not at hv
      obtain ⟨w, hw⟩ := hv
      have : 1 < (univ.filter fun o => H.connectedComponentMk o =
          H.connectedComponentMk v).card :=
        one_lt_card.2 ⟨v, by simp, w, by simpa using ConnectedComponent.sound hw.symm.reachable,
          hw.ne⟩
      omega

include he in
/-- The counting lemma for an involution `ι` on a set with a free action of order four. -/
theorem card_bad_choices [Fintype X] [DecidableEq X] [Fintype O] [DecidableEq O]
    (hfree : ∀ x, g (g x) ≠ x) (h4 : ∀ x, g (g (g (g x))) = x)
    (ι : X → X) (hι : ∀ x, ι (ι x) = x) (hne : ∃ a, ι a ≠ a)
    (hco : ∀ n < 4, (∃ a, ι a ≠ (g ^ n) a) → (univ.filter fun a => ι a = (g ^ n) a).card ≤ 2)
    (B : Finset (O → Bool)) (hB : ∀ σ ∈ B, BadFor ι (halfSet e σ)) :
    B.card ≤ (Fintype.card X + 1) * 2 ^ (Fintype.card O / 2 + 1) := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨σ₀, hσ₀⟩
  · simp
  set S₀ := halfSet e σ₀ with hS₀
  have hhalf : ∀ σ, IsHalf g (halfSet e σ) := isHalf_halfSet g e he
  have hdiff : ∀ n < 4, ∃ a, ι a ≠ (g ^ n) a := by
    obtain ⟨a₀, ha₀⟩ := hne
    intro n hn
    by_contra hc
    push Not at hc
    interval_cases n
    · exact ha₀ (by simpa using hc a₀)
    · simp only [pow_one] at hc
      exact hfree a₀ (by rw [← hc, ← hc, hι])
    · simp only [pow_two, Equiv.Perm.mul_apply] at hc
      obtain ⟨a, ha⟩ : ∃ a, a ∈ S₀ := by
        by_cases h : a₀ ∈ S₀
        · exact ⟨_, h⟩
        · exact ⟨_, (hhalf σ₀ a₀).2.2 h⟩
      have := hB σ₀ hσ₀ a ha (by rw [hc]; exact (hhalf σ₀ a).1.2 ha)
      exact hfree a (by rw [← hc, this])
    · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply] at hc
      have := hι a₀
      rw [hc, hc, h4] at this
      exact hfree a₀ this
  set F := univ.filter fun a => ι a = a with hF
  have hFcard : F.card ≤ 2 := by
    have := hco 0 (by norm_num) (hdiff 0 (by norm_num))
    simpa [hF] using this
  -- at most eight points are mapped by `ι` into their own orbit
  set Y := univ.filter fun x => (e.symm (ι x)).1 = (e.symm x).1 with hY
  have hpow : ∀ (n : ℕ) (o : O) (i : ZMod 4), (g ^ n) (e (o, i)) = e (o, i + n) := by
    intro n o i
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, ← he, Nat.cast_succ, add_assoc]
  have hYcard : Y.card ≤ 8 := by
    have : Y ⊆ (range 4).biUnion fun n => univ.filter fun a => ι a = (g ^ n) a := by
      intro x hx
      simp only [hY, mem_filter, mem_univ, true_and] at hx
      simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
      refine ⟨((e.symm (ι x)).2 - (e.symm x).2).val, ZMod.val_lt _, ?_⟩
      have := hpow ((e.symm (ι x)).2 - (e.symm x).2).val (e.symm x).1 (e.symm x).2
      rw [Prod.mk.eta, e.apply_symm_apply] at this
      rw [this, ZMod.natCast_zmod_val, add_sub_cancel, ← hx, Prod.mk.eta, e.apply_symm_apply]
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ 2 fun n hn => ?_).trans (by simp)
    exact hco n (mem_range.1 hn) (hdiff n (mem_range.1 hn))
  -- components of the whole graph
  set H := orbitGraph e ι ∅ with hH
  have hcomp : Nat.card H.ConnectedComponent ≤ Fintype.card O / 2 + 1 := by
    set I := univ.filter fun o => ∀ o', ¬ H.Adj o o' with hI
    have hsub : (I ×ˢ (univ : Finset (ZMod 4))).map e.toEmbedding ⊆ Y := by
      intro x hx
      obtain ⟨⟨o, i⟩, hoi, rfl⟩ := mem_map.1 hx
      simp only [mem_product, hI, mem_filter, mem_univ, true_and, and_true] at hoi
      simp only [hY, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding, e.symm_apply_apply]
      by_contra h
      exact hoi _ ⟨Ne.symm h, Or.inl ⟨e (o, i), by simp, by simp, rfl⟩⟩
    have h1 := (card_le_card hsub).trans hYcard
    rw [card_map, card_product, card_univ, ZMod.card] at h1
    have h2 := two_mul_card_components H
    rw [← hI] at h2
    omega
  have hcard : Fintype.card X = 4 * Fintype.card O := by
    rw [← Fintype.card_congr e, Fintype.card_prod, ZMod.card, mul_comm]
  -- the pairs outside the half
  have hsize : ∀ σ, (univ.filter fun a => a ∈ halfSet e σ).card =
      (univ.filter fun a => a ∉ halfSet e σ).card := by
    intro σ
    refine card_equiv g fun a => ?_
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h hg
      exact (hhalf σ a).2.1 hg h
    · intro h
      by_contra ha
      exact h ((hhalf σ a).2.2 ha)
  have hexc : ∀ σ ∈ B,
      (univ.filter fun a => a ∉ halfSet e σ ∧ ι a ∉ halfSet e σ ∧ ι a ≠ a).card ≤ 2 := by
    intro σ hσ
    set S := halfSet e σ
    set E := univ.filter fun a => a ∉ S ∧ ι a ∉ S ∧ ι a ≠ a with hE
    set P := univ.filter fun a => a ∈ S with hP
    set R := univ.filter fun a => a ∉ S with hR
    have himg : (P \ F).image ι ∪ E ⊆ R \ F := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
        simp only [mem_sdiff, hP, hR, hF, mem_filter, mem_univ, true_and] at ha ⊢
        refine ⟨fun h => ha.2 (hB σ hσ a ha.1 h), fun h => ha.2 ?_⟩
        rw [hι] at h
        exact h.symm
      · simp only [hE, mem_sdiff, hR, hF, mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, hx.2.2⟩
    have hdisj : Disjoint ((P \ F).image ι) E := by
      rw [Finset.disjoint_left]
      intro x hx hxE
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      simp only [hE, mem_sdiff, hP, mem_filter, mem_univ, true_and, hι] at ha hxE
      exact hxE.2.1 ha.1
    have h1 := card_le_card himg
    rw [card_union_of_disjoint hdisj, card_image_of_injective _
      (Function.LeftInverse.injective hι), card_sdiff, card_sdiff] at h1
    have h2 : P.card = R.card := hsize σ
    have h3 : (F ∩ P).card ≤ F.card := card_le_card inter_subset_left
    have h4' : (F ∩ P).card ≤ P.card := card_le_card inter_subset_right
    omega
  -- representatives of the pairs
  let r := Fintype.equivFin X
  set M := univ.filter fun a => r a < r (ι a) with hM
  have hMcard : 2 * M.card ≤ Fintype.card X := by
    have hd : Disjoint M (M.image ι) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx'
      simp only [hM, mem_filter, mem_univ, true_and, hι] at ha hx
      exact lt_asymm ha hx
    have := card_le_univ (M ∪ M.image ι)
    rw [card_union_of_disjoint hd,
      card_image_of_injective _ (Function.LeftInverse.injective hι)] at this
    omega
  set sol : Set X → Finset (O → Bool) := fun T => univ.filter fun σ =>
    ∀ a ∉ T, ι a ≠ a → (a ∈ halfSet e σ ↔ ι a ∉ halfSet e σ) with hsol
  have hsolcard : ∀ T, (sol T).card ≤ 2 ^ Nat.card (orbitGraph e ι T).ConnectedComponent :=
    fun T => card_solutions e ι T _ fun σ hσ => (mem_filter.1 hσ).2
  have hcover : B ⊆ sol ∅ ∪ M.biUnion fun a => sol {a, ι a} := by
    intro σ hσ
    have mk : ∀ T : Set X, (∀ a, a ∉ halfSet e σ → ι a ∉ halfSet e σ → ι a ≠ a → a ∈ T) →
        σ ∈ sol T := by
      intro T hT
      simp only [hsol, mem_filter, mem_univ, true_and]
      intro a ha hfix
      constructor
      · intro h h'
        exact hfix (hB σ hσ a h h')
      · intro h
        by_contra h'
        exact ha (hT a h' h hfix)
    by_cases hex : ∃ a, a ∉ halfSet e σ ∧ ι a ∉ halfSet e σ ∧ ι a ≠ a
    · obtain ⟨a, ha1, ha2, ha3⟩ := hex
      obtain ⟨b, hb1, hb2, hb3, hbM⟩ : ∃ b, b ∉ halfSet e σ ∧ ι b ∉ halfSet e σ ∧ ι b ≠ b ∧
          b ∈ M := by
        rcases lt_or_gt_of_ne (r.injective.ne ha3.symm) with h | h
        · exact ⟨a, ha1, ha2, ha3, by simpa [hM] using h⟩
        · exact ⟨ι a, ha2, by rwa [hι], by rw [hι]; exact ha3.symm, by simpa [hM, hι] using h⟩
      refine mem_union_right _ (mem_biUnion.2 ⟨b, hbM, mk _ fun c hc1 hc2 hc3 => ?_⟩)
      by_contra hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
      have hsub : ({b, ι b, c, ι c} : Finset X) ⊆
          univ.filter fun a => a ∉ halfSet e σ ∧ ι a ∉ halfSet e σ ∧ ι a ≠ a := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        simp only [mem_filter, mem_univ, true_and]
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨hb1, hb2, hb3⟩
        · exact ⟨hb2, by rwa [hι], by rw [hι]; exact hb3.symm⟩
        · exact ⟨hc1, hc2, hc3⟩
        · exact ⟨hc2, by rwa [hι], by rw [hι]; exact hc3.symm⟩
      have h3 : 2 < ({b, ι b, c, ι c} : Finset X).card :=
        two_lt_card.2 ⟨b, by simp, ι b, by simp, c, by simp, hb3.symm, Ne.symm hc.1,
          Ne.symm hc.2⟩
      have := (card_le_card hsub).trans (hexc σ hσ)
      omega
    · push Not at hex
      exact mem_union_left _ (mk _ fun a h1 h2 h3 => (h3 (hex a h1 h2)).elim)
  have h0 : (sol ∅).card ≤ 2 ^ (Fintype.card O / 2 + 1) :=
    (hsolcard ∅).trans (Nat.pow_le_pow_right two_pos hcomp)
  have h1 : (M.biUnion fun a => sol {a, ι a}).card ≤
      M.card * (2 * 2 ^ (Fintype.card O / 2 + 1)) := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun a _ => ?_).trans_eq
      (smul_eq_mul _ _))
    rw [← pow_succ']
    exact (hsolcard _).trans (Nat.pow_le_pow_right two_pos
      ((card_components_remove e ι hι a).trans (Nat.add_le_add_right hcomp 1)))
  refine (card_le_card hcover).trans ((card_union_le _ _).trans ((add_le_add h0 h1).trans ?_))
  rw [← mul_assoc, add_comm (Fintype.card X), add_mul, one_mul, mul_comm M.card 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hMcard) _

end Count

/-! ## Theorem 1 -/

section Projective

variable {K : Type*} [Field K] [Fintype K]

noncomputable instance : Fintype (ℙ K (K × K)) := Fintype.ofFinite _

theorem card_line : Fintype.card (ℙ K (K × K)) = Fintype.card K + 1 := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact Projectivization.card_of_finrank_two K (K × K) (by simp)

/-- Two linear maps that differ on `PG(1,q)` agree in at most two points. -/
theorem card_agree [DecidableEq (ℙ K (K × K))] (A B : (K × K) ≃ₗ[K] (K × K))
    (h : ∃ p : ℙ K (K × K), A • p ≠ B • p) :
    (univ.filter fun p : ℙ K (K × K) => A • p = B • p).card ≤ 2 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 (not_le.1 hc)
  simp only [mem_filter, mem_univ, true_and] at ha hb hc
  set M := B⁻¹ * A with hM
  have fixed : ∀ p : ℙ K (K × K), A • p = B • p → M • p = p := fun p hp => by
    rw [hM, mul_smul, hp, inv_smul_smul]
  have eig : ∀ (v : K × K) (hv : v ≠ 0), A • Projectivization.mk K v hv =
      B • Projectivization.mk K v hv → ∃ l : K, M v = l • v := by
    intro v hv hp
    have := fixed _ hp
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at this
    obtain ⟨l, hl⟩ := this
    exact ⟨l, by simpa using hl.symm⟩
  have det : ∀ (p r : ℙ K (K × K)), p ≠ r →
      p.rep.1 * r.rep.2 - p.rep.2 * r.rep.1 ≠ 0 := by
    intro p r hpr h0
    refine hpr ?_
    have := mk_eq_mk_of_det p.rep_nonzero r.rep_nonzero h0
    rw [p.mk_rep, r.mk_rep] at this
    exact this.symm
  obtain ⟨la, hla⟩ := eig a.rep a.rep_nonzero (by rwa [a.mk_rep])
  obtain ⟨lb, hlb⟩ := eig b.rep b.rep_nonzero (by rwa [b.mk_rep])
  obtain ⟨lc, hlc⟩ := eig c.rep c.rep_nonzero (by rwa [c.mk_rep])
  set Δ := a.rep.1 * b.rep.2 - a.rep.2 * b.rep.1 with hΔ
  have hΔ0 : Δ ≠ 0 := det a b hab
  have cramer : ∀ w : K × K, w = ((w.1 * b.rep.2 - w.2 * b.rep.1) / Δ) • a.rep +
      ((a.rep.1 * w.2 - a.rep.2 * w.1) / Δ) • b.rep := by
    intro w
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> field_simp <;> rw [hΔ] <;> ring
  set α := (c.rep.1 * b.rep.2 - c.rep.2 * b.rep.1) / Δ with hα
  set β := (a.rep.1 * c.rep.2 - a.rep.2 * c.rep.1) / Δ with hβ
  have hα0 : α ≠ 0 := by
    refine div_ne_zero (fun h0 => det c b hbc.symm h0) hΔ0
  have hβ0 : β ≠ 0 := by
    refine div_ne_zero (fun h0 => det a c hac h0) hΔ0
  have hcr : c.rep = α • a.rep + β • b.rep := cramer c.rep
  have e : (α * (la - lc)) • a.rep + (β * (lb - lc)) • b.rep = 0 := by
    have : M c.rep = α • M a.rep + β • M b.rep := by
      conv_lhs => rw [hcr]
      rw [map_add, map_smul, map_smul]
    rw [hla, hlb, hlc] at this
    conv_lhs at this => rw [hcr]
    linear_combination (norm := module) -this
  have zero : ∀ x y : K, x • a.rep + y • b.rep = 0 → x = 0 ∧ y = 0 := by
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hx : x * Δ = 0 := by rw [hΔ]; linear_combination b.rep.2 * h1 - b.rep.1 * h2
    have hy : y * Δ = 0 := by rw [hΔ]; linear_combination a.rep.1 * h2 - a.rep.2 * h1
    exact ⟨(mul_eq_zero.1 hx).resolve_right hΔ0, (mul_eq_zero.1 hy).resolve_right hΔ0⟩
  obtain ⟨e1, e2⟩ := zero _ _ e
  have hl1 : la = lc := sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hα0)
  have hl2 : lb = lc := sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hβ0)
  have scalar : ∀ w, M w = lc • w := by
    intro w
    conv_lhs => rw [cramer w]
    conv_rhs => rw [cramer w]
    rw [map_add, map_smul, map_smul, hla, hlb, hl1, hl2]
    module
  obtain ⟨p, hp⟩ := h
  refine hp ?_
  have : M • p = p := by
    conv_lhs => rw [← p.mk_rep]
    conv_rhs => rw [← p.mk_rep]
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨lc, (scalar _).symm⟩
  calc A • p = B • M • p := by rw [hM, mul_smul, smul_inv_smul]
    _ = B • p := by rw [this]

/-- The conic has `q + 1` points. -/
theorem card_conic : (Set.range (conicPoint (K := K))).ncard = Fintype.card K + 1 := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ conicPoint_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, card_line]

/-- A half has `(q + 1) / 2` points. -/
theorem card_half (hq : Fintype.card K % 4 = 3) {S : Set (ℙ K (K × K))}
    (hS : Half (two_ne_zero_of_card hq) S) : S.ncard = (Fintype.card K + 1) / 2 := by
  have himg : (gLin (two_ne_zero_of_card hq) • ·) '' S = Sᶜ := by
    ext p
    obtain ⟨a, rfl⟩ := MulAction.surjective (β := ℙ K (K × K)) (gLin (two_ne_zero_of_card hq)) p
    rw [(MulAction.injective _).mem_set_image, Set.mem_compl_iff]
    exact ⟨fun ha h => (hS a).2.1 h ha, fun h => by_contra fun ha => h ((hS a).2.2 ha)⟩
  have h1 := Set.ncard_add_ncard_compl S
  rw [← himg, Set.ncard_image_of_injective _ (MulAction.injective _),
    Nat.card_eq_fintype_card, card_line] at h1
  omega

/-- The orbits of `g` on `PG(1,q)`: there are `(q + 1) / 4` of them, each of size four. -/
theorem exists_line_coords (hq : Fintype.card K % 4 = 3) :
    ∃ (O : Type) (_ : Fintype O) (e : O × ZMod 4 ≃ ℙ K (K × K)),
      (∀ o i, e (o, i + 1) = gLin (two_ne_zero_of_card hq) • e (o, i)) ∧
      Fintype.card O = (Fintype.card K + 1) / 4 ∧
      (∀ p : ℙ K (K × K), gLin (two_ne_zero_of_card hq) •
        gLin (two_ne_zero_of_card hq) • p ≠ p) ∧
      ∀ p : ℙ K (K × K), gLin (two_ne_zero_of_card hq) • gLin (two_ne_zero_of_card hq) •
        gLin (two_ne_zero_of_card hq) • gLin (two_ne_zero_of_card hq) • p = p := by
  set h2 := two_ne_zero_of_card hq
  have four : ∀ p : ℙ K (K × K), gLin h2 • gLin h2 • gLin h2 • gLin h2 • p = p := by
    intro p
    induction p using Projectivization.ind with
    | _ v hv =>
      simp only [Projectivization.smul_mk, LinearEquiv.smul_def]
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨-4, Prod.ext ?_ ?_⟩ <;> simp [gLin] <;> ring
  have free : ∀ p : ℙ K (K × K), gLin h2 • gLin h2 • p ≠ p := by
    intro p
    induction p using Projectivization.ind with
    | _ v hv =>
      simp only [Projectivization.smul_mk, LinearEquiv.smul_def, ne_eq]
      rw [Projectivization.mk_eq_mk_iff']
      rintro ⟨m, hm⟩
      have h1 := congrArg Prod.fst hm
      have h3 := congrArg Prod.snd hm
      simp only [gLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] at h1 h3
      have a1 : m * v.1 = -2 * v.2 := by linear_combination h1
      have a2 : m * v.2 = 2 * v.1 := by linear_combination h3
      have h4 : (m ^ 2 + 4) * v.1 = 0 := by linear_combination m * a1 - 2 * a2
      rcases mul_eq_zero.1 h4 with h5 | h5
      · refine not_neg_one_square hq (m / 2) ?_
        field_simp
        linear_combination h5
      · have h6 : v.2 = 0 := by
          have : 2 * v.2 = 0 := by rw [h5, mul_zero] at a1; linear_combination a1
          exact (mul_eq_zero.1 this).resolve_left h2
        exact hv (Prod.ext h5 h6)
  set g : Equiv.Perm (ℙ K (K × K)) := MulAction.toPerm (gLin h2) with hg
  obtain ⟨O, _, e, he⟩ := exists_orbit_coords g
    (Equiv.ext fun p => by simpa [pow_succ, hg] using four p)
    (fun p => by simpa [pow_two, hg] using free p)
  refine ⟨O, inferInstance, e, he, ?_, free, four⟩
  have := Fintype.card_congr e
  rw [Fintype.card_prod, ZMod.card, card_line] at this
  omega

/-- There are `2 ^ ((q + 1) / 4)` halves. -/
theorem card_halves (hq : Fintype.card K % 4 = 3) :
    {S : Set (ℙ K (K × K)) | Half (two_ne_zero_of_card hq) S}.ncard =
      2 ^ ((Fintype.card K + 1) / 4) := by
  classical
  obtain ⟨O, _, e, he, hO, _, _⟩ := exists_line_coords hq
  set g : Equiv.Perm (ℙ K (K × K)) := MulAction.toPerm (gLin (two_ne_zero_of_card hq))
  have : {S : Set (ℙ K (K × K)) | Half (two_ne_zero_of_card hq) S} = Set.range (halfSet e) := by
    ext S
    constructor
    · intro hS
      obtain ⟨σ, hσ⟩ := exists_eq_halfSet g e he hS
      exact ⟨σ, hσ.symm⟩
    · rintro ⟨σ, rfl⟩
      exact isHalf_halfSet g e he σ
  rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ (halfSet_injective e),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, hO]

/-- The counting lemma in the coordinates of the orbits. -/
theorem card_bad_line (hq : Fintype.card K % 4 = 3) {O : Type} [Fintype O] [DecidableEq O]
    (e : O × ZMod 4 ≃ ℙ K (K × K))
    (he : ∀ o i, e (o, i + 1) = gLin (two_ne_zero_of_card hq) • e (o, i))
    (hfree : ∀ p : ℙ K (K × K), gLin (two_ne_zero_of_card hq) •
      gLin (two_ne_zero_of_card hq) • p ≠ p)
    (h4 : ∀ p : ℙ K (K × K), gLin (two_ne_zero_of_card hq) • gLin (two_ne_zero_of_card hq) •
      gLin (two_ne_zero_of_card hq) • gLin (two_ne_zero_of_card hq) • p = p)
    (x y z : K) (h : x * z ≠ y ^ 2) (B : Finset (O → Bool))
    (hB : ∀ σ ∈ B, BadFor (iotaLin x y z h • ·) (halfSet e σ)) :
    B.card ≤ (Fintype.card K + 2) * 2 ^ (Fintype.card O / 2 + 1) := by
  classical
  set g : Equiv.Perm (ℙ K (K × K)) := MulAction.toPerm (gLin (two_ne_zero_of_card hq)) with hg
  have gpow : ∀ (n : ℕ) p, (g ^ n) p = (gLin (two_ne_zero_of_card hq)) ^ n • p := by
    intro n p
    have : g ^ n = MulAction.toPerm ((gLin (two_ne_zero_of_card hq)) ^ n) :=
      (map_pow (MulAction.toPermHom ((K × K) ≃ₗ[K] (K × K)) (ℙ K (K × K))) _ n).symm
    rw [this, MulAction.toPerm_apply]
  have hne : ∃ a : ℙ K (K × K), iotaLin x y z h • a ≠ a := by
    by_contra hc
    push Not at hc
    have h10 : ((1, 0) : K × K) ≠ 0 := by simp
    have h01 : ((0, 1) : K × K) ≠ 0 := by simp
    have h11 : ((1, 1) : K × K) ≠ 0 := by simp
    have a := hc (Projectivization.mk K _ h10)
    have b := hc (Projectivization.mk K _ h01)
    have c := hc (Projectivization.mk K _ h11)
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at a b c
    obtain ⟨la, ha⟩ := a
    obtain ⟨lb, hb⟩ := b
    obtain ⟨lc, hc'⟩ := c
    simp only [LinearEquiv.smul_def, iotaLin_apply, Prod.smul_mk, smul_eq_mul, mul_one,
      mul_zero, sub_zero, zero_sub, Prod.mk.injEq] at ha hb hc'
    have hz : z = 0 := ha.2.symm
    have hx : x = 0 := neg_eq_zero.1 hb.1.symm
    have hy : y = 0 := by
      have e1 := hc'.1
      have e2 := hc'.2
      rw [hx] at e1
      rw [hz] at e2
      have : (2 : K) * y = 0 := by linear_combination e2 - e1
      exact (mul_eq_zero.1 this).resolve_left (two_ne_zero_of_card hq)
    exact h (by rw [hx, hy]; ring)
  have := card_bad_choices g e he hfree h4 (iotaLin x y z h • ·) (iota_iota x y z h) hne
    (fun n _ hn => by
      simp only [gpow] at hn ⊢
      exact card_agree _ _ hn) B hB
  rwa [card_line] at this

/-- **Lemma 4.** At most `(q + 2) 2 ^ (k / 2 + 1)` halves are bad for `ι_Q`, `k = (q + 1) / 4`
(the quotient `k / 2` is rounded down). -/
theorem lemma_four (hq : Fintype.card K % 4 = 3) (x y z : K) (h : x * z ≠ y ^ 2) :
    {S : Set (ℙ K (K × K)) | Half (two_ne_zero_of_card hq) S ∧
      BadFor (iotaLin x y z h • ·) S}.ncard ≤
      (Fintype.card K + 2) * 2 ^ ((Fintype.card K + 1) / 4 / 2 + 1) := by
  classical
  obtain ⟨O, _, e, he, hO, hfree, h4⟩ := exists_line_coords hq
  set g : Equiv.Perm (ℙ K (K × K)) := MulAction.toPerm (gLin (two_ne_zero_of_card hq))
  set B := univ.filter fun σ : O → Bool => BadFor (iotaLin x y z h • ·) (halfSet e σ) with hB
  have hsub : {S : Set (ℙ K (K × K)) | Half (two_ne_zero_of_card hq) S ∧
      BadFor (iotaLin x y z h • ·) S} ⊆ (B.image (halfSet e) : Set (Set (ℙ K (K × K)))) := by
    rintro S ⟨hS, hbad⟩
    obtain ⟨σ, rfl⟩ := exists_eq_halfSet g e he hS
    exact mem_image_of_mem _ (by simpa [hB] using hbad)
  refine (Set.ncard_le_ncard hsub).trans ?_
  rw [Set.ncard_coe_finset, ← hO]
  exact card_image_le.trans
    (card_bad_line hq e he hfree h4 x y z h B fun σ hσ => (mem_filter.1 hσ).2)

/-- If there are more choices than bad ones, a good half exists. -/
theorem exists_good_of_lt (hq : Fintype.card K % 4 = 3)
    (hlt : Fintype.card K ^ 2 * ((Fintype.card K + 2) *
      2 ^ ((Fintype.card K + 1) / 4 / 2 + 1)) < 2 ^ ((Fintype.card K + 1) / 4)) :
    ∃ S : Set (ℙ K (K × K)), Half (two_ne_zero_of_card hq) S ∧ Good S := by
  classical
  obtain ⟨O, _, e, he, hO, hfree, h4⟩ := exists_line_coords hq
  set g : Equiv.Perm (ℙ K (K × K)) := MulAction.toPerm (gLin (two_ne_zero_of_card hq))
  set R : Finset (K × K × K) :=
    (univ.filter fun p : K × K => p.2 ≠ p.1 ^ 2).image (fun p => (1, p.1, p.2)) ∪
      univ.image (fun z => (0, 1, z)) with hR
  have hRcard : R.card ≤ Fintype.card K ^ 2 := by
    have h1 : (univ.filter fun p : K × K => p.2 = p.1 ^ 2).card = Fintype.card K := by
      have : (univ.filter fun p : K × K => p.2 = p.1 ^ 2) = univ.image fun y => (y, y ^ 2) := by
        ext ⟨y, z⟩
        simp [eq_comm]
      rw [this, card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1, card_univ]
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (K × K)))
      (fun p => p.2 = p.1 ^ 2)
    rw [h1, card_univ, Fintype.card_prod, ← sq] at h2
    have h3 := card_union_le ((univ.filter fun p : K × K => p.2 ≠ p.1 ^ 2).image
      (fun p => ((1 : K), p.1, p.2))) (univ.image (fun z : K => ((0 : K), (1 : K), z)))
    have h4 := card_image_le (s := univ.filter fun p : K × K => p.2 ≠ p.1 ^ 2)
      (f := fun p => ((1 : K), p.1, p.2))
    have h5 := card_image_le (s := (univ : Finset K)) (f := fun z => ((0 : K), (1 : K), z))
    rw [card_univ] at h5
    rw [hR]
    simp only [ne_eq] at h3 h4 ⊢
    omega
  set bad : K × K × K → Finset (O → Bool) := fun Q => univ.filter fun σ =>
    ∃ h : Q.1 * Q.2.2 ≠ Q.2.1 ^ 2, BadFor (iotaLin Q.1 Q.2.1 Q.2.2 h • ·) (halfSet e σ)
  have hbad : ∀ Q, (bad Q).card ≤ (Fintype.card K + 2) * 2 ^ (Fintype.card O / 2 + 1) := by
    intro Q
    by_cases h : Q.1 * Q.2.2 ≠ Q.2.1 ^ 2
    · exact card_bad_line hq e he hfree h4 _ _ _ h _ fun σ hσ => (mem_filter.1 hσ).2.2
    · have : bad Q = ∅ := filter_eq_empty_iff.2 fun σ _ ⟨h', _⟩ => h h'
      simp [this]
  have htotal : (R.biUnion bad).card < (univ : Finset (O → Bool)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, hO]
    refine lt_of_le_of_lt ?_ hlt
    rw [← hO]
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun Q _ => hbad Q).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hRcard
  obtain ⟨σ, _, hσ⟩ := exists_mem_notMem_of_card_lt_card htotal
  refine ⟨halfSet e σ, isHalf_halfSet g e he σ, good_of_normalised (fun y z h hb => hσ ?_)
    fun z h hb => hσ ?_⟩
  · refine mem_biUnion.2 ⟨(1, y, z), ?_, mem_filter.2 ⟨mem_univ _, h, hb⟩⟩
    exact mem_union_left _ (mem_image.2 ⟨(y, z), by simpa using h, rfl⟩)
  · refine mem_biUnion.2 ⟨(0, 1, z), ?_, mem_filter.2 ⟨mem_univ _, h, hb⟩⟩
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))

end Projective

theorem bound_even (j : ℕ) : 2 * (8 * j + 191) ^ 2 * (8 * j + 193) < 2 ^ (j + 24) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have step : (8 * (j + 1) + 191) ^ 2 * (8 * (j + 1) + 193) ≤
        2 * ((8 * j + 191) ^ 2 * (8 * j + 193)) := by
      ring_nf
      omega
    calc 2 * (8 * (j + 1) + 191) ^ 2 * (8 * (j + 1) + 193)
        = 2 * ((8 * (j + 1) + 191) ^ 2 * (8 * (j + 1) + 193)) := by ring
      _ ≤ 2 * (2 * ((8 * j + 191) ^ 2 * (8 * j + 193))) := Nat.mul_le_mul_left _ step
      _ = 2 * (2 * (8 * j + 191) ^ 2 * (8 * j + 193)) := by ring
      _ < 2 * 2 ^ (j + 24) := Nat.mul_lt_mul_of_pos_left ih two_pos
      _ = 2 ^ (j + 1 + 24) := by ring

theorem bound_odd (j : ℕ) : 2 * (8 * j + 195) ^ 2 * (8 * j + 197) < 2 ^ (j + 25) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have step : (8 * (j + 1) + 195) ^ 2 * (8 * (j + 1) + 197) ≤
        2 * ((8 * j + 195) ^ 2 * (8 * j + 197)) := by
      ring_nf
      omega
    calc 2 * (8 * (j + 1) + 195) ^ 2 * (8 * (j + 1) + 197)
        = 2 * ((8 * (j + 1) + 195) ^ 2 * (8 * (j + 1) + 197)) := by ring
      _ ≤ 2 * (2 * ((8 * j + 195) ^ 2 * (8 * j + 197))) := Nat.mul_le_mul_left _ step
      _ = 2 * (2 * (8 * j + 195) ^ 2 * (8 * j + 197)) := by ring
      _ < 2 * 2 ^ (j + 25) := Nat.mul_lt_mul_of_pos_left ih two_pos
      _ = 2 ^ (j + 1 + 25) := by ring

/-- The inequality behind Theorem 1. -/
theorem count_inequality {q : ℕ} (hq : q % 4 = 3) (h : 191 ≤ q) :
    q ^ 2 * ((q + 2) * 2 ^ ((q + 1) / 4 / 2 + 1)) < 2 ^ ((q + 1) / 4) := by
  have key : 2 * q ^ 2 * (q + 2) < 2 ^ ((q + 1) / 4 - (q + 1) / 4 / 2) := by
    obtain ⟨j, hj | hj⟩ : ∃ j, q = 8 * j + 191 ∨ q = 8 * j + 195 :=
      ⟨(q - 191) / 8, by omega⟩
    · rw [show (q + 1) / 4 - (q + 1) / 4 / 2 = j + 24 by omega, hj]
      exact bound_even j
    · rw [show (q + 1) / 4 - (q + 1) / 4 / 2 = j + 25 by omega, hj]
      exact bound_odd j
  have e : 2 ^ ((q + 1) / 4) =
      2 ^ ((q + 1) / 4 - (q + 1) / 4 / 2) * 2 ^ ((q + 1) / 4 / 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e]
  calc q ^ 2 * ((q + 2) * 2 ^ ((q + 1) / 4 / 2 + 1))
      = 2 * q ^ 2 * (q + 2) * 2 ^ ((q + 1) / 4 / 2) := by rw [pow_succ]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right key (by positivity)

/-- Theorem 1 over a given finite field. -/
theorem exists_good_half {K : Type*} [Field K] [Fintype K] (hq : Fintype.card K % 4 = 3)
    (h : 191 ≤ Fintype.card K) :
    ∃ S : Set (ℙ K (K × K)), Half (two_ne_zero_of_card hq) S ∧ Good S :=
  exists_good_of_lt hq (count_inequality hq h)

/-- **Theorem 1.** For every prime power `q ≡ 3 (mod 4)` with `q ≥ 191` there is a squco graph
on `q ^ 3` vertices with chromatic number and clique number `q`. -/
theorem theorem_one (q : ℕ) (hpp : IsPrimePow q) (hq : q % 4 = 3) (h : 191 ≤ q) :
    HasSqucoGraph (q ^ 3) q := by
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).1 hpp
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  rw [← hc] at hq h ⊢
  obtain ⟨S, hS, hg⟩ := exists_good_half hq h
  exact hasSqucoGraph_of_good hq hS hg

/-! ## Theorem 2: the explicit halves for `43 ≤ q < 191`

The checks themselves are in `Conjectures.SqucoChromaticNumber.Tables`. Here they are proved
sound. -/

section Checker

theorem testBit_mask (q : ℕ) (l : List (ℕ × ℕ)) (i : ℕ) :
    (mask q l).testBit i = true ↔ ∃ a ∈ l, idx q a = i := by
  have key : ∀ M : ℕ, (l.foldl (fun M a => M ||| 1 <<< idx q a) M).testBit i = true ↔
      M.testBit i = true ∨ ∃ a ∈ l, idx q a = i := by
    induction l with
    | nil => simp
    | cons b l ih =>
      intro M
      rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      simp [or_assoc]
  simpa [mask] using key 0

/-- A vector of residues as a vector over `ZMod q`. -/
def castVec (q : ℕ) (a : ℕ × ℕ) : ZMod q × ZMod q := (a.1, a.2)

/-- **Soundness of the checks**: they produce a good half of `PG(1,q)`. -/
theorem good_half_of_check (q : ℕ) [Fact q.Prime] (hq : Fintype.card (ZMod q) % 4 = 3)
    (L : List (ℕ × ℕ)) (hhalf : checkHalf q L (mask q (multiples q L)) = true)
    (hrows : ∀ y < q, checkRows q L (mask q (multiples q L)) y 1 = true)
    (hinf : checkInf q L (mask q (multiples q L)) = true) :
    ∃ S : Set (ℙ (ZMod q) (ZMod q × ZMod q)), Half (two_ne_zero_of_card hq) S ∧ Good S := by
  set M := mask q (multiples q L) with hM
  have hqp : q.Prime := Fact.out
  have hq0 : 0 < q := hqp.pos
  simp only [checkHalf, Bool.and_eq_true, List.all_eq_true] at hhalf
  obtain ⟨hL, hH⟩ := hhalf
  have cast_inj : ∀ m n : ℕ, m < q → n < q → (m : ZMod q) = n → m = n := by
    intro m n hm hn h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at h
    exact h
  have val : ∀ a ∈ L, castVec q a ≠ 0 := by
    intro a ha h
    have := hL a ha
    simp only [decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    simp only [castVec, Prod.mk_eq_zero] at h
    rcases h3 with h3 | h3
    · exact h3 (cast_inj _ _ h1 hq0 (by simpa using h.1))
    · exact h3 (cast_inj _ _ h2 hq0 (by simpa using h.2))
  set S : Set (ℙ (ZMod q) (ZMod q × ZMod q)) :=
    {p | ∃ a ∈ L, ∃ h : castVec q a ≠ 0, p = Projectivization.mk (ZMod q) (castVec q a) h} with hS
  -- membership in `S` is read off the mask
  have mem : ∀ b : ℕ × ℕ, b.1 < q → b.2 < q → ∀ hb : castVec q b ≠ 0,
      (Projectivization.mk (ZMod q) (castVec q b) hb ∈ S ↔ M.testBit (idx q b) = true) := by
    intro b hb1 hb2 hb
    rw [hM, testBit_mask]
    constructor
    · rintro ⟨a, ha, ha0, e⟩
      obtain ⟨m, hm⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 e
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact hb (by rw [← hm, zero_smul])
      have hv0 : m.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
      have hvq : m.val < q := ZMod.val_lt m
      refine ⟨mulNat q m.val a, List.mem_flatMap.2 ⟨a, ha, List.mem_map.2
        ⟨m.val, by rw [List.mem_range'_1]; omega, rfl⟩⟩, ?_⟩
      have h1 := congrArg Prod.fst hm
      have h2 := congrArg Prod.snd hm
      simp only [castVec, Prod.smul_mk, smul_eq_mul] at h1 h2
      have e1 : m.val * a.1 % q = b.1 := by
        refine cast_inj _ _ (Nat.mod_lt _ hq0) hb1 ?_
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, h1]
      have e2 : m.val * a.2 % q = b.2 := by
        refine cast_inj _ _ (Nat.mod_lt _ hq0) hb2 ?_
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, h2]
      simp [mulNat, idx, e1, e2]
    · rintro ⟨c, hc, e⟩
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hc
      rw [List.mem_range'_1] at hm
      refine ⟨a, ha, val a ha, (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨(m : ZMod q), ?_⟩⟩
      have hmod : ∀ x y x' y' : ℕ, y < q → y' < q → x * q + y = x' * q + y' →
          x = x' ∧ y = y' := by
        intro x y x' y' hy hy' h
        have h1 := congrArg (· / q) h
        have h2 := congrArg (· % q) h
        simp only [mul_comm _ q, Nat.mul_add_div hq0, Nat.div_eq_of_lt hy,
          Nat.div_eq_of_lt hy', add_zero] at h1
        simp only [mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt hy,
          Nat.mod_eq_of_lt hy'] at h2
        exact ⟨h1, h2⟩
      obtain ⟨e1, e2⟩ := hmod _ _ _ _ (Nat.mod_lt _ hq0) hb2 e
      refine Prod.ext ?_ ?_
      · change (m : ZMod q) * (a.1 : ZMod q) = (b.1 : ZMod q)
        rw [← e1]
        simp [mulNat]
      · change (m : ZMod q) * (a.2 : ZMod q) = (b.2 : ZMod q)
        rw [← e2]
        simp
  have gcast : ∀ b : ℕ × ℕ, b.2 < q →
      gLin (two_ne_zero_of_card hq) (castVec q b) = castVec q (gNat q b) := by
    intro b hb
    have : b.2 ≤ b.1 + q := by omega
    refine Prod.ext ?_ ?_ <;> simp [gLin, castVec, gNat, Nat.cast_sub this]
  have glt : ∀ b, (gNat q b).1 < q ∧ (gNat q b).2 < q := fun b =>
    ⟨Nat.mod_lt _ hq0, Nat.mod_lt _ hq0⟩
  refine ⟨S, fun p => ?_, ?_⟩
  · have : ∃ b ∈ (0, 1) :: (List.range q).map (fun t => (1, t)), b.1 < q ∧ b.2 < q ∧
        ∃ hb : castVec q b ≠ 0, p = Projectivization.mk (ZMod q) (castVec q b) hb := by
      induction p using Projectivization.ind with
      | _ v hv =>
        by_cases h1 : v.1 = 0
        · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
          refine ⟨(0, 1), List.mem_cons_self, hq0, hqp.one_lt, by simp [castVec], ?_⟩
          rw [Projectivization.mk_eq_mk_iff']
          exact ⟨v.2, Prod.ext (by simp [castVec, h1]) (by simp [castVec])⟩
        · refine ⟨(1, (v.2 / v.1).val), List.mem_cons_of_mem _
            (List.mem_map.2 ⟨_, List.mem_range.2 (ZMod.val_lt _), rfl⟩), hqp.one_lt,
            ZMod.val_lt _, by simp [castVec], ?_⟩
          rw [Projectivization.mk_eq_mk_iff']
          refine ⟨v.1, Prod.ext (by simp [castVec]) ?_⟩
          simp only [castVec, Prod.smul_mk, smul_eq_mul, ZMod.natCast_zmod_val]
          field_simp
    obtain ⟨b, hbm, hb1, hb2, hb, rfl⟩ := this
    have hg : gLin (two_ne_zero_of_card hq) (castVec q b) ≠ 0 := by simpa using hb
    have hg1 : castVec q (gNat q b) ≠ 0 := by rwa [← gcast b hb2]
    have hgg : gLin (two_ne_zero_of_card hq) (castVec q (gNat q b)) ≠ 0 := by simpa using hg1
    have hg2 : castVec q (gNat q (gNat q b)) ≠ 0 := by rwa [← gcast _ (glt b).2]
    have s1 : gLin (two_ne_zero_of_card hq) • Projectivization.mk (ZMod q) (castVec q b) hb =
        Projectivization.mk (ZMod q) (castVec q (gNat q b)) hg1 := by
      simp only [Projectivization.smul_mk, LinearEquiv.smul_def, gcast b hb2]
    have s2 : gLin (two_ne_zero_of_card hq) • Projectivization.mk (ZMod q) (castVec q (gNat q b)) hg1 =
        Projectivization.mk (ZMod q) (castVec q (gNat q (gNat q b))) hg2 := by
      simp only [Projectivization.smul_mk, LinearEquiv.smul_def, gcast _ (glt b).2]
    have := hH b hbm
    rw [beq_iff_eq, bne_iff_ne] at this
    simp only [s1, s2]
    rw [mem b hb1 hb2 hb, mem _ (glt b).1 (glt b).2 hg1,
      mem _ (glt _).1 (glt _).2 hg2, this.1]
    refine ⟨Iff.rfl, ?_⟩
    have h2 := this.2
    revert h2
    cases M.testBit (idx q (gNat q b)) <;> cases M.testBit (idx q b) <;> simp
  · have sound : ∀ x y z : ℕ, x < q → y < q → goodAt q L M x y z = true →
        ∀ h : (x : ZMod q) * z ≠ (y : ZMod q) ^ 2,
          ¬ BadFor (iotaLin (x : ZMod q) y z h • ·) S := by
      intro x y z hx hy hgood h hbad
      obtain ⟨a, ha, hgood⟩ := List.any_eq_true.1 hgood
      simp only [Bool.and_eq_true, bne_iff_ne] at hgood
      obtain ⟨hbit, hne⟩ := hgood
      set u := (y * a.1 + (q - x) * a.2) % q with hu
      set v := (z * a.1 + (q - y) * a.2) % q with hv
      have e : iotaLin (x : ZMod q) y z h (castVec q a) = castVec q (u, v) := by
        refine Prod.ext ?_ ?_
        · simp [iotaLin_apply, castVec, hu, Nat.cast_sub hx.le, sub_eq_add_neg]
        · simp [iotaLin_apply, castVec, hv, Nat.cast_sub hy.le, sub_eq_add_neg]
      have ha0 := val a ha
      have hi : castVec q (u, v) ≠ 0 := by
        rw [← e]
        simpa using ha0
      have s1 : iotaLin (x : ZMod q) y z h • Projectivization.mk (ZMod q) (castVec q a) ha0 =
          Projectivization.mk (ZMod q) (castVec q (u, v)) hi := by
        simp only [Projectivization.smul_mk, LinearEquiv.smul_def, e]
      have hfix := hbad (Projectivization.mk (ZMod q) (castVec q a) ha0) ⟨a, ha, ha0, rfl⟩ (by
        change iotaLin (x : ZMod q) y z h • Projectivization.mk (ZMod q) (castVec q a) ha0 ∈ S
        rw [s1, mem (u, v) (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0) hi]
        exact hbit)
      change iotaLin (x : ZMod q) y z h • Projectivization.mk (ZMod q) (castVec q a) ha0 = _ at hfix
      rw [s1, Projectivization.mk_eq_mk_iff'] at hfix
      obtain ⟨m, hm⟩ := hfix
      have h1 := congrArg Prod.fst hm
      have h2 := congrArg Prod.snd hm
      simp only [castVec, Prod.smul_mk, smul_eq_mul] at h1 h2
      refine hne ((ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_)
      rw [Nat.cast_mul, Nat.cast_mul, ← h1, ← h2]
      ring
    refine good_of_normalised (fun y z h => ?_) fun z h => ?_
    · have hr := hrows y.val (ZMod.val_lt y)
      simp only [checkRows, List.range'_one, List.all_cons, List.all_nil, Bool.and_true,
        List.all_eq_true] at hr
      have hz := hr z.val (List.mem_range.2 (ZMod.val_lt z))
      rw [Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with hz | hz
      · refine absurd ?_ h
        have := congrArg (Nat.cast : ℕ → ZMod q) hz
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
        rw [this, one_mul, sq]
      · have := sound 1 y.val z.val hqp.one_lt (ZMod.val_lt y) hz
        simp only [Nat.cast_one, ZMod.natCast_zmod_val] at this
        exact this h
    · have hz := List.all_eq_true.1 hinf z.val (List.mem_range.2 (ZMod.val_lt z))
      have := sound 0 1 z.val hq0 hqp.one_lt hz
      simp only [Nat.cast_zero, Nat.cast_one, ZMod.natCast_zmod_val] at this
      exact this h

end Checker

/-- A listed prime with passing checks gives the graph. -/
theorem hasSqucoGraph_of_table (q : ℕ) (hp : q.Prime) (h4 : q % 4 = 3) (h : TableOK q) :
    HasSqucoGraph (q ^ 3) q := by
  have : Fact q.Prime := ⟨hp⟩
  have hq : Fintype.card (ZMod q) % 4 = 3 := by rwa [ZMod.card]
  obtain ⟨S, hS, hg⟩ := good_half_of_check q hq (tableList q) h.1 h.2.1 h.2.2
  have := hasSqucoGraph_of_good hq hS hg
  rwa [ZMod.card] at this

/-- A prime power `q ≡ 3 (mod 4)` with `43 ≤ q < 191` is one of the sixteen primes. -/
theorem mem_table_of_isPrimePow {q : ℕ} (hpp : IsPrimePow q) (h4 : q % 4 = 3) (h43 : 43 ≤ q)
    (h191 : q < 191) : q ∈ [43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179] := by
  have two : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → a ∣ q → b ∣ q → False := by
    intro a b ha hb hab h1 h2
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff q).1 hpp
    exact hab (((Nat.prime_dvd_prime_iff_eq ha hp).1 (ha.dvd_of_dvd_pow h1)).trans
      ((Nat.prime_dvd_prime_iff_eq hb hp).1 (hb.dvd_of_dvd_pow h2)).symm)
  have hcases : q ∈ [43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179] ∨
      q ∈ [51, 55, 63, 75, 87, 91, 95, 99, 111, 115, 119, 123, 135, 143, 147, 155, 159, 171, 175, 183, 187] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  refine hcases.resolve_right fun h => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two 3 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 3 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 7 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 5 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 3 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 5 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 7 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 3 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 5 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 3 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 3 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 3 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact two 11 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Theorem 2.** For every prime power `q ≡ 3 (mod 4)` with `q ≥ 43` there is a squco graph
on `q ^ 3` vertices with chromatic number and clique number `q`. -/
theorem theorem_two (q : ℕ) (hpp : IsPrimePow q) (hq : q % 4 = 3) (h : 43 ≤ q) :
    HasSqucoGraph (q ^ 3) q := by
  by_cases h191 : 191 ≤ q
  · exact theorem_one q hpp hq h191
  have hm := mem_table_of_isPrimePow hpp hq h (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_43
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_47
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_59
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_67
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_71
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_79
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_83
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_103
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_107
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_127
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_131
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_139
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_151
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_163
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_167
  · exact hasSqucoGraph_of_table _ (by norm_num) (by norm_num) tableOK_179

/-- Chromatic number and clique number are unbounded on squco graphs. -/
theorem squco_unbounded (B : ℕ) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    IsSquco G ∧ (B : ℕ∞) < G.chromaticNumber ∧ B < G.cliqueNum := by
  obtain ⟨p, hpB, hp, hp4⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4) (a := 3) (by decide) (max B 191)
  have h3 : p % 4 = 3 := by
    have := congrArg ZMod.val hp4
    rwa [ZMod.val_natCast] at this
  obtain ⟨G, hG, hχ, hω⟩ := theorem_one p hp.isPrimePow h3 (by omega)
  refine ⟨_, G, hG, ?_, by omega⟩
  rw [hχ]
  exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hpB

/-- **Barbados 2024, Problem 30**: the chromatic number of squco graphs is not bounded. -/
theorem chromaticNumber_squco_not_bounded :
    ¬ ∃ B : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsSquco G → G.chromaticNumber ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨n, G, hG, hχ, _⟩ := squco_unbounded B
  exact absurd (hB n G hG) (not_le.2 hχ)

/-! ### Inequality (1) as written, and the two descriptions of the conic -/

section Further

open scoped LinearAlgebra.Projectivization

/-- Inequality (1) of the written proof, `2 q² (q + 2) < 2 ^ ((q + 1) / 8)`, squared so that the
exponent is a natural number. `count_inequality` is weaker than this when `(q + 1) / 4` is odd. -/
theorem inequality_one {q : ℕ} (hq : q % 4 = 3) (h : 191 ≤ q) :
    (2 * q ^ 2 * (q + 2)) ^ 2 < 2 ^ ((q + 1) / 4) := by
  have even : ∀ j : ℕ, (2 * (8 * j + 191) ^ 2 * (8 * j + 193)) ^ 2 < 2 ^ (2 * j + 48) := by
    intro j
    have := Nat.pow_lt_pow_left (bound_even j) two_ne_zero
    rwa [← pow_mul, show (j + 24) * 2 = 2 * j + 48 by ring] at this
  have odd : ∀ j : ℕ, (2 * (8 * j + 195) ^ 2 * (8 * j + 197)) ^ 2 < 2 ^ (2 * j + 49) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      have step : (8 * (j + 1) + 195) ^ 2 * (8 * (j + 1) + 197) ≤
          2 * ((8 * j + 195) ^ 2 * (8 * j + 197)) := by
        ring_nf
        omega
      calc (2 * (8 * (j + 1) + 195) ^ 2 * (8 * (j + 1) + 197)) ^ 2
          = (2 * ((8 * (j + 1) + 195) ^ 2 * (8 * (j + 1) + 197))) ^ 2 := by ring
        _ ≤ (2 * (2 * ((8 * j + 195) ^ 2 * (8 * j + 197)))) ^ 2 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left _ step) 2
        _ = 4 * (2 * (8 * j + 195) ^ 2 * (8 * j + 197)) ^ 2 := by ring
        _ < 4 * 2 ^ (2 * j + 49) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 2 ^ (2 * (j + 1) + 49) := by ring
  obtain ⟨j, hj | hj⟩ : ∃ j, q = 8 * j + 191 ∨ q = 8 * j + 195 := ⟨(q - 191) / 8, by omega⟩
  · rw [show (q + 1) / 4 = 2 * j + 48 by omega, hj]
    exact even j
  · rw [show (q + 1) / 4 = 2 * j + 49 by omega, hj]
    exact odd j

/-- `coneOf S` is the cone over the set `c(S)` of conic points. -/
theorem coneOf_eq_conicPoint {K : Type*} [Field K] (S : Set (ℙ K (K × K))) :
    coneOf S = {w | ∃ hw : w ≠ 0, Projectivization.mk K w hw ∈ conicPoint '' S} := by
  have key : ∀ (v : K × K) (hv : v ≠ 0), conicPoint (Projectivization.mk K v hv) =
      Projectivization.mk K (vero v) (vero_ne_zero hv) := by
    intro v hv
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _
      (Projectivization.mk K v hv).rep_nonzero hv).1 (Projectivization.mk_rep _)
    refine (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨a ^ 2, ?_⟩
    rw [← ha]
    simp only [vero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  ext w
  constructor
  · rintro ⟨v, hv, hS, m, hm, rfl⟩
    refine ⟨smul_ne_zero hm (vero_ne_zero hv), _, hS, ?_⟩
    rw [key v hv]
    exact ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨m, rfl⟩).symm
  · rintro ⟨hw, p, hp, e⟩
    induction p using Projectivization.ind with
    | _ v hv =>
      rw [key v hv] at e
      obtain ⟨m, hm⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 e.symm
      refine ⟨v, hv, hp, m, ?_, hm.symm⟩
      rintro rfl
      exact hw (by rw [← hm, zero_smul])

end Further

end SqucoChromaticNumber
