import Conjectures.ErdosPurdySphericalTriangles.Completion
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The three geometric inputs of the count

Sections 4 to 7 of the written proof enter the final count through three statements. They are
written out here as propositions. Nothing in this file is proved about them.

* `BadCurveStatement` is the outcome of Sections 4 and 5.
* `PairClassStatement` is the outcome of Section 6 for pairs of triangles.
* `GoodIncidenceStatement` is the incidence bound of Section 7.
-/

namespace ErdosPurdySphericalTriangles

open Finset

/-- The set `S` has at most `K` elements. -/
def AtMost {α : Type*} (K : ℕ) (S : Set α) : Prop := ∃ T : Finset α, T.card ≤ K ∧ S ⊆ T

/-- The vector `W` of (2) for the completion of sign `s`, as an explicit function of `y`. -/
noncomputable def wmap (k l s : ℝ) (x y : Site) : Site :=
  (1 + dot x y)⁻¹ • ((1 - k - l) • (y - dot x y • x)
    + (s * √(2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2)) • cross x y)

/-- An orthonormal basis `p, q` of the plane perpendicular to the unit vector `x`. -/
structure IsFrame (x p q : Site) : Prop where
  hp : dot p p = 1
  hq : dot q q = 1
  hpq : dot p q = 0
  hxp : dot x p = 0
  hxq : dot x q = 0

/-- The central-projection chart at `y` with the frame `p, q`. -/
noncomputable def chart (y p q : Site) (u : ℝ × ℝ) : Site :=
  (√(1 + u.1 ^ 2 + u.2 ^ 2))⁻¹ • (y + u.1 • p + u.2 • q)

/-- The matrix of the differential in `y` of `wmap k l s x`, in the chart `c` and in the frame
`p 0, p 1` at `x`. -/
noncomputable def diffMatrix (k l s : ℝ) (x : Site) (p : Fin 2 → Site) (c : ℝ × ℝ → Site)
    (u : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    deriv (fun t : ℝ => dot (p i) (wmap k l s x (c (if j = 0 then (u.1 + t, u.2)
      else (u.1, u.2 + t))))) 0

/-- The relative matrix `L = H(b, ·)⁻¹ H(a, ·)` of Section 3. By (3), `H(x, ·)` is a constant
multiple of the inverse of the differential of `wmap k l s x`, so the frame at `y` cancels. -/
noncomputable def relMatrix (k l s : ℝ) (a b : Site) (p p' : Fin 2 → Site) (c : ℝ × ℝ → Site)
    (u : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diffMatrix k l s b p' c u * (diffMatrix k l s a p c u)⁻¹

/-- The first derivative at the origin in the direction `v`. -/
noncomputable def dir1 (L : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => deriv (fun t : ℝ => L (t * v.1, t * v.2) i j) 0

/-- The second derivative at the origin in the direction `v, v`. -/
noncomputable def dir2 (L : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => iteratedDeriv 2 (fun t : ℝ => L (t * v.1, t * v.2) i j) 0

/-- The bad set `B(a, b)` of Section 3. The site `y` is a common strict input, and for some
direction `v ≠ 0` either `dL[v] = 0`, so that `dL` has rank less than two, or condition (5) holds.
The frames are chosen existentially. -/
def Bad (k l s : ℝ) (a b y : Site) : Prop :=
  (∃ z, Strict k l s a y z) ∧ (∃ z, Strict k l s b y z) ∧
    ∃ p p' f : Fin 2 → Site, IsFrame a (p 0) (p 1) ∧ IsFrame b (p' 0) (p' 1) ∧
      IsFrame y (f 0) (f 1) ∧ ∃ v : ℝ × ℝ, v ≠ 0 ∧
        (dir1 (relMatrix k l s a b p p' (chart y (f 0) (f 1))) v = 0 ∨
          ((dir1 (relMatrix k l s a b p p' (chart y (f 0) (f 1))) v).det = 0 ∧
            ∃ w, dir2 (relMatrix k l s a b p p' (chart y (f 0) (f 1))) v =
              dir1 (relMatrix k l s a b p p' (chart y (f 0) (f 1))) w))

/-- The circle with normal `e` at height `t`, without the chart pole `o`. -/
def latitude (o e : Site) (t : ℝ) : Set Site := {y | OnSphere y ∧ y ≠ o ∧ dot e y = t}

/-- `C` is a circle at one of the heights `Hts`, and the first sites `a` with infinitely many
partners `b` for `C` lie on at most `K` latitudes about the same axis. -/
def CircleType (K : ℕ) (Hts : Finset ℝ) (o : Site) (R : Set Site → Site → Site → Prop)
    (C : Set Site) : Prop :=
  ∃ e t, OnSphere e ∧ t ∈ Hts ∧ C = latitude o e t ∧
    AtMost K {h | ∃ a, OnSphere a ∧ {b | R C a b}.Infinite ∧ dot e a = h}

/-- The structure of the bad sets obtained in Sections 4 and 5 for one shape, one sign and one
chart pole `o`. Here `F` is the list of forbidden dot products, and `R C a b` says that the curve
`C` is a component for the pair `(a, b)`. -/
structure BadCurves (K : ℕ) (k l s : ℝ) (o : Site) (F Hts : Finset ℝ)
    (R : Set Site → Site → Site → Prop) : Prop where
  card_F : F.card ≤ K
  card_Hts : Hts.card ≤ K
  /-- Each allowed pair has at most `K` components. -/
  few : ∀ a b, OnSphere a → OnSphere b → dot a b ∉ F → AtMost K {C | R C a b}
  /-- The components cover the bad set up to `K` sites. -/
  cover : ∀ a b, OnSphere a → OnSphere b → dot a b ∉ F →
    AtMost K {y | y ≠ o ∧ Bad k l s a b y ∧ ∀ C, R C a b → y ∉ C}
  /-- Different components meet in at most `K` sites. -/
  inter : ∀ C C' a b a' b', R C a b → R C' a' b' → C ≠ C' → AtMost K (C ∩ C')
  /-- A finite set of partners has at most `K` elements. -/
  fibre : ∀ C a, {b | R C a b}.Finite → AtMost K {b | R C a b}
  fibre' : ∀ C b, {a | R C a b}.Finite → AtMost K {a | R C a b}
  /-- If both fibres through an allowed pair are infinite, the component is a circle at one of
  the heights `Hts`, and the exceptional sites lie on few latitudes. -/
  circle : ∀ C a b, R C a b → dot a b ∉ F → {b' | R C a b'}.Infinite → {a' | R C a' b}.Infinite →
    CircleType K Hts o R C

/-- The outcome of Sections 4 and 5, with one bound for all shapes, signs and poles. -/
def BadCurveStatement : Prop :=
  ∃ K : ℕ, ∀ k l, Shape k l → ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ o, OnSphere o →
    ∃ F Hts R, BadCurves K k l s o F Hts R

open Classical in
/-- The outcome of Section 6 for pairs of triangles. For `1 ≤ M ≤ n` the sites have classes of
size `O(n/M)` such that, for every shape, sign and shared site, the strict triangles occupy `O(M)`
ordered pairs of classes. -/
def PairClassStatement : Prop :=
  ∃ K : ℕ, ∀ P : Finset Site, (∀ p ∈ P, OnSphere p) → ∀ M : ℕ, 1 ≤ M → M ≤ P.card →
    ∃ cls : Site → ℕ, (∀ i, (P.filter fun p => cls p = i).card * M ≤ K * P.card) ∧
      ∀ k l, Shape k l → ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ y ∈ P,
        (((P ×ˢ P).filter fun t => Strict k l s t.1 y t.2).image
          fun t => (cls t.1, cls t.2)).card ≤ K * M

open Classical in
/-- The incidence bound of Section 7. An entry `(x, x', y, z, z')` of `E` is an incidence of the
point `(z, z')` with the patch of `(x, x')`, with shared input `y`. Each one is good in both
directions. With at most `N` patches and at most `N` points there are
`O_δ(N^(4/3+δ))` entries. -/
def GoodIncidenceStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ k l, Shape k l → ∀ s : ℝ, (s = 1 ∨ s = -1) →
    ∀ E : Finset (Site × Site × Site × Site × Site),
      (∀ x x' y z z', (x, x', y, z, z') ∈ E → Strict k l s x y z ∧ Strict k l s x' y z' ∧
        ¬ Bad k l s x x' y ∧ ¬ Bad (k / l) (1 / l) (-s) z z' y) →
      ∀ N : ℝ, 1 ≤ N → ((E.image fun t => (t.1, t.2.1)).card : ℝ) ≤ N →
        ((E.image fun t => (t.2.2.2.1, t.2.2.2.2)).card : ℝ) ≤ N →
        (E.card : ℝ) ≤ C * N ^ ((4 : ℝ) / 3 + δ)

end ErdosPurdySphericalTriangles
