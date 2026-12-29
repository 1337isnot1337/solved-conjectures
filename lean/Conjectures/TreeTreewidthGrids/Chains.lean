import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Two-dimensional complexes with coefficients modulo two

* `Cells`: a complex of vertices, edges and triangles; the triangles need not be determined by their
  vertices.
* `Sub`: a subcomplex.
* `Conn`, `Good`: a subcomplex is nonempty and connected; moreover its first cohomology modulo two
  vanishes.
* `Conn.exists_path`, `Good.exists_disc`: the dual statements for chains.
* `Good.union`: gluing along a connected intersection.
* `overlap`: the algebraic overlap lemma. It replaces the Lefschetz fixed-point theorem by a
  computation of traces.
-/

namespace TreeTreewidthGrids

open scoped Classical

/-- The field with two elements. -/
abbrev F := ZMod 2

lemma F.add_self (a : F) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma F.eq_of_add {a b : F} (h : a + b = 0) : a = b := CharTwo.add_eq_zero.1 h

/-- Vertices, edges with two ends, and triangles with three vertices and three edges. -/
structure Cells (C₀ C₁ C₂ : Type*) where
  /-- The first end of an edge. -/
  s : C₁ → C₀
  /-- The second end of an edge. -/
  t : C₁ → C₀
  /-- The vertices of a triangle. -/
  p : C₂ → Fin 3 → C₀
  /-- The edges of a triangle; the edge `i` is opposite to the vertex `i`. -/
  e : C₂ → Fin 3 → C₁
  ends : ∀ f i, (s (e f i) = p f (i + 1) ∧ t (e f i) = p f (i + 2)) ∨
    (s (e f i) = p f (i + 2) ∧ t (e f i) = p f (i + 1))

variable {C₀ C₁ C₂ : Type*}

namespace Cells

variable (K : Cells C₀ C₁ C₂)

/-- The coboundary of a function on the vertices. -/
def δ (b : C₀ → F) (x : C₁) : F := b (K.s x) + b (K.t x)

/-- The coboundary of a function on the edges. -/
def δ' (c : C₁ → F) (f : C₂) : F := c (K.e f 0) + c (K.e f 1) + c (K.e f 2)

lemma δ_e (b : C₀ → F) (f : C₂) (i : Fin 3) :
    K.δ b (K.e f i) = b (K.p f (i + 1)) + b (K.p f (i + 2)) := by
  rcases K.ends f i with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [δ, h, h']
  exact add_comm _ _

lemma δ'_δ (b : C₀ → F) (f : C₂) : K.δ' (K.δ b) f = 0 := by
  rw [δ', K.δ_e, K.δ_e, K.δ_e]
  have h0 : b (K.p f (0 + 1)) = b (K.p f 1) := rfl
  have h1 : b (K.p f (0 + 2)) = b (K.p f 2) := rfl
  have h2 : b (K.p f (1 + 1)) = b (K.p f 2) := rfl
  have h3 : b (K.p f (1 + 2)) = b (K.p f 0) := rfl
  have h4 : b (K.p f (2 + 1)) = b (K.p f 0) := rfl
  have h5 : b (K.p f (2 + 2)) = b (K.p f 1) := rfl
  rw [h0, h1, h2, h3, h4, h5]
  grind

end Cells

/-- A subcomplex. -/
@[ext] structure Sub (K : Cells C₀ C₁ C₂) where
  /-- The vertices. -/
  S₀ : Set C₀
  /-- The edges. -/
  S₁ : Set C₁
  /-- The triangles. -/
  S₂ : Set C₂
  hs : ∀ x ∈ S₁, K.s x ∈ S₀
  ht : ∀ x ∈ S₁, K.t x ∈ S₀
  he : ∀ f ∈ S₂, ∀ i, K.e f i ∈ S₁

variable {K : Cells C₀ C₁ C₂}

namespace Sub

/-- The union of two subcomplexes. -/
def union (A B : Sub K) : Sub K where
  S₀ := A.S₀ ∪ B.S₀
  S₁ := A.S₁ ∪ B.S₁
  S₂ := A.S₂ ∪ B.S₂
  hs x := Or.imp (A.hs x) (B.hs x)
  ht x := Or.imp (A.ht x) (B.ht x)
  he f h i := h.imp (fun h => A.he f h i) fun h => B.he f h i

/-- The intersection of two subcomplexes. -/
def inter (A B : Sub K) : Sub K where
  S₀ := A.S₀ ∩ B.S₀
  S₁ := A.S₁ ∩ B.S₁
  S₂ := A.S₂ ∩ B.S₂
  hs x h := ⟨A.hs x h.1, B.hs x h.2⟩
  ht x h := ⟨A.ht x h.1, B.ht x h.2⟩
  he f h i := ⟨A.he f h.1 i, B.he f h.2 i⟩

/-- The whole complex. -/
def univ (K : Cells C₀ C₁ C₂) : Sub K where
  S₀ := Set.univ
  S₁ := Set.univ
  S₂ := Set.univ
  hs _ _ := trivial
  ht _ _ := trivial
  he _ _ _ := trivial

lemma hp (A : Sub K) {f : C₂} (hf : f ∈ A.S₂) (i : Fin 3) : K.p f i ∈ A.S₀ := by
  rcases K.ends f (i + 1) with ⟨-, h⟩ | ⟨h, -⟩
  · have := A.ht _ (A.he f hf (i + 1))
    rwa [h, add_assoc, show (1 + 2 : Fin 3) = 0 from rfl, add_zero] at this
  · have := A.hs _ (A.he f hf (i + 1))
    rwa [h, add_assoc, show (1 + 2 : Fin 3) = 0 from rfl, add_zero] at this

/-- The subcomplex is nonempty and connected. -/
def Conn (A : Sub K) : Prop :=
  A.S₀.Nonempty ∧ ∀ b : C₀ → F, (∀ x ∈ A.S₁, K.δ b x = 0) → ∀ x ∈ A.S₀, ∀ y ∈ A.S₀, b x = b y

/-- The subcomplex is nonempty and connected, and every cocycle of dimension one is a coboundary. -/
def Good (A : Sub K) : Prop :=
  A.Conn ∧ ∀ c : C₁ → F, (∀ f ∈ A.S₂, K.δ' c f = 0) → ∃ b : C₀ → F, ∀ x ∈ A.S₁, c x = K.δ b x

/-- Two connected subcomplexes with a common vertex have a connected union. -/
lemma Conn.union {A B : Sub K} (hA : A.Conn) (hB : B.Conn) (h : (A.S₀ ∩ B.S₀).Nonempty) :
    (A.union B).Conn := by
  obtain ⟨z, hzA, hzB⟩ := h
  refine ⟨⟨z, Or.inl hzA⟩, fun b hb => ?_⟩
  have key : ∀ x ∈ (A.union B).S₀, b x = b z := by
    rintro x (hx | hx)
    · exact hA.2 b (fun y hy => hb y (Or.inl hy)) x hx z hzA
    · exact hB.2 b (fun y hy => hb y (Or.inr hy)) x hx z hzB
  exact fun x hx y hy => (key x hx).trans (key y hy).symm

/-- Gluing along a connected intersection. -/
lemma Good.union {A B : Sub K} (hA : A.Good) (hB : B.Good) (h : (A.inter B).Conn) :
    (A.union B).Good := by
  refine ⟨hA.1.union hB.1 h.1, fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := hA.2 c fun f hf => hc f (Or.inl hf)
  obtain ⟨b, hb⟩ := hB.2 c fun f hf => hc f (Or.inr hf)
  obtain ⟨z, hz⟩ := h.1
  have key : ∀ x ∈ A.S₀, x ∈ B.S₀ → a x = b x + (a z + b z) := fun x hx hx' => by
    have := h.2 (fun x => a x + b x) (fun x hx => by
      have h1 := ha x hx.1
      have h2 := hb x hx.2
      simp only [Cells.δ] at h1 h2 ⊢
      grind) x ⟨hx, hx'⟩ z hz
    grind
  refine ⟨fun x => if x ∈ A.S₀ then a x else b x + (a z + b z), ?_⟩
  rintro x (hx | hx)
  · rw [ha x hx, Cells.δ, Cells.δ, ite_eq_left (A.hs x hx), ite_eq_left (A.ht x hx)]
  · have h1 : ∀ y ∈ B.S₀, (if y ∈ A.S₀ then a y else b y + (a z + b z)) = b y + (a z + b z) :=
      fun y hy => by
        split_ifs with h
        · exact key y h hy
        · rfl
    rw [hb x hx, Cells.δ, Cells.δ, h1 _ (B.hs x hx), h1 _ (B.ht x hx)]
    grind

end Sub

/-! ## Chains -/

section Chains

/-- A functional on functions that vanishes where a linear map vanishes factors through the map. -/
lemma exists_factor {P Q : Type*} [Finite P] [Finite Q] (L : (P → F) →ₗ[F] (Q → F))
    (φ : (P → F) →ₗ[F] F) (h : ∀ b, L b = 0 → φ b = 0) :
    ∃ ψ : (Q → F) →ₗ[F] F, ∀ b, ψ (L b) = φ b := by
  have : φ ∈ LinearMap.range L.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun b hb => h b hb
  obtain ⟨ψ, rfl⟩ := this
  exact ⟨ψ, fun _ => rfl⟩

lemma functional_apply {Q : Type*} [Fintype Q] (ψ : (Q → F) →ₗ[F] F) (g : Q → F) :
    ψ g = ∑ q, ψ (Pi.single q 1) * g q := by
  rw [LinearMap.pi_apply_eq_sum_univ ψ g]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

variable [Finite C₀] [Fintype C₁] [Fintype C₂] {K : Cells C₀ C₁ C₂}

omit [Fintype C₂] in
/-- Two vertices of a connected subcomplex are joined by a chain. -/
lemma Sub.Conn.exists_path {A : Sub K} (hA : A.Conn) {x y : C₀} (hx : x ∈ A.S₀) (hy : y ∈ A.S₀) :
    ∃ z : C₁ → F, (∀ e, e ∉ A.S₁ → z e = 0) ∧ ∀ b, ∑ e, z e * K.δ b e = b x + b y := by
  let L : (C₀ → F) →ₗ[F] (C₁ → F) :=
    { toFun := fun b e => if e ∈ A.S₁ then K.δ b e else 0
      map_add' := fun b b' => by
        ext e
        by_cases h : e ∈ A.S₁ <;> simp only [h, ite_true, ite_false, Pi.add_apply, Cells.δ] <;> grind
      map_smul' := fun a b => by
        ext e
        by_cases h : e ∈ A.S₁ <;> simp [h, Cells.δ, mul_add] }
  let φ : (C₀ → F) →ₗ[F] F := LinearMap.proj (R := F) (φ := fun _ : C₀ => F) x + LinearMap.proj y
  obtain ⟨ψ, hψ⟩ := exists_factor L φ fun b hb => by
    have := hA.2 b (fun e he => by simpa [L, he] using congrFun hb e) x hx y hy
    simp [φ, this, F.add_self]
  refine ⟨fun e => if e ∈ A.S₁ then ψ (Pi.single e 1) else 0, fun e he => ite_eq_right he, fun b => ?_⟩
  have h := hψ b
  rw [functional_apply] at h
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) h
  by_cases he : e ∈ A.S₁ <;> simp [L, he]

omit [Finite C₀] in
/-- A cycle in a good subcomplex is the boundary of a chain of triangles. -/
lemma Sub.Good.exists_disc {A : Sub K} (hA : A.Good) {z : C₁ → F} (hz : ∀ e, e ∉ A.S₁ → z e = 0)
    (hz' : ∀ b, ∑ e, z e * K.δ b e = 0) :
    ∃ w : C₂ → F, (∀ f, f ∉ A.S₂ → w f = 0) ∧ ∀ c, ∑ f, w f * K.δ' c f = ∑ e, z e * c e := by
  let L : (C₁ → F) →ₗ[F] (C₂ → F) :=
    { toFun := fun c f => if f ∈ A.S₂ then K.δ' c f else 0
      map_add' := fun b b' => by
        ext e
        by_cases h : e ∈ A.S₂ <;> simp only [h, ite_true, ite_false, Pi.add_apply, Cells.δ'] <;> grind
      map_smul' := fun a b => by
        ext e
        by_cases h : e ∈ A.S₂ <;> simp [h, Cells.δ', mul_add] }
  let φ : (C₁ → F) →ₗ[F] F :=
    { toFun := fun c => ∑ e, z e * c e
      map_add' := fun c c' => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  obtain ⟨ψ, hψ⟩ := exists_factor L φ fun c hc => by
    obtain ⟨b, hb⟩ := hA.2 c fun f hf => by simpa [L, hf] using congrFun hc f
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (hz' b)
    by_cases he : e ∈ A.S₁
    · rw [hb e he]
    · rw [hz e he, zero_mul, zero_mul]
  refine ⟨fun e => if e ∈ A.S₂ then ψ (Pi.single e 1) else 0, fun e he => ite_eq_right he, fun b => ?_⟩
  have h := hψ b
  rw [functional_apply] at h
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) h
  by_cases he : e ∈ A.S₂ <;> simp [L, he]

end Chains

/-! ## The overlap lemma -/

section Overlap

variable {X₀ X₁ X₂ : Type*} [Finite X₀] [Fintype X₁] [Fintype X₂] {X : Cells X₀ X₁ X₂}
  [Fintype C₀] [Fintype C₁] [Fintype C₂] {Y : Cells C₀ C₁ C₂}

/-- **The algebraic overlap lemma.** Let `Y` be a complex whose homology modulo two is that of a point.
Let `F₀, F₁, F₂` be a chain map from `X` to `Y`. Suppose that every vertex `y` of `Y` has a
subcomplex `Z y` of `X`, so that the union of any three of them is good. Then it is impossible that,
for every `y`, the image of `Z y` avoids all cells of `Y` that contain `y`. -/
theorem overlap (hY : (Sub.univ Y).Good)
    (hinj : ∀ w : C₂ → F, (∀ c, ∑ f, w f * Y.δ' c f = 0) → w = 0)
    (Z : C₀ → Sub X) (hZ : ∀ i j k, (((Z i).union (Z j)).union (Z k)).Good)
    (F₀ : X₀ → C₀) (F₁ : X₁ → C₁ → F) (F₂ : X₂ → C₂ → F)
    (h₁ : ∀ x b, ∑ e, F₁ x e * Y.δ b e = b (F₀ (X.s x)) + b (F₀ (X.t x)))
    (h₂ : ∀ f c, ∑ g, F₂ f g * Y.δ' c g =
      ∑ e, (F₁ (X.e f 0) e + F₁ (X.e f 1) e + F₁ (X.e f 2) e) * c e)
    (a₀ : ∀ y, ∀ x ∈ (Z y).S₀, F₀ x ≠ y)
    (a₁ : ∀ e y, (y = Y.s e ∨ y = Y.t e) → ∀ x ∈ (Z y).S₁, F₁ x e = 0)
    (a₂ : ∀ g i, ∀ f ∈ (Z (Y.p g i)).S₂, F₂ f g = 0) : False := by
  -- the chain map from `Y` to `X`
  have hZ1 : ∀ i, (Z i).S₀.Nonempty := fun i => by
    obtain ⟨x, (hx | hx) | hx⟩ := (hZ i i i).1.1 <;> exact ⟨x, hx⟩
  choose P₀ hP₀ using hZ1
  have hP1 : ∀ e, ∃ z : X₁ → F, (∀ x, x ∉ (Z (Y.s e)).S₁ → x ∉ (Z (Y.t e)).S₁ → z x = 0) ∧
      ∀ b, ∑ x, z x * X.δ b x = b (P₀ (Y.s e)) + b (P₀ (Y.t e)) := fun e => by
    obtain ⟨z, hz, hz'⟩ := (hZ (Y.s e) (Y.t e) (Y.t e)).1.exists_path (x := P₀ (Y.s e))
      (y := P₀ (Y.t e)) (Or.inl (Or.inl (hP₀ _))) (Or.inr (hP₀ _))
    refine ⟨z, fun x h h' => hz x ?_, hz'⟩
    rintro ((h1 | h1) | h1)
    exacts [h h1, h' h1, h' h1]
  choose P₁ hP₁ hP₁' using hP1
  have hP2 : ∀ g, ∃ w : X₂ → F, (∀ f, (∀ i, f ∉ (Z (Y.p g i)).S₂) → w f = 0) ∧
      ∀ c, ∑ f, w f * X.δ' c f =
        ∑ x, (P₁ (Y.e g 0) x + P₁ (Y.e g 1) x + P₁ (Y.e g 2) x) * c x := fun g => by
    have hs : ∀ i x, P₁ (Y.e g i) x ≠ 0 →
        x ∈ (((Z (Y.p g 0)).union (Z (Y.p g 1))).union (Z (Y.p g 2))).S₁ := fun i x hx => by
      have h3 : ∀ j x, x ∈ (Z (Y.p g j)).S₁ →
          x ∈ (((Z (Y.p g 0)).union (Z (Y.p g 1))).union (Z (Y.p g 2))).S₁ := fun j x h => by
        fin_cases j
        exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
      by_contra hcon
      apply hx
      rcases Y.ends g i with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        exact hP₁ _ x (fun q => hcon (h3 _ x (h ▸ q))) fun q => hcon (h3 _ x (h' ▸ q))
    obtain ⟨w, hw, hw'⟩ := (hZ (Y.p g 0) (Y.p g 1) (Y.p g 2)).exists_disc
      (z := fun x => P₁ (Y.e g 0) x + P₁ (Y.e g 1) x + P₁ (Y.e g 2) x) (fun x hx => by
        have h : ∀ i, P₁ (Y.e g i) x = 0 := fun i => by
          by_contra h
          exact hx (hs i x h)
        simp only [h, add_zero]) (fun b => by
        simp only [add_mul, Finset.sum_add_distrib, hP₁']
        exact Y.δ'_δ (fun y => b (P₀ y)) g)
    refine ⟨w, fun f hf => hw f ?_, hw'⟩
    rintro ((h | h) | h)
    exacts [hf 0 h, hf 1 h, hf 2 h]
  choose P₂ hP₂ hP₂' using hP2
  -- the composition with `F` has no fixed cells
  let u : C₀ → C₀ := fun y => F₀ (P₀ y)
  let G₁ : C₁ → C₁ → F := fun e e' => ∑ x, P₁ e x * F₁ x e'
  let G₂ : C₂ → C₂ → F := fun g g' => ∑ f, P₂ g f * F₂ f g'
  have d₀ : ∀ y, u y ≠ y := fun y => a₀ y _ (hP₀ y)
  have d₁ : ∀ e, G₁ e e = 0 := fun e => Finset.sum_eq_zero fun x _ => by
    by_cases h : x ∈ (Z (Y.s e)).S₁
    · rw [a₁ e _ (Or.inl rfl) x h, mul_zero]
    by_cases h' : x ∈ (Z (Y.t e)).S₁
    · rw [a₁ e _ (Or.inr rfl) x h', mul_zero]
    rw [hP₁ e x h h', zero_mul]
  have d₂ : ∀ g, G₂ g g = 0 := fun g => Finset.sum_eq_zero fun f _ => by
    by_cases h : ∃ i, f ∈ (Z (Y.p g i)).S₂
    · obtain ⟨i, hi⟩ := h
      rw [a₂ g i f hi, mul_zero]
    · rw [hP₂ g f (not_exists.1 h), zero_mul]
  have g₁ : ∀ e b, ∑ e', G₁ e e' * Y.δ b e' = b (u (Y.s e)) + b (u (Y.t e)) := fun e b => by
    simp only [G₁, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, h₁]
    exact hP₁' e fun x => b (F₀ x)
  have g₂ : ∀ g c, ∑ g', G₂ g g' * Y.δ' c g' =
      ∑ e', (G₁ (Y.e g 0) e' + G₁ (Y.e g 1) e' + G₁ (Y.e g 2) e') * c e' := fun g c => by
    simp only [G₂, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, h₂]
    have := hP₂' g fun x => ∑ e, F₁ x e * c e
    simp only [Cells.δ', ← Finset.sum_add_distrib, ← add_mul] at this
    rw [this]
    simp only [G₁, ← Finset.sum_add_distrib, ← add_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- a contraction of `Y`
  obtain ⟨y₀, -⟩ := hY.1.1
  choose s₀ _hs hs₀ using fun y => hY.1.exists_path (x := y) (y := y₀) trivial trivial
  have hs1 : ∀ e, ∃ w : C₂ → F, ∀ c, ∑ g, w g * Y.δ' c g =
      c e + ∑ e', (s₀ (Y.s e) e' + s₀ (Y.t e) e') * c e' := fun e => by
    obtain ⟨w, -, hw⟩ := hY.exists_disc
      (z := fun e' => Pi.single (M := fun _ => F) e 1 e' + (s₀ (Y.s e) e' + s₀ (Y.t e) e'))
      (fun e he => absurd trivial he) (fun b => by
        simp only [add_mul, Finset.sum_add_distrib, hs₀, Pi.single_apply, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp only [Cells.δ]
        grind)
    refine ⟨w, fun c => (hw c).trans ?_⟩
    simp only [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  choose s₁ hs₁ using hs1
  have hs₂ : ∀ g g', s₁ (Y.e g 0) g' + s₁ (Y.e g 1) g' + s₁ (Y.e g 2) g' =
      if g' = g then 1 else 0 := fun g g' => by
    have := hinj (fun g' => s₁ (Y.e g 0) g' + s₁ (Y.e g 1) g' + s₁ (Y.e g 2) g' +
      if g' = g then 1 else 0) fun c => by
        simp only [add_mul, Finset.sum_add_distrib, hs₁, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have h := Y.δ'_δ (fun y => ∑ e', s₀ y e' * c e') g
        simp only [Cells.δ', Cells.δ] at h ⊢
        grind
    exact F.eq_of_add (congrFun this g')
  -- the traces
  let w : C₁ → C₂ → F := fun e g => ∑ e', G₁ e e' * s₁ e' g
  have t₀ : ∑ e, (s₀ (u (Y.s e)) e + s₀ (u (Y.t e)) e) = 1 := by
    have h : ∑ y, ∑ e, s₀ (u y) e * Y.δ (fun z => if z = y then 1 else 0) e = 1 := by
      simp only [hs₀, d₀, ite_false, zero_add, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm] at h
    rw [← h]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Cells.δ, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have t₁ : ∀ e, ∑ g, w e g * Y.δ' (fun x => if x = e then 1 else 0) g =
      s₀ (u (Y.s e)) e + s₀ (u (Y.t e)) e := fun e => by
    rw [← g₁ e fun y => s₀ y e]
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hs₁, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_add, Finset.sum_add_distrib, d₁, zero_add, Cells.δ]
  have t₂ : ∀ g, w (Y.e g 0) g + w (Y.e g 1) g + w (Y.e g 2) g = 0 := fun g => by
    have h := g₂ g fun x => s₁ x g
    simp only [Cells.δ', hs₂, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, d₂, add_mul, Finset.sum_add_distrib] at h
    exact h.symm
  have : (1 : F) = 0 := by
    rw [← t₀, ← Finset.sum_congr rfl fun e _ => t₁ e, Finset.sum_comm]
    refine Finset.sum_eq_zero fun g _ => ?_
    refine Eq.trans ?_ (t₂ g)
    simp only [Cells.δ', mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact one_ne_zero this

end Overlap

end TreeTreewidthGrids
