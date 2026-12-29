import Conjectures.PlanarFanBlowups.Good
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Planar graphs and grids with pendant vertices

`IsPlanar` is planarity by straight-line drawings.  `pendantGrid` is a finite induced subgraph of
the infinite square grid with additional vertices of degree at most one, and `isPlanar_pendantGrid`
gives a straight-line drawing of it.
-/

namespace PlanarFanBlowups

/-- `G` has a straight-line drawing in the plane without crossings: different vertices are
different points, no vertex lies on an edge other than its ends, and two different edges meet at
most in a common end vertex. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ p : V → ℝ × ℝ, Function.Injective p ∧
    (∀ u v w, G.Adj u v → p w ∈ segment ℝ (p u) (p v) → w = u ∨ w = v) ∧
    ∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
      ∀ z ∈ segment ℝ (p u) (p v), z ∈ segment ℝ (p x) (p y) →
        ∃ w, (w = u ∨ w = v) ∧ (w = x ∨ w = y) ∧ z = p w

/-- Subgraphs of planar graphs are planar. -/
lemma IsPlanar.of_isContained {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (h : IsPlanar G') (hG : G.IsContained G') : IsPlanar G := by
  obtain ⟨p, hp, hv, he⟩ := h
  obtain ⟨f⟩ := hG
  have hf : Function.Injective f := f.injective
  have ha : ∀ {u v}, G.Adj u v → G'.Adj (f u) (f v) := fun h => f.toHom.map_adj h
  refine ⟨p ∘ f, hp.comp hf, fun u v w huv hw => ?_, fun u v x y huv hxy hne z hz hz' => ?_⟩
  · exact (hv _ _ _ (ha huv) hw).imp (fun h => hf h) (fun h => hf h)
  · have hne' : s(f u, f v) ≠ s(f x, f y) := by
      intro h
      apply hne
      have := Sym2.map.injective hf (a₁ := s(u, v)) (a₂ := s(x, y))
      exact this (by simpa using h)
    obtain ⟨w, h1, h2, h3⟩ := he _ _ _ _ (ha huv) (ha hxy) hne' z hz hz'
    rcases h1 with rfl | rfl
    · exact ⟨u, Or.inl rfl, h2.imp (fun h => hf h) (fun h => hf h), h3⟩
    · exact ⟨v, Or.inr rfl, h2.imp (fun h => hf h) (fun h => hf h), h3⟩

section
variable {Λ : Type*} (B : Finset (ℤ × ℤ)) (par : Λ → ℤ × ℤ)

/-- The square grid on the points of `B`, with one more vertex for every `l : Λ`, which is joined
to the grid point `par l` if this is in `B`, and to nothing else. -/
def pendantGrid : SimpleGraph (B ⊕ Λ) where
  Adj := fun
    | .inl p, .inl q => GridAdj p q
    | .inl p, .inr l => p.1 = par l
    | .inr l, .inl p => p.1 = par l
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (p | l) (q | l') h
    · rcases h with h | h
      · exact Or.inl ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩
      · exact Or.inr ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (p | l) h
    · rcases h with h | h <;> simp at h
    · exact h⟩

variable (idx : Λ → ℕ)

/-- The drawing: grid points stay in place, the pendant vertices of `(a, b)` lie on the height
`b + 1 / 2` between `a` and `a + 1`. -/
noncomputable def draw : B ⊕ Λ → ℝ × ℝ
  | .inl p => ((p.1.1 : ℝ), (p.1.2 : ℝ))
  | .inr l => ((par l).1 + 1 / ((idx l : ℝ) + 2), (par l).2 + 1 / 2)

variable {B par idx}

/-- The kinds of points on an edge: a grid point that is an end of the edge, or an inner point of a
horizontal edge, a vertical edge or a pendant edge (the pendant vertex counts as inner here). -/
def PointKind (B : Finset (ℤ × ℤ)) (par : Λ → ℤ × ℤ) (idx : Λ → ℕ) (e : Sym2 (B ⊕ Λ))
    (z : ℝ × ℝ) : Prop :=
  (∃ P : B, Sum.inl P ∈ e ∧ z = ((P.1.1 : ℝ), (P.1.2 : ℝ))) ∨
  (∃ P Q : B, Q.1 = (P.1.1 + 1, P.1.2) ∧ e = s(Sum.inl P, Sum.inl Q) ∧
    (P.1.1 : ℝ) < z.1 ∧ z.1 < P.1.1 + 1 ∧ z.2 = P.1.2) ∨
  (∃ P Q : B, Q.1 = (P.1.1, P.1.2 + 1) ∧ e = s(Sum.inl P, Sum.inl Q) ∧
    (P.1.2 : ℝ) < z.2 ∧ z.2 < P.1.2 + 1 ∧ z.1 = P.1.1) ∨
  (∃ (P : B) (l : Λ), P.1 = par l ∧ e = s(Sum.inl P, Sum.inr l) ∧
    (P.1.1 : ℝ) < z.1 ∧ z.1 < P.1.1 + 1 ∧ (P.1.2 : ℝ) < z.2 ∧ z.2 < P.1.2 + 1 ∧
      2 * (z.2 - P.1.2) = (z.1 - P.1.1) * (idx l + 2))

lemma mem_seg {P Q z : ℝ × ℝ} (h : z ∈ segment ℝ P Q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z.1 = P.1 + t * (Q.1 - P.1) ∧ z.2 = P.2 + t * (Q.2 - P.2) := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht.1, ht.2, by simp, by simp⟩

lemma kind_right {P Q : B} (hQ : Q.1 = (P.1.1 + 1, P.1.2)) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (draw B par idx (.inl P)) (draw B par idx (.inl Q))) :
    PointKind B par idx s(.inl P, .inl Q) z := by
  obtain ⟨t, h0, h1, e1, e2⟩ := mem_seg hz
  simp only [draw, hQ] at e1 e2
  push_cast at e1 e2
  rcases h0.eq_or_lt with h0 | h0
  · exact Or.inl ⟨P, by simp, Prod.ext (by rw [e1, ← h0]; simp) (by rw [e2, ← h0]; simp)⟩
  rcases h1.eq_or_lt with h1 | h1
  · exact Or.inl ⟨Q, by simp, Prod.ext (by rw [e1, h1, hQ]; simp) (by rw [e2, h1, hQ]; simp)⟩
  · exact Or.inr (Or.inl ⟨P, Q, hQ, rfl, by linarith, by linarith, by rw [e2]; ring⟩)

lemma kind_up {P Q : B} (hQ : Q.1 = (P.1.1, P.1.2 + 1)) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (draw B par idx (.inl P)) (draw B par idx (.inl Q))) :
    PointKind B par idx s(.inl P, .inl Q) z := by
  obtain ⟨t, h0, h1, e1, e2⟩ := mem_seg hz
  simp only [draw, hQ] at e1 e2
  push_cast at e1 e2
  rcases h0.eq_or_lt with h0 | h0
  · exact Or.inl ⟨P, by simp, Prod.ext (by rw [e1, ← h0]; simp) (by rw [e2, ← h0]; simp)⟩
  rcases h1.eq_or_lt with h1 | h1
  · exact Or.inl ⟨Q, by simp, Prod.ext (by rw [e1, h1, hQ]; simp) (by rw [e2, h1, hQ]; simp)⟩
  · exact Or.inr (Or.inr (Or.inl ⟨P, Q, hQ, rfl, by linarith, by linarith, by rw [e1]; ring⟩))

lemma kind_pendant {P : B} {l : Λ} (hP : P.1 = par l) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (draw B par idx (.inl P)) (draw B par idx (.inr l))) :
    PointKind B par idx s(.inl P, .inr l) z := by
  obtain ⟨t, h0, h1, e1, e2⟩ := mem_seg hz
  simp only [draw, ← hP] at e1 e2
  rcases h0.eq_or_lt with h0 | h0
  · exact Or.inl ⟨P, by simp, Prod.ext (by rw [e1, ← h0]; simp) (by rw [e2, ← h0]; simp)⟩
  have hi : (0 : ℝ) < (idx l : ℝ) + 2 := by positivity
  have h2 : (0 : ℝ) < 1 / ((idx l : ℝ) + 2) := by positivity
  have h3 : 1 / ((idx l : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg (idx l) : (0:ℝ) ≤ _)])
  have h4 : 1 / ((idx l : ℝ) + 2) * (idx l + 2) = 1 := by field_simp
  refine Or.inr (Or.inr (Or.inr ⟨P, l, hP, rfl, ?_, ?_, ?_, ?_, ?_⟩))
  · nlinarith
  · nlinarith
  · linarith
  · linarith
  · rw [e1, e2]; linear_combination -t * h4

lemma pointKind_of_adj {u v : B ⊕ Λ} (h : (pendantGrid B par).Adj u v) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (draw B par idx u) (draw B par idx v)) :
    PointKind B par idx s(u, v) z := by
  rcases u with P | l <;> rcases v with Q | l'
  · have hz' := hz
    rw [segment_symm] at hz'
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases (abs_eq zero_le_one).1 h2 with h2 | h2
      · rw [Sym2.eq_swap]
        exact kind_right (Prod.ext (by simp only; omega) h1) hz'
      · exact kind_right (Prod.ext (by simp only; omega) h1.symm) hz
    · rcases (abs_eq zero_le_one).1 h2 with h2 | h2
      · rw [Sym2.eq_swap]
        exact kind_up (Prod.ext h1 (by simp only; omega)) hz'
      · exact kind_up (Prod.ext h1.symm (by simp only; omega)) hz
  · exact kind_pendant h hz
  · rw [Sym2.eq_swap]
    rw [segment_symm] at hz
    exact kind_pendant h hz
  · exact h.elim

/-- An integer is not strictly between two consecutive integers. -/
lemma no_int {a b : ℤ} (h1 : (a : ℝ) < b) (h2 : (b : ℝ) < a + 1) : False := by
  have h1 : a < b := by exact_mod_cast h1
  have h2 : b < a + 1 := by exact_mod_cast h2
  omega

lemma floor_unique {a b : ℤ} {x : ℝ} (h1 : (a : ℝ) < x) (h2 : x < a + 1) (h3 : (b : ℝ) < x)
    (h4 : x < b + 1) : a = b := by
  have h5 : a < b + 1 := by exact_mod_cast h1.trans h4
  have h6 : b < a + 1 := by exact_mod_cast h3.trans h2
  omega

/-- Two edges with a common point that is not a grid point agree. -/
lemma PointKind.common (hinj : Function.Injective fun l => (par l, idx l)) {e f : Sym2 (B ⊕ Λ)}
    {z : ℝ × ℝ} (he : PointKind B par idx e z) (hf : PointKind B par idx f z) :
    e = f ∨ ∃ P : B, Sum.inl P ∈ e ∧ Sum.inl P ∈ f ∧ z = ((P.1.1 : ℝ), (P.1.2 : ℝ)) := by
  rcases he with ⟨P, he, hz⟩ | ⟨P, Q, hQ, rfl, a1, a2, a3⟩ | ⟨P, Q, hQ, rfl, a1, a2, a3⟩ |
      ⟨P, l, hP, rfl, a1, a2, a3, a4, a5⟩ <;>
    rcases hf with ⟨P', hf, hz'⟩ | ⟨P', Q', hQ', rfl, b1, b2, b3⟩ |
      ⟨P', Q', hQ', rfl, b1, b2, b3⟩ | ⟨P', l', hP', rfl, b1, b2, b3, b4, b5⟩
  · right
    have h := hz.symm.trans hz'
    rw [Prod.mk.injEq] at h
    have : P = P' := Subtype.ext (Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2))
    subst this
    exact ⟨P, he, hf, hz⟩
  · subst hz; exact (no_int b1 b2).elim
  · subst hz; exact (no_int b1 b2).elim
  · subst hz; exact (no_int b1 b2).elim
  · subst hz'; exact (no_int a1 a2).elim
  · left
    have h1 := floor_unique a1 a2 b1 b2
    have h2 : P.1.2 = P'.1.2 := by exact_mod_cast a3.symm.trans b3
    have hPP : P = P' := Subtype.ext (Prod.ext h1 h2)
    have hQQ : Q = Q' := Subtype.ext (by rw [hQ, hQ', hPP])
    rw [hPP, hQQ]
  · rw [b3] at a1 a2; exact (no_int a1 a2).elim
  · rw [a3] at b3 b4; exact (no_int b3 b4).elim
  · subst hz'; exact (no_int a1 a2).elim
  · rw [a3] at b1 b2; exact (no_int b1 b2).elim
  · left
    have h1 := floor_unique a1 a2 b1 b2
    have h2 : P.1.1 = P'.1.1 := by exact_mod_cast a3.symm.trans b3
    have hPP : P = P' := Subtype.ext (Prod.ext h2 h1)
    have hQQ : Q = Q' := Subtype.ext (by rw [hQ, hQ', hPP])
    rw [hPP, hQQ]
  · rw [a3] at b1 b2; exact (no_int b1 b2).elim
  · subst hz'; exact (no_int a1 a2).elim
  · rw [b3] at a3 a4; exact (no_int a3 a4).elim
  · rw [b3] at a1 a2; exact (no_int a1 a2).elim
  · left
    have h1 := floor_unique a1 a2 b1 b2
    have h2 := floor_unique a3 a4 b3 b4
    have hPP : P = P' := Subtype.ext (Prod.ext h1 h2)
    subst hPP
    have h3 : (z.1 - P.1.1) * ((idx l : ℝ) + 2) = (z.1 - P.1.1) * (idx l' + 2) := by
      rw [← a5, ← b5]
    have h4 := mul_left_cancel₀ (sub_pos.2 a1).ne' h3
    have h5 : idx l = idx l' := by
      have : (idx l : ℝ) = idx l' := by linarith
      exact_mod_cast this
    have : l = l' := hinj (Prod.ext (hP.symm.trans hP') h5)
    rw [this]

/-- A drawn vertex on an edge is an end of that edge. -/
lemma PointKind.vertex (hinj : Function.Injective fun l => (par l, idx l)) {e : Sym2 (B ⊕ Λ)}
    {w : B ⊕ Λ} (he : PointKind B par idx e (draw B par idx w)) : w ∈ e := by
  rcases w with P' | l'
  · rcases he with ⟨P, he, hz⟩ | ⟨P, Q, hQ, rfl, a1, a2, a3⟩ | ⟨P, Q, hQ, rfl, a1, a2, a3⟩ |
      ⟨P, l, hP, rfl, a1, a2, a3, a4, a5⟩
    · simp only [draw, Prod.mk.injEq] at hz
      have : P' = P := Subtype.ext (Prod.ext (by exact_mod_cast hz.1) (by exact_mod_cast hz.2))
      rwa [this]
    · exact (no_int a1 a2).elim
    · exact (no_int a1 a2).elim
    · exact (no_int a1 a2).elim
  · have hi : (0 : ℝ) < (idx l' : ℝ) + 2 := by positivity
    have h2 : (0 : ℝ) < 1 / ((idx l' : ℝ) + 2) := by positivity
    have h3 : 1 / ((idx l' : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num)
        (by linarith [(Nat.cast_nonneg (idx l') : (0:ℝ) ≤ _)])
    have b1 : ((par l').1 : ℝ) < (draw B par idx (.inr l')).1 := by simp only [draw]; linarith
    have b2 : (draw B par idx (.inr l')).1 < (par l').1 + 1 := by simp only [draw]; linarith
    have b3 : ((par l').2 : ℝ) < (draw B par idx (.inr l')).2 := by simp only [draw]; linarith
    have b4 : (draw B par idx (.inr l')).2 < (par l').2 + 1 := by simp only [draw]; linarith
    rcases he with ⟨P, he, hz⟩ | ⟨P, Q, hQ, rfl, a1, a2, a3⟩ | ⟨P, Q, hQ, rfl, a1, a2, a3⟩ |
      ⟨P, l, hP, rfl, a1, a2, a3, a4, a5⟩
    · rw [hz] at b1 b2; exact (no_int b1 b2).elim
    · rw [a3] at b3 b4; exact (no_int b3 b4).elim
    · rw [a3] at b1 b2; exact (no_int b1 b2).elim
    · have h1 := floor_unique a1 a2 b1 b2
      have h2' := floor_unique a3 a4 b3 b4
      simp only [draw, h1, h2'] at a5
      have h5 : (idx l' : ℝ) = idx l := by
        have h6 : ((idx l : ℝ) + 2) / (idx l' + 2) = 1 := by
          rw [div_eq_mul_one_div]; linarith
        rw [div_eq_one_iff_eq hi.ne'] at h6
        linarith
      have h5 : idx l' = idx l := by exact_mod_cast h5
      have : l' = l := hinj (Prod.ext (Prod.ext (by simp only [← hP, h1]) (by simp only [← hP, h2'])) h5)
      simp [this]

lemma draw_injective (hinj : Function.Injective fun l => (par l, idx l)) :
    Function.Injective (draw B par idx) := by
  rintro (P | l) (Q | l') h
  · simp only [draw, Prod.mk.injEq] at h
    exact congrArg _ (Subtype.ext (Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2)))
  · have h2 := congrArg Prod.snd h
    simp only [draw] at h2
    exact (no_int (a := (par l').2) (b := P.1.2) (by linarith) (by linarith)).elim
  · have h2 := congrArg Prod.snd h
    simp only [draw] at h2
    exact (no_int (a := (par l).2) (b := Q.1.2) (by linarith) (by linarith)).elim
  · have h2 := congrArg Prod.snd h
    have h1 := congrArg Prod.fst h
    simp only [draw] at h1 h2
    have e2 : (par l).2 = (par l').2 := by
      have : ((par l).2 : ℝ) = (par l').2 := by linarith
      exact_mod_cast this
    have hb : ∀ i : ℕ, (0 : ℝ) < 1 / ((i : ℝ) + 2) ∧ 1 / ((i : ℝ) + 2) < 1 := by
      intro i
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ _)]
    have c1 := hb (idx l)
    have c2 := hb (idx l')
    have e1 : (par l).1 = (par l').1 :=
      floor_unique (x := (par l).1 + 1 / ((idx l : ℝ) + 2)) (by linarith) (by linarith)
        (by linarith) (by linarith)
    rw [e1] at h1
    have h1 := add_left_cancel h1
    rw [one_div, one_div, inv_inj] at h1
    have e3 : idx l = idx l' := by
      have : (idx l : ℝ) = idx l' := by linarith
      exact_mod_cast this
    exact congrArg _ (hinj (Prod.ext (Prod.ext e1 e2) e3))

/-- **Grids with pendant vertices are planar.** -/
theorem isPlanar_pendantGrid (hinj : Function.Injective fun l => (par l, idx l)) :
    IsPlanar (pendantGrid B par) := by
  refine ⟨draw B par idx, draw_injective hinj, fun u v w huv hw => ?_,
    fun u v x y huv hxy hne z hz hz' => ?_⟩
  · exact Sym2.mem_iff.1 ((pointKind_of_adj huv hw).vertex hinj)
  · rcases (pointKind_of_adj huv hz).common hinj (pointKind_of_adj hxy hz') with h | ⟨P, h1, h2, h3⟩
    · exact absurd h hne
    · exact ⟨.inl P, Sym2.mem_iff.1 h1, Sym2.mem_iff.1 h2, h3⟩

end

end PlanarFanBlowups
