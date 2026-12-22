import Conjectures.WidthSurfaceDisk
import Conjectures.WidthSurfaceGlue

/-!
# Short closed walks in the glued surface are contractible

A walk in the glued surface between boundary vertices, shorter than the side of the hexagon, is
replaced by a walk on the boundary graph with no more steps and the same product.
-/

namespace WidthSurface

/-- `Trail A φ n x y g`: a walk of `n` steps from `x` to `y` whose product is `g`. -/
inductive Trail {V Γ : Type*} [Group Γ] (A : V → V → Prop) (φ : V → V → Γ) :
    ℕ → V → V → Γ → Prop
  | nil (x : V) : Trail A φ 0 x x 1
  | snoc {n : ℕ} {x y z : V} {g : Γ} : Trail A φ n x y g → A y z → Trail A φ (n + 1) x z (g * φ y z)

namespace Trail

variable {V Γ : Type*} [Group Γ] {A : V → V → Prop} {φ : V → V → Γ}

theorem trans {n m : ℕ} {x y z : V} {g k : Γ} (h1 : Trail A φ n x y g) (h2 : Trail A φ m y z k) :
    Trail A φ (n + m) x z (g * k) := by
  induction h2 with
  | nil => simpa using h1
  | snoc _ h ih => rw [← mul_assoc]; exact (ih h1).snoc h

theorem single {x y : V} (h : A x y) : Trail A φ 1 x y (φ x y) := by
  simpa using (Trail.nil (A := A) (φ := φ) x).snoc h

theorem reverse (hA : ∀ {x y}, A x y → A y x) (hφ : ∀ {x y}, A x y → φ x y * φ y x = 1)
    {n : ℕ} {x y : V} {g : Γ} (h : Trail A φ n x y g) : Trail A φ n y x g⁻¹ := by
  induction h with
  | nil => simpa using Trail.nil _
  | @snoc n x y z g _ h ih =>
    have := (single (φ := φ) (hA h)).trans ih
    rwa [add_comm, eq_inv_of_mul_eq_one_right (hφ h), ← mul_inv_rev] at this

/-- Either a walk avoids `P`, or it splits at a vertex of `P`. -/
theorem split (P : V → Prop) {n : ℕ} {x y : V} {g : Γ} (h : Trail A φ n x y g) :
    (¬ P x ∧ ¬ P y ∧ Trail (fun a b => A a b ∧ ¬ P a ∧ ¬ P b) φ n x y g) ∨
      ∃ z n₁ n₂ g₁ g₂, P z ∧ Trail A φ n₁ x z g₁ ∧ Trail A φ n₂ z y g₂ ∧ n = n₁ + n₂ ∧
        g = g₁ * g₂ := by
  induction h with
  | @nil x =>
    by_cases h : P x
    · exact .inr ⟨x, 0, 0, 1, 1, h, .nil _, .nil _, rfl, by simp⟩
    · exact .inl ⟨h, h, .nil _⟩
  | @snoc n x y z g h1 h ih =>
    rcases ih with ⟨a, b, c⟩ | ⟨t, n₁, n₂, g₁, g₂, a, b, c, rfl, rfl⟩
    · by_cases hz : P z
      · exact .inr ⟨z, n + 1, 0, _, 1, hz, h1.snoc h, .nil _, rfl, by simp⟩
      · exact .inl ⟨a, hz, c.snoc ⟨h, b, hz⟩⟩
    · exact .inr ⟨t, n₁, n₂ + 1, g₁, _, a, b, c.snoc h, by omega, by rw [mul_assoc]⟩

/-- Triviality of closed walks can be checked at vertices of `P` and away from `P`. -/
theorem closed (P : V → Prop) {n : ℕ} {x : V} {g : Γ} (h : Trail A φ n x x g)
    (h1 : ∀ m ≤ n, ∀ z k, P z → Trail A φ m z z k → k = 1)
    (h2 : ¬ P x → Trail (fun a b => A a b ∧ ¬ P a ∧ ¬ P b) φ n x x g → g = 1) : g = 1 := by
  rcases h.split P with ⟨a, _, c⟩ | ⟨z, n₁, n₂, g₁, g₂, a, b, c, rfl, rfl⟩
  · exact h2 a c
  · exact mul_eq_one_comm.1 (h1 (n₂ + n₁) (by omega) z _ a (c.trans b))

end Trail

namespace Wall

variable {V : Type*} {L : ℤ} (W : Wall V L)

/-- Edges of the boundary graph. -/
def Edge (x y : V) : Prop := ∃ i, W.w i = x ∧ W.w (i + 1) = y

theorem Edge.symm {x y : V} (h : W.Edge x y) : W.Edge y x := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact W.symm i

theorem Edge.rep {x y : V} (h : W.Edge x y) :
    ∃ i, 0 ≤ i ∧ i < 6 * L ∧ W.w i = x ∧ W.w (i + 1) = y := by
  obtain ⟨i, rfl, rfl⟩ := h
  obtain ⟨j, h0, h1, h2⟩ := W.rep i
  refine ⟨j, h0, h1, ?_, (h2 1).symm⟩
  simpa using (h2 0).symm

/-- Boundary edges are edges of the surface. -/
theorem Edge.ad {x y : V} (h : W.Edge x y) : W.Ad (.inl x) (.inl y) := by
  obtain ⟨i, h0, h1, rfl, rfl⟩ := h.rep
  refine ⟨_, per L i, dir L i, flag_dir h0 h1, W.pt_per h0 h1, ?_, rfl⟩
  rw [← per_succ h0 h1, W.pt_per' (by omega) (by omega)]

variable {Γ : Type*} [Group Γ] {Φ : V ⊕ (ℤ × ℤ) → V ⊕ (ℤ × ℤ) → Γ}

/-- The labeling of the boundary graph. -/
abbrev bd (Φ : V ⊕ (ℤ × ℤ) → V ⊕ (ℤ × ℤ) → Γ) (x y : V) : Γ := Φ (.inl x) (.inl y)

/-- A walk along the perimeter. -/
theorem perimeter {h : ℤ × ℤ → Γ}
    (hh : ∀ p u, Unit6 u → Hex L p → Hex L (p + u) →
      Φ (W.pt p) (W.pt (p + u)) = (h p)⁻¹ * h (p + u)) (i : ℤ) (h0 : 0 ≤ i) (n : ℕ) :
    i + n ≤ 6 * L →
      Trail W.Edge (bd Φ) n (W.w i) (W.w (i + n)) ((h (per L i))⁻¹ * h (per L (i + n))) := by
  induction n with
  | zero => intro _; simpa using Trail.nil _
  | succ n ih =>
    intro hn
    push_cast at hn
    have hf := flag_dir (L := L) (i := i + n) (by omega) (by omega)
    have h1 := hh _ _ hf.1 hf.2.1 hf.2.2.1
    rw [← per_succ (by omega) (by omega), W.pt_per (by omega) (by omega),
      W.pt_per' (by omega) (by omega)] at h1
    have h2 := (ih (by omega)).snoc (z := W.w (i + n + 1)) ⟨_, rfl, rfl⟩
    rw [bd, h1, mul_assoc, mul_inv_cancel_left] at h2
    rw [show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
    exact h2

/-- Two perimeter points at lattice distance `D < L` are joined by at most `D` perimeter steps. -/
theorem shortcut (back : ∀ {a b}, W.Ad a b → Φ a b * Φ b a = 1) {h : ℤ × ℤ → Γ}
    (hh : ∀ p u, Unit6 u → Hex L p → Hex L (p + u) →
      Φ (W.pt p) (W.pt (p + u)) = (h p)⁻¹ * h (p + u)) {i j : ℤ} {D : ℕ} (h0 : 0 ≤ i)
    (h1 : i < 6 * L) (h2 : 0 ≤ j) (h3 : j < 6 * L) (hD : (D : ℤ) < L)
    (hd : Hex D (per L j - per L i)) :
    ∃ n ≤ D, Trail W.Edge (bd Φ) n (W.w i) (W.w j) ((h (per L i))⁻¹ * h (per L j)) := by
  have hb : ∀ {x y}, W.Edge x y → bd Φ x y * bd Φ y x = 1 := fun h => back h.ad
  have main : ∀ {i j : ℤ}, 0 ≤ i → i ≤ j → j < 6 * L → Hex D (per L j - per L i) →
      ∃ n ≤ D, Trail W.Edge (bd Φ) n (W.w i) (W.w j) ((h (per L i))⁻¹ * h (per L j)) := by
    intro i j h0 hij h3 hd
    rcases per_dist h0 hij h3 hD hd with hh' | hh'
    · have := W.perimeter hh i h0 (j - i).toNat (by omega)
      rw [show i + ((j - i).toNat : ℤ) = j by omega] at this
      exact ⟨_, by omega, this⟩
    · have a := (W.perimeter hh 0 le_rfl i.toNat (by omega)).reverse
        (fun h => Edge.symm W h) hb
      have b := (W.perimeter hh j (by omega) (6 * L - j).toNat (by omega)).reverse
        (fun h => Edge.symm W h) hb
      rw [show (0 : ℤ) + (i.toNat : ℤ) = i by omega] at a
      rw [show j + ((6 * L - j).toNat : ℤ) = 6 * L by omega, per_last L (by omega)] at b
      have e : W.w (6 * L) = W.w 0 := by simpa using W.period 0
      rw [e] at b
      have c := a.trans b
      refine ⟨_, ?_, by simpa [mul_assoc] using c⟩
      omega
  rcases le_total i j with hij | hij
  · exact main h0 hij h3 hd
  · obtain ⟨n, hn, t⟩ := main h2 hij h1 (by have := hd.neg; rwa [neg_sub] at this)
    exact ⟨n, hn, by simpa using t.reverse (fun h => Edge.symm W h) hb⟩

/-- Replacing a walk of the surface by a walk of the boundary graph. -/
theorem push (back : ∀ {a b}, W.Ad a b → Φ a b * Φ b a = 1) {h : ℤ × ℤ → Γ}
    (hh : ∀ p u, Unit6 u → Hex L p → Hex L (p + u) →
      Φ (W.pt p) (W.pt (p + u)) = (h p)⁻¹ * h (p + u)) {n : ℕ} {s z : V ⊕ (ℤ × ℤ)} {g : Γ}
    (t : Trail W.Ad Φ n s z g) : ∀ x, s = .inl x → (n : ℤ) < L →
      (∃ y, z = .inl y ∧ ∃ m ≤ n, Trail W.Edge (bd Φ) m x y g) ∨
      ∃ p i m k, z = .inr p ∧ Hex (L - 1) p ∧ 0 ≤ i ∧ i < 6 * L ∧ m ≤ n ∧
        Trail W.Edge (bd Φ) m x (W.w i) k ∧ Hex ((n : ℤ) - m) (p - per L i) ∧
        g = k * ((h (per L i))⁻¹ * h p) := by
  have hL := W.three
  induction t with
  | nil =>
    rintro x rfl _
    exact .inl ⟨x, rfl, 0, le_rfl, .nil x⟩
  | @snoc n s y z g _ hyz ih =>
    intro x hs hn
    push_cast at hn
    obtain ⟨_, p, u, hf, h1, h2, -⟩ := hyz
    have hstep := hh p u hf.1 hf.2.1 hf.2.2.1
    rw [h1, h2] at hstep
    rcases ih x hs (by omega) with ⟨y', rfl, m, hm, t⟩ | ⟨q, i, m, k, rfl, hq, i0, i1, hm, t, hd, rfl⟩
    · rcases W.cases hf.2.1 with ⟨_, e⟩ | ⟨i, i0, i1, rfl, e⟩
      · rw [e] at h1; cases h1
      have hi : W.w i = y' := Sum.inl_injective (e.symm.trans h1)
      rcases W.cases hf.2.2.1 with ⟨a, b⟩ | ⟨j, j0, j1, j2, b⟩
      · right
        refine ⟨_, i, m, g, h2.symm.trans b, a, i0, i1, by omega, by rw [hi]; exact t, ?_, ?_⟩
        · rw [add_sub_cancel_left]
          exact hf.1.hex.mono (by push_cast; omega)
        · rw [hstep]
      · left
        have hu := hf.eq_dir (by omega) i0 i1 (by rw [← j2]; exact (per_rim j0 j1).2)
        have hz : z = .inl (W.w (i + 1)) := by
          rw [← h2, hu, ← per_succ i0 i1, W.pt_per' (by omega) (by omega)]
        subst hz
        exact ⟨_, rfl, m + 1, by omega, t.snoc ⟨i, hi, rfl⟩⟩
    · have hp : p = q := by
        rcases W.cases hf.2.1 with ⟨_, e⟩ | ⟨_, _, _, _, e⟩ <;> rw [e] at h1
        · exact Sum.inr_injective h1
        · cases h1
      subst hp
      have hd' : Hex (((n + 1 : ℕ) : ℤ) - m) (p + u - per L i) := by
        have := hd.add hf.1.hex
        rw [sub_add_eq_add_sub p] at this
        refine Hex.mono ?_ this
        push_cast
        omega
      rw [hstep]
      rcases W.cases hf.2.2.1 with ⟨a, b⟩ | ⟨j, j0, j1, j2, b⟩
      · right
        exact ⟨_, i, m, k, h2.symm.trans b, a, i0, i1, by omega, t, hd', by group⟩
      · left
        rw [← j2] at hd'
        obtain ⟨m', hm', t'⟩ := W.shortcut back hh (D := n + 1 - m) i0 i1 j0 j1 (by omega) (by
          rwa [Nat.cast_sub (by omega)])
        refine ⟨_, h2.symm.trans b, m + m', ?_, ?_⟩
        · omega
        have := t.trans t'
        rw [← j2]
        convert this using 1
        group

/-- If closed walks of the boundary graph with fewer than `r` steps have trivial product, then so
do those of the surface. -/
theorem closed_trivial (back : ∀ {a b}, W.Ad a b → Φ a b * Φ b a = 1)
    (cross : ∀ {a b c}, W.Face a b c → Φ a b * Φ b c = Φ a c) {r : ℕ} (hr : (r : ℤ) ≤ L)
    (H : ∀ m < r, ∀ x k, Trail W.Edge (bd Φ) m x x k → k = 1) {n : ℕ} (hn : n < r)
    {s : V ⊕ (ℤ × ℤ)} {g : Γ} (t : Trail W.Ad Φ n s s g) : g = 1 := by
  obtain ⟨h, hh⟩ := exists_potential (L := L) (fun p q => Φ (W.pt p) (W.pt q))
    (fun p u hu hp hq => back (Ad.of_edge W hu hp hq))
    (fun p u hu hp hq hr => cross ⟨p, u, ⟨hu, hp, hq, hr⟩, rfl, rfl, rfl⟩)
  refine t.closed (fun a => ∃ x, a = .inl x) ?_ ?_
  · rintro m hm _ k ⟨x, rfl⟩ t'
    rcases W.push back hh t' x rfl (by omega) with ⟨y, e, m', hm', t''⟩ | ⟨p, _, _, _, e, _⟩
    · cases e
      exact H m' (by omega) x k t''
    · cases e
  · intro hs t'
    have gen : ∀ {n s z g}, Trail (fun a b => W.Ad a b ∧ (¬ ∃ x, a = .inl x) ∧ ¬ ∃ x, b = .inl x)
        Φ n s z g → ∀ p q, s = .inr p → z = .inr q → g = (h p)⁻¹ * h q := by
      intro n s z g t
      induction t with
      | nil => rintro p q rfl e; cases e; simp
      | @snoc n s y z g _ hyz ih =>
        intro p q hp hq
        obtain ⟨⟨_, p', u, hf, h1, h2, -⟩, h3, h4⟩ := hyz
        have e1 : y = .inr p' := by
          rcases W.cases hf.2.1 with ⟨_, e⟩ | ⟨_, _, _, _, e⟩
          · exact h1.symm.trans e
          · exact absurd ⟨_, h1.symm.trans e⟩ h3
        have e2 : z = .inr (p' + u) := by
          rcases W.cases hf.2.2.1 with ⟨_, e⟩ | ⟨_, _, _, _, e⟩
          · exact h2.symm.trans e
          · exact absurd ⟨_, h2.symm.trans e⟩ h4
        have e3 : p' + u = q := Sum.inr_injective (e2.symm.trans hq)
        have := hh p' u hf.1 hf.2.1 hf.2.2.1
        simp only [h1, h2] at this
        rw [ih p p' hp e1, this, e3]
        group
    rcases s with x | p
    · exact absurd ⟨x, rfl⟩ hs
    · rw [gen t' p p rfl rfl, inv_mul_cancel]

open Classical in
/-- The width of the glued surface is at least `r`. -/
theorem width_lower {V : Type} {L : ℤ} (W : Wall V L) {r : ℕ} (hr : (r : ℤ) ≤ L)
    (H : ∀ (Γ : Type) [Group Γ] (φ : V → V → Γ), (∀ {x y}, W.Edge x y → φ x y * φ y x = 1) →
      ∀ m < r, ∀ x k, Trail W.Edge φ m x x k → k = 1)
    (v : W.Vert) (w : W.surface.graph.Walk v v) (hw : w.length < r) :
    W.surface.Contractible w := by
  refine Triangulation.contractible_of_lab w fun Γ _ φ hφ => ?_
  let Φ : V ⊕ (ℤ × ℤ) → V ⊕ (ℤ × ℤ) → Γ := fun a b =>
    if h : (∃ p, Hex L p ∧ W.pt p = a) ∧ ∃ p, Hex L p ∧ W.pt p = b then φ ⟨a, h.1⟩ ⟨b, h.2⟩ else 1
  have hΦ : ∀ a b : W.Vert, Φ a.1 b.1 = φ a b := fun a b => dite_eq_left ⟨a.2, b.2⟩
  have lift : ∀ {a b c}, W.Face a b c → ∃ a' b' c' : W.Vert, a'.1 = a ∧ b'.1 = b ∧ c'.1 = c := by
    rintro a b c ⟨p, u, hf, rfl, rfl, rfl⟩
    exact ⟨⟨_, p, hf.2.1, rfl⟩, ⟨_, _, hf.2.2.1, rfl⟩, ⟨_, _, hf.2.2.2, rfl⟩, rfl, rfl, rfl⟩
  have back : ∀ {a b}, W.Ad a b → Φ a b * Φ b a = 1 := by
    rintro a b ⟨c, h⟩
    obtain ⟨a', b', c', rfl, rfl, rfl⟩ := lift h
    rw [hΦ, hΦ]
    exact hφ.back (show W.Ad a'.1 b'.1 from ⟨_, h⟩)
  have cross : ∀ {a b c}, W.Face a b c → Φ a b * Φ b c = Φ a c := by
    intro a b c h
    obtain ⟨a', b', c', rfl, rfl, rfl⟩ := lift h
    rw [hΦ, hΦ, hΦ]
    exact hφ.cross h
  have tr : ∀ {a b : W.Vert} (p : W.surface.graph.Walk a b),
      Trail W.Ad Φ p.length a.1 b.1 (Triangulation.lab φ p.support) := by
    intro a b p
    induction p with
    | nil => exact .nil _
    | @cons a b c h p ih =>
      have e : Triangulation.lab φ (SimpleGraph.Walk.cons h p).support =
          φ a b * Triangulation.lab φ p.support := by
        cases p <;> simp [Triangulation.lab]
      rw [e, SimpleGraph.Walk.length_cons, add_comm, ← hΦ]
      exact (Trail.single (A := W.Ad) (φ := Φ) h).trans ih
  exact W.closed_trivial back cross hr (H Γ (bd Φ) fun h => back h.ad) hw (tr w)

end Wall
end WidthSurface
