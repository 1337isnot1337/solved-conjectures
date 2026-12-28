import Conjectures.PolynomialJSets.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.PiLex

/-!
# A polynomial van der Waerden theorem along finite sums

`poly_vdw` says: given finitely many sequences `f` in a commutative ring and finitely many
polynomials `P` with zero constant term, every finite coloring of the ring gives one color to `a`
and to all `a + P (∑ h ∈ H, f h)`, for some `a` and some nonempty finite `H`. Finitely many pairs
`(a, H)` suffice for all colorings with a given set of colors. The proof is the color focusing
argument, with an induction on the leading parts of the polynomials.
-/

namespace PolynomialJSets

open MvPolynomial

universe u

section PET

variable {D : Type u} [CommRing D] {σ : Type*} (f : ℕ → σ → D)

/-- The vector of the finite sums over `H`. -/
def fsum (H : Finset ℕ) : σ → D := ∑ h ∈ H, f h

/-- `a` and all `a + P (f(H))`, `P ∈ A`, have the same color. -/
def MonoAt {κ : Type*} (A : Finset (MvPolynomial σ D)) (c : D → κ) (p : D × Finset ℕ) : Prop :=
  ∀ P ∈ A, c (p.1 + eval (fsum f p.2) P) = c p.1

/-- The finitary van der Waerden property of a finite family of polynomials. -/
def VdW (A : Finset (MvPolynomial σ D)) : Prop :=
  ∀ (κ : Type u) [Finite κ] (n0 : ℕ), ∃ W : Finset (D × Finset ℕ),
    (∀ p ∈ W, p.2.Nonempty ∧ ∀ h ∈ p.2, n0 ≤ h) ∧ ∀ c : D → κ, ∃ p ∈ W, MonoAt f A c p

/-- The polynomial used in the focusing step. -/
noncomputable def diffPoly (p₁ : MvPolynomial σ D) (H : Finset ℕ) (P : MvPolynomial σ D) :
    MvPolynomial σ D :=
  shift (fsum f H) P - C (eval (fsum f H) P) - p₁

open Classical in
/-- The family used in the focusing step. -/
noncomputable def diffFam (A : Finset (MvPolynomial σ D)) (p₁ : MvPolynomial σ D)
    (S : Finset (Finset ℕ)) : Finset (MvPolynomial σ D) :=
  A.biUnion fun P => (insert ∅ S).image fun H => diffPoly f p₁ H P

/-- `a` is a focus of the index sets in `L`: along each of them the translates have one color, these
colors differ from each other and from that of `a`. -/
def Focused {κ : Type*} (A : Finset (MvPolynomial σ D)) (p₁ : MvPolynomial σ D) (c : D → κ)
    (q : D × List (Finset ℕ)) : Prop :=
  (∀ H ∈ q.2, ∀ P ∈ A, c (q.1 + eval (fsum f H) P) = c (q.1 + eval (fsum f H) p₁)) ∧
    (c q.1 :: q.2.map fun H => c (q.1 + eval (fsum f H) p₁)).Nodup

theorem fsum_union {H K : Finset ℕ} (n : ℕ) (hH : ∀ h ∈ H, h < n) (hK : ∀ h ∈ K, n ≤ h) :
    fsum f (H ∪ K) = fsum f K + fsum f H := by
  rw [fsum, Finset.sum_union, add_comm]; · rfl
  rw [Finset.disjoint_left]
  intro x hx hx'
  have := hH x hx
  have := hK x hx'
  omega

theorem focus_step (A : Finset (MvPolynomial σ D)) (p₁ : MvPolynomial σ D) (h₁ : p₁ ∈ A)
    (hA0 : ∀ P ∈ A, eval 0 P = 0) (hV : ∀ S, VdW f (diffFam f A p₁ S)) : VdW f A := by
  classical
  intro κ _ n0
  have claim : ∀ r : ℕ, ∃ (Wg : Finset (D × Finset ℕ)) (Wf : Finset (D × List (Finset ℕ))),
      (∀ p ∈ Wg, p.2.Nonempty ∧ ∀ h ∈ p.2, n0 ≤ h) ∧
      (∀ q ∈ Wf, q.2.length = r ∧ ∀ H ∈ q.2, H.Nonempty ∧ ∀ h ∈ H, n0 ≤ h) ∧
      ∀ c : D → κ, (∃ p ∈ Wg, MonoAt f A c p) ∨ ∃ q ∈ Wf, Focused f A p₁ c q := by
    intro r
    induction r with
    | zero =>
      exact ⟨∅, {(0, [])}, by simp, by simp, fun c => Or.inr ⟨(0, []), by simp, by simp, by simp⟩⟩
    | succ r ih =>
      obtain ⟨Wg, Wf, hg, hf, h⟩ := ih
      let S : Finset (Finset ℕ) := Wf.biUnion fun q => q.2.toFinset
      let n1 : ℕ := n0 + (S.biUnion id).sup id + 1
      have hS : ∀ H ∈ S, ∀ h ∈ H, h < n1 := by
        intro H hH h hh
        have : h ≤ (S.biUnion id).sup id :=
          Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨H, hH, hh⟩)
        omega
      let pts : D → Finset ℕ → Finset D := fun a H =>
        insert a (A.image fun P => a + eval (fsum f H) P)
      let B : Finset D := (Wg.biUnion fun p => pts p.1 p.2) ∪
        Wf.biUnion fun q => insert q.1 (q.2.toFinset.biUnion fun H => pts q.1 H)
      obtain ⟨W, hW, hc⟩ := hV S (B → κ) n1
      let newL : Finset ℕ → List (Finset ℕ) → List (Finset ℕ) := fun K L =>
        K :: L.map fun H => H ∪ K
      let Wf' : Finset (D × List (Finset ℕ)) :=
        (W ×ˢ Wf).image fun z => (z.1.1 + z.2.1 - eval (fsum f z.1.2) p₁, newL z.1.2 z.2.2)
      let Wg' : Finset (D × Finset ℕ) :=
        ((W ×ˢ Wg).image fun z => (z.1.1 + z.2.1, z.2.2)) ∪
          Wf'.biUnion fun q => q.2.toFinset.image fun H => (q.1, H)
      have hf' : ∀ q ∈ Wf', q.2.length = r + 1 ∧ ∀ H ∈ q.2, H.Nonempty ∧ ∀ h ∈ H, n0 ≤ h := by
        intro q hq
        obtain ⟨⟨⟨x, K⟩, a, L⟩, hz, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨hz1, hz2⟩ := Finset.mem_product.1 hz
        obtain ⟨e1, e2⟩ := hf _ hz2
        obtain ⟨g1, g2⟩ := hW _ hz1
        refine ⟨by simpa [newL] using e1, fun H hH => ?_⟩
        rcases List.mem_cons.1 hH with rfl | hH
        · exact ⟨g1, fun h hh => by have := g2 h hh; omega⟩
        · obtain ⟨H', hH', rfl⟩ := List.mem_map.1 hH
          refine ⟨g1.mono Finset.subset_union_right, fun h hh => ?_⟩
          rcases Finset.mem_union.1 hh with hh | hh
          · exact (e2 H' hH').2 h hh
          · have := g2 h hh; omega
      refine ⟨Wg', Wf', ?_, hf', ?_⟩
      · intro p hp
        rcases Finset.mem_union.1 hp with hp | hp
        · obtain ⟨⟨⟨x, K⟩, a, H⟩, hz, rfl⟩ := Finset.mem_image.1 hp
          exact hg (a, H) (Finset.mem_product.1 hz).2
        · obtain ⟨q, hq, hp⟩ := Finset.mem_biUnion.1 hp
          obtain ⟨H, hH, rfl⟩ := Finset.mem_image.1 hp
          exact (hf' q hq).2 H (List.mem_toFinset.1 hH)
      · intro c
        obtain ⟨⟨x, K⟩, hx, hmono⟩ := hc fun x b => c (x + b)
        rcases h (fun y => c (x + y)) with ⟨⟨a, H⟩, hp, hp'⟩ | ⟨⟨a, L⟩, hq, hfoc, hnod⟩
        · refine Or.inl ⟨(x + a, H), Finset.mem_union_left _ (Finset.mem_image.2
            ⟨((x, K), (a, H)), Finset.mem_product.2 ⟨hx, hp⟩, rfl⟩), fun P hP => ?_⟩
          have := hp' P hP
          simpa [add_assoc] using this
        · set a' : D := x + a - eval (fsum f K) p₁ with ha'
          have hK := (hW _ hx).2
          have hmem' : (a', newL K L) ∈ Wf' :=
            Finset.mem_image.2 ⟨((x, K), (a, L)), Finset.mem_product.2 ⟨hx, hq⟩, rfl⟩
          have haB : a ∈ B := Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨_, hq, Finset.mem_insert_self _ _⟩)
          have hLB : ∀ H ∈ L, ∀ P ∈ A, a + eval (fsum f H) P ∈ B := by
            intro H hH P hP
            refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hq, ?_⟩)
            refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨H, List.mem_toFinset.2 hH, ?_⟩)
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hP)
          have hLS : ∀ H ∈ L, H ∈ S := fun H hH =>
            Finset.mem_biUnion.2 ⟨_, hq, List.mem_toFinset.2 hH⟩
          have trans : ∀ H ∈ insert ∅ S, ∀ P ∈ A, ∀ b ∈ B,
              c (x + eval (fsum f K) (diffPoly f p₁ H P) + b) = c (x + b) := by
            intro H hH P hP b hb
            have := hmono (diffPoly f p₁ H P)
              (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ hH⟩)
            exact congrFun this ⟨b, hb⟩
          have ev : ∀ H P, eval (fsum f K) (diffPoly f p₁ H P) =
              eval (fsum f K + fsum f H) P - eval (fsum f H) P - eval (fsum f K) p₁ := by
            intro H P
            rw [diffPoly, map_sub, map_sub, eval_shift, eval_C]
          have colK : ∀ P ∈ A, c (a' + eval (fsum f K) P) = c (x + a) := by
            intro P hP
            rw [← trans ∅ (Finset.mem_insert_self _ _) P hP a haB, ev]
            have : fsum f (∅ : Finset ℕ) = 0 := by simp [fsum]
            rw [this, hA0 P hP, add_zero, sub_zero, ha']
            congr 1; ring
          have colH : ∀ H ∈ L, ∀ P ∈ A, c (a' + eval (fsum f (H ∪ K)) P) =
              c (x + (a + eval (fsum f H) p₁)) := by
            intro H hH P hP
            have e1 := hfoc H hH P hP
            simp only at e1
            rw [← e1, ← trans H (Finset.mem_insert_of_mem (hLS H hH)) P hP _ (hLB H hH P hP), ev,
              fsum_union f n1 (hS H (hLS H hH)) hK, ha']
            congr 1; ring
          have hall : ∀ H ∈ newL K L, ∀ P ∈ A,
              c (a' + eval (fsum f H) P) = c (a' + eval (fsum f H) p₁) := by
            intro H hH P hP
            rcases List.mem_cons.1 hH with rfl | hH
            · rw [colK P hP, colK p₁ h₁]
            · obtain ⟨H', hH', rfl⟩ := List.mem_map.1 hH
              rw [colH H' hH' P hP, colH H' hH' p₁ h₁]
          have hmap : (newL K L).map (fun H => c (a' + eval (fsum f H) p₁)) =
              c (x + a) :: L.map fun H => c (x + (a + eval (fsum f H) p₁)) := by
            simp only [newL, List.map_cons, List.map_map, colK p₁ h₁]
            congr 1
            exact List.map_congr_left fun H hH => colH H hH p₁ h₁
          by_cases hin : c a' ∈ (newL K L).map fun H => c (a' + eval (fsum f H) p₁)
          · left
            obtain ⟨H, hH, hcol⟩ := List.mem_map.1 hin
            refine ⟨(a', H), Finset.mem_union_right _ (Finset.mem_biUnion.2
              ⟨_, hmem', Finset.mem_image_of_mem _ (List.mem_toFinset.2 hH)⟩), fun P hP => ?_⟩
            simp only
            rw [hall H hH P hP, hcol]
          · right
            refine ⟨_, hmem', hall, List.nodup_cons.2 ⟨hin, ?_⟩⟩
            simp only
            rw [hmap]
            exact hnod
  have := Fintype.ofFinite κ
  obtain ⟨Wg, Wf, h1, h2, h3⟩ := claim (Fintype.card κ)
  refine ⟨Wg, h1, fun c => ?_⟩
  rcases h3 c with h | ⟨q, hq, -, hnod⟩
  · exact h
  · have := hnod.length_le_card
    rw [List.length_cons, List.length_map, (h2 q hq).1] at this
    omega

/-! ### The induction on leading parts -/

theorem leading_ne_zero {P : MvPolynomial σ D} (hP : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 hP)
    (fun s => s.sum fun _ e => e)
  intro h0
  have h1 := congrArg (fun q => q.coeff s) h0
  rw [coeff_homogeneousComponent] at h1
  rw [ite_eq_left] at h1
  · exact mem_support_iff.1 hs (by simpa using h1)
  · rw [totalDegree, h]; rfl

theorem totalDegree_pos_of {P : MvPolynomial σ D} (hP : P ≠ 0) (h0 : eval 0 P = 0) :
    0 < P.totalDegree := by
  by_contra h
  have h1 := totalDegree_eq_zero_iff_eq_C.1 (by omega : P.totalDegree = 0)
  rw [h1, eval_C] at h0
  exact hP (by rw [h1, h0, C_0])

theorem component_diffPoly (p₁ P : MvPolynomial σ D) (H : Finset ℕ) (h0 : 0 < P.totalDegree)
    (e : ℕ) (he : P.totalDegree ≤ e) :
    homogeneousComponent e (diffPoly f p₁ H P) =
      homogeneousComponent e P - homogeneousComponent e p₁ := by
  have h1 : diffPoly f p₁ H P =
      (shift (fsum f H) P - P) + P - C (eval (fsum f H) P) - p₁ := by
    rw [diffPoly]; ring
  have h2 := totalDegree_shift_sub (fsum f H) P h0
  rw [h1, map_sub, map_sub, map_add,
    homogeneousComponent_eq_zero e _ (lt_of_lt_of_le h2 he),
    homogeneousComponent_eq_zero e (C _) (by rw [totalDegree_C]; omega)]
  ring

theorem totalDegree_diffPoly_le (p₁ P : MvPolynomial σ D) (H : Finset ℕ)
    (h0 : 0 < P.totalDegree) (h : p₁.totalDegree ≤ P.totalDegree) :
    (diffPoly f p₁ H P).totalDegree ≤ P.totalDegree := by
  by_contra hlt
  have hne : diffPoly f p₁ H P ≠ 0 := by
    rintro h1; rw [h1] at hlt; simp at hlt
  apply leading_ne_zero hne
  rw [component_diffPoly f p₁ P H h0 _ (by omega), homogeneousComponent_eq_zero _ _ (by omega),
    homogeneousComponent_eq_zero _ _ (by omega), sub_zero]

theorem eval_diffPoly (p₁ P : MvPolynomial σ D) (H : Finset ℕ) (h : eval 0 p₁ = 0) :
    eval 0 (diffPoly f p₁ H P) = 0 := by
  rw [diffPoly, map_sub, map_sub, eval_shift, eval_C, h, zero_add]; ring

open Classical in
/-- The leading parts of degree `e` in the family `A`. -/
noncomputable def leads (A : Finset (MvPolynomial σ D)) (e : ℕ) : Finset (MvPolynomial σ D) :=
  (A.filter fun P => P.totalDegree = e).image (homogeneousComponent e)

theorem VdW_of_erase (A : Finset (MvPolynomial σ D)) [DecidableEq (MvPolynomial σ D)]
    (h : VdW f (A.erase 0)) : VdW f A := by
  intro κ _ n0
  obtain ⟨W, h1, h2⟩ := h κ n0
  refine ⟨W, h1, fun c => ?_⟩
  obtain ⟨p, hp, h3⟩ := h2 c
  refine ⟨p, hp, fun P hP => ?_⟩
  by_cases h0 : P = 0
  · simp [h0]
  · exact h3 P (Finset.mem_erase.2 ⟨h0, hP⟩)

theorem vdw_aux (N : ℕ) : ∀ A : Finset (MvPolynomial σ D),
    (∀ P ∈ A, P ≠ 0 ∧ eval 0 P = 0 ∧ P.totalDegree ≤ N) → VdW f A := by
  classical
  let wt : Finset (MvPolynomial σ D) → (Fin (N + 1) → ℕ) := fun A e => (leads A e).card
  have wf : WellFounded (InvImage (Pi.Lex (fun i j : Fin (N + 1) => j < i)
      (fun {_} (a b : ℕ) => a < b)) wt) :=
    InvImage.wf wt (@Pi.Lex.wellFounded _ _ _ _
      (inferInstanceAs (IsStrictTotalOrder (Fin (N + 1)) (fun i j => j < i))) _
      (fun _ => wellFounded_lt))
  intro A
  induction A using wf.induction with
  | h A ih =>
  intro hA
  rcases A.eq_empty_or_nonempty with rfl | hne
  · intro κ _ n0
    exact ⟨{(0, {n0})}, by simp, fun c => ⟨(0, {n0}), by simp, by simp [MonoAt]⟩⟩
  obtain ⟨p₁, h₁, hmin⟩ := A.exists_min_image totalDegree hne
  have hpos : ∀ P ∈ A, 0 < P.totalDegree := fun P hP =>
    totalDegree_pos_of (hA P hP).1 (hA P hP).2.1
  refine focus_step f A p₁ h₁ (fun P hP => (hA P hP).2.1) fun S => ?_
  refine VdW_of_erase f _ (ih _ ?_ ?_)
  · have hmem : ∀ P', P' ∈ (diffFam f A p₁ S).erase 0 ↔
        P' ≠ 0 ∧ ∃ P ∈ A, ∃ H ∈ insert ∅ S, diffPoly f p₁ H P = P' := by
      intro P'
      rw [Finset.mem_erase, diffFam, Finset.mem_biUnion]
      simp only [Finset.mem_image]
    refine ⟨⟨p₁.totalDegree, by have := (hA _ h₁).2.2; omega⟩, ?_, ?_⟩
    · rintro ⟨e, heN⟩ he
      have he : p₁.totalDegree < e := he
      simp only [wt]
      congr 1
      ext Q
      simp only [leads, Finset.mem_image, Finset.mem_filter, hmem]
      have h0 : homogeneousComponent e p₁ = 0 := homogeneousComponent_eq_zero _ _ he
      constructor
      · rintro ⟨P', ⟨⟨hP'0, P, hP, H, -, rfl⟩, hd⟩, rfl⟩
        have a1 := totalDegree_diffPoly_le f p₁ P H (hpos P hP) (hmin P hP)
        have a2 : P.totalDegree = e := by
          by_contra hne
          have a3 := component_diffPoly f p₁ P H (hpos P hP) _ le_rfl
          rw [homogeneousComponent_eq_zero _ _ (by omega : (diffPoly f p₁ H P).totalDegree < _),
            homogeneousComponent_eq_zero _ p₁ (by omega), sub_zero] at a3
          exact leading_ne_zero (hA P hP).1 a3.symm
        exact ⟨P, ⟨hP, a2⟩, by rw [component_diffPoly f p₁ P H (hpos P hP) e a2.le, h0, sub_zero]⟩
      · rintro ⟨P, ⟨hP, hd⟩, rfl⟩
        have a3 := component_diffPoly f p₁ P ∅ (hpos P hP) e hd.le
        rw [h0, sub_zero] at a3
        have a4 : homogeneousComponent e P ≠ 0 := hd ▸ leading_ne_zero (hA P hP).1
        have a5 := totalDegree_diffPoly_le f p₁ P ∅ (hpos P hP) (hmin P hP)
        refine ⟨_, ⟨⟨?_, P, hP, ∅, Finset.mem_insert_self _ _, rfl⟩, ?_⟩, a3⟩
        · intro h; rw [h, map_zero] at a3; exact a4 a3.symm
        · by_contra hne
          rw [homogeneousComponent_eq_zero _ _ (by omega)] at a3
          exact a4 a3.symm
    · simp only [wt]
      have hl : homogeneousComponent p₁.totalDegree p₁ ∈ leads A p₁.totalDegree :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨h₁, rfl⟩)
      have hsub : leads ((diffFam f A p₁ S).erase 0) p₁.totalDegree ⊆
          ((leads A p₁.totalDegree).erase (homogeneousComponent p₁.totalDegree p₁)).image
            (fun Q => Q - homogeneousComponent p₁.totalDegree p₁) := by
        intro Q hQ
        obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hQ
        obtain ⟨hP', hd⟩ := Finset.mem_filter.1 hP'
        obtain ⟨hP'0, P, hP, H, -, rfl⟩ := (hmem _).1 hP'
        have a1 := totalDegree_diffPoly_le f p₁ P H (hpos P hP) (hmin P hP)
        have a2 : P.totalDegree = p₁.totalDegree := by
          by_contra hne
          have a3 := component_diffPoly f p₁ P H (hpos P hP) _ le_rfl
          have := hmin P hP
          rw [homogeneousComponent_eq_zero _ _ (by omega : (diffPoly f p₁ H P).totalDegree < _),
            homogeneousComponent_eq_zero _ p₁ (by omega), sub_zero] at a3
          exact leading_ne_zero (hA P hP).1 a3.symm
        have a3 := component_diffPoly f p₁ P H (hpos P hP) _ a2.le
        rw [a3]
        refine Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨fun h => ?_,
          Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hP, a2⟩)⟩)
        rw [h, sub_self] at a3
        exact leading_ne_zero hP'0 (hd ▸ a3)
      refine lt_of_le_of_lt ((Finset.card_le_card hsub).trans Finset.card_image_le) ?_
      exact Finset.card_erase_lt_of_mem hl
  · intro P' hP'
    obtain ⟨h0, hP'⟩ := Finset.mem_erase.1 hP'
    obtain ⟨P, hP, hP'⟩ := Finset.mem_biUnion.1 hP'
    obtain ⟨H, -, rfl⟩ := Finset.mem_image.1 hP'
    exact ⟨h0, eval_diffPoly f p₁ P H (hA _ h₁).2.1,
      (totalDegree_diffPoly_le f p₁ P H (hpos P hP) (hmin P hP)).trans (hA P hP).2.2⟩

end PET

/-- **Polynomial van der Waerden along finite sums**, in finitary form. -/
theorem poly_vdw {D : Type u} [CommRing D] (F : Finset (ℕ → D)) (Q : Finset (Polynomial D))
    (hQ : ∀ P ∈ Q, P.eval 0 = 0) (κ : Type u) [Finite κ] :
    ∃ W : Finset (D × Finset ℕ), (∀ p ∈ W, p.2.Nonempty) ∧ ∀ c : D → κ, ∃ p ∈ W,
      ∀ P ∈ Q, ∀ f ∈ F, c (p.1 + P.eval (∑ h ∈ p.2, f h)) = c p.1 := by
  classical
  set f : ℕ → {f : ℕ → D // f ∈ F} → D := fun n i => i.1 n with hf
  obtain ⟨A, hAdef⟩ : ∃ A : Finset (MvPolynomial {f : ℕ → D // f ∈ F} D),
      A = (Q ×ˢ Finset.univ).image fun z => Polynomial.aeval (X z.2) z.1 := ⟨_, rfl⟩
  have hV : VdW f A := by
    refine VdW_of_erase f A (vdw_aux f (A.sup totalDegree) _ fun P hP => ?_)
    obtain ⟨h0, hP⟩ := Finset.mem_erase.1 hP
    refine ⟨h0, ?_, Finset.le_sup hP⟩
    obtain ⟨⟨R, i⟩, hz, rfl⟩ := Finset.mem_image.1 (hAdef ▸ hP)
    simp only
    rw [eval_uni]
    exact hQ R (Finset.mem_product.1 hz).1
  obtain ⟨W, h1, h2⟩ := hV κ 0
  refine ⟨W, fun p hp => (h1 p hp).1, fun c => ?_⟩
  obtain ⟨p, hp, h3⟩ := h2 c
  refine ⟨p, hp, fun P hP g hg => ?_⟩
  have := h3 (Polynomial.aeval (X ⟨g, hg⟩) P) (hAdef ▸ Finset.mem_image.2
    ⟨(P, ⟨g, hg⟩), Finset.mem_product.2 ⟨hP, Finset.mem_univ _⟩, rfl⟩)
  rw [eval_uni] at this
  simpa [fsum, hf] using this

end PolynomialJSets
