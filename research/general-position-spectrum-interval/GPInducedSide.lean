import GPSinkGlueDefs

/-! # Realizing scores on one side of a cut vertex -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {A : Finset V} {D : Arcs V} {E : Arcs ↥A}

/-- Restricting every arc to A preserves exactly the walk lengths in
the orientation on the subtype of vertices of A. -/
private theorem side_walk (agree : ∀ x y : ↥A, D x y ↔ E x y)
    (n : ℕ) (x y : ↥A) : Walk E n x y ↔ Walk (restricted D A) n x y := by
  induction n generalizing x with
  | zero => exact Subtype.ext_iff
  | succ n ih =>
    constructor
    · rintro ⟨z, xz, zy⟩
      exact ⟨z, ⟨(agree x z).mpr xz, x.2, z.2⟩, (ih z).mp zy⟩
    rintro ⟨z, ⟨xz, _, hz⟩, zy⟩
    exact ⟨⟨z, hz⟩, (agree x ⟨z, hz⟩).mp xz, (ih ⟨z, hz⟩).mpr zy⟩

/-- The subtype score and the maximum over general position sets in A agree. -/
theorem scoreOn_subtype (agree : ∀ x y : ↥A, D x y ↔ E x y) : scoreOn D A = score E := by
  classical
  have gen (T : Finset ↥A) :
      General E T ↔ General (restricted D A) (T.image Subtype.val) := by
    constructor
    · intro g x hx y hy z hz
      obtain ⟨x, px, rfl⟩ := mem_image.mp hx
      obtain ⟨y, py, rfl⟩ := mem_image.mp hy
      obtain ⟨z, pz, rfl⟩ := mem_image.mp hz
      simpa only [ne_eq, Subtype.ext_iff, Between, side_walk agree] using g x px y py z pz
    intro g x hx y hy z hz
    simpa only [ne_eq, Subtype.ext_iff, Between, side_walk agree] using
      g x (mem_image_of_mem _ hx) y (mem_image_of_mem _ hy) z (mem_image_of_mem _ hz)
  apply le_antisymm
  · obtain ⟨S, sub, g, size⟩ := scoreOn_max D A
    let T := univ.filter fun x : ↥A => (x : V) ∈ S
    have eq : T.image Subtype.val = S := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hy).2
      intro hx
      exact mem_image.mpr ⟨⟨x, sub hx⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    rw [← size, ← eq, card_image_of_injective _ Subtype.val_injective]
    exact score_bound E T ((gen T).mpr (by rwa [eq]))
  obtain ⟨T, g, size⟩ := score_max E
  have bound := scoreOn_bound D A (T.image Subtype.val)
    (image_subset_iff.mpr fun x _ => x.2) ((gen T).mp g)
  rwa [card_image_of_injective _ Subtype.val_injective, size] at bound

/-- Extend an orientation of the induced graph by retaining a fixed
ambient orientation on edges with at least one endpoint outside A. -/
private theorem extend_side {U : Arcs V} (outer : Orients U D)
    (inner : Orients (fun x y : ↥A => U x y) E) :
    ∃ F, Orients U F ∧ scoreOn F A = score E := by
  classical
  let F : Arcs V := fun x y => if h : x ∈ A ∧ y ∈ A then E ⟨x, h.1⟩ ⟨y, h.2⟩ else D x y
  refine ⟨F, ?_, scoreOn_subtype (fun x y => ?_)⟩
  · intro x y
    by_cases h : x ∈ A ∧ y ∈ A
    · have h' := And.intro h.2 h.1
      simp only [F, dite_eq_left h, dite_eq_left h']
      exact inner ⟨x, h.1⟩ ⟨y, h.2⟩
    have h' : ¬(y ∈ A ∧ x ∈ A) := fun hy => h ⟨hy.2, hy.1⟩
    simp only [F, dite_eq_right h, dite_eq_right h']
    exact outer x y
  simp only [F, dite_eq_left (And.intro x.2 y.2)]

variable [Fintype V] {r : V → ℕ}

/-- Given a transitively orientable initial segment of length k, every
longer initial segment admits each score from two through k. Reverse the
path on the longer segment to use the comparability suffix theorem. -/
theorem induced_side (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (i k : ℕ) (ki : k ≤ i) (size : i ≤ Fintype.card V)
    (comp : ∃ D, Orients U D ∧ TransitiveOn D (front r k))
    (s : ℕ) (lo : 2 ≤ s) (hi : s ≤ k) :
    ∃ D, Orients U D ∧ scoreOn D (front r i) = s := by
  let A := front r i
  let W : Arcs ↥A := fun x y => U x y
  let q : ↥A → ℕ := fun x => r x
  have symW : ∀ x y, W x y ↔ W y x := fun x y => sym x y
  have sizeA : Fintype.card ↥A = i := (Fintype.card_coe A).trans (card_front ord i size)
  have path : PathOrder W univ q := by
    constructor
    · intro x _
      rw [card_univ, sizeA]
      exact (mem_front (r := r) (x := (x : V)) (k := i)).mp x.2
    · intro j hj
      rw [card_univ, sizeA] at hj
      obtain ⟨x, _, eq⟩ := ord.onto j (by rw [card_univ]; omega)
      exact ⟨⟨x, mem_front.mpr (eq.trans_lt hj)⟩, mem_univ _, eq⟩
    · intro x _ y _ eq
      exact Subtype.ext (ord.inj x (mem_univ _) y (mem_univ _) eq)
    exact fun x _ y _ => ord.next x (mem_univ _) y (mem_univ _)
  have sizeK := card_front path k (by omega)
  have suf (x : ↥A) : x ∈ front q k ↔
      Fintype.card ↥A - (front q k).card ≤ reverseRank q x := by
    have lt := path.lt x (mem_univ _)
    rw [card_univ, sizeA] at lt
    rw [mem_front, reverseRank, sizeA, sizeK]
    omega
  obtain ⟨D, outer, tr⟩ := comp
  have comparable : ∃ F, Orients W F ∧ TransitiveOn F (front q k) := by
    refine ⟨fun x y => D x y, fun x y => outer x y, ?_⟩
    have small (x : ↥A) (hx : x ∈ front q k) : (x : V) ∈ front r k :=
      mem_front.mpr ((mem_front (r := q) (x := x) (k := k)).mp hx)
    exact fun x hx y hy z hz => tr x (small x hx) y (small y hy) z (small z hz)
  obtain ⟨F, inner, eq⟩ := suffix_comparability_band W symW (fun x => loopless x)
    (reverse_order symW path) (front q k) suf comparable s lo (by omega)
  rw [← eq]
  exact extend_side outer inner

end GPInterval.Rank
