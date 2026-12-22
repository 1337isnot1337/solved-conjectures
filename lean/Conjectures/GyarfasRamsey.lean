import Conjectures.GyarfasOneIntersection

/-!
# Chromatic Ramsey number for the two-edge star

A color is available at the next vertex unless a previously colored
petal forbids it. Witnesses for distinct forbidden colors intersect
only at that vertex. For the lower bound we trim the construction down
to each possible smaller chromatic number.
-/
namespace GyarfasOneIntersection

open Finset

variable {V : Type} [DecidableEq V] {k s n r : ℕ}

private def inside (H : Finset (Finset V)) (A : Finset V) :=
  H.filter (· ⊆ A)

private lemma extend (H : Finset (Finset V)) (A : Finset V) (x : V) (c : V → Fin n)
    (hc : ∀ e ∈ inside H A, ∃ y ∈ e, ∃ z ∈ e, c y ≠ c z)
    (i : Fin n) (hi : ¬ ∃ e ∈ inside H (insert x A),
      x ∈ e ∧ ∀ y ∈ e, y ≠ x → c y = i) : Weak (inside H (insert x A)) n := by
  refine ⟨fun y => if y = x then i else c y, ?_⟩
  intro e he
  by_cases hx : x ∈ e
  · by_contra h
    refine hi ⟨e,he,hx,fun y hy ne => ?_⟩
    by_contra bad
    exact h ⟨y,hy,x,hx,by simpa [ne] using bad⟩
  · obtain ⟨he',sub⟩ := mem_filter.mp he
    have sub' : e ⊆ A := fun y hy =>
      (mem_insert.mp (sub hy)).resolve_left (fun eq => hx (eq ▸ hy))
    obtain ⟨y,hy,z,hz,h⟩ := hc e (mem_filter.mpr ⟨he',sub'⟩)
    have ny : y ≠ x := fun eq => hx (eq ▸ hy)
    have nz : z ≠ x := fun eq => hx (eq ▸ hz)
    exact ⟨y,hy,z,hz,by simpa [ny,nz] using h⟩

/-- Every avoiding edge coloring gives a vertex coloring with one extra color. -/
theorem greedy [Fintype V] {H : Finset (Finset V)} (size : ∀ e ∈ H, 2 ≤ e.card) (h : One H k) : Weak H (k+1) := by
  obtain ⟨f,hf⟩ := h
  suffices ∀ A : Finset V, Weak (inside H A) (k+1) by simpa [inside] using this univ
  intro A
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,fun e he => ?_⟩
    obtain ⟨hem,sub⟩ := mem_filter.mp he
    have eq : e = ∅ := subset_empty.mp sub
    have := size e hem
    simp [eq] at this
  | @insert x A _ ih =>
    obtain ⟨c,hc⟩ := ih
    by_contra h
    have witnesses (i : Fin (k+1)) : ∃ e ∈ inside H (insert x A),
        x ∈ e ∧ ∀ y ∈ e, y ≠ x → c y = i := by
      by_contra h'
      exact h (extend H A x c hc i h')
    choose E sub hit other using witnesses
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => f (E i))
      (by simp)
    apply hf _ (mem_filter.mp (sub i)).1 _ (mem_filter.mp (sub j)).1 _ eq
    have hh : E i ∩ E j = {x} := by
      ext y
      simp only [mem_inter,mem_singleton]
      constructor
      · rintro ⟨hi,hj⟩
        by_contra hy
        exact ne ((other i y hi hy).symm.trans (other j y hj hy))
      · rintro rfl
        exact ⟨hit i,hit j⟩
    rw [hh,card_singleton]

/-- At each vertex insertion one new color always suffices. -/
private lemma extra {H : Finset (Finset V)} (h : ∀ e ∈ H, 2 ≤ e.card) (x : V)
    (A : Finset V) (w : Weak (inside H A) n) : Weak (inside H (insert x A)) (n+1) := by
  obtain ⟨c,hc⟩ := w
  refine extend H A x (fun y => (c y).castSucc) ?_ (Fin.last n) ?_
  · intro e he
    obtain ⟨y,hy,z,hz,ne⟩ := hc e he
    exact ⟨y,hy,z,hz,fun eq => ne (Fin.castSucc_injective _ eq)⟩
  · rintro ⟨e,he,_,hh⟩
    have small : e ⊆ {x} := by
      intro y hy
      apply mem_singleton.mpr
      by_contra ne
      exact (c y).castSucc_ne_last (hh y hy ne)
    have low := h e (mem_filter.mp he).1
    have up := card_le_card small
    rw [card_singleton] at up
    omega

/-- Vertex deletion interpolates every chromatic number above one. -/
private lemma trim [Fintype V] {H : Finset (Finset V)} (h : ∀ e ∈ H, 2 ≤ e.card)
    (hn : 1 ≤ n) (high : ¬ Weak H n) :
    ∃ G ⊆ H, Weak G (n+1) ∧ ¬ Weak G n := by
  suffices ∀ A, ¬ Weak (inside H A) n → ∃ G ⊆ H, Weak G (n+1) ∧ ¬ Weak G n by
    apply this univ
    simpa [inside] using high
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro bad
    refine (bad ⟨fun _ => ⟨0,hn⟩,fun e he => ?_⟩).elim
    obtain ⟨hem,sub⟩ := mem_filter.mp he
    have := h e hem
    have eq : e = ∅ := subset_empty.mp sub
    simp [eq] at this
  | @insert x A _ ih =>
    intro bad
    by_cases w : Weak (inside H A) n
    · exact ⟨_,filter_subset _ _,extra h x A w,bad⟩
    · exact ih w

/-- For every uniformity at least two each chromatic number above one occurs. -/
private lemma attainable (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : Finset (Finset V)),
      (∀ e ∈ G, e.card = r) ∧ Weak G (n+1) ∧ ¬ Weak G n := by
  let U := Fin (n * (r-1) + 1)
  let H := (univ : Finset U).powersetCard r
  have uniform (e) (he : e ∈ H) : e.card = r := (mem_powersetCard.mp he).2
  have high : ¬ Weak H n := by
    rintro ⟨c,hc⟩
    have more : (univ : Finset (Fin n)).card * (r-1) < (univ : Finset U).card := by
      simp [U]
    obtain ⟨i,-,big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := c) (fun u _ => mem_univ _) more
    obtain ⟨e,sub,sz⟩ := exists_subset_card_eq (n := r)
      (s := univ.filter fun y => c y = i) (by omega)
    obtain ⟨x,hx,y,hy,ne⟩ := hc e (mem_powersetCard.mpr ⟨subset_univ _,sz⟩)
    exact ne ((mem_filter.mp (sub hx)).2.trans (mem_filter.mp (sub hy)).2.symm)
  obtain ⟨G,sub,w,lo⟩ := trim (fun e he => (uniform e he).symm ▸ hr) hn high
  exact ⟨U,inferInstance,G,fun e he => uniform e (sub he),w,lo⟩

/-- The property of an attainable chromatic number m ≥ 2 forcing
a monochromatic pair with exactly one common point in every k-coloring. -/
def ForcesPair (r k m : ℕ) : Prop :=
  (∃ (V : Type) (_ : Fintype V) (H : Finset (Finset V)),
    (∀ e ∈ H, e.card = r) ∧ Weak H m ∧ ¬ Weak H (m-1)) ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
    (∀ e ∈ H, e.card = r) → Weak H m → ¬ Weak H (m-1) → ¬ One H k

/-- The chromatic Ramsey number for the two-edge star is exactly k+2. -/
theorem chromatic_ramsey (k s : ℕ) (hk : 3 ≤ k) (odd : Odd k) (hs : 2 ≤ s) :
    IsLeast {m | 2 ≤ m ∧ ForcesPair (2*s) k m} (k+2) := by
  have hr : 2 ≤ 2*s := by omega
  refine ⟨⟨by omega,attainable hr (n := k+1) (by omega),?_⟩,?_⟩
  · intro V inst dec H h _ low avoid
    exact low (greedy (fun e he => by rw [h e he]; exact hr) avoid)
  · rintro m ⟨hm,_,force⟩
    by_contra lt
    obtain ⟨V,inst,dec,H,-,unif,_,low,⟨c,hc⟩,-⟩ := sharp_gap k s hk odd hs
    obtain ⟨G,sub,w,lo⟩ := trim (n := m-1) (H := H)
      (fun e he => by rw [unif e he]; exact hr) (by omega)
      (fun hx => by have := low _ hx; omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at w
    exact force V G (fun e he => unif e (sub he)) w lo
      ⟨c,fun e he f hf => hc e (sub he) f (sub hf)⟩

end GyarfasOneIntersection
