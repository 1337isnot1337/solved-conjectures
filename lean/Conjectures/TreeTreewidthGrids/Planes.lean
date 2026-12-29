import Conjectures.TreeTreewidthGrids.Hitting

/-!
# Unions of coordinate planes in a triangulated product of three trees

* `plane`: the triangle complex of a coordinate plane.
* `good_plane`, `conn_line`, `good_planes`: the plane is good, it meets other planes in a connected
  complex, and unions of planes in all three directions are good.
* `le_of_hasTreeTreewidthAtMost`: the lower bound of Theorem 1 for products indexed by `Fin 3`.
-/

namespace TreeTreewidthGrids

open SimpleGraph Function
open scoped Classical

universe u

variable {V : Fin 3 → Type u}

/-- The graph `G` contains the product of the graphs `H i` and, for every choice of an edge in two of
the factors and a vertex in the third one, a diagonal of the corresponding `4`-cycle. -/
structure ContainsTriangulation (H : ∀ i, SimpleGraph (V i)) (G : SimpleGraph (∀ i, V i)) : Prop where
  box : ∀ p i x, (H i).Adj (p i) x → G.Adj p (update p i x)
  diag : ∀ p i j x y, i ≠ j → (H i).Adj (p i) x → (H j).Adj (p j) y →
    G.Adj p (update (update p i x) j y) ∨ G.Adj (update p i x) (update p j y)

lemma ContainsTriangulation.mono {H H' : ∀ i, SimpleGraph (V i)} {G : SimpleGraph (∀ i, V i)}
    (h : ContainsTriangulation H G) (hH : ∀ i, H' i ≤ H i) : ContainsTriangulation H' G :=
  ⟨fun p i x hx => h.box p i x (hH i hx), fun p i j x y hij hx hy =>
    h.diag p i j x y hij (hH i hx) (hH j hy)⟩

/-- The condition for the edges of the coordinate planes. -/
def Step (T : ∀ i, SimpleGraph (V i)) (G : SimpleGraph (∀ i, V i)) (p q : ∀ i, V i) : Prop :=
  Near G p q ∧ ∀ i, Near (T i) (p i) (q i)

lemma Step.symm {T : ∀ i, SimpleGraph (V i)} {G : SimpleGraph (∀ i, V i)} {p q : ∀ i, V i}
    (h : Step T G p q) : Step T G q p := ⟨h.1.symm, fun i => (h.2 i).symm⟩

lemma Step.refl (T : ∀ i, SimpleGraph (V i)) (G : SimpleGraph (∀ i, V i)) (p : ∀ i, V i) :
    Step T G p p := ⟨Or.inl rfl, fun _ => Or.inl rfl⟩

/-- The triangle complex of the points whose coordinate `x.1` is `x.2`. -/
def plane (T : ∀ i, SimpleGraph (V i)) (G : SimpleGraph (∀ i, V i)) (x : Σ i, V i) :
    Sub (flag (∀ i, V i)) where
  S₀ := {p | p x.1 = x.2}
  S₁ := {e | e.1 x.1 = x.2 ∧ e.2 x.1 = x.2 ∧ Step T G e.1 e.2}
  S₂ := {f | (f.1 x.1 = x.2 ∧ f.2.1 x.1 = x.2 ∧ f.2.2 x.1 = x.2) ∧
    Step T G f.1 f.2.1 ∧ Step T G f.1 f.2.2 ∧ Step T G f.2.1 f.2.2}
  hs _ h := h.1
  ht _ h := h.2.1
  he f h i := by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
    fin_cases i
    exacts [⟨h2, h3, h6⟩, ⟨h1, h3, h5⟩, ⟨h1, h2, h4⟩]

/-- The union of a set of coordinate planes. -/
def planes (T : ∀ i, SimpleGraph (V i)) (G : SimpleGraph (∀ i, V i)) (J : Set (Σ i, V i)) :
    Sub (flag (∀ i, V i)) where
  S₀ := {p | ∃ x ∈ J, p ∈ (plane T G x).S₀}
  S₁ := {e | ∃ x ∈ J, e ∈ (plane T G x).S₁}
  S₂ := {f | ∃ x ∈ J, f ∈ (plane T G x).S₂}
  hs e := fun ⟨x, hx, h⟩ => ⟨x, hx, (plane T G x).hs e h⟩
  ht e := fun ⟨x, hx, h⟩ => ⟨x, hx, (plane T G x).ht e h⟩
  he f := fun ⟨x, hx, h⟩ i => ⟨x, hx, (plane T G x).he f h i⟩

lemma planes_union (T : ∀ i, SimpleGraph (V i)) (G : SimpleGraph (∀ i, V i)) (J K : Set (Σ i, V i)) :
    planes T G (J ∪ K) = (planes T G J).union (planes T G K) := by
  ext a <;> exact ⟨fun ⟨x, hx, h⟩ => hx.imp (⟨x, ·, h⟩) (⟨x, ·, h⟩), by
    rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    exacts [⟨x, Or.inl hx, h⟩, ⟨x, Or.inr hx, h⟩]⟩

lemma planes_singleton (T : ∀ i, SimpleGraph (V i)) (G : SimpleGraph (∀ i, V i)) (x : Σ i, V i) :
    planes T G {x} = plane T G x := by
  ext a <;> exact ⟨fun ⟨y, hy, h⟩ => by rwa [← Set.mem_singleton_iff.1 hy], fun h => ⟨x, rfl, h⟩⟩

section Trees

variable {T : ∀ i, SimpleGraph (V i)} (hT : ∀ i, (T i).IsTree) {G : SimpleGraph (∀ i, V i)}
  (hG : ContainsTriangulation T G)

lemma step_update (hG : ContainsTriangulation T G) (p : ∀ i, V i) (i : Fin 3) {y : V i}
    (h : Near (T i) (p i) y) : Step T G p (update p i y) := by
  rcases h with rfl | h
  · rw [update_eq_self]; exact Step.refl T G p
  · refine ⟨Or.inr (hG.box p i y h), fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; rw [update_self]; exact Or.inr h
    · rw [update_of_ne hj]; exact Or.inl rfl

include hT hG

/-- A line in a plane is connected. -/
lemma conn_line {b : (∀ i, V i) → F} {i j : Fin 3} {u : V i} {w : V j}
    (hb : ∀ p q, p i = u → q i = u → p j = w → q j = w → Step T G p q → b p = b q)
    {p q : ∀ i, V i} (hp : p i = u) (hq : q i = u) (hp' : p j = w) (hq' : q j = w) (hij : i ≠ j) :
    b p = b q := by
  obtain ⟨l, hli, hlj, hl⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ j ∧ ∀ k, k = i ∨ k = j ∨ k = l := by
    revert hij; clear * -; revert i j; decide
  have h : ∀ x, b (update p l x) = b p := by
    intro x
    obtain ⟨W⟩ := (hT l).connected.preconnected x (p l)
    have key : ∀ {x y} (W : (T l).Walk x y), b (update p l x) = b (update p l y) := by
      intro x y W
      induction W with
      | nil => rfl
      | @cons x y z h _ ih =>
        rw [← ih]
        have h1 := step_update hG (update p l x) l (y := y) (by rw [update_self]; exact Or.inr h)
        rw [update_idem] at h1
        refine hb _ _ ?_ ?_ ?_ ?_ h1 <;> rw [update_of_ne (by tauto)] <;> assumption
    rw [key W, update_eq_self]
  rw [← h (q l)]
  congr 1
  ext k
  rcases hl k with rfl | rfl | rfl
  · rw [update_of_ne hli.symm, hp, hq]
  · rw [update_of_ne hlj.symm, hp', hq']
  · rw [update_self]

/-- A plane `x` meets a union of other planes in a connected complex, if one of them has another
direction, and if there is a plane of the third direction whenever there are two parallel planes that
are not parallel to `x`. -/
lemma conn_inter_planes {J : Set (Σ i, V i)} {x : Σ i, V i} (hx : x ∉ J) (h : ∃ y ∈ J, y.1 ≠ x.1)
    (h' : ∀ y ∈ J, ∀ z ∈ J, y.1 ≠ x.1 → y.1 = z.1 → y ≠ z → ∃ w ∈ J, w.1 ≠ x.1 ∧ w.1 ≠ y.1) :
    ((planes T G J).inter (plane T G x)).Conn := by
  obtain ⟨i, u⟩ := x
  obtain ⟨⟨j₀, w₀⟩, hy₀, hj₀⟩ := h
  have hne : ∀ i, Nonempty (V i) := fun i => (hT i).connected.nonempty
  have point : ∀ (j k : Fin 3) (w : V j) (w' : V k), j ≠ i → k ≠ i → k ≠ j →
      ∃ p : ∀ i, V i, p i = u ∧ p j = w ∧ p k = w' := by
    intro j k w w' h1 h2 h3
    refine ⟨update (update (update (fun i => (hne i).some) i u) j w) k w', ?_, ?_, ?_⟩
    · rw [update_of_ne h2.symm, update_of_ne h1.symm, update_self]
    · rw [update_of_ne h3.symm, update_self]
    · rw [update_self]
  obtain ⟨p₀, hp₀, hp₀'⟩ : ∃ p : ∀ i, V i, p i = u ∧ p j₀ = w₀ :=
    ⟨update (update (fun i => (hne i).some) i u) j₀ w₀, by
      rw [update_of_ne (Ne.symm hj₀), update_self], by rw [update_self]⟩
  refine ⟨⟨p₀, ⟨_, hy₀, hp₀'⟩, hp₀⟩, fun b hb => ?_⟩
  have line : ∀ y ∈ J, y.1 ≠ i → ∀ p q : ∀ i, V i, p i = u → q i = u → p y.1 = y.2 → q y.1 = y.2 →
      b p = b q := by
    intro y hy hyi p q hp hq hp' hq'
    refine conn_line hT hG (fun p q hp hq hp' hq' hs => ?_) hp hq hp' hq' (Ne.symm hyi)
    exact F.eq_of_add (hb (p, q) ⟨⟨y, hy, hp', hq', hs⟩, hp, hq, hs⟩)
  have key : ∀ p ∈ ((planes T G J).inter (plane T G ⟨i, u⟩)).S₀, b p = b p₀ := by
    rintro p ⟨⟨y, hy, hpy⟩, hp⟩
    replace hpy : p y.1 = y.2 := hpy
    replace hp : p i = u := hp
    have hyi : y.1 ≠ i := by
      rintro rfl
      apply hx
      rw [← hp, hpy]
      exact hy
    by_cases h1 : y.1 = j₀
    · by_cases h2 : y = ⟨j₀, w₀⟩
      · subst h2
        exact line _ hy hyi p p₀ hp hp₀ hpy hp₀'
      · obtain ⟨w, hw, hwi, hwy⟩ := h' y hy _ hy₀ hyi h1 h2
        obtain ⟨m, hm, hm', hm''⟩ := point y.1 w.1 y.2 w.2 hyi hwi hwy
        obtain ⟨n, hn, hn', hn''⟩ := point j₀ w.1 w₀ w.2 hj₀ hwi (h1 ▸ hwy)
        rw [line y hy hyi p m hp hm hpy hm', line w hw hwi m n hm hn hm'' hn'',
          line _ hy₀ hj₀ n p₀ hn hp₀ hn' hp₀']
    · obtain ⟨m, hm, hm', hm''⟩ := point y.1 j₀ y.2 w₀ hyi hj₀ (Ne.symm h1)
      rw [line y hy hyi p m hp hm hpy hm', line _ hy₀ hj₀ m p₀ hm hp₀ hm'' hp₀']
  exact fun p hp q hq => (key p hp).trans (key q hq).symm

/-- A coordinate plane is good. -/
lemma good_plane (x : Σ i, V i) : (plane T G x).Good := by
  obtain ⟨i, u⟩ := x
  obtain ⟨j, l, hji, hli, hlj, hall⟩ :
      ∃ j l : Fin 3, j ≠ i ∧ l ≠ i ∧ l ≠ j ∧ ∀ k, k = i ∨ k = j ∨ k = l := by
    clear * -; revert i; decide
  have hne : ∀ i, Nonempty (V i) := fun i => (hT i).connected.nonempty
  constructor
  · refine ⟨⟨update (fun i => (hne i).some) i u, update_self ..⟩, fun b hb p hp q hq => ?_⟩
    have hs : ∀ p q, p i = u → q i = u → Step T G p q → b p = b q := fun p q hp hq hs =>
      F.eq_of_add (hb (p, q) ⟨hp, hq, hs⟩)
    replace hp : p i = u := hp
    replace hq : q i = u := hq
    have hm : update p l (q l) i = u := by rw [update_of_ne hli.symm]; exact hp
    rw [conn_line hT hG (fun p q hp hq _ _ h => hs p q hp hq h) hp hm rfl
        (update_of_ne hlj.symm _ _) hji.symm,
      conn_line hT hG (fun p q hp hq _ _ h => hs p q hp hq h) hm hq (update_self ..) rfl hli.symm]
  intro c hc
  have tri : ∀ p q r : ∀ i, V i, p i = u → q i = u → r i = u → Step T G p q → Step T G p r →
      Step T G q r → c (q, r) + c (p, r) + c (p, q) = 0 := fun p q r hp hq hr h1 h2 h3 =>
    hc (p, q, r) ⟨⟨hp, hq, hr⟩, h1, h2, h3⟩
  have c₀ : ∀ p : ∀ i, V i, p i = u → c (p, p) = 0 := fun p hp => by
    have h := Step.refl T G p
    have := tri p p p hp hp hp h h h
    grind
  have cs : ∀ p q : ∀ i, V i, p i = u → q i = u → Step T G p q → c (q, p) = c (p, q) :=
    fun p q hp hq h => by
      have := tri p q p hp hq hp h (Step.refl T G p) h.symm
      rw [c₀ p hp] at this
      grind
  choose R _hR hR₁ hR₂ using fun k => exists_rooted_adj (hT k)
  -- potentials along the lines
  choose S hS₀ hS using fun k => (R k).exists_sum
  let g : Fin 3 → (∀ i, V i) → F := fun k p =>
    S k (fun x => if x = (R k).r then 0 else c (update p k x, update p k ((R k).par x))) (p k)
  have g₀ : ∀ k p, p k = (R k).r → g k p = 0 := fun k p h => by
    simp only [g]; rw [h, hS₀]; exact ite_eq_left rfl
  have g₁ : ∀ k (p : ∀ i, V i), p k ≠ (R k).r →
      g k p = c (p, update p k ((R k).par (p k))) + g k (update p k ((R k).par (p k))) := fun k p h => by
    simp only [g]; rw [hS k _ _ h, ite_eq_right h, update_eq_self]
    simp only [update_idem, update_self]
  let B : (∀ i, V i) → F := fun p => g j p + g l (update p j (R j).r)
  have B₁ : ∀ p : ∀ i, V i, p j ≠ (R j).r →
      c (p, update p j ((R j).par (p j))) = B p + B (update p j ((R j).par (p j))) := by
    intro p h
    have := g₁ j p h
    simp only [B, update_idem]
    grind
  have hupd : ∀ (p : ∀ i, V i) k y, k ≠ i → p i = u → update p k y i = u := fun p k y hk hp => by
    rw [update_of_ne (Ne.symm hk)]; exact hp
  have B₂ : ∀ p : ∀ i, V i, p i = u → p l ≠ (R l).r →
      c (p, update p l ((R l).par (p l))) = B p + B (update p l ((R l).par (p l))) := by
    have key : ∀ y, ∀ p : ∀ i, V i, p j = y → p i = u → p l ≠ (R l).r →
        c (p, update p l ((R l).par (p l))) = B p + B (update p l ((R l).par (p l))) := by
      intro y
      induction y using (R j).induct with
      | h₀ =>
        intro p hj hp hl
        have h1 := g₁ l p hl
        have h2 : update p j (R j).r = p := by rw [← hj, update_eq_self]
        simp only [B]
        rw [g₀ j p hj, g₀ j _ (by rw [update_of_ne hlj.symm]; exact hj), update_comm hlj, h2]
        grind
      | h y hy ih =>
        rintro p rfl hp hl
        have ih := ih (update p j ((R j).par (p j))) (update_self ..) (hupd p j _ hji hp)
          (by rw [update_of_ne hlj]; exact hl)
        rw [update_of_ne hlj] at ih
        have h1 := B₁ p hy
        have h2 := B₁ (update p l ((R l).par (p l))) (by rw [update_of_ne hlj.symm]; exact hy)
        rw [update_of_ne hlj.symm, update_comm hlj] at h2
        set pj := update p j ((R j).par (p j)) with hpj
        set pl := update p l ((R l).par (p l)) with hpl
        set q := update pj l ((R l).par (p l)) with hq
        have aj := hR₁ j _ hy
        have al := hR₁ l _ hl
        have ipj : pj i = u := hupd p j _ hji hp
        have ipl : pl i = u := hupd p l _ hli hp
        have iq : q i = u := hupd pj l _ hli ipj
        have s1 : Step T G p pj := step_update hG p j (Or.inr aj)
        have s2 : Step T G p pl := step_update hG p l (Or.inr al)
        have s3 : Step T G pj q := step_update hG pj l (by
          rw [hpj, update_of_ne hlj]; exact Or.inr al)
        have s4 : Step T G pl q := by
          rw [hq, hpj, update_comm hlj.symm]
          exact step_update hG pl j (by rw [hpl, update_of_ne hlj.symm]; exact Or.inr aj)
        have hsq : c (p, pj) + c (pj, q) + c (pl, q) + c (p, pl) = 0 := by
          rcases hG.diag p j l _ _ hlj.symm aj al with h | h
          · have s5 : Step T G p q := ⟨Or.inr h, fun k => by
              rcases hall k with rfl | rfl | rfl
              · rw [hp, iq]; exact Or.inl rfl
              · rw [hq, update_of_ne hlj.symm, hpj, update_self]; exact Or.inr aj
              · rw [hq, update_self]; exact Or.inr al⟩
            have h3 := tri p pj q hp ipj iq s1 s5 s3
            have h4 := tri p pl q hp ipl iq s2 s5 s4
            grind
          · have s5 : Step T G pj pl := ⟨Or.inr h, fun k => by
              rcases hall k with rfl | rfl | rfl
              · rw [ipj, ipl]; exact Or.inl rfl
              · rw [hpj, update_self, hpl, update_of_ne hlj.symm]; exact Or.inr aj.symm
              · rw [hpj, update_of_ne hlj, hpl, update_self]; exact Or.inr al⟩
            have h3 := tri p pj pl hp ipj ipl s1 s2 s5
            have h4 := tri pj pl q ipj ipl iq s5 s3 s4
            grind
        grind
    exact fun p => key _ p rfl
  -- edges in one direction
  have B₃ : ∀ k, k ≠ i → ∀ (p : ∀ i, V i) y, p i = u → Near (T k) (p k) y →
      c (p, update p k y) = B p + B (update p k y) := by
    intro k hk p y hp h
    rcases h with rfl | h
    · rw [update_eq_self, c₀ p hp, F.add_self]
    have B₂' : ∀ p : ∀ i, V i, p i = u → p k ≠ (R k).r →
        c (p, update p k ((R k).par (p k))) = B p + B (update p k ((R k).par (p k))) := by
      rcases hall k with rfl | rfl | rfl
      · exact absurd rfl hk
      · exact fun p _ => B₁ p
      · exact B₂
    rcases hR₂ k _ _ h with ⟨h1, rfl⟩ | ⟨h1, h2⟩
    · exact B₂' p hp h1
    · have h3 := B₂' (update p k y) (hupd p k y hk hp) (by rwa [update_self])
      rw [update_self, update_idem, ← h2, update_eq_self] at h3
      rw [← cs p _ hp (hupd p k y hk hp) (step_update hG p k (Or.inr h))] at *
      rw [h3, add_comm]
  refine ⟨B, ?_⟩
  rintro ⟨p, q⟩ ⟨hp, hq, hs⟩
  change c (p, q) = B p + B q
  replace hp : p i = u := hp
  replace hq : q i = u := hq
  have hsj := hs.2 j
  have hsl := hs.2 l
  dsimp only at hsj hsl
  have hm : q = update (update p j (q j)) l (q l) := by
    ext k
    rcases hall k with rfl | rfl | rfl
    · rw [hupd _ l _ hli (hupd p j _ hji hp), hq]
    · rw [update_of_ne hlj.symm, update_self]
    · rw [update_self]
  have h1 := B₃ j hji p (q j) hp hsj
  have h2 := B₃ l hli (update p j (q j)) (q l) (hupd p j _ hji hp) (by rwa [update_of_ne hlj])
  have h3 := step_update hG p j hsj
  have h4 := step_update hG (update p j (q j)) l (y := q l) (by rwa [update_of_ne hlj])
  rw [← hm] at h2 h4
  have h5 := tri p _ q hp (hupd p j _ hji hp) hq h3 hs h4
  grind

/-- A finite union of planes with planes in all three directions is good. -/
lemma good_planes (p : ∀ i, V i) (K : Finset (Σ i, V i)) :
    (planes T G (Set.range (fun i => ⟨i, p i⟩) ∪ K)).Good := by
  induction K using Finset.induction_on with
  | empty =>
    have h1 : (planes T G {⟨0, p 0⟩, ⟨1, p 1⟩}).Good := by
      rw [show ({⟨0, p 0⟩, ⟨1, p 1⟩} : Set (Σ i, V i)) = {⟨0, p 0⟩} ∪ {⟨1, p 1⟩} from rfl, planes_union,
        planes_singleton _ _ ⟨1, p 1⟩]
      refine Sub.Good.union (by rw [planes_singleton]; exact good_plane hT hG _) (good_plane hT hG _)
        (conn_inter_planes hT hG ?_ ⟨_, rfl, by simp⟩ ?_)
      · intro h
        exact absurd (congrArg Sigma.fst (Set.mem_singleton_iff.1 h)) (by simp)
      · rintro y rfl z rfl _ _ h
        exact absurd rfl h
    have h2 : (Set.range (fun i => (⟨i, p i⟩ : Σ i, V i)) ∪ ((∅ : Finset (Σ i, V i)) : Set _)) =
        {⟨0, p 0⟩, ⟨1, p 1⟩} ∪ {⟨2, p 2⟩} := by
      ext y
      constructor
      · rintro (⟨i, rfl⟩ | h)
        · fin_cases i <;> simp
        · simp at h
      · rintro ((rfl | rfl) | rfl)
        exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inl ⟨2, rfl⟩]
    rw [h2, planes_union, planes_singleton]
    refine h1.union (good_plane hT hG _) (conn_inter_planes hT hG ?_ ⟨_, Or.inl rfl, by simp⟩ ?_)
    · rintro (h | h)
      · exact absurd (congrArg Sigma.fst h) (by simp)
      · exact absurd (congrArg Sigma.fst (Set.mem_singleton_iff.1 h)) (by simp)
    · rintro y (rfl | rfl) z (rfl | rfl) _ h h'
      exacts [absurd rfl h', absurd h (by simp), absurd h (by simp), absurd rfl h']
  | insert x K _ ih =>
    by_cases hx : x ∈ Set.range (fun i => (⟨i, p i⟩ : Σ i, V i)) ∪ (K : Set (Σ i, V i))
    · have : Set.range (fun i => (⟨i, p i⟩ : Σ i, V i)) ∪ ((insert x K : Finset _) : Set (Σ i, V i)) =
          Set.range (fun i => (⟨i, p i⟩ : Σ i, V i)) ∪ K := by
        rw [Finset.coe_insert, Set.union_insert, Set.insert_eq_of_mem hx]
      rw [this]; exact ih
    · rw [Finset.coe_insert, Set.union_insert, ← Set.union_singleton, planes_union, planes_singleton]
      have h3 : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide
      refine ih.union (good_plane hT hG _) (conn_inter_planes hT hG hx ?_ fun y _ z _ _ _ _ => ?_)
      · obtain ⟨k, hk, -⟩ := h3 x.1 x.1
        exact ⟨_, Or.inl ⟨k, rfl⟩, hk⟩
      · obtain ⟨k, hk, hk'⟩ := h3 x.1 y.1
        exact ⟨_, Or.inl ⟨k, rfl⟩, hk, hk'⟩

end Trees

/-- **Theorem 1 for products that are indexed by `Fin 3`.** If `G` contains a triangulation of the product
of three connected graphs with at least `n` vertices, then `n ≤ 2 k + 2` for every bound `k` for the
tree-treewidth of `G`. -/
theorem le_of_hasTreeTreewidthAtMost [∀ i, Finite (V i)] {H : ∀ i, SimpleGraph (V i)}
    (hH : ∀ i, (H i).Connected) {G : SimpleGraph (∀ i, V i)} (hG : ContainsTriangulation H G) {n k : ℕ}
    (hn : ∀ i, n ≤ Nat.card (V i)) (hk : HasTreeTreewidthAtMost G k) : n ≤ 2 * k + 2 := by
  choose T hTH hT using fun i => (hH i).exists_isTree_le
  have hG' := hG.mono hTH
  obtain ⟨W, hW, hit⟩ := exists_hitting_set hk
    (fun p : ∀ i, V i => planes T G (Set.range fun i => ⟨i, p i⟩))
    (fun p e ⟨x, _, h⟩ => h.2.2.1) (fun p q r => by
      have := good_planes hT hG' p
        ((Finset.univ.image fun i => ⟨i, q i⟩) ∪ Finset.univ.image fun i => ⟨i, r i⟩)
      rwa [Finset.coe_union, Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.image_univ, ← Set.union_assoc, planes_union, planes_union] at this)
  obtain ⟨i, hi⟩ : ∃ i, ∀ u : V i, ∃ q ∈ W, q i = u := by
    by_contra hcon
    push Not at hcon
    choose u hu using hcon
    obtain ⟨q, hq, x, ⟨i, rfl⟩, h⟩ := hit u
    exact hu i q hq h
  have h1 : Nat.card (V i) ≤ Nat.card W :=
    Nat.card_le_card_of_surjective (fun q : W => q.1 i) fun u => by
      obtain ⟨q, hq, h⟩ := hi u
      exact ⟨⟨q, hq⟩, h⟩
  rw [Nat.card_eq_fintype_card (α := W), Fintype.card_coe] at h1
  exact (hn i).trans (h1.trans hW)

end TreeTreewidthGrids
