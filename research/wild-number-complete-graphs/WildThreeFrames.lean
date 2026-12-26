import WildThreeStars

/-!
# Local tests on the base and on one or two exterior stars

A frame records only the colours of distinct pairs and which indices are
exempt from the root tests. A judge is any local seven-vertex test
known to hold in every labelling. No assumption on the diagonal of the
factorization is needed.
-/

namespace WildThree.Factorization

open Finset

variable {V C I : Type*} {U E : Finset V} {x y : V} {n : ℕ}

abbrev Judge (C : Type*) := (Fin 7 → Fin 7 → Option C) → (Fin 7 → Bool) → Prop

section Tests

variable [DecidableEq V] (F : Factorization V C)

/-- Omit the diagonal when forming an induced coloured frame. -/
def paint (v w : V) : Option C := if v = w then none else some (F.colour v w)

variable [Fintype C]

/-- Global hypotheses on six- and seven-sets. An exceptional index has
flag true, so the judge may exempt it from the root tests. -/
structure Local (E : Finset V) (J : Judge C) : Prop where
  six : ∀ T : Finset V, T.card = 6 → 2 ≤ (F.missing T).card
  seven : ∀ f : Fin 7 ↪ V, J (fun i j => F.paint (f i) (f j)) (fun i => decide (f i ∈ E))

/-- The extra restriction in the second pass concerns only sets avoiding E. -/
def Extra (E : Finset V) (n : ℕ) : Prop :=
  n = 7 → ∀ T : Finset V, Disjoint E T → T.card = 7 → F.NoTriple T → (F.doubles T).card ≠ 6

end Tests

/-- Count the vertices incident to colour c inside the indexed frame. -/
def frameCount [DecidableEq C] (colour : I → I → Option C) {k : ℕ}
    (f : Fin k ↪ I) (c : C) : ℕ :=
  (univ.filter fun i => ∃ j, colour (f i) (f j) = some c).card

/-- The six-set bound, the seven-set judge and the conditional extra test,
stated entirely on the supplied local colours and flags. -/
structure FrameTest [Fintype C] [DecidableEq C] (J : Judge C) (n : ℕ)
    (colour : I → I → Option C) (flag : I → Bool) : Prop where
  six : ∀ f : Fin 6 ↪ I, 2 ≤ (univ.filter fun c => frameCount colour f c = 0).card
  seven : ∀ f : Fin 7 ↪ I, J (fun i j => colour (f i) (f j)) (fun i => flag (f i))
  extra : n = 7 → ∀ f : Fin 7 ↪ I, (∀ i, flag (f i) = false) →
    (∀ c, frameCount colour f c = 0 ∨ frameCount colour f c = 2 ∨ frameCount colour f c = 4) →
    (univ.filter fun c => frameCount colour f c = 4).card ≠ 6

variable [DecidableEq V] (F : Factorization V C)

private theorem paint_iff (v w : V) (c : C) :
    F.paint v w = some c ↔ w = F.mate c v := by
  by_cases h : v = w
  · subst w
    simp [paint, (F.ne c v).symm]
  simp only [paint, ite_eq_right h, Option.some.injEq, F.edge c v w h]
  exact eq_comm

variable [DecidableEq C]

/-- Relabelling preserves the number of endpoints in each matching. -/
theorem frame_count_eq (e : I ↪ V) {k : ℕ} (f : Fin k ↪ I) (c : C) :
    frameCount (fun i j => F.paint (e i) (e j)) f c =
      (F.ends (univ.map (f.trans e)) c).card := by
  unfold frameCount ends
  rw [filter_map, card_map]
  congr 1
  ext i
  simp [F.paint_iff, mem_map]

variable [Fintype C]

private theorem induced (J : Judge C) (h : F.Local E J) (ex : F.Extra E n) (e : I ↪ V) :
    FrameTest J n (fun i j => F.paint (e i) (e j)) (fun i => decide (e i ∈ E)) := by
  constructor
  · intro f
    simp_rw [F.frame_count_eq]
    exact h.six _ (by simp)
  · intro f
    exact h.seven (f.trans e)
  · intro hn f clear clean
    simp_rw [F.frame_count_eq] at clean ⊢
    refine ex hn (univ.map (f.trans e)) ?_ (by simp) clean
    apply disjoint_left.mpr
    intro v hv ht
    obtain ⟨i, _, rfl⟩ := mem_map.mp ht
    exact (decide_eq_false_iff_not.mp (clear i)) hv

/-- Base-only tests, without imposing the extra prohibition on the base. -/
def BaseTest (E : Finset V) (J : Judge C) (U : Finset V) : Prop :=
  FrameTest J 0 (fun i j : U => F.paint i j) (fun i => decide (i.val ∈ E))

theorem base_local (J : Judge C) (h : F.Local E J) (U : Finset V) : F.BaseTest E J U := by
  let e : U ↪ V := Function.Embedding.subtype (fun v => v ∈ U)
  have h0 : F.Extra E 0 := fun h => (by omega)
  exact F.induced J h h0 e

/-- Assemble a virtual frame from the base, the spoke data, and the
colours on edges between exterior centres. -/
def patch (E : Finset V) (J : Judge C) (n : ℕ) (s : I → Star U C) (link : I → I → Option C) : Prop :=
  FrameTest J n (I := U ⊕ I)
    (fun a b => match a, b with
      | .inl u, .inl v => F.paint u v
      | .inr i, .inl v => some ((s i).spoke v)
      | .inl u, .inr j => some ((s j).spoke u)
      | .inr i, .inr j => link i j)
    (Sum.elim (fun u => decide (u.val ∈ E)) (fun i => (s i).exceptional))

private def place (U : Finset V) (e : I ↪ V) (out : ∀ i, e i ∉ U) : U ⊕ I ↪ V where
  toFun := Sum.elim Subtype.val e
  inj' := by
    rintro (u | i) (v | j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (out j ((show u.val = e j from h) ▸ u.property)).elim
    · exact (out i ((show e i = v.val from h).symm ▸ v.property)).elim
    · exact congrArg Sum.inr (e.injective h)

private theorem patch_local (J : Judge C) (h : F.Local E J) (ex : F.Extra E n)
    (e : I ↪ V) (out : ∀ i, e i ∉ U) :
    F.patch E J n (fun i => F.star E U (e i)) (fun i j => F.paint (e i) (e j)) := by
  have ne (i : I) (u : U) : e i ≠ u.val := fun he => out i (he.symm ▸ u.property)
  have g := F.induced J h ex (place U e out)
  unfold patch
  convert g using 1
  · funext a b
    rcases a with u | i <;> rcases b with v | j
    · rfl
    · change some (F.colour (e j) u) = F.paint u (e j)
      rw [paint, ite_eq_right (ne j u).symm, F.symm]
    · change some (F.colour (e i) v) = F.paint (e i) v
      rw [paint, ite_eq_right (ne i v)]
    · rfl
  · funext a
    cases a <;> rfl

/-- Patch one centre into the base. -/
def Single (E : Finset V) (J : Judge C) (n : ℕ) (s : Star U C) : Prop :=
  F.patch E J n (fun _ : Unit => s) (fun _ _ => none)

/-- Patch two centres, retaining their exceptional flags and joining colour. -/
def Pair (E : Finset V) (J : Judge C) (n : ℕ) (s t : Star U C) (c : C) : Prop :=
  F.patch E J n (fun b : Bool => if b then t else s)
    (fun i j => if i = j then none else some c)

theorem single_local (J : Judge C) (h : F.Local E J) (ex : F.Extra E n)
    (hx : x ∉ U) : F.Single E J n (F.star E U x) := by
  let e : Unit ↪ V := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
  have link : (fun i j => F.paint (e i) (e j)) = (fun _ _ : Unit => none) := by
    funext i j
    simp [e, paint]
  have g := F.patch_local J h ex e (fun _ => hx)
  rw [link] at g
  exact g

theorem pair_local (J : Judge C) (h : F.Local E J) (ex : F.Extra E n)
    (hx : x ∉ U) (hy : y ∉ U) (hne : x ≠ y) :
    F.Pair E J n (F.star E U x) (F.star E U y) (F.colour x y) := by
  let e : Bool ↪ V := ⟨fun b => if b then y else x, by
    intro i j he
    cases i <;> cases j
    · rfl
    · exact (hne he).elim
    · exact (hne.symm he).elim
    · rfl⟩
  have out : ∀ i, e i ∉ U := by
    rintro (_ | _)
    · exact hx
    · exact hy
  have stars : (fun i => F.star E U (e i)) =
      (fun b : Bool => if b then F.star E U y else F.star E U x) := by
    funext b
    cases b <;> rfl
  have link : (fun i j => F.paint (e i) (e j)) =
      (fun i j : Bool => if i = j then none else some (F.colour x y)) := by
    funext i j
    have left : e false = x := rfl
    have right : e true = y := rfl
    cases i <;> cases j <;> simp [paint, left, right, hne, hne.symm, F.symm y x]
  have g := F.patch_local J h ex e out
  rw [stars, link] at g
  exact g

end WildThree.Factorization
