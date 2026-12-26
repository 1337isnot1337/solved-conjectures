import WildFourFamily

/-!
# Local tests on the base and on adjoining exterior stars

The two flags distinguish the exceptional vertices from the marked
vertices of the original rainbow five-set. The six-set bound applies
only when at least one of the three exceptions lies outside the set.
A judge is any local seven-vertex test known to hold in every labelling.
-/
namespace WildFour.Factorization

open Finset

variable {V C I : Type*} {U E W : Finset V} {x y : V} {q : Family}

abbrev Judge (C : Type*) := (Fin 7 → Fin 7 → Option C) → (Fin 7 → Bool) → Prop

section Tests

variable [DecidableEq V] (F : Factorization V C)

/-- Omit the diagonal when forming an induced coloured frame. -/
def paint (v w : V) : Option C := if v = w then none else some (F.colour v w)

variable [Fintype C]

/-- Global hypotheses on six- and seven-sets. An exceptional index has
flag true, so the judge may exempt it from the root tests. -/
structure Local (E : Finset V) (J : Judge C) : Prop where
  six : ∀ T : Finset V, T.card = 6 → ¬ E ⊆ T → 2 ≤ (F.missing T).card
  seven : ∀ f : Fin 7 ↪ V, J (fun i j => F.paint (f i) (f j)) (fun i => decide (f i ∈ E))

/-- The saturated families exclude ordinary cores. In the two seven-double
families the earlier six-double search excludes certain clean seven-sets. -/
structure Extra (E W : Finset V) (q : Family) : Prop where
  noCore : q.sat = true → ∀ T, Disjoint E T → ¬ F.Core T
  ordinary : q = .O7 → ∀ T, Disjoint E T → T.card = 7 → F.NoTriple T → (F.doubles T).card ≠ 6
  saturated : q = .S7 → ∀ T, W ⊆ T → (E ∩ T).card ≤ 1 → T.card = 7 →
    F.NoTriple T → (F.doubles T).card ≠ 6

end Tests

/-- Count the vertices incident to colour c inside the indexed frame. -/
def frameCount [DecidableEq C] (colour : I → I → Option C) {k : ℕ}
    (f : Fin k ↪ I) (c : C) : ℕ :=
  (univ.filter fun i => ∃ j, colour (f i) (f j) = some c).card

/-- Number of flagged vertices in a subframe. -/
def frameFlags (flag : I → Bool) {k : ℕ} (f : Fin k ↪ I) : ℕ :=
  (univ.filter fun i => flag (f i)).card

/-- No colour has more than two edges in the subframe. -/
def frameClean [DecidableEq C] (colour : I → I → Option C) {k : ℕ}
    (f : Fin k ↪ I) : Prop :=
  ∀ c, frameCount colour f c = 0 ∨ frameCount colour f c = 2 ∨ frameCount colour f c = 4

/-- Tests on local colours and flags. In S7 the last test requires all
marked vertices, so it only applies to replacements outside the five-set. -/
structure FrameTest [Fintype C] [DecidableEq C] (J : Judge C) (q : Family) (marks : ℕ)
    (colour : I → I → Option C) (flag mark : I → Bool) : Prop where
  six : ∀ f : Fin 6 ↪ I, frameFlags flag f ≤ 2 →
    2 ≤ (univ.filter fun c => frameCount colour f c = 0).card
  seven : ∀ f : Fin 7 ↪ I, J (fun i j => colour (f i) (f j)) (fun i => flag (f i))
  noCore : q.sat = true → ∀ f : Fin 6 ↪ I, frameFlags flag f = 0 → frameClean colour f →
    (univ.filter fun c => frameCount colour f c = 4).card ≠ 2
  ordinary : q = .O7 → ∀ f : Fin 7 ↪ I, frameFlags flag f = 0 → frameClean colour f →
    (univ.filter fun c => frameCount colour f c = 4).card ≠ 6
  saturated : q = .S7 → ∀ f : Fin 7 ↪ I, frameFlags mark f = marks → frameFlags flag f ≤ 1 →
    frameClean colour f → (univ.filter fun c => frameCount colour f c = 4).card ≠ 6

private theorem frame_flags_eq [DecidableEq V] (E : Finset V) (e : I ↪ V) {k : ℕ}
    (f : Fin k ↪ I) :
    frameFlags (fun i => decide (e i ∈ E)) f = (E ∩ univ.map (f.trans e)).card := by
  rw [inter_comm, ← filter_mem_eq_inter, filter_map, card_map]
  unfold frameFlags
  congr 1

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

private theorem induced (he : E.card = 3) (J : Judge C) (h : F.Local E J)
    (ex : F.Extra E W q) (e : I ↪ V) :
    FrameTest J q W.card (fun i j => F.paint (e i) (e j))
      (fun i => decide (e i ∈ E)) (fun i => decide (e i ∈ W)) := by
  constructor
  · intro f le
    rw [frame_flags_eq] at le
    simp_rw [F.frame_count_eq]
    apply h.six _ (by simp)
    intro sub
    rw [inter_eq_left.mpr sub, he] at le
    omega
  · intro f
    exact h.seven (f.trans e)
  · intro sat f clear clean hd
    rw [frame_flags_eq, card_eq_zero, ← disjoint_iff_inter_eq_empty] at clear
    unfold frameClean at clean
    simp_rw [F.frame_count_eq] at clean hd
    exact ex.noCore sat _ clear ⟨by simp, clean, hd⟩
  · intro hq f clear clean
    rw [frame_flags_eq, card_eq_zero, ← disjoint_iff_inter_eq_empty] at clear
    unfold frameClean at clean
    simp_rw [F.frame_count_eq] at clean ⊢
    exact ex.ordinary hq _ clear (by simp) clean
  · intro hq f marks le clean
    rw [frame_flags_eq] at marks le
    unfold frameClean at clean
    simp_rw [F.frame_count_eq] at clean ⊢
    refine ex.saturated hq _ ?_ le (by simp) clean
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left marks.ge)

/-- The base has no additional tests from previous cases. -/
def BaseTest (E : Finset V) (J : Judge C) (U : Finset V) : Prop :=
  FrameTest J .O6 0 (fun i j : U => F.paint i j) (fun i => decide (i.val ∈ E)) (fun _ => false)

theorem base_local (he : E.card = 3) (J : Judge C) (h : F.Local E J) (U : Finset V) :
    F.BaseTest E J U := by
  let e : U ↪ V := Function.Embedding.subtype (fun v => v ∈ U)
  have ex : F.Extra E ∅ .O6 := by constructor <;> simp [Family.sat]
  have g := F.induced he J h ex e
  simp only [notMem_empty, decide_false, card_empty] at g
  exact g

/-- Assemble a virtual frame from the base, the spoke data, and the
colours on edges between exterior centres. -/
def patch (E W : Finset V) (J : Judge C) (q : Family)
    (s : I → Star U C) (link : I → I → Option C) : Prop :=
  FrameTest J q W.card (I := U ⊕ I)
    (fun a b => match a, b with
      | .inl u, .inl v => F.paint u v
      | .inr i, .inl v => some ((s i).spoke v)
      | .inl u, .inr j => some ((s j).spoke u)
      | .inr i, .inr j => link i j)
    (Sum.elim (fun u => decide (u.val ∈ E)) (fun i => (s i).exceptional))
    (Sum.elim (fun u => decide (u.val ∈ W)) (fun _ => false))

private def place (U : Finset V) (e : I ↪ V) (out : ∀ i, e i ∉ U) : U ⊕ I ↪ V where
  toFun := Sum.elim Subtype.val e
  inj' := by
    rintro (u | i) (v | j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (out j ((show u.val = e j from h) ▸ u.property)).elim
    · exact (out i ((show e i = v.val from h).symm ▸ v.property)).elim
    · exact congrArg Sum.inr (e.injective h)

/-- The actual linkage among any number of exterior centres passes the induced tests. -/
theorem patch_local (he : E.card = 3) (J : Judge C) (h : F.Local E J)
    (ex : F.Extra E W q) (sub : W ⊆ U)
    (e : I ↪ V) (out : ∀ i, e i ∉ U) :
    F.patch E W J q (fun i => F.star E U (e i)) (fun i j => F.paint (e i) (e j)) := by
  have ne (i : I) (u : U) : e i ≠ u.val := fun he => out i (he.symm ▸ u.property)
  have g := F.induced he J h ex (place U e out)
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
  · funext a
    rcases a with u | i
    · rfl
    · change false = decide (e i ∈ W)
      exact (decide_eq_false_iff_not.mpr fun hw => out i (sub hw)).symm

/-- Patch one centre into the base. -/
def Single (E W : Finset V) (J : Judge C) (q : Family) (s : Star U C) : Prop :=
  F.patch E W J q (fun _ : Unit => s) (fun _ _ => none)

/-- Patch two centres, retaining their exceptional flags and joining colour. -/
def Pair (E W : Finset V) (J : Judge C) (q : Family) (s t : Star U C) (c : C) : Prop :=
  F.patch E W J q (fun b : Bool => if b then t else s)
    (fun i j => if i = j then none else some c)

theorem single_local (he : E.card = 3) (J : Judge C) (h : F.Local E J)
    (ex : F.Extra E W q) (sub : W ⊆ U)
    (hx : x ∉ U) : F.Single E W J q (F.star E U x) := by
  let e : Unit ↪ V := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
  have link : (fun i j => F.paint (e i) (e j)) = (fun _ _ : Unit => none) := by
    funext i j
    simp [e, paint]
  have g := F.patch_local he J h ex sub e (fun _ => hx)
  rw [link] at g
  exact g

theorem pair_local (he : E.card = 3) (J : Judge C) (h : F.Local E J)
    (ex : F.Extra E W q) (sub : W ⊆ U)
    (hx : x ∉ U) (hy : y ∉ U) (hne : x ≠ y) :
    F.Pair E W J q (F.star E U x) (F.star E U y) (F.colour x y) := by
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
  have g := F.patch_local he J h ex sub e out
  rw [stars, link] at g
  exact g

end WildFour.Factorization
