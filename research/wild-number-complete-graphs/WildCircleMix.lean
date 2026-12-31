import WildCircleWin

/-!
# Recolourings of the cyclic factorization

Take the round-robin colouring in coordinates modulo eleven and
modulo three. Each new perfect matching may use any edges from
two old matchings. This allows simultaneous changes. There is no
hypothesis on how many colours have changed.
-/

namespace WildExchange.Cyclic
open WildFour

def round (a : Port) : Point → Point := splitMate a.1 a.1 a.2

def usesTwo (m : Point → Point) : Prop :=
  ∃ a b : Port, ∀ x, m x = round a x ∨ m x = round b x

private theorem round_inv : ∀ a : Port, ∀ x : Point,
    round a (round a x) = x := by decide +kernel

private theorem keep {f m : Point → Point} (inv : Function.Involutive m)
    (back : Function.Involutive f) (x : Point) :
    m (f x) = f (f x) ↔ m x = f x := by
  rw [back x]
  exact ⟨fun h => (congrArg m h).symm.trans (inv _),fun h => by rw [← h,inv]⟩

private theorem along {f g m : Point → Point} (inv : Function.Involutive m)
    (finv : Function.Involutive f) (back : Function.Involutive g)
    (either : ∀ x, m x = f x ∨ m x = g x) (x : Point) :
    m (g x) = f (g x) ↔ m x = f x := by
  by_cases h : m x = g x
  · rw [show m (g x) = x by rw [← h,inv],h]
    exact ⟨fun e => ((congrArg f e).trans (finv _)).symm,fun e => by rw [e,finv]⟩
  have ne : m (g x) ≠ g (g x) := mt (keep inv back x).mp h
  exact iff_of_true ((either _).resolve_right ne) ((either _).resolve_right h)

private theorem reflect_flag (a : Port) (p : Point → Prop)
    (sym : ∀ x, p (round a x) ↔ p x) (i : Block) (j : Layer) :
    p (some (reflect a.1 i,2*a.2-j)) ↔ p (some (i,j)) := by
  by_cases h : j = a.2 ∧ i = a.1
  · have r : ∀ u, reflect u u = u := by decide +kernel
    have s : ∀ u : Layer, 2*u-u = u := by decide +kernel
    rw [h.1,h.2,r,s]
  simpa [round,splitMate,h] using sym (some (i,j))

private def step (a b i : Block) := reflect b (reflect a i)
private def visitRow (a b : Block) : ℕ → Block
  | 0 => a
  | n+1 =>
    let i := visitRow a b n
    step a b (step a b (step a b i))

-- Three double reflections preserve the layer and translate
-- the row by six times the difference of the two centres.
set_option maxHeartbeats 2000000 in
private theorem visits : ∀ a b : Block, a ≠ b → ∀ i : Block,
    ∃ n : Fin 11, visitRow a b n.val = i := by decide +kernel

private theorem rows {a b : Port} (ne : a.1 ≠ b.1) (p : Point → Prop)
    (left : ∀ x, p (round a x) ↔ p x) (right : ∀ x, p (round b x) ↔ p x)
    (i : Block) (j : Layer) : p (some (i,j)) ↔ p (some (a.1,j)) := by
  let t := fun z : Layer => 2*b.2-(2*a.2-z)
  have triple : ∀ x y z : Layer,
      let k := fun w => 2*y-(2*x-w)
      k (k (k z)) = z := by decide +kernel
  have go (x : Block) (z : Layer) :
      p (some (step a.1 b.1 x,t z)) ↔ p (some (x,z)) :=
    (reflect_flag b p right _ _).trans (reflect_flag a p left _ _)
  suffices ∀ n, p (some (visitRow a.1 b.1 n,j)) ↔ p (some (a.1,j)) by
    obtain ⟨n,h⟩ := visits _ _ ne i
    exact h ▸ this n.val
  intro n
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    have e : t (t (t j)) = j := triple a.2 b.2 j
    have h := (go (step a.1 b.1 (step a.1 b.1 (visitRow a.1 b.1 n))) (t (t j))).trans
      ((go _ _).trans ((go _ _).trans ih))
    rwa [e] at h

private theorem pure (a : Port) : regular (round a) a.1 := by
  intro i ne j
  exact ⟨2*a.2-j,by simp [round,splitMate,ne]⟩

private theorem chosen {a b : Port} {m : Point → Point} (inv : Function.Involutive m)
    (either : ∀ x, m x = round a x ∨ m x = round b x)
    (root : m none = round a none) : allowed m := by
  by_cases eq : a.1 = b.1
  · left
    refine ⟨a.1,?_⟩
    intro i hi j
    rcases either (some (i,j)) with left | right
    · rw [left]
      exact pure a i hi j
    rw [right,eq]
    exact pure b i (ne_of_ne_of_eq hi eq) j
  let p := fun x => m x = round a x
  have left : ∀ x, p (round a x) ↔ p x := keep inv (round_inv a)
  have right : ∀ x, p (round b x) ↔ p x := along inv (round_inv a) (round_inv b) either
  have strip := rows eq p left right
  have home (i) : p (some (i,a.2)) :=
    (strip i _).mpr ((left none).mpr root)
  by_cases all : ∀ x, p x
  · have : m = round a := funext all
    exact Or.inl ⟨a.1,this.symm ▸ pure a⟩
  have outside (i) (j : Layer) (hj : j ≠ a.2) : ¬ p (some (i,j)) := by
    intro yes
    apply all
    rintro (_|⟨r,t⟩)
    · exact root
    have layer : ∀ x y z : Layer, y ≠ x → z = x ∨ z = y ∨ z = 2*x-y := by decide +kernel
    rcases layer _ _ t hj with e|e|e
    · rw [e]
      exact home r
    · rw [e]
      exact (strip _ _).mpr ((strip _ _).mp yes)
    rw [e]
    exact (strip _ _).mpr ((strip _ _).mp ((reflect_flag a p left _ _).mpr yes))
  have same : b.2 = a.2 := by
    by_contra ne
    have move : ∀ x y : Layer, x ≠ y → 2*x-y ≠ y := by decide +kernel
    exact outside _ _ (move _ _ ne) ((reflect_flag b p right _ _).mpr (home a.1))
  right
  refine ⟨a.1,b.1,a.2,eq,?_⟩
  funext v
  rcases v with _|⟨i,j⟩
  · exact root
  by_cases hj : j = a.2
  · subst j
    exact (home i).trans (by simp [round,splitMate])
  rw [(either _).resolve_left (outside i j hj)]
  simp [round,splitMate,same,hj]

theorem two_allowed {m : Point → Point} (inv : Function.Involutive m) (h : usesTwo m) :
    allowed m := by
  obtain ⟨a,b,either⟩ := h
  rcases either none with f|g
  · exact chosen inv either f
  exact chosen inv (fun x => (either x).symm) g

/-- Every new matching lies in the union of two cyclic matchings.
They may be different pairs for different colours. -/
theorem cyclic_two {C : Type*} [Fintype C] (F : Factorization Point C)
    (nc : Fintype.card C = 33) (two : ∀ c, usesTwo (F.mate c)) :
    132 ≤ (good F).card ∧ HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (some x) (some y)) 22 := by
  have ok : fits F := fun c => two_allowed (F.invol c) (two c)
  exact ⟨good_count F nc ok,sharp F nc ok⟩

end WildExchange.Cyclic
