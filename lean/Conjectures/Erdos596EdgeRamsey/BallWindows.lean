import Conjectures.Erdos596EdgeRamsey.Directions

/-!
# Windows on balls of a free group

The window lemma of Section 2 of `results/erdos-596-edge-ramsey/ordered-lifts.md` in its original
form (`window_lemma`): windows are injections of a ball in a free group. The recursively defined
windows of `Directions.lean` have a map to these windows that preserves the arcs.
-/

namespace Erdos596EdgeRamsey

open Cardinal Set

universe u

/-- The ball `B_r` in the free group: the elements given by words of length at most `r`. -/
def ball (A : Type u) (r : ℕ) : Set (FreeGroup A) := {w | ∃ l, l.length ≤ r ∧ FreeGroup.mk l = w}

/-- Windows of radius `r` with names in `K`: injections of the ball `B_r` into `K`. -/
abbrev BallWindow (A K : Type u) (r : ℕ) : Type u := {x : ball A r → K // Function.Injective x}

/-- The arc `x →_a y`: the function `x` on `B_r` and the translate `a w ↦ y w` on `a B_r` fit
together to an injection on the union. -/
def BallArc {A K : Type u} {r : ℕ} (a : A) (x y : BallWindow A K r) : Prop :=
  ∃ g : FreeGroup A → K, InjOn g (ball A r ∪ (FreeGroup.of a * ·) '' ball A r) ∧
    (∀ w : ball A r, g w = x.1 w) ∧ ∀ w : ball A r, g (FreeGroup.of a * w) = y.1 w

variable {A K : Type u}

/-- The name at a word in a recursively defined window. -/
def name : ∀ r, (windows A K r).V → List (Signed A) → K
  | 0, x, _ => x
  | r + 1, X, [] => name r X.1.1 []
  | r + 1, X, s :: l => name r (X.1.2 s) l

lemma name_center : ∀ (r : ℕ) (X : (windows A K (r + 1)).V) (l : List (Signed A)),
    l.length ≤ r → name (r + 1) X l = name r X.1.1 l
  | 0, _, [], _ => rfl
  | _ + 1, _, [], _ => rfl
  | r + 1, X, s :: l, h => by
    have h1 := name_center r (X.1.2 s) l (by simpa using h)
    have h2 : X.1.1.1.2 s = (X.1.2 s).1.1 := (X.2.1 s).1
    change name (r + 1) (X.1.2 s) l = name r (X.1.1.1.2 s) l
    rw [h1, h2]

lemma name_arc {r : ℕ} {s : Signed A} {X Y : (windows A K r).V} (h : (windows A K r).arc s X Y)
    {l : List (Signed A)} (hl : l.length + 1 ≤ r) : name r X (s :: l) = name r Y l := by
  rcases r with _ | r
  · omega
  · rw [name_center r Y l (by omega), ← h.1]
    rfl

lemma name_mem_supp : ∀ (r : ℕ) (X : (windows A K r).V) (l : List (Signed A)),
    name r X l ∈ (windows A K r).supp X
  | 0, _, _ => mem_singleton _
  | r + 1, X, [] => Or.inl (name_mem_supp r X.1.1 [])
  | r + 1, X, s :: l => Or.inr (mem_iUnion.2 ⟨s, name_mem_supp r (X.1.2 s) l⟩)

/-- The names of a neighbor at the words that leave the ball are new. -/
lemma name_new : ∀ (r : ℕ) (s : Signed A) (l : List (Signed A)), l.length = r →
    FreeGroup.IsReduced (s :: l) → ∀ X Y : (windows A K r).V, (windows A K r).arc s X Y →
      name r Y l ∉ (windows A K r).supp X
  | 0, _, _, _, _, _, _, h => fun h' => h (Eq.symm h')
  | r + 1, s, t :: l, hl, hred, X, Y, h => by
    obtain ⟨hne, hred'⟩ := FreeGroup.isReduced_cons_cons.1 hred
    have h1 := name_new r t l (by simpa using hl) hred' Y.1.1 (Y.1.2 t) (Y.2.1 t)
    have h2 := name_mem_supp r (Y.1.2 t) l
    have h3 : bar s ≠ t := by
      rintro rfl
      have := hne rfl
      simp [bar] at this
    change name r (Y.1.2 t) l ∉ _
    have h4 : name r (Y.1.2 t) l ∉ (windows A K r).supp X.1.1 := fun h4 =>
      Set.disjoint_left.1 (Y.2.2 (bar s) t h3) ⟨by rwa [h.2.1], h1⟩ ⟨h2, h1⟩
    have h5 : name r (Y.1.2 t) l ∉ (windows A K r).supp X.1.1 ∪ (windows A K r).supp Y.1.1 :=
      fun h => h.elim h4 h1
    exact fun h6 => Set.disjoint_left.1 h.2.2 ⟨h6, h5⟩ ⟨Or.inr (mem_iUnion.2 ⟨t, h2⟩), h5⟩

/-- Different reduced words of length at most the radius have different names. -/
lemma name_injective : ∀ (r : ℕ) (X : (windows A K r).V) (l l' : List (Signed A)), l.length ≤ r →
    l'.length ≤ r → FreeGroup.IsReduced l → FreeGroup.IsReduced l' →
      name r X l = name r X l' → l = l' := by
  intro r
  induction r with
  | zero =>
    intro X l l' h h' _ _ _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h), List.length_eq_zero_iff.1 (Nat.le_zero.1 h')]
  | succ r ih =>
    intro X
    have key : ∀ (s : Signed A) (l l' : List (Signed A)), l.length = r → l'.length ≤ r →
        FreeGroup.IsReduced (s :: l) → name (r + 1) X (s :: l) ≠ name (r + 1) X l' := by
      intro s l l' h h' hred heq
      rw [name_center r X l' h'] at heq
      refine name_new r s l h hred X.1.1 (X.1.2 s) (X.2.1 s) ?_
      change name r (X.1.2 s) l = _ at heq
      rw [heq]
      exact name_mem_supp r _ _
    intro l l' h h' hred hred' heq
    rcases Nat.lt_or_ge l.length (r + 1) with h1 | h1 <;>
      rcases Nat.lt_or_ge l'.length (r + 1) with h2 | h2
    · rw [name_center r X l (by omega), name_center r X l' (by omega)] at heq
      exact ih _ l l' (by omega) (by omega) hred hred' heq
    · rcases l' with _ | ⟨t, l'⟩
      · simp at h2
      · exact absurd heq.symm (key t l' l (by simp at h' h2; omega) (by omega) hred')
    · rcases l with _ | ⟨s, l⟩
      · simp at h1
      · exact absurd heq (key s l l' (by simp at h h1; omega) (by omega) hred)
    · rcases l with _ | ⟨s, l⟩
      · simp at h1
      rcases l' with _ | ⟨t, l'⟩
      · simp at h2
      simp only [List.length_cons] at h h1 h' h2
      by_cases hst : s = t
      · subst hst
        rw [ih (X.1.2 s) l l' (by omega) (by omega) (hred.infix ⟨[s], [], by simp⟩)
          (hred'.infix ⟨[s], [], by simp⟩) heq]
      · refine absurd (show name r (X.1.2 s) l = name r (X.1.2 t) l' from heq) fun h3 => ?_
        have h4 := name_new r s l (by omega) hred X.1.1 (X.1.2 s) (X.2.1 s)
        have h5 := name_new r t l' (by omega) hred' X.1.1 (X.1.2 t) (X.2.1 t)
        refine Set.disjoint_left.1 (X.2.2 s t hst) ⟨name_mem_supp r _ l, h4⟩ ?_
        rw [h3]
        exact ⟨name_mem_supp r _ l', h5⟩

section

open scoped Classical

lemma mem_ball {r : ℕ} {w : FreeGroup A} : w ∈ ball A r ↔ w.toWord.length ≤ r := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact (FreeGroup.norm_mk_le (L₁ := l)).trans hl
  · exact fun h => ⟨w.toWord, h, FreeGroup.mk_toWord⟩

/-- The injection of the ball given by a recursively defined window. -/
noncomputable def toBall (r : ℕ) (X : (windows A K r).V) : BallWindow A K r :=
  ⟨fun w => name r X w.1.toWord, fun v w h => Subtype.ext (FreeGroup.toWord_injective
    (name_injective r X _ _ (mem_ball.1 v.2) (mem_ball.1 w.2) FreeGroup.isReduced_toWord
      FreeGroup.isReduced_toWord h))⟩

/-- Multiplication by a generator adds its letter to the reduced word or cancels the first letter. -/
lemma toWord_of_mul (a : A) (w : FreeGroup A) :
    ((FreeGroup.of a * w).toWord = (a, true) :: w.toWord) ∨
      w.toWord = (a, false) :: (FreeGroup.of a * w).toWord := by
  rcases hw : w.toWord with _ | ⟨⟨b, ε⟩, l⟩
  · left
    rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, hw]
    rfl
  · have hred : FreeGroup.IsReduced ((b, ε) :: l) := hw ▸ FreeGroup.isReduced_toWord
    by_cases h : b = a ∧ ε = false
    · obtain ⟨rfl, rfl⟩ := h
      right
      have h1 : w = (FreeGroup.of b)⁻¹ * FreeGroup.mk l := by
        rw [← FreeGroup.mk_toWord (x := w), hw]
        rfl
      have h2 : FreeGroup.of b * w = FreeGroup.mk l := by rw [h1, mul_inv_cancel_left]
      rw [h2, FreeGroup.toWord_mk, (hred.infix ⟨[(b, false)], [], by simp⟩).reduce_eq]
    · left
      rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, hw, List.singleton_append]
      refine FreeGroup.IsReduced.reduce_eq (FreeGroup.isReduced_cons_cons.2 ⟨fun h1 => ?_, hred⟩)
      rcases ε with _ | _
      · exact absurd ⟨h1.symm, rfl⟩ h
      · rfl

/-- The map to windows on balls preserves the arcs. -/
lemma toBall_arc {r : ℕ} {a : A} {X Y : (windows A K r).V}
    (h : (windows A K r).arc (a, true) X Y) : BallArc a (toBall r X) (toBall r Y) := by
  have hcomm : ∀ w ∈ ball A r, FreeGroup.of a * w ∈ ball A r →
      name r X (FreeGroup.of a * w).toWord = name r Y w.toWord := by
    intro w hw haw
    rw [mem_ball] at hw haw
    rcases toWord_of_mul a w with h1 | h1
    · rw [h1]
      rw [h1, List.length_cons] at haw
      exact name_arc h haw
    · rw [h1]
      rw [h1, List.length_cons] at hw
      exact (name_arc (windows_arc_symm r _ _ _ h) hw).symm
  have hnew : ∀ w ∈ ball A r, FreeGroup.of a * w ∉ ball A r →
      name r Y w.toWord ∉ (windows A K r).supp X := by
    intro w hw haw
    rw [mem_ball] at hw haw
    rcases toWord_of_mul a w with h1 | h1
    · rw [h1, List.length_cons] at haw
      refine name_new r (a, true) _ (by omega) ?_ X Y h
      rw [← h1]
      exact FreeGroup.isReduced_toWord
    · rw [h1, List.length_cons] at hw
      omega
  let g : FreeGroup A → K := fun u => if u ∈ ball A r then name r X u.toWord else
    name r Y ((FreeGroup.of a)⁻¹ * u).toWord
  have hg1 : ∀ w ∈ ball A r, g w = name r X w.toWord := fun w hw => ite_eq_left hw
  have hg2 : ∀ w ∈ ball A r, g (FreeGroup.of a * w) = name r Y w.toWord := by
    intro w hw
    by_cases h1 : FreeGroup.of a * w ∈ ball A r
    · rw [hg1 _ h1, hcomm w hw h1]
    · simp only [g, ite_eq_right h1, inv_mul_cancel_left]
  have hX : ∀ v ∈ ball A r, ∀ w ∈ ball A r, g v = g w → v = w := by
    intro v hv w hw h1
    rw [hg1 v hv, hg1 w hw] at h1
    exact congrArg Subtype.val ((toBall r X).2 (a₁ := ⟨v, hv⟩) (a₂ := ⟨w, hw⟩) h1)
  have hXY : ∀ v ∈ ball A r, ∀ w ∈ ball A r, g v = g (FreeGroup.of a * w) →
      v = FreeGroup.of a * w := by
    intro v hv w hw h1
    by_cases h2 : FreeGroup.of a * w ∈ ball A r
    · exact hX v hv _ h2 h1
    · rw [hg1 v hv, hg2 w hw] at h1
      exact absurd (h1 ▸ name_mem_supp r X v.toWord) (hnew w hw h2)
  refine ⟨g, ?_, fun w => hg1 w w.2, fun w => hg2 w w.2⟩
  rintro v (hv | ⟨v, hv, rfl⟩) w (hw | ⟨w, hw, rfl⟩) h1
  · exact hX v hv w hw h1
  · exact hXY v hv w hw h1
  · exact (hXY w hw v hv h1.symm).symm
  · have h2 : g (FreeGroup.of a * v) = g (FreeGroup.of a * w) := h1
    rw [hg2 v hv, hg2 w hw] at h2
    have h3 : v = w :=
      congrArg Subtype.val ((toBall r Y).2 (a₁ := ⟨v, hv⟩) (a₂ := ⟨w, hw⟩) h2)
    rw [h3]

end

/-- **The window lemma.** For every set `A` of directions, every palette `C` and every radius `r`
there is a set `K` of names such that every coloring of the windows of radius `r` has a window with
an outgoing neighbor of its own color in each direction. -/
theorem window_lemma (A C : Type u) (r : ℕ) :
    ∃ K : Type u, ∀ c : BallWindow A K r → C, ∃ x, ∀ a, ∃ y, BallArc a x y ∧ c y = c x := by
  obtain ⟨K, hK⟩ := exists_same_color A C r
  refine ⟨K, fun c => ?_⟩
  obtain ⟨x, hx⟩ := hK fun x => c (toBall r x)
  refine ⟨toBall r x, fun a => ?_⟩
  obtain ⟨y, h1, h2⟩ := hx a
  exact ⟨toBall r y, toBall_arc h1, h2⟩

end Erdos596EdgeRamsey
