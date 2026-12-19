import Conjectures.Erdos917Grids

/-! # A normalized coloring forces the same color on two adjacent cells -/

noncomputable section
namespace Erdos917
variable {t m : ℕ} {s : Spares t}

structure Normal (s : Spares t) (m : ℕ) where
  d : V t m → Hue t
  proper : ∀ {x y}, (grid s m).Adj x y → d x ≠ d y
  fixed : ∀ a, d (pal a) = a
  witness : State t m

namespace Normal

variable (c : Normal s m)

theorem separate {x y : V t m} (h : ∀ w, code s w x ≠ code s w y) :
    c.d x ≠ c.d y :=
  c.proper (.inl ⟨fun he => h c.witness (congrArg (code s c.witness) he), h⟩)

theorem allowed (x : V t m) : ∃ w, c.d x = code s w x := by
  by_contra! h
  exact c.separate (x := pal (c.d x)) (y := x) (fun w => h w) (c.fixed _)

theorem marked (hm : 0 < m) (i : Fin t) (b : Bool) :
    ∃ (x : Fin m) (w : State t m), c.d (line i b x) = w.mark i b := by
  let f (a : Bool) := base (s.get i a)
  have hi : Function.Injective f := by
    intro a a' h
    apply s.inj i
    simpa [f, base] using h
  apply path_forces_mark (ι := State t m) hm (fun x => c.d (line i b x)) f (fun w => w.index i b)
    (fun w => w.mark i b) (fun x => c.allowed (line i b x))
  intro x y h
  apply c.separate
  intro w
  apply paint_step f hi (w.index i b) (w.mark i b) _ h
  intro a
  unfold State.mark
  split_ifs <;> simp [f, base, free, s.avoid]

theorem gate_free (i : Fin t) (b : Bool) (hs : c.d (sel b) = base i) :
    c.d (gate i) = free true := by
  have h : c.d (gate i) ≠ base i := by
    rw [← hs]
    apply c.separate
    intro w
    cases b <;> simp [code, gate, sel, State.active, base, free] <;> grind
  obtain ⟨w, hw⟩ := c.allowed (gate i)
  simp only [code, gate, ↓reduceIte] at hw
  split at hw
  · exact hw
  · contradiction

theorem forced (hm : 0 < m) (i : Fin t) (b : Bool) (hs : c.d (sel b) = base i) :
    ∃ r u, c.d (cell (i,r,u)) = none := by
  obtain ⟨r, w, hr⟩ := c.marked hm i true
  have hr' : c.d (line i true r) ≠ free true := by
    rw [← c.gate_free i b hs]
    apply c.separate
    intro v
    simp only [code, line, gate, paint, State.mark, ↓reduceIte]
    split_ifs <;> simp [base, free, s.avoid]
  have hrow : c.d (line i true r) = base i := by
    simp only [State.mark, ↓reduceIte] at hr
    split at hr <;> first | exact hr | contradiction
  obtain ⟨u, v, hu⟩ := c.marked hm i false
  have hcol : c.d (line i false u) = free (v.dir i) := hu
  obtain ⟨a, ha⟩ := c.allowed (block i)
  have hblock : c.d (block i) = free (!a.dir i) := ha
  have hd : v.dir i ≠ !a.dir i := by
    intro he
    apply c.separate (x := line i false u) (y := block i) _ (hcol.trans
      ((congrArg free he).trans hblock.symm))
    intro p
    simp only [code, line, block, paint, State.mark, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [base, free]
  refine ⟨r, u, ?_⟩
  have hrn : c.d (cell (i,r,u)) ≠ base i := by
    rw [← hrow]
    apply c.separate
    intro p
    simp only [code, cell, line, State.entry, State.mark, State.index, paint, ↓reduceIte]
    split_ifs <;> simp [base, free, Ne.symm (s.avoid i _)] <;> grind
  have hcn : c.d (cell (i,r,u)) ≠ free (v.dir i) := by
    rw [← hcol]
    apply c.separate
    intro p
    simp only [code, cell, line, State.entry, State.mark, State.index, paint,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [base, free, Ne.symm (s.avoid i _)]
  have hbn : c.d (cell (i,r,u)) ≠ free (!a.dir i) := by
    rw [← hblock]
    apply c.separate
    intro p
    simp only [code, cell, block, State.entry, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [base, free]
  obtain ⟨p, hp⟩ := c.allowed (cell (i,r,u))
  simp only [code, cell, State.entry] at hp
  split_ifs at hp
  · exact hp
  · have he : p.dir i = v.dir i ∨ p.dir i = !a.dir i := by
      cases h₁ : p.dir i <;> cases h₂ : v.dir i <;> cases h₃ : a.dir i <;> simp_all
    rcases he with he | he
    · exact (hcn (hp.trans (congrArg free he))).elim
    · exact (hbn (hp.trans (congrArg free he))).elim
  · contradiction

include c in
theorem impossible (hm : 0 < m) : False := by
  obtain ⟨w, hw⟩ := c.allowed (sel true)
  obtain ⟨v, hv⟩ := c.allowed (sel false)
  change c.d (sel true) = base w.l.1 at hw
  change c.d (sel false) = base v.r.1 at hv
  have hne : w.l.1 ≠ v.r.1 := by
    intro he
    apply c.separate (x := sel true) (y := sel false) _ (hw.trans ((congrArg base he).trans hv.symm))
    intro u
    simp [sel, code, base, u.ne]
  obtain ⟨r,u,hu⟩ := c.forced hm _ _ hw
  obtain ⟨r',u',hu'⟩ := c.forced hm _ _ hv
  exact c.proper (.inr ⟨(w.l.1,r,u),(v.r.1,r',u'),hne,rfl,rfl⟩) (hu.trans hu'.symm)

end Normal

theorem witness (s : Spares t) (i : Fin t) (hm : 0 < m) : Nonempty (State t m) := by
  let p : Fin m := ⟨0,hm⟩
  exact ⟨⟨(s.get i true,p,p),(s.get i false,p,p), (s.inj i).ne (by decide)⟩⟩

theorem not_colorable (s : Spares t) (ht : 3 ≤ t) (hm : 0 < m) :
    ¬(grid s m).Colorable (t + 3) := by
  intro h
  let C : (grid s m).Coloring (Hue t) := h.toColoring (by simp [Hue])
  have hf : Function.Injective (C ∘ pal) := by
    apply C.injective_comp_of_pairwise_adj
    intro i j hij
    exact .inl ⟨by simpa [pal] using hij, fun _ => hij⟩
  let e := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf, rfl⟩)
  let c : Normal s m := {
    d := fun x => e.symm (C x)
    proper := fun hxy => e.symm.injective.ne (C.valid hxy)
    fixed := fun i => e.symm_apply_apply i
    witness := (witness s ⟨0,by omega⟩ hm).some }
  exact c.impossible hm

end Erdos917
