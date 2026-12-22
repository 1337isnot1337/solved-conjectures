import Conjectures.Asides.Xkcd2529Detour

/-!
# Information preserved by repeated insertions

The column of a new peak is recorded explicitly. The output itself
determines the direction in which the replacement is traversed.
-/

namespace MarbleWalk.Detour

private theorem no_opposite {p q : Point} {w : Path} (hn : w.Nodup)
    (h : [p,q] <:+: w) (h' : [q,p] <:+: w) : False := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨c,d,e'⟩ := h'
  have ea : w = a ++ p :: q :: b := by simpa using e.symm
  have ec : w = (c ++ [q]) ++ p :: d := by simpa using e'.symm
  obtain ⟨rfl,_⟩ := pivot_unique (p := p) (ea ▸ hn) (ea.symm.trans ec)
  rw [ea] at hn
  exact (List.nodup_append.mp hn).2.2 q (by simp) q (by simp) rfl

private theorem orientation {u w : Path} {f g : Bool} (len : 2 ≤ u.length)
    (hn : w.Nodup) (h : orient f u <:+: w) (h' : orient g u <:+: w) : f = g := by
  obtain ⟨p,q,t,rfl⟩ : ∃ p q t, u = p :: q :: t := by
    cases u with
    | nil => simp at len
    | cons p u =>
      cases u with
      | nil => simp at len
      | cons q t => exact ⟨p,q,t,rfl⟩
  have i : [p,q] <:+: p :: q :: t := List.infix_append_left (l₂ := t)
  cases f <;> cases g
  · rfl
  · exact (no_opposite hn (i.trans h) (i.reverse.trans h')).elim
  · exact (no_opposite hn (i.trans h') (i.reverse.trans h)).elim
  · rfl

/-- If x is recorded, recovery no longer needs a bound on pre-existing runs. -/
theorem recover_recorded {w w' v : Path} {z z' d : ℤ} {s : Kind} {f f' g : Bool} {r : ℕ}
    (hv : v.Nodup) (equal : base z d g = base z' d g)
    (hw : Insert r w z s d f g v) (hw' : Insert r w' z' s d f' g v) :
    w = w' ∧ z = z' := by
  have ez : z = z' := by cases g <;> simpa [base] using equal
  subst z'
  obtain ⟨y,a,b,h₁,rfl,rfl⟩ := hw
  obtain ⟨y',a',b',h₂,rfl,e⟩ := hw'
  have ta := recover_height (r := r) h₁
  have tb := recover_height (r := r) h₂
  rw [← e] at tb
  have ey : y = y' := by
    have h := ta.2 _ tb.1 rfl
    have h' := tb.2 _ ta.1 rfl
    change peak s y' r ≤ peak s y r at h
    change peak s y r ≤ peak s y' r at h'
    unfold peak at h h'
    omega
  subst y'
  let x := base z d g
  have ef : f = f' := by
    refine orientation (u := segment (left s x y d) (right s x y d) (body s x y d r))
      ?_ hv (List.infix_append _ _ _) ?_
    · simp [segment]
    · rw [e]
      exact List.infix_append _ _ _
  subst f'
  obtain ⟨rfl,rfl⟩ := plug_unique hv e
  exact ⟨rfl,rfl⟩

def columns (w : Path) := w.toFinset.image Prod.fst

theorem mem_columns {w : Path} {x : ℤ} :
    x ∈ columns w ↔ ∃ p ∈ w, p.1 = x := by simp [columns]

noncomputable def long (r : ℕ) (w : Path) : Finset ℤ := by
  classical
  exact (columns w).filter (fun x => Tall (r+1) x w)

theorem mem_long {w : Path} {r : ℕ} {x : ℤ} :
    x ∈ long r w ↔ Tall (r+1) x w := by
  classical
  rw [long,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨t,ht,hl,hx⟩
  cases t with
  | nil => simp at hl
  | cons p t => exact mem_columns.mpr ⟨p,ht.subset List.mem_cons_self, hx _ List.mem_cons_self⟩

theorem Insert.width {w v : Path} {z d : ℤ} {s : Kind} {f g : Bool} {r : ℕ}
    (h : Insert r w z s d f g v) : columns w ⊆ columns v := by
  obtain ⟨y,a,b,_,rfl,rfl⟩ := h
  intro t ht
  obtain ⟨p,hp,rfl⟩ := mem_columns.mp ht
  rw [before, mem_plug] at hp
  apply mem_columns.mpr
  by_cases hm : p ∈ middle s (base z d g) y d
  · refine ⟨right s (base z d g) y d, by simp [after,mem_plug], ?_⟩
    cases s <;> simp [middle,right] at hm ⊢
    rw [hm]
  · exact ⟨p, by rw [after,mem_plug]; tauto, rfl⟩

theorem Insert.change {w v : Path} {z d : ℤ} {s : Kind} {f g : Bool} {r : ℕ}
    (h : Insert r w z s d f g v) :
    base z d g ∈ long r v ∧ (long r v).card ≤ (long r w).card + 2 := by
  obtain ⟨y,a,b,_,rfl,rfl⟩ := h
  let x := base z d g
  let P := left s x y d
  let Q := right s x y d
  let u := before s x y d a b f
  let v := after s x y d a b f r
  have he : long r v ⊆ long r u ∪ {x,x+d} := by
    intro t ht
    by_cases hu : t ∈ long r u
    · exact Finset.mem_union_left _ hu
    apply Finset.mem_union_right
    rw [mem_long] at hu ht
    unfold u before at hu
    unfold v after at ht
    rw [plug_eq] at hu ht
    have hn : orient f (body s x y d r) ≠ [] := by
      cases f <;> simp [orient,body_ne_nil]
    obtain ⟨p,hp,rfl⟩ := Tall.touches hn ht hu
    rcases body_mem (mem_orient.mp hp) with hp|hp
    · exact Finset.mem_insert.mpr (Or.inl hp.1)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hp.1))
  exact ⟨mem_long.mpr ((tall_orient f (body_tall _ _ _ _ _)).lift (segment_in_plug _ _ _ _ _ _)),
    (Finset.card_le_card he).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_le_two _))⟩

end MarbleWalk.Detour
