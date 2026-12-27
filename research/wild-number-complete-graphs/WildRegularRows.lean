import WildRegularDefs
import WildTeamsAnchor

/-!
# Reading the two teams as rows and columns

For a crossing colour at a column in row f, take the mate of row e in
that same colour. For the internal colour of two distinct rows, restrict
its matching to the columns.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C) {O : Finset V}

/-- A balanced cut without mixed colours supplies the relative column
permutations and the fixed-point-free internal matchings. -/
theorem regular_rows (nv : Fintype.card V = 16) (_nc : Fintype.card C = 15)
    (size : O.card = 8) (reg : (F.mixedTeam O).card = 0) :
    ∃ L : LatinPairs ↥O ↥(Oᶜ), ∀ e f, e ≠ f → ∀ x,
      F.colour e.val (L.P e f x).val = F.colour f.val x.val ∧
      (L.M e f x).val = F.mate (F.colour e.val f.val) x.val := by
  have free (c : C) : c ∉ F.mixedTeam O := by rw [card_eq_zero.mp reg]; simp
  obtain ⟨across, inside, mixed⟩ := F.team_swap nv size
  have ne (e : ↥(Oᶜ)) (x : ↥O) : e.val ≠ x.val :=
    fun h => mem_compl.mp e.property (h.symm ▸ x.property)
  have hit (e f : ↥(Oᶜ)) (x : ↥O) : F.mate (F.colour f.val x.val) e.val ∈ O := by
    have h := across_colour (F := F) size x.property (mem_compl.mp f.property) (free _)
    rw [F.symm x.val f.val, ← across] at h
    exact not_not.mp fun miss => across_mate h e.property (mem_compl.mpr miss)
  let p (e f : ↥(Oᶜ)) (x : ↥O) : ↥O :=
    ⟨F.mate (F.colour f.val x.val) e.val, hit e f x⟩
  have read (e f : ↥(Oᶜ)) (x : ↥O) :
      F.colour e.val (p e f x).val = F.colour f.val x.val := F.mate_colour _ _
  have self (e : ↥(Oᶜ)) (x : ↥O) : p e e x = x :=
    Subtype.ext ((F.edge _ _ _ (ne e x)).mp rfl)
  have comp (e f g : ↥(Oᶜ)) (x : ↥O) : p e f (p f g x) = p e g x := by
    apply Subtype.ext
    exact congrArg (fun c => F.mate c e.val) (read f g x)
  let P (e f : ↥(Oᶜ)) : Equiv.Perm ↥O :=
    ⟨p e f, p f e, fun x => (comp f e f x).trans (self f x),
      fun x => (comp e f e x).trans (self e x)⟩
  have inner (e f : ↥(Oᶜ)) (h : e ≠ f) : F.colour e.val f.val ∈ F.insideTeam O := by
    rw [← inside]
    apply inside_colour e.property f.property (fun t => h (Subtype.ext t))
    rw [mixed]
    exact free _
  let M (e f : ↥(Oᶜ)) (x : ↥O) : ↥O := if h : e = f then x else
    ⟨F.mate (F.colour e.val f.val) x.val, inside_mate size (inner e f h) x.property⟩
  have mate (e f : ↥(Oᶜ)) (h : e ≠ f) (x : ↥O) :
      (M e f x).val = F.mate (F.colour e.val f.val) x.val := by simp [M, h]
  refine ⟨⟨P, M, self, comp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e x f g eq
    change p e f x = p e g x at eq
    have same : F.colour f.val x.val = F.colour g.val x.val := by
      rw [← read e f, ← read e g, eq]
    rw [F.symm f.val, F.symm g.val] at same
    exact Subtype.ext (F.colour_inj (ne f x).symm (ne g x).symm same)
  · intro e f h x
    apply Subtype.ext
    rw [mate e f h, mate e f h, F.invol]
  · intro e f h x eq
    have bad := congrArg Subtype.val eq
    rw [mate e f h] at bad
    exact F.ne _ _ bad
  · intro e f h x
    apply Subtype.ext
    rw [mate e f h, mate f e h.symm, F.symm e.val f.val]
  · intro e f g fe ge fg x eq
    have bad := congrArg Subtype.val eq
    rw [mate e f fe.symm, mate e g ge.symm] at bad
    exact fg (Subtype.ext (F.colour_inj (fun t => fe.symm (Subtype.ext t))
      (fun t => ge.symm (Subtype.ext t)) (F.colour_mate_inj _ bad)))
  · exact fun e f h x => ⟨read e f x, mate e f h x⟩

end WildFour.Factorization
