import GPModuleDefs
import GPInducedSide
import GPComponentSource

/-! # Paths and a prescribed sink on an induced subgraph -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D : Arcs V} {A : Finset V} {z : V}

/-- Extend the order on the subtype by assigning arbitrary ranks off its support. -/
theorem module_subtype_path {H : Finset V} {r : ↥H → ℕ}
    (path : PathOrder (fun x y : ↥H => U x y) univ r) :
    ∃ s, PathOrder U H s ∧ ∀ x : ↥H, s x = r x := by
  classical
  let s := fun x => if h : x ∈ H then r ⟨x,h⟩ else 0
  have eq (x : ↥H) : s x = r x := by simp [s, x.2]
  have size : (univ : Finset ↥H).card = H.card := card_univ.trans (Fintype.card_coe H)
  refine ⟨s,?_,eq⟩
  constructor
  · intro x hx
    exact (eq ⟨x,hx⟩).trans_lt ((path.lt _ (mem_univ _)).trans_eq size)
  · intro i hi
    obtain ⟨x,_,rx⟩ := path.onto i (hi.trans_eq size.symm)
    exact ⟨x,x.2,(eq x).trans rx⟩
  · intro x hx y hy h
    exact congrArg Subtype.val (path.inj ⟨x,hx⟩ (mem_univ _) ⟨y,hy⟩ (mem_univ _)
      ((eq _).symm.trans (h.trans (eq ⟨y,hy⟩))))
  intro x hx y hy h
  exact path.next ⟨x,hx⟩ (mem_univ _) ⟨y,hy⟩ (mem_univ _)
    ((congrArg (· + 1) (eq _)).symm.trans (h.trans (eq ⟨y,hy⟩)))

private theorem sink_walk {y : V} (hz : z ∉ A) (hy : y ∈ A) (n : ℕ) (x : V) :
    Walk (sideWithSink U D A z) n x y ↔ Walk (restricted D A) n x y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨u, xu, uy⟩
      have rest := (ih u).mp uy
      refine ⟨u,xu.resolve_right ?_,rest⟩
      rintro ⟨_,rfl,_⟩
      cases n with
      | zero => exact hz ((show u = y from rest).symm ▸ hy)
      | succ n => exact hz rest.choose_spec.1.2.1
    rintro ⟨u,xu,uy⟩
    exact ⟨u,.inl xu,(ih u).mpr uy⟩

theorem module_sink_general {S : Finset V} (hz : z ∉ A) (sub : S ⊆ A) :
    General (sideWithSink U D A z) S ↔ General (restricted D A) S := by
  have same (x y w : V) (hy : y ∈ S) (hw : w ∈ S) :
      Between (sideWithSink U D A z) x y w ↔ Between (restricted D A) x y w := by
    simp only [Between,sink_walk hz (sub hy),sink_walk hz (sub hw)]
  constructor
  · intro gen x hx y hy w hw xy yw xw bet
    exact gen x hx y hy w hw xy yw xw ((same x y w hy hw).mpr bet)
  intro gen x hx y hy w hw xy yw xw bet
  exact gen x hx y hy w hw xy yw xw ((same x y w hy hw).mp bet)

variable [DecidableEq V]

/-- On adjoining a sink, a maximum selection either avoids the sink or
uses a maximum number of compatible vertices together with the sink. -/
theorem module_sink_subtype (U D : Arcs V) {A : Finset V} {z : V} (hz : z ∉ A) :
    score (fun x y : ↥(insert z A) => sideWithSink U D A z x y) =
      max (scoreOn D A) (sinkScore U D A z + 1) := by
  rw [← scoreOn_subtype (D := sideWithSink U D A z) (A := insert z A) (fun _ _ => Iff.rfl)]
  have eq : restricted (sideWithSink U D A z) (insert z A) = sideWithSink U D A z := by
    funext x y
    apply propext
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    rcases h with h | ⟨hx,rfl,_⟩
    · exact ⟨mem_insert_of_mem h.2.1,mem_insert_of_mem h.2.2⟩
    exact ⟨mem_insert_of_mem hx,mem_insert_self ..⟩
  apply le_antisymm
  · obtain ⟨S,sub,g,size⟩ := scoreOn_max (sideWithSink U D A z) (insert z A)
    rw [eq] at g
    rw [← size]
    by_cases mem : z ∈ S
    · have sub' : S.erase z ⊆ A := fun x hx =>
        (mem_insert.mp (sub (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
      have h := sinkScore_bound U D A z _ sub' (by rwa [insert_erase mem])
      rw [← card_erase_add_one mem]
      exact le_max_of_le_right (Nat.add_le_add_right h 1)
    have sub' : S ⊆ A := fun x hx =>
      (mem_insert.mp (sub hx)).resolve_left (fun e => mem (e ▸ hx))
    exact le_max_of_le_left (scoreOn_bound D A S sub' ((module_sink_general hz sub').mp g))
  apply max_le
  · obtain ⟨S,sub,g,size⟩ := scoreOn_max D A
    rw [← size]
    apply scoreOn_bound _ _ _ (sub.trans (subset_insert z _))
    rw [eq]
    exact (module_sink_general hz sub).mpr g
  obtain ⟨S,sub,g,size⟩ := sinkScore_max U D A z
  rw [← size, ← card_insert_of_notMem (show z ∉ S from fun h => hz (sub h))]
  apply scoreOn_bound _ _ _ (insert_subset_insert _ sub)
  rwa [eq]

end GPInterval.Rank.Pair.Top

/-! ## Projection of a maximum selection containing the sink -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U : Arcs V}

/-- Restriction to a subtype keeps all walk lengths in the induced graph. -/
private theorem image_walk {H : Finset V} {E : Arcs ↥H} {D : Arcs V}
    (agree : ∀ x y : ↥H, D x y ↔ E x y)
    (inside : ∀ x y, D x y → y ∈ H)
    (n : ℕ) (x y : ↥H) : Walk E n x y ↔ Walk D n x y := by
  induction n generalizing x with
  | zero => exact Subtype.ext_iff
  | succ n ih =>
    constructor
    · rintro ⟨v,xv,vy⟩
      exact ⟨v,(agree _ _).mpr xv,(ih _).mp vy⟩
    rintro ⟨v,xv,vy⟩
    have hv := inside _ _ xv
    exact ⟨⟨v,hv⟩,(agree x ⟨v,hv⟩).mp xv,(ih ⟨v,hv⟩).mpr vy⟩

variable [Fintype V] [DecidableEq V]

/-- A largest transitively orientable subset and the whole part can
both be given outward boundaries, since one contains the other. -/
theorem module_capacity (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    (B : Finset V) : ∃ E, Orients U E ∧ scoreOn E B = cap U B := by
  obtain ⟨D,o⟩ := simple_orientation U sym loopless
  obtain ⟨T,F,sub,f,tr,size⟩ := cap_attained U D o B
  obtain ⟨E,e,small,_⟩ := add_source sym f f T
  obtain ⟨G,og,big,_⟩ := add_source sym e e B
  have both : SourcePiece F G T := by
    intro x y hy
    rw [big _ _ (sub hy),small _ _ hy]
    exact ⟨And.right,fun h => ⟨sub h.1,h⟩⟩
  refine ⟨E,e,le_antisymm ?_ ?_⟩
  · obtain ⟨R,rb,gen,eq⟩ := big.realize
    exact eq.symm.trans_le (cap_upper U G og B R rb gen)
  obtain ⟨S,st,gen,eq⟩ := both.realize
  have lower := big.bound gen
  rwa [inter_eq_left.mpr (st.trans sub),eq,transitive_score tr,size] at lower

/-- Extend the orientation to the ambient graph, keeping the sink condition
on the chosen subtype. The remaining arcs can be oriented arbitrarily. -/
private theorem extend_sink (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    {A : Finset V} {z : V} {E : Arcs ↥(insert z A)}
    (o : Orients (fun x y : ↥(insert z A) => U x y) E)
    (sink : ∀ x, ¬ E ⟨z,mem_insert_self ..⟩ x) :
    ∃ D, Orients U D ∧ ∀ x y : ↥(insert z A), sideWithSink U D A z x y ↔ E x y := by
  obtain ⟨F,f⟩ := simple_orientation U sym loopless
  let H := insert z A
  let D : Arcs V := fun x y => if h : x ∈ H ∧ y ∈ H then E ⟨x,h.1⟩ ⟨y,h.2⟩ else F x y
  have agree (x y : ↥H) : D x y ↔ E x y := by
    simp only [D,dite_eq_left (And.intro x.2 y.2)]
    rfl
  have od : Orients U D := by
    intro x y
    by_cases h : x ∈ H ∧ y ∈ H
    · simp only [D,dite_eq_left h,dite_eq_left (And.intro h.2 h.1)]
      exact o ⟨x,h.1⟩ ⟨y,h.2⟩
    have h' : ¬ (y ∈ H ∧ x ∈ H) := fun a => h ⟨a.2,a.1⟩
    simp only [D,dite_eq_right h,dite_eq_right h']
    exact f x y
  have no (x : ↥H) : ¬ D z x := fun h => sink x ((agree ⟨z,mem_insert_self ..⟩ x).mp h)
  refine ⟨D,od,fun x y => Iff.trans ?_ (agree x y)⟩
  constructor
  · rintro (h|⟨_,eq,edge⟩)
    · exact h.1
    rw [eq]
    exact ((od _ _).2.2 edge).resolve_right (no x)
  intro d
  have xa : (x : V) ∈ A := (mem_insert.mp x.2).resolve_left (fun eq => no y (eq ▸ d))
  exact (mem_insert.mp y.2).elim (fun eq => .inr ⟨xa,eq,Eq.mp (congrArg (U x) eq) ((od _ _).1 d)⟩)
    (fun ya => .inl ⟨d,xa,ya⟩)

/-- A maximum set containing the sink certifies the exact number of compatible
vertices in A. The other selections in A are bounded by the projected score. -/
theorem module_project (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    {A : Finset V} {z : V} (hz : z ∉ A) {E : Arcs ↥(insert z A)}
    {S : Finset ↥(insert z A)} (o : Orients (fun x y : ↥(insert z A) => U x y) E)
    (sink : ∀ x, ¬ E ⟨z,mem_insert_self ..⟩ x)
    (g : General E S) (mem : (⟨z,mem_insert_self ..⟩ : ↥(insert z A)) ∈ S)
    (size : S.card = score E) :
    ∃ D, Orients U D ∧ scoreOn D A ≤ score E ∧ sinkScore U D A z + 1 = score E := by
  obtain ⟨D,od,agree⟩ := extend_sink sym loopless o sink
  let T := S.image Subtype.val
  have inT : z ∈ T := mem_image_of_mem _ mem
  have gp : General (sideWithSink U D A z) T := by
    have inside (x y) (xy : sideWithSink U D A z x y) : y ∈ insert z A :=
      xy.elim (fun h => mem_insert_of_mem h.2.2) (fun h => mem_insert.mpr (.inl h.2.1))
    intro x hx y hy v hv
    obtain ⟨x,px,rfl⟩ := mem_image.mp hx
    obtain ⟨y,py,rfl⟩ := mem_image.mp hy
    obtain ⟨v,pv,rfl⟩ := mem_image.mp hv
    simpa only [ne_eq,Subtype.ext_iff,Between,image_walk agree inside] using g x px y py v pv
  have sub : T.erase z ⊆ A := by
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp mem
    exact (mem_insert.mp v.2).resolve_left ne
  have high := sinkScore_bound U D A z _ sub (by rwa [insert_erase inT])
  have bound := module_sink_subtype U D hz
  have eq : (fun x y : ↥(insert z A) => sideWithSink U D A z x y) = E := by
    funext x y
    exact propext (agree x y)
  rw [eq] at bound
  have card : T.card = score E := (card_image_of_injective _ Subtype.val_injective).trans size
  have := card_erase_add_one inT
  exact ⟨D,od,by omega,by omega⟩

end GPInterval.Rank.Pair.Top
