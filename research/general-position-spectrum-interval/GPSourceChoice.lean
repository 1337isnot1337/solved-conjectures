import GPGeoPotential

/-!
# Choosing an incoming arc to reverse

Maximize the outgoing arcs from the prescribed vertex e into H. Among
maximizers minimize the number of vertices that reach e. Once v → e is
chosen, reaching v implies reaching e, so this count controls both endpoints.
Apply the shortest-path potential after reversing the arc.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {D E : Arcs V} {e w x : V}

/-- A walk to a vertex other than the new sink avoids the sink throughout. -/
private theorem before_sink {n : ℕ} (out : Outside D E w) (sink : ∀ a, ¬ E w a)
    (ew : e ≠ w) (path : Walk E n x e) : x ≠ w ∧ Walk D n x e := by
  induction n generalizing x with
  | zero => exact ⟨fun eq => ew ((show x = e from path).symm.trans eq),path⟩
  | succ n ih =>
    obtain ⟨y,xy,tail⟩ := path
    obtain ⟨yw,walk⟩ := ih tail
    have xw : x ≠ w := fun eq => sink y (eq ▸ xy)
    exact ⟨xw,y,(out x y xw yw).mpr xy,walk⟩

variable [Fintype V] {U : Arcs V}

/-- Either e is already a source in H for some admissible orientation,
or an incoming arc cannot be reversed within the family. In the latter
case every other vertex that can be made a sink avoids both endpoints
before the reversal and is internal to no geodesic from e after it. -/
theorem source_choice (H : Finset V) (e : V) (P : Arcs V → Prop) (has : ∃ D, P D)
    (orient : ∀ D, P D → Orients U D) :
    (∃ D, P D ∧ ∀ x ∈ H, U e x → D e x) ∨
    ∃ v ∈ H, ∃ D, P D ∧ D v e ∧ ¬ P (Flip.reverse D v e) ∧
      ∀ w, w ≠ e → ∀ E, P E → Outside D E w → (∀ a, ¬ E w a) →
        (∀ n, ¬ Walk D n w e ∧ ¬ Walk D n w v) ∧
        ∀ y, w ≠ y → e ≠ y → ¬ Between (Flip.reverse D v e) e w y := by
  classical
  let sends (D : Arcs V) := H.filter (D e)
  let pred (D : Arcs V) := univ.filter fun x => ∃ n, Walk D n x e
  obtain ⟨A,pa⟩ := has
  obtain ⟨F,pf,maximal⟩ := exists_max_image (univ.filter P) (fun D => (sends D).card)
    ⟨A,mem_filter.mpr ⟨mem_univ _,pa⟩⟩
  let Max (D : Arcs V) := P D ∧ (sends D).card = (sends F).card
  have freeze (D E : Arcs V) (pd : Max D) (pe : P E) (keep : ∀ a, D e a → E e a) :
      sends D = sends E := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨ah,ea⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ah,keep a ea⟩
    rw [pd.2]
    exact maximal E (mem_filter.mpr ⟨mem_univ _,pe⟩)
  have mf : Max F := ⟨(mem_filter.mp pf).2,rfl⟩
  obtain ⟨G,mg,minimal⟩ := exists_min_image (univ.filter Max) (fun D => (pred D).card)
    ⟨F,mem_filter.mpr ⟨mem_univ _,mf⟩⟩
  have good : Max G := (mem_filter.mp mg).2
  by_cases src : ∀ x ∈ H, U e x → G e x
  · exact Or.inl ⟨G,good.1,src⟩
  push Not at src
  obtain ⟨v,vh,adj,no⟩ := src
  let family (D : Arcs V) := Max D ∧ (pred D).card = (pred G).card ∧ D v e
  let after (R : Arcs V) := ∃ D, family D ∧ R = Flip.reverse D v e
  have start : family G := ⟨good,rfl,((orient G good.1 e v).2.2 adj).resolve_left no⟩
  obtain ⟨R,⟨D,⟨md,least,ve⟩,rfl⟩,best⟩ :=
    geo_potential univ e after ⟨_,G,start,rfl⟩
  have o := orient D md.1
  have ev : e ≠ v := by
    rintro rfl
    exact (o _ _).2.1 ve ve
  refine Or.inr ⟨v,vh,D,md.1,ve,?_,?_⟩
  · intro flip
    have eq := freeze D _ md flip fun a h => Or.inl ⟨h,Or.inl ev⟩
    have hv : v ∈ sends (Flip.reverse D v e) := mem_filter.mpr ⟨vh,Or.inr ⟨rfl,rfl⟩⟩
    exact (o v e).2.1 ve (mem_filter.mp (eq.symm ▸ hv : v ∈ sends D)).2
  intro w we E pe out sink
  have keep (a) (ea : D e a) : E e a := by
    by_cases aw : a = w
    · subst a
      exact ((orient E pe e w).2.2 ((o e w).1 ea)).resolve_right (sink e)
    exact (out e a we.symm aw).mp ea
  have me : Max E := ⟨pe,by rw [← freeze D E md pe keep,md.2]⟩
  have same : pred E = pred D := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨n,path⟩ := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_univ _,n,(before_sink out sink we.symm path).2⟩
    rw [least]
    exact minimal E (mem_filter.mpr ⟨mem_univ _,me⟩)
  have avoid (n) : ¬ Walk D n w e := by
    intro path
    have hit : w ∈ pred D := mem_filter.mpr ⟨mem_univ _,n,path⟩
    rw [← same] at hit
    obtain ⟨k,walk⟩ := (mem_filter.mp hit).2
    exact (before_sink out sink we.symm walk).1 rfl
  have away (n) : ¬ Walk D n w v :=
    fun path => avoid _ (Two.append path (show Walk D 1 v e from ⟨e,ve,rfl⟩))
  have wv : w ≠ v := fun eq => away 0 eq
  have next : family E :=
    ⟨me,by rw [same,least],(out v e wv.symm we.symm).mp ve⟩
  have agree : Outside (Flip.reverse D v e) (Flip.reverse E v e) w := by
    intro a b aw bw
    simp only [Flip.reverse,out a b aw bw]
  have still (a) : ¬ Flip.reverse E v e w a :=
    fun h => h.elim (fun k => sink a k.1) (fun k => we k.1)
  have whole : restricted (Flip.reverse D v e) univ = Flip.reverse D v e := by
    funext a b
    simp [restricted]
  refine ⟨fun n => ⟨avoid n,away n⟩,?_⟩
  intro y wy ey
  rw [← whole]
  exact best w (mem_univ _) _ ⟨E,next,rfl⟩ agree still y (mem_univ _) we.symm wy ey

end GPInterval.Rank.Pair
