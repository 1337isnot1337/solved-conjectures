import GPHamilton

/-!
# One path extension at a noncomplete component

Suppose adjoining the first path vertex e to the complement J
raises capacity by one. The pivot argument forces e's neighbours
in J to be a union of complete components if this score is missing.
An induced three-vertex path in J must then be separated from every
such path in the component containing e.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U : Arcs V} {J K B H : Finset V} {r : V → ℕ} {e : V}

/-- Membership in a union of components is constant on the closed
neighbourhood of an induced path, as measured within H. -/
private theorem touch_side {C : Set V} {a b c u : V}
    (same : ∀ x ∈ H, ∀ y ∈ H, U x y → (x ∈ C ↔ y ∈ C))
    (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (ab : U a b) (bc : U b c)
    (hu : u ∈ H) (near : u = a ∨ u = b ∨ u = c ∨ U u a ∨ U u b ∨ U u c) :
    u ∈ C ↔ b ∈ C := by
  have left := same a ha b hb ab
  have right := (same b hb c hc bc).symm
  rcases near with rfl | rfl | rfl | ua | ub | uc
  · exact left
  · exact Iff.rfl
  · exact right
  · exact (same u hu a ha ua).trans left
  · exact same u hu b hb ub
  · exact (same u hu c hc uc).trans right

variable [Fintype V] [DecidableEq V]

/-- If the remaining set J contains an induced three-vertex path and
adding the first path vertex e raises capacity, its new capacity is a
score whenever e belongs to a noncomplete component of the larger set.
K witnesses this condition by any connected subset through e containing
an induced three-vertex path. -/
theorem touch_step (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U B r) (cover : B = univ \ J) (he : e ∈ B) (first : r e = 0)
    (step : cap U J + 1 = cap U (insert e J)) (rest : ContainsP3 U J)
    (sub : K ⊆ insert e J) (mem : e ∈ K) (conn : ¬ DisconnectedOn U K)
    (seed : ContainsP3 U K) :
    ∃ D, Orients U D ∧ score D = cap U (insert e J) := by
  classical
  by_contra no
  have ctx : Pair.Top.Exterior U (cap U (insert e J)) J B :=
    ⟨sym, loopless, fun D o eq => no ⟨D,o,eq⟩, step, cover, ⟨r,ord⟩, ⟨e,he⟩, rest⟩
  let N := J.filter (U e)
  obtain ⟨cl, closed⟩ := Pair.Top.pivot_components (N := N)
    ctx ord he first rfl (fun _ => mem_filter)
  let C : Set V := ↑(insert e N)
  have inside {x : V} (hx : x ∈ J) : x ∈ C ↔ x ∈ N := by
    have ne : x ≠ e := fun eq => (ctx.mem_compl e).mp he (eq ▸ hx)
    simp [C,ne]
  have keep (x) (hx : x ∈ insert e J) (y) (hy : y ∈ insert e J) (xy : U x y)
      (xc : x ∈ C) : y ∈ C := by
    rcases mem_insert.mp hy with rfl | yj
    · exact mem_insert_self _ _
    apply (inside yj).mpr
    rcases mem_insert.mp hx with rfl | xj
    · exact mem_filter.mpr ⟨yj,xy⟩
    exact by_contra fun out => closed y yj out ⟨x,(inside xj).mp xc,(sym x y).mp xy⟩
  have same (x) (hx : x ∈ insert e J) (y) (hy : y ∈ insert e J) (xy : U x y) :
      x ∈ C ↔ y ∈ C := ⟨keep x hx y hy xy, keep y hy x hx ((sym _ _).mp xy)⟩
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,ac,miss⟩ := seed
  have bin : b ∈ C := by
    by_contra out
    exact conn ⟨C,e,mem,b,hb,mem_insert_self _ _,out,
      fun x hx y hy => same x (sub hx) y (sub hy)⟩
  obtain ⟨d,hd,f,hf,g,hg,df,fg,dg,gap⟩ := rest
  have inc : J ⊆ insert e J := subset_insert _ _
  have fout : f ∉ C := by
    intro fc
    exact cl ⟨d, (inside hd).mp ((same d (inc hd) f (inc hf) df).mpr fc), f,
      (inside hf).mp fc, g, (inside hg).mp ((same f (inc hf) g (inc hg) fg).mp fc),
      df,fg,dg,gap⟩
  have path : HasPath U (univ \ insert e J) := by
    rw [← ctx.tail e]
    exact ⟨_,Pair.Top.drop_start ord he first⟩
  refine no (separated_score U sym loopless _ path (sub ha) (sub hb) (sub hc)
    ab bc ac miss (inc hd) (inc hf) (inc hg) df fg dg gap ?_ rfl)
  intro u hu near far
  have uc := (touch_side same (sub ha) (sub hb) (sub hc) ab bc hu near).mpr bin
  exact fout ((touch_side same (inc hd) (inc hf) (inc hg) df fg hu far).mp uc)

end GPInterval.Rank
