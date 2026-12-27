import GPPairUpper

/-!
# Reversing an arc into a selected vertex

A shortest path using the new arc has an old shortest prefix up to its
tail. It is enough to exclude selected internal vertices on the suffix.
The suffix may be checked inside an induced subgraph whose only exit
would revisit that tail.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {D E : Arcs V} {S W : Finset V} {x y a b c : V} {n : ℕ}

/-- Split at the first arc unavailable in the second orientation. -/
private theorem first_change (change : ∀ u v, D u v → E u v ∨ u = x ∧ v = y)
    (p : Walk D n a b) :
    Walk E n a b ∨ ∃ i j, n = i + 1 + j ∧ Walk D i a x ∧ Walk E i a x ∧
      D x y ∧ Walk D j y b := by
  induction n generalizing a with
  | zero => exact .inl p
  | succ n ih =>
    obtain ⟨v, arc, tail⟩ := p
    rcases change a v arc with h | ⟨rfl, rfl⟩
    · rcases ih tail with w | ⟨i, j, eq, p, q, keep, r⟩
      · exact .inl ⟨v, h, w⟩
      exact .inr ⟨i+1, j, by omega, ⟨v, arc, p⟩, ⟨v, h, q⟩, keep, r⟩
    exact .inr ⟨0, n, by omega, rfl, rfl, arc, tail⟩

private theorem deleted_arc (D : Arcs V) (y x a b : V) (e : D a b) :
    Flip.reverse D y x a b ∨ a = y ∧ b = x := by
  by_cases h : a = y ∧ b = x
  · exact .inr h
  exact .inl (.inl ⟨e, not_and_or.mp h⟩)

/-- Old geodesics between other selected vertices cannot use x. -/
private theorem old_route (g : General D S) (hx : x ∈ S) (ha : a ∈ S) (hc : c ∈ S)
    (ax : a ≠ x) (cx : c ≠ x) (ac : a ≠ c) (p : Walk D n a c) (y : V) :
    ∃ k ≤ n, Walk (Flip.reverse D y x) k a c := by
  classical
  have ex : ∃ k, Walk D k a c := ⟨n, p⟩
  rcases first_change (deleted_arc D y x) (Nat.find_spec ex) with w | ⟨i,j,len,q,_,arc,r⟩
  · exact ⟨_, Nat.find_min' ex p, w⟩
  exact (g a ha x hx c hc ax cx.symm ac ⟨i+1,j,
    Two.append q (show Walk D 1 y x from ⟨x, arc, rfl⟩), r,
    fun _ h => Nat.find_min ex (by omega)⟩).elim

/-- The only obstruction to retaining the other selected vertices is a
shortest suffix beginning with the new arc and meeting two of them. -/
theorem selected_reversal [DecidableEq V] (g : General D S) (hx : x ∈ S) (y : V)
    (clean : ∀ b ∈ S.erase x, ∀ c ∈ S.erase x, b ≠ c → ∀ i j,
      Walk (Flip.reverse D y x) i y b → Walk (Flip.reverse D y x) j b c →
      (∀ k < 1+i+j, ¬ Walk (Flip.reverse D y x) k x c) → False) :
    General (Flip.reverse D y x) (S.erase x) := by
  rintro a ha b hb c hc ab bc ac ⟨m,n,p,q,short⟩
  have ⟨ax, ha'⟩ := mem_erase.mp ha
  have ⟨bx, hb'⟩ := mem_erase.mp hb
  have ⟨cx, hc'⟩ := mem_erase.mp hc
  have new (u v : V) (e : Flip.reverse D y x u v) : D u v ∨ u = x ∧ v = y :=
    e.imp And.left id
  rcases first_change new p with left | ⟨i,j,len,pre,_,_,tail⟩
  · rcases first_change new q with right | ⟨i,j,len,_,mid,_,tail⟩
    · refine g a ha' b hb' c hc' ab bc ac ⟨m,n,left,right,?_⟩
      intro k hk w
      obtain ⟨l,le,r⟩ := old_route g hx ha' hc' ax cx ac w y
      exact short _ (by omega) r
    -- The new arc follows b. Even an old shortcut ending with the deleted
    -- arc would reach y earlier than the new geodesic.
    refine g a ha' b hb' x hx ab bx ax ⟨m,i,left,mid,?_⟩
    intro k hk w
    rcases first_change (deleted_arc D y x) w with r | ⟨l,_,_,_,r,_,_⟩
    · exact short _ (by omega) (Two.append r (show Walk (Flip.reverse D y x) (j+1) x c
        from ⟨y, .inr ⟨rfl,rfl⟩, tail⟩))
    exact short _ (by omega) (Two.append r tail)
  exact clean b hb c hc bc j n tail q (fun _ h r => short _ (by omega) (Two.append pre r))

private theorem stay (mem : a ∈ W) (out : x ∉ W)
    (exit : ∀ v ∈ W, ∀ z, D v z → z = x ∨ z ∈ W)
    (p : Walk (Flip.reverse D y x) n a b) (no : ∀ k ≤ n, ¬ Walk (Flip.reverse D y x) k x b) :
    b ∈ W ∧ Walk (restricted D W) n a b := by
  induction n generalizing a with
  | zero => exact ⟨(show a = b from p) ▸ mem, p⟩
  | succ n ih =>
    obtain ⟨v, arc, tail⟩ := p
    have e := (arc.resolve_right (fun h => out (h.1 ▸ mem))).1
    have hv := (exit a mem v e).resolve_left (fun h => no n (by omega) (h ▸ tail))
    obtain ⟨hb, t⟩ := ih hv tail (fun k h => no k (by omega))
    exact ⟨hb, v, ⟨e,mem,hv⟩, t⟩

/-- Check only the paths from y inside W. The change is the reversal
of y → x, where x is selected and y is not. -/
theorem geo_reversal [DecidableEq V] (gen : General D S) (hx : x ∈ S) (hy : y ∉ S)
    (mem : y ∈ W) (out : x ∉ W) (exit : ∀ v ∈ W, ∀ z, D v z → z = x ∨ z ∈ W)
    (clean : ∀ b ∈ S ∩ W, ∀ c ∈ W, y ≠ b → b ≠ c → y ≠ c → ¬ Between (restricted D W) y b c) :
    General (Flip.reverse D y x) (S.erase x) := by
  apply selected_reversal gen hx y
  intro b hb c hc bc i j p q short
  obtain ⟨bw, l⟩ := stay mem out exit p (fun _ h w => short _ (by omega) (Two.append w q))
  obtain ⟨cw, r⟩ := stay bw out exit q (fun _ h => short _ (by omega))
  have yb : y ≠ b := fun h => hy (h.symm ▸ (mem_erase.mp hb).2)
  have yc : y ≠ c := fun h => hy (h.symm ▸ (mem_erase.mp hc).2)
  refine clean b (mem_inter.mpr ⟨(mem_erase.mp hb).2, bw⟩) c cw yb bc yc ⟨i,j,l,r,?_⟩
  intro k hk w
  have incl (a b : V) (e : restricted D W a b) : Flip.reverse D y x a b :=
    .inl ⟨e.1, .inr fun h => out (h ▸ e.2.2)⟩
  exact short (k+1) (by omega) ⟨y, .inr ⟨rfl,rfl⟩, lift_walk incl w⟩

end GPInterval.Rank.Pair
