import GPJoins

/-! The walk-based definition agrees with shortest directed paths without repeated vertices. -/

namespace GPInterval
open Finset
variable {V : Type*} {D : Arcs V} {x y z : V} {m n : ℕ}

/-- Distinct vertices at indices 0 through n, with n forward arcs. -/
def DirectedPath (D : Arcs V) (n : ℕ) (x z : V) (f : ℕ → V) : Prop :=
  f 0 = x ∧ f n = z ∧ (∀ i < n, D (f i) (f (i+1))) ∧
    ∀ i j, i < j → j ≤ n → f i ≠ f j

private theorem walk_add (l : Walk D m x y) (r : Walk D n y z) : Walk D (m+n) x z := by
  induction m generalizing x with
  | zero =>
    rw [Nat.zero_add, show x = y from l]
    exact r
  | succ m ih =>
    obtain ⟨v, arc, tail⟩ := l
    rw [Nat.succ_add]
    exact ⟨v, arc, ih tail⟩

private theorem subwalk {f : ℕ → V} (edges : ∀ i < n, D (f i) (f (i+1)))
    (i k : ℕ) (h : i+k ≤ n) : Walk D k (f i) (f (i+k)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    refine ⟨f (i+1), edges i (by omega), ?_⟩
    rw [show i + k.succ = i+1+k by omega]
    exact ih (i+1) (by omega)

private theorem sequence_of_split (l : Walk D m x y) (r : Walk D n y z) :
    ∃ f : ℕ → V, f 0 = x ∧ f m = y ∧ f (m+n) = z ∧ ∀ i < m+n, D (f i) (f (i+1)) := by
  have single {a b : V} {k : ℕ} (w : Walk D k a b) :
      ∃ f : ℕ → V, f 0 = a ∧ f k = b ∧ ∀ i < k, D (f i) (f (i+1)) := by
    induction k generalizing a with
    | zero => exact ⟨fun _ => a, rfl, w, by simp⟩
    | succ k ih =>
      obtain ⟨v, edge, tail⟩ := w
      obtain ⟨f, h, e, path⟩ := ih tail
      refine ⟨fun | 0 => a | j+1 => f j, rfl, e, ?_⟩
      intro i hi
      cases i with
      | zero => exact show D a (f 0) from h.symm ▸ edge
      | succ j => exact path j (by omega)
  induction m generalizing x with
  | zero =>
    obtain ⟨f, a, b, step⟩ := single r
    rw [Nat.zero_add, show x = y from l]
    exact ⟨f,a,a,b,step⟩
  | succ m ih =>
    obtain ⟨v, arc, tail⟩ := l
    obtain ⟨f, a, b, c, edges⟩ := ih tail
    rw [Nat.succ_add]
    refine ⟨fun | 0 => x | j+1 => f j, rfl, b, c, ?_⟩
    intro i hi
    cases i with
    | zero => exact show D x (f 0) from a.symm ▸ arc
    | succ j => exact edges j (by omega)

private theorem geodesic_simple {f : ℕ → V} (h₀ : f 0 = x) (hn : f n = z)
    (edges : ∀ i < n, D (f i) (f (i+1))) (short : ∀ k < n, ¬ Walk D k x z) :
    DirectedPath D n x z f := by
  refine ⟨h₀, hn, edges, ?_⟩
  intro i j hij hj e
  have a := subwalk edges 0 i (by omega)
  have b := subwalk edges j (n-j) (by omega)
  rw [Nat.zero_add, h₀, e] at a
  rw [Nat.add_sub_of_le hj, hn] at b
  exact short _ (by omega : i+(n-j)<n) (walk_add a b)

private theorem shorten (w : Walk D n x z) : ∃ k ≤ n, ∃ f, DirectedPath D k x z f := by
  classical
  have ex : ∃ j, Walk D j x z := ⟨n,w⟩
  have w' := Nat.find_spec ex
  obtain ⟨f, h, _, e, step⟩ := sequence_of_split w' (show Walk D 0 z z from rfl)
  exact ⟨_, Nat.find_min' ex w, f, geodesic_simple h e step (fun _ h => Nat.find_min ex h)⟩

/-- The forbidden event is exactly a shortest directed path through the third vertex. -/
theorem on_shortest (xy : x ≠ y) (yz : y ≠ z) :
    Between D x y z ↔
      ∃ (n : ℕ) (f : ℕ → V), DirectedPath D n x z f ∧
        (∃ i, 0 < i ∧ i < n ∧ f i = y) ∧
        ∀ k < n, ¬ ∃ g, DirectedPath D k x z g := by
  constructor
  · rintro ⟨i,j,l,r,short⟩
    obtain ⟨f, h, mid, e, step⟩ := sequence_of_split l r
    have hi : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact xy l)
    have hj : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact yz r)
    refine ⟨_,f,geodesic_simple h e step short, ⟨i,hi,by omega,mid⟩, ?_⟩
    rintro k hk ⟨g,a,b,edge,_⟩
    have := subwalk edge 0 k (by omega)
    rw [Nat.zero_add, a, b] at this
    exact short _ hk this
  · rintro ⟨n,f,⟨h,e,step,_⟩,⟨i,_,hin,mid⟩,short⟩
    have a := subwalk step 0 i (by omega)
    have b := subwalk step i (n-i) (by omega)
    rw [Nat.zero_add, h, mid] at a
    rw [Nat.add_sub_of_le hin.le, mid, e] at b
    refine ⟨i,n-i,a,b,?_⟩
    intro k hk walk
    obtain ⟨j, hj, path⟩ := shorten walk
    exact short j (by omega) path

/-- Exactly one directed edge on an adjacent pair and none on a nonedge. -/
theorem orientation_iff (U D : Arcs V) (sym : ∀ u v, U u v ↔ U v u) :
    Orients U D ↔ ∀ u v, (U u v ↔ D u v ∨ D v u) ∧ ¬(D u v ∧ D v u) := by
  constructor
  · intro h u v
    exact ⟨⟨(h u v).2.2, fun uv => uv.elim (h u v).1
      (fun e => (sym v u).mp ((h v u).1 e))⟩, fun pair => (h u v).2.1 pair.1 pair.2⟩
  intro h u v
  exact ⟨fun e => (h u v).1.mpr (.inl e), fun e e' => (h u v).2 ⟨e,e'⟩, (h u v).1.mp⟩

/-- The maximum on an induced subgraph uses only transitive orientations of that subgraph. -/
def restricted (U : Arcs V) (T : Finset V) : Arcs V :=
  fun u v => U u v ∧ u ∈ T ∧ v ∈ T

theorem transitive_extension [Fintype V] (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (T : Finset V) :
    (∃ D, Orients U D ∧ TransitiveOn D T) ↔
    ∃ D, Orients (restricted U T) D ∧ TransitiveOn D T := by
  classical
  constructor
  · rintro ⟨D, o, ht⟩
    refine ⟨restricted D T, ?_, ?_⟩
    · intro u v
      refine ⟨fun h => ⟨(o u v).1 h.1,h.2⟩, fun h k => (o u v).2.1 h.1 k.1, ?_⟩
      rintro ⟨h,hu,hv⟩
      exact ((o u v).2.2 h).imp (fun h => ⟨h,hu,hv⟩) (fun h => ⟨h,hv,hu⟩)
    exact fun u hu v hv w hw h k => ⟨ht u hu v hv w hw h.1 k.1,hu,hw⟩
  rintro ⟨D,o,ht⟩
  obtain ⟨E,oe⟩ := simple_orientation U sym loopless
  let F : Arcs V := fun u v => if u ∈ T ∧ v ∈ T then D u v else E u v
  refine ⟨F,?_,?_⟩
  · intro u v
    by_cases h : u ∈ T ∧ v ∈ T
    · have h' := And.intro h.2 h.1
      simp only [F,ite_eq_left h,ite_eq_left h']
      exact ⟨fun d => ((o u v).1 d).1, (o u v).2.1, fun e => (o u v).2.2 ⟨e,h⟩⟩
    have h' : ¬ (v ∈ T ∧ u ∈ T) := fun h' => h (And.intro h'.2 h'.1)
    simp only [F, ite_eq_right h, ite_eq_right h']
    exact oe u v
  · intro u hu v hv w hw
    simpa [F,hu,hv,hw] using ht u hu v hv w hw

end GPInterval
