import GPDegreeDefs

/-!
# Reordering a clique at the start of a spanning path

Move the vertex just beyond the clique to rank zero. The final vertex
of the reordered clique must see the next vertex of the original path.
The suffix starting there stays fixed, including the degree-two steps.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] {U : Arcs V} {r : V → ℕ} {p x q a y h : V} {t : ℕ}

/-- Exchange v with the point of current rank k. Every other point
keeps its rank, and the suffix starting at y is fixed pointwise. -/
private theorem place [DecidableEq V] (ord : PathOrder U univ r) (y : V)
    (f : Equiv.Perm V) (fix : ∀ w, r y ≤ r w → f w = w)
    (v : V) (hv : r v < r y) (k : ℕ) (hk : k < r y) :
    ∃ g : Equiv.Perm V, (∀ w, r y ≤ r w → g w = w) ∧ r (g v) = k ∧
      ∀ w, w ≠ v → r (f w) ≠ k → r (g w) = r (f w) := by
  obtain ⟨z, _, hz⟩ := ord.onto k (hk.trans (ord.lt y (mem_univ _)))
  let u := f.symm z
  have fu : r (f u) = k := by simp [u, hz]
  let g := (Equiv.swap v u).trans f
  have keep (w : V) (wv : w ≠ v) (diff : r (f w) ≠ k) : g w = f w := by
    have wu : w ≠ u := fun e => diff (e.symm ▸ fu)
    rw [show g w = f (Equiv.swap v u w) from rfl, Equiv.swap_apply_of_ne_of_ne wv wu]
  refine ⟨g, ?_, by simp only [g, Equiv.trans_apply, Equiv.swap_apply_left, fu],
    fun w wv diff => congrArg r (keep w wv diff)⟩
  intro w hw
  have wv : w ≠ v := fun e => hv.not_ge (e ▸ hw)
  rw [keep w wv (by rw [fix w hw]; omega), fix w hw]

/-- Prescribe both ends of the new prefix. -/
private theorem place_ends [DecidableEq V] (ord : PathOrder U univ r)
    (ay : r a + 1 = r y) (hh : r h < r a) :
    ∃ f : Equiv.Perm V, (∀ w, r y ≤ r w → f w = w) ∧ r (f a) = 0 ∧ r (f h) = r a := by
  obtain ⟨f, fix, fa, _⟩ := place ord y (Equiv.refl V) (fun _ _ => rfl) a (by omega) 0 (by omega)
  obtain ⟨g, rest, gh, keep⟩ := place ord y f fix h (by omega) (r a) (by omega)
  have ah : a ≠ h := fun e => hh.ne (congrArg r e.symm)
  exact ⟨g, rest, (keep a ah (by omega)).trans fa, gh⟩

/-- The clique supplies every internal step after the first one. The
edge from h to y rejoins the original path at the fixed suffix. -/
private theorem rotated_path (ord : PathOrder U univ r)
    (ay : r a + 1 = r y) (cl : Clique U (front r (r a)))
    (hy : U h y) (f : Equiv.Perm V)
    (fix : ∀ w, r y ≤ r w → f w = w) (fa : r (f a) = 0) (fh : r (f h) = r a)
    (start : ∀ v, r (f v) = 1 → r v < r a → U a v) :
    PathOrder U univ (fun w => r (f w)) := by
  have inj : Function.Injective r := fun u v => ord.inj u (mem_univ _) v (mem_univ _)
  refine ⟨fun u _ => ord.lt _ (mem_univ _), ?_,
    fun _ _ _ _ e => f.injective (inj e), ?_⟩
  · intro j hj
    obtain ⟨z, _, eq⟩ := ord.onto j hj
    exact ⟨f.symm z, mem_univ _, by rw [f.apply_symm_apply, eq]⟩
  intro u _ v _ step
  have late (w : V) (hw : r y ≤ r (f w)) : f w = w := f.injective (fix _ hw)
  have early (w : V) (hw : r (f w) < r y) (pos : 0 < r (f w)) : r w < r a := by
    have lt : r w < r y := by
      by_contra! bad
      rw [fix w bad] at hw
      omega
    have diff : r w ≠ r a := by
      intro e
      rw [inj e, fa] at pos
      omega
    omega
  rcases lt_trichotomy (r (f v)) (r y) with lt | eq | gt
  · have hv := early v lt (by omega)
    rcases Nat.eq_zero_or_pos (r (f u)) with zero | pos
    · have ua := f.injective (inj (zero.trans fa.symm))
      rw [ua]
      exact start v (by omega) hv
    exact cl u (mem_front.mpr (early u (by omega) pos)) v (mem_front.mpr hv)
      (fun e => by rw [e] at step; omega)
  · have uh := f.injective (inj (show r (f u) = r (f h) by omega))
    have vy := f.injective ((inj eq).trans (fix y le_rfl).symm)
    rwa [uh, vy]
  rw [late u (by omega), late v gt.le] at step
  exact ord.next u (mem_univ _) v (mem_univ _) step

variable [DecidableEq V]

/-- Start with a, then a neighbour and a non-neighbour in the clique.
Reserve h for the last step back to the original suffix. -/
theorem permute_front (ord : PathOrder U univ r)
    (ay : r a + 1 = r y) (cl : Clique U (front r (r a)))
    (u z h : V) (hu : r u < r a) (hz : r z < r a) (hh : r h < r a)
    (near : U a u) (far : ¬ U a z) (hy : U h y) (uh : u ≠ h) (zh : z ≠ h) :
    ∃ f : Equiv.Perm V, PathOrder U univ (fun w => r (f w)) ∧
      (∀ w, r y ≤ r w → f w = w) ∧ r (f a) = 0 ∧ r (f u) = 1 ∧ r (f z) = 2 := by
  have inj : Function.Injective r := fun v w => ord.inj v (mem_univ _) w (mem_univ _)
  have uz : u ≠ z := fun e => far (e ▸ near)
  have big : 3 ≤ r a := by
    have := mt (@inj u z) uz
    have := mt (@inj u h) uh
    have := mt (@inj z h) zh
    omega
  obtain ⟨f, fixed, fa, fh⟩ := place_ends ord ay hh
  obtain ⟨g, keep, gu, step⟩ := place ord y f fixed u (by omega) 1 (by omega)
  have ga := (step a (fun e => hu.ne (congrArg r e.symm)) (by omega)).trans fa
  have gh := (step h uh.symm (by omega)).trans fh
  obtain ⟨k, rest, kz, next⟩ := place ord y g keep z (by omega) 2 (by omega)
  have ka := (next a (fun e => hz.ne (congrArg r e.symm)) (by omega)).trans ga
  have kh := (next h zh.symm (by omega)).trans gh
  have ku := (next u uz (by omega)).trans gu
  refine ⟨_, rotated_path ord ay cl hy k rest ka kh ?_, rest, ka, ku, kz⟩
  intro v hv _
  rwa [k.injective (inj (hv.trans ku.symm))]

/-- For a complete prefix any order with a first and h last works. -/
theorem permute_complete (ord : PathOrder U univ r)
    (ay : r a + 1 = r y) (cl : Clique U (front r (r a+1)))
    (h : V) (hh : r h < r a) (hy : U h y) :
    ∃ f : Equiv.Perm V, PathOrder U univ (fun w => r (f w)) ∧
      (∀ w, r y ≤ r w → f w = w) ∧ r (f a) = 0 := by
  obtain ⟨f, fixed, fa, fh⟩ := place_ends ord ay hh
  have incl : front r (r a) ⊆ front r (r a + 1) :=
    fun _ hv => mem_front.mpr (Nat.lt_succ_of_lt (mem_front.mp hv))
  have sub : Clique U (front r (r a)) := fun u hu v hv =>
    cl u (incl hu) v (incl hv)
  refine ⟨_, rotated_path ord ay sub hy f fixed fa fh ?_, fixed, fa⟩
  intro v _ hv
  exact cl a (mem_front.mpr (by omega)) v (incl (mem_front.mpr hv))
    (fun e => hv.ne (congrArg r e.symm))

omit [DecidableEq V] in
private theorem retain_middle (sym : ∀ u v, U u v ↔ U v u) (path : DegreePath U r p x q)
    (ay : r a + 1 = r y) (yx : r y ≤ r x)
    (hh : r h < r a) (hy : U h y) (f : Equiv.Perm V)
    (fix : ∀ w, r y ≤ r w → f w = w) (ord : PathOrder U univ (fun w => r (f w))) :
    DegreePath U (fun w => r (f w)) p x q := by
  have inj : Function.Injective r := fun u v => path.ord.inj u (mem_univ _) v (mem_univ _)
  have px := path.px
  have xq := path.xq
  have before : r y < r x := by
    by_contra no
    have eq : y = x := inj (by omega)
    rw [eq] at hy
    rcases (path.adj h).mp ((sym _ _).mp hy) with e | e <;> have := congrArg r e <;> omega
  refine ⟨ord, ?_, ?_, path.adj⟩
  · rw [fix p (by omega), fix x yx, px]
  · rw [fix x yx, fix q (by omega), xq]


/-- Start with a, then a neighbour and a non-neighbour in the clique.
Reserve h for the last step back to the original suffix. -/
theorem reorder_front (m : MissingDegree U t) (path : DegreePath U r p x q)
    (ay : r a + 1 = r y) (yx : r y ≤ r x) (cl : Clique U (front r (r a)))
    (u z h : V) (hu : r u < r a) (hz : r z < r a) (hh : r h < r a)
    (near : U a u) (far : ¬ U a z) (hy : U h y) (uh : u ≠ h) (zh : z ≠ h) :
    ∃ s : V → ℕ, DegreePath U s p x q ∧ s a = 0 ∧ s u = 1 ∧ s z = 2 := by
  obtain ⟨f, ord, keep, fa, fu, fz⟩ := permute_front path.ord ay cl u z h hu hz hh near far hy uh zh
  exact ⟨_, retain_middle m.sym path ay yx hh hy f keep ord, fa, fu, fz⟩

/-- For a complete prefix any order with a first and h last works. -/
theorem turn_complete (m : MissingDegree U t) (path : DegreePath U r p x q)
    (ay : r a + 1 = r y) (yx : r y ≤ r x) (cl : Clique U (front r (r a+1)))
    (h : V) (hh : r h < r a) (hy : U h y) :
    ∃ s : V → ℕ, DegreePath U s p x q ∧ s a = 0 ∧ ∀ w, r y ≤ r w → s w = r w := by
  obtain ⟨f, ord, keep, fa⟩ := permute_complete path.ord ay cl h hh hy
  exact ⟨_, retain_middle m.sym path ay yx hh hy f keep ord, fa, fun w hw => congrArg r (keep w hw)⟩

end GPInterval.Rank.Pair
