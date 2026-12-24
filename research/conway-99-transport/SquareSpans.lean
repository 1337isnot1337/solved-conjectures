import Conjectures.ConwayNinetyNineTransport.Ordered

/-!
# Spans of square vectors in the 99-graph

Section 4 of DIRECTED.md (#1592). We use a local maximum argument and
Farzan Ahmed Hossain's ordered transport theorem (#2718). Functions on
ordered pairs encode both edge orientations, with zero entries off the edges.
-/

namespace ConwayNinetyNineTransport.SquareSpans
open SimpleGraph Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε : ℝ} {X : V × V → ℝ} {x y : V}

def across (G : SimpleGraph V) (x y : V) : Finset (V × V) := by
  classical
  exact univ.filter fun p => IsSquare G x y p.2 p.1

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_across (p : V × V) : p ∈ across G x y ↔ IsSquare G x y p.2 p.1 := by
  classical
  simp [across]

/-- Through an edge, each neighbor other than the other endpoint and
the third vertex of the triangle contributes one square. -/
theorem first_sum (h : G.IsSRGWith 99 14 1 2) (a : G.Adj x y) (F : V → ℝ) :
    (∑ p ∈ across G x y, F p.1) + F (mate G x y) + F y =
      ∑ w ∈ G.neighborFinset x, F w := by
  have m := mate_spec h a
  let N := (G.neighborFinset x).erase y
  have hm : mate G x y ∈ N := mem_erase.mpr ⟨m.2.ne.symm,(G.mem_neighborFinset _ _).mpr m.1⟩
  suffices (∑ p ∈ across G x y, F p.1) = ∑ w ∈ N.erase (mate G x y), F w by
    rw [this,sum_erase_add _ _ hm]
    exact sum_erase_add _ _ ((G.mem_neighborFinset _ _).mpr a)
  apply sum_bij (fun p _ => p.1)
  · intro p hp
    have s := (mem_across p).mp hp
    refine mem_erase.mpr ⟨fun e => s.rot.not_adj h (e.symm ▸ m.2),
      mem_erase.mpr ⟨s.yw.symm,(G.mem_neighborFinset _ _).mpr s.wx.symm⟩⟩
  · rintro ⟨w,z⟩ hp ⟨w',z'⟩ hq e
    change w = w' at e
    subst w'
    have s := (mem_across _).mp hp
    have t := (mem_across _).mp hq
    have hh := common_le_two h s.yw a.symm s.wx s.yz s.zw.symm t.yz t.zw.symm
    exact Prod.ext rfl ((hh.resolve_left s.xz).resolve_left t.xz)
  · intro w hw
    obtain ⟨wm,hw⟩ := mem_erase.mp hw
    obtain ⟨wy,hw⟩ := mem_erase.mp hw
    have aw := (G.mem_neighborFinset _ _).mp hw
    have nw : ¬ G.Adj y w := fun b => wm (mate_eq h a aw b).symm
    obtain ⟨z,s,_⟩ := other_exists h wy.symm nw a.symm aw.symm
    exact ⟨(w,z),(mem_across _).mpr s.rot.rot.flip,rfl⟩
  · exact fun _ _ => rfl

theorem second_sum (h : G.IsSRGWith 99 14 1 2) (a : G.Adj x y) (F : V → ℝ) :
    (∑ p ∈ across G x y, F p.2) + F (mate G x y) + F x =
      ∑ z ∈ G.neighborFinset y, F z := by
  have e : (∑ p ∈ across G x y, F p.2) = ∑ p ∈ across G y x, F p.1 := by
    refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
    · exact fun p hp => (mem_across _).mpr ((mem_across _).mp hp).rot.rot.flip
    · exact fun p hp => (mem_across _).mpr ((mem_across _).mp hp).rot.rot.flip
    all_goals intros; rfl
  have m := mate_spec h a.symm
  rw [e,mate_eq h a m.2 m.1]
  exact first_sum h a.symm F

/-- Symmetric (ε = 1) or skew (ε = -1) edge functions with zero row sums. -/
def flows (G : SimpleGraph V) (ε : ℝ) : Submodule ℝ (V × V → ℝ) where
  carrier := {Z | (∀ x y, ¬ G.Adj x y → Z (x,y) = 0) ∧
    (∀ x y, Z (y,x) = ε * Z (x,y)) ∧ ∀ x, ∑ y, Z (x,y) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨p,q,r⟩ ⟨s,t,u⟩
    exact ⟨fun x y n => by simp [p x y n,s x y n],
      fun x y => by simp only [Pi.add_apply,q x y,t x y,mul_add],
      fun x => by simp [sum_add_distrib,r x,u x]⟩
  smul_mem' := by
    rintro c X ⟨p,q,r⟩
    exact ⟨fun x y n => by simp [p x y n],
      fun x y => by simp only [Pi.smul_apply,smul_eq_mul,q x y]; ring,
      fun x => by simp [← mul_sum,r x]⟩

def annihilates (G : SimpleGraph V) (ε : ℝ) (X : V × V → ℝ) : Prop :=
  ∀ ⦃x y z w⦄, IsSquare G x y z w →
    X (x,y) + ε * X (w,z) = X (x,w) + ε * X (y,z)

theorem max_edge (h : G.IsSRGWith 99 14 1 2) (sg : ε = 1 ∨ ε = -1)
    (f : X ∈ flows G ε) (q : annihilates G ε X) (a : G.Adj x y)
    (mx : ∀ p, |X p| ≤ X (x,y)) :
    X (x,mate G x y) = -X (x,y) ∧ X (y,mate G x y) = -ε * X (x,y) ∧
    ∀ ⦃z w⦄, IsSquare G x y z w → X (w,z) = -ε * X (x,y) := by
  obtain ⟨off,rev,row⟩ := f
  have zero (i : V) : ∑ j ∈ G.neighborFinset i, X (i,j) = 0 := by
    rw [← row i]
    exact sum_subset (subset_univ _) fun j _ nj => off i j (by simpa using nj)
  have u := first_sum h a (fun w => X (x,w))
  have v := second_sum h a (fun z => X (y,z))
  rw [zero x] at u
  rw [zero y,rev x y] at v
  have nonneg (p : V × V) : 0 ≤ X (x,y) + ε * X p := by
    rcases abs_le.mp (mx p) with ⟨lo,hi⟩
    rcases sg with rfl|rfl <;> linarith
  have su := sum_nonneg (s := across G x y) fun p _ => nonneg p
  have e : (∑ p ∈ across G x y, (X (x,y) + ε * X p)) =
      (∑ p ∈ across G x y, X (x,p.1)) + ε * ∑ p ∈ across G x y, X (y,p.2) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun p hp => q ((mem_across p).mp hp)
  have n1 := (abs_le.mp (mx (x,mate G x y))).1
  have n2 := nonneg (y,mate G x y)
  have z0 : (∑ p ∈ across G x y, (X (x,y) + ε * X p)) = 0 := by
    rcases sg with rfl | rfl <;> linarith
  refine ⟨by rcases sg with rfl|rfl <;> linarith,by rcases sg with rfl|rfl <;> linarith,?_⟩
  intro z w s
  have eq := (sum_eq_zero_iff_of_nonneg (fun p _ => nonneg p)).mp z0 (w,z)
    ((mem_across _).mpr s)
  rcases sg with rfl | rfl <;> linarith

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem neg_orth (q : annihilates G ε X) : annihilates G ε (-X) := by
  intro x y z w s
  simp only [Pi.neg_apply,mul_neg]
  linarith [q s]

theorem peak_zero (h : G.IsSRGWith 99 14 1 2) (sg : ε = 1 ∨ ε = -1)
    (f : X ∈ flows G ε) (q : annihilates G ε X) (a : G.Adj x y)
    (mx : ∀ p, |X p| ≤ X (x,y)) : X (x,y) = 0 := by
  have rev : ∀ i j, X (j,i) = ε * X (i,j) := f.2.1
  rcases sg with rfl|rfl
  · obtain ⟨hm,hn,_⟩ := max_edge h (Or.inl rfl) f q a mx
    have bound : ∀ p, |(-X) p| ≤ (-X) (x,mate G x y) := by
      simpa [hm] using mx
    have e := (max_edge h (Or.inl rfl) ((flows G 1).neg_mem f) (neg_orth q)
      (mate_spec h a).1 bound).2.1
    rw [mate_mate h a] at e
    simp only [Pi.neg_apply] at e
    linarith [rev y (mate G x y)]
  · have step : ∀ ⦃i j z w⦄, IsSquare G i j z w → X (i,j) = X (x,y) →
        X (w,z) = X (x,y) := by
      intro i j z w s e
      have u := (max_edge h (Or.inr rfl) f q s.xy (by rw [e]; exact mx)).2.2 s
      linarith
    have back := dart_closed h (P := fun i j => X (i,j) = X (x,y)) (fun s e => step s e) a rfl a.symm
    linarith [rev x y]

theorem orthogonal_zero (h : G.IsSRGWith 99 14 1 2) (sg : ε = 1 ∨ ε = -1)
    (f : X ∈ flows G ε) (q : annihilates G ε X) : X = 0 := by
  funext u
  obtain ⟨⟨i,j⟩,_,mx⟩ := exists_max_image univ (fun p => |X p|) ⟨u,mem_univ u⟩
  have b : ∀ p, |X p| ≤ |X (i,j)| := fun p => mx p (mem_univ _)
  have van : X (i,j) = 0 := by
    by_cases a : G.Adj i j
    · rcases le_total 0 (X (i,j)) with pos | neg
      · exact peak_zero h sg f q a (by simpa only [abs_of_nonneg pos] using b)
      · have t : ∀ p, |(-X) p| ≤ (-X) (i,j) := by
          simpa only [Pi.neg_apply,abs_neg,abs_of_nonpos neg] using b
        simpa using peak_zero h sg ((flows G ε).neg_mem f) (neg_orth q) a t
    exact f.1 i j a
  simpa [van] using b u

def dart (ε : ℝ) (x y : V) : V × V → ℝ :=
  Pi.single (x,y) 1 + ε • Pi.single (y,x) 1

def boundary (ε : ℝ) (x y z w : V) : V × V → ℝ :=
  dart ε x y + ε • dart ε w z - dart ε x w - ε • dart ε y z

def squares (G : SimpleGraph V) (ε : ℝ) : Submodule ℝ (V × V → ℝ) :=
  Submodule.span ℝ {Y | ∃ x y z w, IsSquare G x y z w ∧ boundary ε x y z w = Y}

omit [Fintype V] [DecidableRel G.Adj] in
theorem off_dart (a : G.Adj x y) {i j : V} (n : ¬ G.Adj i j) :
    dart ε x y (i,j) = 0 := by
  have e : (i,j) ≠ (x,y) := by rintro h; cases h; exact n a
  have d : (i,j) ≠ (y,x) := by rintro h; cases h; exact n a.symm
  simp [dart, e, d]

omit [Fintype V] in
theorem rev_dart (sg : ε = 1 ∨ ε = -1) (x y i j : V) :
    dart ε x y (j,i) = ε * dart ε x y (i,j) := by
  simp only [dart,Pi.single_apply,Prod.mk.injEq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [and_comm (a := j = x),and_comm (a := j = y)]
  rcases sg with rfl|rfl <;> ring

theorem dart_row (x y i : V) :
    ∑ j, dart ε x y (i,j) = (if i = x then 1 else 0) + ε * (if i = y then 1 else 0) := by
  simp [dart,Pi.single_apply,ite_and,sum_add_distrib,sum_ite_irrel]

omit [DecidableRel G.Adj] in
theorem squares_le (sg : ε = 1 ∨ ε = -1) : squares G ε ≤ flows G ε := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,z,w,s,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro i j n
    simp [boundary,off_dart s.xy n,off_dart s.zw.symm n,off_dart s.wx.symm n,off_dart s.yz n]
  · intro i j
    simp only [boundary,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      rev_dart sg x y i j,rev_dart sg w z i j,rev_dart sg x w i j,rev_dart sg y z i j]
    ring
  · intro i
    simp only [boundary,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      sum_sub_distrib,sum_add_distrib,← mul_sum,dart_row]
    rcases sg with rfl|rfl <;> ring

omit [DecidableRel G.Adj] in
theorem dot_dart (sg : ε = 1 ∨ ε = -1) (f : X ∈ flows G ε) (x y : V) :
    X ⬝ᵥ dart ε x y = 2 * X (x,y) := by
  have rev : X (y,x) = ε * X (x,y) := f.2.1 x y
  simp only [dart,dotProduct_add,dotProduct_smul,dotProduct_single,smul_eq_mul,rev]
  rcases sg with rfl|rfl <;> ring

/-- Pair flows against the span of the square vectors. -/
def pairing (G : SimpleGraph V) (ε : ℝ) :
    flows G ε →ₗ[ℝ] Module.Dual ℝ (squares G ε) where
  toFun U := {
    toFun := fun T => U.val ⬝ᵥ T.val
    map_add' := by intros; simp [dotProduct_add]
    map_smul' := by intros; simp [dotProduct_smul] }
  map_add' := by intros; ext; simp [add_dotProduct]
  map_smul' := by intros; ext; simp [smul_dotProduct]

theorem span_eq (h : G.IsSRGWith 99 14 1 2) (sg : ε = 1 ∨ ε = -1) :
    squares G ε = flows G ε := by
  have inj : Function.Injective (pairing G ε) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro U hu
    apply Subtype.ext
    apply orthogonal_zero h sg U.property
    intro x y z w s
    have b : boundary ε x y z w ∈ squares G ε :=
      Submodule.subset_span ⟨x,y,z,w,s,rfl⟩
    have eq : U.val ⬝ᵥ boundary ε x y z w = 0 :=
      DFunLike.congr_fun hu (⟨_,b⟩ : squares G ε)
    simp only [boundary,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,
      dot_dart sg U.property] at eq
    linarith
  apply Submodule.eq_of_le_of_finrank_le (squares_le sg)
  simpa only [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective inj

theorem signed_span (h : G.IsSRGWith 99 14 1 2) : squares G (-1) = flows G (-1) :=
  span_eq h (Or.inr rfl)

theorem alternating_span (h : G.IsSRGWith 99 14 1 2) : squares G 1 = flows G 1 :=
  span_eq h (Or.inl rfl)

end
end ConwayNinetyNineTransport.SquareSpans
