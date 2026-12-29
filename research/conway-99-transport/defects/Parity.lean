import Conjectures.ConwayNinetyNineTransport.Ordered
import Defects
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Dart

set_option autoImplicit false

namespace Conway99.Transport.Parity

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {W : Matrix V V ℤ} {x y z u v : V}

def exterior (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :=
  ((G.neighborFinset x).erase y).erase z

lemma other_corner (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) (a : G.Adj x z)
    (b : G.Adj y z) {u : V} (m : u ∈ exterior G x y z) :
    ∃! v, v ∈ exterior G y x z ∧ G.Adj u v := by
  simp only [exterior,mem_erase,SimpleGraph.mem_neighborFinset] at m ⊢
  obtain ⟨uz,uy,xu⟩ := m
  have n : ¬ G.Adj y u := by
    intro yu
    obtain ⟨_,_,_,t⟩ := one_parent h e
    exact uz ((t u xu yu).trans (t z a b).symm)
  obtain ⟨v,w,vw,yv,uv,yw,uw,f⟩ := two_parents h uy.symm n
  have t : ∃ v, v ≠ x ∧ G.Adj y v ∧ G.Adj u v ∧
      ∀ p, G.Adj y p → G.Adj u p → p ≠ x → p = v := by
    have r := f x e.symm xu.symm
    simp only [mem_insert,mem_singleton] at f r
    rcases r with r|r
    · subst v
      exact ⟨w,vw.symm,yw,uw,fun p g j np => (f p g j).resolve_left np⟩
    · subst w
      exact ⟨v,vw,yv,uv,fun p g j np => (f p g j).resolve_right np⟩
  obtain ⟨v,vx,yv,uv,t⟩ := t
  have vz : v ≠ z := by
    rintro rfl
    obtain ⟨_,_,_,l⟩ := one_parent h a
    exact uy ((l u xu uv.symm).trans (l y e b.symm).symm)
  exact ⟨v,⟨⟨vz,vx,yv⟩,uv⟩,fun p d => t p d.1.2.2 d.2 d.1.2.1⟩

def circuit (G : _root_.SimpleGraph V) (x u y v : V) : Prop :=
  x ≠ y ∧ u ≠ v ∧ G.Adj x u ∧ G.Adj u y ∧ G.Adj y v ∧ G.Adj v x

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma circuit.rot (q : circuit G x u y v) : circuit G u y v x :=
  ⟨q.2.1,q.1.symm,q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2,q.2.2.1⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma circuit.rev (q : circuit G x u y v) : circuit G x v y u :=
  ⟨q.1,q.2.1.symm,q.2.2.2.2.2.symm,q.2.2.2.2.1.symm,q.2.2.2.1.symm,q.2.2.1.symm⟩

def OppositeSigns (G : _root_.SimpleGraph V) (W : Matrix V V ℤ) : Prop :=
  (∀ ⦃x y⦄, ¬ G.Adj x y → W x y = 0) ∧
  ∀ ⦃x u y v⦄, circuit G x u y v → W x u = - W v y

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma OppositeSigns.transpose (p : OppositeSigns G W) : OppositeSigns G Wᵀ :=
  ⟨fun {_ _} n => p.1 (fun e => n e.symm),fun {_ _ _ _} c => p.2 c.rot.rev⟩

lemma OppositeSigns.across (p : OppositeSigns G W) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (∑ u ∈ exterior G x y z, W x u) = - ∑ v ∈ exterior G y x z, W y v := by
  rw [← sum_neg_distrib]
  choose f hf uf using fun u (m : u ∈ exterior G x y z) => other_corner h e a b m
  choose g hg ug using fun v (m : v ∈ exterior G y x z) => other_corner h e.symm b a m
  refine sum_bij' f g (fun u m => (hf u m).1) (fun v m => (hg v m).1) ?_ ?_ ?_
  · intro u m
    exact (ug (f u m) (hf u m).1 u ⟨m,(hf u m).2.symm⟩).symm
  · intro v m
    exact (uf (g v m) (hg v m).1 v ⟨m,(hg v m).2.symm⟩).symm
  · intro u m
    obtain ⟨mv,uv⟩ := hf u m
    have l := m
    simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at l mv
    exact p.2 ⟨mv.2.1.symm,l.2.1,l.2.2,uv,mv.2.2.symm,e.symm⟩

lemma OppositeSigns.row (p : OppositeSigns G W) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    ∑ i ∈ G.neighborFinset x, W x i = W x y + W x z := by
  have r := p.across h e a b
  have s := p.across h b e.symm a.symm
  have t := p.across h a.symm b.symm e
  have rev (i j k : V) : exterior G i j k = exterior G i k j := by
    unfold exterior
    exact erase_right_comm
  rw [rev y z x] at s
  rw [rev z x y,rev x z y] at t
  have u : y ∈ G.neighborFinset x := by simpa using e
  have v : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm, by simpa using a⟩
  unfold exterior at r s t
  linarith [sum_erase_add _ (W x) u, sum_erase_add _ (W x) v]

lemma OppositeSigns.row_zero (p : OppositeSigns G W) (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ i ∈ G.neighborFinset x, W x i = 0 := by
  have a : ∀ y ∈ G.neighborFinset x, ∃ z, G.Adj x z ∧ G.Adj y z ∧
      ∀ u, G.Adj x u → G.Adj y u → u = z :=
    fun y m => one_parent h (by simpa using m)
  choose f hf jf tf using a
  let d := ∑ i ∈ G.neighborFinset x, W x i
  have l : ∑ y ∈ G.neighborFinset x, (d - 2 * W x y) = 0 := by
    refine sum_involution f ?_ (fun y m _ => (jf y m).ne.symm)
      (fun y m => by simpa using hf y m) ?_
    · intro y m
      have e : G.Adj x y := by simpa using m
      rw [show d = _ from p.row h e (hf y m) (jf y m)]
      ring
    · intro y m
      symm
      exact tf _ _ y (by simpa using m) (jf y m).symm
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular] at l
  unfold d at l
  push_cast at l
  linarith

lemma OppositeSigns.centered (p : OppositeSigns G W) (h : G.IsSRGWith 99 14 1 2) :
    (W * Matrix.of (edge G) + W) * Matrix.of (edge G) = (12 : ℤ) • W := by
  let J : Matrix V V ℤ := Matrix.of fun _ _ => 1
  have z : W * J = 0 := by
    ext i j
    simp only [Matrix.mul_apply,J,Matrix.of_apply,mul_one,Matrix.zero_apply]
    rw [← sum_filter_of_ne (p := G.Adj i) (fun k _ n => not_not.mp fun r => n (p.1 r)),
      show univ.filter (G.Adj i) = G.neighborFinset i by ext; simp]
    exact p.row_zero h i
  have a : Matrix.of (edge G) * Matrix.of (edge G) =
      (12 : ℤ) • (1 : Matrix V V ℤ) + (2 : ℤ) • J - Matrix.of (edge G) := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,Matrix.one_apply,J]
    rw [sum_congr rfl fun k _ => by rw [Rigidity.symm (G := G) i k],pair h]
    split <;> norm_num
  rw [Matrix.add_mul,Matrix.mul_assoc,a,Matrix.mul_sub,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_smul,z,smul_zero,Matrix.mul_one,add_zero,sub_add_cancel]

omit [DecidableEq V] in
lemma OppositeSigns.product (p : OppositeSigns G W) (x y : V) (s : Finset V)
    (q : ∀ i, G.Adj x i → G.Adj y i → i ∈ s) (r : ∀ i ∈ s, G.Adj y i) :
    (W * Matrix.of (edge G)) x y = ∑ i ∈ s, W x i := by
  have a : ∀ i, W x i ≠ 0 → G.Adj x i := fun i n => by_contra fun e => n (p.1 e)
  have b : ∀ i, Matrix.of (edge G) i y ≠ 0 → G.Adj y i := by
    intro i n
    by_contra k
    exact n (by simp [edge,show ¬ G.Adj i y from fun e => k e.symm])
  rw [through s a b q]
  exact sum_congr rfl fun i m => by simp [edge,(r i m).symm]

lemma OppositeSigns.side (p : OppositeSigns G W) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) : (W * Matrix.of (edge G) + W) x y = 0 := by
  obtain ⟨k,a,b,l⟩ := one_parent h e
  rw [Matrix.add_apply,p.product x y {k} (fun i r s => mem_singleton.mpr (l i r s))
    (by simpa using b),sum_singleton,add_comm,← p.row h e a b,p.row_zero h]

lemma OppositeSigns.flip (p : OppositeSigns G W) (h : G.IsSRGWith 99 14 1 2) :
    W * Matrix.of (edge G) + W = -(Matrix.of (edge G) * W + W) := by
  have t : (Matrix.of (edge G) * W + W)ᵀ = Wᵀ * Matrix.of (edge G) + Wᵀ := by
    have e : (Matrix.of (edge G))ᵀ = Matrix.of (edge G) := by
      ext i j
      exact Rigidity.symm j i
    rw [transpose_add,transpose_mul,e]
  ext i j
  rw [Matrix.neg_apply,← Matrix.transpose_apply (Matrix.of (edge G) * W + W) j i,t]
  by_cases e : G.Adj i j
  · rw [p.side h e,p.transpose.side h e.symm,neg_zero]
  by_cases n : i = j
  · subst j
    have d (M : Matrix V V ℤ) (g : OppositeSigns G M) :
        (M * Matrix.of (edge G) + M) i i = 0 := by
      rw [Matrix.add_apply,g.product i i (G.neighborFinset i)
        (by simp) (by simp),g.row_zero h,g.1 e,add_zero]
    rw [d _ p,d _ p.transpose,neg_zero]
  obtain ⟨u,v,k,a,b,c,d,f⟩ := two_parents h n e
  have w : circuit G i u j v := ⟨n,k,a,b.symm,d,c.symm⟩
  rw [Matrix.add_apply,Matrix.add_apply,p.1 e,p.transpose.1 (fun t => e t.symm),
    p.product i j {u,v} f (by simp [b,d]),
    p.transpose.product j i {u,v} (fun z r s => f z s r) (by simp [a,c]),
    sum_pair k,sum_pair k,Matrix.transpose_apply,Matrix.transpose_apply,p.2 w,p.2 w.rev]
  ring

theorem opposite_zero (h : G.IsSRGWith 99 14 1 2) (p : OppositeSigns G W) : W = 0 := by
  let A := Matrix.of (edge G)
  let S := W * A + W
  have r : S = W * A + W := rfl
  have t : -S = A * W + W := neg_eq_iff_eq_neg.mpr (p.flip h)
  have u : S * A = (12 : ℤ) • W := p.centered h
  have e : Aᵀ = A := by ext i j; exact Rigidity.symm j i
  have v := congrArg Matrix.transpose (p.transpose.centered h)
  change ((Wᵀ * A + Wᵀ) * A)ᵀ = _ at v
  rw [transpose_mul,transpose_add,transpose_mul,e,transpose_transpose,
    transpose_smul,transpose_transpose,← t] at v
  change A * -S = (12 : ℤ) • W at v
  have d : W * A = A * W := by
    have q : -S * A = A * S := by rw [Matrix.neg_mul,u,← v,Matrix.mul_neg,neg_neg]
    conv_lhs at q => rw [t,Matrix.add_mul,Matrix.mul_assoc]
    conv_rhs at q => rw [r,Matrix.mul_add]
    exact add_left_cancel q
  rw [← d,← r] at t
  have k : S = 0 := by
    ext i j
    have l := congrArg (fun M => M i j) t
    rw [Matrix.neg_apply] at l
    exact show S i j = 0 by omega
  rw [k,Matrix.zero_mul] at u
  ext i j
  have l := congrArg (fun M => M i j) u
  simp only [Matrix.zero_apply,Matrix.smul_apply,smul_eq_mul] at l
  exact show W i j = 0 by omega

section
variable {U : Type*} {D : _root_.SimpleGraph U} {a b c : U}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma parity_step (m : D.Adj b c) :
    (∃ t : D.Walk a b, Even t.length) ↔ (∃ t : D.Walk a c, Odd t.length) := by
  constructor
  · rintro ⟨t,l⟩
    exact ⟨t.concat m,by rw [Nat.odd_iff,_root_.SimpleGraph.Walk.length_concat]
                         rw [Nat.even_iff] at l
                         omega⟩
  · rintro ⟨t,l⟩
    exact ⟨t.concat m.symm,by rw [_root_.SimpleGraph.Walk.length_concat,Nat.even_add_one,
                              Nat.not_even_iff_odd]; exact l⟩

end

theorem both_parities (h : G.IsSRGWith 99 14 1 2) (D : SimpleGraph G.Dart)
    (step : ∀ x u y v, x ≠ y → u ≠ v → ∀ e : G.Adj x u, G.Adj u y →
      ∀ f : G.Adj y v, G.Adj v x → D.Adj ⟨(x,u),e⟩ ⟨(v,y),f.symm⟩)
    (a b : G.Dart) (r : D.Reachable a b) :
    (∃ p : D.Walk a b, Even p.length) ∧ (∃ p : D.Walk a b, Odd p.length) := by
  classical
  let E (d : G.Dart) := ∃ w : D.Walk a d, Even w.length
  let O (d : G.Dart) := ∃ w : D.Walk a d, Odd w.length
  let W : Matrix V V ℤ := Matrix.of fun i j =>
    if e : G.Adj i j then (if E ⟨(i,j),e⟩ then 1 else 0) - (if O ⟨(i,j),e⟩ then 1 else 0) else 0
  have p : OppositeSigns G W := by
    refine ⟨fun {i j} n => by simp [W,n],fun {i u j v} c => ?_⟩
    obtain ⟨n,m,e,f,g,l⟩ := c
    have d := step i u j v n m e f g l
    have t : E ⟨(i,u),e⟩ ↔ O ⟨(v,j),g.symm⟩ := parity_step d
    have s : E ⟨(v,j),g.symm⟩ ↔ O ⟨(i,u),e⟩ := parity_step d.symm
    simp only [W,Matrix.of_apply,dite_eq_left e,dite_eq_left g.symm,t,s,neg_sub]
  have z := congrArg (fun M => M b.fst b.snd) (opposite_zero h p)
  change W b.fst b.snd = 0 at z
  simp only [W,Matrix.of_apply,dite_eq_left b.adj] at z
  change E b ∧ O b
  obtain ⟨w⟩ := r
  rcases Nat.even_or_odd w.length with l|l
  · have e : E b := ⟨w,l⟩
    refine ⟨e,?_⟩
    by_contra n
    simp [e,n] at z
  · have o : O b := ⟨w,l⟩
    refine ⟨?_,o⟩
    by_contra n
    simp [o,n] at z

end Conway99.Transport.Parity

namespace ConwayNinetyNineTransport

theorem dart_parities {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    (∃ p : (dartTransport G).Walk a b, Even p.length) ∧
    (∃ p : (dartTransport G).Walk a b, Odd p.length) := by
  refine Conway99.Transport.Parity.both_parities h (dartTransport G) ?_ a b
    (dartTransport_connected h a b)
  intro x u y v n m e f g l
  exact ⟨x,u,y,v,⟨e,f,g,l,n,m⟩,rfl,rfl⟩

end ConwayNinetyNineTransport
