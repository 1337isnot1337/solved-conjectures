import WildRegularOne

/-!
# Two relative rows on eight columns

Put P in cyclic order abcd and efgh. Apartness of squares forces
the other row Q, up to choices of these labels, to have cycles
aceb and dfhg. The proof uses the two internal images from
the eight-column argument for regular splits.
-/

namespace WildFour.Factorization
open Finset

variable {X : Type*} {P Q R : Equiv.Perm X}

/-- With the cycles of P displayed horizontally as abcd and efgh,
the images under Q are caef and bhdg. -/
structure FourForm (P Q : Equiv.Perm X) where
  a : X
  b : X
  c : X
  d : X
  e : X
  f : X
  g : X
  h : X
  pa : P a = b
  pb : P b = c
  pc : P c = d
  pd : P d = a
  pe : P e = f
  pf : P f = g
  pg : P g = h
  ph : P h = e
  qa : Q a = c
  qb : Q b = a
  qc : Q c = e
  qd : Q d = f
  qe : Q e = b
  qf : Q f = h
  qg : Q g = d
  qh : Q h = g
  all : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f ∨ x = g ∨ x = h

private theorem move_one (hp : Fours P) (x : X) : P x ≠ x :=
  fun eq => hp.2 x ((congrArg P eq).trans eq)

private theorem move_three (hp : Fours P) (x : X) : P (P (P x)) ≠ x :=
  fun eq => move_one hp x ((congrArg P eq.symm).trans (hp.1 x))

variable [DecidableEq X] {U : Finset X}

private theorem four_list (hp : Fours P) (four : U.card = 4)
    (closed : ∀ x, P x ∈ U ↔ x ∈ U) {a : X} (ha : a ∈ U) (z : X) (hz : z ∈ U) :
    z = a ∨ z = P a ∨ z = P (P a) ∨ z = P (P (P a)) := by
  have step (x : X) := (closed x).mpr
  have eq : ({a, P a, P (P a), P (P (P a))} : Finset X) = U := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ha (insert_subset (step _ ha) (insert_subset (step _ (step _ ha))
        (singleton_subset_iff.mpr (step _ (step _ (step _ ha))))))
    rw [four, card_insert_of_notMem (by simp [(move_one hp a).symm, (hp.2 a).symm,
      (move_three hp a).symm]), card_insert_of_notMem (by simp [(move_one hp (P a)).symm,
        (hp.2 (P a)).symm]), card_pair (move_one hp (P (P a))).symm]
  rwa [← eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hz

/-- Two sources in a P-cycle cannot both move to their opposites.
Consecutive sources would make R² agree with P². -/
private theorem unique_two (hp : Fours P) (hq : Fours Q) (pr : Apart P R)
    (rel : ∀ x, P (R x) = Q x) (four : U.card = 4)
    (closed : ∀ x, P x ∈ U ↔ x ∈ U) {a b : X} (ha : a ∈ U) (hb : b ∈ U)
    (qa : Q a = P (P a)) (qb : Q b = P (P b)) : a = b := by
  have adj (x : X) (h : Q x = P (P x)) (k : Q (P x) = P (P (P x))) : False := by
    have one : R x = P x := P.injective ((rel x).trans h)
    exact pr x (by rw [one, P.injective ((rel _).trans k)])
  rcases four_list hp four closed ha b hb with h | rfl | rfl | h
  · exact h.symm
  · exact (adj a qa qb).elim
  · exact (hq.2 a (by rw [qa, qb, hp.1])).elim
  have eq : P b = a := by rw [h, hp.1]
  exact (adj b qb (by rw [eq, qa])).elim

/-- Likewise, two sources cannot both move to their predecessors.
Consecutive sources would make Q² agree with P². -/
private theorem unique_three (hp : Fours P) (hr : Fours R) (pq : Apart P Q)
    (rel : ∀ x, P (R x) = Q x) (four : U.card = 4)
    (closed : ∀ x, P x ∈ U ↔ x ∈ U) {a b : X} (ha : a ∈ U) (hb : b ∈ U)
    (qa : Q a = P (P (P a))) (qb : Q b = P (P (P b))) : a = b := by
  have adj (x : X) (h : Q x = P (P (P x))) (k : Q (P x) = P (P (P (P x)))) : False := by
    rw [hp.1] at k
    exact pq (P x) (by rw [k, h])
  rcases four_list hp four closed ha b hb with h | rfl | rfl | h
  · exact h.symm
  · exact (adj a qa qb).elim
  · exact (hr.2 a (by rw [P.injective ((rel _).trans qa), P.injective ((rel _).trans qb),
      hp.1])).elim
  have eq : P b = a := by rw [h, hp.1]
  exact (adj b qb (by rw [eq, qa])).elim

variable [Fintype X]

private theorem first_arcs (size : Fintype.card X = 8)
    (hp : Fours P) (hq : Fours Q) (hr : Fours R)
    (pq : Apart P Q) (pr : Apart P R) (qr : Apart Q R) (rel : ∀ x, P (R x) = Q x)
    (four : U.card = 4) (closed : ∀ x, P x ∈ U ↔ x ∈ U) :
    ∃ a ∈ U, Q a = P (P a) ∧ (Q (P a) = a ∨ Q (P (P a)) = P a) := by
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (regular_two size hp hq hr pq pr qr rel four closed)
  obtain ⟨hx, qx⟩ := mem_filter.mp hx
  obtain ⟨hy, qy⟩ := mem_filter.mp hy
  have classify (z) (hz : z ∈ U) (qz : Q z ∈ U) :
      Q z = P (P z) ∨ Q z = P (P (P z)) := by
    rcases four_list hp four closed hz _ qz with h | h | h | h
    · exact (move_one hq _ h).elim
    · exact (move_one hr _ (P.injective ((rel _).trans h))).elim
    · exact Or.inl h
    exact Or.inr h
  obtain ⟨a, ha, b, hb, diff, qa, qb⟩ : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ Q a = P (P a) ∧
      Q b = P (P (P b)) := by
    rcases classify x hx qx with h | h <;> rcases classify y hy qy with k | k
    · exact (ne (unique_two hp hq pr rel four closed hx hy h k)).elim
    · exact ⟨x, hx, y, hy, ne, h, k⟩
    · exact ⟨y, hy, x, hx, ne.symm, k, h⟩
    exact (ne (unique_three hp hr pq rel four closed hx hy h k)).elim
  refine ⟨a, ha, qa, ?_⟩
  rcases four_list hp four closed ha b hb with h | rfl | rfl | h
  · exact (diff h.symm).elim
  · exact .inl (qb.trans (hp.1 _))
  · exact .inr (qb.trans (hp.1 _))
  exact (diff (Q.injective (by rw [qa, qb, h, hp.1]))).elim

/-- Given b ↦ a ↦ c, the fourth point e of that Q-cycle is in
the other P-cycle. The R-cycle a ↦ b ↦ d ↦ e forces Q d = P e.
There is only one way to finish the second Q-cycle. -/
private theorem complete_arcs (size : Fintype.card X = 8)
    (hp : Fours P) (hq : Fours Q) (hr : Fours R) (rel : ∀ x, P (R x) = Q x)
    (four : U.card = 4) (closed : ∀ x, P x ∈ U ↔ x ∈ U)
    {a : X} (ha : a ∈ U) (qa : Q a = P (P a)) (qb : Q (P a) = a) :
    Nonempty (FourForm P Q) := by
  let b := P a
  let c := P b
  let d := P c
  let e := Q c
  let f := P e
  let g := P f
  let h := P g
  have pd : P d = a := hp.1 a
  have qac : Q a = c := qa
  have qba : Q b = a := qb
  have qce : Q c = e := rfl
  have qeb : Q e = b := by
    have h := hq.1 b
    rwa [qba, qac, qce] at h
  have ra : R a = b := P.injective ((rel a).trans qac)
  have rb : R b = d := P.injective (((rel b).trans qba).trans pd.symm)
  have rd : R d = e := by
    have h := hr.1 a
    rw [ra, rb] at h
    apply Q.injective
    rw [← rel (R d), h, qeb]
  have qdf : Q d = f := by rw [← rel d, rd]
  have outside : e ∉ U := by
    intro hit
    rcases four_list hp four closed ha e hit with he | he | he | he
    · exact hq.2 a (by rw [qac, qce, he])
    · exact move_one hq e (qeb.trans he.symm)
    · exact move_one hq c (qce.trans he)
    exact move_one hr c (P.injective (((rel c).trans qce).trans he))
  have other (x : X) : P x ∈ Uᶜ ↔ x ∈ Uᶜ := by simp only [mem_compl, closed]
  have alt : Uᶜ.card = 4 := by rw [card_compl, size, four]
  have cover (x : X) :
      x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f ∨ x = g ∨ x = h := by
    by_cases hx : x ∈ U
    · rcases four_list hp four closed ha _ hx with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      exact .inr (.inr (.inr (.inl h)))
    exact .inr (.inr (.inr (.inr (four_list hp alt other (mem_compl.mpr outside) _
      (mem_compl.mpr hx)))))
  have bb := (closed _).mpr ha
  have cc := (closed _).mpr bb
  have dd := (closed _).mpr cc
  have out (z : X) (hz : z ∉ U) : Q z ≠ a ∧ Q z ≠ c ∧ Q z ≠ e ∧ Q z ≠ f :=
    ⟨fun t => hz (Q.injective (t.trans qba.symm) ▸ bb),
     fun t => hz (Q.injective (t.trans qac.symm) ▸ ha),
     fun t => hz (Q.injective (t.trans qce.symm) ▸ cc),
     fun t => hz (Q.injective (t.trans qdf.symm) ▸ dd)⟩
  have qfh : Q f = h := by
    obtain ⟨na, nc, ne, nf⟩ := out f (mt (closed e).mp outside)
    have nb : Q f ≠ b := fun t => move_one hp e (Q.injective (t.trans qeb.symm))
    have nd : Q f ≠ d := fun t => hq.2 d (by rw [qdf, t])
    have ng : Q f ≠ g := fun t => move_one hr f (P.injective ((rel f).trans t))
    simpa only [na, nb, nc, nd, ne, nf, ng, false_or] using cover (Q f)
  have qhg : Q h = g := by
    have miss : h ∉ U := by simp only [h, g, f, closed, outside, not_false_eq_true]
    obtain ⟨na, nc, ne, nf⟩ := out h miss
    have nb : Q h ≠ b := fun t => move_three hp e (Q.injective (t.trans qeb.symm))
    have nd : Q h ≠ d := fun t => move_three hq d (by rw [qdf, qfh, t])
    have nh := move_one hq h
    simpa only [na, nb, nc, nd, ne, nf, nh, false_or, or_false] using cover (Q h)
  have qgd := hq.1 d
  rw [qdf, qfh, qhg] at qgd
  exact ⟨⟨a,b,c,d,e,f,g,h, rfl,rfl,rfl,pd, rfl,rfl,rfl,hp.1 e,
    qac,qba,qce,qdf,qeb,qfh,qgd,qhg,cover⟩⟩

omit [DecidableEq X] [Fintype X] in
private theorem backwards (hp : Fours P) : Fours P.symm := by
  constructor
  · intro x
    apply P.injective
    rw [Equiv.apply_symm_apply]
    apply P.injective
    rw [Equiv.apply_symm_apply]
    apply P.injective
    rw [Equiv.apply_symm_apply]
    apply P.injective
    rw [Equiv.apply_symm_apply, hp.1]
  intro x h
  exact hp.2 x (by rw [← h]; simpa using h.symm)

omit [DecidableEq X] [Fintype X] in
private theorem reverse_relative (hr : Fours R) (rel : ∀ x, P (R x) = Q x) :
    Fours (Q.symm.trans P) := by
  have eq (x : X) : (Q.symm.trans P) (P x) = P (R.symm x) := by
    have h := rel (R.symm x)
    rw [Equiv.apply_symm_apply] at h
    exact congrArg P (Q.symm_apply_eq.mpr h)
  constructor
  · intro z
    obtain ⟨x, rfl⟩ := P.surjective z
    rw [eq, eq, eq, eq, (backwards hr).1]
  intro z
  obtain ⟨x, rfl⟩ := P.surjective z
  rw [eq, eq]
  exact fun h => (backwards hr).2 x (P.injective h)

omit [DecidableEq X] [Fintype X] in
private theorem reverse_form (t : FourForm P.symm Q.symm) : Nonempty (FourForm P Q) := by
  refine ⟨⟨t.h,t.g,t.f,t.e,t.d,t.c,t.b,t.a, ?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact P.eq_symm_apply.mp t.pg.symm
  · exact P.eq_symm_apply.mp t.pf.symm
  · exact P.eq_symm_apply.mp t.pe.symm
  · exact P.eq_symm_apply.mp t.ph.symm
  · exact P.eq_symm_apply.mp t.pc.symm
  · exact P.eq_symm_apply.mp t.pb.symm
  · exact P.eq_symm_apply.mp t.pa.symm
  · exact P.eq_symm_apply.mp t.pd.symm
  · exact Q.eq_symm_apply.mp t.qf.symm
  · exact Q.eq_symm_apply.mp t.qh.symm
  · exact Q.eq_symm_apply.mp t.qd.symm
  · exact Q.eq_symm_apply.mp t.qc.symm
  · exact Q.eq_symm_apply.mp t.qg.symm
  · exact Q.eq_symm_apply.mp t.qa.symm
  · exact Q.eq_symm_apply.mp t.qe.symm
  · exact Q.eq_symm_apply.mp t.qb.symm
  intro x
  have := t.all x
  tauto

/-- The first pair of internal arcs determines both cycles up to
a reversal of P and Q together. -/
theorem regular_form (size : Fintype.card X = 8)
    (hp : Fours P) (hq : Fours Q) (hr : Fours R)
    (pq : Apart P Q) (pr : Apart P R) (qr : Apart Q R) (rel : ∀ x, P (R x) = Q x) :
    Nonempty (FourForm P Q) := by
  obtain ⟨z, _⟩ := card_pos.mp (show 0 < (univ : Finset X).card by rw [card_univ, size]; decide)
  obtain ⟨U, four, closed⟩ := regular_block hp z
  obtain ⟨a, ha, qa, qb | qb⟩ := first_arcs size hp hq hr pq pr qr rel four closed
  · exact complete_arcs size hp hq hr rel four closed ha qa qb
  have back (x : X) : P.symm x ∈ U ↔ x ∈ U := by
    rw [← closed (P.symm x), Equiv.apply_symm_apply]
  have hc := (closed _).mpr ((closed _).mpr ha)
  have rev (x : X) : P.symm ((Q.symm.trans P) x) = Q.symm x := P.symm_apply_apply _
  obtain ⟨t⟩ := complete_arcs size (backwards hp) (backwards hq) (reverse_relative hr rel)
    rev four back hc (by simp [Q.symm_apply_eq, qa]) (by simp [Q.symm_apply_eq, qb])
  exact reverse_form t

end WildFour.Factorization
