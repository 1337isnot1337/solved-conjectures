import WildTenForm
import WildRegularGraph

/-!
# Four relative rows force an independent triple

Normalize the second and third rows with respect to the first.
The fourth row then has just two positions to specify. Comparing its
images with the third row forces a short cycle or a shared square edge.
-/

namespace WildFour.Factorization
open Finset

variable {X : Type*} {P Q T U : Equiv.Perm X}

/-- A repeated image or two reversed images would give a fixed point
of U². Each of the other two coincidences gives a common square edge. -/
private theorem forbidden (hu : Fours U) (qu : Apart Q U) (tu : Apart T U)
    (rel : ∀ x, Q (U x) = T x) :
    (∀ x y, T x = Q y → T y ≠ Q x) ∧
    (∀ x, T x ≠ Q (T (Q x))) ∧ (∀ x, Q x ≠ T (Q (T x))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h k
    exact hu.2 x (by rw [Q.injective ((rel _).trans h), Q.injective ((rel _).trans k)])
  · intro x h
    obtain ⟨y, hy⟩ := T.surjective (Q x)
    have uy := Q.injective ((rel _).trans hy)
    exact tu y (by rw [uy, hy, Q.injective ((rel _).trans h)])
  intro x h
  have e := Q.injective ((rel _).trans h.symm)
  exact qu (U x) (U.injective (by rw [rel x, e, hu.1]))

private theorem compare_forms (s : FourForm P Q) (t : FourForm P T)
    (rev : ∀ x y, T x = Q y → T y ≠ Q x)
    (left : ∀ x, T x ≠ Q (T (Q x))) (right : ∀ x, Q x ≠ T (Q (T x))) : False := by
  obtain ⟨a,b,c,d,e,f,g,h,pa,pb,pc,pd,pe,pf,pg,ph,qa,qb,qc,qd,qe,qf,qg,qh,cover⟩ := s
  obtain ⟨x,j,k,l,y,m,n,o,px,pj,pk,pl,py,pm,pn,po,tx,tj,tk,tl,ty,tm,tn,to',_⟩ := t
  have diff (v : X) : T v ≠ Q v := fun h => rev v v h h
  have xx : x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = h := by
    have := cover x
    have na := diff a
    have nf := diff f
    have nh := diff h
    grind (ematch := 0) only
  have yy : y = a ∨ y = b ∨ y = f ∨ y = g ∨ y = h := by
    have := cover y
    have na := diff a
    have nb := diff b
    have nf := diff f
    grind (ematch := 0) only
  have dc := diff c
  have dd := diff d
  have de := diff e
  have la := left a
  have lb := left b
  have lc := left c
  have ld := left d
  have lg := left g
  have ra := right a
  have rb := right b
  have rf := right f
  have ad := rev a d
  have bc := rev b c
  grind (ematch := 0) only


private theorem regular_four_false [DecidableEq X] [Fintype X]
    {S R : Equiv.Perm X} (size : Fintype.card X = 8)
    (hp : Fours P) (hq : Fours Q) (ht : Fours T)
    (hr : Fours R) (hs : Fours S) (hu : Fours U)
    (pq : Apart P Q) (pr : Apart P R) (qr : Apart Q R)
    (pt : Apart P T) (ps : Apart P S) (ts : Apart T S)
    (qu : Apart Q U) (tu : Apart T U)
    (r : ∀ x, P (R x) = Q x) (s : ∀ x, P (S x) = T x) (u : ∀ x, Q (U x) = T x) :
    False := by
  obtain ⟨first⟩ := regular_form size hp hq hr pq pr qr r
  obtain ⟨second⟩ := regular_form size hp ht hs pt ps ts s
  obtain ⟨rev, left, right⟩ := forbidden hu qu tu u
  exact compare_forms first second rev left right

/-- Four rows already suffice to obtain an independent triple
containing any prescribed column. -/
theorem LatinPairs.independent_four {X Y : Type*} [DecidableEq X] [Fintype X] [Fintype Y]
    (L : LatinPairs X Y) (size : Fintype.card X = 8) (rows : Fintype.card Y = 4) (a : X) :
    ∃ e f, e ≠ f ∧ ∃ I : Finset X, I.card = 3 ∧ a ∈ I ∧ Avoids (L.P e f) (L.M e f) I := by
  by_contra none
  have sq (e f) (h : e ≠ f) : ∀ x, L.P e f (L.P e f x) = L.M e f x := by
    have der (x) : L.P e f x ≠ x := fun eq => h ((L.inj e x) ((L.self e x).trans eq.symm))
    exact (regular_graph size _ _ der (L.invol e f h) (L.free e f h) a).resolve_left
      (fun t => none ⟨e, f, h, t⟩)
  have cycles (e f) (h : e ≠ f) : Fours (L.P e f) := by
    constructor
    · intro x
      rw [sq e f h, sq e f h, L.invol e f h x]
    intro x
    rw [sq e f h]
    exact L.free e f h x
  have apart (e f g) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) :
      Apart (L.P e f) (L.P e g) ∧ Apart (L.P e f) (L.P f g) ∧ Apart (L.P e g) (L.P f g) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [sq e f ef, sq e g eg]
      exact L.distinct e f g ef.symm eg.symm fg x
    · intro x
      rw [sq e f ef, sq f g fg, L.swap e f ef]
      exact L.distinct f e g ef fg.symm eg x
    intro x
    rw [sq e g eg, sq f g fg, L.swap e g eg, L.swap f g fg]
    exact L.distinct g e f eg fg ef x
  let j := (Fintype.equivFinOfCardEq rows).symm
  have ne {i k : Fin 4} (h : i ≠ k) : j i ≠ j k := fun eq => h (j.injective eq)
  have ab : j 0 ≠ j 1 := ne (by decide)
  have ac : j 0 ≠ j 2 := ne (by decide)
  have ad : j 0 ≠ j 3 := ne (by decide)
  have bc : j 1 ≠ j 2 := ne (by decide)
  have bd : j 1 ≠ j 3 := ne (by decide)
  have cd : j 2 ≠ j 3 := ne (by decide)
  obtain ⟨pq, pr, qr⟩ := apart _ _ _ ab ac bc
  obtain ⟨pt, ps, ts⟩ := apart _ _ _ ab ad bd
  obtain ⟨_, qu, tu⟩ := apart _ _ _ ac ad cd
  exact regular_four_false size (cycles _ _ ab) (cycles _ _ ac) (cycles _ _ ad)
    (cycles _ _ bc) (cycles _ _ bd) (cycles _ _ cd) pq pr qr pt ps ts qu tu
    (L.comp _ _ _) (L.comp _ _ _) (L.comp _ _ _)

end WildFour.Factorization
