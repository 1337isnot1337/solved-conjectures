import WildRepairWitness

/-!
# A third triple in the seven untouched blocks

Remove the original four blocks. Pick a point w in a remaining one,
then find a matching edge among the other six blocks. Choose a host
block so that the first auxiliary exchange is not a forcing exchange.
-/

namespace WildExchange.Double
open Finset WildFour

variable {V C : Type*} (F : Factorization V C) (P : Layout V) (A : Finset Block)

structure Spare where
  w : Port
  y : Port
  z : Port
  p : Port
  c : C
  fw : w.1 ∉ A
  fy : y.1 ∉ A
  fz : z.1 ∉ A
  fp : p.1 ∉ A
  wy : w.1 ≠ y.1
  wz : w.1 ≠ z.1
  yz : y ≠ z
  pw : p.1 ≠ w.1
  py : p.1 ≠ y.1
  pz : p.1 ≠ z.1
  root : step F P c none = some w
  link : step F P c (some y) = some z
  safe : key (w,p) ∉ moves (target F P)

private theorem outside_pair (size : A.card = 4) (w : Port) (hw : w.1 ∉ A) (c : C) :
    ∃ y z : Port, y.1 ∉ A ∧ z.1 ∉ A ∧ w.1 ≠ y.1 ∧ w.1 ≠ z.1 ∧ y ≠ z ∧
      step F P c (some y) = some z := by
  let B : Finset Block := (insert w.1 A)ᶜ
  let S : Finset (Option Port) :=
    (B ×ˢ (univ : Finset (Fin 3))).image some
  have nb : B.card = 6 := by
    unfold B
    rw [card_compl,card_insert_of_notMem hw,size]
    decide +kernel
  have ns : S.card = 18 := by
    unfold S
    rw [card_image_of_injective _ (Option.some_injective _),card_product,nb]
    decide +kernel
  have big : (S.image (step F P c)).card = 18 := by
    rw [card_image_of_injective _ (show Function.Involutive (step F P c)
      from twice F P c).injective,ns]
  have meet : ¬Disjoint S (S.image (step F P c)) := by
    intro d
    have le := card_le_univ (S ∪ S.image (step F P c))
    rw [card_union_of_disjoint d,ns,big] at le
    exact (by decide +kernel : ¬ 18+18 ≤ Fintype.card (Option Port)) le
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp meet
  obtain ⟨b,hc,e⟩ := mem_image.mp hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  have ya := not_or.mp (mt mem_insert.mpr (mem_compl.mp (mem_product.mp hy).1))
  have za := not_or.mp (mt mem_insert.mpr (mem_compl.mp (mem_product.mp hz).1))
  refine ⟨y,z,ya.2,za.2,Ne.symm ya.1,Ne.symm za.1,?_,e⟩
  intro same
  subst z
  exact F.ne _ _ (P.symm_apply_eq.mp e)
variable [Fintype C]

private theorem host (size : A.card = 4) (won : bad F P = ∅) (w y z : Port) :
    ∃ p : Port, p.1 ∉ A ∧ p.1 ≠ w.1 ∧ p.1 ≠ y.1 ∧ p.1 ≠ z.1 ∧
      key (w,p) ∉ moves (target F P) := by
  let T := insert w.1 (insert y.1 (insert z.1 A))
  let U := insert (target F P w) (incoming F P w)
  have nt : T.card ≤ 7 := by
    unfold T
    have a := card_insert_le w.1 (insert y.1 (insert z.1 A))
    have b := card_insert_le y.1 (insert z.1 A)
    have d := card_insert_le z.1 A
    omega
  have nu : U.card ≤ 7 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (at_most_six F P won w) _)
  let banned := (T ×ˢ (univ : Finset (Fin 3))) ∪ U
  have le : banned.card ≤ 28 := by
    apply (card_union_le _ _).trans
    rw [card_product,card_univ,Fintype.card_fin]
    omega
  have no : ¬(univ : Finset Port) ⊆ banned := by
    intro h
    exact (by decide +kernel : ¬ (univ : Finset Port).card ≤ 28) ((card_le_card h).trans le)
  obtain ⟨p,_,hp⟩ := not_subset.mp no
  have adj : p.1 ∉ T := fun h => hp (mem_union_left _ (mem_product.mpr ⟨h,mem_univ _⟩))
  simp only [T,mem_insert,not_or] at adj
  refine ⟨p,adj.2.2.2,adj.1,adj.2.1,adj.2.2.1,?_⟩
  intro h
  obtain ⟨q,_,eq⟩ := mem_image.mp h
  have a : q = w ∨ q = p := by
    have v : q ∈ key (w,p) := mem_of_subset (le_of_eq eq) (mem_insert_self _ _)
    simpa [key] using v
  apply hp
  apply mem_union_right
  rcases a with rfl|rfl
  · have e : p ∈ pair (target F P) q :=
      mem_of_subset (le_of_eq eq.symm) (mem_insert_of_mem (mem_singleton_self _))
    have ne : p ≠ q := fun h => adj.1 (congrArg Prod.fst h)
    exact mem_insert.mpr (Or.inl ((mem_insert.mp e).resolve_left ne |> mem_singleton.mp))
  have e : w ∈ pair (target F P) q :=
    mem_of_subset (le_of_eq eq.symm) (mem_insert_self _ _)
  have ne : w ≠ q := fun h => adj.1 (congrArg Prod.fst h.symm)
  have a := mem_singleton.mp ((mem_insert.mp e).resolve_left ne)
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,a.symm⟩)

theorem supply (size : A.card = 4) (won : bad F P = ∅) :
    Nonempty (Spare F P A) := by
  obtain ⟨b,hb⟩ : ∃ b, b ∉ A := by
    by_contra! all
    have eq : A = univ := eq_univ_iff_forall.mpr all
    rw [eq] at size
    exact (by decide +kernel : (univ : Finset Block).card ≠ 4) size
  let w : Port := (b,0)
  let c := F.colour (P none) (P (some w))
  have r : step F P c none = some w :=
    P.symm_apply_eq.mpr ((F.edge c _ _ (P.injective.ne (by simp))).mp rfl)
  obtain ⟨y,z,fy,fz,ay,az,ne,link⟩ := outside_pair F P A size w hb c
  obtain ⟨p,hp,pw,py,pz,safe⟩ := host F P A size won w y z
  exact ⟨⟨w,y,z,p,c,hb,fy,fz,hp,ay,az,ne,pw,py,pz,r,link,safe⟩⟩

end WildExchange.Double

/-! # Move the third triple into the host block -/

namespace WildExchange.Double
open WildFour Finset

variable {V C : Type*} {F : Factorization V C} {P : Layout V} {A : Finset Block}

namespace Spare
variable (D : Spare F P A) (R : Layout V)

def first : Move := (D.w,D.p)
def second : Move := (D.y,left D.p)
def last : Move := (D.z,right D.p)

def one := change R D.first
def two := change (D.one R) D.second
def three := change (D.two R) D.last

theorem out1 : outside A D.first := ⟨D.fw,D.fp⟩
theorem out2 : outside A D.second := ⟨D.fy,D.fp⟩
theorem out3 : outside A D.last := ⟨D.fz,D.fp⟩

def ready (P R : Layout V) (A : Finset Block) := ∀ i, i ∉ A → rests P R i

theorem one_placed (ok : ready P R A) : Placed P (D.one R) D.first := by
  refine ⟨D.pw.symm,fun q hq => ?_⟩
  have out : (go D.first q).1 ∉ A := by
    by_cases l : q = D.w
    · subst q
      simpa [go,first] using D.fp
    by_cases r : q = D.p
    · subst q
      simpa [go,first] using D.fw
    have a : q.1 ∉ A := by
      rcases hq with b|b
      · exact fun h => D.fw (b ▸ h)
      exact fun h => D.fp (b ▸ h)
    simpa [go,first,Equiv.swap_apply_def,l,r] using a
  apply Eq.trans _ (ok _ out (go D.first q) rfl)
  simp [one,change,go,Equiv.swap_apply_def,apply_ite some]

theorem first_static (ok : ready P R A) {i} (hi : i ∉ A)
    (none : ¬block D.first i) : rests P (D.one R) i := by
  intro p hp
  subst i
  exact (fixed_after _ _ p none).trans (ok _ hi _ rfl)

theorem third_closed (root : R none = P none) (ok : ready P R A) :
    frozen F (D.three R) D.p D.c := by
  have pl : D.p ≠ left D.p := (by decide +kernel : ∀ j : Port, j ≠ left j) _
  have pr : D.p ≠ right D.p := (by decide +kernel : ∀ j : Port, j ≠ right j) _
  have lr : left D.p ≠ right D.p := (by decide +kernel : ∀ j : Port, left j ≠ right j) _
  have x : D.three R (some D.p) = P (some D.w) := by
    have py : D.p ≠ D.y := fun e => by have a := congrArg Prod.fst e; exact D.py a
    have pz : D.p ≠ D.z := fun e => by have a := congrArg Prod.fst e; exact D.pz a
    simp [three,two,one,change,first,second,last,Equiv.swap_apply_def,pl,pr,py,pz,
      ok _ D.fw D.w rfl]
  have y : D.three R (some (left D.p)) = P (some D.y) := by
    have lz : left D.p ≠ D.z := fun e => by have a := congrArg Prod.fst e; exact D.pz a
    have yw : D.y ≠ D.w := fun e => D.wy (congrArg Prod.fst e.symm)
    have yp : D.y ≠ D.p := fun e => by have a := congrArg Prod.fst e.symm; exact D.py a
    simp [three,two,one,change,first,second,last,Equiv.swap_apply_def,lz,lr,yw,yp,
      ok _ D.fy D.y rfl]
  have z : D.three R (some (right D.p)) = P (some D.z) := by
    have zw : D.z ≠ D.w := fun e => D.wz (congrArg Prod.fst e.symm)
    have zp : D.z ≠ D.p := fun e => by have a := congrArg Prod.fst e.symm; exact D.pz a
    have zl : D.z ≠ left D.p := fun e => by have a := congrArg Prod.fst e.symm; exact D.pz a
    simp [three,two,one,change,first,second,last,Equiv.swap_apply_def,zl,zw,zp,
      Ne.symm D.yz,ok _ D.fz D.z rfl]
  constructor
  · apply (D.three R).symm_apply_eq.mpr
    rw [three,two,one,change_root,change_root,change_root,root]
    exact (P.symm_apply_eq.mp D.root).trans x.symm
  apply (D.three R).symm_apply_eq.mpr
  rw [y,z]
  exact P.symm_apply_eq.mp D.link
/-- Every donor retains a point of the same original triple,
including if y and z were taken from that same triple. -/
theorem survivors (ok : ready P R A) (i : Block) (h : i ∉ A) (d : i ≠ D.p.1) :
    ∃ q : Port, q.1 = i ∧ D.two R (some q) = P (some q) ∧ D.three R (some q) = P (some q) := by
  obtain ⟨q,r,a,b,c⟩ : ∃ q : Port, q.1 = i ∧ q ≠ D.w ∧ q ≠ D.y ∧ q ≠ D.z := by
    by_cases j : i = D.w.1
    · obtain ⟨q,u,v,_⟩ := unused i D.w D.w
      exact ⟨q,u,v,fun e => D.wy (j.symm.trans (u.symm.trans (congrArg Prod.fst e))),
        fun e => D.wz (j.symm.trans (u.symm.trans (congrArg Prod.fst e)))⟩
    obtain ⟨q,u,v,w⟩ := unused i D.y D.z
    exact ⟨q,u,fun e => j (u.symm.trans (congrArg Prod.fst e)),v,w⟩
  have no : q.1 ≠ D.p.1 := fun e => d (r.symm.trans e)
  have qp : q ≠ D.p := fun e => by have a := congrArg Prod.fst e; exact no a
  have ql : q ≠ left D.p := fun e => by have a := congrArg Prod.fst e; exact no a
  have qr : q ≠ right D.p := fun e => by have a := congrArg Prod.fst e; exact no a
  refine ⟨q,r,?_⟩
  simp [three,two,one,first,second,last,change,Equiv.swap_apply_def,a,b,c,qp,ql,qr,ok i h q r]

theorem donor_w (ok : ready P R A) :
    D.two R (some D.w) = P (some D.p) ∧ D.three R (some D.w) = P (some D.p) := by
  have a : D.w ≠ D.z := fun e => D.wz (congrArg Prod.fst e)
  have b : D.w ≠ D.y := fun e => D.wy (congrArg Prod.fst e)
  have l : D.w ≠ left D.p := fun e => by have a := congrArg Prod.fst e.symm; exact D.pw a
  have r : D.w ≠ right D.p := fun e => by have a := congrArg Prod.fst e.symm; exact D.pw a
  simp [three,two,one,first,second,last,change,Equiv.swap_apply_def,a,b,l,r,ok _ D.fp D.p rfl]

theorem donor_y (ok : ready P R A) :
    D.two R (some D.y) = P (some (left D.p)) ∧
    D.three R (some D.y) = P (some (left D.p)) := by
  have r : D.y ≠ right D.p := fun e => by have a := congrArg Prod.fst e.symm; exact D.py a
  have l : left D.p ≠ D.w := fun e => by have a := congrArg Prod.fst e; exact D.pw a
  have p : left D.p ≠ D.p := (by decide +kernel : ∀ j : Port, left j ≠ j) _
  simp [three,two,one,first,second,last,change,Equiv.swap_apply_def,D.yz,r,l,p,
    ok _ D.fp (left D.p) rfl]

theorem donor_z (ok : ready P R A) :
    D.three R (some D.z) = P (some (right D.p)) := by
  have w : right D.p ≠ D.w := fun e => by have a := congrArg Prod.fst e; exact D.pw a
  have y : right D.p ≠ D.y := fun e => by have a := congrArg Prod.fst e; exact D.py a
  have p : right D.p ≠ D.p := (by decide +kernel : ∀ j : Port, right j ≠ j) _
  have l : right D.p ≠ left D.p := (by decide +kernel : ∀ j : Port, right j ≠ left j) _
  simp [three,two,one,first,second,last,change,Equiv.swap_apply_def,w,y,p,l,
    ok _ D.fp (right D.p) rfl]

end Spare

end WildExchange.Double
