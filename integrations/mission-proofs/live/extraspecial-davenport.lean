import Definitions.Def_Prove2MeTernaryRealization

/- The split construction follows Volkmann and the realization argument in
   solved-conjectures/results/extraspecial-davenport/REALIZATION.md. Instead of
   identifying the augmentation ideal, we dualize the possible moves and
   polarize the resulting functions of constant second differences. -/
namespace TernaryConstruction
open Prove2MeTernaryRealization MvPolynomial
abbrev F := ZMod 3
variable {n : ℕ} {A : Set (Vec n)}

private def bits {m : ℕ} (s : Finset (Fin m)) : Vec m := fun i => if i ∈ s then 1 else 0

private lemma cube {m : ℕ} (p : MvPolynomial (Fin m) F) (h : p.totalDegree < m) :
    ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset, (-1 : F)^s.card * eval (bits s) p = 0 := by
  conv_lhs => arg 2; ext; rw [as_sum p, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v hv => ?_
  have small : v.support.card < m := by
    apply lt_of_le_of_lt _ ((le_totalDegree hv).trans_lt h)
    change _ ≤ ∑ i ∈ v.support, v i
    simpa using Finset.sum_le_sum (s := v.support) (f := fun _ => 1) (g := fun i => v i)
      (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  obtain ⟨i,hi⟩ : ∃ i, i ∉ v.support := by
    by_contra! ht
    have := Finset.card_le_card (show Finset.univ ⊆ v.support from fun i _ => ht i)
    simp at this
    omega
  rw [← Finset.insert_erase (Finset.mem_univ i), Finset.sum_powerset_insert (Finset.notMem_erase _ _)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s hs => ?_
  have his : i ∉ s := fun h' => Finset.notMem_erase _ _ (Finset.mem_powerset.mp hs h')
  have ev : eval (bits (insert i s)) (monomial v (coeff v p)) = eval (bits s) (monomial v (coeff v p)) := by
    rw [eval_monomial, eval_monomial]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hi hj
    simp [bits, hji]
  rw [ev, Finset.card_insert_of_notMem his, pow_succ]
  ring

private noncomputable def lin {m : ℕ} (f : Fin m → F) : MvPolynomial (Fin m) F :=
  ∑ i, C (f i) * X i

private lemma lin_degree {m : ℕ} (f : Fin m → F) : (lin f).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (totalDegree_mul _ _).trans (by simp)

private lemma lin_bits {m : ℕ} (f : Fin m → F) (s : Finset (Fin m)) :
    eval (bits s) (lin f) = ∑ i ∈ s, f i := by
  simp [lin, bits]

private lemma subst_degree {m : ℕ} (p : MvPolynomial (Fin n) F) (u : Fin m → Vec n) :
    (bind₁ (fun j => lin (fun i => u i j)) p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [as_sum p, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v hv => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hv)
  apply Finset.sum_le_sum
  intro j _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (v j) (lin_degree (fun i => u i j)))

private lemma subst_bits {m : ℕ} (p : MvPolynomial (Fin n) F) (u : Fin m → Vec n)
    (s : Finset (Fin m)) :
    eval (bits s) (bind₁ (fun j => lin (fun i => u i j)) p) = eval (∑ i ∈ s, u i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ ih jh => simp [ih, jh]
  | mul_X _ i ih => simp [ih, lin_bits, Finset.sum_apply]

private theorem necessary (ha : realizable A) : ¬ separableByQuadratic A := by
  rintro ⟨p, hp, ho, hv⟩
  obtain ⟨k,u,q,h⟩ := ha
  let P := bind₁ (fun j => lin (fun i => u i j)) p
  let Q := fun j => 1 - (lin (fun i => q i j))^2
  have bd : (P * ∏ j, Q j).totalDegree < 2*k+3 := by
    have hP := (subst_degree p u).trans hp
    have hQ : (∏ j, Q j).totalDegree ≤ k * 2 := by
      apply (totalDegree_finsetProd _ _).trans
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (Q j).totalDegree) 2 (by
        intro j _
        refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (lin_degree _)))
    exact lt_of_le_of_lt ((totalDegree_mul _ _).trans (Nat.add_le_add hP hQ)) (by omega)
  have eq := cube _ bd
  rw [Finset.sum_eq_single ∅] at eq
  · simp at ho
    simp [P, Q, subst_bits, lin_bits, ho] at eq
  · intro s _ hs
    rw [map_mul, map_prod]
    by_cases hz : ∑ i ∈ s, q i = 0
    · rw [show eval (bits s) P = 0 by exact (subst_bits p u s).trans (hv _ (h s (Finset.nonempty_iff_ne_empty.mpr hs) hz))]
      simp
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
    simp only [Finset.sum_apply, Pi.zero_apply] at hj
    have sq : ∀ x : F, x ≠ 0 → 1 - x^2 = 0 := by decide
    have eq0 : ∏ j, eval (bits s) (Q j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simpa [Q, lin_bits] using sq _ hj
    rw [eq0, mul_zero, mul_zero]
  · simp

private lemma triple (a : F) : a+a+a = 0 := by revert a; decide

private lemma tripleV (a : Vec n) : a+a+a = 0 := by
  ext i
  exact triple (a i)

private lemma decompose {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → F) :
    ∑ i, x i • (Pi.single i 1 : ι → F) = x := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma expand (f : Vec n → F) (hf : ∀ x y, f (x+y) = f x + f y) (x : Vec n) :
    ∑ i, f (Pi.single i 1) * x i = f x := by
  let g : Vec n →+ F := ⟨⟨f, by simpa using (hf 0 0).symm⟩, hf⟩
  let L := g.toZModLinearMap 3
  have e := congrArg L (decompose x)
  rw [map_sum] at e
  simp only [map_smul, smul_eq_mul] at e
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans e

private lemma linear_eval (f : Vec n → F) (hf : ∀ x y, f (x+y) = f x + f y) (x : Vec n) :
    eval x (lin fun i => f (Pi.single i 1)) = f x := by
  simpa [lin] using expand f hf x

private lemma quadratic (f : Vec n → F)
    (h : ∀ a b d, f a + f (a+d) + f (a-d) = f b + f (b+d) + f (b-d)) :
    ∃ p : MvPolynomial (Fin n) F, p.totalDegree ≤ 2 ∧ ∀ x, eval x p = f x := by
  let B := fun x y => f (x+y) - f x - f y + f 0
  have sym (x y) : B x y = B y x := by unfold B; rw [add_comm x y]; ring
  have he (z x y) : B z x + B z (x+y) + B z (x-y) = 0 := by
    unfold B
    rw [← add_assoc z x y, ← add_sub_assoc]
    linear_combination h (z+x) x y - triple (f z) + triple (f 0)
  have add (z x y) : B z (x+y) = B z x + B z y := by
    have neg := he z 0 (x-y)
    have hz : B z 0 = 0 := by simp [B]
    rw [hz, zero_add, zero_add, zero_sub, neg_sub] at neg
    have e := he z y x
    rw [add_comm y x] at e
    linear_combination -(he z x y) - e + neg + triple (B z (x+y))
  have add' (z x y) : B (x+y) z = B x z + B y z := by rw [sym, add, sym z x, sym z y]
  let g := fun x => f x + B x x - f 0
  have hg (x y) : g (x+y) = g x + g y := by
    unfold g
    rw [add, add', add', sym y x]
    have hxy : B x y = f (x+y) - f x - f y + f 0 := rfl
    linear_combination triple (B x y) - hxy
  let Q := ∑ i, lin (fun j => B (Pi.single i 1) (Pi.single j 1)) * X i
  refine ⟨C (f 0) + lin (fun i => g (Pi.single i 1)) - Q, ?_, ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (by simp) ((lin_degree _).trans (by decide)))) ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (lin_degree _) (show (X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 by simp))
  · intro x
    have hQ : eval x Q = B x x := by
      unfold Q
      rw [map_sum, ← expand (fun y => B y x) (add' x) x]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_X, linear_eval _ (add _)]
    rw [map_sub, map_add, eval_C, linear_eval _ hg, hQ]
    unfold g
    ring

private lemma nonsep (h : ¬ separableByQuadratic A) (f : Vec n → F)
    (hz : ∀ a ∈ A, f a = 0)
    (hd : ∀ a b d, f a + f (a+d) + f (a-d) = f b + f (b+d) + f (b-d)) : f 0 = 0 := by
  by_contra hf
  obtain ⟨p,hp,he⟩ := quadratic f hd
  apply h
  refine ⟨C (f 0)⁻¹ * p, (totalDegree_mul _ _).trans (by simpa using hp), ?_, ?_⟩
  · rw [map_mul, eval_C, he, inv_mul_cancel₀ hf]
  · intro a ha
    rw [map_mul, eval_C, he, hz a ha, mul_zero]

-- Keep separate multisets of positive and negative occurrences. A split
-- doubles the selected occurrences and exchanges their signs.
private inductive Reach : Multiset (Vec n) → Multiset (Vec n) → Prop
  | init : Reach {0,0,0} {0,0,0,0}
  | step {p q : Multiset (Vec n)} {a b : Vec n} (d : Vec n) : Reach (a ::ₘ p) (b ::ₘ q) →
      Reach ((b+d) ::ₘ (b-d) ::ₘ p) ((a+d) ::ₘ (a-d) ::ₘ q)

private def Good (A : Set (Vec n)) (p : Multiset (Vec n)) := ∀ x ∈ p, x ∈ A

private def Clean (A : Set (Vec n)) (a : Vec n) : Prop :=
  ∀ p q, Reach (a ::ₘ p) (a ::ₘ q) →
    ∃ u v, Good A u ∧ Good A v ∧ Reach (u+p) (v+q)

private lemma clean_base {a : Vec n} (ha : a ∈ A) : Clean A a := by
  intro p q hr
  exact ⟨{a}, {a}, by simpa [Good], by simpa [Good], by simpa using hr⟩

private lemma clean_mid {x y : Vec n} (hx : Clean A x) (hy : Clean A y) : Clean A (-(x+y)) := by
  intro p q hr
  have h := Reach.step (x - (-(x+y))) hr
  rw [add_sub_cancel, show -(x+y) - (x - -(x+y)) = y by
    linear_combination (norm := abel) -tripleV x - tripleV y] at h
  obtain ⟨u,v,hu,hv,hr'⟩ := hx _ _ h
  rw [Multiset.add_cons, Multiset.add_cons] at hr'
  obtain ⟨w,z,hw,hz,hr''⟩ := hy _ _ hr'
  exact ⟨w+u,z+v,by simp [Good] at *; grind,by simp [Good] at *; grind,
    by rwa [add_assoc, add_assoc]⟩

private lemma shift_mid {b x y : Vec n} (hx : Clean A (x+b)) (hy : Clean A (y+b)) :
    Clean A (-(x+y)+b) := by
  rw [show -(x+y)+b = -(x+b+(y+b)) by linear_combination (norm := abel) tripleV b]
  exact clean_mid hx hy

private def space {b : Vec n} (hb : Clean A (b : Vec n)) : Submodule F (Vec n) where
  carrier := {x | Clean A (x+b)}
  zero_mem' := by simpa
  add_mem' := by
    intro x y hx hy
    have h0 : Clean A (0+b) := by simpa
    simpa using (shift_mid (shift_mid (x := x) (y := y) hx hy) h0)
  smul_mem' := by
    intro r x hx
    change Clean A (r • x + b)
    rcases (show ∀ t : F, t = 0 ∨ t = 1 ∨ t = -1 by decide) r with rfl|rfl|rfl
    · simpa
    · simpa using (show Clean A (x+b) from hx)
    · have h0 : Clean A (0+b) := by simpa
      simpa using (shift_mid (x := x) hx h0)

private lemma clean_zero (h : ¬ separableByQuadratic A) : Clean A 0 := by
  have hn : A.Nonempty := by
    by_contra hn
    apply h
    exact ⟨1, by simp, by simp, fun a ha => (hn ⟨a,ha⟩).elim⟩
  obtain ⟨b,hb⟩ := hn
  let W := space (clean_base hb)
  suffices b ∈ W by
    have h' : Clean A (-b+b) := W.neg_mem this
    simpa using h'
  by_contra hn
  obtain ⟨L,hL,hW⟩ := Submodule.exists_le_ker_of_notMem hn
  apply hL
  have hz := nonsep h (fun x => L (x-b)) (by
    intro a ha
    exact hW (show Clean A (a-b+b) by simpa using clean_base ha)) (by
    intro x y d
    simp only [map_sub, map_add]
    linear_combination triple (L x) - triple (L y))
  simpa using hz

private abbrev Charge (n : ℕ) := Vec n → F
private def atom (a : Vec n) : Charge n := Pi.single a 1
private def mass (p q : Multiset (Vec n)) : Charge n := (p.map atom).sum - (q.map atom).sum
private def move (a b d : Vec n) : Charge n :=
  (atom b + atom (b+d) + atom (b-d)) - (atom a + atom (a+d) + atom (a-d))

private def ready (W : Submodule F (Vec n)) (p q : Multiset (Vec n)) :=
  Good (W : Set (Vec n)) p ∧ Good (W : Set (Vec n)) q ∧ Reach (0 ::ₘ p) (0 ::ₘ q)

private def possible (W : Submodule F (Vec n)) (A : Set (Vec n)) (v : Charge n) :=
  ∀ p q, ready W p q → ∃ p' q', ready W p' q' ∧
    ∀ x ∉ A, mass p' q' x = mass p q x + v x

private def changes (W : Submodule F (Vec n)) (A : Set (Vec n)) : Submodule F (Charge n) := by
  have za : possible W A 0 := fun p q h => ⟨p,q,h,by simp⟩
  have aa {v w : Charge n} (hv : possible W A v) (hw : possible W A w) : possible W A (v+w) := by
    intro p q h
    obtain ⟨s,t,hs,he⟩ := hv p q h
    obtain ⟨u,z,hu,hf⟩ := hw s t hs
    exact ⟨u,z,hu,fun x hx => by rw [hf x hx, he x hx, Pi.add_apply, add_assoc]⟩
  refine ⟨⟨⟨{v | possible W A v}, ?_⟩, za⟩, ?_⟩
  · exact fun hv hw => aa hv hw
  · intro r v hv
    change possible W A (r • v)
    rcases (show ∀ t : F, t = 0 ∨ t = 1 ∨ t = 2 by decide) r with rfl|rfl|rfl
    · rwa [zero_smul]
    · rwa [one_smul]
    · rw [two_smul]; exact aa hv hv

-- A reserved pair at zero supplies arbitrary extra pairs without changing
-- the signed counts. Work in the subspace of cleanable labels.
private lemma cAdd (x : Vec n) (p : Multiset (Vec n)) : x ::ₘ p = {x} + p := by simp

private lemma spawn {p q : Multiset (Vec n)} (x : Vec n) (h : Reach (0 ::ₘ p) (0 ::ₘ q)) :
    Reach (0 ::ₘ x ::ₘ -x ::ₘ p) (0 ::ₘ x ::ₘ -x ::ₘ q) := by
  have h' : Reach (0 ::ₘ 0 ::ₘ p) (0 ::ₘ 0 ::ₘ q) := by simpa using Reach.step 0 h
  simpa only [zero_add, add_zero, zero_sub, cAdd, add_comm, add_left_comm, add_assoc]
    using Reach.step x h'

private lemma moving (W : Submodule F (Vec n)) (a b d : Vec n) (ha : a ∈ W) (hb : b ∈ W)
    (hd : d ∈ W) : move a b d ∈ changes W A := by
  intro p q h
  obtain ⟨hp,hq,hr⟩ := h
  let s := -b ::ₘ b ::ₘ -a ::ₘ p
  let t := -a ::ₘ a ::ₘ -b ::ₘ q
  have H : Reach (a ::ₘ 0 ::ₘ s) (b ::ₘ 0 ::ₘ t) := by
    simpa only [s, t, cAdd, add_comm, add_left_comm, add_assoc] using spawn b (spawn a hr)
  refine ⟨(b+d) ::ₘ (b-d) ::ₘ s, (a+d) ::ₘ (a-d) ::ₘ t, ⟨?_,?_,?_⟩,?_⟩
  · simp [s, Good, ha, hb, W.add_mem hb hd, W.sub_mem hb hd]; exact hp
  · simp [t, Good, ha, hb, W.add_mem ha hd, W.sub_mem ha hd]; exact hq
  · simpa only [cAdd, add_comm, add_left_comm, add_assoc] using Reach.step d H
  · intro x _
    simp only [mass, move, s, t, Multiset.map_cons, Multiset.sum_cons, Pi.sub_apply, Pi.add_apply]
    abel

private lemma attainable (h : ¬ separableByQuadratic A) (W : Submodule F (Vec n))
    (hw : A ⊆ W) : atom (0 : Vec n) ∈ changes W A := by
  by_contra hn
  obtain ⟨L,hL,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨V,hV⟩ := W.exists_isCompl
  let π := W.subtype.comp (W.projectionOnto V hV)
  have hz := nonsep h (fun a => L (atom (π a))) (by
    intro a ha
    have he : π a = a := congrArg W.subtype (Submodule.projectionOnto_apply_left hV ⟨a,hw ha⟩)
    rw [he]
    apply hk
    intro p q hr
    refine ⟨p,q,hr,?_⟩
    intro x hx
    have hxa : x ≠ a := by rintro rfl; contradiction
    simp [atom, hxa]) (by
    intro a b d
    have hs (x : Vec n) : π x ∈ W := (W.projectionOnto V hV x).property
    have he : L (move (π b) (π a) (π d)) = 0 := hk (moving W _ _ _ (hs b) (hs a) (hs d))
    simpa only [move, map_add, map_sub, sub_eq_zero] using he)
  exact hL (by simpa using hz)

-- Clear retains a reserved zero pair, so cleaning disjoint submultisets
-- composes. On each forbidden label we remove pairs and excess triples.
private def Clear (A : Set (Vec n)) (p q : Multiset (Vec n)) :=
  ∀ r s, Reach (0 ::ₘ (p+r)) (0 ::ₘ (q+s)) →
    ∃ u v, Good A u ∧ Good A v ∧ Reach (0 ::ₘ (u+r)) (0 ::ₘ (v+s))

private lemma Clear.add {p q r s : Multiset (Vec n)} (h : Clear A p q) (k : Clear A r s) :
    Clear A (p+r) (q+s) := by
  intro t z hr
  rw [add_assoc, add_assoc] at hr
  obtain ⟨u,v,hu,hv,hr'⟩ := h _ _ hr
  rw [add_left_comm u, add_left_comm v] at hr'
  obtain ⟨w,y,hw,hy,hr''⟩ := k _ _ hr'
  exact ⟨w+u,y+v,by simp [Good] at *; grind,by simp [Good] at *; grind,by rwa [add_assoc,add_assoc]⟩

private lemma Clear.good {p q : Multiset (Vec n)} (hp : Good A p) (hq : Good A q) : Clear A p q :=
  fun _ _ hr => ⟨_,_,hp,hq,hr⟩

private lemma Clean.clear {x : Vec n} (hx : Clean A x) : Clear A {x} {x} := by
  intro r s hr
  obtain ⟨u,v,hu,hv,hr'⟩ := hx (0 ::ₘ r) (0 ::ₘ s) (by
    simpa only [cAdd, add_comm, add_left_comm, add_assoc] using hr)
  exact ⟨_,_,hu,hv,by simpa only [Multiset.add_cons] using hr'⟩

private lemma Clear.step {p q : Multiset (Vec n)} {x y : Vec n}
    (h : Clear A (y ::ₘ y ::ₘ p) (x ::ₘ x ::ₘ q)) : Clear A (x ::ₘ p) (y ::ₘ q) := by
  intro r s hr
  apply h
  have hh : Reach (x ::ₘ 0 ::ₘ (p+r)) (y ::ₘ 0 ::ₘ (q+s)) := by
    simpa only [cAdd, add_comm, add_left_comm, add_assoc] using hr
  simpa only [cAdd, add_zero, sub_zero, add_comm, add_left_comm, add_assoc] using Reach.step 0 hh

private lemma Clear.spare {p q : Multiset (Vec n)} {b : Vec n}
    (h : Clear A (b ::ₘ -b ::ₘ p) (b ::ₘ -b ::ₘ q)) : Clear A p q := by
  intro r s hr
  apply h
  simpa only [Multiset.cons_add] using spawn b hr

private lemma triples {b x : Vec n} (hb : b ∈ A) (hb' : Clean A (-b)) (hx : Clean A x) :
    Clear A {x,x,x} 0 ∧ Clear A 0 {x,x,x} := by
  have g : Clear A {b,b,b} 0 := Clear.good (by simpa [Good]) (by simp [Good])
  have g' : Clear A 0 {b,b,b} := Clear.good (by simp [Good]) (by simpa [Good])
  have t := (hx.clear.add hx.clear).add hb'.clear
  constructor
  · apply Clear.spare (b := b)
    have e : Clear A (x ::ₘ x ::ₘ x ::ₘ b ::ₘ -b ::ₘ 0) (b ::ₘ -b ::ₘ 0) := by
      apply Clear.step
      simpa only [Multiset.insert_eq_cons, cAdd, add_zero, zero_add, add_comm, add_left_comm, add_assoc] using g.add t
    simpa only [Multiset.insert_eq_cons, cAdd, add_zero, zero_add, add_comm, add_left_comm, add_assoc] using e
  · apply Clear.spare (b := b)
    have e : Clear A (b ::ₘ -b ::ₘ 0) (x ::ₘ x ::ₘ x ::ₘ b ::ₘ -b ::ₘ 0) := by
      apply Clear.step
      simpa only [Multiset.insert_eq_cons, cAdd, add_zero, zero_add, add_comm, add_left_comm, add_assoc] using g'.add t
    simpa only [Multiset.insert_eq_cons, cAdd, add_zero, zero_add, add_comm, add_left_comm, add_assoc] using e

private lemma mass_eval (p q : Multiset (Vec n)) (x : Vec n) :
    mass p q x = (p.count x : F) - (q.count x : F) := by
  have aux (s : Multiset (Vec n)) : (s.map atom).sum x = (s.count x : F) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons y s ih =>
      by_cases he : x = y
      · subst y; simp [atom, ih, add_comm]
      · simp [atom, he, Multiset.count_cons_of_ne, ih]
  rw [mass, Pi.sub_apply, aux, aux]

private lemma removable (p q : Multiset (Vec n)) (x : Vec n) (hx : x ∈ p)
    (he : (p.count x : F) = (q.count x : F)) :
    (∃ u v, p = x ::ₘ u ∧ q = x ::ₘ v) ∨ (∃ u, p = {x,x,x} + u) := by
  by_cases h : x ∈ q
  · obtain ⟨u,hu⟩ := Multiset.exists_cons_of_mem hx
    obtain ⟨v,hv⟩ := Multiset.exists_cons_of_mem h
    exact Or.inl ⟨_,_,hu,hv⟩
  rw [Multiset.count_eq_zero.mpr h, Nat.cast_zero] at he
  have h3 := Nat.le_of_dvd (Multiset.count_pos.mpr hx) ((ZMod.natCast_eq_zero_iff _ _).mp he)
  obtain ⟨u,hu⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp h3)
  right
  exact ⟨u, by simpa [Multiset.replicate_succ] using hu⟩

private lemma cleanup (b : Vec n) (hb : b ∈ A) (hneg : Clean A (-b))
    (p q : Multiset (Vec n)) (hp : ∀ x ∈ p, Clean A x) (hq : ∀ x ∈ q, Clean A x)
    (hm : ∀ x ∉ A, mass p q x = 0) : Clear A p q := by
  by_cases hg : Good A p ∧ Good A q
  · exact Clear.good hg.1 hg.2
  have aux (r s u v : Multiset (Vec n)) (eqp : p = r + u) (eqq : q = s + v)
      (hr : Clear A r s) (hsize : 0 < r.card + s.card) (he : mass r s = 0) : Clear A p q := by
    subst p q
    have hu := fun x (hx : x ∈ u) => hp x (Multiset.mem_add.mpr (Or.inr hx))
    have hv := fun x (hx : x ∈ v) => hq x (Multiset.mem_add.mpr (Or.inr hx))
    apply hr.add
    apply cleanup b hb hneg u v hu hv
    intro x hx
    have e : mass (r+u) (s+v) = mass r s + mass u v := by simp [mass]; abel
    simpa only [e, he, zero_add] using hm x hx
  simp only [Good, not_and_or, not_forall, exists_prop] at hg
  rcases hg with ⟨x,hx,ha⟩ | ⟨x,hx,ha⟩
  · have hh := hm x ha
    rw [mass_eval, sub_eq_zero] at hh
    rcases removable p q x hx hh with ⟨u,v,hu,hv⟩ | ⟨u,hu⟩
    · exact aux {x} {x} u v (by simpa using hu) (by simpa using hv) (hp x hx).clear (by simp) (by simp [mass])
    · exact aux {x,x,x} 0 u q hu (by simp) (triples hb hneg (hp x hx)).1 (by simp)
        (by simp [mass, ← add_assoc]; ext i; exact triple _)
  · have hh := hm x ha
    rw [mass_eval, sub_eq_zero] at hh
    rcases removable q p x hx hh.symm with ⟨u,v,hu,hv⟩ | ⟨u,hu⟩
    · exact aux {x} {x} v u (by simpa using hv) (by simpa using hu) (hq x hx).clear (by simp) (by simp [mass])
    · exact aux 0 {x,x,x} p u (by simp) hu (triples hb hneg (hq x hx)).2 (by simp)
        (by simp [mass, ← add_assoc]; ext i; exact triple _)
termination_by p.card + q.card
decreasing_by
  rw [eqp,eqq,Multiset.card_add,Multiset.card_add]
  omega

private lemma reach_good (h : ¬ separableByQuadratic A) :
    ∃ p q, Reach p q ∧ Good A p ∧ Good A q := by
  have z := clean_zero h
  let W := space z
  have hw : A ⊆ W := fun a ha => show Clean A (a+0) by simpa using clean_base ha
  have hw' (x : Vec n) (hx : x ∈ W) : Clean A x := by simpa using (show Clean A (x+0) from hx)
  have hn : A.Nonempty := by
    by_contra hn
    exact h ⟨1,by simp,by simp,fun a ha => (hn ⟨a,ha⟩).elim⟩
  obtain ⟨b,hb⟩ := hn
  have hd : ready W {0,0} {0,0,0} := ⟨by simp [Good],by simp [Good],Reach.init⟩
  have hc : possible W A (atom 0) := attainable h W hw
  obtain ⟨p,q,⟨hp,hq,hr⟩,he⟩ := hc _ _ hd
  have hm (x) (hx : x ∉ A) : mass p q x = 0 := by
    rw [he x hx]
    simp [mass]
  have hf := cleanup b hb (hw' _ (W.neg_mem (hw hb))) p q
    (fun x hx => hw' _ (hp x hx)) (fun x hx => hw' _ (hq x hx)) hm
  obtain ⟨r,s,hr',hs',he'⟩ := hf 0 0 (by simpa)
  obtain ⟨u,v,hu,hv,he''⟩ := z r s (by simpa using he')
  exact ⟨_,_,he'',by simp [Good] at *; grind,by simp [Good] at *; grind⟩

-- Implement a split by appending two Boolean coordinates. The two sets
-- of signed points cover all nonzero Boolean solutions of the equations E.
variable {m k : ℕ}
private abbrev Form (m : ℕ) := Vec m →+ F
private def Boolean (x : Vec m) := ∀ i, x i = 0 ∨ x i = 1

private def Isol (P Q : Finset (Vec m)) (x y : Vec m) :=
  ∃ f : Form m, ∀ z, z ∈ P ∨ z ∈ Q → (f z = 1 ↔ z = x ∨ z = y)

private structure Valid (P Q : Finset (Vec m)) (E : Vec m →+ Vec k) : Prop where
  dis : ∀ x ∈ P, x ∉ Q
  bit : ∀ z, z ∈ P ∨ z ∈ Q → Boolean z
  cover : ∀ z, Boolean z → z ≠ 0 → E z = 0 → z ∈ P ∨ z ∈ Q
  iso : ∀ x ∈ P, ∀ y ∈ Q, Isol P Q x y

private def Model (p q : Multiset (Vec n)) :=
  ∃ (m k : ℕ) (_ : m = 2*k+3) (P Q : Finset (Vec m)) (E : Vec m →+ Vec k)
    (U : Vec m →+ Vec n), Valid P Q E ∧ P.val.map U = p ∧ Q.val.map U = q

private def pos : Finset (Vec 3) := {![1,1,0], ![1,0,1], ![0,1,1]}
private def neg : Finset (Vec 3) := {![0,0,1], ![0,1,0], ![1,0,0], ![1,1,1]}
private def test3 (a b c : F) : Form 3 where
  toFun x := a*x 0 + b*x 1 + c*x 2
  map_zero' := by simp
  map_add' := by intros; simp; ring

private lemma initial : Model (n := n) {0,0,0} {0,0,0,0} := by
  refine ⟨3, 0, rfl, pos, neg, 0, 0, ⟨?_,?_,?_,?_⟩, ?_, ?_⟩
  · decide
  · unfold Boolean; decide
  · intro z hz hn _
    have e : z = ![z 0, z 1, z 2] := by ext i; fin_cases i <;> rfl
    rw [e] at hn ⊢
    rcases hz 0 with h|h <;> rcases hz 1 with h'|h' <;> rcases hz 2 with h''|h'' <;>
      rw [h,h',h''] at hn ⊢ <;> first | decide | exact (hn (by decide)).elim
  · intro x hx y hy
    simp only [pos, neg, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl
    · exact ⟨test3 2 2 1, by decide⟩
    · exact ⟨test3 0 1 2, by decide⟩
    · exact ⟨test3 1 0 2, by decide⟩
    · exact ⟨test3 2 2 0, by decide⟩
    · exact ⟨test3 0 2 1, by decide⟩
    · exact ⟨test3 2 1 2, by decide⟩
    · exact ⟨test3 1 2 0, by decide⟩
    · exact ⟨test3 2 0 2, by decide⟩
    · exact ⟨test3 2 0 1, by decide⟩
    · exact ⟨test3 2 1 0, by decide⟩
    · exact ⟨test3 1 2 2, by decide⟩
    · exact ⟨test3 0 2 2, by decide⟩
  · change pos.val.map (Function.const (Vec 3) (0 : Vec n)) = _
    rw [Multiset.map_const, show pos.val.card = 3 by decide]; rfl
  · change neg.val.map (Function.const (Vec 3) (0 : Vec n)) = _
    rw [Multiset.map_const, show neg.val.card = 4 by decide]; rfl

private def tail2 (w : Vec (m+2)) : Vec m := fun i => w i.succ.succ
private def join (x : Vec m) (a b : F) : Vec (m+2) := Fin.cons a (Fin.cons b x)
private def delta (w : Vec (m+2)) : F := w 0 - w 1

@[simp] private lemma tj (x : Vec m) (a b : F) : tail2 (join x a b) = x := by
  ext; simp [join, tail2]
@[simp] private lemma dj (x : Vec m) (a b : F) : delta (join x a b) = a-b := by
  change join x a b 0 - join x a b (Fin.succ 0) = _
  simp [join]
private lemma jt (w : Vec (m+2)) : join (tail2 w) (w 0) (w 1) = w := by
  ext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp [join,tail2]

private def diag (f : Form m) : Vec m ↪ Vec (m+2) where
  toFun x := join x (-f x) (-f x)
  inj' := by intro a b h; simpa using congrArg tail2 h

private def liftForm (g : Form m) (a : F) : Form (m+2) where
  toFun w := g (tail2 w) + a * delta w
  map_zero' := by simp [show tail2 (0 : Vec (m+2)) = 0 from rfl, delta]
  map_add' x y := by
    rw [show tail2 (x+y) = tail2 x + tail2 y from rfl, map_add]; simp [delta]; ring

private def liftE (E : Vec m →+ Vec k) (f : Form m) : Vec (m+2) →+ Vec (k+1) where
  toFun w := Fin.cons (w 0 + w 1 - f (tail2 w)) (E (tail2 w))
  map_zero' := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [show tail2 (0 : Vec (m+2)) = 0 from rfl]
  map_add' x y := by
    rw [show tail2 (x+y) = tail2 x + tail2 y from rfl, map_add, map_add]
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp; ring

private def liftU (U : Vec m →+ Vec n) (d : Vec n) : Vec (m+2) →+ Vec n where
  toFun w := U (tail2 w) + delta w • d
  map_zero' := by simp [show tail2 (0 : Vec (m+2)) = 0 from rfl, delta]
  map_add' x y := by
    rw [show tail2 (x+y) = tail2 x + tail2 y from rfl, map_add]
    rw [show delta (x+y) = delta x + delta y by simp [delta]; ring, add_smul]
    abel

private def plus (x : Vec m) := join x 1 0
private def minus (x : Vec m) := join x 0 1
@[simp] private lemma tp (x : Vec m) : tail2 (plus x) = x := tj _ _ _
@[simp] private lemma tm (x : Vec m) : tail2 (minus x) = x := tj _ _ _
@[simp] private lemma td (f : Form m) (x : Vec m) : tail2 (diag f x) = x := tj _ _ _
@[simp] private lemma dp (x : Vec m) : delta (plus x) = 1 := by simp [plus]
@[simp] private lemma dm (x : Vec m) : delta (minus x) = -1 := by simp [minus]
@[simp] private lemma dd (f : Form m) (x : Vec m) : delta (diag f x) = 0 := by
  change delta (join x _ _) = 0
  simp
private lemma pm (x y : Vec m) : plus x ≠ minus y := fun h =>
  (show (1:F) ≠ -1 by decide) (by simpa using congrArg delta h)
private lemma pd (x y : Vec m) (f : Form m) : plus x ≠ diag f y := fun h =>
  one_ne_zero (by simpa using congrArg delta h : (1:F) = 0)
private lemma md (x y : Vec m) (f : Form m) : minus x ≠ diag f y := by
  intro h; simpa using congrArg delta h

private def grow (P : Finset (Vec m)) (x y : Vec m) (f : Form m) : Finset (Vec (m+2)) :=
  let R := (P.erase x).map (diag f)
  let S := R.cons (minus y) (by
    intro h; obtain ⟨z,_,hz⟩ := Finset.mem_map.mp h; exact md y z f hz.symm)
  S.cons (plus y) (by
    intro h; rcases Finset.mem_cons.mp h with h|h
    · exact pm _ _ h
    · obtain ⟨z,_,hz⟩ := Finset.mem_map.mp h; exact pd y z f hz.symm)

private lemma memGrow {P : Finset (Vec m)} {x y : Vec m} {f : Form m} {w : Vec (m+2)} :
    w ∈ grow P x y f ↔ w = plus y ∨ w = minus y ∨ ∃ z, z ≠ x ∧ z ∈ P ∧ w = diag f z := by
  simp only [grow, Finset.mem_cons, Finset.mem_map, Finset.mem_erase, and_assoc, eq_comm]

private lemma grow_val (P : Finset (Vec m)) (x y : Vec m) (f : Form m) (U : Vec m →+ Vec n) (d : Vec n) :
    (grow P x y f).val.map (liftU U d) = (U y+d) ::ₘ (U y-d) ::ₘ (P.erase x).val.map U := by
  simp only [grow, Finset.cons_val, Finset.map_val, Multiset.map_cons, Multiset.map_map]
  simp [liftU,sub_eq_add_neg,Function.comp_def]

-- The new difference coordinate vanishes on every unsplit point.
-- The two children of each parent have differences 1 and -1.
variable {P Q : Finset (Vec m)} {x y : Vec m} {f : Form m}

private lemma lift_iso (r s : Vec (m+2)) (g : Form m) (a : F)
    (h0 : ∀ z, (z ∈ P ∨ z ∈ Q) → z ≠ x → z ≠ y →
      (g z = 1 ↔ diag f z = r ∨ diag f z = s))
    (hp : ∀ z, z = x ∨ z = y → (g z + a = 1 ↔ plus z = r ∨ plus z = s))
    (hm : ∀ z, z = x ∨ z = y → (g z - a = 1 ↔ minus z = r ∨ minus z = s))
    (hx : x ∈ P) (hy : y ∈ Q) (hd : ∀ z ∈ P, z ∉ Q) :
    Isol (grow P x y f) (grow Q y x f) r s := by
  refine ⟨liftForm g a, ?_⟩
  intro w hw
  simp only [memGrow] at hw
  rcases hw with (rfl | rfl | ⟨z,hz,hz',rfl⟩) | (rfl | rfl | ⟨z,hz,hz',rfl⟩)
  · simpa [liftForm] using hp y (.inr rfl)
  · simpa [liftForm, sub_eq_add_neg] using hm y (.inr rfl)
  · simpa [liftForm] using h0 z (.inl hz') hz (by rintro rfl; exact hd _ hz' hy)
  · simpa [liftForm] using hp x (.inl rfl)
  · simpa [liftForm, sub_eq_add_neg] using hm x (.inl rfl)
  · simpa [liftForm] using h0 z (.inr hz') (by rintro rfl; exact hd _ hx hz') hz

@[simp] private lemma plus_eq {z w : Vec m} : plus z = plus w ↔ z = w :=
  ⟨fun h => by simpa using congrArg tail2 h, congrArg plus⟩
@[simp] private lemma minus_eq {z w : Vec m} : minus z = minus w ↔ z = w :=
  ⟨fun h => by simpa using congrArg tail2 h, congrArg minus⟩
attribute [local simp] pm pd md
private lemma mp (x y : Vec m) : minus x ≠ plus y := (pm _ _).symm
private lemma dplus (x y : Vec m) (g : Form m) : diag g x ≠ plus y := (pd _ _ _).symm
private lemma dminus (x y : Vec m) (g : Form m) : diag g x ≠ minus y := (md _ _ _).symm
attribute [local simp] mp dplus dminus

private lemma mixed (r : Vec m) (g : Form m) (hx : x ∈ P) (hy : y ∈ Q)
    (hd : ∀ z ∈ P, z ∉ Q) (hg : ∀ z, (z ∈ P ∨ z ∈ Q) → (g z = 1 ↔ z = r ∨ z = y))
    (hr : r ≠ x) :
    Isol (grow P x y f) (grow Q y x f) (diag f r) (plus x) ∧
    Isol (grow P x y f) (grow Q y x f) (diag f r) (minus x) := by
  have hxy : x ≠ y := by rintro rfl; exact hd _ hx hy
  have gy : g y = 1 := (hg y (.inr hy)).mpr (.inr rfl)
  have gx : g x ≠ 1 := fun h => ((hg x (.inl hx)).mp h).elim hr.symm hxy
  have e := (show ∀ t : F, t ≠ 1 → t - (1-t) ≠ 1 ∧ 1+(1-t) ≠ 1 ∧ 1-(1-t) ≠ 1 by decide) _ gx
  constructor
  · refine lift_iso _ _ g (1-g x) ?_ ?_ ?_ hx hy hd
    · intro z hz _ hzy; simp [hg z hz, hzy]
    · rintro z (rfl|rfl) <;> simp only [gy, plus_eq, pd, false_or, add_sub_cancel, e.2.1, Ne.symm hxy]
    · rintro z (rfl|rfl) <;> simp [gy, e.1, gx]
  · refine lift_iso _ _ g (-(1-g x)) ?_ ?_ ?_ hx hy hd
    · intro z hz _ hzy; simp [hg z hz, hzy]
    · rintro z (rfl|rfl) <;> simp only [← sub_eq_add_neg, gy, pm, pd, or_self, iff_false] <;> first | exact e.1 | exact e.2.2
    · rintro z (rfl|rfl) <;> simp only [gy, minus_eq, md, false_or, sub_neg_eq_add, add_sub_cancel, e.2.1, Ne.symm hxy]

private lemma children (hx : x ∈ P) (hy : y ∈ Q) (hd : ∀ z ∈ P, z ∉ Q)
    (hb : ∀ z, z ∈ P ∨ z ∈ Q → Boolean z) :
    Isol (grow P x y f) (grow Q y x f) (plus y) (plus x) ∧
    Isol (grow P x y f) (grow Q y x f) (plus y) (minus x) ∧
    Isol (grow P x y f) (grow Q y x f) (minus y) (plus x) ∧
    Isol (grow P x y f) (grow Q y x f) (minus y) (minus x) := by
  have hxy : x ≠ y := by rintro rfl; exact hd _ hx hy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  let g : Form m := ⟨⟨fun z => -z i, by simp⟩, by intros; simp [add_comm]⟩
  have gh (z : Vec m) (hz : z ∈ P ∨ z ∈ Q) : g z ≠ 1 := by
    exact (show ∀ t : F, t = 0 ∨ t = 1 → -t ≠ 1 by decide) _ (hb z hz i)
  have e := (show ∀ s t : F, s ≠ t → s ≠ 1 → t ≠ 1 →
    s + (1-t) ≠ 1 ∧ s - (1-t) = 1 ∧ t - (1-t) ≠ 1 ∧ t + (1-t) = 1 by decide)
    (g x) (g y) (fun h => hi (neg_injective h)) (gh x (.inl hx)) (gh y (.inr hy))
  have en : (-1 : F) ≠ 1 := by decide
  refine ⟨lift_iso _ _ 0 1 ?_ ?_ ?_ hx hy hd, lift_iso _ _ g (1-g y) ?_ ?_ ?_ hx hy hd,
    lift_iso _ _ g (-(1-g y)) ?_ ?_ ?_ hx hy hd, lift_iso _ _ 0 (-1) ?_ ?_ ?_ hx hy hd⟩
  · simp
  · rintro z (rfl|rfl) <;> simp
  · simp [en]
  · intro z hz _ _; simp [gh z hz]
  · rintro z (rfl|rfl) <;> simp only [plus_eq, pm, or_false, e.1, e.2.2.2, hxy]
  · rintro z (rfl|rfl) <;> simp only [minus_eq, mp, false_or, e.2.1, e.2.2.1, Ne.symm hxy]
  · intro z hz _ _; simp [gh z hz]
  · rintro z (rfl|rfl) <;> simp only [← sub_eq_add_neg, plus_eq, pm, false_or, e.2.1, e.2.2.1, Ne.symm hxy]
  · rintro z (rfl|rfl) <;> simp only [sub_neg_eq_add, minus_eq, mp, or_false, e.1, e.2.2.2, hxy]
  · simp
  · simp [en]
  · rintro z (rfl|rfl) <;> simp

private lemma flip_iso {r s : Vec m} (h : Isol Q P r s) : Isol P Q s r := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,fun z hz => (hg z hz.symm).trans or_comm⟩

private lemma preserve {E : Vec m →+ Vec k} (h : Valid P Q E) (hx : x ∈ P) (hy : y ∈ Q) :
    ∀ r ∈ grow P x y f, ∀ s ∈ grow Q y x f, Isol (grow P x y f) (grow Q y x f) r s := by
  intro r hr s hs
  have hmr (u : Vec m) (hu : u ∈ P) (hu' : u ≠ x) : Isol (grow P x y f) (grow Q y x f) (diag f u) (plus x) ∧
      Isol (grow P x y f) (grow Q y x f) (diag f u) (minus x) := by
    obtain ⟨g,hg⟩ := h.iso u hu y hy
    exact mixed (f := f) u g hx hy h.dis hg hu'
  have hms (u : Vec m) (hu : u ∈ Q) (hu' : u ≠ y) : Isol (grow Q y x f) (grow P x y f) (diag f u) (plus y) ∧
      Isol (grow Q y x f) (grow P x y f) (diag f u) (minus y) := by
    obtain ⟨g,hg⟩ := flip_iso (h.iso x hx u hu)
    exact mixed (f := f) u g hy hx (fun z hz hz' => h.dis z hz' hz) hg hu'
  obtain ⟨h1,h2,h3,h4⟩ := children (f := f) hx hy h.dis h.bit
  rcases memGrow.mp hr with rfl | rfl | ⟨z,hz,hp,rfl⟩ <;>
    rcases memGrow.mp hs with rfl | rfl | ⟨w,hw,hq,rfl⟩
  · exact h1
  · exact h2
  · exact flip_iso (hms w hq hw).1
  · exact h3
  · exact h4
  · exact flip_iso (hms w hq hw).2
  · exact (hmr z hp hz).1
  · exact (hmr z hp hz).2
  · obtain ⟨g,hg⟩ := h.iso z hp w hq
    have hzx : x ≠ w := fun e => h.dis x hx (by rwa [e])
    have hwy : y ≠ z := fun e => h.dis y (by rwa [e]) hy
    refine lift_iso _ _ g 0 ?_ ?_ ?_ hx hy h.dis
    · intro t ht _ _; simp [hg t ht]
    · rintro t (rfl|rfl)
      · simp [hg _ (.inl hx), hzx, hz.symm]
      · simp [hg _ (.inr hy), hwy, hw.symm]
    · rintro t (rfl|rfl)
      · simp [hg _ (.inl hx), hzx, hz.symm]
      · simp [hg _ (.inr hy), hwy, hw.symm]

private lemma go_up {E : Vec m →+ Vec k} (h : Valid P Q E) (hx : x ∈ P) (hy : y ∈ Q)
    (hf : ∀ z, z ∈ P ∨ z ∈ Q → (f z = 1 ↔ z = x ∨ z = y)) :
    Valid (grow P x y f) (grow Q y x f) (liftE E f) := by
  have hxy : y ≠ x := by rintro rfl; exact h.dis _ hx hy
  refine ⟨?_,?_,?_,preserve h hx hy⟩
  · intro z hz hz'
    rcases memGrow.mp hz with rfl|rfl|⟨u,_,hu,rfl⟩ <;>
      simp only [memGrow, pm, mp, pd, md, dplus, dminus, plus_eq, minus_eq,
        EmbeddingLike.apply_eq_iff_eq] at hz' <;> grind [Valid.dis]
  · have hj (z : Vec m) (a b : F) (hz : Boolean z) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
        Boolean (join z a b) := by
      intro i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
      · simpa [join]
      · simpa [join]
      · simpa [join] using hz l
    have hd (z : Vec m) (hz : z ∈ P ∨ z ∈ Q) (hne : z ≠ x) (hne' : z ≠ y) : Boolean (diag f z) := by
      have hne1 : f z ≠ 1 := fun e => ((hf z hz).mp e).elim hne hne'
      have ha := (show ∀ a : F, a ≠ 1 → -a = 0 ∨ -a = 1 by decide) _ hne1
      exact hj _ _ _ (h.bit _ hz) ha ha
    intro z hz
    simp only [memGrow] at hz
    rcases hz with (rfl|rfl|⟨u,hn,hu,rfl⟩) | (rfl|rfl|⟨u,hn,hu,rfl⟩)
    · exact hj y 1 0 (h.bit _ (.inr hy)) (by simp) (by simp)
    · exact hj y 0 1 (h.bit _ (.inr hy)) (by simp) (by simp)
    · exact hd _ (.inl hu) hn (by rintro rfl; exact h.dis _ hu hy)
    · exact hj x 1 0 (h.bit _ (.inl hx)) (by simp) (by simp)
    · exact hj x 0 1 (h.bit _ (.inl hx)) (by simp) (by simp)
    · exact hd _ (.inr hu) (by rintro rfl; exact h.dis _ hx hu) hn
  · intro w hw hn he
    have he' : E (tail2 w) = 0 := by
      ext i
      simpa [liftE] using congrFun he i.succ
    have hsum : w 0 + w 1 = f (tail2 w) := by simpa [liftE,sub_eq_zero] using congrFun he 0
    have hcases := (show ∀ a b t : F, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a+b = t →
      (t = 1 ∧ ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1))) ∨ (t ≠ 1 ∧ a = -t ∧ b = -t) by decide)
      _ _ _ (hw 0) (hw 1) hsum
    have hn' : tail2 w ≠ 0 := by
      intro hz
      rw [hz,map_zero] at hcases
      have hw0 : w 0 = 0 ∧ w 1 = 0 := by simpa using hcases
      apply hn
      rw [← jt w,hz,hw0.1,hw0.2]
      exact (jt (0 : Vec (m+2)))
    have hmem := h.cover (tail2 w) (fun i => hw i.succ.succ) hn' he'
    have hiff := hf _ hmem
    simp only [memGrow]
    rcases hcases with ⟨ht,(⟨ha,hb⟩|⟨ha,hb⟩)⟩|⟨ht,ha,hb⟩
    · rcases hiff.mp ht with hz | hz
      · exact .inr (.inl (by rw [← jt w,hz,ha,hb];rfl))
      · exact .inl (.inl (by rw [← jt w,hz,ha,hb];rfl))
    · rcases hiff.mp ht with hz | hz
      · exact .inr (.inr (.inl (by rw [← jt w,hz,ha,hb];rfl)))
      · exact .inl (.inr (.inl (by rw [← jt w,hz,ha,hb];rfl)))
    · have heq : w = diag f (tail2 w) := by
        exact (jt w).symm.trans (by rw [ha,hb];rfl)
      rcases hmem with hm|hm
      · exact .inl (.inr (.inr ⟨_,fun e => ht (hiff.mpr (.inl e)),hm,heq⟩))
      · exact .inr (.inr (.inr ⟨_,fun e => ht (hiff.mpr (.inr e)),hm,heq⟩))

private lemma take_label {U : Vec m →+ Vec n} {p : Multiset (Vec n)} {a : Vec n}
    (he : P.val.map U = a ::ₘ p) : ∃ x ∈ P, U x = a ∧ (P.erase x).val.map U = p := by
  have ha : a ∈ P.val.map U := by rw [he]; simp
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ha
  refine ⟨x,hx,rfl,?_⟩
  have hh : x ::ₘ (P.erase x).val = P.val := Multiset.cons_erase hx
  apply (Multiset.cons_inj_right (U x)).mp
  rw [← Multiset.map_cons,hh,he]

private lemma model {p q : Multiset (Vec n)} (h : Reach p q) : Model p q := by
  induction h with
  | init => exact initial
  | @step p q a b d _ ih =>
    obtain ⟨m,k,hm,P,Q,E,U,hv,hp,hq⟩ := ih
    obtain ⟨x,hx,hux,hex⟩ := take_label hp
    obtain ⟨y,hy,huy,hey⟩ := take_label hq
    obtain ⟨f,hf⟩ := hv.iso x hx y hy
    refine ⟨m+2,k+1,by omega,_,_,_,liftU U d,go_up hv hx hy hf,?_,?_⟩
    · rw [grow_val,huy,hex]
    · rw [grow_val,hux,hey]

private theorem sufficient (h : ¬ separableByQuadratic A) : realizable A := by
  obtain ⟨p,q,hr,hp,hq⟩ := reach_good h
  obtain ⟨m,k,rfl,P,Q,E,U,hv,rfl,rfl⟩ := model hr
  refine ⟨k,fun i => U (Pi.single i 1),fun i => E (Pi.single i 1),?_⟩
  intro S hs he
  have hbits : ∑ i ∈ S, (Pi.single i 1 : Vec (2*k+3)) = bits S := by
    ext i; simp [bits,Finset.sum_apply,Pi.single_apply]
  rw [← map_sum, hbits] at he ⊢
  have hb : Boolean (bits S) := by intro i; by_cases hi : i ∈ S <;> simp [bits, hi]
  have hn : bits S ≠ 0 := by
    obtain ⟨i,hi⟩ := hs
    exact fun e => one_ne_zero (by simpa [bits,hi] using congrFun e i : (1 : F) = 0)
  rcases hv.cover _ hb hn he with hP | hQ
  · exact hp _ (Multiset.mem_map.mpr ⟨_,hP,rfl⟩)
  · exact hq _ (Multiset.mem_map.mpr ⟨_,hQ,rfl⟩)

end TernaryConstruction

open Prove2MeTernaryRealization

theorem solution (n : ℕ) (A : Set (Vec n)) (hA : 0 ∉ A) :
    realizable A ↔ ¬ separableByQuadratic A := by
  -- Neither implication needs the restriction on zero.
  clear hA
  exact ⟨TernaryConstruction.necessary, TernaryConstruction.sufficient⟩
