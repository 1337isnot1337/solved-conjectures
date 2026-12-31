import HookBounds
import HookFiveSign

/-!
# From the quartic estimate to a sign test

The remaining checks use L below 35 and then 1 ≤ y ≤ 9 with
(2L+5)y ≤ 732. We reuse the numerator expansion through five
factors, keeping the triple term.
-/

namespace HookAudit.Six

open Five (ext shift expand5 scale_factors)

structure Case where
  t : Tail
  least : ℕ
  exc : List ℕ

def small (u : Case) (L k : ℕ) :=
  u.least ≤ L → L ∉ u.exc → 1 ≤ k → L ≤ k+5 →
    2*(k:ℤ)+u.t.curve.s < 3*(2*L+5) → 0 ≤ gap u.t L k

instance (u : Case) (L k : ℕ) : Decidable (small u L k) := by unfold small; infer_instance

def base (u : Case) := ∀ L : Fin 35, ∀ k : Fin (3*L.val+1), small u L.val k.val

instance (u : Case) : Decidable (base u) := by unfold base; infer_instance

def tip (t : Tail) :=
  ∀ j : Fin 9, ∀ L : Fin (366/(j.val+1)+1), 35 ≤ L.val →
    let v := 3*(2*(L.val:ℤ)+5) - t.curve.s - (j.val+1)
    v % 2 = 0 → 0 ≤ gap t L.val (v/2)

instance (t : Tail) : Decidable (tip t) := by unfold tip; infer_instance

structure Ready (u : Case) : Prop where
  valid : Valid u.t.curve
  data : u.t.data
  base : Six.base u
  tip : Six.tip u.t

private theorem check_gap {u : Case} (ready : Ready u) (L k : ℕ)
    (lo : u.least ≤ L) (good : L ∉ u.exc) (pos : 1 ≤ k)
    (half : 2*(k:ℤ)+u.t.curve.s < 3*(2*L+5)) (cut : L ≤ k+5)
    (three : (k:ℤ) ≤ 3*L+u.t.a+u.t.b+u.t.c) : 0 ≤ gap u.t L k := by
  let r : ℤ := 2*L+5
  let y := 3*r-2*k-u.t.curve.s
  have p : 1 ≤ y := by dsimp [y,r]; omega
  by_cases h : L < 35
  · have slope := ready.valid.bounds.1
    have b := ready.base ⟨L,h⟩ ⟨k,by simp; omega⟩
    exact b lo good pos cut half
  have h75 : 75 ≤ r := by unfold r; omega
  by_cases far : 732 ≤ r*y
  · exact large_row ready.valid ready.data _ r y _ rfl (by unfold y; omega)
      p (by omega) three h75 far
  have short : y ≤ 9 := by
    linarith [mul_le_mul_of_nonneg_right h75 (show 0 ≤ y by omega)]
  let j : Fin 9 := ⟨y.toNat-1,by omega⟩
  have jy : (j.val:ℤ)+1 = y := by dsimp [j]; omega
  have cap : L < 366/(j.val+1)+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by omega : 0 < j.val+1)).mpr
    have e : (L:ℤ)*((j.val:ℤ)+1) ≤ 366 := by
      rw [jy]
      dsimp [r] at far
      linarith
    exact_mod_cast e
  have a : 3*r-u.t.curve.s-(j.val+1) = 2*k := by rw [jy]; unfold y; omega
  have b := ready.tip j ⟨L,cap⟩ (by simp; omega)
  change (3*r-u.t.curve.s-(j.val+1)) % 2 = 0 → _ at b
  have d := b (by rw [a]; omega)
  change 0 ≤ gap u.t L ((3*r-u.t.curve.s-(j.val+1))/2) at d
  rw [a,show (2*(k:ℤ))/2=k by omega] at d
  exact d

private theorem expand6 (a b c d e g : ℕ) (f : Seq) (k : ℤ)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) (eg : e ≤ g)
    (hi : k < (a:ℤ)+b+d) :
    ext (factors [a,b,c,d,e,g] f) k =
    ext f k - (ext f (k-a) + ext f (k-b) + ext f (k-c) +
      ext f (k-d) + ext f (k-e) + ext f (k-g)) +
    (ext f (k-a-b) + ext f (k-a-c) + ext f (k-a-d) + ext f (k-a-e) + ext f (k-a-g) +
     ext f (k-b-c) + ext f (k-b-d) + ext f (k-b-e) + ext f (k-b-g) + ext f (k-c-d) +
     ext f (k-c-e) + ext f (k-c-g) + ext f (k-d-e) + ext f (k-d-g) + ext f (k-e-g)) -
      ext f (k-a-b-c) := by
  change ext (diff g (factors [a,b,c,d,e] f)) k = _
  rw [shift,expand5 _ _ _ _ _ _ _ ab bc cd de hi,expand5 _ _ _ _ _ _ _ ab bc cd de (by omega),
    show ext f (k-g-a-b-c) = 0 from ite_eq_left (by omega),
    show ext f (k-g-a-b) = 0 from ite_eq_left (by omega),
    show ext f (k-g-a-c) = 0 from ite_eq_left (by omega),
    show ext f (k-g-a-d) = 0 from ite_eq_left (by omega),
    show ext f (k-g-a-e) = 0 from ite_eq_left (by omega),
    show ext f (k-g-b-c) = 0 from ite_eq_left (by omega),
    show ext f (k-g-b-d) = 0 from ite_eq_left (by omega),
    show ext f (k-g-b-e) = 0 from ite_eq_left (by omega),
    show ext f (k-g-c-d) = 0 from ite_eq_left (by omega),
    show ext f (k-g-c-e) = 0 from ite_eq_left (by omega),
    show ext f (k-g-d-e) = 0 from ite_eq_left (by omega),
    show k-(g:ℤ)-a=k-a-g by omega,
    show k-(g:ℤ)-b=k-b-g by omega,
    show k-(g:ℤ)-c=k-c-g by omega,
    show k-(g:ℤ)-d=k-d-g by omega,
    show k-(g:ℤ)-e=k-e-g by omega]
  ring

def agrees (t : Tail) (L a b c d e g : ℕ) : Prop :=
  a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ e ≤ g ∧ L ≤ a+5 ∧
  (a:ℤ) = L+t.a ∧ (b:ℤ) = L+t.b ∧ (c:ℤ) = L+t.c ∧
  (d:ℤ) = L+t.d ∧ (e:ℤ) = L+t.e ∧ (g:ℤ) = L+t.f

private theorem sign {u : Case} (ready : Ready u) (L a b c d e g k : ℕ)
    (lo : u.least ≤ L) (good : L ∉ u.exc) (shifts : agrees u.t L a b c d e g)
    (pos : 1 ≤ k) (half : 2*(k:ℤ)+u.t.curve.s < 3*(2*L+5))
    (hi : k < a+b+d) (third : k ≤ a+b+c) :
    0 ≤ factors [a,b,c,d,e,g] u.t.curve.value k := by
  obtain ⟨h,i,j,l,m,n,ha,hb,hc,hd,he,hg⟩ := shifts
  have read (f : Seq) : f k = ext f k := by simp [ext]
  by_cases cut : L ≤ k+5
  · have z := check_gap ready L k lo good pos half cut (by omega)
    simp only [gap,total,Tail.one,Tail.two,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero] at z
    have row (x y : ℤ) (r : x = L+y) : (k:ℤ)-x = (k:ℤ)-L-y := by omega
    have col (x y w z : ℤ) (r : x = L+w) (s : y = L+z) :
        (k:ℤ)-x-y=(k:ℤ)-2*L-(w+z) := by omega
    rw [read (factors [a,b,c,d,e,g] u.t.curve.value),expand6 a b c d e g _ _ h i j l m (by omega),
      show (k:ℤ)-a-b-c=(k:ℤ)-3*L-u.t.a-u.t.b-u.t.c by omega,
      col _ _ _ _ ha hb,col _ _ _ _ ha hc,col _ _ _ _ ha hd,
      col _ _ _ _ ha he,col _ _ _ _ ha hg,col _ _ _ _ hb hc,
      col _ _ _ _ hb hd,col _ _ _ _ hb he,col _ _ _ _ hb hg,
      col _ _ _ _ hc hd,col _ _ _ _ hc he,col _ _ _ _ hc hg,
      col _ _ _ _ hd he,col _ _ _ _ hd hg,col _ _ _ _ he hg,
      row _ _ ha,row _ _ hb,row _ _ hc,row _ _ hd,row _ _ he,row _ _ hg]
    simpa only [add_assoc] using z
  have e0 : ∀ A : List ℕ, (∀ r ∈ A, k < r) → ∀ f : Seq, factors A f k = f k := by
    intro A
    induction A with
    | nil => exact fun _ _ => rfl
    | cons x A ih =>
      intro p f
      rw [factors,ih (fun r hr => p r (List.mem_cons_of_mem x hr))]
      have := p x List.mem_cons_self
      simp [diff,show ¬x ≤ k by omega]
  rw [e0 _ (by simp; omega),read u.t.curve.value]
  exact nonneg ready.valid _

theorem increasing {u : Case} (ready : Ready u) (L a b c d e g D : ℕ)
    (lo : u.least ≤ L) (good : L ∉ u.exc) (shifts : agrees u.t L a b c d e g)
    (len : (1::u.t.curve.H).length = 6)
    (deg : [a,b,c,d,e,g].sum = D + (1::u.t.curve.H).sum)
    (near : (D:ℤ)+u.t.curve.s < 3*(2*(L:ℤ)+5))
    (hi : D/2 < a+b+d) (third : D/2 ≤ a+b+c)
    (f : Seq) (formula : factors (1::u.t.curve.H) f = factors [a,b,c,d,e,g] start)
    (fin : Families.Polynomial f) : Unimodal D f := by
  have v := ready.valid
  have pos : ∀ i ∈ 1::u.t.curve.H, 0 < i := by simpa using v.hooks
  have sym := Families.symmetric formula pos len deg fin
  let A := [a,b,c,d,e,g]
  have prod : factors u.t.curve.H (fun k => u.t.curve.scale * diff 1 f k) =
      factors u.t.curve.H (factors A u.t.curve.value) := by
    rw [← factors_append, factors_perm List.perm_append_comm, factors_append, v.denom,
      scale_factors,scale_factors]
    exact congrArg (fun g : Seq => fun i => u.t.curve.scale*g i) formula
  apply (symmetric_test sym).mpr
  intro k pk le
  have eq : u.t.curve.scale * diff 1 f k = factors A u.t.curve.value k := by
    apply Int.modEq_zero_iff.mp
    exact cancel_all (m := 0) (K := k) v.hooks
      (a := fun i => u.t.curve.scale * diff 1 f i)
      (by rw [prod]; exact fun _ _ => Int.ModEq.rfl) k le_rfl
  have e := sign ready L a b c d e g k lo good shifts pk (by omega) (by omega) (by omega)
  change 0 ≤ factors A u.t.curve.value k at e
  rw [← eq] at e
  have i := nonneg_of_mul_nonneg_right e v.bounds.2.2.1
  rw [diff,ite_eq_left pk] at i
  exact sub_nonneg.mp i

end HookAudit.Six
