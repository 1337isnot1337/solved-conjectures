import HookEstimate

/-!
# The remaining signs for five cells

We use 22 as the first value of r covered by the estimate and check
the additional pairs of positive integers with r*y < 216 at the tip.
All differences are computed with the scaled reciprocal coefficients.
-/

namespace HookAudit.Five

structure Case where
  t : Tail
  least : ℕ
  exc : List ℕ

def small (u : Case) (r k : ℕ) :=
  u.least+2 ≤ r → r-2 ∉ u.exc → 1 ≤ k → r ≤ k+6 →
    2*(k:ℤ)+u.t.curve.s < 5*r → 0 ≤ gap u.t r k

instance (u : Case) (r k : ℕ) : Decidable (small u r k) := by unfold small; infer_instance

def base (u : Case) := ∀ r : Fin 22, ∀ k : Fin 53, small u r.val k.val

instance (u : Case) : Decidable (base u) := by unfold base; infer_instance

def tip (t : Tail) :=
  ∀ j : Fin 9, ∀ r : Fin (216/(j.val+1)+1), 22 ≤ r.val →
    let v := 5*(r.val:ℤ) - t.curve.s - (j.val+1)
    v % 2 = 0 → 0 ≤ gap t r.val (v/2)

instance (t : Tail) : Decidable (tip t) := by unfold tip; infer_instance

structure Ready (u : Case) : Prop where
  valid : Valid u.t.curve
  data : u.t.data
  base : Five.base u
  tip : Five.tip u.t

private theorem check_gap {u : Case} (ready : Ready u) (L k : ℕ)
    (lo : u.least ≤ L) (good : L ∉ u.exc) (pos : 1 ≤ k)
    (half : 2*(k:ℤ)+u.t.curve.s < 5*((L:ℤ)+2)) (cut : L ≤ k+4) :
    0 ≤ gap u.t (L+2) k := by
  let r := L+2
  let y := 5*(r:ℤ)-2*k-u.t.curve.s
  have p : 1 ≤ y := by dsimp [y,r]; omega
  by_cases h : r < 22
  · have slope := ready.valid.bounds.1
    have b := ready.base ⟨r,h⟩ ⟨k,by unfold r at h; omega⟩
    change small u (L+2) k at b
    simpa using b (by omega) (by simpa) pos (by omega) (by push_cast; exact half)
  have h22 : 22 ≤ r := by omega
  by_cases far : 216 ≤ (r:ℤ)*y
  · apply large_row ready.valid ready.data _ y _ (by unfold y r; omega) p
      (by omega) (by unfold r at h22; omega)
    push_cast [r] at far
    exact far
  have short : y ≤ 9 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (22:ℤ) ≤ r by omega) (show 0 ≤ y by omega)]
  let j : Fin 9 := ⟨y.toNat-1,by omega⟩
  have jy : (j.val:ℤ)+1 = y := by dsimp [j]; omega
  have cap : r < 216/(j.val+1)+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by omega : 0 < j.val+1)).mpr
    have e : (r:ℤ)*((j.val:ℤ)+1) ≤ 216 := by rw [jy]; omega
    exact_mod_cast e
  have a : 5*(r:ℤ)-u.t.curve.s-(j.val+1) = 2*k := by rw [jy]; unfold y; omega
  have b := ready.tip j ⟨r,cap⟩ h22
  change (5*(r:ℤ)-u.t.curve.s-(j.val+1)) % 2 = 0 → _ at b
  have d := b (by rw [a]; omega)
  change 0 ≤ gap u.t r ((5*(r:ℤ)-u.t.curve.s-(j.val+1))/2) at d
  rw [a,show (2*(k:ℤ))/2=k by omega] at d
  simpa [r] using d

theorem shift (a : ℕ) (f : Seq) (k : ℤ) :
    ext (diff a f) k = ext f k - ext f (k-a) := by
  by_cases lo : k < 0
  · simp [ext,lo,show k-(a:ℤ)<0 by omega]
  by_cases h : (a:ℤ) ≤ k
  · simp [ext,lo,diff,show ¬ k-(a:ℤ)<0 by omega,show a ≤ k.toNat by omega,
      show (k-(a:ℤ)).toNat = k.toNat-a by omega]
  simp [ext,lo,diff,show k-(a:ℤ)<0 by omega,show ¬a ≤ k.toNat by omega]

private theorem sub3 (a b c : ℕ) (f : Seq) (k : ℤ) :
    ext (factors [a,b,c] f) k =
    ext f k - (ext f (k-a) + ext f (k-b) + ext f (k-c)) +
    (ext f (k-a-b) + ext f (k-a-c) + ext f (k-b-c)) - ext f (k-a-b-c) := by
  simp only [factors,shift]
  rw [show k-(c:ℤ)-b-a=k-a-b-c by omega,show k-(b:ℤ)-a=k-a-b by omega,show k-(c:ℤ)-a=k-a-c by omega,
    show k-(c:ℤ)-b=k-b-c by omega]
  ring

theorem expand5 (a b c d e : ℕ) (f : Seq) (k : ℤ)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e)
    (hi : k < (a:ℤ)+b+d) :
    ext (factors [a,b,c,d,e] f) k =
    ext f k - (ext f (k-a) + ext f (k-b) + ext f (k-c) + ext f (k-d) + ext f (k-e)) +
    (ext f (k-a-b) + ext f (k-a-c) + ext f (k-a-d) + ext f (k-a-e) +
     ext f (k-b-c) + ext f (k-b-d) + ext f (k-b-e) +
     ext f (k-c-d) + ext f (k-c-e) + ext f (k-d-e)) - ext f (k-a-b-c) := by
  change ext (diff e (diff d (factors [a,b,c] f))) k = _
  have pair (j : ℤ) (hj : j ≤ k-d) :
      ext (factors [a,b,c] f) j =
        ext f j - (ext f (j-a)+ext f (j-b)+ext f (j-c)) := by
    rw [sub3,show ext f (j-a-b-c) = 0 from ite_eq_left (by omega),
      show ext f (j-a-b) = 0 from ite_eq_left (by omega),
      show ext f (j-a-c) = 0 from ite_eq_left (by omega),
      show ext f (j-b-c) = 0 from ite_eq_left (by omega)]
    ring
  rw [shift,shift,shift,sub3,pair _ le_rfl,pair _ (by omega),pair _ (by omega),
    show ext f (k-e-d-a) = 0 from ite_eq_left (by omega),
    show ext f (k-e-d-b) = 0 from ite_eq_left (by omega),
    show ext f (k-e-d-c) = 0 from ite_eq_left (by omega),
    show k-(d:ℤ)-a=k-a-d by omega,show k-(d:ℤ)-b=k-b-d by omega,
    show k-(d:ℤ)-c=k-c-d by omega,show k-(e:ℤ)-a=k-a-e by omega,
    show k-(e:ℤ)-b=k-b-e by omega,show k-(e:ℤ)-c=k-c-e by omega,
    show k-(e:ℤ)-d=k-d-e by omega]
  ring


def agrees (t : Tail) (L a b c d e : ℕ) : Prop :=
  a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ L ≤ a+4 ∧
  (a:ℤ) = L+2+t.a ∧ (b:ℤ) = L+2+t.b ∧ (c:ℤ) = L+2+t.c ∧
  (d:ℤ) = L+2+t.d ∧ (e:ℤ) = L+2+t.e

private theorem sign {u : Case} (ready : Ready u) (L a b c d e k : ℕ)
    (lo : u.least ≤ L) (good : L ∉ u.exc) (shifts : agrees u.t L a b c d e)
    (pos : 1 ≤ k) (half : 2*(k:ℤ)+u.t.curve.s < 5*((L:ℤ)+2)) (hi : k < a+b+c) :
    0 ≤ factors [a,b,c,d,e] u.t.curve.value k := by
  obtain ⟨h,i,j,l,m,ha,hb,hc,hd,he⟩ := shifts
  have read (f : Seq) : f k = ext f k := by simp [ext]
  rw [read (factors [a,b,c,d,e] u.t.curve.value), expand5 a b c d e _ _ h i j l (by omega),
    show ext u.t.curve.value ((k:ℤ)-a-b-c) = 0 from ite_eq_left (by omega),sub_zero]
  by_cases cut : L ≤ k+4
  · have z := check_gap ready L k lo good pos half cut
    simp only [gap,total,Tail.one,Tail.two,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero] at z
    have row (x y : ℤ) (r : x = L+2+y) : (k:ℤ)-x = (k:ℤ)-(L+2)-y := by omega
    have col (x y w z : ℤ) (r : x = L+2+w) (s : y = L+2+z) :
        (k:ℤ)-x-y=(k:ℤ)-2*(L+2)-(w+z) := by omega
    rw [col _ _ _ _ ha hb,col _ _ _ _ ha hc,col _ _ _ _ ha hd,col _ _ _ _ ha he,
      col _ _ _ _ hb hc,col _ _ _ _ hb hd,col _ _ _ _ hb he,col _ _ _ _ hc hd,
      col _ _ _ _ hc he,col _ _ _ _ hd he,row _ _ ha,row _ _ hb,row _ _ hc,row _ _ hd,row _ _ he]
    simpa only [add_assoc] using z
  have zero (x : ℤ) (h : x < 0) : ext u.t.curve.value x = 0 := ite_eq_left h
  simp only [zero _ (show (k:ℤ)-a < 0 by omega),zero _ (show (k:ℤ)-b < 0 by omega),
    zero _ (show (k:ℤ)-c < 0 by omega),zero _ (show (k:ℤ)-d < 0 by omega),
    zero _ (show (k:ℤ)-e < 0 by omega),add_zero,sub_zero]
  exact add_nonneg (nonneg ready.valid _) (by
    repeat' first | apply add_nonneg | exact nonneg ready.valid _)

theorem scale_factors (H : List ℕ) (r : ℤ) (f : Seq) :
    factors H (fun i => r*f i) = fun i => r*factors H f i := by
  induction H generalizing f with
  | nil => rfl
  | cons h H ih =>
    rw [factors,show diff h (fun i => r*f i) = fun i => r*diff h f i by
      funext i; simp only [diff]; split <;> ring,ih,factors]

theorem increasing {u : Case} (ready : Ready u) (L a b c d e D : ℕ)
    (lo : u.least ≤ L) (good : L ∉ u.exc) (shifts : agrees u.t L a b c d e)
    (len : (1::u.t.curve.H).length = 5)
    (deg : [a,b,c,d,e].sum = D + (1::u.t.curve.H).sum)
    (near : (D:ℤ)+u.t.curve.s < 5*((L:ℤ)+2)) (hi : D/2 < a+b+c)
    (f : Seq) (formula : factors (1::u.t.curve.H) f = factors [a,b,c,d,e] start)
    (fin : Families.Polynomial f) : Unimodal D f := by
  have v := ready.valid
  have pos : ∀ i ∈ 1::u.t.curve.H, 0 < i := by simpa using v.hooks
  have sym := Families.symmetric formula pos len deg fin
  let A := [a,b,c,d,e]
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
  have e := sign ready L a b c d e k lo good shifts pk (by omega) (by omega)
  change 0 ≤ factors A u.t.curve.value k at e
  rw [← eq] at e
  have i := nonneg_of_mul_nonneg_right e v.pos
  rw [diff,ite_eq_left pk] at i
  exact sub_nonneg.mp i

end HookAudit.Five
