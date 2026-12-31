import HookRays
import HookFamilies

/-!
# Initial differences of the small-tail products

Through the middle we need only the constant and singleton terms of
the numerator, except for one pair at the middle for the tail (3,1).
-/

namespace HookAudit.Thin

private theorem before (l : List ℕ) (x : Seq) (k : ℕ) (gt : ∀ a ∈ l, k < a) :
    factors l x k = x k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [factors,← factors_comm,diff,ite_eq_right (not_le.mpr (gt a List.mem_cons_self)),
      sub_zero,ih (fun j hj => gt _ (List.mem_cons_of_mem _ hj))]

private theorem pull (s : Series) (a j k L u : ℕ) (l : List ℕ)
    (sum : L + u = k + 3) (entry : a + 3 = L + j)
    (pairs : ∀ b ∈ l, k < a+b) :
    factors (a :: l) s.coeff k = factors l s.coeff k - subterm s u j := by
  rw [factors,← factors_comm,diff,subterm]
  by_cases step : a ≤ k
  · rw [ite_eq_left step,ite_eq_left (by omega),before l _ (k-a) (fun b hb => by
      have := pairs b hb
      omega),show k-a = u-j by omega]
  rw [ite_eq_right step,ite_eq_right (by omega)]

private theorem pair (s : Series) (a b i k L u v : ℕ) (l : List ℕ)
    (sum : L + u = k + 3) (entry : a + 3 = L + i)
    (contact : k + v = a + b) (init : s.coeff 0 = 1)
    (pairs : ∀ d ∈ l, k < a+d) :
    factors (a :: b :: l) s.coeff k =
      factors (b :: l) s.coeff k - subterm s u i + if v = 0 then 1 else 0 := by
  by_cases zero : v = 0
  · have pb : factors (b :: l) s.coeff (k-a) = s.coeff (k-a) - 1 := by
      rw [factors,← factors_comm,diff,ite_eq_left (show b ≤ k-a by omega),
        before l s.coeff (k-a) (fun d hd => by have := pairs d hd; omega),
        before l s.coeff (k-a-b) (fun d hd => by have := pairs d hd; omega),
        show k-a-b=0 by omega,init]
    rw [factors,← factors_comm,diff,ite_eq_left (show a ≤ k by omega),pb,
      subterm,ite_eq_left (show i ≤ u by omega),ite_eq_left zero,show k-a=u-i by omega]
    ring
  rw [pull s a i k L u _ sum entry (by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h
    · omega
    · exact pairs d h), ite_eq_right zero, add_zero]

private theorem three (s : Series) (a b c i j h k L u : ℕ)
    (sum : L + u = k + 3) (ea : a+3 = L+i) (eb : b+3 = L+j) (ec : c+3 = L+h)
    (ab : k < a+b) (ac : k < a+c) (bc : k < b+c) :
    factors [a,b,c] s.coeff k = s.coeff k - charge s [i,j,h] u := by
  rw [pull s a i k L u _ sum ea (by simp [ab,ac]),
      pull s b j k L u _ sum eb (by simp [bc]),
      pull s c h k L u _ sum ec (by simp)]
  simp only [charge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,factors]
  ring

private theorem four (s : Series) (a b c d i j h t k L u : ℕ)
    (sum : L + u = k + 3)
    (ea : a+3 = L+i) (eb : b+3 = L+j) (ec : c+3 = L+h) (ed : d+3 = L+t)
    (ab : k < a+b) (ac : k < a+c) (ad : k < a+d)
    (bc : k < b+c) (bd : k < b+d) (cd : k < c+d) :
    factors [a,b,c,d] s.coeff k = s.coeff k - charge s [i,j,h,t] u := by
  rw [pull s a i k L u _ sum ea (by simp [ab,ac,ad]),
      three s b c d j h t k L u sum eb ec ed bc bd cd]
  simp only [charge,List.map_cons,List.sum_cons]
  ring


theorem positive {N H : List ℕ} {D : ℕ} {f b : Seq}
    (formula : factors (1 :: H) f = factors N start) (fin : Families.Polynomial f)
    (pos : ∀ i ∈ H, 0 < i) (len : (1 :: H).length = N.length)
    (deg : N.sum = D + (1 :: H).sum)
    (series : factors H b = start)
    (sign : ∀ k, 1 ≤ k → k ≤ D/2 → 0 ≤ factors N b k) :
    Unimodal D f := by
  have sym := Families.symmetric formula (by simpa using pos) len deg fin
  have e : diff 1 f = factors N b := by
    have prod : factors H (diff 1 f) = factors H (factors N b) := by
      rw [← factors_append, factors_perm List.perm_append_comm, factors_append, series]
      exact formula
    funext k
    apply Int.modEq_zero_iff.mp
    exact cancel_all (m := 0) (K := k) pos (by rw [prod]; exact fun _ _ => Int.ModEq.rfl) k le_rfl
  apply (symmetric_test sym).mpr
  intro k hk le
  have good := sign k hk le
  rw [← e,diff,ite_eq_left hk] at good
  exact sub_nonneg.mp good

private theorem check_gap (p : Region) (N : List ℕ) (L k : ℕ)
    (bound : ∀ h ∈ N, L ≤ h+3)
    (sign : ∀ u v, fits p u v = true → 0 ≤ gap p u v)
    (check : ∀ u, L + u = k+3 → ∃ v, fits p u v = true ∧
      factors N p.s.coeff k = gap p u v) : 0 ≤ factors N p.s.coeff k := by
  by_cases low : k+3 < L
  · rw [before N _ _ (fun h hh => by have := bound _ hh; omega)]
    exact nonneg _ _
  obtain ⟨v,good,e⟩ := check (k+3-L) (by omega)
  exact (sign _ _ good).trans e.ge


theorem up3 (L : ℕ) (lo : 4 ≤ L) (f : Seq)
    (formula : factors [1,3,2] f = factors [(L-2),(L+2),(L+3)] start)
    (fin : Families.Polynomial f) : Unimodal (3*L-3) f := by
  apply positive formula fin (by simp) rfl (by simp; omega) denom32
  intro k hk le
  refine check_gap p3 [(L-2),(L+2),(L+3)] L k (by simp; omega) sign_p3 ?_
  intro u h
  let v := 3*L-3-2*k
  refine ⟨v,?_,?_⟩
  · simp [fits,p3,v]; omega
  · simp only [gap,p3]
    rw [show 3*u+v-6=k by unfold v; omega]
    rw [three b32 (L-2) (L+2) (L+3) 1 5 6 k L u h
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
    simp

theorem up21 (L : ℕ) (lo : 2 ≤ L) (f : Seq)
    (formula : factors [1,3,1] f = factors [(L-1),(L+1),(L+3)] start)
    (fin : Families.Polynomial f) : Unimodal (3*L-2) f := by
  apply positive formula fin (by simp) rfl (by simp; omega) denom31
  intro k hk le
  refine check_gap p21 [(L-1),(L+1),(L+3)] L k (by simp; omega) sign_p21 ?_
  intro u h
  let v := 3*L-2-2*k
  refine ⟨v,?_,?_⟩
  · simp [fits,p21,v]; omega
  · simp only [gap,p21]
    rw [show 3*u+v-7=k by unfold v; omega]
    rw [three b31 (L-1) (L+1) (L+3) 2 4 6 k L u h
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
    simp

theorem up111 (L : ℕ) (lo : 1 ≤ L) (f : Seq)
    (formula : factors [1,3,2] f = factors [L,(L+1),(L+2)] start)
    (fin : Families.Polynomial f) : Unimodal (3*L-3) f := by
  apply positive formula fin (by simp) rfl (by simp; omega) denom32
  intro k hk le
  refine check_gap p111 [L,(L+1),(L+2)] L k (by simp; omega) sign_p111 ?_
  intro u h
  let v := 3*L-3-2*k
  refine ⟨v,?_,?_⟩
  · simp [fits,p111,v]; omega
  · simp only [gap,p111]
    rw [show 3*u+v-6=k by unfold v; omega]
    rw [three b32 L (L+1) (L+2) 3 4 5 k L u h
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
    simp

theorem up4 (L : ℕ) (lo : 4 ≤ L) (odd : L%2 = 1) (f : Seq)
    (formula : factors [1,4,3,2] f = factors [(L-3),(L+2),(L+3),(L+4)] start)
    (fin : Families.Polynomial f) : Unimodal (4*L-4) f := by
  apply positive formula fin (by simp) rfl (by simp; omega) denom432
  intro k hk le
  refine check_gap p4 [(L-3),(L+2),(L+3),(L+4)] L k (by simp; omega) sign_p4 ?_
  intro u h
  let v := 2*L-2-k
  refine ⟨v,?_,?_⟩
  · simp [fits,p4,v]; omega
  · simp only [gap,p4]
    rw [show 2*u+v-4=k by unfold v; omega]
    rw [four b432 (L-3) (L+2) (L+3) (L+4) 0 5 6 7 k L u h
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp

theorem up31 (L : ℕ) (lo : 3 ≤ L) (f : Seq)
    (formula : factors [1,4,2,1] f = factors [(L-2),(L+1),(L+3),(L+4)] start)
    (fin : Families.Polynomial f) : Unimodal (4*L-2) f := by
  apply positive formula fin (by simp) rfl (by simp; omega) denom421
  intro k hk le
  refine check_gap p31 [(L-2),(L+1),(L+3),(L+4)] L k (by simp; omega) sign_p31 ?_
  intro u h
  let v := 2*L-1-k
  refine ⟨v,?_,?_⟩
  · simp [fits,p31,v]; omega
  · simp only [gap,p31]
    rw [show 2*u+v-5=k by unfold v; omega]
    rw [pair b421 (L-2) (L+1) 1 k L u v _ h (by omega)
        (by omega) (by decide +kernel) (by simp; omega),
      three b421 (L+1) (L+3) (L+4) 4 6 7 k L u h (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [charge,List.map_cons,List.sum_cons,true_and]
    ring

theorem up211 (L : ℕ) (lo : 2 ≤ L) (odd : L%2 = 1) (f : Seq)
    (formula : factors [1,4,2,1] f = factors [(L-1),(L+1),(L+2),(L+4)] start)
    (fin : Families.Polynomial f) : Unimodal (4*L-2) f := by
  apply positive formula fin (by simp) rfl (by simp; omega) denom421
  intro k hk le
  refine check_gap p211 [(L-1),(L+1),(L+2),(L+4)] L k (by simp; omega) sign_p211 ?_
  intro u h
  let v := 2*L-1-k
  refine ⟨v,?_,?_⟩
  · simp [fits,p211,v]; omega
  · simp only [gap,p211]
    rw [show 2*u+v-5=k by unfold v; omega]
    rw [four b421 (L-1) (L+1) (L+2) (L+4) 2 4 5 7 k L u h
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp

theorem up1111 (L : ℕ) (lo : 1 ≤ L) (f : Seq)
    (formula : factors [1,4,3,2] f = factors [L,(L+1),(L+2),(L+3)] start)
    (fin : Families.Polynomial f) : Unimodal (4*L-4) f := by
  apply positive formula fin (by simp) rfl (by simp; omega) denom432
  intro k hk le
  refine check_gap p1111 [L,(L+1),(L+2),(L+3)] L k (by simp; omega) sign_p1111 ?_
  intro u h
  let v := 2*L-2-k
  refine ⟨v,?_,?_⟩
  · simp [fits,p1111,v]; omega
  · simp only [gap,p1111]
    rw [show 2*u+v-4=k by unfold v; omega]
    rw [four b432 L (L+1) (L+2) (L+3) 3 4 5 6 k L u h
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp
end HookAudit.Thin
