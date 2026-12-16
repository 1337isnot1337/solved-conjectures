module

public import Conjectures.MajorityRegular.ProfileGrid
public import Conjectures.MajorityRegular.ProfileDual

/-!
# Counting by adding one draw at a time
-/

@[expose] public section

/-! Counting profiles by adjoining one draw at a time. -/
namespace RegularMajority.Paired.Counts
noncomputable section
open Finset

abbrev Plane := ℕ → ℕ → ℕ
def liftP (p : Plane) (i j k : ℕ) := p i (j+k) * (j+k).choose j
def dec (p : Plane) (i t : ℕ) := if t = 0 then 0 else p i (t-1)

lemma bin_step (p : Plane) (i j k : ℕ) :
    liftP (dec p) i j k = pushY (liftP p) i j k + pushZ (liftP p) i j k := by
  cases j with
  | zero =>
    cases k <;> simp [liftP,dec,pushY,pushZ]
  | succ j =>
    cases k with
    | zero => simp [liftP,dec,pushY,pushZ]
    | succ k =>
      have eq : j+1+(k+1) = j+k+1+1 := by omega
      simp only [pushY,pushZ,ite_eq_right (Nat.succ_ne_zero _),liftP,dec,
        Nat.add_sub_cancel,eq,Nat.add_right_comm j 1 k,
        Nat.choose_succ_succ',Nat.add_assoc j k 1]
      simp [Nat.mul_add]

def c1 (n d i t : ℕ) : ℕ :=
  if i+t ≤ n+d then d.choose (n+d-(i+t)) * n.choose i else 0
def c2 (n d i t : ℕ) : ℕ :=
  if i+t ≤ n+d then d.choose (n+d-(i+t)) * 2^(n+d-(i+t)) * n.choose t else 0

lemma one_eq (n d : ℕ) : one n d = liftP (c1 n d) := by
  funext i j k
  unfold one liftP c1
  rw [← Nat.add_assoc]
  split <;> simp

lemma both_eq (n d : ℕ) : both n d = liftP (c2 n d) := by
  funext i j k
  unfold both liftP c2
  rw [← Nat.add_assoc]
  split <;> simp

lemma c1_add (n d i t : ℕ) :
    c1 n (d+1) i t = c1 n d i t + dec (c1 n d) i t := by
  unfold dec c1
  by_cases h : i+t ≤ n+d
  · rw [ite_eq_left (by omega),ite_eq_left h,show n+(d+1)-(i+t) = n+d-(i+t)+1 by omega,
      Nat.choose_succ_succ',Nat.add_mul]
    by_cases ht : t = 0
    · subst t
      rw [ite_eq_left rfl]
      by_cases he : n < i
      · simp [Nat.choose_eq_zero_of_lt he]
      rw [Nat.choose_eq_zero_of_lt (show d < n+d-(i+0)+1 by omega)]
      simp
    · rw [ite_eq_right ht,ite_eq_left (by omega),show n+d-(i+(t-1)) = n+d-(i+t)+1 by omega]
  · by_cases h' : i+t = n+d+1
    · rw [ite_eq_left (by omega),ite_eq_right h,show n+(d+1)-(i+t) = 0 by omega]
      split
      · rw [Nat.choose_eq_zero_of_lt (show n < i by omega)]
        simp
      · rw [ite_eq_left (by omega),show n+d-(i+(t-1)) = 0 by omega]
        simp
    · rw [ite_eq_right (by omega),ite_eq_right h,ite_eq_right (show ¬i+(t-1) ≤ n+d by omega)]
      simp

lemma c2_add (n d i t : ℕ) : c2 n (d+1) i t =
    2*c2 n d i t + if i = 0 then 0 else c2 n d (i-1) t := by
  unfold c2
  by_cases h : i+t ≤ n+d
  · rw [ite_eq_left (by omega),ite_eq_left h,show n+(d+1)-(i+t) = n+d-(i+t)+1 by omega,
      Nat.choose_succ_succ']
    by_cases hi : i = 0
    · rw [ite_eq_left hi]
      by_cases he : n < t
      · simp [Nat.choose_eq_zero_of_lt he]
      rw [Nat.choose_eq_zero_of_lt (show d < n+d-(i+t)+1 by omega),pow_succ]
      ring
    · rw [ite_eq_right hi,ite_eq_left (by omega),show n+d-(i-1+t) = n+d-(i+t)+1 by omega,pow_succ]
      ring
  · by_cases h' : i+t = n+d+1
    · rw [ite_eq_left (by omega),ite_eq_right h,show n+(d+1)-(i+t) = 0 by omega]
      split
      · rw [Nat.choose_eq_zero_of_lt (show n < t by omega)]
        simp
      · rw [ite_eq_left (by omega),show n+d-(i-1+t) = 0 by omega]
        simp
    · rw [ite_eq_right (by omega),ite_eq_right h,ite_eq_right (show ¬i-1+t ≤ n+d by omega)]
      simp

def ordinary (n i t : ℕ) := if i+t = n then n.choose i else 0
lemma start (n : ℕ) : one n 0 = liftP (ordinary n) ∧ both n 0 = liftP (ordinary n) := by
  have h : c1 n 0 = ordinary n ∧ c2 n 0 = ordinary n := by
    constructor <;> funext i t <;> simp only [c1,c2,ordinary,add_zero] <;>
      rcases lt_trichotomy (i+t) n with h|h|h
    all_goals try simp [h.ne,h.le,Nat.choose_eq_zero_of_lt (show 0 < n-(i+t) by omega)]
    all_goals try simp [h, ← Nat.choose_symm (show t ≤ n by omega),
      show n-t = i by omega]
    all_goals simp [h.ne',not_le.mpr h]
  rw [one_eq,both_eq,h.1,h.2]
  exact ⟨rfl,rfl⟩

lemma ord_add (n i t : ℕ) :
    ordinary (n+1) i t = (if i = 0 then 0 else ordinary n (i-1) t) + dec (ordinary n) i t := by
  cases i with
  | zero => cases t <;> simp [ordinary,dec]
  | succ i =>
    cases t with
    | zero => by_cases h : i = n <;> simp [ordinary,dec,h]
    | succ t =>
      simp only [dec,ordinary,Nat.succ_ne_zero,ite_false,
        Nat.succ_add,Nat.add_succ,Nat.succ.injEq,Nat.choose_succ_succ]
      simp only [Nat.add_zero,Nat.succ_sub_one]
      split_ifs <;> omega

def A (p : Cube) (i j k : ℕ) := pushX p i j k + (pushY p i j k + pushZ p i j k)
def B (p : Cube) (i j k : ℕ) := p i j k + (pushY p i j k + pushZ p i j k)
def C (p : Cube) (i j k : ℕ) := p i j k + p i j k + pushX p i j k

lemma roll_one (n d : ℕ) : one n (d+1) = B (one n d) := by
  rw [one_eq,one_eq]
  funext i j k
  rw [B,← bin_step]
  simp only [liftP,c1_add,add_mul]

lemma roll_both (n d : ℕ) : both n (d+1) = C (both n d) := by
  rw [both_eq,both_eq]
  funext i j k
  simp only [C,pushX,liftP,c2_add,two_mul]
  split <;> ring

lemma roll_ord (n : ℕ) : liftP (ordinary (n+1)) = A (liftP (ordinary n)) := by
  funext i j k
  rw [A,← bin_step]
  simp only [pushX,liftP,ord_add]
  split <;> ring

end
end RegularMajority.Paired.Counts

namespace RegularMajority.Paired.Counts
noncomputable section

lemma one_band (n d : ℕ) (h : n+d ≤ 75) : band (one n d) 75 := by
  intro i j k e
  unfold one at e
  split at e
  · omega
  contradiction

lemma both_band (n d : ℕ) (h : n+d ≤ 75) : band (both n d) 75 := by
  intro i j k e
  unfold both at e
  split at e
  · omega
  contradiction

def F0 (f : Profile) (i j k : ℕ) := f (i+1) j k + (f i (j+1) k + f i j (k+1))
def F1 (f : Profile) (i j k : ℕ) := f i j k + (f i (j+1) k + f i j (k+1))
def F2 (f : Profile) (i j k : ℕ) := f i j k + (f i j k + f (i+1) j k)

lemma dot_ord (n : ℕ) (hn : n ≤ 75) (f : Profile) :
    dot (liftP (ordinary (n+1))) f = dot (liftP (ordinary n)) (F0 f) := by
  have h : band (liftP (ordinary n)) 75 := (start n).1 ▸ one_band n 0 hn
  rw [roll_ord]
  unfold A F0
  simp only [dot_add,dot_sum,push_x _ h,push_y _ h,push_z _ h]

lemma dot_one (n d : ℕ) (hn : n+d ≤ 75) (f : Profile) :
    dot (one n (d+1)) f = dot (one n d) (F1 f) := by
  have h := one_band n d hn
  rw [roll_one]
  unfold B F1
  simp only [dot_add,dot_sum,push_y _ h,push_z _ h]

lemma dot_both (n d : ℕ) (hn : n+d ≤ 75) (f : Profile) :
    dot (both n (d+1)) f = dot (both n d) (F2 f) := by
  have h := both_band n d hn
  rw [roll_both]
  unfold C F2
  simp only [dot_add,dot_sum,push_x _ h,add_assoc]

open Finset
lemma dot_empty (f : Profile) :
    dot (liftP (ordinary 0)) f = f 0 0 0 := by
  have e (i j k : ℕ) : liftP (ordinary 0) i j k =
      if i = 0 then if j = 0 then if k = 0 then 1 else 0 else 0 else 0 := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hk : k = 0 <;>
      simp [liftP,ordinary,hi,hj,hk]
  simp [dot,e,ite_mul]

lemma dot_rot (p : Cube) (f : Profile) : dot (rot p) f = dot p (fun i j k => f j i k) := by
  unfold dot rot
  rw [sum_comm]

lemma dot_turn (d : ℕ) (f : Profile) : dot (oz d) f = dot (ox d) (fun i j k => f j k i) := by
  unfold dot oz
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]

lemma dot_exact (f : Profile) :
    dot (liftP (ordinary 76)) (fun i j k => if i = 38 then f i j k else 0) =
    ((76 : ℕ).choose 38 : ℝ) * dot goal f := by
  simp only [dot,mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => ?_)))
  by_cases hi : i = 38
  · subst i
    have e : 38+(j+k) = 76 ↔ j+k = 38 := by omega
    simp [goal,liftP,ordinary,e]
    split
    next h => rw [h]; ring
    next => ring
  simp [goal,hi]

end
end RegularMajority.Paired.Counts

namespace RegularMajority.Paired.Counts
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X]

lemma ternary (v : X) (a : Label) (f : Draw X → ℝ)
    (h : ∀ c d : Draw X, (∀ x, x ≠ v → c x = d x) → f c = f d) :
    3 * (∑ c, if c v = a then f c else 0) = ∑ c, f c := by
  have e := balanced v a f h
  rw [← sub_eq_zero,mul_sum,← sum_sub_distrib]
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro c _
  split <;> ring

structure Order (a b c : Label) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

lemma Order.cases {a b c : Label} (h : Order a b c) (z : Label) : z = a ∨ z = b ∨ z = c := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  unfold Label at *
  omega

def value (a b c : Label) (J K : Finset X) (f : Profile) :=
  ∑ u : Draw X, f (hits J (fun _ => a) u) (hits K (fun _ => b) u) (hits K (fun _ => c) u)

def put (p : Bool) (v : X) (J : Finset X) := if p then insert v J else J
def tick (p : Bool) (i : ℕ) := if p then i+1 else i

omit [Fintype X] in
lemma hit_put {v : X} {J : Finset X} (h : v ∉ J) (p : Bool) (a : Label) (u : Draw X) :
    hits (put p v J) (fun _ => a) u =
      if u v = a then tick p (hits J (fun _ => a) u) else hits J (fun _ => a) u := by
  by_cases e : u v = a <;> cases p <;> simp [put,tick,hits,filter_insert,e,h]

lemma add_draw {a b c : Label} (o : Order a b c) {v : X} {J K : Finset X}
    (hj : v ∉ J) (hk : v ∉ K) (p q : Bool) (f : Profile) :
    3 * value a b c (put p v J) (put q v K) f =
      value a b c J K (fun i j k => f (tick p i) j k + (f i (tick q j) k + f i j (tick q k))) := by
  let w := fun (g : Profile) (u : Draw X) =>
    g (hits J (fun _ => a) u) (hits K (fun _ => b) u) (hits K (fun _ => c) u)
  have rule (d : Label) (g : Profile) : 3 * (∑ u, if u v = d then w g u else 0) = ∑ u, w g u := by
    apply ternary
    intro u u' e
    have ee {A : Finset X} (hv : v ∉ A) (z : Label) :
        hits A (fun _ => z) u = hits A (fun _ => z) u' := by
      unfold hits
      congr 1
      exact filter_congr fun x hx => by rw [e x (fun h => hv (h ▸ hx))]
    unfold w
    rw [ee hj,ee hk,ee hk]
  let r : Profile := fun i j k => f (tick p i) j k
  let s : Profile := fun i j k => f i (tick q j) k
  let t : Profile := fun i j k => f i j (tick q k)
  have e : value a b c (put p v J) (put q v K) f =
      (∑ u, if u v = a then w r u else 0) +
       ((∑ u, if u v = b then w s u else 0) + (∑ u, if u v = c then w t u else 0)) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [hit_put hj,hit_put hk,hit_put hk]
    rcases o.cases (u v) with h|h|h <;>
      simp [h,o.ab,o.ac,o.bc,o.ab.symm,o.ac.symm,o.bc.symm,w,r,s,t]
  rw [e,mul_add,mul_add,rule a r,rule b s,rule c t,← sum_add_distrib,← sum_add_distrib]
  rfl

variable {a b c : Label} {J D : Finset X}
theorem plain_draw (o : Order a b c) (h : J.card ≤ 76) (f : Profile) :
    3^J.card * value a b c J J f =
      Fintype.card (Draw X) * dot (liftP (ordinary J.card)) f := by
  induction J using Finset.induction_on generalizing f with
  | empty => simp [value,hits,dot_empty]
  | @insert v J hv ih =>
    rw [card_insert_of_notMem hv] at h ⊢
    have step : 3 * value a b c (insert v J) (insert v J) f = value a b c J J (F0 f) :=
      add_draw o hv hv true true f
    rw [pow_succ,mul_assoc,step,dot_ord J.card (by omega)]
    exact ih (by omega) _

theorem one_draw (o : Order a b c) (h : J.card+D.card ≤ 76) (e : Disjoint J D) (f : Profile) :
    3^(J.card+D.card) * value a b c J (J ∪ D) f =
      Fintype.card (Draw X) * dot (one J.card D.card) f := by
  induction D using Finset.induction_on generalizing f with
  | empty => simpa only [card_empty,add_zero,union_empty,(start J.card).1] using
      (plain_draw o (J := J) (by simpa using h) f)
  | @insert v D hv ih =>
    rw [card_insert_of_notMem hv] at h ⊢
    have hj := (disjoint_insert_right.mp e).1
    have hk : v ∉ J ∪ D := by simp [hj,hv]
    have st : 3 * value a b c J (insert v (J ∪ D)) f = value a b c J (J ∪ D) (F1 f) :=
      add_draw o hj hk false true f
    rw [← add_assoc,pow_succ,mul_assoc,union_insert,st,dot_one _ _ (by omega)]
    exact ih (by omega) (disjoint_insert_right.mp e).2 _

theorem both_draw (o : Order a b c) (h : J.card+D.card ≤ 76) (e : Disjoint J D) (f : Profile) :
    3^(J.card+D.card) * value a b c (J ∪ D) J f =
      Fintype.card (Draw X) * dot (both J.card D.card) f := by
  induction D using Finset.induction_on generalizing f with
  | empty => simpa only [card_empty,add_zero,union_empty,(start J.card).2] using
      (plain_draw o (J := J) (by simpa using h) f)
  | @insert v D hv ih =>
    rw [card_insert_of_notMem hv] at h ⊢
    have hj := (disjoint_insert_right.mp e).1
    have hk : v ∉ J ∪ D := by simp [hj,hv]
    have st : 3 * value a b c (insert v (J ∪ D)) J f = value a b c (J ∪ D) J (F2 f) := by
      have z := add_draw o hk hj true false f
      unfold F2
      simpa only [put,tick,ite_true,Bool.false_eq_true,ite_false,
        add_comm,add_left_comm,add_assoc] using z
    rw [← add_assoc,pow_succ,mul_assoc,union_insert,st,dot_both _ _ (by omega)]
    exact ih (by omega) (disjoint_insert_right.mp e).2 _

end
end RegularMajority.Paired.Counts
