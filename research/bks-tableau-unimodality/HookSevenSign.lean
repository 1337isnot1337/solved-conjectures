import HookIntervals
import HookPacked
import HookThin

/-!
# A sign criterion for tails of size seven

A case records just the tail, its reciprocal curve, the threshold
on L+3 and the exceptions. Read all numerator exponents from the
padded shape at its least admissible row, then translate them by
the change in L. The grid certificate and the initial-row test use
the same exponents.
-/

namespace HookAudit.Seven
open Sporadic Cells Formula Rows
open Five (ext scale_factors)

structure Case where
  t : Shape
  c : Curve
  R : ℕ
  exc : List ℕ

def Case.least (u : Case) := u.t.headD 0

def Case.pad (u : Case) := u.t ++ List.replicate (7-u.t.length) 0

def Case.num (u : Case) (L : ℕ) :=
  (numer u.least u.pad).map fun a => L-u.least+a

def Case.deg (u : Case) (L : ℕ) := 7*(L+3) - (1::u.c.H).sum

def Case.ds (u : Case) := offsets (numer u.least u.pad) ((u.least:ℤ)+3)

def Case.data (u : Case) : Prop :=
  (u.least::u.pad).Pairwise (· ≥ ·) ∧ u.pad.sum = u.pad.length ∧
  (hooks u.pad).Perm (1::u.c.H) ∧ u.c.H.length = 6 ∧
  (numer u.least u.pad).length = 7 ∧
  (numer u.least u.pad).sum = 7*(u.least+3) ∧
  (1::u.c.H).sum ≤ 7*(u.least+3) ∧
  (∀ d ∈ u.ds, -9 ≤ d) ∧ 13 ≤ u.R ∧
  ∀ e ∈ terms u.ds, -10 ≤ e.d ∧ e.d ≤ 10

instance (u : Case) : Decidable u.data := by unfold Case.data; infer_instance

def Case.base (u : Case) : Prop :=
  ∀ L : Fin (u.R-3), u.least ≤ L.val → L.val ∉ u.exc →
    Packed.check (u.num L.val) u.c.H (u.deg L.val / 2) (16 ≤ L.val)

instance (u : Case) : Decidable u.base := by unfold Case.base; infer_instance

def Case.region (u : Case) (g : ℕ) : Prop :=
  succeeds (combined u.c g u.R (terms u.ds))

instance (u : Case) (g : ℕ) : Decidable (u.region g) := by unfold Case.region; infer_instance

def flat (t : Shape) : Prop := t = [7] ∨ t = [1,1,1,1,1,1,1]

instance (t : Shape) : Decidable (flat t) := by unfold flat; infer_instance

def Case.detail (u : Case) : Prop :=
  u.least ≤ 7 ∧ (∀ j ∈ u.exc, j < 16) ∧ (∀ i ∈ u.c.H, i ≤ 7) ∧
  (∀ i : Fin 7, 0 < u.c.value (i.val+2)) ∧ u.c.value 0 = u.c.scale ∧
  (u.c.value 1 = 0 ↔ flat u.t)

instance (u : Case) : Decidable u.detail := by unfold Case.detail; infer_instance

structure Ready (u : Case) : Prop where
  valid : Valid u.c
  data : u.data
  detail : u.detail
  base : u.base
  low : u.region 1
  mid : u.region 2
  high : u.region 3

variable {u : Case} {L : ℕ}

private theorem translated (p : (u.least::u.pad).Pairwise (· ≥ ·)) (lo : u.least ≤ L) :
    numer L u.pad = u.num L ∧ (∀ a ∈ u.num L, 0 < a) := by
  have bound (i : Fin u.pad.length) : width u.pad i.val ≤ u.least := by
    have h := (List.pairwise_cons.mp p).1
    simpa [width,List.getElem?_eq_getElem i.isLt] using h _ (List.getElem_mem i.isLt)
  unfold Case.num numer
  rw [List.map_map]
  constructor
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    have := bound i
    omega
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    simp only [Function.comp_apply]
    have := bound i
    omega

private theorem parameters (data : u.data) (lo : u.least ≤ L) :
    (u.num L).length = 7 ∧
    (u.num L).sum = u.deg L + (1::u.c.H).sum ∧
    (u.deg L:ℤ) + u.c.s + 1 = 7*((L:ℤ)+3) ∧
    offsets (u.num L) ((L:ℤ)+3) = u.ds := by
  obtain ⟨_,_,_,_,len,total,small,_,_,_⟩ := data
  have tr (d : ℕ) (l : List ℕ) :
      (l.map (fun i => d+i)).sum = d*l.length + l.sum := by
    induction l with
    | nil => simp
    | cons i l ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.sum_cons,Nat.mul_succ]; omega
  rw [List.sum_cons] at small
  unfold Case.num Case.deg Curve.s
  rw [tr,len,total,List.sum_cons,List.length_map,len]
  refine ⟨rfl,by omega,by omega,?_⟩
  unfold Case.ds offsets
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  omega

private theorem live (ready : Ready u) (k : ℕ) (lo : 2 ≤ k) : 0 < u.c.value k := by
  have p := ready.valid.hooks
  have d := ready.valid.denom
  have s := ready.valid.bounds.1
  unfold Curve.s at s
  obtain ⟨_,_,small,startup,_⟩ := ready.detail
  obtain ⟨a,H,eq⟩ : ∃ a H, u.c.H = a::H := by
    cases e : u.c.H with
    | nil => simp [e] at s
    | cons a H => exact ⟨a,H,rfl⟩
  rw [eq] at p d small
  have inc : ∀ i, 0 ≤ diff a u.c.value i := by
    apply Five.positive_of_factors H (fun i h => p i (List.mem_cons_of_mem _ h))
    intro i
    rw [← show factors (a::H) u.c.value = factors H (diff a u.c.value) from rfl,d]
    have := ready.valid.bounds.2.2.1
    simp only [start]
    split <;> simp; omega
  have le := small a List.mem_cons_self
  have pos := p a List.mem_cons_self
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases first : k < 9
    · have v := startup ⟨k-2,by omega⟩
      simpa only [Nat.sub_add_cancel lo] using v
    have v := inc k
    rw [diff,ite_eq_left (show a ≤ k by omega)] at v
    exact lt_of_lt_of_le (ih (k-a) (by omega) (by omega)) (sub_nonneg.mp v)

private theorem early (k : ℕ) (A : List ℕ) (p : ∀ i ∈ A, k < i) (f : Seq) :
    factors A f k = f k := by
  induction A generalizing f with
  | nil => rfl
  | cons a A ih =>
    rw [factors,ih (fun i hi => p i (List.mem_cons_of_mem a hi))]
    have := p a List.mem_cons_self
    simp [diff,show ¬a ≤ k by omega]

private theorem large (ready : Ready u) (N : List ℕ) (r : ℤ) (k : ℕ)
    (long : u.R ≤ r) (hi : 2*(k:ℤ)+u.c.s < 7*r) (eq : offsets N r = u.ds) :
    0 ≤ factors N u.c.value k ∧ (2 ≤ k → 0 < factors N u.c.value k) := by
  obtain ⟨_,_,_,_,_,_,_,bound,big,h⟩ := ready.data
  have read (f : Seq) : f k = ext f k := by simp [ext]
  by_cases first : 2*(k:ℤ)+u.c.s < 2*r-1
  · have far : ∀ i ∈ N, k < i := by
      intro i hi
      have b : (i:ℤ)-r ∈ u.ds := by
        rw [← eq]
        exact List.mem_map_of_mem hi
      have := bound _ b
      have := ready.valid.bounds.1
      omega
    rw [early k N far]
    refine ⟨?_,live ready k⟩
    rw [read u.c.value]
    exact nonneg ready.valid _
  suffices 0 < factors N u.c.value k from ⟨this.le,fun _ => this⟩
  rw [read (factors N _),expand N _ r,eq]
  by_cases low : 2*(k:ℤ)+u.c.s ≤ 4*r
  · exact interval ready.valid 1 _ r k _ (by decide) (by omega) long
      (by norm_num [bot]; omega) (by norm_num [cap]; omega) h ready.low
  by_cases mid : 2*(k:ℤ)+u.c.s ≤ 6*r
  · exact interval ready.valid 2 _ r k _ (by decide) (by omega) long
      (by norm_num [bot]; omega) (by norm_num [cap]; omega) h ready.mid
  exact interval ready.valid 3 _ r k _ (by decide) (by omega) long
    (by norm_num [bot]; omega) (by norm_num [cap]; omega) h ready.high

theorem scaled (ready : Ready u) (f : Seq)
    (formula : factors (1::u.c.H) f = factors (u.num L) start) (k : ℕ) :
    u.c.scale * diff 1 f k = factors (u.num L) u.c.value k := by
  have v := ready.valid
  have prod : factors u.c.H (fun k => u.c.scale * diff 1 f k) =
      factors u.c.H (factors (u.num L) u.c.value) := by
    rw [← factors_append, factors_perm List.perm_append_comm, factors_append, v.denom,
      scale_factors,scale_factors]
    exact congrArg (fun g : Seq => fun i => u.c.scale*g i) formula
  apply Int.modEq_zero_iff.mp
  exact cancel_all (m := 0) (K := k) v.hooks
    (a := fun i => u.c.scale * diff 1 f i)
    (by rw [prod]; exact fun _ _ => Int.ModEq.rfl) k le_rfl

theorem signs (ready : Ready u) (lo : u.least ≤ L) (good : L ∉ u.exc)
    (f : Seq) (formula : factors (1::u.c.H) f = factors (u.num L) start)
    (k : ℕ) (le : k ≤ u.deg L / 2) :
    0 ≤ diff 1 f k ∧ (16 ≤ L → 2 ≤ k → 0 < diff 1 f k) := by
  obtain ⟨len,_,near,shifts⟩ := parameters ready.data lo
  by_cases short : L+3 < u.R
  · have ok := ready.base ⟨L,by omega⟩ lo good
    exact Packed.correct ok len ready.data.2.2.2.1 ready.valid.hooks (diff 1 f) formula k le
  have e := large ready _ _ k (by omega : (u.R:ℤ) ≤ (L:ℤ)+3) (by omega) shifts
  rw [← scaled ready f formula] at e
  have pos := ready.valid.bounds.2.2.1
  exact ⟨nonneg_of_mul_nonneg_right e.1 pos,fun _ hk => pos_of_mul_pos_right (e.2 hk) pos.le⟩

private theorem increasing (ready : Ready u) (lo : u.least ≤ L) (good : L ∉ u.exc)
    (f : Seq) (formula : factors (1::u.c.H) f = factors (u.num L) start)
    (fin : Families.Polynomial f) : Unimodal (u.deg L) f := by
  obtain ⟨len,deg,_⟩ := parameters ready.data lo
  have lh := ready.data.2.2.2.1
  have pos : ∀ i ∈ 1::u.c.H, 0 < i := by simpa using ready.valid.hooks
  have sym := Families.symmetric formula pos (by simp [len,lh]) deg fin
  apply (symmetric_test sym).mpr
  intro k pk le
  have e := (signs ready lo good f formula k le).1
  rw [diff,ite_eq_left pk] at e
  exact sub_nonneg.mp e

theorem up (ready : Ready u) (lo : u.least ≤ L) (good : L ∉ u.exc) :
    Unimodal (limit (L::u.t)) (distribution (diagram (L::u.t))) := by
  obtain ⟨p,sz,den,_⟩ := ready.data
  obtain ⟨num,pos⟩ := translated p lo
  have p' : (L::u.pad).Pairwise (· ≥ ·) := by
    obtain ⟨h,e⟩ := List.pairwise_cons.mp p
    exact List.pairwise_cons.mpr ⟨fun j hj => le_trans (h j hj) lo,e⟩
  have eq := Thin.pad_nil (L::u.t) (7-u.t.length)
  have same : limit (L::u.t) = limit (L::u.pad) := by simp [limit,Case.pad]
  rw [← eq,same]
  change Unimodal (limit (L::u.pad)) (distribution (diagram (L::u.pad)))
  exact Formula.pass p' sz num den pos (parameters ready.data lo).2.1 (increasing ready lo good)

theorem unit_coeff {a : Shape} (p : a.Pairwise (· ≥ ·)) :
    coefficients a (shift a) = 1 := by
  have e := congrFun (normalized (decreasing p)).2 0
  rw [early _ _ (hooks_pos _),early _ _ (numbers_pos _)] at e
  simpa [shifted,start] using e

private theorem same_degree {a b : Shape} (p : a.Pairwise (· ≥ ·))
    (q : b.Pairwise (· ≥ ·)) (e : coefficients a = coefficients b) :
    shift a = shift b ∧ degreeOf a = degreeOf b := by
  have s : shift a = shift b := by
    rcases lt_trichotomy (shift a) (shift b) with lt|eq|gt
    · have z := (normalized (decreasing q)).1 _ lt
      rw [← e,unit_coeff p] at z
      contradiction
    · exact eq
    · have z := (normalized (decreasing p)).1 _ gt
      rw [e,unit_coeff q] at z
      contradiction
  have pol : g a.sum a 0 = g b.sum b 0 := by
    apply Polynomial.ext
    intro i
    simpa only [generating] using congrFun e i
  have d := (degree_exact (decreasing p)).2.1
  rw [pol,(degree_exact (decreasing q)).2.1,s] at d
  exact ⟨s,(Nat.add_right_cancel d).symm⟩

/-- Transfer the cancelled formula back to the shape with no padding. -/
theorem equation (ready : Ready u) (lo : u.least ≤ L)
    (p : (L::u.t).Pairwise (· ≥ ·)) :
    degreeOf (L::u.t) = u.deg L ∧
    factors (1::u.c.H) (shifted (L::u.t) (shift (L::u.t))) = factors (u.num L) start := by
  obtain ⟨pad,sz,den,_⟩ := ready.data
  obtain ⟨num,pos⟩ := translated pad lo
  have q : (L::u.pad).Pairwise (· ≥ ·) := by
    obtain ⟨h,e⟩ := List.pairwise_cons.mp pad
    exact List.pairwise_cons.mpr ⟨fun j hj => le_trans (h j hj) lo,e⟩
  have eq : diagram (L::u.pad) = diagram (L::u.t) := Thin.pad_nil (L::u.t) _
  have c : coefficients (L::u.pad) = coefficients (L::u.t) := by
    rw [← original p,← original q,eq]
  obtain ⟨s,d⟩ := same_degree q p c
  obtain ⟨form,deg⟩ := shorten L _ q sz (by rw [num]; exact pos)
  rw [num,den.sum_eq,d,(parameters ready.data lo).2.1] at deg
  refine ⟨(Nat.add_right_cancel deg).symm,?_⟩
  rw [num,factors_perm den,s] at form
  unfold shifted at form ⊢
  rw [c] at form
  exact form

/-- After the first coefficient, both the initial equality criterion
and the strict comparisons are determined by the finite certificates. -/
theorem rise (ready : Ready u) (long : 16 ≤ L)
    (f : Seq) (form : factors (1::u.c.H) f = factors (u.num L) start) :
    (f 1 = f 0 ↔ flat u.t) ∧ ∀ k, 2 ≤ k → k ≤ u.deg L / 2 → f (k-1) < f k := by
  obtain ⟨small,ex,_,_,_,tie⟩ := ready.detail
  have lo : u.least ≤ L := by omega
  have good : L ∉ u.exc := fun h => (not_lt.mpr long) (ex L h)
  constructor
  · have far : ∀ i ∈ u.num L, 1 < i := by
      intro i h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      omega
    have e := scaled ready f form 1
    rw [early _ _ far,diff,ite_eq_left (by decide),Nat.sub_self] at e
    rw [← tie,← e,mul_eq_zero,or_iff_right (ne_of_gt ready.valid.bounds.2.2.1),sub_eq_zero]
  intro k hk le
  have z := (signs ready lo good f form k le).2 long hk
  rw [diff,ite_eq_left (by omega)] at z
  exact sub_pos.mp z

end HookAudit.Seven
