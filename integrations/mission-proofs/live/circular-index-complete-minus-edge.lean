import Definitions.Def_Prove2MeCircularMinusEdge

open Prove2MeCircularMinusEdge
open scoped BigOperators


/-! The exact gap sum and saturation in the recorded run argument.
This layer is arithmetic; actual edge-position hypotheses are passed
explicitly and must be proved at the graph-level application. -/

namespace CircularCompleteMinusEdge

open scoped BigOperators

def runStep {m : ℕ} (p : Fin (m+1)→ℕ) (i : Fin m) : ℕ :=
  p i.succ - p i.castSucc

def stepQuotient {m : ℕ} (n : ℕ) (p : Fin (m+1)→ℕ) (i : Fin m) : ℕ :=
  runStep p i / n

private theorem castSucc_lt_succ_index {m : ℕ} (i : Fin m) : i.castSucc < i.succ := by
  exact Nat.lt_succ_self i.val

theorem position_span_eq_sum_runStep {m : ℕ} (p : Fin (m+1)→ℕ) (hp : StrictMono p) :
    p (Fin.last m)-p 0 = ∑ i,runStep p i := by
  have hApply (i : Fin m) : runStep p i + p i.castSucc = p i.succ :=
    Nat.sub_add_cancel (hp (castSucc_lt_succ_index i)).le
  have h : (∑ i : Fin m,(runStep p i + p i.castSucc)) = ∑ i : Fin m,p i.succ :=
    Finset.sum_congr rfl (fun i _ => hApply i)
  rw [Finset.sum_add_distrib] at h
  have he : p 0 + (∑ i : Fin m,p i.succ) =
      (∑ i : Fin m,p i.castSucc) + p (Fin.last m) := by
    rw [← Fin.sum_univ_succ p, ← Fin.sum_univ_castSucc p]
  omega

theorem position_span_eq_quotient_sum {n m : ℕ} (p : Fin (m+1)→ℕ)
    (hp : StrictMono p) (hm : ∀ i,runStep p i % n=1) :
    p (Fin.last m)-p 0 = m+n*(∑ i,stepQuotient n p i) := by
  rw [position_span_eq_sum_runStep p hp]
  have he (i : Fin m) : runStep p i=1+n*stepQuotient n p i := by
    have h := Nat.mod_add_div (runStep p i) n
    rw [hm i] at h
    exact h.symm
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

def jumpCount {m : ℕ} (n : ℕ) (p : Fin (m+1)→ℕ) : ℕ :=
  (Finset.univ.filter fun i => 0 < stepQuotient n p i).card

theorem jumpCount_le_quotient_sum {n m : ℕ} (p : Fin (m+1)→ℕ) :
    jumpCount n p ≤ ∑ i,stepQuotient n p i := by
  rw [jumpCount,Finset.card_filter]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

theorem saturation_steps_one_or_next_period {n m : ℕ} (p : Fin (m+1)→ℕ)
    (hm : ∀ i,runStep p i % n=1)
    (he : jumpCount n p=∑ i,stepQuotient n p i) :
    ∀ i,runStep p i=1 ∨ runStep p i=1+n := by
  intro i
  have hp : ∀ j : Fin m,(if 0 < stepQuotient n p j then (1:ℕ) else 0) ≤ stepQuotient n p j :=
    fun j => by split_ifs <;> omega
  let f (j : Fin m) := if 0 < stepQuotient n p j then (1:ℕ) else 0
  have hQ : stepQuotient n p i ≤ 1 := by
    by_contra! hn
    have hL : f i < stepQuotient n p i := by
      dsimp [f]
      split_ifs <;> omega
    have hs : (∑ j,f j)<∑ j,stepQuotient n p j :=
      Finset.sum_lt_sum (fun j _ => hp j) ⟨i,Finset.mem_univ _,hL⟩
    rw [jumpCount,Finset.card_filter] at he
    exact (ne_of_lt hs) he
  have hMod := Nat.mod_add_div (runStep p i) n
  rw [hm i] at hMod
  change 1+n*stepQuotient n p i=runStep p i at hMod
  have hz : stepQuotient n p i=0 ∨ stepQuotient n p i=1 := by omega
  rcases hz with h|h
  · exact Or.inl (by simpa [h] using hMod.symm)
  · exact Or.inr (by simpa [h] using hMod.symm)

/-- Genus-independent arithmetic of a normal vertex's run slack:
under the exact ambient length, the first/last boundary slack is a
multiple of the color period and subtracts from the run capacity. -/
theorem run_slack_and_capacity {n m N M : ℕ} (hn : 0 < n) (p : Fin (m+1)→ℕ)
    (hp : StrictMono p) (hEnd : p (Fin.last m) ≤ N)
    (hm : ∀ i,runStep p i % n=1) (hSize : N=m+n*M) :
    ∃ q : ℕ, p 0+(N-p (Fin.last m))=n*q ∧ jumpCount n p+1 ≤ M+1-q := by
  let T := ∑ i,stepQuotient n p i
  have hSpan : p (Fin.last m)-p 0=m+n*T := position_span_eq_quotient_sum p hp hm
  have hProd : n*T ≤ n*M := by omega
  have hT : T ≤ M := Nat.le_of_mul_le_mul_left hProd hn
  refine ⟨M-T,?_,?_⟩
  · rw [Nat.mul_sub_left_distrib]
    have hP : p 0 ≤ p (Fin.last m) := hp.monotone (Fin.zero_le _)
    omega
  · have hj : jumpCount n p ≤ T := jumpCount_le_quotient_sum p
    omega

theorem run_steps_of_saturated_capacity {n m N M q : ℕ} (hn : 0 < n)
    (p : Fin (m+1)→ℕ) (hp : StrictMono p) (hEnd : p (Fin.last m) ≤ N)
    (hm : ∀ i,runStep p i % n=1) (hSize : N=m+n*M)
    (hSlack : p 0+(N-p (Fin.last m))=n*q)
    (hRun : jumpCount n p+1=M+1-q) :
    ∀ i,runStep p i=1 ∨ runStep p i=1+n := by
  let T := ∑ i,stepQuotient n p i
  have hp0 : p 0 ≤ p (Fin.last m) := hp.monotone (Fin.zero_le _)
  have hSpan : p (Fin.last m)-p 0=m+n*T := position_span_eq_quotient_sum p hp hm
  have hmT : n*T ≤ n*M := by omega
  have hT : T ≤ M := Nat.le_of_mul_le_mul_left hmT hn
  have he : n*q=n*(M-T) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hq : q=M-T := le_antisymm (Nat.le_of_mul_le_mul_left he.le hn)
    (Nat.le_of_mul_le_mul_left he.ge hn)
  apply saturation_steps_one_or_next_period p hm
  change jumpCount n p=T
  omega

end CircularCompleteMinusEdge


/-! Track the two types of step in the literal chronological
enumeration. The prefix endpoint identity is the arithmetic
part of the row-interval representation in Step 5(3). -/

namespace CircularCompleteMinusEdge
open scoped BigOperators

def edgeStepPrefix {m : ℕ} (p : Fin (m+1)→ℕ) (long : Bool) (a : Fin (m+1)) : ℕ :=
  ∑ k ∈ Finset.range a.val, if hk : k < m then
    if decide (runStep p ⟨k,hk⟩≠1)=long then 1 else 0 else 0

theorem edgeStepPrefix_zero {m : ℕ} (p : Fin (m+1)→ℕ) (long : Bool) :
    edgeStepPrefix p long 0=0 := by simp [edgeStepPrefix]

theorem edgeStepPrefix_succ {m : ℕ} (p : Fin (m+1)→ℕ) (long : Bool) (i : Fin m) :
    edgeStepPrefix p long i.succ = edgeStepPrefix p long i.castSucc +
      (if decide (runStep p i≠1)=long then 1 else 0) := by
  unfold edgeStepPrefix
  change (∑ k ∈ Finset.range (i.val+1), if hk : k < m then
    if decide (runStep p ⟨k,hk⟩≠1)=long then 1 else 0 else 0)=_
  rw [Finset.sum_range_succ]
  simp [i.isLt]

/-- Position after a prefix equals the first position plus the
number of unit steps plus the period times the number of jumps. -/
theorem exact_two_gap_prefix_position {m P : ℕ} (p : Fin (m+1)→ℕ) (hp : StrictMono p)
    (hG : ∀ j,runStep p j=1 ∨ runStep p j=P) (hP : 2 ≤ P) (a : Fin (m+1)) :
    (edgeStepPrefix p false a+edgeStepPrefix p true a)=a.val ∧
      p a=p 0+edgeStepPrefix p false a+P*edgeStepPrefix p true a := by
  induction a using Fin.induction with
  | zero => simp [edgeStepPrefix_zero]
  | succ i ih =>
    have hs : p i.castSucc + runStep p i=p i.succ := by
      have hh : p i.castSucc ≤ p i.succ := (hp (show i.castSucc < i.succ from Nat.lt_succ_self _)).le
      unfold runStep
      omega
    rw [edgeStepPrefix_succ,edgeStepPrefix_succ]
    rcases hG i with e|e
    · simp [e]
      constructor
      · have hI := ih.1
        change edgeStepPrefix p false i.castSucc+edgeStepPrefix p true i.castSucc=i.val at hI
        change edgeStepPrefix p false i.castSucc+1+edgeStepPrefix p true i.castSucc=i.val+1
        omega
      · have hh := ih.2
        omega
    · have he : runStep p i≠1 := by omega
      simp [he,Nat.mul_add]
      constructor
      · have hI := ih.1
        change edgeStepPrefix p false i.castSucc+edgeStepPrefix p true i.castSucc=i.val at hI
        change edgeStepPrefix p false i.castSucc+(edgeStepPrefix p true i.castSucc+1)=i.val+1
        omega
      · have hh := ih.2
        omega

end CircularCompleteMinusEdge


/-! Prefix counts have no holes. With the number of short steps
fixed, the possible jump counts form a closed integer interval;
this explains the row intervals in the actual table. -/

namespace CircularCompleteMinusEdge

theorem edgeStepPrefix_monotone {m : ℕ} (p : Fin (m+1)→ℕ) (long : Bool) :
    Monotone (edgeStepPrefix p long) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [edgeStepPrefix_succ]
  exact Nat.le_add_right _ _

theorem edgeStepPrefix_attains_below {m : ℕ} (p : Fin (m+1)→ℕ) (long : Bool)
    (a : Fin (m+1)) (g : ℕ) (hg : g ≤ edgeStepPrefix p long a) :
    ∃ i : Fin (m+1),i ≤ a ∧ edgeStepPrefix p long i=g := by
  induction a using Fin.induction with
  | zero =>
    rw [edgeStepPrefix_zero] at hg
    exact ⟨0,le_rfl,(edgeStepPrefix_zero p long).trans (Nat.eq_zero_of_le_zero hg).symm⟩
  | succ i ih =>
    by_cases hPrev : g ≤ edgeStepPrefix p long i.castSucc
    · obtain ⟨j,hj,he⟩ := ih hPrev
      exact ⟨j,hj.trans (show i.castSucc  ≤  i.succ from Nat.le_succ _),he⟩
    · refine ⟨i.succ,le_rfl,?_⟩
      rw [edgeStepPrefix_succ] at hg ⊢
      split_ifs at hg ⊢ <;> omega

/-- For each feasible short-step count, the jump coordinate
runs through every integer between the first and last occurrence
of that count. This identifies the closed row interval exactly. -/
theorem exact_jump_interval_at_short_count {m P : ℕ} (p : Fin (m+1)→ℕ)
    (hp : StrictMono p) (hG : ∀ j,runStep p j=1 ∨ runStep p j=P) (hP : 2 ≤ P)
    (g : ℕ) (hg : g ≤ edgeStepPrefix p false (Fin.last m)) :
    ∃ lo hi : ℕ, lo ≤ hi ∧ ∀ k : ℕ,
      (∃ i : Fin (m+1),edgeStepPrefix p false i=g ∧ edgeStepPrefix p true i=k) ↔
        lo ≤ k ∧ k ≤ hi := by
  classical
  let s := Finset.univ.filter fun i : Fin (m+1) => edgeStepPrefix p false i=g
  obtain ⟨a,_,ha⟩ := edgeStepPrefix_attains_below p false (Fin.last m) g hg
  have hNe : s.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  let fst := s.min' hNe
  let lst := s.max' hNe
  have hf : fst∈s := Finset.min'_mem _ _
  have hl : lst∈s := Finset.max'_mem _ _
  have hF := (Finset.mem_filter.mp hf).2
  have hL := (Finset.mem_filter.mp hl).2
  let lo := edgeStepPrefix p true fst
  let hi := edgeStepPrefix p true lst
  have hSpan : fst ≤ lst := Finset.min'_le _ _ hl
  have hM := edgeStepPrefix_monotone p false
  have hM' := edgeStepPrefix_monotone p true
  have hSum (i : Fin (m+1)) :
      edgeStepPrefix p false i+edgeStepPrefix p true i=i.val :=
    (exact_two_gap_prefix_position p hp hG hP i).1
  refine ⟨lo,hi,hM' hSpan,fun k => ?_⟩
  constructor
  · rintro ⟨i,hiG,rfl⟩
    have hiS : i∈s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiG⟩
    exact ⟨hM' (Finset.min'_le _ _ hiS),hM' (Finset.le_max' _ _ hiS)⟩
  · rintro ⟨hk₁,hk₂⟩
    have eF : g+lo=fst.val := by simpa [hF,lo] using hSum fst
    have eL : g+hi=lst.val := by simpa [hL,hi] using hSum lst
    let i : Fin (m+1) := ⟨g+k,by have := lst.isLt; omega⟩
    have hFi : fst ≤ i := by change fst.val ≤ g+k; omega
    have hLi : i ≤ lst := by change g+k ≤ lst.val; omega
    have hgI : edgeStepPrefix p false i=g := by
      have h₁ := hM hFi
      have h₂ := hM hLi
      omega
    have hEq := hSum i
    change edgeStepPrefix p false i+edgeStepPrefix p true i=g+k at hEq
    exact ⟨i,hgI,by omega⟩

end CircularCompleteMinusEdge


/-! The crossing between two successive short-count levels happens
at a unique adjacent pair and preserves the long-step coordinate. -/

namespace CircularCompleteMinusEdge

theorem crossing_adjacent_preserves_jump {m : ℕ} (p : Fin (m+1) → ℕ) (g : ℕ)
    (hg : g < edgeStepPrefix p false (Fin.last m)) :
    ∃ i : Fin m, edgeStepPrefix p false i.castSucc = g ∧
      edgeStepPrefix p false i.succ = g+1 ∧
      edgeStepPrefix p true i.castSucc = edgeStepPrefix p true i.succ ∧
      (∀ a, edgeStepPrefix p false a = g → a  ≤  i.castSucc) ∧
      (∀ a, edgeStepPrefix p false a = g+1 → i.succ  ≤  a) ∧
      runStep p i = 1 := by
  classical
  let s := Finset.univ.filter fun a : Fin (m+1) => edgeStepPrefix p false a = g
  obtain ⟨a,_,ha⟩ := edgeStepPrefix_attains_below p false (Fin.last m) g hg.le
  have hne : s.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  let b := s.max' hne
  have hb := Finset.max'_mem s hne
  have hcut := (Finset.mem_filter.mp hb).2
  change edgeStepPrefix p false b = g at hcut
  have hb_lt : b.val < m := by
    by_contra! h
    have he : b = Fin.last m := Fin.ext (by have := b.isLt; change b.val=m; omega)
    rw [he] at hcut
    omega
  let i : Fin m := ⟨b.val,hb_lt⟩
  have hib : i.castSucc = b := Fin.ext rfl
  have hmax (j : Fin (m+1)) (hj : edgeStepPrefix p false j = g) : j  ≤  i.castSucc := by
    rw [hib]
    exact Finset.le_max' s _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  have hg0 : edgeStepPrefix p false i.castSucc = g := hib ▸ hcut
  have hstep : runStep p i = 1 := by
    by_contra hn
    have hNext := edgeStepPrefix_succ p false i
    simp [hg0,hn] at hNext
    have hbad := hmax i.succ hNext
    exact (not_le_of_gt (show i.castSucc < i.succ from Nat.lt_succ_self _)) hbad
  have hg1 : edgeStepPrefix p false i.succ = g+1 := by
    simp [edgeStepPrefix_succ,hg0,hstep]
  have hsame : edgeStepPrefix p true i.castSucc = edgeStepPrefix p true i.succ := by
    simp [edgeStepPrefix_succ,hstep]
  refine ⟨i,hg0,hg1,hsame,hmax,?_,hstep⟩
  intro j hj
  by_contra! hn
  have hprev : j  ≤  i.castSucc := by
    change j.val  ≤  i.val
    change j.val < i.val+1 at hn
    omega
  have h := edgeStepPrefix_monotone p false hprev
  omega

end CircularCompleteMinusEdge


/-! Consecutive closed row intervals and their literal crossing sites. -/

namespace CircularCompleteMinusEdge

theorem two_gap_prefix_table {m P : ℕ} (p : Fin (m+1) → ℕ)
    (hp : StrictMono p) (hG : ∀ j, runStep p j = 1 ∨ runStep p j = P) (hP : 2  ≤  P) :
    let G := edgeStepPrefix p false (Fin.last m)
    let K := edgeStepPrefix p true (Fin.last m)
    ∃ lo hi : ℕ → ℕ, lo 0 = 0 ∧ hi G = K ∧
      (∀ g  ≤  G, lo g  ≤  hi g ∧
        ∀ k, (∃ i, edgeStepPrefix p false i = g ∧ edgeStepPrefix p true i = k) ↔
          lo g  ≤  k ∧ k  ≤  hi g) ∧
      (∀ g < G, hi g = lo (g+1)) ∧
      (∀ q : ℕ, (∃ i, p i = q) ↔
        ∃ g k, g  ≤  G ∧ lo g  ≤  k ∧ k  ≤  hi g ∧ q = p 0 + g + P*k) ∧
      (∀ q : ℕ, (∃ i : Fin m, p i.castSucc = q ∧ p i.succ = q+1) ↔
        ∃ g < G, q = p 0+g+P*hi g) := by
  classical
  let G := edgeStepPrefix p false (Fin.last m)
  let K := edgeStepPrefix p true (Fin.last m)
  change ∃ lo hi : ℕ → ℕ, lo 0 = 0 ∧ hi G = K ∧ _ at *
  have hh : ∀ g : ℕ, ∃ l r : ℕ, g  ≤  G → l  ≤  r ∧
      ∀ k, (∃ i, edgeStepPrefix p false i = g ∧ edgeStepPrefix p true i = k) ↔
        l  ≤  k ∧ k  ≤  r := by
    intro g
    by_cases hg : g  ≤  G
    · obtain ⟨l,r,hl,hr⟩ := exact_jump_interval_at_short_count p hp hG hP g hg
      exact ⟨l,r,fun _ => ⟨hl,hr⟩⟩
    · exact ⟨0,0,fun e => (hg e).elim⟩
  choose lo hi hI using hh
  have hL : lo 0 = 0 := by
    have hzero := ((hI 0 (Nat.zero_le G)).2 0).mp
      ⟨0,edgeStepPrefix_zero p false,edgeStepPrefix_zero p true⟩
    omega
  have hR : hi G = K := by
    have hI' := (hI G le_rfl).2
    have hlow := (hI' K).mp ⟨Fin.last m,rfl,rfl⟩
    obtain ⟨a,_,ha⟩ := (hI' (hi G)).mpr ⟨(hI G le_rfl).1,le_rfl⟩
    have hhigh := edgeStepPrefix_monotone p true (Fin.le_last a)
    change edgeStepPrefix p true a  ≤  K at hhigh
    omega
  have hCross (g : ℕ) (hg : g < G) :
      ∃ i : Fin m, edgeStepPrefix p false i.castSucc = g ∧
        edgeStepPrefix p true i.castSucc = hi g ∧
        hi g = lo (g+1) ∧ runStep p i = 1 := by
    obtain ⟨i,h0,h1,hs,hmax,hmin,hstep⟩ := crossing_adjacent_preserves_jump p g hg
    have hBg := (hI g hg.le).2
    have hBg' := (hI (g+1) hg).2
    obtain ⟨j,hjg,hj⟩ := (hBg (hi g)).mpr ⟨(hI g hg.le).1,le_rfl⟩
    obtain ⟨a,hag,ha⟩ := (hBg' (lo (g+1))).mpr ⟨le_rfl,(hI (g+1) hg).1⟩
    have l := edgeStepPrefix_monotone p true (hmax j hjg)
    have r := edgeStepPrefix_monotone p true (hmin a hag)
    have e := (hBg _).mp ⟨i.castSucc,h0,rfl⟩
    have e' := (hBg' _).mp ⟨i.succ,h1,rfl⟩
    exact ⟨i,h0,by omega,by omega,hstep⟩
  refine ⟨lo,hi,hL,hR,hI,fun g hg => ?_,?_,?_⟩
  · obtain ⟨_,_,_,h,_⟩ := hCross g hg
    exact h
  · intro q
    constructor
    · rintro ⟨i,rfl⟩
      let g := edgeStepPrefix p false i
      let k := edgeStepPrefix p true i
      have hg : g  ≤  G := edgeStepPrefix_monotone p false (Fin.le_last i)
      obtain ⟨hl,hr⟩ := ((hI g hg).2 k).mp ⟨i,rfl,rfl⟩
      exact ⟨g,k,hg,hl,hr,(exact_two_gap_prefix_position p hp hG hP i).2⟩
    · rintro ⟨g,k,hg,hl,hr,hq⟩
      obtain ⟨i,hg',hk'⟩ := ((hI g hg).2 k).mpr ⟨hl,hr⟩
      exact ⟨i,by simpa [hg',hk',← hq] using (exact_two_gap_prefix_position p hp hG hP i).2⟩
  · intro q
    constructor
    · rintro ⟨j,rfl,hj⟩
      let g := edgeStepPrefix p false j.castSucc
      have hshort : runStep p j = 1 := by unfold runStep; omega
      have hsucc : edgeStepPrefix p false j.succ = g+1 := by
        simp [edgeStepPrefix_succ,hshort,g]
      have hg : g < G := by
        have hn := edgeStepPrefix_monotone p false (Fin.le_last j.succ)
        change edgeStepPrefix p false j.succ  ≤  G at hn
        omega
      obtain ⟨i,hi₀,hi₁,_,hiS⟩ := hCross g hg
      have hJ : j = i := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with h|h
        · have hc : j.succ  ≤  i.castSucc := by change j.val+1  ≤  i.val; exact h
          have hd := edgeStepPrefix_monotone p false hc
          rw [hsucc,hi₀] at hd
          omega
        · have hc : i.succ  ≤  j.castSucc := by change i.val+1  ≤  j.val; exact h
          have hd := edgeStepPrefix_monotone p false hc
          have e : edgeStepPrefix p false i.succ = g+1 := by simp [edgeStepPrefix_succ,hi₀,hiS]
          rw [e] at hd
          change g+1  ≤  g at hd
          omega
      refine ⟨g,hg,?_⟩
      rw [hJ]
      simpa [hi₀,hi₁] using (exact_two_gap_prefix_position p hp hG hP i.castSucc).2
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨i,h0,h1,_,hs⟩ := hCross g hg
      have hq : p i.castSucc = p 0+g+P*hi g := by
        simpa [h0,h1] using (exact_two_gap_prefix_position p hp hG hP i.castSucc).2
      have hle : p i.castSucc  ≤  p i.succ := (hp (show i.castSucc < i.succ from Nat.lt_succ_self _)).le
      unfold runStep at hs
      exact ⟨i,hq,by omega⟩

end CircularCompleteMinusEdge


/-!
# The base matchings for the upper-half circulant family

These definitions are the two base edge classes in Section 2.3 of
`results/circular-index-upper-half-circulants/PROOF.md`.  All bounds below
hold for every `g  ≥  2`; there is no finite parameter cutoff.

This module proves the arithmetic properties of the base classes.  Circular
edge coloring, its optimality, and vertex connectivity are separate obligations.
-/

namespace CircularIndex

def order (g : Nat) : Nat := 6 * g + 1

def BaseVertex (g ε x : Nat) : Prop :=
  x = ε ∨ (2 * g + 2  ≤  x ∧ x  ≤  4 * g)

def baseLeft (g ε j : Nat) : Nat :=
  if j = 0 then ε else 2 * g + 1 + j

def baseRight (g ε j : Nat) : Nat :=
  if j = 0 then (if ε = 0 then 4 * g else 3 * g + 1)
  else 4 * g + ε - j

def baseLength (g ε j : Nat) : Nat :=
  if j = 0 then (if ε = 0 then 2 * g + 1 else 3 * g)
  else 2 * g + ε - 1 - 2 * j

def AllowedLength (g s : Nat) : Prop :=
  (1  ≤  s ∧ s  ≤  2 * g - 2) ∨ s = 2 * g + 1 ∨ s = 3 * g

theorem baseLeft_mem (g ε j : Nat) (hg : 2  ≤  g) (hε : ε  ≤  1) (hj : j < g) :
    BaseVertex g ε (baseLeft g ε j) := by
  simp only [BaseVertex, baseLeft]
  repeat' split <;> omega

theorem baseRight_mem (g ε j : Nat) (hg : 2  ≤  g) (hε : ε  ≤  1) (hj : j < g) :
    BaseVertex g ε (baseRight g ε j) := by
  by_cases hj0 : j = 0 <;> by_cases he : ε = 0 <;>
    simp_all [BaseVertex, baseRight] <;> omega

theorem baseVertex_lt_order (g ε x : Nat) (hg : 2  ≤  g) (hε : ε  ≤  1)
    (hx : BaseVertex g ε x) : x < order g := by
  simp only [BaseVertex, order] at *
  omega

theorem baseLeft_injective (g ε j k : Nat) (_hg : 2  ≤  g) (hε : ε  ≤  1)
    (hj : j < g) (hk : k < g) (h : baseLeft g ε j = baseLeft g ε k) : j = k := by
  by_cases hj0 : j = 0 <;> by_cases hk0 : k = 0 <;>
    simp_all [baseLeft] <;> omega

theorem baseRight_injective (g ε j k : Nat) (hg : 2  ≤  g) (hε : ε  ≤  1)
    (hj : j < g) (hk : k < g) (h : baseRight g ε j = baseRight g ε k) : j = k := by
  by_cases hj0 : j = 0 <;> by_cases hk0 : k = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseRight] <;> omega

theorem baseLeft_ne_baseRight (g ε j k : Nat) (hg : 2  ≤  g) (hε : ε  ≤  1)
    (hj : j < g) (hk : k < g) : baseLeft g ε j ≠ baseRight g ε k := by
  by_cases hj0 : j = 0 <;> by_cases hk0 : k = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseLeft, baseRight] <;> omega

theorem base_endpoints_distinct (g ε j : Nat) (hg : 2  ≤  g) (hε : ε  ≤  1)
    (hj : j < g) : baseLeft g ε j ≠ baseRight g ε j :=
  baseLeft_ne_baseRight g ε j j hg hε hj hj

def baseEndpoint (g ε j : Nat) (side : Bool) : Nat :=
  if side then baseRight g ε j else baseLeft g ε j

theorem baseEndpoint_injective (g ε : Nat) (hg : 2  ≤  g) (hε : ε  ≤  1) :
    Function.Injective (fun a : Fin g × Bool => baseEndpoint g ε a.1 a.2) := by
  rintro ⟨⟨j, hj⟩, side⟩ ⟨⟨k, hk⟩, side'⟩ h
  cases side <;> cases side' <;> simp only [baseEndpoint, Bool.false_eq_true,
    ↓reduceIte] at h
  · have he := baseLeft_injective g ε j k hg hε hj hk h
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true]
    exact he
  · exact False.elim (baseLeft_ne_baseRight g ε j k hg hε hj hk h)
  · exact False.elim (baseLeft_ne_baseRight g ε k j hg hε hk hj h.symm)
  · have he := baseRight_injective g ε j k hg hε hj hk h
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true]
    exact he

theorem baseLength_bounds (g ε j : Nat) (hg : 2  ≤  g) (hε : ε  ≤  1)
    (hj : j < g) : 1  ≤  baseLength g ε j ∧ baseLength g ε j  ≤  3 * g := by
  by_cases hj0 : j = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseLength] <;> omega

theorem baseLength_allowed (g ε j : Nat) (hg : 2  ≤  g) (hε : ε  ≤  1)
    (hj : j < g) : AllowedLength g (baseLength g ε j) := by
  by_cases hj0 : j = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseLength, AllowedLength] <;> omega

theorem baseLength_injective (g ε η j k : Nat) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hη : η  ≤  1) (hj : j < g) (hk : k < g)
    (h : baseLength g ε j = baseLength g η k) : ε = η ∧ j = k := by
  by_cases hj0 : j = 0 <;> by_cases hk0 : k = 0 <;>
    by_cases he : ε = 0 <;> by_cases ht : η = 0 <;>
    simp_all [baseLength] <;> omega

theorem baseLength_surjective (g s : Nat) (hg : 2  ≤  g) (hs : AllowedLength g s) :
    ∃ ε  ≤  1, ∃ j < g, baseLength g ε j = s := by
  rcases hs with hs | hs | hs
  · by_cases h : s % 2 = 0
    · refine ⟨1, by omega, g - s / 2, by omega, ?_⟩
      have hj : g - s / 2 ≠ 0 := by omega
      simp only [baseLength, hj, ↓reduceIte]
      omega
    · refine ⟨0, by omega, g - (s + 1) / 2, by omega, ?_⟩
      have hj : g - (s + 1) / 2 ≠ 0 := by omega
      simp only [baseLength, hj, ↓reduceIte]
      omega
  · refine ⟨0, by omega, 0, by omega, ?_⟩
    simp [baseLength, hs]
  · refine ⟨1, by omega, 0, by omega, ?_⟩
    simp [baseLength, hs]

theorem base_oriented_difference (g ε j : Nat) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hj : j < g) :
    baseLeft g ε j + baseLength g ε j = baseRight g ε j ∨
      baseRight g ε j + baseLength g ε j = baseLeft g ε j + order g := by
  by_cases hj0 : j = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseLeft, baseRight, baseLength, order] <;> omega

/-! The four disjointness checks C1--C4 of the written proof. -/

theorem baseVertex_shift_two_g (g ε η x y : Nat) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hη : η  ≤  1) (hx : BaseVertex g ε x) (hy : BaseVertex g η y) :
    x ≠ (y + 2 * g) % order g := by
  have hylt : y + 2 * g < order g := by
    simp only [BaseVertex, order] at *
    omega
  rw [Nat.mod_eq_of_lt hylt]
  simp only [BaseVertex] at *
  omega

theorem baseVertex_shift_two_g_succ (g x y : Nat) (hg : 2  ≤  g)
    (hx : BaseVertex g 1 x) (hy : BaseVertex g 0 y) :
    x ≠ (y + (2 * g + 1)) % order g := by
  have hyle : y + (2 * g + 1)  ≤  order g := by
    simp only [BaseVertex, order] at *
    omega
  rcases Nat.lt_or_eq_of_le hyle with hylt | hyeq
  · rw [Nat.mod_eq_of_lt hylt]
    simp only [BaseVertex] at *
    omega
  · rw [hyeq, Nat.mod_self]
    simp only [BaseVertex] at hx
    omega

theorem inverse_three_identity (g : Nat) : 3 * (4 * g + 1) = 2 * order g + 1 := by
  simp only [order]
  omega

theorem inverse_three (g : Nat) (hg : 2  ≤  g) :
    (3 * (4 * g + 1)) % (2 * order g) = 1 := by
  rw [inverse_three_identity]
  have h : 1 < 2 * order g := by simp only [order]; omega
  simp only [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt h]

theorem order_odd (g : Nat) : order g % 2 = 1 := by
  simp only [order]
  omega

theorem order_not_dvd_three (g : Nat) : order g % 3 = 1 := by
  simp only [order]
  omega

end CircularIndex


/-!
# Literal circulants and their edge parameterization

The graph in this file has vertices `ZMod (6*g+1)` and exactly the connection
lengths `1,...,2*g-2,2*g+1,3*g`.  The arithmetic base-class model is linked to
these actual undirected edges, rather than used as a substitute for the graph.
-/

namespace CircularIndex

instance order_neZero (g : ℕ) : NeZero (order g) := ⟨by simp [order]⟩

def graph (g : ℕ) : SimpleGraph (ZMod (order g)) where
  Adj x y := x ≠ y ∧ ∃ s : ℕ, AllowedLength g s ∧
    (y = x + (s : ZMod (order g)) ∨ x = y + (s : ZMod (order g)))
  symm := ⟨by
    rintro x y ⟨hne, s, hs, hxy | hyx⟩
    · exact ⟨hne.symm, s, hs, Or.inr hxy⟩
    · exact ⟨hne.symm, s, hs, Or.inl hyx⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

theorem allowedLength_bounds (g s : ℕ) (hg : 2  ≤  g) (hs : AllowedLength g s) :
    1  ≤  s ∧ s  ≤  3 * g := by
  simp only [AllowedLength] at hs
  omega

theorem natCast_injective_below (n a b : ℕ) (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using hv

theorem length_cast_ne_zero (g s : ℕ) (hg : 2  ≤  g) (hs : AllowedLength g s) :
    (s : ZMod (order g)) ≠ 0 := by
  obtain ⟨hspos, hsle⟩ := allowedLength_bounds g s hg hs
  have hslt : s < order g := by simp only [order]; omega
  have hzero : 0 < order g := by simp only [order]; omega
  intro h
  have he := natCast_injective_below (order g) s 0 hslt hzero h
  omega

def lengthEdge (g s : ℕ) (x : ZMod (order g)) : Sym2 (ZMod (order g)) :=
  s(x, x + (s : ZMod (order g)))

theorem lengthEdge_mem (g s : ℕ) (hg : 2  ≤  g) (hs : AllowedLength g s)
    (x : ZMod (order g)) : lengthEdge g s x ∈ (graph g).edgeSet := by
  change (graph g).Adj x (x + (s : ZMod (order g)))
  refine ⟨?_, s, hs, Or.inl rfl⟩
  intro h
  apply length_cast_ne_zero g s hg hs
  exact add_left_cancel (show x + (s : ZMod (order g)) = x + 0 by simpa using h.symm)

theorem lengthEdge_injective (g s t : ℕ) (hg : 2  ≤  g)
    (hs : AllowedLength g s) (ht : AllowedLength g t)
    (x y : ZMod (order g)) (h : lengthEdge g s x = lengthEdge g t y) :
    s = t ∧ x = y := by
  obtain ⟨hspos, hsle⟩ := allowedLength_bounds g s hg hs
  obtain ⟨htpos, htle⟩ := allowedLength_bounds g t hg ht
  have hslt : s < order g := by simp only [order]; omega
  have htlt : t < order g := by simp only [order]; omega
  rcases Sym2.eq_iff.mp h with ⟨hxy, hst⟩ | ⟨hxt, hys⟩
  · refine ⟨?_, hxy⟩
    rw [hxy] at hst
    exact natCast_injective_below (order g) s t hslt htlt (add_left_cancel hst)
  · have hsum : ((s + t : ℕ) : ZMod (order g)) = 0 := by
      have : x + ((s : ZMod (order g)) + (t : ZMod (order g))) = x := by
        calc
          x + ((s : ZMod (order g)) + (t : ZMod (order g))) =
              (x + (s : ZMod (order g))) + (t : ZMod (order g)) := by ac_rfl
          _ = y + (t : ZMod (order g)) := by rw [hys]
          _ = x := hxt.symm
      simpa only [Nat.cast_add] using
        (add_left_cancel (show x + ((s : ZMod (order g)) + (t : ZMod (order g))) = x + 0 by
          simpa using this))
    have hstlt : s + t < order g := by simp only [order]; omega
    have hzero : 0 < order g := by simp only [order]; omega
    have he := natCast_injective_below (order g) (s + t) 0 hstlt hzero hsum
    omega

theorem edge_exists_length (g : ℕ) (_hg : 2  ≤  g) (e : (graph g).edgeSet) :
    ∃ s : ℕ, AllowedLength g s ∧ ∃ x : ZMod (order g), lengthEdge g s x = e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    rcases he with ⟨_, s, hs, hxy | hyx⟩
    · exact ⟨s, hs, x, Sym2.eq_iff.mpr (Or.inl ⟨rfl, hxy.symm⟩)⟩
    · exact ⟨s, hs, y, Sym2.eq_iff.mpr (Or.inr ⟨rfl, hyx.symm⟩)⟩

def baseStart (g ε j : ℕ) : ℕ :=
  if j = 0 ∧ ε = 0 then baseRight g ε j else baseLeft g ε j

theorem baseStart_length_pair (g ε j : ℕ) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hj : j < g) :
    s((baseStart g ε j : ZMod (order g)),
        (baseStart g ε j : ZMod (order g)) + (baseLength g ε j : ZMod (order g))) =
      s((baseLeft g ε j : ZMod (order g)), (baseRight g ε j : ZMod (order g))) := by
  by_cases h : j = 0 ∧ ε = 0
  · rcases h with ⟨rfl, rfl⟩
    have he : (4 * g : ℕ) + (2 * g + 1) = order g := by simp [order]; omega
    have hz : ((4 * g : ℕ) : ZMod (order g)) + ((2 * g + 1 : ℕ) : ZMod (order g)) = 0 := by
      rw [← Nat.cast_add, he]
      exact ZMod.natCast_self _
    simp only [baseStart, baseLeft, baseRight, baseLength, ↓reduceIte, and_self, Nat.cast_zero]
    rw [hz]
    exact Sym2.eq_swap
  · have he : baseLeft g ε j + baseLength g ε j = baseRight g ε j := by
      simp only [baseLeft, baseLength, baseRight]
      split_ifs <;> omega
    simp only [baseStart, h, ↓reduceIte]
    rw [← Nat.cast_add, he]

def translatedBaseEdge (g ε j : ℕ) (i : ZMod (order g)) : Sym2 (ZMod (order g)) :=
  s(i + (baseLeft g ε j : ZMod (order g)), i + (baseRight g ε j : ZMod (order g)))

theorem translatedBaseEdge_eq_lengthEdge (g ε j : ℕ) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hj : j < g) (i : ZMod (order g)) :
    translatedBaseEdge g ε j i = lengthEdge g (baseLength g ε j)
      (i + (baseStart g ε j : ZMod (order g))) := by
  have hp := congrArg (Sym2.map (fun x : ZMod (order g) => i + x))
    (baseStart_length_pair g ε j hg hε hj)
  simpa only [Sym2.map_mk, translatedBaseEdge, lengthEdge, add_assoc] using hp.symm

theorem translatedBaseEdge_mem (g ε j : ℕ) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hj : j < g) (i : ZMod (order g)) :
    translatedBaseEdge g ε j i ∈ (graph g).edgeSet := by
  rw [translatedBaseEdge_eq_lengthEdge g ε j hg hε hj]
  exact lengthEdge_mem g (baseLength g ε j) hg (baseLength_allowed g ε j hg hε hj) _

theorem translatedBaseEdge_injective (g ε η j k : ℕ) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hη : η  ≤  1) (hj : j < g) (hk : k < g)
    (x y : ZMod (order g))
    (h : translatedBaseEdge g ε j x = translatedBaseEdge g η k y) :
    ε = η ∧ j = k ∧ x = y := by
  rw [translatedBaseEdge_eq_lengthEdge g ε j hg hε hj,
    translatedBaseEdge_eq_lengthEdge g η k hg hη hk] at h
  obtain ⟨hl, hx⟩ := lengthEdge_injective g (baseLength g ε j) (baseLength g η k) hg
    (baseLength_allowed g ε j hg hε hj) (baseLength_allowed g η k hg hη hk) _ _ h
  obtain ⟨he, hjk⟩ := baseLength_injective g ε η j k hg hε hη hj hk hl
  subst η
  subst k
  exact ⟨rfl, rfl, add_right_cancel hx⟩

theorem translatedBaseEdge_surjective (g : ℕ) (hg : 2  ≤  g) (e : (graph g).edgeSet) :
    ∃ ε  ≤  1, ∃ j < g, ∃ x : ZMod (order g), translatedBaseEdge g ε j x = e.val := by
  obtain ⟨s, hs, y, hy⟩ := edge_exists_length g hg e
  obtain ⟨ε, hε, j, hj, hlen⟩ := baseLength_surjective g s hg hs
  refine ⟨ε, hε, j, hj, y - (baseStart g ε j : ZMod (order g)), ?_⟩
  rw [translatedBaseEdge_eq_lengthEdge g ε j hg hε hj, sub_add_cancel, hlen]
  exact hy

abbrev EdgeParam (g : ℕ) := Fin 2 × Fin g × ZMod (order g)

def edgeParamMap (g : ℕ) (hg : 2  ≤  g) (a : EdgeParam g) : (graph g).edgeSet :=
  ⟨translatedBaseEdge g a.1 a.2.1 a.2.2,
    translatedBaseEdge_mem g a.1 a.2.1 hg (by omega) a.2.1.isLt a.2.2⟩

theorem edgeParamMap_bijective (g : ℕ) (hg : 2  ≤  g) :
    Function.Bijective (edgeParamMap g hg) := by
  constructor
  · rintro ⟨ε, j, x⟩ ⟨η, k, y⟩ h
    have hh := congrArg Subtype.val h
    obtain ⟨he, hj, hx⟩ := translatedBaseEdge_injective g ε η j k hg
      (by omega) (by omega) j.isLt k.isLt x y hh
    have he' : ε = η := Fin.ext he
    have hj' : j = k := Fin.ext hj
    subst η
    subst k
    subst y
    rfl
  · intro e
    obtain ⟨ε, hε, j, hj, x, hx⟩ := translatedBaseEdge_surjective g hg e
    refine ⟨⟨⟨ε, by omega⟩, ⟨j, hj⟩, x⟩, ?_⟩
    exact Subtype.ext hx

noncomputable def edgeEquiv (g : ℕ) (hg : 2  ≤  g) : EdgeParam g ≃ (graph g).edgeSet :=
  Equiv.ofBijective (edgeParamMap g hg) (edgeParamMap_bijective g hg)

theorem card_edges (g : ℕ) (hg : 2  ≤  g) :
    Nat.card (graph g).edgeSet = 2 * g * order g := by
  rw [← Nat.card_congr (edgeEquiv g hg)]
  simp [EdgeParam, Nat.card_eq_fintype_card, ZMod.card, Nat.mul_assoc]

end CircularIndex


/-!
# Translation arithmetic for the circulant color classes

Classes are indexed by `2*i + ε`.  The inverse of multiplication by three
on their cyclic index set gives the two shifts tested in this module.
-/

namespace CircularIndex

theorem mod_eq_alternatives (n a b : Nat) (_hn : 0 < n) (ha : a < 2 * n)
    (hb : b < n) (h : a % n = b) : a = b ∨ a = b + n := by
  by_cases hal : a < n
  · rw [Nat.mod_eq_of_lt hal] at h
    exact Or.inl h
  · have han : n  ≤  a := by omega
    have has : a - n < n := by omega
    rw [Nat.mod_eq_sub_mod han, Nat.mod_eq_of_lt has] at h
    omega

theorem mod_eq_of_alternatives (n a b : Nat) (hb : b < n)
    (h : a = b ∨ a = b + n) : a % n = b := by
  rcases h with h | h
  · rw [h, Nat.mod_eq_of_lt hb]
  · rw [h, Nat.add_mod, Nat.mod_self, Nat.add_zero,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb]

def classIndex (ε i : Nat) : Nat := 2 * i + ε

theorem classIndex_lt (g ε i : Nat) (hε : ε  ≤  1) (hi : i < order g) :
    classIndex ε i < 2 * order g := by
  simp only [classIndex]
  omega

theorem classIndex_injective (ε η i k : Nat) (hε : ε  ≤  1) (hη : η  ≤  1)
    (h : classIndex ε i = classIndex η k) : ε = η ∧ i = k := by
  simp only [classIndex] at h
  omega

theorem class_shift_one (g ε η i k : Nat) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hη : η  ≤  1) (hi : i < order g) (hk : k < order g)
    (h : classIndex η k = (classIndex ε i + (4 * g + 1)) % (2 * order g)) :
    ε + η = 1 ∧ k = (i + 2 * g + ε) % order g := by
  have hn : 0 < 2 * order g := by simp only [order]; omega
  have ha : classIndex ε i + (4 * g + 1) < 2 * (2 * order g) := by
    simp only [classIndex, order] at *
    omega
  have hb := classIndex_lt g η k hη hk
  have hc := mod_eq_alternatives (2 * order g)
    (classIndex ε i + (4 * g + 1)) (classIndex η k) hn ha hb h.symm
  have hpar : ε + η = 1 := by
    simp only [classIndex, order] at hc hi hk
    omega
  refine ⟨hpar, ?_⟩
  apply Eq.symm
  apply mod_eq_of_alternatives (order g) (i + 2 * g + ε) k hk
  simp only [classIndex] at hc
  omega

theorem class_shift_two (g ε η i k : Nat) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hη : η  ≤  1) (hi : i < order g) (hk : k < order g)
    (h : classIndex η k = (classIndex ε i + (8 * g + 2)) % (2 * order g)) :
    ε = η ∧ k = (i + (4 * g + 1)) % order g := by
  have hn : 0 < 2 * order g := by simp only [order]; omega
  have ha : classIndex ε i + (8 * g + 2) < 2 * (2 * order g) := by
    simp only [classIndex, order] at *
    omega
  have hb := classIndex_lt g η k hη hk
  have hc := mod_eq_alternatives (2 * order g)
    (classIndex ε i + (8 * g + 2)) (classIndex η k) hn ha hb h.symm
  have hpar : ε = η := by
    simp only [classIndex] at hc
    omega
  refine ⟨hpar, ?_⟩
  apply Eq.symm
  apply mod_eq_of_alternatives (order g) (i + (4 * g + 1)) k hk
  simp only [classIndex] at hc
  omega

end CircularIndex


/-!
# The circular coloring of the literal circulant

The color of translated base class `(ε,i)` is `3*(2*i+ε)` modulo twice
the number of vertices.  The shift lemmas link consecutive colors to the
four disjointness checks of the written proof.
-/

namespace CircularIndex

instance colorOrder_neZero (g : ℕ) : NeZero (2 * order g) := ⟨by simp [order]⟩

def classColor (g ε : ℕ) (i : ZMod (order g)) : ZMod (2 * order g) :=
  3 * (classIndex ε i.val : ZMod (2 * order g))

theorem inverse_three_zmod (g : ℕ) :
    (4 * g + 1 : ℕ) * (3 : ZMod (2 * order g)) = 1 := by
  calc
    (4 * g + 1 : ℕ) * (3 : ZMod (2 * order g)) =
        ((3 * (4 * g + 1) : ℕ) : ZMod (2 * order g)) := by push_cast; ring
    _ = ((2 * order g + 1 : ℕ) : ZMod (2 * order g)) :=
      congrArg (fun k : ℕ => (k : ZMod (2 * order g))) (inverse_three_identity g)
    _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]

theorem classColor_injective (g ε η : ℕ) (hε : ε  ≤  1) (hη : η  ≤  1)
    (i k : ZMod (order g)) (h : classColor g ε i = classColor g η k) :
    ε = η ∧ i = k := by
  have hh := congrArg (fun z : ZMod (2 * order g) => (4 * g + 1 : ℕ) * z) h
  simp only [classColor, ← mul_assoc, inverse_three_zmod, one_mul] at hh
  have hv := natCast_injective_below (2 * order g) (classIndex ε i.val)
    (classIndex η k.val) (classIndex_lt g ε i.val hε (ZMod.val_lt i))
    (classIndex_lt g η k.val hη (ZMod.val_lt k)) hh
  obtain ⟨he, hi⟩ := classIndex_injective ε η i.val k.val hε hη hv
  exact ⟨he, ZMod.val_injective (order g) hi⟩

theorem classColor_add_one_shift (g ε η : ℕ) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hη : η  ≤  1) (i k : ZMod (order g))
    (h : classColor g η k = classColor g ε i + 1) :
    ε + η = 1 ∧ k = i + ((2 * g + ε : ℕ) : ZMod (order g)) := by
  have hh := congrArg (fun z : ZMod (2 * order g) => (4 * g + 1 : ℕ) * z) h
  simp only [classColor, mul_add, ← mul_assoc, inverse_three_zmod, one_mul, mul_one] at hh
  have hv := congrArg ZMod.val hh
  rw [← Nat.cast_add] at hv
  rw [ZMod.val_natCast_of_lt (classIndex_lt g η k.val hη (ZMod.val_lt k)),
    ZMod.val_natCast] at hv
  obtain ⟨hp, hk⟩ := class_shift_one g ε η i.val k.val hg hε hη
    (ZMod.val_lt i) (ZMod.val_lt k) hv
  refine ⟨hp, ?_⟩
  have hc := congrArg (fun a : ℕ => (a : ZMod (order g))) hk
  simpa only [ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add, add_assoc] using hc

theorem classColor_add_two_shift (g ε η : ℕ) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hη : η  ≤  1) (i k : ZMod (order g))
    (h : classColor g η k = classColor g ε i + 2) :
    ε = η ∧ k = i + ((4 * g + 1 : ℕ) : ZMod (order g)) := by
  have hh := congrArg (fun z : ZMod (2 * order g) => (4 * g + 1 : ℕ) * z) h
  simp only [classColor, mul_add, ← mul_assoc, inverse_three_zmod, one_mul] at hh
  have he : ((4 * g + 1 : ℕ) : ZMod (2 * order g)) * 2 =
      ((8 * g + 2 : ℕ) : ZMod (2 * order g)) := by push_cast; ring
  rw [he, ← Nat.cast_add] at hh
  have hv := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (classIndex_lt g η k.val hη (ZMod.val_lt k)),
    ZMod.val_natCast] at hv
  obtain ⟨hp, hk⟩ := class_shift_two g ε η i.val k.val hg hε hη
    (ZMod.val_lt i) (ZMod.val_lt k) hv
  refine ⟨hp, ?_⟩
  have hc := congrArg (fun a : ℕ => (a : ZMod (order g))) hk
  simpa only [ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add] using hc

theorem baseVertex_cast_shift_two_g (g ε η x y : ℕ) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hη : η  ≤  1) (hx : BaseVertex g ε x) (hy : BaseVertex g η y) :
    (x : ZMod (order g)) ≠ (y : ZMod (order g)) + ((2 * g : ℕ) : ZMod (order g)) := by
  intro h
  rw [← Nat.cast_add] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (baseVertex_lt_order g ε x hg hε hx),
    ZMod.val_natCast] at hv
  exact baseVertex_shift_two_g g ε η x y hg hε hη hx hy hv

theorem baseVertex_cast_shift_two_g_succ (g x y : ℕ) (hg : 2  ≤  g)
    (hx : BaseVertex g 1 x) (hy : BaseVertex g 0 y) :
    (x : ZMod (order g)) ≠ (y : ZMod (order g)) + ((2 * g + 1 : ℕ) : ZMod (order g)) := by
  intro h
  rw [← Nat.cast_add] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (baseVertex_lt_order g 1 x hg (by omega) hx),
    ZMod.val_natCast] at hv
  exact baseVertex_shift_two_g_succ g x y hg hx hy hv

theorem common_vertex_not_next_color (g ε η x y : ℕ) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hη : η  ≤  1) (hx : BaseVertex g ε x) (hy : BaseVertex g η y)
    (i k : ZMod (order g)) (hv : i + (x : ZMod (order g)) = k + (y : ZMod (order g))) :
    classColor g η k ≠ classColor g ε i + 1 := by
  intro h
  obtain ⟨hp, hk⟩ := classColor_add_one_shift g ε η hg hε hη i k h
  rw [hk, add_assoc] at hv
  have hv' := add_left_cancel hv
  by_cases he : ε = 0
  · have hη' : η = 1 := by omega
    subst ε
    subst η
    exact baseVertex_cast_shift_two_g g 0 1 x y hg (by omega) (by omega) hx hy
      (by simpa [add_comm] using hv')
  · have he' : ε = 1 := by omega
    have hη' : η = 0 := by omega
    subst ε
    subst η
    exact baseVertex_cast_shift_two_g_succ g x y hg hx hy (by simpa only [add_comm] using hv')

theorem common_vertex_not_second_color (g ε η x y : ℕ) (hg : 2  ≤  g)
    (hε : ε  ≤  1) (hη : η  ≤  1) (hx : BaseVertex g ε x) (hy : BaseVertex g η y)
    (i k : ZMod (order g)) (hv : i + (x : ZMod (order g)) = k + (y : ZMod (order g))) :
    classColor g η k ≠ classColor g ε i + 2 := by
  intro h
  obtain ⟨_, hk⟩ := classColor_add_two_shift g ε η hg hε hη i k h
  rw [hk, add_assoc] at hv
  have hv' := add_left_cancel hv
  have hs : ((4 * g + 1 : ℕ) : ZMod (order g)) + ((2 * g : ℕ) : ZMod (order g)) = 0 := by
    rw [← Nat.cast_add]
    have he : (4 * g + 1) + 2 * g = order g := by simp [order]; omega
    rw [he]
    exact ZMod.natCast_self _
  apply baseVertex_cast_shift_two_g g η ε y x hg hη hε hy hx
  rw [hv']
  linear_combination -hs

theorem baseEndpoint_mem (g ε j : ℕ) (hg : 2  ≤  g) (hε : ε  ≤  1)
    (hj : j < g) (side : Bool) : BaseVertex g ε (baseEndpoint g ε j side) := by
  cases side
  · exact baseLeft_mem g ε j hg hε hj
  · exact baseRight_mem g ε j hg hε hj

theorem mem_translatedBaseEdge_iff (g ε j : ℕ) (i v : ZMod (order g)) :
    v ∈ translatedBaseEdge g ε j i ↔
      ∃ side : Bool, v = i + (baseEndpoint g ε j side : ZMod (order g)) := by
  constructor
  · intro h
    rcases Sym2.mem_iff.mp h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨side, h⟩
    cases side
    · exact Sym2.mem_iff.mpr (Or.inl h)
    · exact Sym2.mem_iff.mpr (Or.inr h)

theorem common_vertex_same_color_params (g : ℕ) (hg : 2  ≤  g)
    (a b : EdgeParam g) (v : ZMod (order g))
    (ha : v ∈ translatedBaseEdge g a.1 a.2.1 a.2.2)
    (hb : v ∈ translatedBaseEdge g b.1 b.2.1 b.2.2)
    (hc : classColor g a.1 a.2.2 = classColor g b.1 b.2.2) : a = b := by
  rcases a with ⟨ε, j, i⟩
  rcases b with ⟨η, k, t⟩
  obtain ⟨he, hi⟩ := classColor_injective g ε η (by omega) (by omega) i t hc
  have hef : ε = η := Fin.ext he
  subst η
  subst t
  obtain ⟨side, hs⟩ := (mem_translatedBaseEdge_iff g ε j i v).mp ha
  obtain ⟨side', hs'⟩ := (mem_translatedBaseEdge_iff g ε k i v).mp hb
  have hcast := add_left_cancel (hs.symm.trans hs')
  have heq := natCast_injective_below (order g)
    (baseEndpoint g ε j side) (baseEndpoint g ε k side')
    (baseVertex_lt_order g ε _ hg (by omega) (baseEndpoint_mem g ε j hg (by omega) j.isLt side))
    (baseVertex_lt_order g ε _ hg (by omega) (baseEndpoint_mem g ε k hg (by omega) k.isLt side')) hcast
  have heqp := baseEndpoint_injective g ε hg (by omega) (a₁ := (j, side))
    (a₂ := (k, side')) heq
  have hj : j = k := congrArg Prod.fst heqp
  subst k
  rfl

theorem paramColor_separated (g : ℕ) (hg : 2  ≤  g) (a b : EdgeParam g)
    (hab : a ≠ b) (v : ZMod (order g))
    (ha : v ∈ translatedBaseEdge g a.1 a.2.1 a.2.2)
    (hb : v ∈ translatedBaseEdge g b.1 b.2.1 b.2.2) :
    3  ≤  (classColor g b.1 b.2.2 - classColor g a.1 a.2.2).val := by
  obtain ⟨side, hs⟩ := (mem_translatedBaseEdge_iff g a.1 a.2.1 a.2.2 v).mp ha
  obtain ⟨side', hs'⟩ := (mem_translatedBaseEdge_iff g b.1 b.2.1 b.2.2 v).mp hb
  have hv := hs.symm.trans hs'
  have hma := baseEndpoint_mem g a.1 a.2.1 hg (by omega) a.2.1.isLt side
  have hmb := baseEndpoint_mem g b.1 b.2.1 hg (by omega) b.2.1.isLt side'
  let d := classColor g b.1 b.2.2 - classColor g a.1 a.2.2
  have hc : classColor g b.1 b.2.2 = classColor g a.1 a.2.2 + (d.val : ZMod (2 * order g)) := by
    rw [ZMod.natCast_zmod_val]
    dsimp [d]
    abel
  by_contra hn
  have hd : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 := by dsimp [d]; omega
  rcases hd with hd | hd | hd
  · rw [hd, Nat.cast_zero, add_zero] at hc
    exact hab (common_vertex_same_color_params g hg a b v ha hb hc.symm)
  · rw [hd, Nat.cast_one] at hc
    exact common_vertex_not_next_color g a.1 b.1 _ _ hg (by omega) (by omega)
      hma hmb a.2.2 b.2.2 hv hc
  · rw [hd, Nat.cast_ofNat] at hc
    exact common_vertex_not_second_color g a.1 b.1 _ _ hg (by omega) (by omega)
      hma hmb a.2.2 b.2.2 hv hc

/-- Directed modular separation.  Applying `separated` in both orders gives
the usual circular distance bound. -/
structure IntegerCircularEdgeColoring {V : Type*} (G : SimpleGraph V) (p q : ℕ) where
  colors : G.edgeSet → ZMod p
  separated : ∀ (e f : G.edgeSet), e ≠ f →
    (∃ v : V, v ∈ e.val ∧ v ∈ f.val) → q  ≤  (colors f - colors e).val

noncomputable def circulantColoring (g : ℕ) (hg : 2  ≤  g) :
    IntegerCircularEdgeColoring (graph g) (2 * order g) 3 where
  colors e := let a := (edgeEquiv g hg).symm e; classColor g a.1 a.2.2
  separated e f hef hv := by
    obtain ⟨v, he, hf⟩ := hv
    let a := (edgeEquiv g hg).symm e
    let b := (edgeEquiv g hg).symm f
    have hae : edgeParamMap g hg a = e := (edgeEquiv g hg).apply_symm_apply e
    have hbf : edgeParamMap g hg b = f := (edgeEquiv g hg).apply_symm_apply f
    apply paramColor_separated g hg a b (fun h => hef (by rw [← hae, ← hbf, h])) v
    · change v ∈ (edgeParamMap g hg a).val
      rw [hae]
      exact he
    · change v ∈ (edgeParamMap g hg b).val
      rw [hbf]
      exact hf

theorem circulant_has_integerCircularEdgeColoring (g : ℕ) (hg : 2  ≤  g) :
    Nonempty (IntegerCircularEdgeColoring (graph g) (2 * order g) 3) :=
  ⟨circulantColoring g hg⟩

end CircularIndex


/-!
# Counting windows in a circular edge coloring

The lower bound is proved by counting all pairs consisting of an edge and
a length-`q` color window containing its color.  Each window is a matching,
so at most half the vertices can support its edges.
-/

namespace CircularIndex

noncomputable def edgeEndpoint {V : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) (side : Bool) : V :=
  if side then e.val.out.2 else e.val.out.1

theorem edgeEndpoint_mem {V : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) (side : Bool) : edgeEndpoint e side ∈ e.val := by
  cases side
  · exact Sym2.out_fst_mem e.val
  · exact Sym2.out_snd_mem e.val

theorem edgeEndpoint_injective {V : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) : Function.Injective (edgeEndpoint e) := by
  have heout : s(e.val.out.1, e.val.out.2) = e.val := by
    change Quot.mk (Sym2.Rel V) (e.val.out.1, e.val.out.2) = e.val
    exact Quot.out_eq e.val
  have hne : e.val.out.1 ≠ e.val.out.2 := by
    intro h
    apply G.not_isDiag_of_mem_edgeSet e.property
    rw [← heout, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  intro a b h
  cases a <;> cases b
  · rfl
  · exact False.elim (hne h)
  · exact False.elim (hne h.symm)
  · rfl

theorem matching_card_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : Finset G.edgeSet)
    (hM : ∀ e ∈ M, ∀ f ∈ M, (∃ v : V, v ∈ e.val ∧ v ∈ f.val) → e = f) :
    2 * M.card  ≤  Fintype.card V := by
  classical
  let endpoint : {e // e ∈ M} × Bool → V := fun a => edgeEndpoint a.1.val a.2
  have hinj : Function.Injective endpoint := by
    rintro ⟨⟨e, he⟩, a⟩ ⟨⟨f, hf⟩, b⟩ h
    have hfm : edgeEndpoint e a ∈ f.val := by
      rw [show edgeEndpoint e a = edgeEndpoint f b from h]
      exact edgeEndpoint_mem f b
    have hef : e = f := hM e he f hf ⟨edgeEndpoint e a,
      edgeEndpoint_mem e a, hfm⟩
    subst f
    have hab : a = b := edgeEndpoint_injective e h
    subst b
    rfl
  have hc := Fintype.card_le_of_injective endpoint hinj
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.mul_comm] using hc

theorem same_window_close (p q : ℕ) [NeZero p] (x y c : ZMod p)
    (hx : (x - c).val < q) (hy : (y - c).val < q) :
    (x - y).val < q ∨ (y - x).val < q := by
  by_cases h : (x - c).val  ≤  (y - c).val
  · right
    have he : y - x = (y - c) - (x - c) := by abel
    rw [he, ZMod.val_sub h]
    omega
  · left
    have he : x - y = (x - c) - (y - c) := by abel
    rw [he, ZMod.val_sub (by omega)]
    omega

theorem IntegerCircularEdgeColoring.window_matching {V : Type*} {G : SimpleGraph V}
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q)
    (c : ZMod p) (e f : G.edgeSet)
    (he : (C.colors e - c).val < q) (hf : (C.colors f - c).val < q)
    (hv : ∃ v : V, v ∈ e.val ∧ v ∈ f.val) : e = f := by
  by_contra h
  obtain hl | hr := same_window_close p q (C.colors e) (C.colors f) c he hf
  · have hsep := C.separated f e (Ne.symm h) (by rcases hv with ⟨v, he, hf⟩; exact ⟨v, hf, he⟩)
    omega
  · have hsep := C.separated e f h hv
    omega

theorem IntegerCircularEdgeColoring.window_card_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q) (c : ZMod p) :
    Fintype.card {e : G.edgeSet // (C.colors e - c).val < q}  ≤  Fintype.card V / 2 := by
  classical
  let M := Finset.univ.filter (fun e : G.edgeSet => (C.colors e - c).val < q)
  have hm : ∀ e ∈ M, ∀ f ∈ M, (∃ v : V, v ∈ e.val ∧ v ∈ f.val) → e = f := by
    intro e he f hf hv
    exact C.window_matching c e f (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2 hv
  have hcard := matching_card_bound M hm
  have heq : Fintype.card {e : G.edgeSet // (C.colors e - c).val < q} = M.card := by
    exact Fintype.card_subtype _
  rw [heq]
  omega

noncomputable def windowEquiv {V : Type*} {G : SimpleGraph V}
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q) (hqp : q  ≤  p) :
    (Σ c : ZMod p, {e : G.edgeSet // (C.colors e - c).val < q}) ≃
      (G.edgeSet × Fin q) where
  toFun a := (a.2.val, ⟨(C.colors a.2.val - a.1).val, a.2.property⟩)
  invFun a := ⟨C.colors a.1 - (a.2.val : ZMod p), a.1, by
    have he : C.colors a.1 - (C.colors a.1 - (a.2.val : ZMod p)) = (a.2.val : ZMod p) := by abel
    rw [he, ZMod.val_natCast_of_lt (lt_of_lt_of_le a.2.isLt hqp)]
    exact a.2.isLt⟩
  left_inv a := by
    rcases a with ⟨c, e, he⟩
    dsimp only
    have hc : C.colors e - ((C.colors e - c).val : ZMod p) = c := by
      rw [ZMod.natCast_zmod_val, sub_sub_cancel]
    apply Sigma.ext hc
    exact (Subtype.heq_iff_coe_eq (by
      intro x
      change (C.colors x - (C.colors e - ((C.colors e - c).val : ZMod p))).val < q ↔
        (C.colors x - c).val < q
      rw [hc])).mpr rfl
  right_inv a := by
    rcases a with ⟨e, i⟩
    dsimp only
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp only
      rw [sub_sub_cancel, ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hqp)]

theorem IntegerCircularEdgeColoring.counting_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q) (hqp : q  ≤  p) :
    q * Fintype.card G.edgeSet  ≤  p * (Fintype.card V / 2) := by
  classical
  calc
    q * Fintype.card G.edgeSet =
        Fintype.card (Σ c : ZMod p, {e : G.edgeSet // (C.colors e - c).val < q}) := by
      rw [Fintype.card_congr (windowEquiv C hqp), Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_comm _ _
    _ = ∑ c : ZMod p, Fintype.card {e : G.edgeSet // (C.colors e - c).val < q} :=
      Fintype.card_sigma
    _  ≤  ∑ _c : ZMod p, Fintype.card V / 2 :=
      Finset.sum_le_sum (fun c _ => C.window_card_bound c)
    _ = p * (Fintype.card V / 2) := by simp [ZMod.card]

theorem circulant_integerColoring_lower_bound (g : ℕ) (hg : 2  ≤  g)
    {p q : ℕ} [NeZero p] (hqp : q  ≤  p)
    (C : IntegerCircularEdgeColoring (graph g) p q) :
    q * (2 * g * order g)  ≤  p * (3 * g) := by
  classical
  let _ := Fintype.ofFinite (graph g).edgeSet
  have h := C.counting_bound hqp
  have he : Fintype.card (graph g).edgeSet = 2 * g * order g := by
    rw [← Nat.card_eq_fintype_card]
    exact card_edges g hg
  have hv : Fintype.card (ZMod (order g)) / 2 = 3 * g := by
    rw [ZMod.card]
    simp only [order]
    omega
  rwa [he, hv] at h

end CircularIndex


/-!
# The real-circle definition and the integer-to-real bridge

Colors are real numbers in `[0,r)`.  For incident distinct edges both
`1  ≤  |x-y|` and `|x-y|  ≤  r-1` hold, exactly the circular-distance condition.
-/

namespace CircularIndex

structure RealCircularEdgeColoring {V : Type*} (G : SimpleGraph V) (r : ℝ) where
  one_le : 1  ≤  r
  colors : G.edgeSet → ℝ
  nonneg : ∀ e, 0  ≤  colors e
  lt_radius : ∀ e, colors e < r
  separated : ∀ e f : G.edgeSet, e ≠ f →
    (∃ v : V, v ∈ e.val ∧ v ∈ f.val) →
      1  ≤  |colors f - colors e| ∧ |colors f - colors e|  ≤  r - 1

noncomputable def circularChromaticIndex {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | Nonempty (RealCircularEdgeColoring G r)}

theorem zmod_val_sub_wrap {p : ℕ} [NeZero p] (x y : ZMod p)
    (hle : x.val  ≤  y.val) (hne : y ≠ x) :
    (x - y).val = p - (y.val - x.val) := by
  have hne' : y - x ≠ 0 := sub_ne_zero.mpr hne
  rw [show x - y = -(y - x) by abel, ZMod.neg_val, if_neg hne', ZMod.val_sub hle]

theorem integer_gap_bounds {p q : ℕ} [NeZero p] (hq : 0 < q) (x y : ZMod p)
    (hxy : q  ≤  (y - x).val) (hyx : q  ≤  (x - y).val) (hle : x.val  ≤  y.val) :
    q  ≤  y.val - x.val ∧ q  ≤  p - (y.val - x.val) := by
  have hne : y ≠ x := by intro h; simp [h] at hxy; omega
  rw [ZMod.val_sub hle] at hxy
  rw [zmod_val_sub_wrap x y hle hne] at hyx
  exact ⟨hxy, hyx⟩

theorem real_gap_bounds (p q a b : ℕ) (hq : 0 < q) (hab : a  ≤  b) (_hb : b < p)
    (hl : q  ≤  b - a) (hu : q  ≤  p - (b - a)) :
    1  ≤  |(b : ℝ) / q - (a : ℝ) / q| ∧
      |(b : ℝ) / q - (a : ℝ) / q|  ≤  (p : ℝ) / q - 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hab' : (a : ℝ)  ≤  b := by exact_mod_cast hab
  have hl' : (q : ℝ)  ≤  (b : ℝ) - a := by
    have h := (show (q : ℝ)  ≤  ((b - a : ℕ) : ℝ) by exact_mod_cast hl)
    rwa [Nat.cast_sub hab] at h
  have hu' : (q : ℝ)  ≤  (p : ℝ) - ((b : ℝ) - a) := by
    have h := (show (q : ℝ)  ≤  ((p - (b - a) : ℕ) : ℝ) by exact_mod_cast hu)
    rwa [Nat.cast_sub (show b - a  ≤  p by omega), Nat.cast_sub hab] at h
  rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab') hq'.le)]
  constructor
  · exact (le_div_iff₀ hq').mpr (by simpa using hl')
  · apply (div_le_iff₀ hq').mpr
    rw [sub_mul, div_mul_cancel₀ _ hq'.ne', one_mul]
    linarith

theorem zmod_real_gap_bounds {p q : ℕ} [NeZero p] (hq : 0 < q) (x y : ZMod p)
    (hxy : q  ≤  (y - x).val) (hyx : q  ≤  (x - y).val) :
    1  ≤  |(y.val : ℝ) / q - (x.val : ℝ) / q| ∧
      |(y.val : ℝ) / q - (x.val : ℝ) / q|  ≤  (p : ℝ) / q - 1 := by
  rcases le_total x.val y.val with hle | hle
  · obtain ⟨hl, hu⟩ := integer_gap_bounds hq x y hxy hyx hle
    exact real_gap_bounds p q x.val y.val hq hle (ZMod.val_lt y) hl hu
  · obtain ⟨hl, hu⟩ := integer_gap_bounds hq y x hyx hxy hle
    simpa only [abs_sub_comm] using
      (real_gap_bounds p q y.val x.val hq hle (ZMod.val_lt x) hl hu)

noncomputable def IntegerCircularEdgeColoring.toReal {V : Type*} {G : SimpleGraph V}
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q) (hq : 0 < q)
    (hqp : q  ≤  p) : RealCircularEdgeColoring G ((p : ℝ) / q) where
  one_le := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    apply (le_div_iff₀ hq').mpr
    simpa using (show (q : ℝ)  ≤  p by exact_mod_cast hqp)
  colors e := (C.colors e).val / (q : ℝ)
  nonneg e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  lt_radius e := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    exact (div_lt_div_iff_of_pos_right hq').mpr (by exact_mod_cast ZMod.val_lt (C.colors e))
  separated e f hef hv := by
    exact zmod_real_gap_bounds hq (C.colors e) (C.colors f) (C.separated e f hef hv)
      (C.separated f e (Ne.symm hef) (by rcases hv with ⟨v, he, hf⟩; exact ⟨v, hf, he⟩))

theorem circularChromaticIndex_le_of_coloring {V : Type*} {G : SimpleGraph V}
    {r : ℝ} (C : RealCircularEdgeColoring G r) : circularChromaticIndex G  ≤  r := by
  apply csInf_le
  · exact ⟨1, fun s hs => hs.some.one_le⟩
  · exact ⟨C⟩

theorem circulant_circularChromaticIndex_upper_bound (g : ℕ) (hg : 2  ≤  g) :
    circularChromaticIndex (graph g)  ≤  (2 * order g : ℝ) / 3 := by
  have hpq : 3  ≤  2 * order g := by simp only [order]; omega
  have C := (circulantColoring g hg).toReal (by omega : 0 < 3) hpq
  have h := circularChromaticIndex_le_of_coloring C
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

end CircularIndex


/-!
# Acyclic colorings below an integer radius

This is the direction of Guichard's criterion used in Step 1 of
`results/circular-index-complete-minus-edge/PROOF.md` (proof by @aadrianvv),
for Mazák and Zrubák's Conjecture 2 in arXiv:2603.08822v1.

The source sums real color differences around a directed cycle. Here the same
inequality is recorded by the strictly increasing potential `n*c - r*floor c`.
This proves well-foundedness on the actual finite edge type without assuming
rational attainment or an acyclicity oracle.
-/

namespace CircularCompleteMinusEdge

open CircularIndex

def Incident {V : Type*} {G : SimpleGraph V} (e f : G.edgeSet) : Prop :=
  ∃ v : V, v ∈ e.val ∧ v ∈ f.val

theorem incident_symm {V : Type*} {G : SimpleGraph V} {e f : G.edgeSet}
    (h : Incident e f) : Incident f e := by
  rcases h with ⟨v, he, hf⟩
  exact ⟨v, hf, he⟩

structure ProperColoring {V : Type*} (G : SimpleGraph V) (n : ℕ) where
  color : G.edgeSet → Fin n
  proper : ∀ e f, e ≠ f → Incident e f → color e ≠ color f

def ProperColoring.Arc {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (C : ProperColoring G n) (e f : G.edgeSet) : Prop :=
  e ≠ f ∧ Incident e f ∧ (C.color f).val = ((C.color e).val + 1) % n

noncomputable def floorColoring {V : Type*} {G : SimpleGraph V} {r : ℝ}
    (C : RealCircularEdgeColoring G r) {n : ℕ} (hr : r < n) : ProperColoring G n where
  color e := ⟨⌊C.colors e⌋₊, (Nat.floor_lt (C.nonneg e)).mpr ((C.lt_radius e).trans hr)⟩
  proper e f hef hinc heq := by
    have heq' : ⌊C.colors e⌋₊ = ⌊C.colors f⌋₊ := congrArg Fin.val heq
    have he₁ := Nat.floor_le (C.nonneg e)
    have he₂ := Nat.lt_floor_add_one (C.colors e)
    have hf₁ := Nat.floor_le (C.nonneg f)
    have hf₂ := Nat.lt_floor_add_one (C.colors f)
    have habs : |C.colors f - C.colors e| < 1 := by
      rw [abs_lt]
      rw [heq'] at he₁ he₂
      constructor <;> linarith
    exact (not_lt_of_ge (C.separated e f hef hinc).1) habs

noncomputable def colorPotential {V : Type*} {G : SimpleGraph V} {r : ℝ}
    (C : RealCircularEdgeColoring G r) (n : ℕ) (e : G.edgeSet) : ℝ :=
  n * C.colors e - r * (⌊C.colors e⌋₊ : ℝ)

theorem colorPotential_strict_on_arc {V : Type*} {G : SimpleGraph V} {r : ℝ}
    (C : RealCircularEdgeColoring G r) {n : ℕ} (hn : 2  ≤  n) (hr : r < n)
    {e f : G.edgeSet} (h : (floorColoring C hr).Arc e f) :
    colorPotential C n e < colorPotential C n f := by
  rcases h with ⟨hef, hinc, hnext⟩
  change ⌊C.colors f⌋₊ = (⌊C.colors e⌋₊ + 1) % n at hnext
  have he_lt : ⌊C.colors e⌋₊ < n := (floorColoring C hr).color e |>.isLt
  have he₁ := Nat.floor_le (C.nonneg e)
  have he₂ := Nat.lt_floor_add_one (C.colors e)
  have hf₁ := Nat.floor_le (C.nonneg f)
  have hf₂ := Nat.lt_floor_add_one (C.colors f)
  have hsep := C.separated e f hef hinc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  dsimp only [colorPotential]
  by_cases hwrap : ⌊C.colors e⌋₊ + 1 = n
  · have hfzero : ⌊C.colors f⌋₊ = 0 := by simpa [hwrap] using hnext
    have hcast : (⌊C.colors e⌋₊ : ℝ) + 1 = n := by exact_mod_cast hwrap
    have hdiff : 1 - r  ≤  C.colors f - C.colors e := by
      have := neg_abs_le (C.colors f - C.colors e)
      linarith [hsep.2]
    rw [hfzero, Nat.cast_zero, mul_zero]
    have hmul := mul_le_mul_of_nonneg_left hdiff hnpos.le
    nlinarith
  · have hlt : ⌊C.colors e⌋₊ + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt] at hnext
    have hcast : (⌊C.colors f⌋₊ : ℝ) = (⌊C.colors e⌋₊ : ℝ) + 1 := by
      exact_mod_cast hnext
    have hdiff : 1  ≤  C.colors f - C.colors e := by
      have hpos : 0  ≤  C.colors f - C.colors e := by linarith
      simpa only [abs_of_nonneg hpos] using hsep.1
    have hmul := mul_le_mul_of_nonneg_left hdiff hnpos.le
    nlinarith

theorem wellFounded_of_finite_potential {α : Type*} [Finite α]
    (R : α → α → Prop) (p : α → ℝ) (hp : ∀ a b, R a b → p a < p b) :
    WellFounded R := by
  let S : α → α → Prop := fun a b => p a < p b
  let : IsTrans α S := ⟨fun _ _ _ hab hbc => lt_trans hab hbc⟩
  let : Std.Irrefl S := ⟨fun _ => lt_irrefl _⟩
  exact Subrelation.wf (fun {a b} h => hp a b h)
    (Finite.wellFounded_of_trans_of_irrefl S)

theorem floorColoring_wellFounded {V : Type*} {G : SimpleGraph V}
    [Finite G.edgeSet] {r : ℝ} (C : RealCircularEdgeColoring G r)
    {n : ℕ} (hn : 2  ≤  n) (hr : r < n) :
    WellFounded (floorColoring C hr).Arc :=
  wellFounded_of_finite_potential _ (colorPotential C n)
    (fun _ _ => colorPotential_strict_on_arc C hn hr)

end CircularCompleteMinusEdge


/-!
# Endpoints and expansion of edge matchings

These are the endpoint-counting inequalities E1 and E2 in Step 3 of the
accepted complete-minus-one-edge proof. A matching whose covered vertices
miss at most one vertex of the next matching has a transversal into that
matching by incident edges.
-/

namespace CircularCompleteMinusEdge

open CircularIndex

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def IsEdgeMatching (M : Finset G.edgeSet) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, Incident e f → e = f

omit [DecidableEq V] in
theorem IsEdgeMatching.mono {M N : Finset G.edgeSet} (hM : IsEdgeMatching M)
    (hNM : N ⊆ M) : IsEdgeMatching N :=
  fun e he f hf => hM e (hNM he) f (hNM hf)

noncomputable def covered (M : Finset G.edgeSet) : Finset V := by
  classical
  exact M.biUnion (fun e => e.val.toFinset)

@[simp] theorem mem_covered {M : Finset G.edgeSet} {v : V} :
    v ∈ covered M ↔ ∃ e ∈ M, v ∈ e.val := by
  classical
  simp [covered]

theorem covered_mono {M N : Finset G.edgeSet} (hMN : M ⊆ N) : covered M ⊆ covered N := by
  intro v hv
  obtain ⟨e, he, hv⟩ := mem_covered.mp hv
  exact mem_covered.mpr ⟨e, hMN he, hv⟩

theorem covered_card_le (M : Finset G.edgeSet) : (covered M).card  ≤  2 * M.card := by
  classical
  have hc (e : G.edgeSet) : e.val.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag e.val (G.not_isDiag_of_mem_edgeSet e.property)
  calc
    (covered M).card  ≤  ∑ e ∈ M, e.val.toFinset.card := Finset.card_biUnion_le
    _ = 2 * M.card := by
      simp only [hc, Finset.sum_const, smul_eq_mul]
      omega

theorem covered_card {M : Finset G.edgeSet} (hM : IsEdgeMatching M) :
    (covered M).card = 2 * M.card := by
  classical
  have hc (e : G.edgeSet) : e.val.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag e.val (G.not_isDiag_of_mem_edgeSet e.property)
  have hdis : (M : Set G.edgeSet).PairwiseDisjoint (fun e => e.val.toFinset) := by
    intro e he f hf hef
    apply Finset.disjoint_left.mpr
    intro v hve hvf
    exact hef (hM e he f hf ⟨v, by simpa using hve, by simpa using hvf⟩)
  rw [covered, Finset.card_biUnion hdis]
  simp only [hc, Finset.sum_const, smul_eq_mul]
  omega

noncomputable def neighbors (M N : Finset G.edgeSet) : Finset G.edgeSet := by
  classical
  exact N.filter (fun f => ∃ e ∈ M, Incident e f)

omit [DecidableEq V] in
@[simp] theorem mem_neighbors {M N : Finset G.edgeSet} {f : G.edgeSet} :
    f ∈ neighbors M N ↔ f ∈ N ∧ ∃ e ∈ M, Incident e f := by
  classical
  simp [neighbors]

theorem covered_subset_missing_union_neighbors (M N : Finset G.edgeSet) :
    covered M ⊆ (covered M \ covered N) ∪ covered (neighbors M N) := by
  classical
  intro v hv
  by_cases hvN : v ∈ covered N
  · apply Finset.mem_union_right
    obtain ⟨e, he, hve⟩ := mem_covered.mp hv
    obtain ⟨f, hf, hvf⟩ := mem_covered.mp hvN
    exact mem_covered.mpr ⟨f, mem_neighbors.mpr ⟨hf, e, he, v, hve, hvf⟩, hvf⟩
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvN⟩)

theorem matching_expansion {M N : Finset G.edgeSet} (hM : IsEdgeMatching M)
    (hmiss : (covered M \ covered N).card  ≤  1) : M.card  ≤  (neighbors M N).card := by
  classical
  have hc := Finset.card_le_card (covered_subset_missing_union_neighbors M N)
  have hu := Finset.card_union_le (covered M \ covered N) (covered (neighbors M N))
  have hn := covered_card_le (neighbors M N)
  rw [covered_card hM] at hc
  omega

theorem matching_transversal {M N : Finset G.edgeSet} (hM : IsEdgeMatching M)
    (hmiss : (covered M \ covered N).card  ≤  1) :
    ∃ f : {e // e ∈ M} → {e // e ∈ N},
      Function.Injective f ∧ ∀ e, Incident e.val (f e).val := by
  classical
  let t : {e // e ∈ M} → Finset G.edgeSet := fun e => N.filter (Incident e.val)
  have hHall (A : Finset {e // e ∈ M}) : A.card  ≤  (A.biUnion t).card := by
    let S : Finset G.edgeSet := A.image Subtype.val
    have hSM : S ⊆ M := by
      intro e he
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      exact a.property
    have hS : IsEdgeMatching S := hM.mono hSM
    have hm : (covered S \ covered N).card  ≤  1 := by
      apply (Finset.card_le_card ?_).trans hmiss
      intro v hv
      exact Finset.mem_sdiff.mpr ⟨covered_mono hSM (Finset.mem_sdiff.mp hv).1,
        (Finset.mem_sdiff.mp hv).2⟩
    have hA : A.card = S.card := (Finset.card_image_of_injective A Subtype.val_injective).symm
    have heq : A.biUnion t = neighbors S N := by
      ext f
      simp only [Finset.mem_biUnion, t, Finset.mem_filter, mem_neighbors, S,
        Finset.mem_image]
      constructor
      · rintro ⟨a, ha, hf, hinc⟩
        exact ⟨hf, a.val, ⟨a, ha, rfl⟩, hinc⟩
      · rintro ⟨hf, e, ⟨a, ha, rfl⟩, hinc⟩
        exact ⟨a, ha, hf, hinc⟩
    rw [hA, heq]
    exact matching_expansion hS hm
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  refine ⟨fun e => ⟨f e, (Finset.mem_filter.mp (hft e)).1⟩, ?_, ?_⟩
  · intro e g h
    exact hf (congrArg Subtype.val h)
  · intro e
    exact (Finset.mem_filter.mp (hft e)).2

end CircularCompleteMinusEdge


/-!
# The unique deficient color class

Step 2 of @aadrianvv's recorded proof of Mazák–Zrubák Conjecture 2: on
`2*h-1` vertices and `(2*h-1)*(h-1)-1` edges, every proper `2*h-1` edge
coloring has one class of size `h-2` and all other classes of size `h-1`.
-/

namespace CircularCompleteMinusEdge

open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ}

noncomputable def ProperColoring.colorClass (C : ProperColoring G n) (i : Fin n) :
    Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (fun e => C.color e = i)

@[simp] theorem ProperColoring.mem_colorClass (C : ProperColoring G n)
    (i : Fin n) (e : G.edgeSet) : e ∈ C.colorClass i ↔ C.color e = i := by
  classical
  simp [ProperColoring.colorClass]

theorem ProperColoring.colorClass_matching (C : ProperColoring G n) (i : Fin n) :
    IsEdgeMatching (C.colorClass i) := by
  intro e he f hf hinc
  by_contra hef
  exact C.proper e f hef hinc ((C.mem_colorClass i e).mp he |>.trans
    ((C.mem_colorClass i f).mp hf).symm)

theorem ProperColoring.colorClass_card_bound [Fintype V] (C : ProperColoring G n) (i : Fin n) :
    2 * (C.colorClass i).card  ≤  Fintype.card V :=
  CircularIndex.matching_card_bound _ (C.colorClass_matching i)

theorem ProperColoring.sum_colorClass_card (C : ProperColoring G n) :
    ∑ i : Fin n, (C.colorClass i).card = Fintype.card G.edgeSet := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := C.color)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simpa only [Finset.card_univ, ProperColoring.colorClass] using h.symm

theorem unique_deficit {α : Type*} [Fintype α] (a : α → ℕ) (m : ℕ)
    (hm : 0 < m) (hbound : ∀ i, a i  ≤  m)
    (htotal : ∑ i, a i = Fintype.card α * m - 1)
    (hprod : 0 < Fintype.card α * m) :
    ∃ i, a i = m - 1 ∧ ∀ j, j ≠ i → a j = m := by
  classical
  let deficit : α → ℕ := fun i => m - a i
  have hsum : ∑ i, deficit i = 1 := by
    dsimp only [deficit]
    rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => hbound i)]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, htotal]
    omega
  obtain ⟨i, hi, hpos⟩ := Finset.sum_pos_iff.mp (by omega : 0 < ∑ i, deficit i)
  have hle : deficit i  ≤  1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  have hd : deficit i = 1 := by omega
  have ha : a i = m - 1 := by
    dsimp only [deficit] at hd
    omega
  refine ⟨i, ha, ?_⟩
  intro j hji
  have hsplit := Finset.sum_erase_add Finset.univ deficit hi
  have he : ∑ k ∈ Finset.univ.erase i, deficit k = 0 := by omega
  have hj : j ∈ Finset.univ.erase i := by simp [hji]
  have hz : deficit j  ≤  ∑ k ∈ Finset.univ.erase i, deficit k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
  dsimp only [deficit] at hz
  rw [he] at hz
  have hb := hbound j
  omega

theorem ProperColoring.exists_deficient_class [Fintype V] {h : ℕ} (hh : 2  ≤  h)
    (C : ProperColoring G (2 * h - 1)) (hv : Fintype.card V = 2 * h - 1)
    (he : Fintype.card G.edgeSet = (2 * h - 1) * (h - 1) - 1) :
    ∃ i, (C.colorClass i).card = h - 2 ∧
      ∀ j, j ≠ i → (C.colorClass j).card = h - 1 := by
  have hbound (i : Fin (2 * h - 1)) : (C.colorClass i).card  ≤  h - 1 := by
    have hb := C.colorClass_card_bound i
    rw [hv] at hb
    omega
  have hsum : ∑ i, (C.colorClass i).card = Fintype.card (Fin (2 * h - 1)) * (h - 1) - 1 := by
    rw [C.sum_colorClass_card, he, Fintype.card_fin]
  have hprod : 0 < Fintype.card (Fin (2 * h - 1)) * (h - 1) := by
    rw [Fintype.card_fin]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨i, hi, hrest⟩ := unique_deficit (fun i => (C.colorClass i).card)
    (h - 1) (by omega) hbound hsum hprod
  exact ⟨i, by omega, hrest⟩

noncomputable def ProperColoring.missing [Fintype V] (C : ProperColoring G n) (i : Fin n) : Finset V := by
  classical
  exact Finset.univ \ covered (C.colorClass i)

theorem ProperColoring.missing_card [Fintype V] (C : ProperColoring G n) (i : Fin n) :
    (C.missing i).card = Fintype.card V - 2 * (C.colorClass i).card := by
  classical
  rw [ProperColoring.missing, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, covered_card (C.colorClass_matching i)]

end CircularCompleteMinusEdge


/-!
# Rotating the deficient color to zero

Subtracting a fixed color preserves the directed relation. This normalization
is Step 2(1) of the recorded complete-minus-one-edge proof.
-/

namespace CircularCompleteMinusEdge

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n]

theorem fin_one_ne_zero (hn : 2  ≤  n) : (1 : Fin n) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
  omega

theorem fin_add_one_val (hn : 2  ≤  n) (i : Fin n) :
    (i + 1).val = (i.val + 1) % n := by
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]

theorem ProperColoring.arc_iff_add (C : ProperColoring G n) (hn : 2  ≤  n)
    (e f : G.edgeSet) : C.Arc e f ↔
      e ≠ f ∧ Incident e f ∧ C.color f = C.color e + 1 := by
  rw [ProperColoring.Arc]
  simp only [← fin_add_one_val hn, Fin.ext_iff]

def ProperColoring.shift (C : ProperColoring G n) (k : Fin n) : ProperColoring G n where
  color e := C.color e - k
  proper e f hef hinc h := C.proper e f hef hinc (sub_left_inj.mp h)

theorem ProperColoring.shift_arc_iff (C : ProperColoring G n) (hn : 2  ≤  n)
    (k : Fin n) (e f : G.edgeSet) : (C.shift k).Arc e f ↔ C.Arc e f := by
  rw [(C.shift k).arc_iff_add hn, C.arc_iff_add hn]
  constructor
  · rintro ⟨hef, hinc, h⟩
    refine ⟨hef, hinc, ?_⟩
    have hh : C.color f - k = (C.color e + 1) - k := calc
      C.color f - k = (C.color e - k) + 1 := h
      _ = (C.color e + 1) - k := by abel
    exact sub_left_inj.mp hh
  · rintro ⟨hef, hinc, h⟩
    refine ⟨hef, hinc, ?_⟩
    change C.color f - k = (C.color e - k) + 1
    rw [h]
    abel

theorem ProperColoring.shift_wellFounded (C : ProperColoring G n) (hn : 2  ≤  n)
    (hwf : WellFounded C.Arc) (k : Fin n) : WellFounded (C.shift k).Arc := by
  have heq : (C.shift k).Arc = C.Arc := funext fun e => funext fun f =>
    propext (C.shift_arc_iff hn k e f)
  rwa [heq]

theorem ProperColoring.shift_colorClass [Fintype V] [Fintype G.edgeSet]
    (C : ProperColoring G n) (k i : Fin n) :
    (C.shift k).colorClass i = C.colorClass (i + k) := by
  classical
  ext e
  simp only [ProperColoring.mem_colorClass, ProperColoring.shift, sub_eq_iff_eq_add]

theorem exists_normalized_coloring [Fintype V] [Fintype G.edgeSet]
    {h : ℕ} [NeZero (2 * h - 1)] (hh : 2  ≤  h) (C : ProperColoring G (2 * h - 1))
    (hwf : WellFounded C.Arc) (hv : Fintype.card V = 2 * h - 1)
    (he : Fintype.card G.edgeSet = (2 * h - 1) * (h - 1) - 1) :
    ∃ C' : ProperColoring G (2 * h - 1),
      WellFounded C'.Arc ∧ (C'.colorClass 0).card = h - 2 ∧
      ∀ i, i ≠ 0 → (C'.colorClass i).card = h - 1 := by
  classical
  obtain ⟨k, hk, hother⟩ := C.exists_deficient_class hh hv he
  refine ⟨C.shift k, C.shift_wellFounded (by omega) hwf k, ?_, ?_⟩
  · simpa only [C.shift_colorClass, zero_add] using hk
  · intro i hi
    rw [C.shift_colorClass]
    apply hother
    intro hit
    apply hi
    exact add_right_cancel (show i + k = 0 + k by simpa using hit)

end CircularCompleteMinusEdge


/-!
# Finite longest-path levels

The finite longest-path construction used in Step 3 of the accepted proof of
Mazák–Zrubák Conjecture 2. Every positive level has an immediate predecessor
one level below, and every intermediate level is attained. The relation need
not be transitive. Well-foundedness is the only ordering assumption.
-/

namespace CircularCompleteMinusEdge

section Levels

variable {α : Type*} [Fintype α] (R : α → α → Prop) [DecidableRel R]
    (hwf : WellFounded R)

noncomputable def longestLevel : α → ℕ := by
  exact hwf.fix fun x rec =>
    (Finset.univ : Finset {y // R y x}).sup (fun y => rec y.val y.property + 1)

theorem longestLevel_eq (x : α) :
    longestLevel R hwf x =
      (Finset.univ : Finset {y // R y x}).sup (fun y => longestLevel R hwf y.val + 1) := by
  classical
  unfold longestLevel
  rw [WellFounded.fix_eq]

theorem longestLevel_lt {x y : α} (hxy : R x y) :
    longestLevel R hwf x < longestLevel R hwf y := by
  classical
  rw [longestLevel_eq R hwf y]
  exact Nat.lt_of_succ_le (Finset.le_sup (f := fun z : {z // R z y} =>
    longestLevel R hwf z.val + 1) (Finset.mem_univ ⟨x, hxy⟩))

theorem longestLevel_zero_iff (x : α) :
    longestLevel R hwf x = 0 ↔ ∀ y, ¬ R y x := by
  classical
  constructor
  · intro hx y hy
    have := longestLevel_lt R hwf hy
    omega
  · intro hx
    rw [longestLevel_eq]
    apply (Finset.sup_eq_bot_iff _ _).mpr
    intro y _
    exact False.elim (hx y.val y.property)

theorem longestLevel_predecessor {x : α} (hx : 0 < longestLevel R hwf x) :
    ∃ y, R y x ∧ longestLevel R hwf x = longestLevel R hwf y + 1 := by
  classical
  have hn : (Finset.univ : Finset {y // R y x}).Nonempty := by
    by_contra hn
    have hz : longestLevel R hwf x = 0 := (longestLevel_zero_iff R hwf x).mpr (by
      intro y hy
      exact hn ⟨⟨y, hy⟩, Finset.mem_univ _⟩)
    omega
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset {y // R y x}) hn (fun y => longestLevel R hwf y.val + 1)
  exact ⟨y.val, y.property, (longestLevel_eq R hwf x).trans hy⟩

theorem longestLevel_attains_below (x : α) {k : ℕ} (hk : k  ≤  longestLevel R hwf x) :
    ∃ y, longestLevel R hwf y = k := by
  induction x using hwf.induction with
  | h x ih =>
    by_cases heq : longestLevel R hwf x = k
    · exact ⟨x, heq⟩
    · obtain ⟨y, hy, hlevel⟩ := longestLevel_predecessor R hwf (by omega :
        0 < longestLevel R hwf x)
      exact ih y hy (by omega)

theorem longestLevel_lt_card (x : α) : longestLevel R hwf x < Fintype.card α := by
  classical
  let f : Fin (longestLevel R hwf x + 1) → α := fun i =>
    (longestLevel_attains_below R hwf x (by omega : i.val  ≤  longestLevel R hwf x)).choose
  have hf (i : Fin (longestLevel R hwf x + 1)) : longestLevel R hwf (f i) = i.val :=
    (longestLevel_attains_below R hwf x (by omega : i.val  ≤  longestLevel R hwf x)).choose_spec
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    rw [← hf i, ← hf j, hij]
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hcard
  omega

include hwf in
theorem exists_source [Nonempty α] : ∃ x, ∀ y, ¬ R y x := by
  obtain ⟨x, hx⟩ := longestLevel_attains_below R hwf (Classical.arbitrary α) (Nat.zero_le _)
  exact ⟨x, (longestLevel_zero_iff R hwf x).mp hx⟩

end Levels

end CircularCompleteMinusEdge


/-!
# The unique source and sink

Step 2(2) of the recorded proof. The argument uses actual endpoint sets:
every ordinary color misses one vertex, while color zero misses three.
-/

namespace CircularCompleteMinusEdge

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {n : ℕ} [NeZero n]

def ProperColoring.IsSource (C : ProperColoring G n) (e : G.edgeSet) : Prop :=
  ∀ f, ¬ C.Arc f e

def ProperColoring.IsSink (C : ProperColoring G n) (e : G.edgeSet) : Prop :=
  ∀ f, ¬ C.Arc e f

omit [NeZero n] in
@[simp] theorem ProperColoring.mem_missing (C : ProperColoring G n) (i : Fin n) (v : V) :
    v ∈ C.missing i ↔ ∀ e, C.color e = i → v ∉ e.val := by
  classical
  simp [ProperColoring.missing]

theorem ProperColoring.source_iff_missing (C : ProperColoring G n) (hn : 2  ≤  n)
    (e : G.edgeSet) : C.IsSource e ↔ ∀ v ∈ e.val, v ∈ C.missing (C.color e - 1) := by
  classical
  constructor
  · intro hs v hv
    rw [C.mem_missing]
    intro f hf hvf
    apply hs f
    rw [C.arc_iff_add hn]
    refine ⟨?_, ⟨v, hvf, hv⟩, ?_⟩
    · intro hfe
      subst f
      have : (1 : Fin n) = 0 := by
        have hh := congrArg (fun z : Fin n => C.color e - z) hf
        simpa using hh.symm
      exact fin_one_ne_zero hn this
    · rw [hf, sub_add_cancel]
  · intro hm f hf
    rcases (C.arc_iff_add hn f e).mp hf with ⟨_, ⟨v, hvf, hve⟩, hcolor⟩
    have hmissing := (C.mem_missing _ v).mp (hm v hve)
    exact hmissing f (by rw [hcolor]; abel) hvf

theorem ProperColoring.sink_iff_missing (C : ProperColoring G n) (hn : 2  ≤  n)
    (e : G.edgeSet) : C.IsSink e ↔ ∀ v ∈ e.val, v ∈ C.missing (C.color e + 1) := by
  classical
  constructor
  · intro hs v hv
    rw [C.mem_missing]
    intro f hf hvf
    apply hs f
    rw [C.arc_iff_add hn]
    refine ⟨?_, ⟨v, hv, hvf⟩, hf⟩
    intro hef
    subst f
    have : (1 : Fin n) = 0 := by simpa using hf.symm
    exact fin_one_ne_zero hn this
  · intro hm f hf
    rcases (C.arc_iff_add hn e f).mp hf with ⟨_, ⟨v, hve, hvf⟩, hcolor⟩
    exact (C.mem_missing _ v).mp (hm v hve) f hcolor hvf

omit [Fintype V] [Fintype G.edgeSet] in
theorem endpoints_card_two [DecidableEq V] (e : G.edgeSet) : e.val.toFinset.card = 2 := by
  classical
  exact Sym2.card_toFinset_of_not_isDiag e.val (G.not_isDiag_of_mem_edgeSet e.property)

theorem edge_missing_color_zero (C : ProperColoring G n)
    (hmiss : ∀ i : Fin n, i ≠ 0 → (C.missing i).card = 1)
    (e : G.edgeSet) (i : Fin n) (he : ∀ v ∈ e.val, v ∈ C.missing i) : i = 0 := by
  classical
  by_contra hi
  have hsub : e.val.toFinset ⊆ C.missing i := by
    intro v hv
    exact he v (by simpa using hv)
  have hc := Finset.card_le_card hsub
  rw [endpoints_card_two, hmiss i hi] at hc
  omega

theorem ProperColoring.source_color (C : ProperColoring G n) (hn : 2  ≤  n)
    (hmiss : ∀ i : Fin n, i ≠ 0 → (C.missing i).card = 1)
    {e : G.edgeSet} (he : C.IsSource e) : C.color e = 1 := by
  exact sub_eq_zero.mp (edge_missing_color_zero C hmiss e (C.color e - 1)
    ((C.source_iff_missing hn e).mp he))

theorem ProperColoring.sink_color (C : ProperColoring G n) (hn : 2  ≤  n)
    (hmiss : ∀ i : Fin n, i ≠ 0 → (C.missing i).card = 1)
    {e : G.edgeSet} (he : C.IsSink e) : C.color e = -1 := by
  have hz := edge_missing_color_zero C hmiss e (C.color e + 1)
    ((C.sink_iff_missing hn e).mp he)
  exact eq_neg_of_add_eq_zero_left hz

omit [Fintype V] [NeZero n] in
theorem same_color_edges_in_three_eq (C : ProperColoring G n) (i : Fin n)
    (A : Finset V) (hA : A.card = 3) {e f : G.edgeSet}
    (he : C.color e = i) (hf : C.color f = i)
    (heA : ∀ v ∈ e.val, v ∈ A) (hfA : ∀ v ∈ f.val, v ∈ A) : e = f := by
  classical
  by_contra hef
  have hsubset : ({e, f} : Finset G.edgeSet) ⊆ C.colorClass i := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact (C.mem_colorClass i _).mpr he
    · exact (C.mem_colorClass i _).mpr hf
  have hM : IsEdgeMatching ({e, f} : Finset G.edgeSet) :=
    (C.colorClass_matching i).mono hsubset
  have hsub : covered ({e, f} : Finset G.edgeSet) ⊆ A := by
    intro v hv
    obtain ⟨g, hg, hvg⟩ := mem_covered.mp hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact heA v hvg
    · exact hfA v hvg
  have hc := Finset.card_le_card hsub
  rw [covered_card hM, Finset.card_pair hef, hA] at hc
  omega

theorem ProperColoring.source_unique (C : ProperColoring G n) (hn : 2  ≤  n)
    (hsmall : (C.missing 0).card = 3)
    (hmiss : ∀ i : Fin n, i ≠ 0 → (C.missing i).card = 1)
    {e f : G.edgeSet} (he : C.IsSource e) (hf : C.IsSource f) : e = f := by
  have hec := C.source_color hn hmiss he
  have hfc := C.source_color hn hmiss hf
  apply same_color_edges_in_three_eq C 1 (C.missing 0) hsmall hec hfc
  · simpa only [hec, sub_self] using (C.source_iff_missing hn e).mp he
  · simpa only [hfc, sub_self] using (C.source_iff_missing hn f).mp hf

theorem ProperColoring.sink_unique (C : ProperColoring G n) (hn : 2  ≤  n)
    (hsmall : (C.missing 0).card = 3)
    (hmiss : ∀ i : Fin n, i ≠ 0 → (C.missing i).card = 1)
    {e f : G.edgeSet} (he : C.IsSink e) (hf : C.IsSink f) : e = f := by
  have hec := C.sink_color hn hmiss he
  have hfc := C.sink_color hn hmiss hf
  apply same_color_edges_in_three_eq C (-1) (C.missing 0) hsmall hec hfc
  · simpa only [hec, neg_add_cancel] using (C.sink_iff_missing hn e).mp he
  · simpa only [hfc, neg_add_cancel] using (C.sink_iff_missing hn f).mp hf

omit [Fintype V] [NeZero n] in
theorem ProperColoring.exists_source [Nonempty G.edgeSet]
    (C : ProperColoring G n) (hwf : WellFounded C.Arc) : ∃ e, C.IsSource e := by
  classical
  exact CircularCompleteMinusEdge.exists_source C.Arc hwf

omit [Fintype V] [NeZero n] in
theorem ProperColoring.exists_sink [Nonempty G.edgeSet]
    (C : ProperColoring G n) (hwf : WellFounded C.Arc) : ∃ e, C.IsSink e := by
  classical
  obtain ⟨e, _, he⟩ := Finset.exists_max_image Finset.univ (longestLevel C.Arc hwf)
    Finset.univ_nonempty
  refine ⟨e, fun f hf => ?_⟩
  exact (not_lt_of_ge (he f (Finset.mem_univ _))) (longestLevel_lt C.Arc hwf hf)

end CircularCompleteMinusEdge


/-!
# Acyclic transversals form one spanning directed path

This implements a finite Hall reformulation of Step 3 of the recorded proof.
The chosen arcs have one outgoing edge except at the sink and one incoming
edge except at the source. Well-foundedness excludes a separate cycle. The
resulting order also respects every arc of the original relation.
-/

namespace CircularCompleteMinusEdge

structure PathMatching {α : Type*} (R : α → α → Prop) where
  source : α
  sink : α
  next : {a // a ≠ sink} ≃ {a // a ≠ source}
  follows : ∀ a, R a.val (next a).val

namespace PathMatching

variable {α : Type*} {R : α → α → Prop} (D : PathMatching R)

def Selected (a b : α) : Prop := ∃ ha : a ≠ D.sink, (D.next ⟨a, ha⟩).val = b

theorem selected_sub {a b : α} (h : D.Selected a b) : R a b := by
  obtain ⟨ha, h⟩ := h
  rw [← h]
  exact D.follows ⟨a, ha⟩

theorem selected_out_unique {a b c : α} (hb : D.Selected a b)
    (hc : D.Selected a c) : b = c := by
  obtain ⟨ha, hb⟩ := hb
  obtain ⟨ha', hc⟩ := hc
  exact hb.symm.trans hc

theorem selected_in_unique {a b c : α} (ha : D.Selected a c)
    (hb : D.Selected b c) : a = b := by
  obtain ⟨ha', ha⟩ := ha
  obtain ⟨hb', hb⟩ := hb
  exact congrArg Subtype.val (D.next.injective (Subtype.ext (ha.trans hb.symm)))

theorem selected_source_iff (a : α) : (∀ b, ¬ D.Selected b a) ↔ a = D.source := by
  constructor
  · intro hs
    by_contra ha
    let b := D.next.symm ⟨a, ha⟩
    apply hs b.val
    refine ⟨b.property, ?_⟩
    exact congrArg Subtype.val (D.next.apply_symm_apply ⟨a, ha⟩)
  · rintro rfl b ⟨hb, heq⟩
    exact (D.next ⟨b, hb⟩).property heq

theorem selected_wellFounded (hwf : WellFounded R) : WellFounded D.Selected :=
  Subrelation.wf (fun {_ _} h => D.selected_sub h) hwf

section Finite

variable [Fintype α] (hwf : WellFounded R)

noncomputable def level (a : α) : ℕ := by
  classical
  exact longestLevel D.Selected (D.selected_wellFounded hwf) a

theorem level_zero_iff (a : α) : D.level hwf a = 0 ↔ a = D.source := by
  classical
  exact (longestLevel_zero_iff D.Selected (D.selected_wellFounded hwf) a).trans
    (D.selected_source_iff a)

theorem level_predecessor {a : α} (ha : 0 < D.level hwf a) :
    ∃ b, D.Selected b a ∧ D.level hwf a = D.level hwf b + 1 := by
  classical
  exact longestLevel_predecessor D.Selected (D.selected_wellFounded hwf) ha

theorem level_lt_of_selected {a b : α} (hab : D.Selected a b) :
    D.level hwf a < D.level hwf b := by
  classical
  exact longestLevel_lt D.Selected (D.selected_wellFounded hwf) hab

theorem level_injective : Function.Injective (D.level hwf) := by
  have haux : ∀ k : ℕ, ∀ a b : α,
      D.level hwf a = k → D.level hwf b = k → a = b := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b ha hb
      by_cases hk : k = 0
      · exact ((D.level_zero_iff hwf a).mp (ha.trans hk)).trans
          ((D.level_zero_iff hwf b).mp (hb.trans hk)).symm
      · obtain ⟨x, hxa, hxa'⟩ := D.level_predecessor hwf (by omega : 0 < D.level hwf a)
        obtain ⟨y, hyb, hyb'⟩ := D.level_predecessor hwf (by omega : 0 < D.level hwf b)
        have hxy : x = y := ih (D.level hwf x) (by omega) x y rfl (by omega)
        subst y
        exact D.selected_out_unique hxa hyb
  intro a b hab
  exact haux (D.level hwf a) a b rfl hab.symm

theorem level_lt_card (a : α) : D.level hwf a < Fintype.card α := by
  classical
  exact longestLevel_lt_card D.Selected (D.selected_wellFounded hwf) a

noncomputable def orderEquiv : α ≃ Fin (Fintype.card α) := by
  let f : α → Fin (Fintype.card α) := fun a => ⟨D.level hwf a, D.level_lt_card hwf a⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨?_, by simp⟩
  intro a b h
  exact D.level_injective hwf (congrArg Fin.val h)

@[simp] theorem orderEquiv_val (a : α) : (D.orderEquiv hwf a).val = D.level hwf a := rfl

theorem relation_of_levels_consecutive {a b : α}
    (hab : D.level hwf b = D.level hwf a + 1) : R a b := by
  obtain ⟨x, hxb, hlevel⟩ := D.level_predecessor hwf (by omega : 0 < D.level hwf b)
  have hxa : x = a := D.level_injective hwf (by omega)
  subst x
  exact D.selected_sub hxb

theorem transGen_of_level_lt {a b : α} (hab : D.level hwf a < D.level hwf b) :
    Relation.TransGen R a b := by
  have haux : ∀ k : ℕ, ∀ b : α, D.level hwf b = k →
      ∀ a : α, D.level hwf a < k → Relation.TransGen R a b := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro b hb a ha
      obtain ⟨x, hxb, hlevel⟩ := D.level_predecessor hwf (by omega : 0 < D.level hwf b)
      by_cases hax : D.level hwf a = D.level hwf x
      · have heq := D.level_injective hwf hax
        subst x
        exact Relation.TransGen.single (D.selected_sub hxb)
      · exact (ih (D.level hwf x) (by omega) x rfl a (by omega)).tail (D.selected_sub hxb)
  exact haux (D.level hwf b) b rfl a hab

theorem level_lt_of_relation {a b : α} (hab : R a b) : D.level hwf a < D.level hwf b := by
  by_contra h
  by_cases heq : D.level hwf a = D.level hwf b
  · have heq' := D.level_injective hwf heq
    subst b
    exact hwf.asymmetric a a hab hab
  · have hba : Relation.TransGen R b a := D.transGen_of_level_lt hwf (by omega)
    exact hwf.transGen.asymmetric a b (Relation.TransGen.single hab) hba

end Finite

end PathMatching

end CircularCompleteMinusEdge


/-!
# Assembling the color transversals

The source's endpoint inequalities E1 and E2 are applied to each color class.
Their Hall transversals together give a bijection from all edges except the
sink to all edges except the source, along actual directed color arcs.
-/

namespace CircularCompleteMinusEdge

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {n : ℕ} [NeZero n]

omit [Fintype V] [Fintype G.edgeSet] in
theorem covered_erase_disjoint {M : Finset G.edgeSet} (hM : IsEdgeMatching M)
    {e : G.edgeSet} (he : e ∈ M) : ∀ v ∈ covered (M.erase e), v ∉ e.val := by
  classical
  intro v hv hve
  obtain ⟨f, hf, hvf⟩ := mem_covered.mp hv
  have hfe := hM f (Finset.mem_erase.mp hf).2 e he ⟨v, hvf, hve⟩
  exact (Finset.mem_erase.mp hf).1 hfe

noncomputable def ProperColoring.nextDomain (C : ProperColoring G n)
    (sink : G.edgeSet) (i : Fin n) : Finset G.edgeSet := by
  classical
  exact (C.colorClass i).erase sink

theorem ProperColoring.nextDomain_expansion (C : ProperColoring G n) (hn : 2  ≤  n)
    (hsmall : (C.missing 0).card = 3)
    (hmiss : ∀ i : Fin n, i ≠ 0 → (C.missing i).card = 1)
    {sink : G.edgeSet} (hsink : C.IsSink sink) (i : Fin n) :
    (covered (C.nextDomain sink i) \ covered (C.colorClass (i + 1))).card  ≤  1 := by
  classical
  by_cases hi : i + 1 = 0
  · have hic : i = -1 := eq_neg_of_add_eq_zero_left hi
    have hsc : C.color sink = i := (C.sink_color hn hmiss hsink).trans hic.symm
    have hmem : sink ∈ C.colorClass i := (C.mem_colorClass i sink).mpr hsc
    have hsA : sink.val.toFinset ⊆ C.missing 0 := by
      intro v hv
      have h := (C.sink_iff_missing hn sink).mp hsink v (by simpa using hv)
      simpa only [hsc, hi] using h
    have hbound : (C.missing 0 \ sink.val.toFinset).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsA, hsmall, endpoints_card_two]
    rw [hi]
    apply (Finset.card_le_card ?_).trans hbound.le
    intro v hv
    obtain ⟨hdom, hnot⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · apply (C.mem_missing 0 v).mpr
      intro e he hve
      exact hnot (mem_covered.mpr ⟨e, (C.mem_colorClass 0 e).mpr he, hve⟩)
    · simpa using covered_erase_disjoint (C.colorClass_matching i) hmem v hdom
  · apply (Finset.card_le_card ?_).trans (hmiss (i + 1) hi).le
    intro v hv
    apply (C.mem_missing (i + 1) v).mpr
    intro e he hve
    exact (Finset.mem_sdiff.mp hv).2
      (mem_covered.mpr ⟨e, (C.mem_colorClass (i + 1) e).mpr he, hve⟩)

theorem exists_pathMatching (C : ProperColoring G n) (hn : 2  ≤  n)
    (hsmall : (C.missing 0).card = 3)
    (hmiss : ∀ i : Fin n, i ≠ 0 → (C.missing i).card = 1)
    (source sink : G.edgeSet) (hsource : C.IsSource source) (hsink : C.IsSink sink) :
    ∃ D : PathMatching C.Arc, D.source = source ∧ D.sink = sink := by
  classical
  have htrans (i : Fin n) :
      ∃ f : {e // e ∈ C.nextDomain sink i} → {e // e ∈ C.colorClass (i + 1)},
        Function.Injective f ∧ ∀ e, Incident e.val (f e).val := by
    apply matching_transversal
    · exact (C.colorClass_matching i).mono (Finset.erase_subset _ _)
    · exact C.nextDomain_expansion hn hsmall hmiss hsink i
  choose f hfinj hfinc using htrans
  have hf_same (i j : Fin n) (hij : i = j) (e : G.edgeSet)
      (hi : e ∈ C.nextDomain sink i) (hj : e ∈ C.nextDomain sink j) :
      (f i ⟨e, hi⟩).val = (f j ⟨e, hj⟩).val := by
    subst j
    rfl
  have hin (e : {e : G.edgeSet // e ≠ sink}) : e.val ∈ C.nextDomain sink (C.color e.val) := by
    simp [ProperColoring.nextDomain, e.property]
  let F : {e : G.edgeSet // e ≠ sink} → G.edgeSet :=
    fun e => (f (C.color e.val) ⟨e.val, hin e⟩).val
  have hcolor (e : {e : G.edgeSet // e ≠ sink}) : C.color (F e) = C.color e.val + 1 :=
    (C.mem_colorClass _ _).mp (f (C.color e.val) ⟨e.val, hin e⟩).property
  have hArc (e : {e : G.edgeSet // e ≠ sink}) : C.Arc e.val (F e) := by
    rw [C.arc_iff_add hn]
    refine ⟨?_, hfinc (C.color e.val) ⟨e.val, hin e⟩, hcolor e⟩
    intro he
    have hc : C.color e.val = C.color e.val + 1 := by simpa only [← he] using hcolor e
    have : (1 : Fin n) = 0 := by simpa using hc.symm
    exact fin_one_ne_zero hn this
  have hF_inj : Function.Injective F := by
    intro a b hab
    have hcol : C.color a.val = C.color b.val := by
      apply add_right_cancel (b := (1 : Fin n))
      rw [← hcolor a, ← hcolor b, hab]
    have ha : a.val ∈ C.nextDomain sink (C.color b.val) := by simpa only [hcol] using hin a
    have hfa : (f (C.color b.val) ⟨a.val, ha⟩).val = F a := by
      exact hf_same _ _ hcol.symm a.val ha (hin a)
    have hh : f (C.color b.val) ⟨a.val, ha⟩ = f (C.color b.val) ⟨b.val, hin b⟩ := by
      apply Subtype.ext
      exact hfa.trans hab
    have heq := congrArg Subtype.val (hfinj _ hh)
    exact Subtype.ext heq
  have hav (e : {e : G.edgeSet // e ≠ sink}) : F e ≠ source := by
    intro he
    exact hsource e.val (he ▸ hArc e)
  let F' : {e : G.edgeSet // e ≠ sink} → {e : G.edgeSet // e ≠ source} :=
    fun e => ⟨F e, hav e⟩
  have hbij : Function.Bijective F' := by
    apply (Fintype.bijective_iff_injective_and_card F').mpr
    constructor
    · intro a b h
      exact hF_inj (congrArg Subtype.val h)
    · simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  refine ⟨⟨source, sink, Equiv.ofBijective F' hbij, ?_⟩, rfl, rfl⟩
  intro e
  exact hArc e

end CircularCompleteMinusEdge


/-!
# The actual complete graph with one deleted edge

Definitions, cardinalities, degrees, and the explicit upper circular coloring
for Mazák–Zrubák Conjecture 2. Vertex labels are arbitrary throughout.
-/

namespace CircularCompleteMinusEdge

open CircularIndex

def graph {V : Type*} (u v : V) : SimpleGraph V :=
  (⊤ : SimpleGraph V).deleteEdges {s(u, v)}

instance {V : Type*} [DecidableEq V] (u v : V) : DecidableRel (graph u v).Adj := by
  unfold graph
  infer_instance

@[simp] theorem graph_adj {V : Type*} (u v x y : V) :
    (graph u v).Adj x y ↔ x ≠ y ∧ s(x, y) ≠ s(u, v) := by
  simp [graph]

theorem graph_swap {V : Type*} (u v : V) : graph u v = graph v u := by
  simp [graph, Sym2.eq_swap]

theorem graph_adj_normal {V : Type*} {u v x y : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    (graph u v).Adj x y ↔ x ≠ y := by
  simp [graph_adj, hxu, hxv]

theorem graph_adj_special {V : Type*} {u v y : V} (huv : u ≠ v) :
    (graph u v).Adj u y ↔ y ≠ u ∧ y ≠ v := by
  simp [graph_adj, huv, ne_comm]

theorem graph_edge_card {V : Type*} [Fintype V] (u v : V) (huv : u ≠ v) :
    Nat.card (graph u v).edgeSet = (Fintype.card V).choose 2 - 1 := by
  classical
  let := Fintype.ofFinite (graph u v).edgeSet
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  have hedge : (graph u v).edgeFinset = (⊤ : SimpleGraph V).edgeFinset.erase s(u, v) := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.mem_edgeFinset]
    simp [graph, and_comm]
  rw [hedge, Finset.card_erase_of_mem]
  · rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  · simpa using huv

theorem graph_edge_card_parameter {V : Type*} [Fintype V] (u v : V) (huv : u ≠ v)
    (h : ℕ) (hh : 2  ≤  h) (hv : Fintype.card V = 2 * h - 1) :
    Nat.card (graph u v).edgeSet = (2 * h - 1) * (h - 1) - 1 := by
  rw [graph_edge_card u v huv, hv, Nat.choose_two_right]
  have hprod : (2 * h - 1) * (2 * h - 1 - 1) = ((2 * h - 1) * (h - 1)) * 2 := by
    have ha : 2 * h - 1 - 1 = 2 * (h - 1) := by omega
    rw [ha]
    ring
  rw [hprod, Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem graph_normal_degree {V : Type*} [Fintype V] [DecidableEq V] {u v x : V}
    (hxu : x ≠ u) (hxv : x ≠ v) : (graph u v).degree x = Fintype.card V - 1 := by
  classical
  have heq : (graph u v).neighborFinset x = Finset.univ.erase x := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, graph_adj_normal hxu hxv,
      Finset.mem_erase, Finset.mem_univ, and_true, ne_comm]
  rw [SimpleGraph.degree, heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

theorem graph_special_degree {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    (graph u v).degree u = Fintype.card V - 2 := by
  classical
  have heq : (graph u v).neighborFinset u = (Finset.univ.erase u).erase v := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, graph_adj_special huv,
      Finset.mem_erase, Finset.mem_univ, true_and, and_comm]
  rw [SimpleGraph.degree, heq,
    Finset.card_erase_of_mem (by simp [huv.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  omega

theorem graph_special_degree_right {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    (graph u v).degree v = Fintype.card V - 2 := by
  classical
  have heq : (graph u v).neighborFinset v = (Finset.univ.erase v).erase u := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, true_and]
    rw [show (graph u v).Adj v y ↔ y ≠ v ∧ y ≠ u by
      simp [graph_adj, huv, ne_comm, and_comm, and_left_comm, and_assoc]]
    tauto
  rw [SimpleGraph.degree, heq,
    Finset.card_erase_of_mem (by simp [huv]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  omega

def endpointSum {V : Type*} {n : ℕ} (label : V → ZMod n) : Sym2 V → ZMod n :=
  Sym2.lift ⟨fun x y => label x + label y, fun _ _ => add_comm _ _⟩

theorem endpointSum_ne_of_incident {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (label : V → ZMod n) (hinj : Function.Injective label)
    {e f : G.edgeSet} (hef : e ≠ f) (hinc : Incident e f) :
    endpointSum label e.val ≠ endpointSum label f.val := by
  rcases hinc with ⟨x, he, hf⟩
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp he
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hf
  intro h
  rw [hy, hz] at h
  change label x + label y = label x + label z at h
  have hyz : y = z := hinj (add_left_cancel h)
  apply hef
  apply Subtype.ext
  rw [hy, hz, hyz]

noncomputable def labelColoring {V : Type*} (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (label : V → ZMod n) (hinj : Function.Injective label) :
    IntegerCircularEdgeColoring G n 1 where
  colors e := endpointSum label e.val
  separated e f hef hinc := by
    have hne := endpointSum_ne_of_incident label hinj hef hinc
    have hval : (endpointSum label f.val - endpointSum label e.val).val ≠ 0 := by
      intro hz
      have heq : endpointSum label f.val - endpointSum label e.val = 0 := by
        simpa only [ZMod.val_eq_zero] using hz
      exact hne (sub_eq_zero.mp heq).symm
    omega

theorem exists_real_coloring_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (hn : 1  ≤  n) (hcard : Fintype.card V = n) :
    Nonempty (RealCircularEdgeColoring G (n : ℝ)) := by
  classical
  let : NeZero n := ⟨by omega⟩
  let label : V ≃ ZMod n := Fintype.equivOfCardEq (by simpa only [ZMod.card] using hcard)
  have C := (labelColoring G label label.injective).toReal (by decide : 0 < 1) hn
  have C' : RealCircularEdgeColoring G (n : ℝ) := by
    simpa only [Nat.cast_one, div_one] using C
  exact ⟨C'⟩

theorem circularChromaticIndex_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (hn : 1  ≤  n) (hcard : Fintype.card V = n) :
    circularChromaticIndex G  ≤  n :=
  circularChromaticIndex_le_of_coloring (exists_real_coloring_card G hn hcard).some

end CircularCompleteMinusEdge


/-!
# The linear order of the actual edge set

The conclusion of Step 3 of the recorded proof, obtained from its endpoint
expansion by the proved Hall reformulation. Consecutive positions are incident,
the colors are position plus one modulo the number of colors, and all original
directed arcs increase position.
-/

namespace CircularCompleteMinusEdge

open scoped Fin.NatCast

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {n : ℕ} [NeZero n]

structure LinearEdgeOrder (C : ProperColoring G n) where
  position : G.edgeSet ≃ Fin (Fintype.card G.edgeSet)
  arc_increases : ∀ e f, C.Arc e f → (position e).val < (position f).val
  consecutive : ∀ e f, (position f).val = (position e).val + 1 → Incident e f
  color_position : ∀ e, C.color e = (((position e).val + 1 : ℕ) : Fin n)

omit [Fintype V] in
theorem LinearEdgeOrder.same_color_forbidden {C : ProperColoring G n}
    (L : LinearEdgeOrder C) {e f : G.edgeSet}
    (hef : (L.position e).val < (L.position f).val) (hinc : Incident e f) :
    C.color e ≠ C.color f := by
  apply C.proper e f _ hinc
  intro h
  subst f
  exact lt_irrefl _ hef

omit [Fintype V] in
theorem LinearEdgeOrder.backward_color_forbidden {C : ProperColoring G n}
    (L : LinearEdgeOrder C) (hn : 2  ≤  n) {e f : G.edgeSet}
    (hef : (L.position e).val < (L.position f).val) (hinc : Incident e f) :
    C.color e ≠ C.color f + 1 := by
  intro hc
  have hfe : f ≠ e := by
    intro h
    subst f
    exact lt_irrefl _ hef
  have h := L.arc_increases f e ((C.arc_iff_add hn f e).mpr ⟨hfe, incident_symm hinc, hc⟩)
  omega

omit [Fintype V] in
theorem pathMatching_color_level (C : ProperColoring G n) (hn : 2  ≤  n)
    (hwf : WellFounded C.Arc) (D : PathMatching C.Arc)
    (hs : C.color D.source = 1) (e : G.edgeSet) :
    C.color e = ((D.level hwf e + 1 : ℕ) : Fin n) := by
  have haux : ∀ k : ℕ, ∀ e : G.edgeSet, D.level hwf e = k → C.color e = ((k + 1 : ℕ) : Fin n) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro e he
      by_cases hk : k = 0
      · have heq := (D.level_zero_iff hwf e).mp (he.trans hk)
        rw [hk]
        simpa only [heq, Nat.zero_add, Nat.cast_one] using hs
      · obtain ⟨f, hfe, hlevel⟩ := D.level_predecessor hwf (by omega : 0 < D.level hwf e)
        have hcf := ih (D.level hwf f) (by omega) f rfl
        have hce := ((C.arc_iff_add hn f e).mp (D.selected_sub hfe)).2.2
        have hk' : k = D.level hwf f + 1 := by omega
        rw [hce, hcf, hk']
        simp only [Nat.cast_add, Nat.cast_one]
  exact haux (D.level hwf e) e rfl

theorem exists_linearEdgeOrder [Nonempty G.edgeSet] (C : ProperColoring G n)
    (hn : 2  ≤  n) (hwf : WellFounded C.Arc)
    (hsmall : (C.missing 0).card = 3)
    (hmiss : ∀ i : Fin n, i ≠ 0 → (C.missing i).card = 1) :
    Nonempty (LinearEdgeOrder C) := by
  classical
  obtain ⟨source, hsource⟩ := C.exists_source hwf
  obtain ⟨sink, hsink⟩ := C.exists_sink hwf
  obtain ⟨D, hDs, _⟩ := exists_pathMatching C hn hsmall hmiss source sink hsource hsink
  have hs : C.color D.source = 1 := by
    rw [hDs]
    exact C.source_color hn hmiss hsource
  refine ⟨⟨D.orderEquiv hwf, ?_, ?_, ?_⟩⟩
  · intro e f hef
    exact D.level_lt_of_relation hwf hef
  · intro e f hef
    exact (D.relation_of_levels_consecutive hwf hef).2.1
  · exact pathMatching_color_level C hn hwf D hs

theorem real_coloring_gives_linear_order {h : ℕ} [NeZero (2 * h - 1)]
    [Nonempty G.edgeSet] (hh : 2  ≤  h)
    (hv : Fintype.card V = 2 * h - 1)
    (he : Fintype.card G.edgeSet = (2 * h - 1) * (h - 1) - 1)
    {r : ℝ} (C : CircularIndex.RealCircularEdgeColoring G r) (hr : r < 2 * h - 1) :
    ∃ C' : ProperColoring G (2 * h - 1), Nonempty (LinearEdgeOrder C') := by
  classical
  have hr' : r < ((2 * h - 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_sub (by omega : 1  ≤  2 * h), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using hr
  let C₀ := floorColoring C hr'
  have hwf : WellFounded C₀.Arc := floorColoring_wellFounded C (by omega) hr'
  obtain ⟨C', hwf', hzero, hother⟩ := exists_normalized_coloring hh C₀ hwf hv he
  have hmzero : (C'.missing 0).card = 3 := by
    rw [C'.missing_card, hv, hzero]
    omega
  have hmiss (i : Fin (2 * h - 1)) (hi : i ≠ 0) : (C'.missing i).card = 1 := by
    rw [C'.missing_card, hv, hother i hi]
    omega
  exact ⟨C', exists_linearEdgeOrder C' (by omega) hwf' hmzero hmiss⟩

end CircularCompleteMinusEdge


/-! Literal edge-position and vertex-run cardinalities for Step 4
of the recorded complete-minus-edge argument. -/

namespace CircularCompleteMinusEdge

open scoped BigOperators

variable {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ} [NeZero n]

def LinearEdgeOrder.verticesAt {C : ProperColoring G n}
    (L : LinearEdgeOrder C) (i : Fin (Fintype.card G.edgeSet)) : Finset V :=
  (L.position.symm i).val.toFinset

@[simp] theorem LinearEdgeOrder.mem_verticesAt {C : ProperColoring G n}
    (L : LinearEdgeOrder C) (i : Fin (Fintype.card G.edgeSet)) (x : V) :
    x∈L.verticesAt i ↔ x∈(L.position.symm i).val :=
  Sym2.mem_toFinset

@[simp] theorem LinearEdgeOrder.card_verticesAt {C : ProperColoring G n}
    (L : LinearEdgeOrder C) (i : Fin (Fintype.card G.edgeSet)) :
    (L.verticesAt i).card=2 :=
  Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet (L.position.symm i).property)

omit [DecidableEq V] in
private theorem sym2_eq_pair_of_distinct_members {x y : V} (hn : x≠y)
    {e : Sym2 V} (hx : x∈e) (hy : y∈e) : e=s(x,y) := by
  obtain ⟨v,hv⟩ := Sym2.mem_iff_exists.mp hx
  rw [hv] at hy ⊢
  rcases Sym2.mem_iff.mp hy with he|he
  · exact (hn he.symm).elim
  · rw [he]

/-- Two distinct vertices are at a common position exactly when
they are adjacent, and that position is unique. This is (M) for
the literal graph, including all pairs involving the deleted edge. -/
theorem LinearEdgeOrder.adj_iff_unique_common_position {C : ProperColoring G n}
    (L : LinearEdgeOrder C) {x y : V} (hn : x≠y) :
    G.Adj x y ↔ ∃! i : Fin (Fintype.card G.edgeSet),x∈L.verticesAt i ∧ y∈L.verticesAt i := by
  constructor
  · intro h
    let e : G.edgeSet := ⟨s(x,y),h⟩
    refine ⟨L.position e,?_,?_⟩
    · simp only [mem_verticesAt,Equiv.symm_apply_apply]
      exact ⟨Sym2.mem_iff.mpr (Or.inl rfl),Sym2.mem_iff.mpr (Or.inr rfl)⟩
    · intro j hj
      have he : L.position.symm j=e := Subtype.ext (sym2_eq_pair_of_distinct_members hn
        ((L.mem_verticesAt j x).mp hj.1) ((L.mem_verticesAt j y).mp hj.2))
      exact (L.position.symm.injective (he.trans (L.position.symm_apply_apply e).symm))
  · rintro ⟨i,⟨hx,hy⟩,_⟩
    have he := sym2_eq_pair_of_distinct_members hn
      ((L.mem_verticesAt i x).mp hx) ((L.mem_verticesAt i y).mp hy)
    have hm := (L.position.symm i).property
    rw [he] at hm
    exact hm

theorem LinearEdgeOrder.consecutive_card_inter {C : ProperColoring G n}
    (L : LinearEdgeOrder C) {i j : Fin (Fintype.card G.edgeSet)}
    (h : j.val=i.val+1) : (L.verticesAt j ∩ L.verticesAt i).card=1 := by
  have hh : (L.position (L.position.symm j)).val=(L.position (L.position.symm i)).val+1 := by
    simpa using h
  obtain ⟨x,hx,hy⟩ := L.consecutive _ _ hh
  have hx' : x∈L.verticesAt j ∩ L.verticesAt i :=
    Finset.mem_inter.mpr ⟨(L.mem_verticesAt j x).mpr hy,(L.mem_verticesAt i x).mpr hx⟩
  have he : L.verticesAt j ∩ L.verticesAt i = {x} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hx',fun y hy' => ?_⟩
    by_contra hne
    have hj := sym2_eq_pair_of_distinct_members hne
      ((L.mem_verticesAt j y).mp (Finset.mem_inter.mp hy').1) hy
    have hi := sym2_eq_pair_of_distinct_members hne
      ((L.mem_verticesAt i y).mp (Finset.mem_inter.mp hy').2) hx
    have e : i=j := L.position.symm.injective (Subtype.ext (hi.trans hj.symm))
    omega
  rw [he,Finset.card_singleton]

private def precedingIndex {N : ℕ} (i : Fin N) : Fin N :=
  ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩

def LinearEdgeOrder.runStartsAt {C : ProperColoring G n}
    (L : LinearEdgeOrder C) (i : Fin (Fintype.card G.edgeSet)) : Finset V :=
  if i.val=0 then L.verticesAt i else L.verticesAt i \ L.verticesAt (precedingIndex i)

theorem LinearEdgeOrder.card_runStartsAt {C : ProperColoring G n}
    (L : LinearEdgeOrder C) (i : Fin (Fintype.card G.edgeSet)) :
    (L.runStartsAt i).card = (if i.val=0 then 2 else 1) := by
  unfold LinearEdgeOrder.runStartsAt
  split_ifs with h
  · exact L.card_verticesAt _
  · have hp : i.val = (precedingIndex i).val+1 := by
      change i.val = i.val-1+1
      omega
    rw [Finset.card_sdiff,Finset.inter_comm,L.consecutive_card_inter hp,L.card_verticesAt]

def LinearEdgeOrder.runCount {C : ProperColoring G n} (L : LinearEdgeOrder C) (x : V) : ℕ :=
  (Finset.univ.filter fun i => x∈L.runStartsAt i).card

/-- Sum of actual vertex run counts is N+1. At the first edge
two runs start; at every other edge exactly one runs starts.
The sum over positions is exactly the same finite double count. -/
theorem LinearEdgeOrder.sum_runCount [Fintype V] {C : ProperColoring G n} (L : LinearEdgeOrder C)
    (hN : 0 < Fintype.card G.edgeSet) :
    (∑ x : V,L.runCount x)=Fintype.card G.edgeSet+1 := by
  let N := Fintype.card G.edgeSet
  let z : Fin N := ⟨0,hN⟩
  have hSwap : (∑ x : V,L.runCount x)=∑ i : Fin N,(L.runStartsAt i).card := by
    simp only [LinearEdgeOrder.runCount,Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp
  rw [hSwap]
  simp only [L.card_runStartsAt]
  have hz (i : Fin N) : (if i.val=0 then (2:ℕ) else 1) = 1+(if i=z then 1 else 0) := by
    by_cases h : i.val=0
    · have hi : i=z := Fin.ext h
      simp [hi,z]
    · have hi : i≠z := fun he => h (congrArg Fin.val he)
      simp [h,hi]
  simp_rw [hz,Finset.sum_add_distrib]
  simp [N]

end CircularCompleteMinusEdge


/-! The actual sorted edge positions at a vertex carry exactly
its incident edges. At each normal vertex one hue is missing. -/

namespace CircularCompleteMinusEdge

variable {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ} [NeZero n]
    {C : ProperColoring G n}

noncomputable def LinearEdgeOrder.incidentPositions (L : LinearEdgeOrder C) (x : V) :
    Finset (Fin (Fintype.card G.edgeSet)) := by
  classical
  exact Finset.univ.filter fun i => x∈(L.position.symm i).val

omit [Fintype V] in
@[simp] theorem LinearEdgeOrder.mem_incidentPositions (L : LinearEdgeOrder C) (x : V)
    (i : Fin (Fintype.card G.edgeSet)) :
    i ∈ L.incidentPositions x ↔ x∈(L.position.symm i).val := by
  classical
  simp [LinearEdgeOrder.incidentPositions]

noncomputable def LinearEdgeOrder.incidentPositionsEquiv (L : LinearEdgeOrder C) (x : V) :
    ↥(L.incidentPositions x) ≃ ↥(G.incidenceSet x) where
  toFun i := ⟨(L.position.symm i.val).val,(L.position.symm i.val).property,
    (L.mem_incidentPositions x i.val).mp i.property⟩
  invFun e := ⟨L.position ⟨e.val,e.property.1⟩,by
    rw [L.mem_incidentPositions, L.position.symm_apply_apply]
    exact e.property.2⟩
  left_inv i := by
    apply Subtype.ext
    exact L.position.apply_symm_apply i.val
  right_inv e := by
    apply Subtype.ext
    change (L.position.symm (L.position ⟨e.val,e.property.1⟩)).val=e.val
    exact congrArg (fun q : G.edgeSet => q.val) (L.position.symm_apply_apply ⟨e.val,e.property.1⟩)

theorem LinearEdgeOrder.card_incidentPositions [DecidableRel G.Adj] (L : LinearEdgeOrder C)
    (x : V) : (L.incidentPositions x).card=G.degree x := by
  classical
  rw [← Fintype.card_coe, Fintype.card_congr (L.incidentPositionsEquiv x),
    G.card_incidenceSet_eq_degree]

noncomputable def LinearEdgeOrder.incidentHues (L : LinearEdgeOrder C) (x : V) :
    Finset (Fin n) :=
  (L.incidentPositions x).image (fun i => C.color (L.position.symm i))

omit [Fintype V] in
theorem LinearEdgeOrder.hue_injOn_incidentPositions (L : LinearEdgeOrder C) (x : V) :
    Set.InjOn (fun i => C.color (L.position.symm i)) (L.incidentPositions x) := by
  intro i hi j hj h
  by_contra hne
  have hn : L.position.symm i≠L.position.symm j := fun e => hne (L.position.symm.injective e)
  exact C.proper _ _ hn ⟨x,(L.mem_incidentPositions x i).mp hi,
    (L.mem_incidentPositions x j).mp hj⟩ h

theorem LinearEdgeOrder.card_incidentHues [DecidableRel G.Adj] (L : LinearEdgeOrder C)
    (x : V) : (L.incidentHues x).card=G.degree x := by
  unfold LinearEdgeOrder.incidentHues
  exact (Finset.card_image_of_injOn (L.hue_injOn_incidentPositions x)).trans
    (L.card_incidentPositions x)

theorem LinearEdgeOrder.exists_unique_missing_hue [DecidableRel G.Adj]
    (L : LinearEdgeOrder C) (x : V) (hx : G.degree x=n-1) :
    ∃! a : Fin n,a∉L.incidentHues x := by
  classical
  let M := Finset.univ \ L.incidentHues x
  have hC : M.card=1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ (L.incidentHues x)),
      Finset.card_univ,Fintype.card_fin,L.card_incidentHues x,hx]
    have hn : 0 < n := NeZero.pos n
    omega
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hC
  have h := Finset.eq_singleton_iff_unique_mem.mp ha
  exact ⟨a,(Finset.mem_sdiff.mp h.1).2,fun b hb => h.2 b
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hb⟩)⟩

omit [Fintype V] in
theorem LinearEdgeOrder.exists_unique_incident_position_of_hue (L : LinearEdgeOrder C)
    (x : V) {a : Fin n} (ha : a∈L.incidentHues x) :
    ∃! i, i∈L.incidentPositions x ∧ C.color (L.position.symm i)=a := by
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp ha
  exact ⟨i,⟨hi,he⟩,fun j hj => L.hue_injOn_incidentPositions x hj.1 hi (hj.2.trans he.symm)⟩

end CircularCompleteMinusEdge


/-! Relate actual run starts to the gaps of a strict enumeration.
The proof applies to each literal incident-position set, not to
arbitrary guessed run counts. -/

namespace CircularCompleteMinusEdge
open scoped BigOperators

variable {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ} [NeZero n]
    {C : ProperColoring G n}

theorem LinearEdgeOrder.mem_runStartsAt_iff (L : LinearEdgeOrder C)
    (x : V) (i : Fin (Fintype.card G.edgeSet)) :
    x∈L.runStartsAt i ↔ x∈L.verticesAt i ∧
      ∀ j : Fin (Fintype.card G.edgeSet), j.val+1=i.val → x∉L.verticesAt j := by
  unfold LinearEdgeOrder.runStartsAt
  split_ifs with hi
  · exact ⟨fun h => ⟨h,fun j e => (show False by omega).elim⟩,And.left⟩
  · rw [Finset.mem_sdiff]
    constructor
    · rintro ⟨h,hno⟩
      refine ⟨h,fun j e => ?_⟩
      have he : j=⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩ := Fin.ext (by change j.val=i.val-1; omega)
      rwa [he]
    · rintro ⟨h,hno⟩
      refine ⟨h,?_⟩
      exact hno ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩ (by change i.val-1+1=i.val; omega)

private theorem le_last_of_enumerated_position {m K : ℕ} {p : Fin (m+1)→Fin K}
    (hp : StrictMono p) (i : Fin m) {j : Fin (m+1)} (h : p j < p i.succ) :
    p j ≤ p i.castSucc := by
  have hj : j < i.succ := hp.lt_iff_lt.mp h
  exact hp.monotone (show j  ≤  i.castSucc from by
    change j.val  ≤  i.val
    change j.val < i.val+1 at hj
    omega)

private theorem first_is_runStart (L : LinearEdgeOrder C) (x : V)
    {m : ℕ} (p : Fin (m+1)→Fin (Fintype.card G.edgeSet)) (hp : StrictMono p)
    (hMem : ∀ i,p i∈L.incidentPositions x)
    (hAll : ∀ j∈L.incidentPositions x,∃ i,p i=j) :
    x∈L.runStartsAt (p 0) := by
  apply (L.mem_runStartsAt_iff x _).mpr
  refine ⟨(L.mem_verticesAt _ _).mpr ((L.mem_incidentPositions _ _).mp (hMem _)),?_⟩
  intro j hj hJ
  obtain ⟨i,he⟩ := hAll j ((L.mem_incidentPositions _ _).mpr ((L.mem_verticesAt _ _).mp hJ))
  have hle := hp.monotone (Fin.zero_le i)
  rw [he] at hle
  change (p 0).val ≤ j.val at hle
  omega

private theorem successor_is_runStart_iff (L : LinearEdgeOrder C) (x : V)
    {m : ℕ} (p : Fin (m+1)→Fin (Fintype.card G.edgeSet)) (hp : StrictMono p)
    (hMem : ∀ i,p i∈L.incidentPositions x)
    (hAll : ∀ j∈L.incidentPositions x,∃ i,p i=j) (i : Fin m) :
    x∈L.runStartsAt (p i.succ) ↔ runStep (fun j => (p j).val) i≠1 := by
  have hlt : (p i.castSucc).val < (p i.succ).val := hp (show i.castSucc < i.succ from Nat.lt_succ_self _)
  have hPrev : x∈L.verticesAt (p i.castSucc) :=
    (L.mem_verticesAt _ _).mpr ((L.mem_incidentPositions _ _).mp (hMem _))
  rw [L.mem_runStartsAt_iff]
  constructor
  · rintro ⟨_,hN⟩ he
    change (p i.succ).val-(p i.castSucc).val=1 at he
    exact hN (p i.castSucc) (by omega) hPrev
  · intro hDiff
    refine ⟨(L.mem_verticesAt _ _).mpr ((L.mem_incidentPositions _ _).mp (hMem _)),?_⟩
    intro j hj hJ
    obtain ⟨k,hk⟩ := hAll j ((L.mem_incidentPositions _ _).mpr ((L.mem_verticesAt _ _).mp hJ))
    have hlt' : p k < p i.succ := by rw [hk]; change j.val < (p i.succ).val; omega
    have hle := le_last_of_enumerated_position hp i hlt'
    rw [hk] at hle
    change j.val ≤ (p i.castSucc).val at hle
    apply hDiff
    change (p i.succ).val-(p i.castSucc).val=1
    omega

/-- The literal run count is one plus the number of gaps whose
quotient by the color period is positive. -/
theorem LinearEdgeOrder.runCount_eq_one_add_jumpCount (L : LinearEdgeOrder C) (x : V)
    {m : ℕ} (hn : 2 ≤ n) (p : Fin (m+1)→Fin (Fintype.card G.edgeSet)) (hp : StrictMono p)
    (hMem : ∀ i,p i∈L.incidentPositions x)
    (hAll : ∀ j∈L.incidentPositions x,∃ i,p i=j)
    (hMod : ∀ i : Fin m,runStep (fun j => (p j).val) i%n=1) :
    L.runCount x=jumpCount n (fun j => (p j).val)+1 := by
  classical
  let S : Finset (Fin (m+1)) := Finset.univ.filter fun j => x∈L.runStartsAt (p j)
  have hS : S.image p=Finset.univ.filter (fun j => x∈L.runStartsAt j) := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    · intro hi
      have h := (Finset.mem_filter.mp hi).2
      have hV := ((L.mem_runStartsAt_iff x i).mp h).1
      obtain ⟨j,rfl⟩ := hAll i ((L.mem_incidentPositions _ _).mpr ((L.mem_verticesAt _ _).mp hV))
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have hEq (i : Fin m) :
      runStep (fun j => (p j).val) i≠1 ↔ 0 < stepQuotient n (fun j => (p j).val) i := by
    have h := Nat.mod_add_div (runStep (fun j => (p j).val) i) n
    rw [hMod i] at h
    change 1+n*stepQuotient n (fun j => (p j).val) i=runStep (fun j => (p j).val) i at h
    rw [← h]
    constructor
    · intro hh
      by_contra! he
      exact hh (by simp [Nat.eq_zero_of_le_zero he])
    · intro hh
      have hpos := Nat.mul_pos (by omega : 0 < n) hh
      omega
  unfold LinearEdgeOrder.runCount
  rw [← hS, Finset.card_image_of_injective _ hp.injective]
  unfold S jumpCount
  rw [Finset.card_filter,Finset.card_filter,Fin.sum_univ_succ]
  simp only [first_is_runStart L x p hp hMem hAll, ite_true]
  have hSummands : (∑ i : Fin m,if x∈L.runStartsAt (p i.succ) then (1:ℕ) else 0) =
      ∑ i : Fin m,if 0 < stepQuotient n (fun j => (p j).val) i then (1:ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [successor_is_runStart_iff L x p hp hMem hAll i,hEq i]
  rw [hSummands, Nat.add_comm]

end CircularCompleteMinusEdge


/-! The first and last occurrences of a vertex in the actual edge
order, and the two-endpoint exclusion used in the table proof. -/

namespace CircularCompleteMinusEdge

variable {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ} [NeZero n]
    {C : ProperColoring G n}

theorem LinearEdgeOrder.atMostTwo_verticesAt (L : LinearEdgeOrder C)
    (i : Fin (Fintype.card G.edgeSet)) {x y z : V} (hne : x≠y)
    (hx : x∈L.verticesAt i) (hy : y∈L.verticesAt i) (hz : z∈L.verticesAt i) :
    z=x ∨ z=y := by
  have he := (Sym2.mem_and_mem_iff hne).mp
    ⟨(L.mem_verticesAt _ _).mp hx,(L.mem_verticesAt _ _).mp hy⟩
  have hh := (L.mem_verticesAt _ _).mp hz
  rw [he] at hh
  exact Sym2.mem_iff.mp hh

theorem LinearEdgeOrder.first_occurrence_starts_run (L : LinearEdgeOrder C)
    (x : V) {m : ℕ} (p : Fin (m+1)→Fin (Fintype.card G.edgeSet)) (hp : StrictMono p)
    (hHere : x∈L.verticesAt (p 0)) (hAll : ∀ i,x∈L.verticesAt i → ∃ k,p k=i) :
    x∈L.runStartsAt (p 0) := by
  apply (L.mem_runStartsAt_iff x _).mpr
  refine ⟨hHere,fun j h hJ => ?_⟩
  obtain ⟨k,hk⟩ := hAll j hJ
  have hLe := hp.monotone (Fin.zero_le k)
  rw [hk] at hLe
  change (p 0).val ≤ j.val at hLe
  omega

theorem LinearEdgeOrder.no_occurrence_after_last (L : LinearEdgeOrder C)
    (x : V) {m : ℕ} (p : Fin (m+1)→Fin (Fintype.card G.edgeSet)) (hp : StrictMono p)
    (hAll : ∀ i,x∈L.verticesAt i → ∃ k,p k=i) {j : Fin (Fintype.card G.edgeSet)}
    (hj : (p (Fin.last m)).val < j.val) : x∉L.verticesAt j := by
  intro h
  obtain ⟨k,hk⟩ := hAll j h
  have hLe : p k ≤ p (Fin.last m) := hp.monotone (Fin.le_last k)
  rw [hk] at hLe
  exact Nat.not_le_of_lt hj hLe

theorem LinearEdgeOrder.unique_run_start_away_from_zero (L : LinearEdgeOrder C)
    (i : Fin (Fintype.card G.edgeSet)) (hi : i.val≠0)
    {x y : V} (hx : x∈L.runStartsAt i) (hy : y∈L.runStartsAt i) : x=y := by
  have h : (L.runStartsAt i).card ≤ 1 := by simp [L.card_runStartsAt,hi]
  exact Finset.card_le_one.mp h x hx y hy

end CircularCompleteMinusEdge


/-! At a special position, the special vertex cannot share a run
boundary with a different non-endpoint normal vertex. -/

namespace CircularCompleteMinusEdge

variable {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ} [NeZero n]
    {C : ProperColoring G n}

theorem LinearEdgeOrder.vertex_starts_every_occurrence_of_no_consecutive
    (L : LinearEdgeOrder C) (s : V)
    (h : ∀ a b : Fin (Fintype.card G.edgeSet),b.val=a.val+1 →
      s∈L.verticesAt a → s∉L.verticesAt b)
    (i : Fin (Fintype.card G.edgeSet)) (hi : s∈L.verticesAt i) : s∈L.runStartsAt i := by
  refine (L.mem_runStartsAt_iff s i).mpr ⟨hi,fun a e ha => ?_⟩
  exact h a i e.symm ha hi

theorem LinearEdgeOrder.nonendpoint_first_pos_not_special (L : LinearEdgeOrder C)
    (i : Fin (Fintype.card G.edgeSet)) {z b s : V}
    (hzb : z≠b) (hzs : z≠s) (hbs : b≠s)
    (hz : z∈L.runStartsAt i) (hb : i.val=0 → b∈L.verticesAt i)
    (hs : ∀ a b : Fin (Fintype.card G.edgeSet),b.val=a.val+1 →
      s∈L.verticesAt a → s∉L.verticesAt b) : s∉L.verticesAt i := by
  intro hi
  by_cases h₀ : i.val=0
  · have hHere := ((L.mem_runStartsAt_iff z i).mp hz).1
    exact (L.atMostTwo_verticesAt i hbs (hb h₀) hi hHere).elim hzb hzs
  · exact hzs (L.unique_run_start_away_from_zero i h₀ hz
      (L.vertex_starts_every_occurrence_of_no_consecutive s hs i hi))

theorem LinearEdgeOrder.first_positions_of_nonendpoint_distinct (L : LinearEdgeOrder C)
    (i : Fin (Fintype.card G.edgeSet)) {x y b : V}
    (hx : x∈L.runStartsAt i) (hy : y∈L.runStartsAt i)
    (hxb : x≠b) (hyb : y≠b) (hb : i.val=0 → b∈L.verticesAt i) : x=y := by
  by_cases hi : i.val=0
  · have hX := ((L.mem_runStartsAt_iff x i).mp hx).1
    have hY := ((L.mem_runStartsAt_iff y i).mp hy).1
    exact ((L.atMostTwo_verticesAt i hxb hX (hb hi) hY).resolve_right hyb).symm
  · exact L.unique_run_start_away_from_zero i hi hx hy

theorem LinearEdgeOrder.one_of_two_vertices_persists (L : LinearEdgeOrder C)
    {i j : Fin (Fintype.card G.edgeSet)} (hij : j.val=i.val+1)
    {x y : V} (hne : x≠y) (hx : x∈L.verticesAt i) (hy : y∈L.verticesAt i) :
    x∈L.verticesAt j ∨ y∈L.verticesAt j := by
  have hc := L.consecutive_card_inter hij
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < (L.verticesAt j∩L.verticesAt i).card)
  obtain ⟨hzj,hzi⟩ := Finset.mem_inter.mp hz
  rcases L.atMostTwo_verticesAt i hne hx hy hzi with e|e
  · exact Or.inl (e ▸ hzj)
  · exact Or.inr (e ▸ hzj)

theorem LinearEdgeOrder.nonendpoint_last_pos_not_special (L : LinearEdgeOrder C)
    (i : Fin (Fintype.card G.edgeSet)) {z b s : V}
    (hzb : z≠b) (hzs : z≠s) (hbs : b≠s)
    (hz : z∈L.verticesAt i)
    (hb : i.val+1=Fintype.card G.edgeSet → b∈L.verticesAt i)
    (hzLast : ∀ j : Fin (Fintype.card G.edgeSet),i.val < j.val → z∉L.verticesAt j)
    (hs : ∀ a b : Fin (Fintype.card G.edgeSet),b.val=a.val+1 →
      s∈L.verticesAt a → s∉L.verticesAt b) : s∉L.verticesAt i := by
  intro hi
  by_cases hLast : i.val+1=Fintype.card G.edgeSet
  · exact (L.atMostTwo_verticesAt i hbs (hb hLast) hi hz).elim hzb hzs
  · let j : Fin (Fintype.card G.edgeSet) := ⟨i.val+1,by
      have iLt := i.isLt
      omega⟩
    rcases L.one_of_two_vertices_persists (j:=j) rfl hzs hz hi with h|h
    · exact hzLast j (Nat.lt_succ_self _) h
    · exact hs i j rfl hi h

end CircularCompleteMinusEdge


/-! The count of long steps in the full prefix is the run gap count. -/

namespace CircularCompleteMinusEdge
open scoped BigOperators

theorem edgeStepPrefix_last_eq_jumpCount {n m : ℕ} (p : Fin (m+1) → ℕ)
    (hp : StrictMono p) (hn : 1 < n) (hmod : ∀ i, runStep p i % n = 1)
    (hsat : jumpCount n p = ∑ i, stepQuotient n p i) :
    edgeStepPrefix p true (Fin.last m) = jumpCount n p := by
  have hgap := saturation_steps_one_or_next_period p hmod hsat
  have hc := exact_two_gap_prefix_position p hp hgap (show 2  ≤  1+n by omega) (Fin.last m)
  have hs := position_span_eq_quotient_sum p hp hmod
  rw [← hsat] at hs
  have hcount := hc.1
  change edgeStepPrefix p false (Fin.last m) + edgeStepPrefix p true (Fin.last m) = m at hcount
  rw [Nat.add_mul, one_mul] at hc
  have hmul : n * edgeStepPrefix p true (Fin.last m) = n * jumpCount n p := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

end CircularCompleteMinusEdge


/-! Consecutive pairs in a strict enumeration are the actual
consecutive occurrences, and a normal vertex persists at special sites. -/

namespace CircularCompleteMinusEdge
open scoped BigOperators

theorem two_gap_mod_and_saturation {m n : ℕ} (p : Fin (m+1) → ℕ) (hn : 1 < n)
    (hG : ∀ i, runStep p i = 1 ∨ runStep p i = 1+n) :
    (∀ i, runStep p i % n = 1) ∧
      jumpCount n p = ∑ i, stepQuotient n p i := by
  have he : ∀ i, (runStep p i % n = 1) ∧ (stepQuotient n p i = 0 ∨ stepQuotient n p i = 1) := by
    intro i
    rcases hG i with h|h
    · simp [h, stepQuotient, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
    · simp [h, stepQuotient, Nat.add_mod_right, Nat.mod_eq_of_lt hn, Nat.add_div_right, Nat.div_eq_of_lt hn,
        show 0 < n by omega]
  refine ⟨fun i => (he i).1, ?_⟩
  rw [jumpCount,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases (he i).2 with e|e <;> simp [e]

theorem StrictMono.fin_adjacent_indices_of_nat_image {m : ℕ} {p : Fin (m+1) → ℕ}
    (hp : StrictMono p) {i j : Fin (m+1)} (e : p j = p i+1) :
    ∃ k : Fin m, k.castSucc = i ∧ k.succ = j := by
  have hij : i < j := hp.lt_iff_lt.mp (by omega)
  have hm : i.val < m := by
    have hj := j.isLt
    change i.val < j.val at hij
    omega
  let k : Fin m := ⟨i.val,hm⟩
  have hki : k.castSucc = i := Fin.ext rfl
  have hkj : k.succ  ≤  j := by
    change i.val+1  ≤  j.val
    exact hij
  have hlt : p i < p k.succ := by
    rw [← hki]; exact hp (show k.castSucc < k.succ from Nat.lt_succ_self _)
  have hle := hp.monotone hkj
  exact ⟨k,hki,hp.injective (by omega)⟩

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {n : ℕ} [NeZero n] {C : ProperColoring G n}

theorem LinearEdgeOrder.special_forces_normal_unit_step (L : LinearEdgeOrder C)
    {x s : V} (hxs : x ≠ s)
    (hs : ∀ a b : Fin (Fintype.card G.edgeSet), b.val=a.val+1 →
      s∈L.verticesAt a → s∉L.verticesAt b)
    {m : ℕ} (p : Fin (m+1) → Fin (Fintype.card G.edgeSet)) (hp : StrictMono p)
    (hAll : ∀ j∈L.incidentPositions x, ∃ i, p i=j)
    (i : Fin m)
    (hx : x∈L.verticesAt (p i.castSucc)) (hS : s∈L.verticesAt (p i.castSucc)) :
    runStep (fun j => (p j).val) i = 1 := by
  have hlt : (p i.castSucc).val < (p i.succ).val := hp
    (show i.castSucc < i.succ from Nat.lt_succ_self _)
  let j : Fin (Fintype.card G.edgeSet) := ⟨(p i.castSucc).val+1,
    (Nat.succ_le_of_lt hlt).trans_lt (p i.succ).isLt⟩
  have hxj := (L.one_of_two_vertices_persists (j:=j) rfl hxs hx hS).resolve_right
    (hs _ j rfl hS)
  obtain ⟨k,hk⟩ := hAll j ((L.mem_incidentPositions _ _).mpr ((L.mem_verticesAt _ _).mp hxj))
  let f : Fin (m+1) → ℕ := fun a => (p a).val
  have hf : StrictMono f := fun _ _ e => hp e
  have e : f k = f i.castSucc+1 := congrArg Fin.val hk
  obtain ⟨l,hl,hl'⟩ := StrictMono.fin_adjacent_indices_of_nat_image hf e
  have hli : l=i := Fin.ext (congrArg (fun a : Fin (m+1) => a.val) hl)
  rw [hli] at hl'
  change (p i.succ).val-(p i.castSucc).val=1
  have h := congrArg f hl'
  change (p i.succ).val = (p k).val at h
  change (p k).val = (p i.castSucc).val+1 at e
  omega

end CircularCompleteMinusEdge


/-! At each special column the closed normal-vertex row interval
has identical lower and upper endpoints. -/

namespace CircularCompleteMinusEdge

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {n : ℕ} [NeZero n] {C : ProperColoring G n}

theorem LinearEdgeOrder.special_row_interval_singleton (L : LinearEdgeOrder C)
    {x u v : V} (hxu : x≠u) (hxv : x≠v)
    (hu : ∀ a b : Fin (Fintype.card G.edgeSet), b.val=a.val+1 →
      u∈L.verticesAt a → u∉L.verticesAt b)
    (hv : ∀ a b : Fin (Fintype.card G.edgeSet), b.val=a.val+1 →
      v∈L.verticesAt a → v∉L.verticesAt b)
    {m P : ℕ} (p : Fin (m+1) → Fin (Fintype.card G.edgeSet)) (hp : StrictMono p) (hP : 2 ≤ P)
    (hIn : ∀ a,p a∈L.incidentPositions x)
    (hAll : ∀ a∈L.incidentPositions x,∃ i,p i=a)
    (hG : ∀ j,runStep (fun a => (p a).val) j=1 ∨ runStep (fun a => (p a).val) j=P)
    (S : ℕ → Prop)
    (hS : ∀ a : Fin (Fintype.card G.edgeSet), S (a.val%P) ↔
      u∈L.verticesAt a ∨ v∈L.verticesAt a)
    {g lo hi : ℕ} (hOrd : lo ≤ hi)
    (hInterval : ∀ k, (∃ i,edgeStepPrefix (fun a => (p a).val) false i=g ∧
        edgeStepPrefix (fun a => (p a).val) true i=k) ↔ lo ≤ k ∧ k ≤ hi)
    (hSpecial : S (((p 0).val+g)%P)) :
    lo=hi := by
  let f : Fin (m+1) → ℕ := fun a => (p a).val
  have hf : StrictMono f := fun _ _ e => hp e
  by_contra hn
  have hLo : lo+1  ≤  hi := by omega
  obtain ⟨a,haG,haK⟩ := (hInterval lo).mpr ⟨le_rfl,hOrd⟩
  obtain ⟨b,hbG,hbK⟩ := (hInterval (lo+1)).mpr ⟨Nat.le_succ _,hLo⟩
  change edgeStepPrefix f false a=g at haG
  change edgeStepPrefix f true a=lo at haK
  change edgeStepPrefix f false b=g at hbG
  change edgeStepPrefix f true b=lo+1 at hbK
  obtain ⟨ea₁,ea₂⟩ := exact_two_gap_prefix_position f hf hG hP a
  obtain ⟨eb₁,eb₂⟩ := exact_two_gap_prefix_position f hf hG hP b
  rw [haG,haK] at ea₁ ea₂
  rw [hbG,hbK] at eb₁ eb₂
  have ham : a.val < m := by have hb := b.isLt; omega
  let j : Fin m := ⟨a.val,ham⟩
  have ej₀ : j.castSucc=a := Fin.ext rfl
  have ej₁ : j.succ=b := Fin.ext (by change a.val+1=b.val; omega)
  have hpMod : f a % P=(f 0+g)%P := by
    rw [ea₂]
    simp
  have hSpec : u∈L.verticesAt (p a) ∨ v∈L.verticesAt (p a) :=
    (hS (p a)).mp (by change S (f a%P); rwa [hpMod])
  have hx : x∈L.verticesAt (p j.castSucc) :=
    (L.mem_verticesAt _ _).mpr ((L.mem_incidentPositions _ _).mp (hIn _))
  have hstep : runStep f j = 1 := by
    rw [← ej₀] at hSpec
    exact hSpec.elim
      (L.special_forces_normal_unit_step hxu hu p hp hAll j hx)
      (L.special_forces_normal_unit_step hxv hv p hp hAll j hx)
  unfold runStep at hstep
  rw [ej₀,ej₁,ea₂,eb₂,Nat.mul_succ] at hstep
  omega

end CircularCompleteMinusEdge


/-! Step 4(1): a genuine normal vertex's edge positions, in
chronological order, advance by residues 1 modulo the color count. -/

namespace CircularCompleteMinusEdge

open scoped Fin.NatCast

private def offsetHue {n m : ℕ} (hn : n=m+2) (i : Fin (m+1)) : Fin n :=
  ⟨i.val+1,by have := i.isLt; omega⟩

private theorem offsetHue_ne_zero {n m : ℕ} [NeZero n] (hn : n=m+2) (i : Fin (m+1)) :
    offsetHue hn i≠0 := by
  intro h
  have h₀ := congrArg Fin.val h
  change i.val+1=0 at h₀
  omega

private theorem offsetHue_surj_nonzero {n m : ℕ} [NeZero n] (hn : n=m+2)
    (b : Fin n) (hb : b≠0) :
    ∃ i : Fin (m+1),offsetHue hn i=b := by
  have hB : 0 < b.val := by
    by_contra! h
    have he : b.val=0 := by omega
    exact hb (Fin.ext he)
  refine ⟨⟨b.val-1,by have := b.isLt; omega⟩,?_⟩
  apply Fin.ext
  change b.val-1+1=b.val
  omega

private theorem offsetHue_succ {n m : ℕ} [NeZero n] (hn : n=m+2) (i : Fin m) :
    offsetHue hn i.succ=offsetHue hn i.castSucc+1 := by
  apply Fin.ext
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)]
  change i.val+1+1=(i.val+1+1)%n
  rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]

private theorem positive_gap_mod_of_successor_hue {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {x y : ℕ} (hxy : x < y)
    (h : ((y+1:ℕ):Fin n)=((x+1:ℕ):Fin n)+1) : (y-x)%n=1 := by
  have h' : ((y:ℕ):Fin n)+1=(((x+1:ℕ):Fin n))+1 := by simpa only [Nat.cast_add,Nat.cast_one] using h
  have e := add_right_cancel h'
  have hcast : ((y-x:ℕ):Fin n)+((x:ℕ):Fin n)=1+((x:ℕ):Fin n) := by
    rw [← Nat.cast_add,Nat.sub_add_cancel hxy.le,e,Nat.cast_add,Nat.cast_one,add_comm]
  have hg : ((y-x:ℕ):Fin n)=1 := add_right_cancel hcast
  have hv := congrArg Fin.val hg
  simpa only [Fin.val_natCast, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)] using hv

variable {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ} [NeZero n]
    {C : ProperColoring G n}

/-- Enumerate every incident edge at an actual degree-(n−1)
vertex in increasing position, with each successive gap equal
to 1 modulo n. The missing hue sets the initial cyclic offset. -/
theorem LinearEdgeOrder.normal_positions_gap_mod [DecidableRel G.Adj]
    (L : LinearEdgeOrder C) (x : V) {m : ℕ} (hn : n=m+2)
    (hx : G.degree x=n-1) :
    ∃ p : Fin (m+1)→Fin (Fintype.card G.edgeSet),
      StrictMono p ∧
      (∀ i,p i∈L.incidentPositions x) ∧
      (∀ i∈L.incidentPositions x,∃ j,p j=i) ∧
      ∀ i : Fin m,runStep (fun j => (p j).val) i % n=1 := by
  classical
  obtain ⟨a,ha,hu⟩ := L.exists_unique_missing_hue x hx
  let H (i : Fin (m+1)) := a+offsetHue hn i
  have hH (i : Fin (m+1)) : H i∈L.incidentHues x := by
    by_contra h
    have hh := hu (H i) h
    have ee : offsetHue hn i=0 := add_left_cancel (by simpa [H] using hh : a+offsetHue hn i=a+0)
    exact offsetHue_ne_zero hn i ee
  have hExit (i : Fin (m+1)) := (L.exists_unique_incident_position_of_hue x (hH i)).exists
  choose p hP using hExit
  have hHue (i : Fin m) : C.color (L.position.symm (p i.succ)) =
      C.color (L.position.symm (p i.castSucc))+1 := by
    rw [(hP i.succ).2,(hP i.castSucc).2]
    unfold H
    rw [offsetHue_succ hn,add_assoc]
  have hn2 : 2 ≤ n := by omega
  have hs (i : Fin m) : p i.castSucc < p i.succ := by
    let e := L.position.symm (p i.castSucc)
    let f := L.position.symm (p i.succ)
    have hne : e≠f := by
      intro h
      have hC : C.color e=C.color e+1 := by simpa only [e,f,← h] using hHue i
      have hc : (0:Fin n)=1 := add_left_cancel (by simpa only [add_zero] using hC)
      have hv := congrArg Fin.val hc
      simp only [Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
      omega
    have hi : Incident e f :=
      ⟨x,(L.mem_incidentPositions _ _).mp (hP i.castSucc).1,
        (L.mem_incidentPositions _ _).mp (hP i.succ).1⟩
    have ht := L.arc_increases e f ((C.arc_iff_add hn2 e f).mpr ⟨hne,hi,hHue i⟩)
    change (p i.castSucc).val < (p i.succ).val
    simpa only [e,f,Equiv.apply_symm_apply] using ht
  refine ⟨p,Fin.strictMono_iff_lt_succ.mpr hs,fun j => (hP j).1,?_,?_⟩
  · intro i hi
    let b := C.color (L.position.symm i)
    have hb : b∈L.incidentHues x := Finset.mem_image.mpr ⟨i,hi,rfl⟩
    have hne : b-a≠0 := fun h => ha ((sub_eq_zero.mp h) ▸ hb)
    obtain ⟨j,hj⟩ := offsetHue_surj_nonzero hn (b-a) hne
    have he : H j=b := by rw [show H j=a+offsetHue hn j from rfl,hj,add_comm,sub_add_cancel]
    exact ⟨j,L.hue_injOn_incidentPositions _ (hP j).1 hi ((hP j).2.trans he)⟩
  · intro j
    apply positive_gap_mod_of_successor_hue hn2 (hs j)
    have hh := hHue j
    rw [L.color_position,L.color_position,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
    exact hh

end CircularCompleteMinusEdge


/-! Finite saturation of the run-capacity bounds from Step 4.
The normal and special counts remain explicit hypotheses here. -/

namespace CircularCompleteMinusEdge
open scoped BigOperators

/-- Every run bound in the double-counting argument is saturated.
A unique normal vertex has zero slack, the others have one period
of slack, and both special vertices achieve their upper bounds. -/
theorem saturate_all_run_capacities {I : Type*} [Fintype I]
    (q k : I→ℕ) (R S u v : ℕ) (hR : 0 < R)
    (hLocal : ∀ i,k i ≤ R+1-q i)
    (hZero : (Finset.univ.filter fun i => q i=0).card ≤ 1)
    (hU : u ≤ S) (hV : v ≤ S)
    (hTotal : (∑ i,k i)+u+v=Fintype.card I*R+2*S+1) :
    (∃! b,q b=0) ∧ u=S ∧ v=S ∧
      ∀ i,(q i=0 ∧ k i=R+1) ∨ (q i=1 ∧ k i=R) := by
  classical
  let e (i : I) : ℕ := if q i=0 then 1 else 0
  let cap (i : I) : ℕ := R+e i
  have hE : (∑ i,e i) = (Finset.univ.filter fun i => q i=0).card := by
    rw [Finset.card_filter]
  have hCap : (∑ i,cap i)=Fintype.card I*R+∑ i,e i := by
    simp [cap,Finset.sum_add_distrib]
  have hLoc (i : I) : k i ≤ cap i := by
    unfold cap e
    have hh := hLocal i
    split_ifs <;> omega
  have hSum : (∑ i,k i) ≤ ∑ i,cap i :=
    Finset.sum_le_sum (fun i _ => hLoc i)
  have hOne : (Finset.univ.filter fun i => q i=0).card=1 := by
    omega
  have hSumEq : (∑ i,k i) = ∑ i,cap i := by omega
  have hEq (i : I) : k i=cap i := by
    by_contra hN
    have hLt : k i < cap i := lt_of_le_of_ne (hLoc i) hN
    have hS := Finset.sum_lt_sum (fun i _ => hLoc i) ⟨i,Finset.mem_univ _,hLt⟩
    exact (Nat.ne_of_lt hS) hSumEq
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hOne
  have hSingle := Finset.eq_singleton_iff_unique_mem.mp hb
  refine ⟨⟨b,by simpa using hSingle.1,fun i hi => hSingle.2 i (by simpa using hi)⟩,by omega,by omega,?_⟩
  intro i
  have h := hEq i
  have hL := hLocal i
  unfold cap e at h
  by_cases he : q i=0
  · exact Or.inl ⟨he,by simpa [he] using h⟩
  · simp [he] at h
    exact Or.inr ⟨by omega,h⟩

end CircularCompleteMinusEdge


/-! Bounds and equality cases for the two special vertices,
and the uniqueness needed for the normal vertex of zero slack. -/

namespace CircularCompleteMinusEdge

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ} [NeZero n]
    {C : ProperColoring G n}

omit [Fintype V] in
theorem LinearEdgeOrder.runStarts_subset_incidentPositions (L : LinearEdgeOrder C) (x : V) :
    Finset.univ.filter (fun i => x∈L.runStartsAt i) ⊆ L.incidentPositions x := by
  intro i hi
  have hs := (Finset.mem_filter.mp hi).2
  have h := ((L.mem_runStartsAt_iff x i).mp hs).1
  exact (L.mem_incidentPositions _ _).mpr ((L.mem_verticesAt _ _).mp h)

theorem LinearEdgeOrder.runCount_le_degree [DecidableRel G.Adj] (L : LinearEdgeOrder C) (x : V) :
    L.runCount x ≤ G.degree x := by
  rw [← L.card_incidentPositions x]
  exact Finset.card_le_card (L.runStarts_subset_incidentPositions x)

theorem LinearEdgeOrder.all_incidentPositions_start_runs_of_runCount_eq_degree
    [DecidableRel G.Adj] (L : LinearEdgeOrder C) (x : V) (h : L.runCount x=G.degree x) :
    ∀ i∈L.incidentPositions x,x∈L.runStartsAt i := by
  intro i hi
  have he : Finset.univ.filter (fun j => x∈L.runStartsAt j) = L.incidentPositions x := by
    apply Finset.eq_of_subset_of_card_le (L.runStarts_subset_incidentPositions x)
    rw [L.card_incidentPositions]
    exact h.ge
  have hm : i ∈ Finset.univ.filter (fun j => x∈L.runStartsAt j) := he.symm ▸ hi
  exact (Finset.mem_filter.mp hm).2

/-- Saturation of the special vertex's upper bound forbids
consecutive appearances, exactly as in the recorded proof. -/
theorem LinearEdgeOrder.no_consecutive_occurrence_of_runCount_eq_degree
    [DecidableRel G.Adj] (L : LinearEdgeOrder C) (x : V) (h : L.runCount x=G.degree x)
    {i j : Fin (Fintype.card G.edgeSet)} (hij : j.val=i.val+1) (hi : x∈L.verticesAt i) :
    x∉L.verticesAt j := by
  intro hj
  have ht := L.all_incidentPositions_start_runs_of_runCount_eq_degree x h j
    ((L.mem_incidentPositions _ _).mpr ((L.mem_verticesAt _ _).mp hj))
  exact ((L.mem_runStartsAt_iff x j).mp ht).2 i hij.symm hi

omit [Fintype V] in
theorem LinearEdgeOrder.commonVertex_unique_of_distinct_positions (L : LinearEdgeOrder C)
    {i j : Fin (Fintype.card G.edgeSet)} (hij : i≠j)
    {x y : V} (hxi : x∈L.verticesAt i) (hxj : x∈L.verticesAt j)
    (hyi : y∈L.verticesAt i) (hyj : y∈L.verticesAt j) : x=y := by
  by_contra he
  have hi := (Sym2.mem_and_mem_iff he).mp
    ⟨(L.mem_verticesAt _ _).mp hxi,(L.mem_verticesAt _ _).mp hyi⟩
  have hj := (Sym2.mem_and_mem_iff he).mp
    ⟨(L.mem_verticesAt _ _).mp hxj,(L.mem_verticesAt _ _).mp hyj⟩
  exact hij (L.position.symm.injective (Subtype.ext (hi.trans hj.symm)))

end CircularCompleteMinusEdge


/-! Step 4 of the recorded proof, applied to the actual all-edge
order of a deleted-edge complete graph. The table argument is
not included in this module. -/

namespace CircularCompleteMinusEdge
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} [Fintype (graph u v).edgeSet] {h : ℕ} [NeZero (2*h-1)]
    {C : ProperColoring (graph u v) (2*h-1)}

private theorem close_run_budget (h : ℕ) (hh : 4 ≤ h) :
    (2*h-1)*(h-1)=(2*h-1-2)*(h-2)+2*(2*h-1-2)+1 := by
  have h₁ : 2*h-1=2*(h-2)+3 := by omega
  have h₂ : 2*h-1-2=2*(h-2)+1 := by omega
  have h₃ : h-1=(h-2)+1 := by omega
  rw [h₂,h₁,h₃]
  ring

/-- The actual run rigidity conclusion of Step 4. The unique
normal endpoint vertex is given explicitly, as are all normal
run counts and lengths of nonconsecutive steps. The two special
vertices cannot appear at consecutive positions. -/
theorem actual_deleted_edge_run_rigidity (L : LinearEdgeOrder C) (huv : u≠v)
    (hh : 4 ≤ h) (hV : Fintype.card V=2*h-1) :
    ∃ b : V, b≠u ∧ b≠v ∧
      L.runCount b=h-1 ∧
      L.runCount u=2*h-1-2 ∧ L.runCount v=2*h-1-2 ∧
      (∀ i j : Fin (Fintype.card (graph u v).edgeSet), j.val=i.val+1 →
        u∈L.verticesAt i → u∉L.verticesAt j) ∧
      (∀ i j : Fin (Fintype.card (graph u v).edgeSet), j.val=i.val+1 →
        v∈L.verticesAt i → v∉L.verticesAt j) ∧
      ∀ x : V, x≠u → x≠v →
        ∃ p : Fin ((2*h-1-2)+1)→Fin (Fintype.card (graph u v).edgeSet),
          StrictMono p ∧ (∀ i,p i∈L.incidentPositions x) ∧
          (∀ j∈L.incidentPositions x,∃ i,p i=j) ∧
          (∀ i,runStep (fun j => (p j).val) i=1 ∨ runStep (fun j => (p j).val) i=2*h) ∧
          (x=b → (p 0).val=0 ∧ (p (Fin.last (2*h-1-2))).val+1=Fintype.card (graph u v).edgeSet) ∧
          (x≠b → L.runCount x=h-2 ∧ (p 0).val ≤ 2*h-1 ∧
            (p (Fin.last (2*h-1-2))).val=(p 0).val+Fintype.card (graph u v).edgeSet-2*h) := by
  classical
  let n := 2*h-1
  let m := n-2
  let N := Fintype.card (graph u v).edgeSet
  let R := h-2
  have hn : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hm : n=m+2 := by omega
  have hR : 0 < R := by omega
  have he : N=n*(h-1)-1 := by
    have he := graph_edge_card_parameter u v huv h (by omega) hV
    rw [Nat.card_eq_fintype_card] at he
    exact he
  have hnMul : 21 ≤ n*(h-1) :=
    Nat.mul_le_mul (show 7 ≤ n by omega) (show 3 ≤ h-1 by omega)
  have hN : 1 < N := by omega
  have hSize : N-1=m+n*R := by
    have hH : h-1=R+1 := by omega
    rw [hH,Nat.mul_add,mul_one] at he
    omega
  let I : Finset V := (Finset.univ.erase u).erase v
  have hI (x : ↥I) : x.val≠u ∧ x.val≠v := by
    have hx := x.property
    simp only [I,Finset.mem_erase,Finset.mem_univ,and_true] at hx
    exact hx.symm
  have hMemV : v∈(Finset.univ : Finset V).erase u := by simp [huv.symm]
  have hCardI : Fintype.card ↥I=m := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem hMemV,
      Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ,hV]
    omega
  have hP (x : ↥I) := L.normal_positions_gap_mod x.val hm (by
    rw [graph_normal_degree (hI x).1 (hI x).2,hV])
  choose p hMono hIn hAll hMod using hP
  let t (x : ↥I) (j : Fin (m+1)) := (p x j).val
  have ht (x : ↥I) : StrictMono (t x) := (fun _ _ hij => hMono x hij)
  have hLast (x : ↥I) : t x (Fin.last m) ≤ N-1 := by
    have := (p x (Fin.last m)).isLt
    change t x (Fin.last m) < N at this
    omega
  have hQ (x : ↥I) := run_slack_and_capacity hn (t x) (ht x) (hLast x) (hMod x) hSize
  choose q hSlack hCapacity using hQ
  have hK (x : ↥I) := L.runCount_eq_one_add_jumpCount x.val hn2 (p x)
    (hMono x) (hIn x) (hAll x) (hMod x)
  let lo : Fin N := ⟨0,by omega⟩
  let hi : Fin N := ⟨N-1,by omega⟩
  have hEnd (x : ↥I) (hx : q x=0) :
      t x 0=0 ∧ t x (Fin.last m)=N-1 := by
    have hs := hSlack x
    have hl := hLast x
    rw [hx,mul_zero] at hs
    omega
  have hGapZero (x y : ↥I) (hx : q x=0) (hy : q y=0) : x=y := by
    have hx' := hEnd x hx
    have hy' := hEnd y hy
    have hAt (z : ↥I) (j : Fin (m+1)) : z.val∈L.verticesAt (p z j) :=
      (L.mem_verticesAt _ _).mpr ((L.mem_incidentPositions _ _).mp (hIn z j))
    have hN' : lo≠hi := by
      intro hz
      have he' := congrArg Fin.val hz
      change 0=N-1 at he'
      omega
    have ex₀ : p x 0=lo := Fin.ext hx'.1
    have ex₁ : p x (Fin.last m)=hi := Fin.ext hx'.2
    have ey₀ : p y 0=lo := Fin.ext hy'.1
    have ey₁ : p y (Fin.last m)=hi := Fin.ext hy'.2
    apply Subtype.ext
    exact L.commonVertex_unique_of_distinct_positions hN'
      (ex₀ ▸ hAt x 0) (ex₁ ▸ hAt x (Fin.last m))
      (ey₀ ▸ hAt y 0) (ey₁ ▸ hAt y (Fin.last m))
  have hZero : (Finset.univ.filter fun x : ↥I => q x=0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact hGapZero x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hDu : (graph u v).degree u=m := by rw [graph_special_degree huv,hV]
  have hDv : (graph u v).degree v=m := by
    rw [graph_special_degree_right huv, hV]
  have hU := (L.runCount_le_degree u).trans (le_of_eq hDu)
  have hW := (L.runCount_le_degree v).trans (le_of_eq hDv)
  have hSum : (∑ x : ↥I,L.runCount x.val)+L.runCount u+L.runCount v=N+1 := by
    have hs := L.sum_runCount (by omega : 0 < N)
    have h₁ := Finset.sum_erase_add _ L.runCount hMemV
    have h₂ := Finset.sum_erase_add _ L.runCount (Finset.mem_univ u)
    have h₃ : (∑ x : ↥I,L.runCount x.val)=∑ x∈I,L.runCount x := Finset.sum_attach I _
    rw [h₃,Nat.add_right_comm]
    have h₄ : (∑ x∈I,L.runCount x)+L.runCount v =
        ∑ x∈(Finset.univ : Finset V).erase u,L.runCount x := h₁
    rw [h₄,h₂]
    exact hs
  have hTotal : (∑ x : ↥I,L.runCount x.val)+L.runCount u+L.runCount v=
      Fintype.card ↥I*R+2*m+1 := by
    rw [hSum,hCardI]
    have he' : N+1=n*(h-1) := by omega
    rw [he']
    exact close_run_budget h hh
  obtain ⟨⟨b,hb,hUnique⟩,hu,hv,hExact⟩ :=
    saturate_all_run_capacities q (fun x : ↥I => L.runCount x.val) R m
      (L.runCount u) (L.runCount v) hR (fun x => (hK x).trans_le (hCapacity x))
      hZero hU hW hTotal
  have hbK : L.runCount b.val=h-1 := by
    rcases hExact b with hh'|hh' <;> omega
  refine ⟨b.val,(hI b).1,(hI b).2,hbK,hu,hv,?_,?_,?_⟩
  · exact fun i j hij => L.no_consecutive_occurrence_of_runCount_eq_degree u (hu.trans hDu.symm) hij
  · exact fun i j hij => L.no_consecutive_occurrence_of_runCount_eq_degree v (hv.trans hDv.symm) hij
  · intro x hxu hxv
    let z : ↥I := ⟨x,by simp [I,hxu,hxv]⟩
    have hKz : jumpCount n (t z)+1=R+1-q z := by
      rw [← hK z]
      rcases hExact z with hh'|hh' <;> omega
    have hStep := run_steps_of_saturated_capacity hn (t z) (ht z) (hLast z) (hMod z)
      hSize (hSlack z) hKz
    refine ⟨p z,hMono z,hIn z,hAll z,?_,?_,?_⟩
    · intro j
      have hs := hStep j
      exact hs.imp id (fun eq => (eq.trans (by omega)))
    · intro hx
      have hz : z=b := Subtype.ext hx
      obtain ⟨he₀,heN⟩ := hEnd z (hz.symm ▸ hb)
      change t z 0=0 ∧ t z (Fin.last m)+1=N
      exact ⟨he₀,by omega⟩
    · intro hx
      have hq₁ : q z=1 := by
        rcases hExact z with hz|hz
        · exact (hx (congrArg Subtype.val (hUnique z hz.1))).elim
        · exact hz.1
      have hs := hSlack z
      have hl := hLast z
      rw [hq₁,mul_one] at hs
      have hr : L.runCount z.val=R := by
        rcases hExact z with hz|hz <;> omega
      change L.runCount z.val=R ∧ t z 0 ≤ n ∧ t z (Fin.last m)=t z 0+N-2*h
      exact ⟨hr,by omega,by omega⟩

end CircularCompleteMinusEdge


/-! The forward closure of special positions under one table
period. The hypotheses are the actual run properties supplied
by Step 4; no tiling or column equality is assumed. -/

namespace CircularCompleteMinusEdge

variable {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ} [NeZero n]
    {C : ProperColoring G n}

theorem LinearEdgeOrder.special_position_forward_period (L : LinearEdgeOrder C)
    {u v : V} {period m : ℕ} (hPeriod : 2 ≤ period)
    (hNormal : ∀ x : V,x≠u → x≠v →
      ∃ p : Fin (m+1)→Fin (Fintype.card G.edgeSet),
        StrictMono p ∧ (∀ k,x∈L.verticesAt (p k)) ∧
        (∀ j,x∈L.verticesAt j → ∃ k,p k=j) ∧
        (p 0).val < period ∧
        ∀ k,runStep (fun j => (p j).val) k=1 ∨ runStep (fun j => (p j).val) k=period)
    (hu : ∀ i j : Fin (Fintype.card G.edgeSet),j.val=i.val+1 →
      u∈L.verticesAt i → u∉L.verticesAt j)
    (hv : ∀ i j : Fin (Fintype.card G.edgeSet),j.val=i.val+1 →
      v∈L.verticesAt i → v∉L.verticesAt j)
    {i j : Fin (Fintype.card G.edgeSet)} (hij : j.val=i.val+period)
    (hI : u∈L.verticesAt i ∨ v∈L.verticesAt i) :
    u∈L.verticesAt j ∨ v∈L.verticesAt j := by
  by_contra! hJ
  have hj : j.val≠0 := by omega
  have hOn : (L.runStartsAt j).card=1 := by
    rw [L.card_runStartsAt]
    simp [hj]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < (L.runStartsAt j).card)
  have hZ := (L.mem_runStartsAt_iff z j).mp hz
  have hnu : z≠u := fun e => hJ.1 (e ▸ hZ.1)
  have hnv : z≠v := fun e => hJ.2 (e ▸ hZ.1)
  obtain ⟨p,hp,hMem,hAll,hInit,hGaps⟩ := hNormal z hnu hnv
  obtain ⟨k,hk⟩ := hAll j hZ.1
  have hK : k≠0 := by
    intro he
    subst k
    rw [hk] at hInit
    omega
  obtain ⟨l,hl⟩ : ∃ l : Fin m,l.succ=k := by
    refine Fin.cases ?_ (fun a => ?_) k hK
    · intro h
      exact (h rfl).elim
    · intro _
      exact ⟨a,rfl⟩
  have hPj : p l.succ=j := hl ▸ hk
  have hLt : (p l.castSucc).val < (p l.succ).val :=
    hp (show l.castSucc < l.succ from Nat.lt_succ_self _)
  have hG : runStep (fun q => (p q).val) l = period := by
    rcases hGaps l with h|h
    · exfalso
      exact hZ.2 (p l.castSucc) (by change (p l.succ).val-(p l.castSucc).val=1 at h; rw [← hPj]; omega) (hMem _)
    · exact h
  have hPi : p l.castSucc=i := by
    apply Fin.ext
    change (p l.succ).val-(p l.castSucc).val=period at hG
    have h := congrArg Fin.val hPj
    omega
  have hzI : z∈L.verticesAt i := hPi ▸ hMem _
  let next : Fin (Fintype.card G.edgeSet) := ⟨i.val+1,by have := j.isLt; omega⟩
  have hn : next.val=i.val+1 := rfl
  have hzN : z∉L.verticesAt next := by
    intro h
    obtain ⟨q,hq⟩ := hAll next h
    have h₁ : p l.castSucc < p q := by rw [hPi,hq]; exact Nat.lt_succ_self _
    have h₂ : p q < p l.succ := by
      rw [hq,hPj]
      change next.val < j.val
      omega
    have h₁' := hp.lt_iff_lt.mp h₁
    have h₂' := hp.lt_iff_lt.mp h₂
    change l.val < q.val at h₁'
    change q.val < l.val+1 at h₂'
    omega
  have hExit (s : V) (hs : z≠s) (hsI : s∈L.verticesAt i) (hsN : s∉L.verticesAt next) :
      False := by
    have hPair : ({z,s}:Finset V)⊆L.verticesAt i := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hzI
      · rw [Finset.mem_singleton.mp ha]
        exact hsI
    have he : ({z,s}:Finset V)=L.verticesAt i := by
      apply Finset.eq_of_subset_of_card_le hPair
      simp [hs]
    have hiN := L.consecutive_card_inter hn
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < (L.verticesAt next∩L.verticesAt i).card)
    have hA := Finset.mem_inter.mp ha
    rw [← he] at hA
    rcases (Finset.mem_insert.mp hA.2) with h|h
    · exact hzN (h ▸ hA.1)
    · exact hsN ((Finset.mem_singleton.mp h) ▸ hA.1)
  rcases hI with hi|hi
  · exact hExit u hnu hi (hu i next hn hi)
  · exact hExit v hnv hi (hv i next hn hi)

end CircularCompleteMinusEdge


/-! Reversing an actual linear edge order preserves its structural
properties when the cyclic hue labels are reflected as well. -/

namespace CircularCompleteMinusEdge
open scoped Fin.NatCast

variable {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ} [NeZero n]

def ProperColoring.reflected (C : ProperColoring G n) (a : Fin n) : ProperColoring G n where
  color e := a-C.color e
  proper e f hne hi he := by
    apply C.proper e f hne hi
    have h := congrArg (fun b : Fin n => a-b) he
    simpa only [sub_sub_cancel] using h

omit [Fintype G.edgeSet] in
theorem ProperColoring.reflected_arc (C : ProperColoring G n) (a : Fin n)
    (hn : 2 ≤ n) (e f : G.edgeSet) (h : (C.reflected a).Arc e f) : C.Arc f e := by
  obtain ⟨hne,hI,hC⟩ := ((C.reflected a).arc_iff_add hn e f).mp h
  have hSub : (a-C.color f)-(a-C.color e)=1 := by
    change (a-C.color f)=(a-C.color e)+1 at hC
    rw [hC,add_comm (a-C.color e) 1,add_sub_cancel_right]
  have hD : C.color e-C.color f=1 := by
    calc
      _ = (a-C.color f)-(a-C.color e) := by abel
      _ = _ := hSub
  exact (C.arc_iff_add hn f e).mpr ⟨hne.symm,incident_symm hI,
    (sub_eq_iff_eq_add.mp hD).trans (add_comm _ _)⟩

/-- The exact table order read from the other end, with the
same edges and no new choice of graph labels. -/
def LinearEdgeOrder.reverse {C : ProperColoring G n} (L : LinearEdgeOrder C) (hn : 2 ≤ n) :
    LinearEdgeOrder (C.reflected ((Fintype.card G.edgeSet+1:ℕ):Fin n)) where
  position := L.position.trans Fin.revPerm
  arc_increases e f h := by
    have ho := L.arc_increases f e (C.reflected_arc _ hn e f h)
    change (L.position e).rev < (L.position f).rev
    exact Fin.rev_lt_rev.mpr ho
  consecutive e f h := by
    apply incident_symm
    apply L.consecutive f e
    change (L.position f).rev.val=(L.position e).rev.val+1 at h
    have he := (L.position e).isLt
    have hf := (L.position f).isLt
    change Fintype.card G.edgeSet-((L.position f).val+1) =
      Fintype.card G.edgeSet-((L.position e).val+1)+1 at h
    omega
  color_position e := by
    have hx := L.color_position e
    change (((Fintype.card G.edgeSet+1:ℕ):Fin n))-C.color e=
      (((L.position e).rev.val+1:ℕ):Fin n)
    symm
    apply (eq_sub_iff_add_eq).mpr
    rw [hx,← Nat.cast_add]
    apply congrArg (fun t : ℕ => (t:Fin n))
    have he := (L.position e).isLt
    change (Fintype.card G.edgeSet-((L.position e).val+1)+1)+((L.position e).val+1)=
      Fintype.card G.edgeSet+1
    omega

theorem LinearEdgeOrder.reverse_position_symm {C : ProperColoring G n}
    (L : LinearEdgeOrder C) (hn : 2 ≤ n) (i : Fin (Fintype.card G.edgeSet)) :
    (L.reverse hn).position.symm i = L.position.symm i.rev := rfl

end CircularCompleteMinusEdge


/-! Chronological data for the reflected table index. This is
the arithmetic used to apply the same run argument at both ends. -/

namespace CircularCompleteMinusEdge

def reversePositions {m N : ℕ} (p : Fin (m+1)→Fin N) : Fin (m+1)→Fin N :=
  fun i => (p i.rev).rev

theorem reversePositions_strictMono {m N : ℕ} {p : Fin (m+1)→Fin N} (hp : StrictMono p) :
    StrictMono (reversePositions p) := by
  intro i j h
  exact Fin.rev_lt_rev.mpr (hp (Fin.rev_lt_rev.mpr h))

theorem reversePositions_first {m N : ℕ} (p : Fin (m+1)→Fin N) :
    reversePositions p 0=(p (Fin.last m)).rev := by
  have he : (0:Fin (m+1)).rev=Fin.last m := Fin.ext (by
    change (m+1)-(0+1)=m
    omega)
  exact congrArg (fun j => (p j).rev) he

theorem reversePositions_gap {m N : ℕ} (p : Fin (m+1)→Fin N) (hp : StrictMono p) (i : Fin m) :
    runStep (fun j => (reversePositions p j).val) i = runStep (fun j => (p j).val) i.rev := by
  have h₁ : i.succ.rev=i.rev.castSucc := by
    apply Fin.ext
    have hi := i.isLt
    change (m+1)-(i.val+1+1)=m-(i.val+1)
    omega
  have h₂ : i.castSucc.rev=i.rev.succ := by
    apply Fin.ext
    have hi := i.isLt
    change (m+1)-(i.val+1)=(m-(i.val+1))+1
    omega
  change (p i.succ.rev).rev.val - (p i.castSucc.rev).rev.val =
    (p i.rev.succ).val - (p i.rev.castSucc).val
  rw [h₁,h₂]
  let a := (p i.rev.castSucc).val
  let b := (p i.rev.succ).val
  have ha : a < N := (p i.rev.castSucc).isLt
  have hb : b < N := (p i.rev.succ).isLt
  have hab : a < b := hp (show i.rev.castSucc < i.rev.succ from Nat.lt_succ_self _)
  change (N-(a+1))-(N-(b+1))=b-a
  omega

end CircularCompleteMinusEdge


/-! The backward table step is the checked forward argument in
the actual reflected edge order. -/

namespace CircularCompleteMinusEdge

variable {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ} [NeZero n]
    {C : ProperColoring G n}

theorem LinearEdgeOrder.special_position_backward_period (L : LinearEdgeOrder C) (hn : 2 ≤ n)
    {u v : V} {period m : ℕ} (hPeriod : 2 ≤ period)
    (hNormal : ∀ x : V,x≠u → x≠v →
      ∃ p : Fin (m+1)→Fin (Fintype.card G.edgeSet),
        StrictMono p ∧ (∀ k,x∈L.verticesAt (p k)) ∧
        (∀ j,x∈L.verticesAt j → ∃ k,p k=j) ∧
        Fintype.card G.edgeSet  ≤  (p (Fin.last m)).val+period ∧
        ∀ k,runStep (fun j => (p j).val) k=1 ∨ runStep (fun j => (p j).val) k=period)
    (hu : ∀ i j : Fin (Fintype.card G.edgeSet),j.val=i.val+1 →
      u∈L.verticesAt i → u∉L.verticesAt j)
    (hv : ∀ i j : Fin (Fintype.card G.edgeSet),j.val=i.val+1 →
      v∈L.verticesAt i → v∉L.verticesAt j)
    {i j : Fin (Fintype.card G.edgeSet)} (hij : i.val=j.val+period)
    (hI : u∈L.verticesAt i ∨ v∈L.verticesAt i) :
    u∈L.verticesAt j ∨ v∈L.verticesAt j := by
  let N := Fintype.card G.edgeSet
  let L' := L.reverse hn
  have hRev (x : V) (i : Fin N) : x∈L'.verticesAt i ↔ x∈L.verticesAt i.rev := by
    simp only [LinearEdgeOrder.mem_verticesAt,L',LinearEdgeOrder.reverse_position_symm]
  have hNorm (x : V) (hx : x≠u) (hy : x≠v) :
      ∃ p : Fin (m+1)→Fin N, StrictMono p ∧ (∀ k,x∈L'.verticesAt (p k)) ∧
        (∀ j,x∈L'.verticesAt j → ∃ k,p k=j) ∧
        (p 0).val < period ∧
        ∀ k,runStep (fun j => (p j).val) k=1 ∨ runStep (fun j => (p j).val) k=period := by
    obtain ⟨p,hp,hM,hA,hL,hG⟩ := hNormal x hx hy
    refine ⟨reversePositions p,reversePositions_strictMono hp,?_,?_,?_,?_⟩
    · intro k
      apply (hRev _ _).mpr
      simpa only [reversePositions,Fin.rev_rev] using hM k.rev
    · intro j hj
      obtain ⟨k,hk⟩ := hA j.rev ((hRev _ _).mp hj)
      exact ⟨k.rev,by simp only [reversePositions,Fin.rev_rev,hk]⟩
    · rw [reversePositions_first]
      have he := (p (Fin.last m)).isLt
      change N-((p (Fin.last m)).val+1) < period
      change N ≤ (p (Fin.last m)).val+period at hL
      omega
    · intro k
      rw [reversePositions_gap p hp]
      exact hG k.rev
  have hNo (x : V)
      (h : ∀ a b : Fin N,b.val=a.val+1 → x∈L.verticesAt a → x∉L.verticesAt b)
      (a b : Fin N) (hab : b.val=a.val+1) (ha : x∈L'.verticesAt a) :
      x∉L'.verticesAt b := by
    intro hb
    have hh : a.rev.val=b.rev.val+1 := by
      change N-(a.val+1)=N-(b.val+1)+1
      have ua := a.isLt
      have ub := b.isLt
      omega
    exact h b.rev a.rev hh ((hRev _ _).mp hb) ((hRev _ _).mp ha)
  have hStep : j.rev.val=i.rev.val+period := by
    change N-(j.val+1)=N-(i.val+1)+period
    have hi := i.isLt
    have hj := j.isLt
    change i.val < N at hi
    change j.val < N at hj
    omega
  have hi' : u∈L'.verticesAt i.rev ∨ v∈L'.verticesAt i.rev := by
    simpa only [hRev,Fin.rev_rev] using hI
  have hj' := L'.special_position_forward_period (m:=m) hPeriod hNorm (hNo u hu) (hNo v hv) hStep hi'
  simpa only [hRev,Fin.rev_rev] using hj'

end CircularCompleteMinusEdge


/-! A predicate closed in both directions under the table period
is exactly a union of full columns in the finite initial interval. -/

namespace CircularCompleteMinusEdge

private def columnRepresentative {N : ℕ} (period : ℕ) (i : Fin N) : Fin N :=
  ⟨i.val%period,(Nat.mod_le _ _).trans_lt i.isLt⟩

/-- Forward and backward one-period closure suffice for a predicate
to be constant on every column, even when the final row is partial. -/
theorem predicate_constant_on_table_columns {N period : ℕ} (hp : 0 < period)
    (S : Fin N→Prop)
    (hStep : ∀ i j : Fin N,j.val=i.val+period → (S i ↔ S j)) :
    ∀ i j : Fin N,i.val%period=j.val%period → (S i ↔ S j) := by
  have go (k : ℕ) (i : Fin N) (hk : i.val=k) :
      S i ↔ S (columnRepresentative period i) := by
    induction k using Nat.strong_induction_on generalizing i with
    | h k ih =>
      by_cases ho : i.val < period
      · have he : columnRepresentative period i=i :=
          Fin.ext (Nat.mod_eq_of_lt ho)
        rw [he]
      · have hn : period ≤ i.val := by omega
        let j : Fin N := ⟨i.val-period,(Nat.sub_le _ _).trans_lt i.isLt⟩
        have hEq : i.val=j.val+period := by
          change i.val=(i.val-period)+period
          omega
        have hj : j.val < k := by
          change i.val-period < k
          omega
        have hRem : columnRepresentative period j=columnRepresentative period i := by
          apply Fin.ext
          change j.val%period=i.val%period
          rw [hEq,Nat.add_mod_right]
        exact (hStep j i hEq).symm.trans ((ih j.val hj j rfl).trans (hRem ▸ Iff.rfl))
  intro i j h
  have he : columnRepresentative period i=columnRepresentative period j := Fin.ext h
  exact (go i.val i rfl).trans (he.symm ▸ (go j.val j rfl).symm)

end CircularCompleteMinusEdge


/-! The actual special vertices occupy full columns of the table
with period `2h`. This is the first geometric part of Step 5. -/

namespace CircularCompleteMinusEdge
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} [Fintype (graph u v).edgeSet] {h : ℕ} [NeZero (2*h-1)]
    {C : ProperColoring (graph u v) (2*h-1)}

theorem actual_special_positions_full_columns (L : LinearEdgeOrder C) (huv : u≠v)
    (hh : 4 ≤ h) (hV : Fintype.card V=2*h-1) :
    ∀ i j : Fin (Fintype.card (graph u v).edgeSet),i.val%(2*h)=j.val%(2*h) →
      ((u∈L.verticesAt i ∨ v∈L.verticesAt i) ↔ (u∈L.verticesAt j ∨ v∈L.verticesAt j)) := by
  classical
  let N := Fintype.card (graph u v).edgeSet
  let m := 2*h-1-2
  let S (i : Fin N) := u∈L.verticesAt i ∨ v∈L.verticesAt i
  obtain ⟨b,_,_,_,_,_,hU,hV',hN⟩ := actual_deleted_edge_run_rigidity L huv hh hV
  have hNormal (x : V) (hx : x≠u) (hy : x≠v) :
      ∃ p : Fin (m+1)→Fin N, StrictMono p ∧ (∀ k,x∈L.verticesAt (p k)) ∧
        (∀ j,x∈L.verticesAt j → ∃ k,p k=j) ∧
        (p 0).val < 2*h ∧ N ≤ (p (Fin.last m)).val+2*h ∧
        ∀ k,runStep (fun j => (p j).val) k=1 ∨ runStep (fun j => (p j).val) k=2*h := by
    obtain ⟨p,hp,hIn,hAll,hGap,hB,hOther⟩ := hN x hx hy
    refine ⟨p,hp,?_,?_,?_,?_,hGap⟩
    · intro k
      exact (L.mem_verticesAt _ _).mpr ((L.mem_incidentPositions _ _).mp (hIn k))
    · intro j hj
      exact hAll _ ((L.mem_incidentPositions _ _).mpr ((L.mem_verticesAt _ _).mp hj))
    · by_cases him : x=b
      · have ht := (hB him).1
        omega
      · have ht := (hOther him).2.1
        omega
    · by_cases him : x=b
      · have ht : (p (Fin.last m)).val+1=N := (hB him).2
        omega
      · have ht : (p (Fin.last m)).val=(p 0).val+N-2*h := (hOther him).2.2
        omega
  have hFront (x : V) (hx : x≠u) (hy : x≠v) :
      ∃ p : Fin (m+1)→Fin N, StrictMono p ∧ (∀ k,x∈L.verticesAt (p k)) ∧
        (∀ j,x∈L.verticesAt j → ∃ k,p k=j) ∧ (p 0).val < 2*h ∧
        ∀ k,runStep (fun j => (p j).val) k=1 ∨ runStep (fun j => (p j).val) k=2*h := by
    obtain ⟨p,hp,hIn,hAll,hStart,_,hGap⟩ := hNormal x hx hy
    exact ⟨p,hp,hIn,hAll,hStart,hGap⟩
  have hBack (x : V) (hx : x≠u) (hy : x≠v) :
      ∃ p : Fin (m+1)→Fin N, StrictMono p ∧ (∀ k,x∈L.verticesAt (p k)) ∧
        (∀ j,x∈L.verticesAt j → ∃ k,p k=j) ∧ N ≤ (p (Fin.last m)).val+2*h ∧
        ∀ k,runStep (fun j => (p j).val) k=1 ∨ runStep (fun j => (p j).val) k=2*h := by
    obtain ⟨p,hp,hIn,hAll,_,hEnd,hGap⟩ := hNormal x hx hy
    exact ⟨p,hp,hIn,hAll,hEnd,hGap⟩
  change ∀ i j : Fin N,i.val%(2*h)=j.val%(2*h) → (S i ↔ S j)
  refine predicate_constant_on_table_columns (show 0 < 2*h by omega) S ?_
  intro i j he
  exact ⟨L.special_position_forward_period (show 2 ≤ 2*h by omega) hFront hU hV' he,
    L.special_position_backward_period (show 2 ≤ 2*h-1 by omega) (show 2 ≤ 2*h by omega)
      hBack hU hV' he⟩

end CircularCompleteMinusEdge


/-! The literal total of positions occupied by the two special
vertices. They cannot occupy the same position because their
mutual edge is precisely the deleted one. -/

namespace CircularCompleteMinusEdge

variable {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} [Fintype (graph u v).edgeSet] {h : ℕ} [NeZero (2*h-1)]
    {C : ProperColoring (graph u v) (2*h-1)}

omit [Fintype V] [DecidableEq V] in
theorem actual_special_positions_disjoint (L : LinearEdgeOrder C) (huv : u≠v) :
    Disjoint (L.incidentPositions u) (L.incidentPositions v) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have he := (Sym2.mem_and_mem_iff huv).mp
    ⟨(L.mem_incidentPositions _ _).mp hi,(L.mem_incidentPositions _ _).mp hj⟩
  have hx := (L.position.symm i).property
  rw [he] at hx
  have hadj : (graph u v).Adj u v := hx
  exact ((graph_adj u v u v).mp hadj).2 rfl

theorem actual_special_positions_card (L : LinearEdgeOrder C) (huv : u≠v)
    (hh : 4 ≤ h) (hV : Fintype.card V=2*h-1) :
    (L.incidentPositions u ∪ L.incidentPositions v).card=4*h-6 := by
  classical
  have e : (graph u v).degree v=(graph v u).degree v := by
    rw [graph_special_degree_right huv, graph_special_degree huv.symm]
  rw [Finset.card_union_of_disjoint (actual_special_positions_disjoint L huv),
    L.card_incidentPositions u,L.card_incidentPositions v,
    graph_special_degree huv,e,graph_special_degree huv.symm,hV]
  omega

end CircularCompleteMinusEdge


/-! Exact quotient/remainder enumeration of columns in a table
with whole rows and one partial last row. -/

namespace CircularCompleteMinusEdge

private theorem table_position_lt_iff {width rows tail col q : ℕ}
    (hc : col < width) (ht : tail ≤ width) :
    width*q+col < width*rows+tail ↔ q < rows+(if col < tail then 1 else 0) := by
  by_cases hQ : q < rows
  · have hm := Nat.mul_le_mul_left width (show q+1 ≤ rows by omega)
    rw [Nat.mul_add,mul_one] at hm
    constructor
    · intro _
      exact hQ.trans_le (Nat.le_add_right _ _)
    · intro _
      omega
  · by_cases hQR : q=rows
    · subst q
      by_cases hC : col < tail <;> simp [hC]
    · have hGe : rows+1 ≤ q := by omega
      have hmul := Nat.mul_le_mul_left width hGe
      rw [Nat.mul_add,mul_one] at hmul
      constructor
      · intro h
        omega
      · intro h
        split_ifs at h <;> omega

/-- Literal positions in column a, over r full rows and one
tail of length t. The row is floor division by the table width. -/
def tableColumnEquiv (w r t : ℕ) (ht : t ≤ w) (a : Fin w) :
    {i : Fin (w*r+t) // i.val%w=a.val} ≃ Fin (r+(if a.val < t then 1 else 0)) where
  toFun i := ⟨i.val.val/w,by
    apply (table_position_lt_iff a.isLt ht).mp
    have h := Nat.mod_add_div i.val.val w
    rw [i.property] at h
    have hi := i.val.isLt
    omega⟩
  invFun q := ⟨⟨w*q.val+a.val,(table_position_lt_iff a.isLt ht).mpr q.isLt⟩,by
    change (w*q.val+a.val)%w=a.val
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change w*(i.val.val/w)+a.val=i.val.val
    have h := Nat.mod_add_div i.val.val w
    rw [i.property] at h
    omega
  right_inv q := by
    apply Fin.ext
    change (w*q.val+a.val)/w=q.val
    have hw : 0 < w := Nat.zero_lt_of_lt a.isLt
    have hm : (w*q.val+a.val)%w=a.val := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]
    have h := Nat.mod_add_div (w*q.val+a.val) w
    rw [hm] at h
    have hmEq : w*((w*q.val+a.val)/w)=w*q.val := by omega
    exact le_antisymm (Nat.le_of_mul_le_mul_left hmEq.le hw) (Nat.le_of_mul_le_mul_left hmEq.ge hw)

theorem tableColumn_card (w r t : ℕ) (ht : t ≤ w) (a : Fin w) :
    Fintype.card {i : Fin (w*r+t) // i.val%w=a.val} = r+(if a.val < t then 1 else 0) := by
  rw [Fintype.card_congr (tableColumnEquiv w r t ht a),Fintype.card_fin]

end CircularCompleteMinusEdge


/-! Counting a selected union of full columns in a finite table. -/

namespace CircularCompleteMinusEdge
open scoped BigOperators

def tableColumnIndex {w r t : ℕ} (hw : 0 < w) (i : Fin (w*r+t)) : Fin w :=
  ⟨i.val%w,Nat.mod_lt _ hw⟩

private def tableColumnSelectedEquiv {w r t : ℕ} (hw : 0 < w) (S : Fin w→Prop) :
    {i : Fin (w*r+t) // S (tableColumnIndex hw i)} ≃
      (Σ a : {b : Fin w // S b}, {i : Fin (w*r+t) // i.val%w=a.val.val}) where
  toFun i := ⟨⟨tableColumnIndex hw i.val,i.property⟩,⟨i.val,rfl⟩⟩
  invFun z := ⟨z.2.val,by
    have e : tableColumnIndex hw z.2.val=z.1.val := Fin.ext z.2.property
    rw [e]
    exact z.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨a,ha⟩,i,hi⟩
    have e : tableColumnIndex hw i=a := Fin.ext hi
    subst a
    rfl

theorem count_selected_table_positions {w r t : ℕ} (hw : 0 < w) (ht : t ≤ w)
    (S : Fin w→Prop) [DecidablePred S] :
    Fintype.card {i : Fin (w*r+t) // S (tableColumnIndex hw i)} =
      (Finset.univ.filter fun a : Fin w => S a ∧ a.val < t).card*(r+1) +
      (Finset.univ.filter fun a : Fin w => S a ∧ t ≤ a.val).card*r := by
  classical
  rw [Fintype.card_congr (tableColumnSelectedEquiv hw S),Fintype.card_sigma]
  simp only [tableColumn_card w r t ht]
  let A : Finset (Fin w) := Finset.univ.filter S
  let F (a : Fin w) := r+(if a.val < t then 1 else 0)
  have hA : (∑ a : {a : Fin w // S a},F a.val)=∑ a∈A,F a := by
    have hm (a : Fin w) : a∈A ↔ S a := by simp [A]
    let e : {a : Fin w // S a} ≃ ↥A := Equiv.subtypeEquivRight (fun a => (hm a).symm)
    calc
      _ = ∑ a : ↥A,F a.val := (Equiv.sum_comp e (fun a => F a.val))
      _ = _ := Finset.sum_attach A F
  change (∑ a : {a : Fin w // S a},F a.val)=_
  rw [hA,← Finset.sum_filter_add_sum_filter_not A (fun a : Fin w => a.val < t) F]
  have h₁ : (A.filter fun a => a.val < t) = Finset.univ.filter (fun a : Fin w => S a ∧ a.val < t) := by
    ext a
    simp [A]
  have h₂ : (A.filter fun a => ¬a.val < t) = Finset.univ.filter (fun a : Fin w => S a ∧ t ≤ a.val) := by
    ext a
    simp [A]
  have hC₁ : (∑ a ∈ A.filter (fun a => a.val < t),F a) = (A.filter fun a => a.val < t).card*(r+1) := by
    apply Finset.sum_const_nat
    intro a ha
    simp [F,(Finset.mem_filter.mp ha).2]
  have hC₂ : (∑ a ∈ A.filter (fun a => ¬a.val < t),F a) = (A.filter fun a => ¬a.val < t).card*r := by
    apply Finset.sum_const_nat
    intro a ha
    simp [F,(Finset.mem_filter.mp ha).2]
  rw [hC₁,hC₂,h₁,h₂]

end CircularCompleteMinusEdge


/-! The integer count of special columns in Step 5. This
does not assume they already form complete columns. -/

namespace CircularCompleteMinusEdge

/-- Once the special positions are unions of full columns,
there are exactly two special columns in each half. -/
theorem two_special_columns_each_half {h a b : ℕ} (hh : 4 ≤ h)
    (hb : b ≤ h)
    (hCount : a*(h-1)+b*(h-2)=4*h-6) : a=2 ∧ b=2 := by
  let k := h-2
  have hk : 2 ≤ k := by omega
  have he₁ : h-1=k+1 := by omega
  have he₂ : 4*h-6=4*k+2 := by omega
  rw [he₁,he₂,Nat.mul_add,Nat.mul_one] at hCount
  unfold k at hCount
  have hEq : (a+b)*k+a=4*k+2 := by
    rw [Nat.add_mul]
    unfold k
    omega
  have hLow : 4 ≤ a+b := by
    by_contra! hBad
    have hMul := Nat.mul_le_mul_right k (show a+b ≤ 3 by omega)
    omega
  have hHigh : a+b ≤ 4 := by
    by_contra! hBad
    have hMul := Nat.mul_le_mul_right k (show 5 ≤ a+b by omega)
    have hk₂ : k=2 := by omega
    rw [hk₂] at hEq
    have hA : a=0 := by omega
    have hh₂ : h=4 := by omega
    omega
  have hAB : a+b=4 := by omega
  rw [hAB] at hEq
  omega

end CircularCompleteMinusEdge


/-! The actual table has two fully special columns in each half.
Their pairings and the positions of the normal vertices remain to
be checked in later steps of the written proof. -/

namespace CircularCompleteMinusEdge
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} [Fintype (graph u v).edgeSet] {h : ℕ} [NeZero (2*h-1)]
    {C : ProperColoring (graph u v) (2*h-1)}

theorem actual_two_special_columns_each_half (L : LinearEdgeOrder C) (huv : u≠v)
    (hh : 4 ≤ h) (hV : Fintype.card V=2*h-1) :
    ∃ S : Fin (2*h)→Prop,
      (∀ i : Fin (Fintype.card (graph u v).edgeSet),
        S ⟨i.val%(2*h),Nat.mod_lt _ (by omega)⟩ ↔
          (u∈L.verticesAt i ∨ v∈L.verticesAt i)) ∧
      Nat.card {a : Fin (2*h) // S a ∧ a.val < h}=2 ∧
      Nat.card {a : Fin (2*h) // S a ∧ h ≤ a.val}=2 := by
  classical
  let N := Fintype.card (graph u v).edgeSet
  let w := 2*h
  let r := h-2
  let n := 2*h-1
  have hw : 0 < w := by omega
  have hn : n+1=w := by omega
  have hr : h-1=r+1 := by omega
  have he : N=n*(h-1)-1 := by
    have e := graph_edge_card_parameter u v huv h (by omega) hV
    rw [Nat.card_eq_fintype_card] at e
    exact e
  have hN : N=w*r+h := by
    rw [hr,Nat.mul_add,mul_one] at he
    rw [← hn,Nat.add_mul,one_mul]
    omega
  have hwN : w ≤ N := by
    have hmul : w*1 ≤ w*r := Nat.mul_le_mul_left w (by omega)
    omega
  let rep (a : Fin w) : Fin N := ⟨a.val,a.isLt.trans_le hwN⟩
  let S (a : Fin w) : Prop := u∈L.verticesAt (rep a) ∨ v∈L.verticesAt (rep a)
  have hMember (i : Fin N) :
      S ⟨i.val%w,Nat.mod_lt _ hw⟩ ↔ (u∈L.verticesAt i ∨ v∈L.verticesAt i) := by
    apply actual_special_positions_full_columns L huv hh hV
    change (i.val%w)%w=i.val%w
    exact Nat.mod_mod _ _
  let A : Finset (Fin w) := Finset.univ.filter fun a => S a ∧ a.val < h
  let B : Finset (Fin w) := Finset.univ.filter fun a => S a ∧ h ≤ a.val
  let F := L.incidentPositions u ∪ L.incidentPositions v
  let E : Fin N ≃ Fin (w*r+h) := (Fin.castOrderIso hN).toEquiv
  let e : ↥F ≃ {i : Fin (w*r+h) // S (tableColumnIndex hw i)} := by
    apply Equiv.subtypeEquiv E
    intro i
    change i∈F ↔ S ⟨i.val%w,Nat.mod_lt _ hw⟩
    rw [hMember,show F=L.incidentPositions u ∪ L.incidentPositions v from rfl,Finset.mem_union]
    exact or_congr ((L.mem_incidentPositions u i).trans (L.mem_verticesAt i u).symm)
      ((L.mem_incidentPositions v i).trans (L.mem_verticesAt i v).symm)
  have hCount := Fintype.card_congr e
  rw [Fintype.card_coe, count_selected_table_positions hw (show h ≤ w by omega) S] at hCount
  have hAll : F.card=4*h-6 := actual_special_positions_card L huv hh hV
  have hSum : A.card*(h-1)+B.card*(h-2)=4*h-6 := by
    rw [hr]
    exact hCount.symm.trans hAll
  let f (a : ↥B) : Fin h := ⟨a.val.val-h,by
    have hA := a.val.isLt
    change a.val.val < 2*h at hA
    omega⟩
  have hf : Function.Injective f := by
    intro a b hEq
    have ha : h ≤ a.val.val := (Finset.mem_filter.mp a.property).2.2
    have hb : h ≤ b.val.val := (Finset.mem_filter.mp b.property).2.2
    have e' := congrArg Fin.val hEq
    change a.val.val-h=b.val.val-h at e'
    exact Subtype.ext (Fin.ext (by omega))
  have hLe := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_fin] at hLe
  obtain ⟨hA,hB⟩ := two_special_columns_each_half hh hLe hSum
  refine ⟨S,hMember,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact hA
  · rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact hB

end CircularCompleteMinusEdge


/-! The actual normal starts are in bijection with the
nonspecial columns. Their last occurrence lies in the
column shifted by exactly half a period. -/

namespace CircularCompleteMinusEdge

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} [Fintype (graph u v).edgeSet] {h : ℕ} [NeZero (2*h-1)]
    {C : ProperColoring (graph u v) (2*h-1)}

omit [Fintype (graph u v).edgeSet] [NeZero (2*h-1)] in
private theorem card_normal_nonendpoint (hV : Fintype.card V=2*h-1)
    {b : V} (huv : u≠v) (hbu : b≠u) (hbv : b≠v) :
    Fintype.card {x : V // x≠u ∧ x≠v ∧ x≠b}=2*h-1-3 := by
  classical
  let A : Finset V := ((Finset.univ.erase u).erase v).erase b
  have he : (Finset.univ.filter fun x : V => x≠u ∧ x≠v ∧ x≠b)=A := by
    ext x
    simp [A,and_comm,and_assoc]
  rw [Fintype.card_subtype,he]
  unfold A
  rw [Finset.card_erase_of_mem (by simp [hbu,hbv]),
    Finset.card_erase_of_mem (by simp [huv.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ,hV]
  omega

theorem actual_normal_column_labeling (L : LinearEdgeOrder C) (huv : u≠v)
    (hh : 4 ≤ h) (hV : Fintype.card V=2*h-1) :
    ∃ (b : V) (S : Fin (2*h)→Prop), b≠u ∧ b≠v ∧
      (∀ i : Fin (Fintype.card (graph u v).edgeSet),
        S ⟨i.val%(2*h),Nat.mod_lt _ (by omega)⟩ ↔
          (u∈L.verticesAt i ∨ v∈L.verticesAt i)) ∧
      Nat.card {a : Fin (2*h) // S a ∧ a.val < h}=2 ∧
      Nat.card {a : Fin (2*h) // S a ∧ h ≤ a.val}=2 ∧
      ∃ E : {x : V // x≠u ∧ x≠v ∧ x≠b} ≃ {c : Fin (2*h) // ¬S c},
        ∀ x, (∃ i : Fin (Fintype.card (graph u v).edgeSet),
          i.val=(E x).val.val ∧ x.val∈L.verticesAt i ∧
          ∀ j : Fin (Fintype.card (graph u v).edgeSet), j.val < i.val → x.val∉L.verticesAt j) ∧
          ¬S ⟨((E x).val.val+h)%(2*h),Nat.mod_lt _ (by omega)⟩ := by
  classical
  let N := Fintype.card (graph u v).edgeSet
  let w := 2*h
  let m := 2*h-1-2
  have hw : 0 < w := by omega
  let n := 2*h-1
  have he : N=n*(h-1)-1 := by
    have e := graph_edge_card_parameter u v huv h (by omega) hV
    rw [Nat.card_eq_fintype_card] at e
    exact e
  have hN : N=w*(h-2)+h := by
    have hn : n+1=w := by omega
    have h₁ : h-1=(h-2)+1 := by omega
    rw [h₁,Nat.mul_add,mul_one] at he
    rw [← hn,Nat.add_mul,one_mul]
    omega
  obtain ⟨S,hS,hA,hB⟩ := actual_two_special_columns_each_half L huv hh hV
  obtain ⟨b,hbu,hbv,_,_,_,hU,hW,hAll⟩ := actual_deleted_edge_run_rigidity L huv hh hV
  let X := {x : V // x≠u ∧ x≠v ∧ x≠b}
  have hAt {x : V} {i : Fin N} (hm : i∈L.incidentPositions x) : x∈L.verticesAt i :=
    (L.mem_verticesAt _ _).mpr ((L.mem_incidentPositions _ _).mp hm)
  have hInc {x : V} {i : Fin N} (hm : x∈L.verticesAt i) : i∈L.incidentPositions x :=
    (L.mem_incidentPositions _ _).mpr ((L.mem_verticesAt _ _).mp hm)
  have hB₀ (i : Fin N) (he : i.val=0) : b∈L.verticesAt i := by
    obtain ⟨p,_,hIn,_,_,hB,_⟩ := hAll b hbu hbv
    have e : p 0=i := Fin.ext ((hB rfl).1.trans he.symm)
    exact e ▸ hAt (hIn 0)
  have hBLast (i : Fin N) (he : i.val+1=N) : b∈L.verticesAt i := by
    obtain ⟨p,_,hIn,_,_,hB,_⟩ := hAll b hbu hbv
    have hh := (hB rfl).2
    change (p (Fin.last m)).val+1=N at hh
    have e : p (Fin.last m)=i := Fin.ext (by omega)
    exact e ▸ hAt (hIn _)
  have hChoice (x : X) :
      ∃ p : Fin (m+1)→Fin N, StrictMono p ∧
        (∀ j,x.val∈L.verticesAt (p j)) ∧
        (∀ i,x.val∈L.verticesAt i → ∃ j,p j=i) ∧ (p 0).val < w ∧
        (p (Fin.last m)).val=(p 0).val+N-2*h := by
    obtain ⟨p,hp,hIn,hCover,_,_,hOther⟩ := hAll x.val x.property.1 x.property.2.1
    have hFirst := (hOther x.property.2.2).2.1
    exact ⟨p,hp,fun j => hAt (hIn j),fun i hi => hCover _ (hInc hi),by omega,
      (hOther x.property.2.2).2.2⟩
  choose p hP hPIn hPCover hFirst hLast using hChoice
  have hRun (x : X) : x.val∈L.runStartsAt (p x 0) :=
    L.first_occurrence_starts_run x.val (p x) (hP x) (hPIn x 0) (hPCover x)
  have hNonSpecial (x : X) : ¬S ⟨(p x 0).val,hFirst x⟩ := by
    intro h
    have hh' : ¬(u∈L.verticesAt (p x 0) ∨ v∈L.verticesAt (p x 0)) :=
      fun hh' => hh'.elim
        (L.nonendpoint_first_pos_not_special _ x.property.2.2 x.property.1 hbu (hRun x)
          (hB₀ _) hU)
        (L.nonendpoint_first_pos_not_special _ x.property.2.2 x.property.2.1 hbv (hRun x)
          (hB₀ _) hW)
    have hEq : (⟨(p x 0).val%w,Nat.mod_lt _ hw⟩ : Fin w)=⟨(p x 0).val,hFirst x⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (hFirst x))
    exact hh' ((hS (p x 0)).mp (hEq.symm ▸ h))
  let f (x : X) : {c : Fin w // ¬S c} := ⟨⟨(p x 0).val,hFirst x⟩,hNonSpecial x⟩
  have hf : Function.Injective f := by
    intro x y e
    have hv : (p x 0).val=(p y 0).val := congrArg (fun c : {c : Fin w // ¬S c} => c.val.val) e
    have he : p x 0=p y 0 := Fin.ext hv
    apply Subtype.ext
    exact L.first_positions_of_nonendpoint_distinct _ (hRun x) (he.symm ▸ hRun y)
      x.property.2.2 y.property.2.2 (hB₀ _)
  have hCount : Fintype.card {a : Fin w // S a}=4 := by
    let A : Finset (Fin w) := Finset.univ.filter S
    have hL : (A.filter fun a => a.val < h).card=2 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hA
      have e : (A.filter fun a => a.val < h) =
          Finset.univ.filter (fun a : Fin w => S a ∧ a.val < h) := by
        ext a
        simp [A]
      rw [e]
      exact hA
    have hR : (A.filter fun a => ¬a.val < h).card=2 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hB
      have e : (A.filter fun a => ¬a.val < h) =
          Finset.univ.filter (fun a : Fin w => S a ∧ h ≤ a.val) := by
        ext a
        simp [A]
      rw [e]
      exact hB
    rw [Fintype.card_subtype]
    change A.card=4
    have he := Finset.card_filter_add_card_filter_not (s:=A) (p:=fun a : Fin w => a.val < h)
    omega
  have hEq : Fintype.card X=Fintype.card {c : Fin w // ¬S c} := by
    rw [Fintype.card_subtype_compl S,hCount,Fintype.card_fin]
    change Fintype.card {x : V // x≠u ∧ x≠v ∧ x≠b}=w-4
    rw [card_normal_nonendpoint hV huv hbu hbv]
    omega
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hEq⟩)
  refine ⟨b,S,hbu,hbv,hS,hA,hB,E,?_⟩
  intro x
  constructor
  · refine ⟨p x 0,rfl,hPIn x 0,?_⟩
    intro j hj hHere
    obtain ⟨k,hk⟩ := hPCover x j hHere
    have hLe := (hP x).monotone (Fin.zero_le k)
    rw [hk] at hLe
    exact (not_le_of_gt hj) hLe
  · let i := p x (Fin.last m)
    have hAfter (j : Fin N) (hio : i.val < j.val) : x.val∉L.verticesAt j :=
      L.no_occurrence_after_last x.val (p x) (hP x) (hPCover x) hio
    have hNo : ¬(u∈L.verticesAt i ∨ v∈L.verticesAt i) := fun he => he.elim
      (L.nonendpoint_last_pos_not_special i x.property.2.2 x.property.1 hbu
        (hPIn x _) (hBLast i) hAfter hU)
      (L.nonendpoint_last_pos_not_special i x.property.2.2 x.property.2.1 hbv
        (hPIn x _) (hBLast i) hAfter hW)
    have hPos : i.val=(p x 0).val+h+w*(h-3) := by
      have e : i.val=(p x 0).val+N-2*h := hLast x
      have hR : h-2=(h-3)+1 := by omega
      have hN' : N=w*(h-3)+w+h := by simpa only [hR,Nat.mul_add,mul_one] using hN
      omega
    have hMod : i.val%w=((p x 0).val+h)%w := by
      rw [hPos,Nat.add_mul_mod_self_left]
    intro hSX
    apply hNo
    apply (hS i).mp
    have he : (⟨i.val%w,Nat.mod_lt _ hw⟩ : Fin w)=
        ⟨((p x 0).val+h)%w,Nat.mod_lt _ hw⟩ := Fin.ext hMod
    exact he.symm ▸ hSX

end CircularCompleteMinusEdge


/-! Translation by half the period permutes the actual special
columns, giving the paired form in the recorded argument. -/

namespace CircularCompleteMinusEdge

def tableHalfShift {h : ℕ} (hh : 0 < h) (c : Fin (2*h)) : Fin (2*h) :=
  ⟨(c.val+h)%(2*h),Nat.mod_lt _ (by omega)⟩

theorem tableHalfShift_involutive {h : ℕ} (hh : 0 < h) :
    Function.Involutive (tableHalfShift hh) := by
  intro c
  apply Fin.ext
  change (((c.val+h)%(2*h))+h)%(2*h)=c.val
  rw [Nat.mod_add_mod, Nat.add_assoc, show h+h=2*h by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt c.isLt]

variable {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} [Fintype (graph u v).edgeSet] {h : ℕ} [NeZero (2*h-1)]
    {C : ProperColoring (graph u v) (2*h-1)}

theorem actual_special_column_halfShift (L : LinearEdgeOrder C) (huv : u≠v)
    (hh : 4 ≤ h) (hV : Fintype.card V=2*h-1) :
    ∃ S : Fin (2*h)→Prop,
      (∀ i : Fin (Fintype.card (graph u v).edgeSet),
        S ⟨i.val%(2*h),Nat.mod_lt _ (by omega)⟩ ↔
          (u∈L.verticesAt i ∨ v∈L.verticesAt i)) ∧
      Nat.card {a : Fin (2*h) // S a ∧ a.val < h}=2 ∧
      Nat.card {a : Fin (2*h) // S a ∧ h ≤ a.val}=2 ∧
      (∀ c : Fin (2*h), S c ↔ S (tableHalfShift (by omega : 0 < h) c)) := by
  obtain ⟨b,S,_,_,hS,hA,hB,E,hE⟩ := actual_normal_column_labeling L huv hh hV
  let σ := tableHalfShift (by omega : 0 < h)
  have hInv := tableHalfShift_involutive (by omega : 0 < h)
  have hC (c : Fin (2*h)) (hc : ¬S c) : ¬S (σ c) := by
    obtain ⟨x,hx⟩ := E.surjective ⟨c,hc⟩
    have hy : (E x).val=c := congrArg Subtype.val hx
    have he : ¬S (σ (E x).val) := (hE x).2
    rwa [hy] at he
  refine ⟨S,hS,hA,hB,fun c => ?_⟩
  constructor
  · intro hc
    by_contra h
    have he := hC (σ c) h
    have e : σ (σ c)=c := hInv c
    exact he (e.symm ▸ hc)
  · intro hc
    by_contra h
    exact hC c h hc

end CircularCompleteMinusEdge


/-! Lemma 5(3) for the actual chronological order. This is still
before the comparison of left-hand boundary rows in Steps 6–8. -/

namespace CircularCompleteMinusEdge

variable {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} [Fintype (graph u v).edgeSet] {h : ℕ} [NeZero (2*h-1)]
    {C : ProperColoring (graph u v) (2*h-1)}

/-- The exact normal occurrence intervals, their transition sites,
and the singleton intervals at the four special columns. -/
theorem actual_normal_occurrence_intervals (L : LinearEdgeOrder C) (huv : u≠v)
    (hh : 4 ≤ h) (hV : Fintype.card V=2*h-1) :
    ∃ b : V, b≠u ∧ b≠v ∧ L.runCount b=h-1 ∧
      ∃ S : Fin (2*h) → Prop,
      (∀ s : Fin (Fintype.card (graph u v).edgeSet),
         S ⟨s.val%(2*h),Nat.mod_lt _ (by omega)⟩ ↔
           u∈L.verticesAt s ∨ v∈L.verticesAt s) ∧
      Nat.card {c : Fin (2*h) // S c ∧ c.val < h}=2 ∧
      Nat.card {c : Fin (2*h) // S c ∧ h ≤ c.val}=2 ∧
      (∀ c : Fin (2*h), S c ↔ S (tableHalfShift (by omega : 0 < h) c)) ∧
      ∀ x : V, x≠u → x≠v →
        let G := if x=b then h-1 else h
        ∃ α : ℕ, ∃ lo hi : ℕ → ℕ,
          α < 2*h ∧ (x=b → α=0) ∧
          (∃ s ∈ L.incidentPositions x, s.val=α) ∧
          (∀ s ∈ L.incidentPositions x, α ≤ s.val) ∧
          lo 0=0 ∧ hi G=L.runCount x-1 ∧
          (∀ g ≤ G, lo g ≤ hi g) ∧
          (∀ g < G, hi g=lo (g+1)) ∧
          (∀ q : ℕ, (∃ s ∈ L.incidentPositions x,s.val=q) ↔
            ∃ g k, g ≤ G ∧ lo g ≤ k ∧ k ≤ hi g ∧ q=α+g+2*h*k) ∧
          (∀ q : ℕ,
            (∃ s t : Fin (Fintype.card (graph u v).edgeSet),
              s∈L.incidentPositions x ∧ t∈L.incidentPositions x ∧ s.val=q ∧ t.val=q+1) ↔
            ∃ g < G, q=α+g+2*h*hi g) ∧
          (∀ g ≤ G, S ⟨(α+g)%(2*h),Nat.mod_lt _ (by omega)⟩ → lo g=hi g) := by
  classical
  obtain ⟨b,hbu,hbv,hb,_,_,hu,hv,hOrder⟩ := actual_deleted_edge_run_rigidity L huv hh hV
  obtain ⟨S,hS,hSL,hSR,hShift⟩ := actual_special_column_halfShift L huv hh hV
  refine ⟨b,hbu,hbv,hb,S,hS,hSL,hSR,hShift,?_⟩
  intro x hxu hxv
  let n := 2*h-1
  let m := n-2
  let G := if x=b then h-1 else h
  change ∃ (α : ℕ) (lo hi : ℕ → ℕ), α < 2*h ∧ (x=b → α=0) ∧ _
  obtain ⟨p,hp,hIn,hAll,hG,hB,hN⟩ := hOrder x hxu hxv
  let f : Fin (m+1) → ℕ := fun i => (p i).val
  have hf : StrictMono f := fun _ _ e => hp e
  have hG' : ∀ i, runStep f i=1 ∨ runStep f i=1+n :=
    fun i => (hG i).imp id (fun e => e.trans (by dsimp [n]; omega))
  obtain ⟨hMod,hSat⟩ := two_gap_mod_and_saturation f (by dsimp [n]; omega) hG'
  have hJump := edgeStepPrefix_last_eq_jumpCount f hf (by dsimp [n]; omega) hMod hSat
  have hRun := L.runCount_eq_one_add_jumpCount x (by omega : 2 ≤ 2*h-1) p hp hIn hAll hMod
  change L.runCount x=jumpCount n f+1 at hRun
  have hLast : edgeStepPrefix f true (Fin.last m)=L.runCount x-1 := by rw [hJump,hRun]; omega
  have eCount := (exact_two_gap_prefix_position f hf hG (by omega : 2 ≤ 2*h) (Fin.last m)).1
  change edgeStepPrefix f false (Fin.last m)+edgeStepPrefix f true (Fin.last m)=m at eCount
  rw [hLast] at eCount
  have hm : m=2*h-3 := by dsimp [m,n]; omega
  have hShort : edgeStepPrefix f false (Fin.last m)=G := by
    by_cases e : x=b
    · have bRun : L.runCount x=h-1 := e ▸ hb
      simp only [G,e,ite_true]
      omega
    · have eRun := (hN e).1
      simp only [G,e,ite_false]
      omega
  obtain ⟨lo,hi,hL,hR,hI,hA,hVisits,hCross⟩ := two_gap_prefix_table f hf hG (by omega : 2 ≤ 2*h)
  rw [hShort,hLast] at hR
  simp only [hShort] at hI hA hVisits hCross
  have hSmall : f 0 < 2*h := by
    by_cases e : x=b
    · have h₀ := (hB e).1
      change (p 0).val < 2*h
      omega
    · have h₀ := (hN e).2.1
      change (p 0).val < 2*h
      omega
  have hα : x=b → f 0=0 := fun e => (hB e).1
  refine ⟨f 0,lo,hi,hSmall,hα,⟨p 0,hIn 0,rfl⟩,?_,hL,hR,?_,hA,?_,?_,?_⟩
  · intro s hs
    obtain ⟨j,rfl⟩ := hAll s hs
    exact hf.monotone (Fin.zero_le j)
  · intro g hg
    exact (hI g hg).1
  · intro q
    rw [← hVisits q]
    exact ⟨fun ⟨s,hs,e⟩ => by obtain ⟨j,rfl⟩ := hAll s hs; exact ⟨j,e⟩,
      fun ⟨i,e⟩ => ⟨p i,hIn i,e⟩⟩
  · intro q
    rw [← hCross q]
    constructor
    · rintro ⟨s,t,hs,ht,es,et⟩
      obtain ⟨j,rfl⟩ := hAll s hs
      obtain ⟨k,rfl⟩ := hAll t ht
      have e : f k=f j+1 := by change f j=q at es; change f k=q+1 at et; omega
      obtain ⟨i,rfl,rfl⟩ := StrictMono.fin_adjacent_indices_of_nat_image hf e
      exact ⟨i,es,et⟩
    · exact fun ⟨i,es,et⟩ => ⟨p i.castSucc,p i.succ,hIn _,hIn _,es,et⟩
  · intro g hg hs
    let T : ℕ → Prop := fun c => ∃ hc : c < 2*h, S ⟨c,hc⟩
    have hT (s : Fin (Fintype.card (graph u v).edgeSet)) :
        T (s.val%(2*h)) ↔ u∈L.verticesAt s ∨ v∈L.verticesAt s := by
      change (∃ hc : s.val%(2*h) < 2*h, S ⟨_,hc⟩) ↔ _
      exact ⟨fun ⟨_,e⟩ => (hS s).mp e,
        fun e => ⟨Nat.mod_lt _ (by omega),(hS s).mpr e⟩⟩
    exact L.special_row_interval_singleton hxu hxv hu hv p hp (by omega) hIn hAll hG T hT
      (hI g hg).1 (hI g hg).2 ⟨Nat.mod_lt _ (by omega),hs⟩

end CircularCompleteMinusEdge


/-!
# The circular chromatic index of a complete graph minus an edge

Conjecture 2 of Ján Mazák and Filip Zrubák, *Circular chromatic index of small graphs*
(arXiv:2603.08822): for every even `d  ≥  6`, the complete graph on `d+1` vertices with one edge
removed has circular chromatic index `d+1`. The written proof, by the GitHub user aadrianvv, is
`results/circular-index-complete-minus-edge/PROOF.md`; `h = d/2+1`.

Steps 1 to 5 of that proof are in the imported modules `CircularCompleteMinusEdge*`. This file
contains the injectivity in (B), the crossing argument (O), Lemmas 6 and 7, Step 8 and the
equality.

* `no_staircase_system`: Steps 6 to 8 as a statement about functions on the natural numbers.
* `normal_staircases`, `no_linearEdgeOrder`: the edge order of Lemma 3 would give such a system.
* `circularChromaticIndex_graph`: the theorem for every finite vertex type with `d+1` elements.
* `index_after_one_deletion`: the theorem on `Fin (d+1)`, with the definitions of the mission.

Boundaries are shifted by one against the written proof: `F c` is the row in which a vertex
passes from column `c-1` to column `c`, so its rows in column `c` are those from `F c` to
`F (c+1)`; `Occupies` explains the columns `c  ≥  2*h`. The conventions of the
written proof for the first and last column become the values of `F` at the two ends.
-/

namespace CircularCompleteMinusEdgeIndex

open Prove2MeCircularMinusEdge

/-! ## Staircases -/

/-- The positions of a staircase in a table with `2*h` columns. In column `c`, for
`a  ≤  c  ≤  a+G`, it occupies the rows from `F c` to `F (c+1)`. Columns `c  ≥  2*h` are allowed:
position `c+2*h*k` then lies in column `c-2*h` and row `k+1`. -/
def Occupies (h : ℕ) (F : ℕ → ℕ) (a G q : ℕ) : Prop :=
  ∃ c k, a  ≤  c ∧ c  ≤  a + G ∧ F c  ≤  k ∧ k  ≤  F (c+1) ∧ q = c + 2*h*k

theorem column_row_unique {w c c' k k' : ℕ} (hc : c < w) (hc' : c' < w)
    (e : c + w*k = c' + w*k') : c = c' ∧ k = k' := by
  have h1 := congrArg (· % w) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h1
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < w) (by omega)⟩

/-- If `f` and `g` are nondecreasing and `f` starts and ends weakly below `g` but exceeds it
in between, then the two staircases have a common row in two different columns. This is property (O), applied at the
first crossing found before `m` and at one found after it. -/
theorem two_crossings {f g : ℕ → ℕ} {a m e : ℕ} (ham : a  ≤  m) (hme : m  ≤  e)
    (hf : ∀ c, a  ≤  c → c < e → f c  ≤  f (c+1)) (hg : ∀ c, a  ≤  c → c < e → g c  ≤  g (c+1))
    (ha : f a  ≤  g a) (hm : g m < f m) (he : f e  ≤  g e) :
    ∃ c c' k k', a  ≤  c ∧ c < c' ∧ c' < e ∧
      (f c  ≤  k ∧ k  ≤  f (c+1) ∧ g c  ≤  k ∧ k  ≤  g (c+1)) ∧
      (f c'  ≤  k' ∧ k'  ≤  f (c'+1) ∧ g c'  ≤  k' ∧ k'  ≤  g (c'+1)) := by
  have up : ∀ d, g (a+d) < f (a+d) → ∃ c, a  ≤  c ∧ c < a+d ∧ f c  ≤  g c ∧ g (c+1) < f (c+1) := by
    intro d
    induction d with
    | zero => intro h; exact absurd ha (not_le.mpr h)
    | succ d ih =>
      intro h
      by_cases h' : g (a+d) < f (a+d)
      · obtain ⟨c, h1, h2, h3⟩ := ih h'
        exact ⟨c, h1, by omega, h3⟩
      · exact ⟨a+d, by omega, by omega, not_lt.mp h', h⟩
  have down : ∀ d, f (m+d)  ≤  g (m+d) → ∃ c, m  ≤  c ∧ c < m+d ∧ g c < f c ∧ f (c+1)  ≤  g (c+1) := by
    intro d
    induction d with
    | zero => intro h; exact absurd h (not_le.mpr hm)
    | succ d ih =>
      intro h
      by_cases h' : f (m+d)  ≤  g (m+d)
      · obtain ⟨c, h1, h2, h3⟩ := ih h'
        exact ⟨c, h1, by omega, h3⟩
      · exact ⟨m+d, by omega, by omega, not_le.mp h', h⟩
  obtain ⟨c, h1, h2, h3, h4⟩ := up (m-a) (by rwa [Nat.add_sub_cancel' ham])
  obtain ⟨c', h5, h6, h7, h8⟩ := down (e-m) (by rwa [Nat.add_sub_cancel' hme])
  have i1 := hf c h1 (by omega)
  have i2 := hg c h1 (by omega)
  have i3 := hf c' (by omega) (by omega)
  have i4 := hg c' (by omega) (by omega)
  exact ⟨c, c', g (c+1), f (c'+1), h1, by omega, by omega, by omega, by omega⟩

/-- An injective self-map of a finite set of naturals that never decreases a value is
the identity. -/
theorem eq_of_injOn_of_le {P : Finset ℕ} {f : ℕ → ℕ} (hmap : ∀ p ∈ P, f p ∈ P)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, f p = f q → p = q) (hle : ∀ p ∈ P, p  ≤  f p) :
    ∀ p ∈ P, f p = p := by
  have himg : P.image f = P :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmap)
      (Finset.card_image_of_injOn (fun p hp q hq e => hinj p hp q hq e)).ge
  have hs := Finset.sum_image (f := fun p : ℕ => p) (fun p hp q hq e => hinj p hp q hq e)
  rw [himg] at hs
  exact fun p hp => ((Finset.sum_eq_sum_iff_of_le hle).mp hs p hp).symm

/-- The same with the opposite inequality. -/
theorem eq_of_injOn_of_ge {P : Finset ℕ} {f : ℕ → ℕ} (hmap : ∀ p ∈ P, f p ∈ P)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, f p = f q → p = q) (hle : ∀ p ∈ P, f p  ≤  p) :
    ∀ p ∈ P, f p = p := by
  have himg : P.image f = P :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmap)
      (Finset.card_image_of_injOn (fun p hp q hq e => hinj p hp q hq e)).ge
  have hs := Finset.sum_image (f := fun p : ℕ => p) (fun p hp q hq e => hinj p hp q hq e)
  rw [himg] at hs
  exact fun p hp => (Finset.sum_eq_sum_iff_of_le hle).mp hs.symm p hp

/-- The number of elements of `P` below `c`. This is `π(c-1)` of the written proof. -/
def rank (P : Finset ℕ) (c : ℕ) : ℕ := (P.filter (· < c)).card

theorem rank_succ (P : Finset ℕ) (c : ℕ) :
    rank P (c+1) = rank P c + if c ∈ P then 1 else 0 := by
  unfold rank
  split_ifs with hc
  · have : P.filter (· < c+1) = insert c (P.filter (· < c)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases e : x = c
        · exact Or.inl e
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hc, by omega⟩
        · exact ⟨h1, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  · congr 1
    ext x; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have : x ≠ c := fun e => hc (e ▸ h1)
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩

theorem mono_between {f : ℕ → ℕ} {a e : ℕ} (hf : ∀ c, a  ≤  c → c < e → f c  ≤  f (c+1))
    {c d : ℕ} (hac : a  ≤  c) (hcd : c  ≤  d) (hde : d  ≤  e) : f c  ≤  f d := by
  induction d, hcd using Nat.le_induction with
  | base => exact le_rfl
  | succ d h ih => exact (ih (by omega)).trans (hf d (by omega) (by omega))

/-- Two staircases with at most one common position do not cross the same boundary in the
same row. The boundaries `c` and `c' = c+2*h*t` are the same boundary of the table, and row
`F' c'` counted from `c'` is row `F' c'+t` counted from `c`. This is the injectivity in (B). -/
theorem boundary_rows_ne {h : ℕ} {F F' : ℕ → ℕ} {a a' G G' c c' t : ℕ}
    (hF : ∀ c, a  ≤  c → c  ≤  a+G → F c  ≤  F (c+1))
    (hF' : ∀ c, a'  ≤  c → c  ≤  a'+G' → F' c  ≤  F' (c+1))
    (hu : ∀ q q', Occupies h F a G q → Occupies h F' a' G' q →
      Occupies h F a G q' → Occupies h F' a' G' q' → q = q')
    (h1 : a < c) (h2 : c  ≤  a+G) (h3 : a' < c') (h4 : c'  ≤  a'+G')
    (hc : c' = c + 2*h*t) : F c ≠ F' c' + t := by
  intro e
  obtain ⟨d, rfl⟩ : ∃ d, c = d+1 := ⟨c-1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', c' = d'+1 := ⟨c'-1, by omega⟩
  have i1 := hF d (by omega) (by omega)
  have i2 := hF (d+1) (by omega) (by omega)
  have i3 := hF' d' (by omega) (by omega)
  have i4 := hF' (d'+1) (by omega) (by omega)
  have e1 : d + 2*h*F (d+1) = d' + 2*h*F' (d'+1) := by
    rw [e, Nat.mul_add]; omega
  have := hu (d + 2*h*F (d+1)) (d+1 + 2*h*F (d+1))
    ⟨d, _, by omega, by omega, i1, le_rfl, rfl⟩
    ⟨d', _, by omega, by omega, i3, le_rfl, e1⟩
    ⟨d+1, _, by omega, by omega, le_rfl, i2, rfl⟩
    ⟨d'+1, _, by omega, by omega, le_rfl, i4, by omega⟩
  omega

/-- Steps 6 to 8 of the written proof as a statement about staircases. The staircase `β`
belongs to the vertex `b`; for `α` in `P` or in `P+h`, the staircase `F α` belongs to the
vertex with first position `α`. It is impossible that any two of these staircases have exactly
one common position: those of the two smallest elements of `P` would have two. -/
theorem no_staircase_system {h : ℕ} (hh : 4  ≤  h) (P : Finset ℕ) (hP : ∀ p ∈ P, p < h)
    (hcard : P.card = h-2) (β : ℕ → ℕ) (F : ℕ → ℕ → ℕ)
    (hβ0 : β 0 = 0) (hβh : β h = h-2) (hβ : ∀ c, c < h → β c  ≤  β (c+1))
    (hF0 : ∀ α, (α ∈ P ∨ ∃ p ∈ P, α = p+h) → F α α = 0)
    (hFh : ∀ α, (α ∈ P ∨ ∃ p ∈ P, α = p+h) → F α (α+h+1) = h-3)
    (hF : ∀ α, (α ∈ P ∨ ∃ p ∈ P, α = p+h) → ∀ c, α  ≤  c → c  ≤  α+h → F α c  ≤  F α (c+1))
    (hMb : ∀ α, (α ∈ P ∨ ∃ p ∈ P, α = p+h) →
      ∃! q, Occupies h β 0 (h-1) q ∧ Occupies h (F α) α h q)
    (hM : ∀ α α', (α ∈ P ∨ ∃ p ∈ P, α = p+h) → (α' ∈ P ∨ ∃ p ∈ P, α' = p+h) → α ≠ α' →
      ∃! q, Occupies h (F α) α h q ∧ Occupies h (F α') α' h q) : False := by
  have hβ' : ∀ c, 0  ≤  c → c  ≤  0+(h-1) → β c  ≤  β (c+1) := fun c _ hc => hβ c (by omega)
  have inX : ∀ p ∈ P, (p ∈ P ∨ ∃ p' ∈ P, p = p'+h) := fun p hp => Or.inl hp
  have inY : ∀ p ∈ P, (p+h ∈ P ∨ ∃ p' ∈ P, p+h = p'+h) := fun p hp => Or.inr ⟨p, hp, rfl⟩
  have uβ : ∀ α, (α ∈ P ∨ ∃ p ∈ P, α = p+h) → ∀ q q', Occupies h β 0 (h-1) q →
      Occupies h (F α) α h q → Occupies h β 0 (h-1) q' → Occupies h (F α) α h q' → q = q' :=
    fun α hα q q' h1 h2 h3 h4 => (hMb α hα).unique ⟨h1, h2⟩ ⟨h3, h4⟩
  have uF : ∀ α α', (α ∈ P ∨ ∃ p ∈ P, α = p+h) → (α' ∈ P ∨ ∃ p ∈ P, α' = p+h) → α ≠ α' →
      ∀ q q', Occupies h (F α) α h q → Occupies h (F α') α' h q →
      Occupies h (F α) α h q' → Occupies h (F α') α' h q' → q = q' :=
    fun α α' hα hα' hne q q' h1 h2 h3 h4 => (hM α α' hα hα' hne).unique ⟨h1, h2⟩ ⟨h3, h4⟩
  -- the rows of the wrapped vertices at the left boundaries
  let Y : ℕ → ℕ → ℕ := fun p c => F (p+h) (c+2*h) + 1
  have hYend : ∀ p ∈ P, Y p (p+1) = h-2 := by
    intro p hp
    have := hFh (p+h) (inY p hp)
    change F (p+h) (p+1+2*h) + 1 = _
    rw [show p+1+2*h = p+h+h+1 by omega, this]; omega
  have hYmono : ∀ p ∈ P, ∀ c, 0  ≤  c → c < p+1 → Y p c  ≤  Y p (c+1) := by
    intro p hp c _ hc
    have := hP p hp
    have := hF (p+h) (inY p hp) (c+2*h) (by omega) (by omega)
    change _ + 1  ≤  F (p+h) (c+1+2*h) + 1
    rw [show c+1+2*h = c+2*h+1 by omega]; omega
  have hXmono : ∀ p ∈ P, ∀ c, p  ≤  c → c < p+h+1 → F p c  ≤  F p (c+1) :=
    fun p hp c h1 h2 => hF p (inX p hp) c h1 (by omega)
  have hβle : ∀ c, c  ≤  h → β c  ≤  h-2 := fun c hc =>
    hβh ▸ mono_between (a := 0) (fun c _ => hβ c) (Nat.zero_le c) hc le_rfl
  have hXle : ∀ p ∈ P, ∀ c, p  ≤  c → c  ≤  p+h+1 → F p c  ≤  h-3 := fun p hp c h1 h2 =>
    hFh p (inX p hp) ▸ mono_between (hXmono p hp) h1 h2 le_rfl
  have hYle : ∀ p ∈ P, ∀ c, c  ≤  p+1 → Y p c  ≤  h-2 := fun p hp c h2 =>
    hYend p hp ▸ mono_between (hYmono p hp) (Nat.zero_le c) h2 le_rfl
  -- translation of positions of a wrapped vertex to the left columns
  have occY : ∀ p, p < h → ∀ c k, c  ≤  p → Y p c  ≤  k → k  ≤  Y p (c+1) →
      Occupies h (F (p+h)) (p+h) h (c + 2*h*k) := by
    intro p hp c k h1 h2 h3
    change F (p+h) (c+2*h) + 1  ≤  k at h2
    change k  ≤  F (p+h) (c+1+2*h) + 1 at h3
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    refine ⟨c+2*h, j, by omega, by omega, by omega, ?_, by ring⟩
    rw [show c+2*h+1 = c+1+2*h by omega]; omega
  -- (B): distinct rows at the left boundaries
  have dXb : ∀ p ∈ P, ∀ c, p < c → c  ≤  h → F p c ≠ β c := by
    intro p hp c h1 h2 e
    by_cases hc : c = h
    · subst hc
      have := hXle p hp c h1.le (by omega)
      omega
    · exact boundary_rows_ne (t := 0) hβ' (hF p (inX p hp)) (uβ p (inX p hp)) (by omega)
        (by omega) h1 (by omega) (by simp) e.symm
  have dYb : ∀ p ∈ P, ∀ c, c  ≤  p → Y p c ≠ β c := by
    intro p hp c h1 e
    have := hP p hp
    by_cases hc : c = 0
    · subst hc
      change F (p+h) _ + 1 = _ at e
      omega
    · exact boundary_rows_ne (t := 1) hβ' (hF (p+h) (inY p hp)) (uβ (p+h) (inY p hp))
        (c := c) (c' := c+2*h) (by omega) (by omega) (by omega) (by omega) (by omega) e.symm
  have dXX : ∀ p ∈ P, ∀ p' ∈ P, ∀ c, p < c → p' < c → c  ≤  h → F p c = F p' c → p = p' := by
    intro p hp p' hp' c h1 h2 h3 e
    by_contra hne
    exact boundary_rows_ne (t := 0) (hF p (inX p hp)) (hF p' (inX p' hp'))
      (uF p p' (inX p hp) (inX p' hp') hne) h1 (by omega) h2 (by omega) (by simp) e
  have dYY : ∀ p ∈ P, ∀ p' ∈ P, ∀ c, c  ≤  p → c  ≤  p' → Y p c = Y p' c → p = p' := by
    intro p hp p' hp' c h1 h2 e
    have := hP p hp
    have := hP p' hp'
    by_contra hne
    have e' : F (p+h) (c+2*h) = F (p'+h) (c+2*h) + 0 := by
      change F (p+h) (c+2*h) + 1 = F (p'+h) (c+2*h) + 1 at e
      omega
    exact boundary_rows_ne (t := 0) (hF _ (inY p hp)) (hF _ (inY p' hp'))
      (uF _ _ (inY p hp) (inY p' hp') (by omega)) (by omega) (by omega) (by omega) (by omega)
      (by simp) e'
  -- Lemma 6
  have ltX : ∀ p ∈ P, ∀ c, p < c → c  ≤  h → F p c < β c := by
    intro p hp c h1 h2
    by_contra hcon
    have hlt : β c < F p c := lt_of_le_of_ne (not_lt.mp hcon) (dXb p hp c h1 h2).symm
    have hph := hP p hp
    have hend : F p h  ≤  β h := by
      have := hXle p hp h hph.le (by omega)
      omega
    obtain ⟨d, d', k, k', g1, g2, g3, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ :=
      two_crossings h1.le h2 (fun c hc hc' => hXmono p hp c hc (by omega))
        (fun c _ hc' => hβ c hc') (by rw [hF0 p (inX p hp)]; exact Nat.zero_le _) hlt hend
    have e := uβ p (inX p hp) (d+2*h*k) (d'+2*h*k')
      ⟨d, k, by omega, by omega, a3, a4, rfl⟩ ⟨d, k, g1, by omega, a1, a2, rfl⟩
      ⟨d', k', by omega, by omega, b3, b4, rfl⟩ ⟨d', k', by omega, by omega, b1, b2, rfl⟩
    have := (column_row_unique (by omega) (by omega) e).1
    omega
  have gtY : ∀ p ∈ P, ∀ c, c  ≤  p → β c < Y p c := by
    intro p hp c h1
    by_contra hcon
    have hlt : Y p c < β c := lt_of_le_of_ne (not_lt.mp hcon) (dYb p hp c h1)
    have hph := hP p hp
    obtain ⟨d, d', k, k', g1, g2, g3, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ :=
      two_crossings (Nat.zero_le c) (show c  ≤  p+1 by omega)
        (fun c _ hc' => hβ c (by omega)) (hYmono p hp)
        (by rw [hβ0]; exact Nat.zero_le _) hlt (by rw [hYend p hp]; exact hβle _ (by omega))
    have e := uβ (p+h) (inY p hp) (d+2*h*k) (d'+2*h*k')
      ⟨d, k, by omega, by omega, a1, a2, rfl⟩ (occY p hph d k (by omega) a3 a4)
      ⟨d', k', by omega, by omega, b1, b2, rfl⟩ (occY p hph d' k' (by omega) b3 b4)
    have := (column_row_unique (by omega) (by omega) e).1
    omega
  have βrank : ∀ c, c  ≤  h → β c = rank P c := by
    intro c hc
    have h1 : rank P c  ≤  β c := by
      have := Finset.card_le_card_of_injOn (s := P.filter (· < c)) (t := Finset.range (β c))
        (fun p => F p c)
        (fun p hp => by
          have hp := Finset.mem_filter.mp hp
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (ltX p hp.1 c hp.2 hc)))
        (fun p hp p' hp' e => by
          have hp := Finset.mem_filter.mp hp
          have hp' := Finset.mem_filter.mp hp'
          exact dXX p hp.1 p' hp'.1 c hp.2 hp'.2 hc e)
      simpa [rank] using this
    have h2 : (P.filter (fun p => ¬ p < c)).card  ≤  h-2-β c := by
      have := Finset.card_le_card_of_injOn (s := P.filter (fun p => ¬ p < c))
        (t := Finset.Ioc (β c) (h-2)) (fun p => Y p c)
        (fun p hp => by
          have hp := Finset.mem_filter.mp hp
          exact Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨gtY p hp.1 c (not_lt.mp hp.2),
            hYle p hp.1 c (by omega)⟩))
        (fun p hp p' hp' e => by
          have hp := Finset.mem_filter.mp hp
          have hp' := Finset.mem_filter.mp hp'
          exact dYY p hp.1 p' hp'.1 c (not_lt.mp hp.2) (not_lt.mp hp'.2) e)
      simpa using this
    have h3 := Finset.card_filter_add_card_filter_not (s := P) (p := (· < c))
    have h4 := hβle c hc
    unfold rank at h1 ⊢
    omega
  -- Lemma 7(1) for the unwrapped vertices
  have meetX : ∀ p, ∃ c, p ∈ P → c ∈ P ∧ p  ≤  c ∧ F p (c+1) = rank P c := by
    intro p
    by_cases hp : p ∈ P
    swap
    · exact ⟨0, fun h => absurd h hp⟩
    have hph := hP p hp
    obtain ⟨q, ⟨⟨c, k, _, h1, h2, h3, rfl⟩, ⟨c', k', h4, h5, h6, h7, e⟩⟩, _⟩ := hMb p (inX p hp)
    obtain ⟨rfl, rfl⟩ := column_row_unique (by omega) (by omega) e
    refine ⟨c, fun _ => ?_⟩
    have i1 := ltX p hp (c+1) (by omega) (by omega)
    rw [βrank (c+1) (by omega), rank_succ] at i1
    rw [βrank c (by omega)] at h2
    split_ifs at i1 with hc
    · exact ⟨hc, h4, by omega⟩
    · omega
  choose mx hmx using meetX
  have mxid := eq_of_injOn_of_le (P := P) (f := mx) (fun p hp => (hmx p hp).1)
    (fun p hp p' hp' e => by
      obtain ⟨h1, h2, h3⟩ := hmx p hp
      obtain ⟨_, h5, h6⟩ := hmx p' hp'
      have := hP _ h1
      rw [← e] at h5 h6
      exact dXX p hp p' hp' (mx p + 1) (by omega) (by omega) (by omega) (h3.trans h6.symm))
    (fun p hp => (hmx p hp).2.1)
  have X1 : ∀ p ∈ P, F p (p+1) = rank P p := fun p hp => by
    have := (hmx p hp).2.2
    rwa [mxid p hp] at this
  -- Lemma 7(1) for the wrapped vertices
  have meetY : ∀ p, ∃ c, p ∈ P → c ∈ P ∧ c  ≤  p ∧ Y p c = rank P c + 1 := by
    intro p
    by_cases hp : p ∈ P
    swap
    · exact ⟨0, fun h => absurd h hp⟩
    have hph := hP p hp
    obtain ⟨q, ⟨⟨c, k, _, h1, h2, h3, rfl⟩, ⟨c', k', h4, h5, h6, h7, e⟩⟩, _⟩ :=
      hMb (p+h) (inY p hp)
    have hc' : 2*h  ≤  c' := by
      by_contra hlt
      have := (column_row_unique (w := 2*h) (by omega) (by omega) e).1
      omega
    obtain ⟨d, rfl⟩ : ∃ d, c' = d+2*h := ⟨c'-2*h, by omega⟩
    obtain ⟨rfl, rfl⟩ := column_row_unique (w := 2*h) (k' := k'+1) (c' := d) (by omega) (by omega)
      (e.trans (by ring))
    refine ⟨c, fun _ => ?_⟩
    have i1 := gtY p hp c (by omega)
    have i2 : Y p c  ≤  k'+1 := by change F _ _ + 1  ≤  _; omega
    rw [βrank c (by omega)] at i1
    rw [βrank (c+1) (by omega), rank_succ] at h3
    split_ifs at h3 with hc
    · exact ⟨hc, by omega, by omega⟩
    · omega
  choose my hmy using meetY
  have myid := eq_of_injOn_of_ge (P := P) (f := my) (fun p hp => (hmy p hp).1)
    (fun p hp p' hp' e => by
      obtain ⟨h1, h2, h3⟩ := hmy p hp
      obtain ⟨_, h5, h6⟩ := hmy p' hp'
      rw [← e] at h5 h6
      exact dYY p hp p' hp' (my p) h2 h5 (h3.trans h6.symm))
    (fun p hp => (hmy p hp).2.1)
  have Y1 : ∀ p ∈ P, Y p p = rank P p + 1 := fun p hp => by
    have := (hmy p hp).2.2
    rwa [myid p hp] at this
  -- Lemma 7(2)
  have X2 : ∀ p ∈ P, F p (p+h) = rank P p := by
    intro p hp
    have hph := hP p hp
    obtain ⟨q, ⟨⟨c, k, h0, h1, h2, h3, rfl⟩, ⟨c', k', h4, h5, h6, h7, e⟩⟩, _⟩ :=
      hM p (p+h) (inX p hp) (inY p hp) (by omega)
    have x1 := X1 p hp
    have y1 : F (p+h) (p+2*h) + 1 = rank P p + 1 := Y1 p hp
    have x2 := mono_between (hXmono p hp) (show p  ≤  p+1 by omega)
      (show p+1  ≤  p+h by omega) (by omega)
    by_cases hc' : 2*h  ≤  c'
    · obtain ⟨d, rfl⟩ : ∃ d, c' = d+2*h := ⟨c'-2*h, by omega⟩
      obtain ⟨rfl, rfl⟩ := column_row_unique (w := 2*h) (k' := k'+1) (c' := d) (by omega)
        (by omega) (e.trans (by ring))
      obtain rfl : c = p := by omega
      omega
    · obtain ⟨rfl, rfl⟩ := column_row_unique (w := 2*h) (by omega) (by omega) e
      obtain rfl : c = p+h := by omega
      have := mono_between (f := F (p+h)) (a := p+h) (e := p+h+h+1)
        (fun c h1 h2 => hF (p+h) (inY p hp) c h1 (by omega)) (show p+h  ≤  p+h+1 by omega)
        (show p+h+1  ≤  p+2*h by omega) (by omega)
      omega
  have Xmid : ∀ p ∈ P, ∀ c, p+1  ≤  c → c  ≤  p+h → F p c = rank P p := by
    intro p hp c h1 h2
    have i1 := mono_between (hXmono p hp) (show p  ≤  p+1 by omega) h1 (by omega)
    have i2 := mono_between (hXmono p hp) (show p  ≤  c by omega) h2 (by omega)
    rw [X1 p hp] at i1
    rw [X2 p hp] at i2
    omega
  -- Step 8
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  let a := P.min' hne
  have ha : a ∈ P := P.min'_mem hne
  have hne' : (P.erase a).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ha]; omega)
  let d := (P.erase a).min' hne'
  have hd' : d ∈ P.erase a := (P.erase a).min'_mem hne'
  have hd : d ∈ P := Finset.mem_of_mem_erase hd'
  have had : a < d := lt_of_le_of_ne (P.min'_le d hd) (Finset.ne_of_mem_erase hd').symm
  have ra : rank P a = 0 := by
    unfold rank
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x hx => not_lt.mpr (P.min'_le x hx)
  have rd : rank P d = 1 := by
    unfold rank
    rw [Finset.card_eq_one]
    refine ⟨a, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨ha, had⟩, ?_⟩⟩
    intro x hx
    obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
    by_contra hxa
    exact absurd ((P.erase a).min'_le x (Finset.mem_erase.mpr ⟨hxa, hx⟩)) (not_le.mpr hlt)
  have hdh := hP d hd
  have e := uF a d (inX a ha) (inX d hd) had.ne (d+2*h*0) (a+h+2*h*1)
    ⟨d, 0, by omega, by omega, by rw [Xmid a ha d (by omega) (by omega), ra], Nat.zero_le _, rfl⟩
    ⟨d, 0, le_rfl, by omega, by rw [hF0 d (inX d hd)], Nat.zero_le _, rfl⟩
    ⟨a+h, 1, by omega, by omega, by rw [X2 a ha, ra]; omega, by
      rw [hFh a (inX a ha)]; omega, rfl⟩
    ⟨a+h, 1, by omega, by omega, by rw [Xmid d hd (a+h) (by omega) (by omega), rd], by
      rw [Xmid d hd (a+h+1) (by omega) (by omega), rd], rfl⟩
  have := (column_row_unique (w := 2*h) (by omega) (by omega) e).1
  omega

/-! ## The staircases of the actual edge order -/

open CircularCompleteMinusEdge

section Order

variable {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} [Fintype (graph u v).edgeSet] {h : ℕ} [NeZero (2*h-1)]
    {C : ProperColoring (graph u v) (2*h-1)}

omit [Fintype V] in
/-- Property (M) for two normal vertices whose positions form staircases. -/
theorem unique_common_position (L : LinearEdgeOrder C) {x y : V} (hxu : x ≠ u) (hxv : x ≠ v)
    (hxy : x ≠ y) {F F' : ℕ → ℕ} {a a' G G' : ℕ}
    (hx : ∀ q, (∃ s, x ∈ L.verticesAt s ∧ s.val = q) ↔ Occupies h F a G q)
    (hy : ∀ q, (∃ s, y ∈ L.verticesAt s ∧ s.val = q) ↔ Occupies h F' a' G' q) :
    ∃! q, Occupies h F a G q ∧ Occupies h F' a' G' q := by
  obtain ⟨i, ⟨h1, h2⟩, hu⟩ :=
    (L.adj_iff_unique_common_position hxy).mp ((graph_adj_normal hxu hxv).mpr hxy)
  refine ⟨i.val, ⟨(hx _).mp ⟨i, h1, rfl⟩, (hy _).mp ⟨i, h2, rfl⟩⟩, ?_⟩
  rintro q ⟨h3, h4⟩
  obtain ⟨s, hs, rfl⟩ := (hx q).mpr h3
  obtain ⟨t, ht, e⟩ := (hy _).mpr h4
  obtain rfl : t = s := Fin.ext e
  exact congrArg Fin.val (hu t ⟨hs, ht⟩)

/-- Lemma 5(1) and the description of the positions in Lemma 5(3) of the written proof, with the
row intervals of each normal vertex written as one staircase function. For `x = b`
there are `h` columns and the last row is `h-2`; for the other normal vertices there are `h+1`
columns and the last value is `h-3`. -/
theorem normal_staircases (L : LinearEdgeOrder C) (huv : u ≠ v) (hh : 4  ≤  h)
    (hV : Fintype.card V = 2*h-1) :
    ∃ b : V, b ≠ u ∧ b ≠ v ∧ ∃ S : Fin (2*h) → Prop,
      (∀ s : Fin (Fintype.card (graph u v).edgeSet),
         S ⟨s.val%(2*h),Nat.mod_lt _ (by omega)⟩ ↔ u ∈ L.verticesAt s ∨ v ∈ L.verticesAt s) ∧
      Nat.card {c : Fin (2*h) // S c ∧ c.val < h}=2 ∧
      Nat.card {c : Fin (2*h) // S c ∧ h ≤ c.val}=2 ∧
      (∀ c : Fin (2*h), S c ↔ S (tableHalfShift (by omega : 0 < h) c)) ∧
      ∀ x : V, x ≠ u → x ≠ v → ∃ (α : ℕ) (F : ℕ → ℕ),
        α < 2*h ∧ (x = b → α = 0) ∧ F α = 0 ∧
        (∃ s, x ∈ L.verticesAt s ∧ s.val = α) ∧ (∀ s, x ∈ L.verticesAt s → α  ≤  s.val) ∧
        (x = b → F h = h-2) ∧ (x ≠ b → F (α+h+1) = h-3) ∧
        (∀ c, α  ≤  c → c  ≤  α + (if x = b then h-1 else h) → F c  ≤  F (c+1)) ∧
        ∀ q, (∃ s, x ∈ L.verticesAt s ∧ s.val = q) ↔
          Occupies h F α (if x = b then h-1 else h) q := by
  classical
  obtain ⟨b, hbu, hbv, hb, S, hS, hSL, hSR, hShift, hT⟩ :=
    actual_normal_occurrence_intervals L huv hh hV
  obtain ⟨b', _, _, hb', _, _, _, _, hR⟩ := actual_deleted_edge_run_rigidity L huv hh hV
  have hbb : b = b' := by
    by_contra hne
    obtain ⟨p, _, _, _, _, _, hp⟩ := hR b hbu hbv
    have := (hp hne).1
    omega
  refine ⟨b, hbu, hbv, S, hS, hSL, hSR, hShift, fun x hxu hxv => ?_⟩
  have hrun : x ≠ b → L.runCount x = h-2 := by
    intro hne
    obtain ⟨p, _, _, _, _, _, hp⟩ := hR x hxu hxv
    exact (hp (hbb ▸ hne)).1
  have hmem : ∀ s, s ∈ L.incidentPositions x ↔ x ∈ L.verticesAt s := fun s =>
    (L.mem_incidentPositions _ _).trans (L.mem_verticesAt _ _).symm
  have hTx := hT x hxu hxv
  dsimp only at hTx
  generalize hG : (if x = b then h-1 else h) = G at hTx ⊢
  obtain ⟨α, lo, hi, h1, h2, ⟨s₀, hs₀, e₀⟩, h4, h5, h6, h7, h8, h9, _, _⟩ := hTx
  let F : ℕ → ℕ := fun c => if c  ≤  α+G then lo (c-α) else hi G
  have Flo : ∀ g  ≤  G, F (α+g) = lo g := by
    intro g hg
    change (if α+g  ≤  α+G then lo (α+g-α) else hi G) = _
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  have Fhi : ∀ g  ≤  G, F (α+g+1) = hi g := by
    intro g hg
    by_cases e : g = G
    · subst e
      change (if α+g+1  ≤  α+g then _ else hi g) = _
      rw [if_neg (by omega)]
    · rw [h8 g (by omega)]
      exact Flo (g+1) (by omega)
  refine ⟨α, F, h1, h2, (Flo 0 (Nat.zero_le _)).trans h5, ⟨s₀, (hmem _).mp hs₀, e₀⟩,
    fun s hs => h4 s ((hmem s).mpr hs), ?_, ?_, ?_, ?_⟩
  · intro e
    have hG' : G = h-1 := by rw [← hG, if_pos e]
    have := Fhi G le_rfl
    rw [h6, h2 e, hG', show 0+(h-1)+1 = h by omega, e, hb] at this
    omega
  · intro e
    have hG' : G = h := by rw [← hG, if_neg e]
    have := Fhi G le_rfl
    rw [h6, hG', hrun e] at this
    omega
  · intro c hc hc'
    obtain ⟨g, rfl⟩ : ∃ g, c = α+g := ⟨c-α, by omega⟩
    rw [Flo g (by omega), Fhi g (by omega)]
    exact h7 g (by omega)
  · intro q
    constructor
    · rintro ⟨s, hs, e⟩
      obtain ⟨g, k, i1, i2, i3, i4⟩ := (h9 q).mp ⟨s, (hmem s).mpr hs, e⟩
      exact ⟨α+g, k, by omega, by omega, by rwa [Flo g i1], by rwa [Fhi g i1], i4⟩
    · rintro ⟨c, k, i1, i2, i3, i4, i5⟩
      obtain ⟨g, rfl⟩ : ∃ g, c = α+g := ⟨c-α, by omega⟩
      rw [Flo g (by omega)] at i3
      rw [Fhi g (by omega)] at i4
      obtain ⟨s, hs, e⟩ := (h9 q).mpr ⟨g, k, by omega, i3, i4, i5⟩
      exact ⟨s, (hmem s).mp hs, e⟩

/-- Steps 4 to 8 of the written proof: the edges of the complete graph on `2*h-1  ≥  7` vertices
with one edge removed have no order as in Lemma 3. -/
theorem no_linearEdgeOrder (L : LinearEdgeOrder C) (huv : u ≠ v) (hh : 4  ≤  h)
    (hV : Fintype.card V = 2*h-1) : False := by
  classical
  obtain ⟨b, hbu, hbv, S, hS, hSL, hSR, hShift, hT⟩ := normal_staircases L huv hh hV
  obtain ⟨_, _, _, _, _, _, hU, hW, _⟩ := actual_deleted_edge_run_rigidity L huv hh hV
  have hT' : ∀ x : V, ∃ (α : ℕ) (F : ℕ → ℕ), x ≠ u → x ≠ v →
        α < 2*h ∧ (x = b → α = 0) ∧ F α = 0 ∧
        (∃ s, x ∈ L.verticesAt s ∧ s.val = α) ∧ (∀ s, x ∈ L.verticesAt s → α  ≤  s.val) ∧
        (x = b → F h = h-2) ∧ (x ≠ b → F (α+h+1) = h-3) ∧
        (∀ c, α  ≤  c → c  ≤  α + (if x = b then h-1 else h) → F c  ≤  F (c+1)) ∧
        ∀ q, (∃ s, x ∈ L.verticesAt s ∧ s.val = q) ↔
          Occupies h F α (if x = b then h-1 else h) q := by
    intro x
    by_cases hx : x ≠ u ∧ x ≠ v
    · obtain ⟨α, F, hF⟩ := hT x hx.1 hx.2
      exact ⟨α, F, fun _ _ => hF⟩
    · exact ⟨0, fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
  choose α F hF using hT'
  have hb₀ : ∀ i : Fin (Fintype.card (graph u v).edgeSet), i.val = 0 → b ∈ L.verticesAt i := by
    intro i hi
    obtain ⟨_, h2, _, ⟨s, hs, e⟩, _⟩ := hF b hbu hbv
    obtain rfl : s = i := Fin.ext (by rw [e, h2 rfl, hi])
    exact hs
  -- each nonspecial column is the first position of a normal vertex other than `b`
  let X := {x : V // x ≠ u ∧ x ≠ v ∧ x ≠ b}
  have hstart : ∀ x : X, ∃ i : Fin (Fintype.card (graph u v).edgeSet),
      i.val = α x.val ∧ x.val ∈ L.runStartsAt i := by
    intro x
    obtain ⟨_, _, _, ⟨s, hs, e⟩, h5, _⟩ := hF x.val x.property.1 x.property.2.1
    refine ⟨s, e, (L.mem_runStartsAt_iff _ _).mpr ⟨hs, fun j hj hx => ?_⟩⟩
    have := h5 j hx
    omega
  have hlt : ∀ x : X, α x.val < 2*h := fun x => (hF x.val x.property.1 x.property.2.1).1
  have hns : ∀ x : X, ¬ S ⟨α x.val, hlt x⟩ := by
    intro x hSx
    obtain ⟨i, e, hi⟩ := hstart x
    have he : (⟨i.val%(2*h), Nat.mod_lt _ (by omega)⟩ : Fin (2*h)) = ⟨α x.val, hlt x⟩ :=
      Fin.ext (by change i.val % (2*h) = _; rw [e, Nat.mod_eq_of_lt (hlt x)])
    rcases (hS i).mp (he ▸ hSx) with h' | h'
    · exact L.nonendpoint_first_pos_not_special i x.property.2.2 x.property.1 hbu hi (hb₀ i) hU h'
    · exact L.nonendpoint_first_pos_not_special i x.property.2.2 x.property.2.1 hbv hi (hb₀ i) hW h'
  let f : X → {c : Fin (2*h) // ¬ S c} := fun x => ⟨⟨α x.val, hlt x⟩, hns x⟩
  have hf : Function.Injective f := by
    intro x y e
    have e' : α x.val = α y.val := congrArg (fun c : {c : Fin (2*h) // ¬ S c} => c.val.val) e
    obtain ⟨i, ei, hi⟩ := hstart x
    obtain ⟨j, ej, hj⟩ := hstart y
    obtain rfl : i = j := Fin.ext (by omega)
    exact Subtype.ext (L.first_positions_of_nonendpoint_distinct i hi hj
      x.property.2.2 y.property.2.2 (hb₀ i))
  have cL : (Finset.univ.filter fun c : Fin (2*h) => S c ∧ c.val < h).card = 2 := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hSL
  have cR : (Finset.univ.filter fun c : Fin (2*h) => S c ∧ h  ≤  c.val).card = 2 := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hSR
  have cS : Fintype.card {c : Fin (2*h) // S c} = 4 := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter S)
      (p := fun a : Fin (2*h) => a.val < h)
    simp only [Finset.filter_filter, not_lt] at this
    rw [cL, cR] at this
    rw [Fintype.card_subtype]
    exact this.symm
  have cX : Fintype.card X = 2*h-1-3 := by
    have e : (Finset.univ.filter fun x : V => x ≠ u ∧ x ≠ v ∧ x ≠ b) =
        ((Finset.univ.erase u).erase v).erase b := by
      ext x; simp [and_comm, and_assoc]
    rw [Fintype.card_subtype, e, Finset.card_erase_of_mem (by simp [hbu, hbv]),
      Finset.card_erase_of_mem (by simp [huv.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hV]
    omega
  have hfb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [Fintype.card_subtype_compl S, cS, Fintype.card_fin, cX]; omega⟩
  -- the nonspecial columns of the left half
  let P : Finset ℕ := (Finset.range h).filter fun p => ∃ hp : p < 2*h, ¬ S ⟨p, hp⟩
  have hPlt : ∀ p ∈ P, p < h := fun p hp => Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  have hPcard : P.card = h-2 := by
    have e : (Finset.range h).filter (fun p => ¬ ∃ hp : p < 2*h, ¬ S ⟨p, hp⟩) =
        (Finset.univ.filter fun c : Fin (2*h) => S c ∧ c.val < h).map Fin.valEmbedding := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨p, by omega⟩, ⟨not_not.mp fun h3 => h2 ⟨by omega, h3⟩, h1⟩, rfl⟩
      · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
        exact ⟨h2, fun ⟨_, h3⟩ => h3 h1⟩
    have := Finset.card_filter_add_card_filter_not (s := Finset.range h)
      (p := fun p => ∃ hp : p < 2*h, ¬ S ⟨p, hp⟩)
    rw [e, Finset.card_map, cL, Finset.card_range] at this
    change P.card + 2 = h at this
    omega
  have hex : ∀ a : ℕ, ∃ x : V, (a ∈ P ∨ ∃ p ∈ P, a = p+h) →
      x ≠ u ∧ x ≠ v ∧ x ≠ b ∧ α x = a := by
    intro a
    by_cases ha : a ∈ P ∨ ∃ p ∈ P, a = p+h
    swap
    · exact ⟨b, fun h' => absurd h' ha⟩
    have hns' : ∃ ha' : a < 2*h, ¬ S ⟨a, ha'⟩ := by
      rcases ha with ha | ⟨p, hp, rfl⟩
      · exact (Finset.mem_filter.mp ha).2
      · obtain ⟨hp', hSp⟩ := (Finset.mem_filter.mp hp).2
        have hph := hPlt p hp
        refine ⟨by omega, fun h' => hSp ((hShift _).mpr ?_)⟩
        convert h' using 1
        exact Fin.ext (Nat.mod_eq_of_lt (by omega : p+h < 2*h))
    obtain ⟨ha', hns'⟩ := hns'
    obtain ⟨x, hx⟩ := hfb.2 ⟨⟨a, ha'⟩, hns'⟩
    exact ⟨x.val, fun _ => ⟨x.property.1, x.property.2.1, x.property.2.2,
      congrArg (fun c : {c : Fin (2*h) // ¬ S c} => c.val.val) hx⟩⟩
  choose y hy using hex
  obtain ⟨_, b2, b3, _, _, b6, _, b8, b9⟩ := hF b hbu hbv
  rw [b2 rfl] at b3 b8 b9
  rw [if_pos rfl] at b8 b9
  have hyF : ∀ a, (a ∈ P ∨ ∃ p ∈ P, a = p+h) → F (y a) a = 0 ∧ F (y a) (a+h+1) = h-3 ∧
      (∀ c, a  ≤  c → c  ≤  a+h → F (y a) c  ≤  F (y a) (c+1)) ∧
      ∀ q, (∃ s, y a ∈ L.verticesAt s ∧ s.val = q) ↔ Occupies h (F (y a)) a h q := by
    intro a ha
    obtain ⟨h1, h2, h3, h4⟩ := hy a ha
    obtain ⟨_, _, i3, _, _, _, i7, i8, i9⟩ := hF (y a) h1 h2
    rw [if_neg h3, h4] at i8 i9
    rw [h4] at i3 i7
    exact ⟨i3, i7 h3, i8, i9⟩
  refine no_staircase_system hh P hPlt hPcard (F b) (fun a => F (y a)) b3 (b6 rfl)
    (fun c hc => b8 c (Nat.zero_le c) (by omega)) (fun a ha => (hyF a ha).1)
    (fun a ha => (hyF a ha).2.1) (fun a ha => (hyF a ha).2.2.1) ?_ ?_
  · intro a ha
    exact unique_common_position L hbu hbv (hy a ha).2.2.1.symm b9 (hyF a ha).2.2.2
  · intro a a' ha ha' hne
    refine unique_common_position L (hy a ha).1 (hy a ha).2.1 (fun e => hne ?_)
      (hyF a ha).2.2.2 (hyF a' ha').2.2.2
    rw [← (hy a ha).2.2.2, e, (hy a' ha').2.2.2]

end Order

/-! ## The circular chromatic index -/

/-- No circular edge colouring of radius below `2*h-1` exists. -/
theorem radius_ge {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) {h : ℕ} (hh : 4  ≤  h)
    (hV : Fintype.card V = 2*h-1) {r : ℝ}
    (C : CircularIndex.RealCircularEdgeColoring (graph u v) r) : (2*h-1 : ℝ)  ≤  r := by
  classical
  by_contra hr
  have : NeZero (2*h-1) := ⟨by omega⟩
  have he : Fintype.card (graph u v).edgeSet = (2*h-1)*(h-1)-1 := by
    rw [← Nat.card_eq_fintype_card]
    exact graph_edge_card_parameter u v huv h (by omega) hV
  have hpos : 7*3  ≤  (2*h-1)*(h-1) := Nat.mul_le_mul (by omega) (by omega)
  have : Nonempty (graph u v).edgeSet := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨C', ⟨L⟩⟩ := real_coloring_gives_linear_order (by omega) hV he C (not_le.mp hr)
  exact no_linearEdgeOrder L huv hh hV

/-- **Conjecture 2 of Mazák and Zrubák**, for an arbitrary finite vertex type: for every even
`d  ≥  6`, the complete graph on `d+1` vertices with one edge `uv` removed has circular chromatic
index `d+1`. -/
theorem circularChromaticIndex_graph {V : Type*} [Fintype V] (d : ℕ) (hd : 6  ≤  d) (he : Even d)
    (hV : Fintype.card V = d+1) (u v : V) (huv : u ≠ v) :
    CircularIndex.circularChromaticIndex (graph u v) = (d : ℝ)+1 := by
  obtain ⟨k, rfl⟩ := he
  apply le_antisymm
  · exact_mod_cast circularChromaticIndex_le_card (graph u v) (by omega) hV
  · refine le_csInf ⟨_, exists_real_coloring_card (graph u v) (by omega) hV⟩ ?_
    rintro r ⟨C⟩
    have := radius_ge huv (h := k+1) (by omega) (by omega) C
    push_cast at this ⊢
    linarith

/-! ## The statement with the definitions of the mission

`Colorable`, `circleIndex` and `deleted` restate the definitions of
`integrations/prove2me/Definitions/Def_Prove2MeCircularMinusEdge.lean`. -/

/-- The two definitions of a circular edge colouring agree. The proof is that of
`CirculantBridge.colorable_iff` in
`integrations/mission-proofs/live/circular-index-upper-half-circulants.lean`. -/
theorem colorable_iff {V : Type*} (G : SimpleGraph V) (r : ℝ) :
    Colorable G r ↔ Nonempty (CircularIndex.RealCircularEdgeColoring G r) := by
  constructor
  · rintro ⟨h1, c, hc, hsep⟩
    exact ⟨⟨h1, c, fun e => (hc e).1, fun e => (hc e).2, fun e f hef hv => by
      rw [abs_sub_comm]; exact hsep e f hef hv⟩⟩
  · rintro ⟨C⟩
    exact ⟨C.one_le, C.colors, fun e => ⟨C.nonneg e, C.lt_radius e⟩, fun e f hef hv => by
      rw [abs_sub_comm]; exact C.separated e f hef hv⟩

/-- The two definitions of the index agree. -/
theorem circleIndex_eq {V : Type*} (G : SimpleGraph V) :
    circleIndex G = CircularIndex.circularChromaticIndex G := by
  unfold circleIndex CircularIndex.circularChromaticIndex
  simp only [colorable_iff]

/-- **Conjecture 2 of Mazák and Zrubák.** For every even `d  ≥  6` and all `u ≠ v`, the graph
`K_(d+1)` minus the edge `uv` has circular chromatic index `d+1`. -/
theorem index_after_one_deletion (d : ℕ) (hd : 6  ≤  d) (he : Even d) (u v : Fin (d+1))
    (hne : u ≠ v) : circleIndex (deleted (d+1) {s(u,v)}) = (d : ℝ)+1 := by
  have hG : deleted (d+1) {s(u,v)} = graph u v := by
    ext x y
    rw [graph_adj]
    rfl
  rw [hG, circleIndex_eq]
  exact circularChromaticIndex_graph d hd he (Fintype.card_fin _) u v hne

end CircularCompleteMinusEdgeIndex

theorem solution (d : ℕ) (hd : 6  ≤  d) (he : Even d) (u v : Fin (d+1))
    (hne : u ≠ v) :
    Prove2MeCircularMinusEdge.circleIndex
      (Prove2MeCircularMinusEdge.deleted (d+1) {s(u,v)}) = (d : ℝ)+1 :=
  CircularCompleteMinusEdgeIndex.index_after_one_deletion d hd he u v hne
