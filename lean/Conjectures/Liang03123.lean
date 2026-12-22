import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Liang, Open Problem 6.2 (game 0.3123)

The definitions and two endpoints are those of the repository's Prove2Me mission.
The packed-table proof adapts Jaaaayden's method for the different game 0.3102
in LiangSlicePeriod.lean. Both fixed heaps may move here. A bit set at
512 * (3a+b) + 16m + d means that the next player wins with heaps a,b,m,m+d.
The numbers can be recovered from the direct minimax in the written proof's
verify.py. The recurrence check below certifies the bits independently.
-/

namespace Prove2MeLiang03123

def Allowed (h h' : ℕ) : Prop :=
  (h'=0 ∧ (h=1 ∨ h=2 ∨ h=4)) ∨
  (0 < h' ∧ (h=h'+1 ∨ h=h'+3 ∨ h=h'+4))

def Step (P Q : List ℕ) : Prop :=
  ∃ l r : List ℕ, ∃ h h' : ℕ, P=l++h::r ∧ Q=l++h'::r ∧ Allowed h h'

def winsUpTo : ℕ → List ℕ → Prop
  | 0, _ => True
  | fuel+1, P => (¬ ∃ Q, Step P Q) ∨ ∃ Q, Step P Q ∧ ¬ winsUpTo fuel Q

def winning (P : List ℕ) : Prop := winsUpTo P.sum P

def LosesPair (m d : ℕ) : Prop :=
  match d%7 with
  | 0 => m%7=1
  | 1 => m%7=5
  | 2 => m%7=0 ∨ m%7=1
  | 3 => m%7=3 ∨ m%7=4
  | 5 => m%7=2 ∨ m%7=3 ∨ m%7=6
  | _ => False

def normalize (b x : ℕ) : ℕ := if x < b then x else b+(x-b)%7

def table : ℕ := 10609809155059170549957643056664637442793051541084431864566091653029212962918849829032382610624180314626889141764153932446942311139376115168811747687251756382612154088362751119566782649845263553252108258196472320964877792503939238288758614613540474712442709173349907415896138383944692787435828108027325974076311867443877490221947201591669897695359548127346555537905328648604561324662173311773815928902560791643521739023016053522079532977451848117773641643150670668135686755134398419066656876562363435706511231054186424904373954099095732876514044299454268764543293319412158003205655632909075475075672378499951803648992742825902998692423495903786518646892414944784694588801927915332196513197192427682555481644824988312352076065340443816134920481282737678080214982552591554678213731073780818168010774302322980662351164281638019084233933585623794397549315734363137440837324726326178278088316380680116529402584152056928058711644679179029031137698466141529967687165627612071178317660439090709519288301050744188989078220615469797698083070347552313690388334442651740153860053947838266107335176821249346899916384987450708921103680313583183668522078562891299079192628450148705104654503896958365226842625020430391985663609788401656686808503859643300502057608016300537768485337891793053138880012678937414816880845419103308094219394248066037447387671201313733850780605173

def outcome (a b x y : ℕ) : Bool :=
  table.testBit ((3*a+b)*512 + normalize 19 (min x y)*16 + normalize 6 (max x y - min x y))

def opts (h : ℕ) : List ℕ :=
  (if h = 1 ∨ h = 2 ∨ h = 4 then [0] else []) ++
  (if 1 < h then [h-1] else []) ++ (if 3 < h then [h-3] else []) ++
  (if 4 < h then [h-4] else [])

def check (a b x y : ℕ) : Bool :=
  outcome a b x y == (((opts a).isEmpty && (opts b).isEmpty &&
    (opts x).isEmpty && (opts y).isEmpty) ||
    (opts a).any (fun z => !outcome z b x y) ||
    (opts b).any (fun z => !outcome a z x y) ||
    (opts x).any (fun z => !outcome a b z y) ||
    (opts y).any (fun z => !outcome a b x z))

set_option maxHeartbeats 4000000 in
theorem box : ∀ a < 3, ∀ b < 3, ∀ m < 30, ∀ d < 17, check a b m (m+d) = true := by
  decide +kernel

theorem allowed_iff (h z : ℕ) : Allowed h z ↔ z ∈ opts h := by
  unfold Allowed opts
  split_ifs <;> simp <;> omega

theorem opts_lt {h z : ℕ} (hz : z ∈ opts h) : z < h := by
  rw [← allowed_iff] at hz
  unfold Allowed at hz
  omega

theorem opts_big {h : ℕ} (hh : 4 < h) : opts h = [h-1,h-3,h-4] := by
  unfold opts
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  rfl

theorem step_iff (a b x y : ℕ) (Q : List ℕ) : Step [a,b,x,y] Q ↔
    (∃ z ∈ opts a, Q = [z,b,x,y]) ∨ (∃ z ∈ opts b, Q = [a,z,x,y]) ∨
    (∃ z ∈ opts x, Q = [a,b,z,y]) ∨ (∃ z ∈ opts y, Q = [a,b,x,z]) := by
  constructor
  · rintro ⟨l,r,h,z,e,rfl,hz⟩
    rw [allowed_iff] at hz
    rcases l with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨p,l⟩⟩⟩⟩
    · simp at e; obtain ⟨rfl,rfl⟩ := e; exact .inl ⟨z,hz,rfl⟩
    · simp at e; obtain ⟨rfl,rfl,rfl⟩ := e; exact .inr (.inl ⟨z,hz,rfl⟩)
    · simp at e; obtain ⟨rfl,rfl,rfl,rfl⟩ := e; exact .inr (.inr (.inl ⟨z,hz,rfl⟩))
    · simp at e; obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e; exact .inr (.inr (.inr ⟨z,hz,rfl⟩))
    · simp at e
  · rintro (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
    · exact ⟨[],[b,x,y],a,z,rfl,rfl,(allowed_iff _ _).2 hz⟩
    · exact ⟨[a],[x,y],b,z,rfl,rfl,(allowed_iff _ _).2 hz⟩
    · exact ⟨[a,b],[y],x,z,rfl,rfl,(allowed_iff _ _).2 hz⟩
    · exact ⟨[a,b,x],[],y,z,rfl,rfl,(allowed_iff _ _).2 hz⟩

theorem outcome_swap (a b x y : ℕ) : outcome a b x y = outcome a b y x := by
  unfold outcome
  rw [min_comm, max_comm]

theorem check_swap (a b x y : ℕ) : check a b x y = check a b y x := by
  have ex : (fun z => !outcome a b z y) = (fun z => !outcome a b y z) :=
    funext fun z => by rw [outcome_swap a b z y]
  have ey : (fun z => !outcome a b x z) = (fun z => !outcome a b z x) :=
    funext fun z => by rw [outcome_swap a b x z]
  unfold check
  simp only [outcome_swap _ _ x y, ex, ey]
  rw [Bool.and_assoc _ (opts x).isEmpty, Bool.and_comm (opts x).isEmpty,
      ← Bool.and_assoc, Bool.or_assoc _ ((opts x).any _), Bool.or_comm ((opts x).any _),
      ← Bool.or_assoc]

theorem normalize_step {b x : ℕ} (h : b ≤ x) : normalize b (x+7) = normalize b x := by
  unfold normalize
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

theorem both (a b x y : ℕ) (hx : 19 ≤ x) (hy : 19 ≤ y) :
    outcome a b (x+7) (y+7) = outcome a b x y := by
  unfold outcome
  rw [show min (x+7) (y+7) = min x y + 7 by omega,
      show max (x+7) (y+7) = max x y + 7 by omega,
      Nat.add_sub_add_right, normalize_step (by omega)]

theorem gap (a b x y : ℕ) (h : x+6 ≤ y) :
    outcome a b x (y+7) = outcome a b x y := by
  unfold outcome
  rw [min_eq_left (show x ≤ y+7 by omega), min_eq_left (show x ≤ y by omega),
      max_eq_right (show x ≤ y+7 by omega), max_eq_right (show x ≤ y by omega),
      show y+7-x = y-x+7 by omega, normalize_step (by omega)]

theorem any_congr {f g : ℕ → Bool} :
    ∀ l : List ℕ, (∀ z ∈ l, f z = g z) → l.any f = l.any g
  | [], _ => rfl
  | z :: l, h => by
    simp only [List.any_cons]
    rw [h z (by simp), any_congr l (fun u hu => h u (by simp [hu]))]

/-- Padding by four keeps all children inside the periodic region. -/
theorem check_both (a b x y : ℕ) (hx : 23 ≤ x) (hy : 23 ≤ y) :
    check a b (x+7) (y+7) = check a b x y := by
  unfold check
  have ex (i j : ℕ) := both i j x y (by omega) (by omega)
  have sub (z r : ℕ) (hz : 23 ≤ z) (hr : r ≤ 4) : z+7-r = z-r+7 := by omega
  simp only [opts_big (show 4 < x+7 by omega), opts_big (show 4 < y+7 by omega),
    opts_big (show 4 < x by omega), opts_big (show 4 < y by omega),
    List.isEmpty_cons, List.any_cons, List.any_nil, ex,
    sub x 1 hx (by decide), sub x 3 hx (by decide), sub x 4 hx (by decide),
    sub y 1 hy (by decide), sub y 3 hy (by decide), sub y 4 hy (by decide),
    both a b (x-1) y (by omega) (by omega), both a b (x-3) y (by omega) (by omega),
    both a b (x-4) y (by omega) (by omega), both a b x (y-1) (by omega) (by omega),
    both a b x (y-3) (by omega) (by omega), both a b x (y-4) (by omega) (by omega)]

theorem check_gap (a b x y : ℕ) (h : x+10 ≤ y) :
    check a b x (y+7) = check a b x y := by
  have e : (opts x).any (fun z => !outcome a b z (y+7)) =
      (opts x).any (fun z => !outcome a b z y) := by
    apply any_congr
    intro z hz
    have := opts_lt hz
    rw [gap _ _ _ _ (by omega)]
  have ex (i j : ℕ) := gap i j x y (by omega)
  unfold check
  simp only [opts_big (show 4 < y+7 by omega), opts_big (show 4 < y by omega),
    List.isEmpty_cons, List.any_cons, List.any_nil, ex, e,
    show y+7-1=y-1+7 by omega, show y+7-3=y-3+7 by omega, show y+7-4=y-4+7 by omega,
    gap a b x (y-1) (by omega), gap a b x (y-3) (by omega), gap a b x (y-4) (by omega)]

theorem check_ordered (a b : ℕ) (ha : a < 3) (hb : b < 3) :
    ∀ n x y : ℕ, x ≤ y → x+y ≤ n → check a b x y = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y h hn
    by_cases hx : 30 ≤ x
    · obtain ⟨i,rfl⟩ : ∃ i, x=i+7 := ⟨x-7,by omega⟩
      obtain ⟨j,rfl⟩ : ∃ j, y=j+7 := ⟨y-7,by omega⟩
      rw [check_both _ _ _ _ (by omega) (by omega)]
      exact ih (i+j) (by omega) i j (by omega) le_rfl
    by_cases hy : x+17 ≤ y
    · obtain ⟨j,rfl⟩ : ∃ j, y=j+7 := ⟨y-7,by omega⟩
      rw [check_gap _ _ _ _ (by omega)]
      exact ih (x+j) (by omega) x j (by omega) le_rfl
    simpa only [Nat.add_sub_of_le h] using box a ha b hb x (by omega) (y-x) (by omega)

theorem check_all (a b x y : ℕ) (ha : a < 3) (hb : b < 3) : check a b x y = true := by
  rcases le_total x y with h | h
  · exact check_ordered a b ha hb _ x y h le_rfl
  · rw [check_swap]
    exact check_ordered a b ha hb _ y x h le_rfl

/-- The recurrence is the actual legal-move semantics, with the misère terminal rule. -/
theorem wins_iff : ∀ n a b x y : ℕ, a < 3 → b < 3 → a+b+x+y ≤ n →
    (winsUpTo n [a,b,x,y] ↔ outcome a b x y = true) := by
  intro n
  induction n with
  | zero =>
    intro a b x y _ _ h
    obtain ⟨rfl,rfl,rfl,rfl⟩ : a=0 ∧ b=0 ∧ x=0 ∧ y=0 := by omega
    simp only [winsUpTo,true_iff]
    decide
  | succ n ih =>
    intro a b x y ha hb h
    have hr := check_all a b x y ha hb
    have i1 : ∀ z ∈ opts a, (winsUpTo n [z,b,x,y] ↔ outcome z b x y = true) :=
      fun z hz => by have := opts_lt hz; exact ih z b x y (by omega) hb (by omega)
    have i2 : ∀ z ∈ opts b, (winsUpTo n [a,z,x,y] ↔ outcome a z x y = true) :=
      fun z hz => by have := opts_lt hz; exact ih a z x y ha (by omega) (by omega)
    have i3 : ∀ z ∈ opts x, (winsUpTo n [a,b,z,y] ↔ outcome a b z y = true) :=
      fun z hz => by have := opts_lt hz; exact ih a b z y ha hb (by omega)
    have i4 : ∀ z ∈ opts y, (winsUpTo n [a,b,x,z] ↔ outcome a b x z = true) :=
      fun z hz => by have := opts_lt hz; exact ih a b x z ha hb (by omega)
    simp only [check, beq_iff_eq] at hr
    rw [hr]
    simp only [winsUpTo, step_iff, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      List.isEmpty_iff, Bool.not_eq_true', or_and_right, exists_or]
    simp only [not_or, not_exists, not_and]
    constructor
    · rintro (⟨h1,h2,h3,h4⟩ | ⟨Q,⟨z,hz,rfl⟩,hw⟩ | ⟨Q,⟨z,hz,rfl⟩,hw⟩ |
        ⟨Q,⟨z,hz,rfl⟩,hw⟩ | ⟨Q,⟨z,hz,rfl⟩,hw⟩)
      · left; left; left; left
        refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> rw [List.eq_nil_iff_forall_not_mem] <;> intro z hz
        · exact h1 _ z hz rfl
        · exact h2 _ z hz rfl
        · exact h3 _ z hz rfl
        · exact h4 _ z hz rfl
      · left; left; left; right; exact ⟨z,hz,by rw [i1 z hz] at hw; simpa using hw⟩
      · left; left; right; exact ⟨z,hz,by rw [i2 z hz] at hw; simpa using hw⟩
      · left; right; exact ⟨z,hz,by rw [i3 z hz] at hw; simpa using hw⟩
      · right; exact ⟨z,hz,by rw [i4 z hz] at hw; simpa using hw⟩
    · rintro ((((⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ | ⟨z,hz,hf⟩) | ⟨z,hz,hf⟩) |
        ⟨z,hz,hf⟩) | ⟨z,hz,hf⟩)
      · left
        refine ⟨?_,?_,?_,?_⟩ <;> intro Q z hz <;> simp_all
      · right; left; exact ⟨_,⟨z,hz,rfl⟩,by rw [i1 z hz]; simp [hf]⟩
      · right; right; left; exact ⟨_,⟨z,hz,rfl⟩,by rw [i2 z hz]; simp [hf]⟩
      · right; right; right; left; exact ⟨_,⟨z,hz,rfl⟩,by rw [i3 z hz]; simp [hf]⟩
      · right; right; right; right; exact ⟨_,⟨z,hz,rfl⟩,by rw [i4 z hz]; simp [hf]⟩

theorem winning_iff (a b x y : ℕ) (ha : a < 3) (hb : b < 3) :
    winning [a,b,x,y] ↔ outcome a b x y = true :=
  wins_iff _ a b x y ha hb (by simp; omega)

theorem norm_idem (b x : ℕ) : normalize b (normalize b x) = normalize b x := by
  unfold normalize
  split_ifs <;> omega

theorem ordered (a b m d : ℕ) : outcome a b m (m+d) =
    table.testBit ((3*a+b)*512 + normalize 19 m*16 + normalize 6 d) := by
  unfold outcome
  rw [min_eq_left (by omega), max_eq_right (by omega), Nat.add_sub_cancel_left]

theorem exact_normalization (a b m d : ℕ) (hab : a ≤ b) (hb : b ≤ 2) :
    winning [a,b,m,m+d] ↔
      winning [a,b,normalize 19 m,normalize 19 m+normalize 6 d] := by
  rw [winning_iff _ _ _ _ (by omega) (by omega), winning_iff _ _ _ _ (by omega) (by omega),
      ordered, ordered, norm_idem, norm_idem]

instance (m d : ℕ) : Decidable (LosesPair m d) := by
  unfold LosesPair
  split <;> infer_instance

theorem bulk_box : ∀ m < 26, ∀ d < 13, 13 ≤ m →
    (¬ outcome 1 2 m (m+d) = true ↔ 0 < d ∧ LosesPair m d) := by
  decide +kernel

theorem bulk_outcome (x y : ℕ) (hm : 13 ≤ min x y) :
    ¬ winning [1,2,x,y] ↔
      0 < max x y-min x y ∧ LosesPair (min x y) (max x y-min x y) := by
  let m := normalize 19 (min x y)
  let d := normalize 6 (max x y-min x y)
  have M : 13 ≤ m ∧ m < 26 ∧ m % 7 = min x y % 7 := by
    unfold m normalize
    split <;> omega
  have D : d < 13 ∧ (0 < d ↔ 0 < max x y-min x y) ∧ d % 7 = (max x y-min x y) % 7 := by
    unfold d normalize
    split <;> omega
  have h := bulk_box m M.2.1 d D.1 M.1
  have e : outcome 1 2 m (m+d) = outcome 1 2 x y := by
    rw [ordered]
    unfold outcome m d
    rw [norm_idem, norm_idem]
  rw [winning_iff _ _ _ _ (by decide) (by decide)]
  rw [e, D.2.1] at h
  unfold LosesPair at h ⊢
  rw [D.2.2, M.2.2] at h
  exact h

/-- The two input residues together with any fixed gap cutoff are insufficient,
even if both smaller heaps are required to exceed an arbitrary threshold. -/
theorem no_cutoff (B t : ℕ) :
    ∃ x y u v : ℕ, B < min x y ∧ B < min u v ∧ x%7 = u%7 ∧ y%7 = v%7 ∧
      t < max x y-min x y ∧ t < max u v-min u v ∧ winning [1,2,x,y] ∧ ¬winning [1,2,u,v] := by
  refine ⟨14+7*B,25+7*B+7*t,35+7*B+7*t,25+7*B,
    by omega,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · by_contra h
    have h' := (bulk_outcome _ _ (by omega)).mp h
    have e : (max (14+7*B) (25+7*B+7*t)-min (14+7*B) (25+7*B+7*t)) % 7 = 4 := by omega
    simp [LosesPair,e] at h'
  · apply (bulk_outcome _ _ (by omega)).mpr
    have e : (max (35+7*B+7*t) (25+7*B)-min (35+7*B+7*t) (25+7*B)) % 7 = 3 := by omega
    have f : min (35+7*B+7*t) (25+7*B) % 7 = 4 := by omega
    exact ⟨by omega, by unfold LosesPair; rw [e, f]; exact Or.inr rfl⟩

end Prove2MeLiang03123
