import Conjectures.ShiftedLonelyRunnerCertificate
import Mathlib.Data.Finset.Max

/-!
# Local phase profiles for shifted lonely runners

All shifts, the radius, the two box sizes and the contact times have
the same integer scale. The checks use only integer arithmetic. Their
conclusion concerns arbitrary real phase changes and all real times.
-/

namespace ShiftedLonelyRunner.LocalProfile

/-- At scaled time `time` the old contact is between speeds `u` and `v`. -/
structure Contact where
  u : ℕ
  v : ℕ
  time : ℕ
  deriving DecidableEq

noncomputable def change (e : ℕ → ℝ) (u v : ℕ) : ℝ :=
  (v * e u - u * e v) / ((u : ℝ) + v)

noncomputable def shifted (w : Row) (e : ℕ → ℝ) : List RealTrack :=
  w.tracks.map fun p => (p.1, (p.2 : ℝ) / w.scale + e p.1)

def Box (w : Row) (e : ℕ → ℝ) (b : ℕ) : Prop :=
  ∀ p ∈ w.tracks, |e p.1| ≤ (b : ℝ) / w.scale

/-- The maximum change is nonnegative. It gives a lower bound on
the increase on the large box and the exact increase on the small box. -/
def Formula (w : Row) (E : List Contact) (small big : ℕ) : Prop :=
  ∀ e : ℕ → ℝ, Box w e big →
    ∃ m : ℝ, IsGreatest {x | ∃ c ∈ E, x = change e c.u c.v} m ∧ 0 ≤ m ∧
      (w.radius : ℝ) / w.scale + m ≤ gamma (shifted w e) ∧
      (Box w e small → gamma (shifted w e) = (w.radius : ℝ) / w.scale + m)

/-- The last alternative clears both adjacent integers by the full margin. -/
def safe (q r b : ℕ) (c : Contact) (p : Track) : Bool :=
  let x := (p.2 + p.1 * c.time) % q
  if p.1 = c.u then decide (x = r)
  else if p.1 = c.v then decide (x + r = q)
  else
    let a := c.u + c.v
    let M := a * (r + 2*b) + 2*p.1*b
    decide (M ≤ a*x ∧ a*x + M ≤ a*q)

/-- Every contact has a successor, so choosing a largest phase change per
unit speed at the first endpoint gives a nonnegative edge change. -/
def contacts (w : Row) (E : List Contact) (b : ℕ) : Bool :=
  decide (0 < w.scale ∧ E ≠ [] ∧ 2 * (w.radius + b) ≤ w.scale) &&
  E.all fun c =>
    decide (0 < c.u ∧ 0 < c.v ∧ c.u ∈ w.tracks.map Prod.fst ∧
      c.v ∈ w.tracks.map Prod.fst) &&
    E.any (fun a => decide (a.u = c.v)) &&
    w.tracks.all (safe w.scale w.radius b c)

/-- Until the first arc use u = 0. Subsequently u and right record the
previous speed and the numerator of its scaled right endpoint. -/
def overlaps (w : Row) (E : List Contact) (b u : ℕ) (right : ℤ) :
    List (ℕ × ℕ) → Bool
  | [] => decide (0 < u ∧ (w.scale : ℤ) * u + b ≤ right)
  | (i,k) :: tail =>
    match w.tracks[i]? with
    | none => false
    | some (v,a) =>
      let center := (k : ℤ) * w.scale - a
      let left := center - w.radius
      let step := if u = 0 then decide (left + b ≤ 0)
        else decide ((left + b) * u ≤ (right - b) * v) ||
          E.any (fun c => decide (c.u = u ∧
            (c.v = v ∧ left * u ≤ right * v ∨
             c.v ≤ v ∧ left * u + ((v : ℤ) + 2*u - c.v) * b ≤ right * v)))
      decide (0 < v) && step && overlaps w E b v (center + w.radius) tail

private theorem best_change {E : List Contact} (ne : E ≠ [])
    (closed : ∀ c ∈ E, 0 < c.u ∧ 0 < c.v ∧ ∃ a ∈ E, a.u = c.v)
    (e : ℕ → ℝ) : ∃ c ∈ E, 0 ≤ change e c.u c.v ∧
      ∀ a ∈ E, change e a.u a.v ≤ change e c.u c.v := by
  have hn := E.toFinset_nonempty_iff.mpr ne
  obtain ⟨c,hc,maxc⟩ := E.toFinset.exists_max_image (fun a => change e a.u a.v) hn
  have greatest (a) (ha : a ∈ E) := maxc a (List.mem_toFinset.mpr ha)
  refine ⟨c,List.mem_toFinset.mp hc,?_,greatest⟩
  obtain ⟨a,ha,best⟩ := E.toFinset.exists_max_image (fun p => e p.u / p.u) hn
  have ha' := List.mem_toFinset.mp ha
  obtain ⟨hu,hv,b,hb,succ⟩ := closed a ha'
  have cmp : e a.v / a.v ≤ e a.u / a.u := by
    simpa only [succ] using best b (List.mem_toFinset.mpr hb)
  have h := (div_le_div_iff₀ (by exact_mod_cast hv : (0 : ℝ) < a.v)
    (by exact_mod_cast hu : (0 : ℝ) < a.u)).mp cmp
  apply le_trans _ (greatest a ha')
  exact div_nonneg (by linarith) (by positivity)

private theorem scaled_box {w : Row} {e : ℕ → ℝ} {b : ℕ} (hq : (0 : ℝ) < w.scale)
    (h : Box w e b) {u : ℕ} (hu : u ∈ w.tracks.map Prod.fst) :
    |(w.scale : ℝ) * e u| ≤ b := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  rw [abs_mul, abs_of_pos hq, mul_comm]
  exact (le_div_iff₀ hq).mp (h p hp)

private theorem below_runner {w : Row} {e : ℕ → ℝ} {p : Track}
    (hp : p ∈ w.tracks) (t : ℝ) :
    score t (shifted w e) ≤ Loneliness.distance ((p.2 : ℝ) / w.scale + e p.1 + p.1 * t) := by
  unfold shifted
  generalize w.scale = q
  generalize w.tracks = ps at hp ⊢
  induction ps with
  | nil => simp at hp
  | cons a rest ih =>
    rcases List.mem_cons.mp hp with rfl | hm
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hm)

private theorem above_target {w : Row} {e : ℕ → ℝ} {t y : ℝ} (half : y ≤ 1 / 2)
    (h : ∀ p ∈ w.tracks,
       y ≤ Loneliness.distance ((p.2 : ℝ) / w.scale + e p.1 + p.1 * t)) :
    y ≤ score t (shifted w e) := by
  unfold shifted
  generalize w.scale = q at h ⊢
  generalize w.tracks = ps at h ⊢
  induction ps with
  | nil => exact half
  | cons a rest ih =>
    exact le_min (h a List.mem_cons_self) (ih fun p hp => h p (List.mem_cons_of_mem _ hp))


private theorem overlaps_sound {w : Row} {E : List Contact} {b u : ℕ}
    {right : ℤ} {chain : List (ℕ × ℕ)} {e : ℕ → ℝ} {m : ℝ}
    (hq : (0 : ℝ) < w.scale) (hm : 0 ≤ m)
    (maximal : ∀ c ∈ E, change e c.u c.v ≤ m)
    (speeds : ∀ c ∈ E, c.v ∈ w.tracks.map Prod.fst) (box : Box w e b)
    (checked : overlaps w E b u right chain = true)
    {x : ℝ} (hx : 0 ≤ x) (h₁ : x < w.scale)
    (last : 0 < u → |(w.scale : ℝ) * e u| ≤ b ∧
      (right : ℝ) - w.scale * e u + w.scale * m ≤ u * x) :
    ∃ p ∈ w.tracks, ∃ k : ℕ,
      |(p.2 : ℝ) + w.scale * e p.1 + p.1 * x - k * (w.scale : ℝ)| ≤
        w.radius + w.scale * m := by
  have gain := mul_nonneg hq.le hm
  induction chain generalizing u right with
  | nil =>
    simp only [overlaps, decide_eq_true_eq] at checked
    obtain ⟨hu,limit⟩ := checked
    obtain ⟨h,prev⟩ := last hu
    have stop : (w.scale : ℝ) * u + b ≤ right := by exact_mod_cast limit
    have less := mul_lt_mul_of_pos_left h₁ (by exact_mod_cast hu : (0 : ℝ) < u)
    linarith [(abs_le.mp h).2]
  | cons z tail ih =>
    obtain ⟨i,k⟩ := z
    cases get : w.tracks[i]? with
    | none => simp [overlaps, get] at checked
    | some p =>
      obtain ⟨v,a⟩ := p
      simp only [overlaps,get,Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨⟨hv,step⟩,more⟩ := checked
      have member := List.mem_of_getElem? get
      have speed : v ∈ w.tracks.map Prod.fst := List.mem_map.mpr ⟨(v,a),member,rfl⟩
      have err := scaled_box hq box speed
      have vpos : (0 : ℝ) < v := by exact_mod_cast hv
      by_cases stop : (v : ℝ)*x ≤ k*(w.scale : ℝ)-a+w.radius-w.scale*e v+w.scale*m
      · have start : k*(w.scale : ℝ)-a-w.radius-w.scale*e v-w.scale*m ≤ v*x := by
          by_cases hz : u = 0
          · simp only [ite_eq_left hz,decide_eq_true_eq] at step
            have left : k*(w.scale : ℝ)-a-w.radius+b ≤ 0 := by exact_mod_cast step
            linarith [(abs_le.mp err).1,mul_nonneg vpos.le hx]
          have hu := Nat.pos_of_ne_zero hz
          have upos : (0 : ℝ) < u := by exact_mod_cast hu
          obtain ⟨bound,prev⟩ := last hu
          have prev' := mul_le_mul_of_nonneg_right prev vpos.le
          apply le_of_mul_le_mul_right _ upos
          simp only [ite_eq_right hz,Bool.or_eq_true,List.any_eq_true,
            decide_eq_true_eq] at step
          rcases step with gap | ⟨c,hc,eu,⟨ev,gap⟩ | ⟨lt,gap⟩⟩
          · have free : (k*(w.scale : ℝ)-a-w.radius+b)*u ≤ ((right : ℝ)-b)*v := by
              exact_mod_cast gap
            have l : k*(w.scale : ℝ)-a-w.radius-w.scale*e v-w.scale*m ≤
                k*(w.scale : ℝ)-a-w.radius+b := by linarith [(abs_le.mp err).1]
            have r : (right : ℝ)-b ≤ right-w.scale*e u+w.scale*m := by
              linarith [(abs_le.mp bound).2]
            linarith only [mul_le_mul_of_nonneg_right l upos.le, free,
              mul_le_mul_of_nonneg_right r vpos.le, prev']
          · have touch : (k*(w.scale : ℝ)-a-w.radius)*u ≤ (right : ℝ)*v := by
              exact_mod_cast gap
            have slope := maximal c hc
            rw [eu,ev,change] at slope
            have diff := (div_le_iff₀ (add_pos upos vpos)).mp slope
            linarith only [touch,prev',mul_le_mul_of_nonneg_left diff hq.le]
          · -- Compare the link (u,v) with a contact (u,z) for z ≤ v.
            have touch : (k*(w.scale : ℝ)-a-w.radius)*u +
                ((v : ℝ) + 2*u - c.v)*b ≤ (right : ℝ)*v := by exact_mod_cast gap
            have slope := maximal c hc
            rw [eu,change] at slope
            have diff := (div_le_iff₀ (add_pos_of_pos_of_nonneg upos (Nat.cast_nonneg _))).mp slope
            have le : (c.v : ℝ) ≤ v := by exact_mod_cast lt
            have extra := sub_nonneg.mpr le
            have zerr := scaled_box hq box (speeds c hc)
            linarith only [touch,prev',mul_le_mul_of_nonneg_left diff hq.le,
              mul_nonneg extra gain, mul_le_mul_of_nonneg_left (abs_le.mp bound).2 extra,
              mul_le_mul_of_nonneg_left (abs_le.mp zerr).2 upos.le,
              mul_le_mul_of_nonneg_left (abs_le.mp err).1 upos.le]
        refine ⟨(v,a),member,k,abs_le.mpr ⟨?_,?_⟩⟩ <;> dsimp <;> linarith
      · apply ih more
        refine fun _ => ⟨err,?_⟩
        push_cast
        exact (lt_of_not_ge stop).le

private theorem upper {w : Row} {E : List Contact} {b : ℕ}
    {chain : List (ℕ × ℕ)} {e : ℕ → ℝ} {m : ℝ}
    (hq : (0 : ℝ) < w.scale) (hm : 0 ≤ m)
    (maximal : ∀ c ∈ E, change e c.u c.v ≤ m)
    (speeds : ∀ c ∈ E, c.v ∈ w.tracks.map Prod.fst) (box : Box w e b)
    (checked : overlaps w E b 0 0 chain = true) :
    gamma (shifted w e) ≤ (w.radius : ℝ) / w.scale + m := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t,rfl⟩
  let x := Int.fract t * w.scale
  have hx : 0 ≤ x := mul_nonneg (Int.fract_nonneg _) hq.le
  have hx' : x < w.scale := by
    simpa [x] using mul_lt_mul_of_pos_right (Int.fract_lt_one t) hq
  obtain ⟨p,hp,k,hk⟩ := overlaps_sound hq hm maximal speeds box checked hx hx' (by simp)
  refine (below_runner hp _).trans ((Loneliness.distance_le_int _
    ((k : ℤ) + (p.1 : ℤ)*⌊t⌋)).trans ?_)
  rw [show (p.2 : ℝ)/w.scale + e p.1 + p.1*t - (↑((k : ℤ) + (p.1 : ℤ)*⌊t⌋) : ℝ)
      = ((p.2 : ℝ) + w.scale*e p.1 + p.1*x - k*(w.scale : ℝ)) / w.scale by
    simp only [x, Int.fract, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp [hq.ne']
    ring]
  rw [abs_div, abs_of_pos hq]
  apply le_trans (div_le_div_of_nonneg_right hk hq.le)
  rw [add_div, mul_div_cancel_left₀ _ hq.ne']


/-- A single checked residue stays in the required cell at the moved contact. -/
private theorem safe_sound {q r b : ℕ} {c : Contact} {p : Track}
    {e : ℕ → ℝ} {m δ : ℝ} (hq : (0 : ℝ) < q)
    (positive : 0 < (c.u : ℝ) + c.v)
    (half : 2 * ((r : ℝ) + b) ≤ q) (gain : (q : ℝ)*m ≤ b)
    (motion : |((c.u : ℝ) + c.v) * δ| ≤ 2*b)
    (left : (q : ℝ)*e c.u - c.u * δ = q*m)
    (right : (q : ℝ)*e c.v - c.v * δ = -(q*m))
    (err : |(q : ℝ)*e p.1| ≤ b) (check : safe q r b c p = true) :
    (r : ℝ)/q + m ≤ Loneliness.distance
      ((p.2 : ℝ)/q + e p.1 + p.1*((c.time - δ)/q)) := by
  let n := p.2 + p.1 * c.time
  let x := n % q
  let k := n / q
  have residue : (x : ℝ) + q*k = p.2 + p.1*(c.time : ℝ) := by
    exact_mod_cast Nat.mod_add_div n q
  have cell : (p.2 : ℝ)/q + e p.1 + p.1*((c.time - δ)/q) - (↑(k : ℤ) : ℝ)
      = (x + q*e p.1 - p.1*δ)/q := by
    rw [Int.cast_natCast]
    field_simp [hq.ne']
    linarith
  have bound : (r : ℝ) + q*m ≤ x + q*e p.1 - p.1*δ ∧
      x + q*e p.1 - p.1*δ + (r + q*m) ≤ q := by
    unfold safe at check
    by_cases hu : p.1 = c.u
    · simp only [ite_eq_left hu,decide_eq_true_eq] at check
      have hx : (x : ℝ) = r := by exact_mod_cast check
      rw [hu]
      constructor <;> linarith
    by_cases hv : p.1 = c.v
    · simp only [ite_eq_right hu,ite_eq_left hv,decide_eq_true_eq] at check
      have hx : (x : ℝ) + r = q := by exact_mod_cast check
      rw [hv]
      constructor <;> linarith
    simp only [ite_eq_right hu,ite_eq_right hv,decide_eq_true_eq] at check
    let a := (c.u : ℝ) + c.v
    have lo : a * (r + 2*(b : ℝ)) + 2*p.1*b ≤ a*x := by
      dsimp only [a]
      exact_mod_cast check.1
    have hi : a*x + (a*(r + 2*(b : ℝ)) + 2*p.1*b) ≤ a*q := by
      dsimp only [a]
      exact_mod_cast check.2
    have ha : 0 < a := positive
    have hgain := mul_le_mul_of_nonneg_left gain ha.le
    have he := abs_le.mp err
    have hd : -(2*(b : ℝ)) ≤ a*δ ∧ a*δ ≤ 2*b := abs_le.mp motion
    have hp : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
    constructor
    · apply le_of_mul_le_mul_left _ ha
      linarith only [lo,hgain,mul_le_mul_of_nonneg_left he.1 ha.le,
        mul_le_mul_of_nonneg_left hd.2 hp]
    · apply le_of_mul_le_mul_left _ ha
      linarith only [hi,hgain,mul_le_mul_of_nonneg_left he.2 ha.le,
        mul_le_mul_of_nonneg_left hd.1 hp]
  apply Loneliness.distance_lower_of_cell (k := (k : ℤ))
  · rw [cell]
    apply (le_div_iff₀ hq).mpr
    rw [add_mul, div_mul_cancel₀ _ hq.ne', mul_comm m]
    exact bound.1
  · rw [cell]
    apply (div_le_iff₀ hq).mpr
    rw [sub_mul, add_mul, div_mul_cancel₀ _ hq.ne']
    linarith [bound.2]

private theorem score_le_gamma (t : ℝ) (tracks : List RealTrack) :
    score t tracks ≤ gamma tracks := by
  apply le_csSup (s := Set.range fun x => score x tracks) _ ⟨t,rfl⟩
  refine ⟨1/2,?_⟩
  rintro _ ⟨x,rfl⟩
  cases tracks with
  | nil => exact le_rfl
  | cons p rest => exact (min_le_left _ _).trans (Loneliness.distance_le_half _)

private theorem lower {w : Row} {c : Contact} {b : ℕ} {e : ℕ → ℝ}
    (hq : (0 : ℝ) < w.scale) (box : Box w e b)
    (half : 2 * ((w.radius : ℝ) + b) ≤ w.scale)
    (hu : 0 < c.u) (hv : 0 < c.v)
    (lu : c.u ∈ w.tracks.map Prod.fst) (lv : c.v ∈ w.tracks.map Prod.fst)
    (checked : ∀ p ∈ w.tracks, safe w.scale w.radius b c p = true) :
    (w.radius : ℝ)/w.scale + change e c.u c.v ≤ gamma (shifted w e) := by
  let a := (c.u : ℝ) + c.v
  let m := change e c.u c.v
  let q := (w.scale : ℝ)
  let δ := (q*e c.u + q*e c.v)/a
  have up : (0 : ℝ) < c.u := by exact_mod_cast hu
  have vp : (0 : ℝ) < c.v := by exact_mod_cast hv
  have ha : 0 < a := add_pos up vp
  have U := scaled_box hq box lu
  have V := scaled_box hq box lv
  have eq : m*a = c.v*e c.u - c.u*e c.v := div_mul_cancel₀ _ ha.ne'
  have gain : q*m ≤ b := by
    apply le_of_mul_le_mul_right _ ha
    rw [mul_assoc,eq]
    have left := mul_le_mul_of_nonneg_left (abs_le.mp U).2 vp.le
    have right := mul_le_mul_of_nonneg_left (abs_le.mp V).1 up.le
    dsimp only [a,q]
    linarith only [left,right]
  have motion : |a * δ| ≤ 2*b := by
    rw [show a*δ = q*e c.u + q*e c.v from mul_div_cancel₀ _ ha.ne', two_mul]
    exact (abs_add_le _ _).trans (add_le_add U V)
  have left : q*e c.u - c.u*δ = q*m := by
    dsimp only [m,change,δ,a]
    field_simp [(add_pos up vp).ne']
    ring
  have right : q*e c.v - c.v*δ = -(q*m) := by
    dsimp only [m,change,δ,a]
    field_simp [(add_pos up vp).ne']
    ring
  let t := (c.time - δ) / q
  have hh : (w.radius : ℝ)/q + m ≤ 1/2 := by
    have h : (w.radius : ℝ)/q ≤ 1/2 - m := by
      apply (div_le_iff₀ hq).mpr
      change 2 * ((w.radius : ℝ) + b) ≤ q at half
      linarith
    exact le_sub_iff_add_le.mp h
  apply le_trans (b := score t (shifted w e)) (above_target hh ?_)
  · exact score_le_gamma _ _
  · intro p hp
    exact safe_sound hq ha half gain motion left right
      (scaled_box hq box (List.mem_map.mpr ⟨p,hp,rfl⟩)) (checked p hp)


/-- Two finite integer checks prove the full local formula. -/
theorem formula_of_checks {w : Row} {E : List Contact} {small big : ℕ}
    {chain : List (ℕ × ℕ)} (hc : contacts w E big = true)
    (ho : overlaps w E small 0 0 chain = true) : Formula w E small big := by
  simp only [contacts,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hq,ne,half⟩,info⟩ := hc
  have hq' : (0 : ℝ) < w.scale := by exact_mod_cast hq
  have closed (c) (h : c ∈ E) : 0 < c.u ∧ 0 < c.v ∧ ∃ a ∈ E, a.u = c.v := by
    obtain ⟨⟨⟨u,v,_,_⟩,succ⟩,_⟩ := info c h
    exact ⟨u,v,succ⟩
  intro e box
  obtain ⟨c,mem,hm,maximal⟩ := best_change ne closed e
  obtain ⟨⟨⟨u,v,lu,lv⟩,_⟩,safeAt⟩ := info c mem
  have hh : 2 * ((w.radius : ℝ) + big) ≤ w.scale := by exact_mod_cast half
  have lo := lower hq' box hh u v lu lv safeAt
  refine ⟨change e c.u c.v, ⟨⟨c,mem,rfl⟩,?_⟩,hm,lo,fun h => ?_⟩
  · rintro _ ⟨a,h,rfl⟩
    exact maximal a h
  · have speeds (a) (ha : a ∈ E) := (info a ha).1.1.2.2.2
    exact le_antisymm (upper hq' hm maximal speeds h ho) lo

/-- The claimed radius is attained at the original phase vector. -/
theorem Formula.base {w : Row} {E : List Contact} {small big : ℕ}
    (f : Formula w E small big) :
    gamma (realTracks w.scale w.tracks) = (w.radius : ℝ) / w.scale := by
  have zero (b : ℕ) : Box w (fun _ => 0) b := by
    intro p _
    simp only [abs_zero]
    positivity
  obtain ⟨m,⟨⟨c,_,eq⟩,_⟩,_,_,exactOn⟩ := f _ (zero big)
  simpa [shifted,realTracks,eq,change] using exactOn (zero small)

/-- Local minimality on the larger box, with respect to arbitrary real changes. -/
theorem Formula.local_min {w : Row} {E : List Contact} {small big : ℕ} {e : ℕ → ℝ}
    (f : Formula w E small big) (h : Box w e big) :
    gamma (realTracks w.scale w.tracks) ≤ gamma (shifted w e) := by
  obtain ⟨_,_,hm,lo,_⟩ := f e h
  exact f.base.le.trans ((le_add_of_nonneg_right hm).trans lo)

/-- On the smaller box, equality means no directed change is positive. -/
theorem Formula.unchanged_iff {w : Row} {E : List Contact} {small big : ℕ} {e : ℕ → ℝ}
    (f : Formula w E small big) (le : small ≤ big) (h : Box w e small) :
    gamma (shifted w e) = gamma (realTracks w.scale w.tracks) ↔
      ∀ c ∈ E, change e c.u c.v ≤ 0 := by
  have h' : Box w e big := fun p hp => (h p hp).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (Nat.cast_nonneg _))
  obtain ⟨m,⟨⟨a,ha,eq⟩,maximal⟩,hm,_,exactOn⟩ := f e h'
  rw [exactOn h,f.base]
  constructor
  · intro same c hc
    exact (maximal ⟨c,hc,rfl⟩).trans (by linarith)
  · intro all
    linarith [all a ha]

/-- For every larger box the edge changes can all vanish while the
actual maximum strictly increases. -/
def Sharp (w : Row) (E : List Contact) (s : ℕ) : Prop :=
  ∀ b : ℝ, (s : ℝ)/w.scale < b →
    ∃ e : ℕ → ℝ, (∀ p ∈ w.tracks, |e p.1| ≤ b) ∧
      (∀ c ∈ E, change e c.u c.v = 0) ∧
      (w.radius : ℝ)/w.scale < gamma (shifted w e)

/-- An integral direction D with |D| ≤ d and a time t in units of
1/scale. At twice the box radius, the score at t must rise by at
least the box radius. -/
def escape (w : Row) (E : List Contact) (s d t : ℕ) (D : ℕ → ℤ) : Bool :=
  decide (0 < w.scale ∧ 0 < s ∧ 0 < d ∧ 2 * (w.radius + s) ≤ w.scale) &&
  E.all (fun c => decide ((c.v : ℤ) * D c.u = c.u * D c.v)) &&
  w.tracks.all fun p =>
    let x := (p.2 + p.1*t) % w.scale
    let y := (x : ℤ)*d + 2*s*D p.1
    let z := ((w.radius : ℤ)+s)*d
    decide (|D p.1| ≤ (d : ℤ) ∧ z ≤ y ∧ y + z ≤ (w.scale : ℤ)*d)

/-- Moving back along the witness direction from amplitude 2s to a
can cost at most 2s-a in scaled distance. -/
theorem sharp_of_escape {w : Row} {E : List Contact} {s d t : ℕ} {D : ℕ → ℤ}
    (test : escape w E s d t D = true) : Sharp w E s := by
  simp only [escape,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨hq,hs,hd,half⟩,edges⟩,tracks⟩ := test
  let q := (w.scale : ℝ)
  have qp : 0 < q := by unfold q; exact_mod_cast hq
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have sp : (0 : ℝ) < s := by exact_mod_cast hs
  intro b hb
  let a := min (2*(s : ℝ)) (b*q)
  have sa : (s : ℝ) < a := lt_min (by linarith) ((div_lt_iff₀ qp).mp hb)
  have a2 : a ≤ 2*(s : ℝ) := min_le_left _ _
  let e (v : ℕ) : ℝ := a * D v / (q*d)
  have norm (p) (hp : p ∈ w.tracks) : |(D p.1 : ℝ)| ≤ d := by exact_mod_cast (tracks p hp).1
  refine ⟨e,?_,?_,?_⟩
  · intro p hp
    have ap := sp.trans sa
    unfold e
    rw [abs_div, abs_of_pos (mul_pos qp dp),
      abs_mul, abs_of_pos ap]
    apply (div_le_iff₀ (mul_pos qp dp)).mpr
    rw [← mul_assoc]
    exact mul_le_mul (min_le_right _ _) (norm p hp) (abs_nonneg _) (ap.le.trans (min_le_right _ _))
  · intro c hc
    have same : (c.v : ℝ)*D c.u = c.u*(D c.v : ℝ) := by exact_mod_cast edges c hc
    have h : (c.v : ℝ)*e c.u = c.u*e c.v := by
      dsimp only [e]
      rw [← mul_div_assoc,← mul_div_assoc,mul_left_comm,mul_left_comm (c.u : ℝ),same]
    rw [change,h,sub_self,zero_div]
  let y := ((w.radius : ℝ)+a-s)/q
  have hy : y ≤ 1/2 := by
    have h : 2*((w.radius : ℝ)+s) ≤ q := by unfold q; exact_mod_cast half
    exact (div_le_iff₀ qp).mpr (by linarith)
  have ht : y ≤ score ((t : ℝ)/q) (shifted w e) := by
    apply above_target hy
    intro p hp
    let n := p.2 + p.1*t
    let x := n % w.scale
    let k := n / w.scale
    have residue : (x : ℝ) + q*k = p.2 + p.1*(t : ℝ) := by
      unfold q; exact_mod_cast Nat.mod_add_div n w.scale
    have lift : (p.2 : ℝ)/w.scale + e p.1 + p.1*((t : ℝ)/q) - (↑(k : ℤ) : ℝ)
        = (x + a * (D p.1 : ℝ)/d)/q := by
      change (p.2 : ℝ)/q + e p.1 + _ - _ = _
      rw [Int.cast_natCast]
      dsimp only [e]
      field_simp [qp.ne', dp.ne']
      linarith only [congrArg (fun z : ℝ => z*d) residue]
    have lo : ((w.radius : ℝ)+s)*d ≤ (x : ℝ)*d + 2*s*(D p.1 : ℝ) := by
      exact_mod_cast (tracks p hp).2.1
    have hi : (x : ℝ)*d + 2*s*(D p.1 : ℝ) + ((w.radius : ℝ)+s)*d ≤ q*d := by
      unfold q; exact_mod_cast (tracks p hp).2.2
    obtain ⟨neg,pos⟩ := abs_le.mp (norm p hp)
    have slack := sub_nonneg.mpr a2
    apply Loneliness.distance_lower_of_cell (k := (k : ℤ))
    · rw [lift]
      apply div_le_div_of_nonneg_right _ qp.le
      apply le_of_mul_le_mul_right _ dp
      rw [add_mul,div_mul_cancel₀ _ dp.ne']
      linarith only [lo,mul_le_mul_of_nonneg_left pos slack]
    · rw [lift,div_le_iff₀ qp,sub_mul,one_mul,show y*q = _ from div_mul_cancel₀ _ qp.ne']
      apply le_of_mul_le_mul_right _ dp
      rw [add_mul,div_mul_cancel₀ _ dp.ne']
      linarith only [hi,mul_le_mul_of_nonneg_left neg slack]
  have more : (w.radius : ℝ)/q < y := (div_lt_div_iff_of_pos_right qp).mpr (by linarith)
  exact more.trans_le (ht.trans (score_le_gamma _ _))

end ShiftedLonelyRunner.LocalProfile
