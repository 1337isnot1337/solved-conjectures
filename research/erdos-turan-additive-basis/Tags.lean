import Payload

/-!
# Recovering two pattern labels from a sum of tagged payloads

Store binary digits of the label and its square in separate ternary
positions above the payload. After adding two words, both binary digit
sums and the payload sum fit inside a single radix digit.
-/

namespace ErdosTuranReflectedPatterns.Quantitative
open Finset

def word (u t w : ℕ) := spread width u + 2 * width * (spread 2 t + 3 * spread 2 w)

theorem word_step (u t w : ℕ) :
    word u t w = u % width + 2 * width * (t%2 + 3*(w%2)) +
      radix * word (u / width) (t/2) (w/2) := by
  unfold word
  rw [spread_step (by decide : 1 < width) u,spread_step (by decide) t,
    spread_step (by decide) w]
  ring

theorem peel {u v t r w z i j a b c d : ℕ}
    (e : word u t w + word v r z = word i a c + word j b d) :
    t%2 + r%2 = a%2 + b%2 ∧ w%2 + z%2 = c%2 + d%2 ∧
    word (u/width) (t/2) (w/2) + word (v/width) (r/2) (z/2) =
    word (i/width) (a/2) (c/2) + word (j/width) (b/2) (d/2) := by
  rw [word_step u,word_step v,word_step i,word_step j] at e
  unfold width radix at *
  have top : word (u/524288) (t/2) (w/2) + word (v/524288) (r/2) (z/2) =
      word (i/524288) (a/2) (c/2) + word (j/524288) (b/2) (d/2) := by omega
  have mid : w%2 + z%2 = c%2 + d%2 := by omega
  exact ⟨by omega,mid,top⟩

theorem recover {u v t r w z i j a b c d : ℕ}
    (e : word u t w + word v r z = word i a c + word j b d) :
    t+r = a+b ∧ w+z = c+d := by
  suffices ∀ h, t+r+a+b+w+z+c+d ≤ h → t+r = a+b ∧ w+z = c+d from
    this _ le_rfl
  intro h
  induction h generalizing u v t r w z i j a b c d with
  | zero => omega
  | succ h ih =>
    intro hle
    obtain ⟨l,r',step⟩ := peel e
    have := ih step (by omega)
    omega

theorem unordered {t r a b : ℕ} (e : t+r = a+b)
    (sq : t*t + r*r = a*a + b*b) : t = a ∧ r = b ∨ t = b ∧ r = a := by
  have h : ((t : ℤ) - a) * (t - b) = 0 := by
    have e' : (r : ℤ) = a + b - t := by omega
    have sq' : (t : ℤ)*t + r*r = a*a + b*b := by exact_mod_cast sq
    rw [e'] at sq'
    linarith
  rcases mul_eq_zero.mp h with h|h <;> omega

def stamp (t : ℕ) := 2 * width * (spread 2 t + 3 * spread 2 (t*t))

theorem stamp_recover {u v t r i j a b : ℕ}
    (e : stamp t + spread width u + (stamp r + spread width v) =
      stamp a + spread width i + (stamp b + spread width j)) :
    t = a ∧ r = b ∨ t = b ∧ r = a := by
  rw [add_comm (stamp t),add_comm (stamp r),add_comm (stamp a),add_comm (stamp b)] at e
  have h := recover (u := u) (v := v) (t := t) (r := r) (w := t*t) (z := r*r)
    (i := i) (j := j) (a := a) (b := b) (c := a*a) (d := b*b) e
  exact unordered h.1 h.2

def family (h : ℕ) := powersetCard h (range (radix^h))

/-- Only increasing-gap payload sets are used. Counting all h-subsets
in the ambient interval gives a convenient upper bound for their ranks. -/
structure Pattern where
  h : ℕ
  raw : ↥(family h)
  gaps : IncGaps raw.val
  payload : ∀ x ∈ raw.val, ∃ u, x = spread width u

noncomputable def label (S : Pattern) : ℕ :=
  radix^(S.h*S.h) + ((family S.h).equivFin S.raw).val

theorem label_interval (S : Pattern) :
    radix^(S.h*S.h) ≤ label S ∧ label S < 2*radix^(S.h*S.h) := by
  have h : (family S.h).card ≤ radix^(S.h*S.h) := by
    rw [family,card_powersetCard,card_range,pow_mul]
    exact Nat.choose_le_pow _ _
  have := ((family S.h).equivFin S.raw).isLt
  unfold label
  omega

theorem label_lt {S T : Pattern} (h : S.h < T.h) : label S < label T := by
  have e : S.h*S.h + 1 ≤ T.h*T.h := by nlinarith
  have q : 0 < radix := by decide
  calc
    label S < 2*radix^(S.h*S.h) := (label_interval S).2
    _ ≤ radix*radix^(S.h*S.h) := Nat.mul_le_mul_right _ (by decide)
    _ = radix^(S.h*S.h+1) := (pow_succ' ..).symm
    _ ≤ radix^(T.h*T.h) := Nat.pow_le_pow_right q e
    _ ≤ label T := (label_interval T).1

theorem label_injective : Function.Injective label := by
  intro S T e
  have h : S.h = T.h := by
    rcases lt_trichotomy S.h T.h with l|r|l
    · exact (label_lt l).ne e |>.elim
    · exact r
    exact (label_lt l).ne e.symm |>.elim
  rcases S with ⟨s,x,_,_⟩
  rcases T with ⟨t,y,_,_⟩
  change s = t at h
  subst t
  have xy : x = y := (family s).equivFin.injective (Fin.ext (Nat.add_left_cancel e))
  subst y
  rfl

noncomputable def pieces (S : Pattern) : Finset ℕ :=
  S.raw.val.image fun x => stamp (label S) + x

def pool : Set ℕ := {x | ∃ S, x ∈ pieces S}

theorem sources {S T S' T' : Pattern} {x y u v : ℕ}
    (hx : x ∈ pieces S) (hy : y ∈ pieces T)
    (hu : u ∈ pieces S') (hv : v ∈ pieces T') (e : x+y = u+v) :
    S = S' ∧ T = T' ∨ S = T' ∧ T = S' := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
  obtain ⟨i,rfl⟩ := S.payload p hp
  obtain ⟨j,rfl⟩ := T.payload q hq
  obtain ⟨a,rfl⟩ := S'.payload r hr
  obtain ⟨b,rfl⟩ := T'.payload s hs
  rcases stamp_recover e with ⟨l,r⟩|⟨l,r⟩
  · exact Or.inl ⟨label_injective l,label_injective r⟩
  exact Or.inr ⟨label_injective l,label_injective r⟩

/-- The two possible orders of the source patterns each give at most two
ordered representations by the reflection lemma of #2691. -/
theorem self_cap (s : ℕ) : rep pool pool s ≤ 4 := by
  classical
  let pairs (S T : Pattern) := (pieces S ×ˢ pieces T).filter fun p => p.1+p.2 = s
  have bound (S T : Pattern) : (pairs S T).card ≤ 2 :=
    pair_count_le_two (incGaps_translate S.gaps _) (incGaps_translate T.gaps _) s
  let X := {p : ℕ × ℕ | p.1 ∈ pool ∧ p.2 ∈ pool ∧ p.1+p.2 = s}
  change X.ncard ≤ 4
  rcases X.eq_empty_or_nonempty with h | ⟨⟨x,y⟩,⟨S,hx⟩,⟨T,hy⟩,he⟩
  · simp [h]
  let F := pairs S T ∪ pairs T S
  have sub : X ⊆ F := by
    rintro ⟨u,v⟩ ⟨⟨A,hu⟩,⟨B,hv⟩,eq⟩
    simp only at he eq
    rcases sources hu hv hx hy (eq.trans he.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,eq⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,eq⟩)
  have l := Set.ncard_le_ncard sub F.finite_toSet
  rw [Set.ncard_coe_finset] at l
  exact l.trans ((card_union_le _ _).trans (Nat.add_le_add (bound S T) (bound T S)))

/-- A uniform rank bound for a pattern of size h. -/
theorem label_bound (S : Pattern) : label S < 2^(1 + 24*(S.h*S.h)) := by
  rw [pow_add,pow_one,pow_mul]
  exact (label_interval S).2

/-- The reflection center plus its tag fits below this explicit budget. -/
def budget (h : ℕ) := 2^(1152*(h*h)+72)

theorem stamp_bound {S : Pattern} {c : ℕ} (hc : c < radix^S.h) :
    stamp (label S) + c < budget S.h := by
  let e := 1 + 24*(S.h*S.h)
  have ht : label S < 2^e := label_bound S
  have ht' : label S < 2^(e+e) :=
    ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : label S * label S < 2^(e+e) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ht ht
  have r : 2 ≤ radix := by decide
  have ts := spread_lt (by decide) r ht'
  have ss := spread_lt (by decide) r hs
  have cs : c < radix^(e+e) := by
    have := Nat.le_mul_self S.h
    exact hc.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega))
  have eq : budget S.h = radix^(e+e+1) := by
    rw [budget,show radix = 2^24 by decide,← pow_mul]
    congr 1
    dsimp [e]
    omega
  rw [eq,pow_succ',stamp]
  unfold width radix at *
  omega

/-- Consecutive small payloads are a two-point pattern. -/
theorem consecutive {x : ℕ} (hx : x+1 < width) :
    ∃ S : Pattern, S.raw.val = {x,x+1} := by
  let B : Finset ℕ := {x,x+1}
  have mem : B ∈ family 2 := by
    rw [family,mem_powersetCard]
    have l : width < radix^2 := by decide
    constructor
    · intro y hy
      simp [B] at hy
      exact mem_range.mpr (by omega)
    simp [B]
  have inc : IncGaps B := by
    intro a ha b hb c hc ab bc
    simp [B] at ha hb hc
    omega
  have pay (y) (hy : y ∈ B) : ∃ u, y = spread width u := by
    simp [B] at hy
    have t : y < width := by omega
    exact ⟨y,by rw [spread_step (by decide),Nat.mod_eq_of_lt t,Nat.div_eq_of_lt t]; simp⟩
  exact ⟨⟨2,⟨B,mem⟩,inc,pay⟩,rfl⟩

/-- The cap of four is attained in this construction. -/
theorem cap_attained : ∃ s, rep pool pool s = 4 := by
  obtain ⟨S,hs⟩ := consecutive (x := 0) (by decide)
  obtain ⟨T,ht⟩ := consecutive (x := 2) (by decide)
  have st : S ≠ T := by
    rintro rfl
    rw [hs] at ht
    exact (by decide : ({0,0+1} : Finset ℕ) ≠ {2,2+1}) ht
  let a := stamp (label S)
  let b := stamp (label T) + 2
  have es : pieces S = {a,a+1} := by simp [pieces,hs,a]
  have et : pieces T = {b,b+1} := by simp [pieces,ht,b,add_assoc]
  have dis (x) (h : x ∈ pieces S) (k : x ∈ pieces T) : False := by
    rcases sources h h k k rfl with z|z <;> exact st z.1
  rw [es,et] at dis
  have u : a ≠ b := fun e => dis a (by simp) (by simp [e])
  have v : a ≠ b+1 := fun e => dis a (by simp) (by simp [e])
  have w : a+1 ≠ b := fun e => dis b (by simp [← e]) (by simp)
  have ha : a ∈ pool := ⟨S,by simp [es]⟩
  have ha' : a+1 ∈ pool := ⟨S,by simp [es]⟩
  have hb : b ∈ pool := ⟨T,by simp [et]⟩
  have hb' : b+1 ∈ pool := ⟨T,by simp [et]⟩
  let P : Finset (ℕ × ℕ) := {(a,b+1),(b+1,a),(a+1,b),(b,a+1)}
  have card : P.card = 4 := by
    simp [P,u,v,w,w.symm,v.symm,u.symm]
  refine ⟨a+b+1,le_antisymm (self_cap _) ?_⟩
  rw [← card,← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (rep_set_finite pool pool _)
  intro p hp
  simp [P] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact ⟨ha,hb',by dsimp; omega⟩
  · exact ⟨hb',ha,by dsimp; omega⟩
  · exact ⟨ha',hb,by dsimp; omega⟩
  exact ⟨hb,ha',by dsimp; omega⟩

end ErdosTuranReflectedPatterns.Quantitative
