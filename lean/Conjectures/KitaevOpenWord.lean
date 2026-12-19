import Conjectures.KitaevNormalize
import Conjectures.KitaevOpenCost

/-!
# Realizing an open list as a representing word

At a full visit, a legal intermediate vector fixes the independent
letters whose neighbors all get full visits. The initial permutation of
independent letters is chosen after the rest of the walk is known.
-/

namespace KitaevTours.OpenList
open Finset Surplus Costs
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F : Costs V} {A S : Finset V}
  {x y i : V} {h g : V → ℕ} {w r : List V} {k t : ℕ}

private def seed (A : Finset V) : List V → List V
  | [] => []
  | v :: vs => seed (A.erase v) vs ++ if v ∈ A then [v] else []

private theorem mem_seed : x ∈ seed A w ↔ x ∈ A ∧ x ∈ w := by
  induction w generalizing A with
  | nil => simp [seed]
  | cons v vs ih =>
    by_cases e : x = v
    · subst v
      by_cases hv : x ∈ A <;> simp [seed,hv,ih]
    by_cases hv : v ∈ A <;> simp [seed,hv,e,ih]

private theorem seed_unique (A : Finset V) (w : List V) : (seed A w).Nodup := by
  induction w generalizing A with
  | nil => simp [seed]
  | cons v vs ih =>
    by_cases hv : v ∈ A
    · rw [seed,ite_eq_left hv,List.nodup_append']
      refine ⟨ih _,by simp,?_⟩
      intro z hz h
      exact (mem_erase.mp (mem_seed.mp hz).1).1 (List.mem_singleton.mp h)
    simpa [seed,hv] using ih (A.erase v)

private theorem seed_not_alt (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (hw : x ∈ w) : ¬Alternates x y (seed A w ++ w) := by
  induction w generalizing A with
  | nil => exact (List.not_mem_nil hw).elim
  | cons v vs ih =>
    intro alt
    by_cases h₁ : x = v
    · subst v
      rw [seed,ite_eq_left hx] at alt
      have bound := (alt (seed (A.erase x) vs) [x,x] vs (by simp)).1
      simp [hne] at bound
    by_cases h₂ : y = v
    · subst v
      rw [seed,ite_eq_left hy] at alt
      have bound := (alt (seed (A.erase y) vs) [y,y] vs (by simp)).2
      simp [hne.symm] at bound
    let p (z : V) := decide (z ≠ v)
    have px : p x := by simp [p,h₁]
    have py : p y := by simp [p,h₂]
    apply ih (mem_erase.mpr ⟨h₁,hx⟩) (mem_erase.mpr ⟨h₂,hy⟩)
      ((List.mem_cons.mp hw).resolve_left h₁)
    rw [← alternates_filter p px py]
    have h := (alternates_filter p px py).mpr alt
    by_cases hv : v ∈ A <;> simpa [seed,p,hv] using h

private def start (A : Finset V) (x : V) : ℕ := if x ∈ A then 1 else 0

def Hit (h : V → ℕ) (w : List V) (g : V → ℕ) : Prop :=
  ∃ p q, w = p ++ q ∧ after h p = g

theorem Hit.left (hit : Hit h w g) (r : List V) : Hit h (w ++ r) g := by
  obtain ⟨p,q,rfl,e⟩ := hit
  exact ⟨p,q ++ r,List.append_assoc ..,e⟩

theorem Hit.right {b : V → ℕ} (hit : Hit g r b) (e : after h w = g) :
    Hit h (w ++ r) b := by
  obtain ⟨p,q,rfl,he⟩ := hit
  exact ⟨w ++ p,q,(List.append_assoc ..).symm,by rw [after_append,e,he]⟩

theorem Hit.end_of (e : after h w = g) : Hit h w g :=
  ⟨w,[],by simp,e⟩

theorem Hit.spread {b : V → ℕ} (p : Hit h w g) (q : Hit h w b)
    (alt : Alternates x y w) : g x + b y ≤ g y + b x + 1 := by
  obtain ⟨u,v,he,rfl⟩ := p
  obtain ⟨l,s,he',rfl⟩ := q
  rcases List.append_eq_append_iff.mp (he.symm.trans he') with ⟨j,rfl,_⟩ | ⟨j,rfl,_⟩
  · have := alt u j s he'
    simp only [after,List.count_append]
    omega
  have := alt l j v he
  simp only [after,List.count_append]
  omega

private def lastPoint (F : Costs V) (i : V) (t : ℕ) (v : V) : ℕ :=
  2 - F.c i v + t

private def stop (F : Costs V) (S : Finset V) (i : V) (t : ℕ) : V → ℕ :=
  if i ∈ S then lastPoint F i t else F.point i t

/-- The two endpoint vectors and the prescribed intermediate comparisons
at every full visit. -/
private def Seen (G : SimpleGraph V) (A S : Finset V) (F : Costs V) (h : V → ℕ) (w : List V) (i : V) : Prop :=
  ∃ t, Hit h w (F.point i t) ∧ (i ∈ S → Hit h w (lastPoint F i t) ∧
    ∃ b : V → ℕ, Hit h w b ∧ (∀ a ∈ A, (∀ j, G.Adj a j → j ∈ S) → b a = F.point i t a) ∧
      ∀ y ∉ S, y ∉ A → F.c i y = 0 → b y = 2+t)

private theorem Seen.lift (seen : Seen G A S F h w i)
    (extend : ∀ b, Hit h w b → Hit g r b) : Seen G A S F g r i := by
  obtain ⟨t,first,full⟩ := seen
  refine ⟨t,extend _ first,fun hi => ?_⟩
  obtain ⟨final,b,mid,fixed,moved⟩ := full hi
  exact ⟨extend _ final,b,extend _ mid,fixed,moved⟩

variable [Fintype V]

omit [DecidableEq V] in
private theorem in_pos (H : Normalized G A D F) (hx : x ∈ A) (hne : x ≠ y) :
    1 ≤ F.c x y := by
  by_cases hy : y ∈ A
  · rw [H.between y hy x hx hne.symm]
  rw [H.adjusted x hx y hy]
  split <;> decide

private theorem start_legal (H : Normalized G A D F) : F.Legal (start A) := by
  intro x y
  by_cases e : x = y
  · subst y
    exact Nat.le_add_right _ _
  by_cases hx : x ∈ A
  · have := in_pos H hx e
    rw [show start A x = 1 from ite_eq_left hx]
    omega
  simp [start,hx]

private theorem seed_walk (H : Normalized G A D F) (cover : ∀ x ∈ A, x ∈ w) :
    F.Walk (fun _ => 0) (start A) (seed A w) := by
  constructor
  · funext x
    rw [after,zero_add,(seed_unique A w).count]
    by_cases hx : x ∈ A
    · simp [start,mem_seed,hx,cover x hx]
    simp [start,mem_seed,hx]
  intro p q he x y
  have unique := seed_unique A w
  rw [he] at unique
  by_cases e : x = y
  · subst y
    exact Nat.le_add_right _ _
  by_cases hp : x ∈ p
  · have hx := (mem_seed.mp (show x ∈ seed A w by rw [he]; exact List.mem_append_left q hp)).1
    have := in_pos H hx e
    have := List.nodup_iff_count_le_one.mp unique.of_append_left x
    simp only [after]
    omega
  simp [after,List.count_eq_zero_of_not_mem hp]

omit [Fintype V] [DecidableEq V] in
private theorem bound (F : Costs V) (x y : V) : F.c x y + F.c y x ≤ 2 := by
  by_cases e : x = y
  · simp [e,F.diag]
  have := F.pair x y e
  omega

omit [Fintype V] [DecidableEq V] in
private theorem last_legal (F : Costs V) (i : V) (t : ℕ) : F.Legal (lastPoint F i t) := by
  intro x y
  have := F.tri i x y
  unfold lastPoint
  omega

omit [DecidableEq V] in
/-- The largest legal vector below the prescribed coordinate caps. -/
private theorem envelope (F : Costs V) (cap : V → ℕ) :
    ∃ b, F.Legal b ∧ (∀ x, b x ≤ cap x) ∧
      ∀ x n, (∀ z, n ≤ cap z + F.c x z) → n ≤ b x := by
  have choose_min (x : V) : ∃ v, ∀ z, cap v + F.c x v ≤ cap z + F.c x z := by
    obtain ⟨v,_,hv⟩ := univ.exists_min_image (fun z => cap z + F.c x z) ⟨x,mem_univ x⟩
    exact ⟨v,fun z => hv z (mem_univ _)⟩
  choose p low using choose_min
  refine ⟨fun x => cap (p x) + F.c x (p x),?_,?_,fun x _ h => h (p x)⟩
  · intro x y
    dsimp only
    have := low x (p y)
    have := F.tri x y (p y)
    omega
  intro x
  simpa [F.diag] using low x x

private theorem midpoint (H : Normalized G A D F) (S : Finset V) (i : V) (t : ℕ) :
    ∃ b, F.Legal b ∧ (∀ x, F.point i t x ≤ b x) ∧ (∀ x, b x ≤ lastPoint F i t x) ∧
      (∀ a ∈ A, (∀ j, G.Adj a j → j ∈ S) → b a = F.point i t a) ∧
      ∀ y ∉ S, y ∉ A → F.c i y = 0 → b y = 2+t := by
  let cap (x : V) := if x ∈ A ∧ (∀ j, G.Adj x j → j ∈ S) then F.point i t x else lastPoint F i t x
  have range (x) : F.point i t x ≤ cap x ∧ cap x ≤ lastPoint F i t x := by
    have := bound F x i
    unfold cap point lastPoint
    split <;> omega
  obtain ⟨b,legal,upper,lower⟩ := envelope F cap
  have start_le (x) : F.point i t x ≤ b x := by
    apply lower
    intro z
    exact (F.legal_point i t x z).trans (Nat.add_le_add_right (range z).1 _)
  have end_ge (x) : b x ≤ lastPoint F i t x := (upper x).trans (range x).2
  refine ⟨b,legal,start_le,end_ge,?_,?_⟩
  · intro a ha keep
    exact ((upper a).trans_eq (ite_eq_left ⟨ha,keep⟩)).antisymm (start_le a)
  intro y hy ny zero
  refine le_antisymm (by simpa [lastPoint,zero] using end_ge y) (lower y _ ?_)
  intro z
  by_cases hz : z ∈ A ∧ (∀ j, G.Adj z j → j ∈ S)
  · have ne : z ≠ y := fun e => ny (e ▸ hz.1)
    have no : ¬G.Adj z y := fun e => hy (hz.2 _ e)
    have eq := (F.pair z y ne).resolve_left (fun e => no ((H.graph z y ne).mp e))
    have := F.tri z i y
    simp only [cap,ite_eq_left hz,point]
    omega
  have h := last_legal F i t y z
  simpa [cap,hz,lastPoint,zero] using h

private theorem visit (H : Normalized G A D F) (hh : F.Legal h)
    (head : ∀ x, h x ≤ F.point i t x) :
    ∃ w, F.Walk h (stop F S i t) w ∧ Seen G A S F h w i := by
  obtain ⟨p,hp⟩ := F.walk hh (F.legal_point i t) head
  by_cases hi : i ∈ S
  · obtain ⟨b,legal,low,high,fixed,moved⟩ := midpoint H S i t
    obtain ⟨q,hq⟩ := F.walk (F.legal_point i t) legal low
    obtain ⟨r,hr⟩ := F.walk legal (last_legal F i t) high
    have startMid := F.join hp hq
    have all := F.join startMid hr
    refine ⟨(p ++ q) ++ r,by simpa [stop,hi] using all,t,?_,fun _ => ?_⟩
    · exact ((Hit.end_of hp.1).left q).left r
    exact ⟨Hit.end_of all.1,b,(Hit.end_of startMid.1).left r,fixed,moved⟩
  exact ⟨p,by simpa [stop,hi] using hp,t,Hit.end_of hp.1,fun he => (hi he).elim⟩

private theorem next_le (H : Normalized G A D F) (t : ℕ) (hne : i ≠ y) (x : V) :
    stop F S i t x ≤ F.point y (t + step G S F i y) x := by
  by_cases hi : i ∈ S
  · have tri := F.tri i x y
    have pair := F.pair i y hne
    by_cases e : G.Adj i y
    · simp only [stop,ite_eq_left hi,lastPoint,point,step,ite_eq_left (And.intro hi e)]
      omega
    have he := pair.resolve_left (fun h => e ((H.graph i y hne).mp h))
    simp [stop,hi,lastPoint,point,step,e]
    omega
  have := F.tri x y i
  simp [stop,hi,point,step]
  omega

private theorem realize (H : Normalized G A D F) (hh : F.Legal h)
    (head : ∀ x, h x ≤ F.point i t x) (vs : List V) (unique : (i :: vs).Nodup)
    (budget : t + cost G S F i vs + 2 ≤ k) :
    ∃ w, F.Walk h (fun _ => k) w ∧ ∀ v ∈ i :: vs, Seen G A S F h w v := by
  induction vs generalizing i t h with
  | nil =>
    obtain ⟨p,hp,seen⟩ := visit (S := S) H hh head
    have le (x) : stop F S i t x ≤ k := by
      have := bound F x i
      rw [cost] at budget
      unfold stop
      split <;> simp only [lastPoint,point] <;> omega
    have legal := hp.2 p [] (by simp)
    rw [hp.1] at legal
    obtain ⟨q,hq⟩ := F.walk legal (g := fun _ => k) (by intro x y; exact Nat.le_add_right _ _) le
    refine ⟨p ++ q,F.join hp hq,?_⟩
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact seen.lift (fun _ h' => h'.left q)
  | cons y ys ih =>
    obtain ⟨p,hp,seen⟩ := visit (S := S) H hh head
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp unique
    have hne : i ≠ y := fun e => ne (List.mem_cons.mpr (.inl e))
    have legal := hp.2 p [] (by simp)
    rw [hp.1] at legal
    rw [cost,← Nat.add_assoc] at budget
    obtain ⟨q,hq,later⟩ := ih legal (next_le H t hne) tail budget
    refine ⟨p ++ q,F.join hp hq,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv'
    · exact seen.lift (fun _ h' => h'.left q)
    exact (later v hv').lift (fun _ h' => h'.right hp.1)

private theorem cross (H : Normalized G A D F)
    (skip : ∀ y ∉ S, y ∉ A → ∀ a ∈ A, ¬G.Adj a y → ∀ j, G.Adj a j → j ∈ S)
     (hx : x ∈ A) (hy : y ∉ A)
    (seen : ∀ v ∉ A, Seen G A S F (fun _ => 0) w v)
    (alt : Alternates x y w) : G.Adj x y := by
  obtain ⟨t,first,full⟩ := seen y hy
  by_cases hs : y ∈ S
  · have he := first.spread (full hs).1 alt
    simp only [point,lastPoint,F.diag] at he
    have ne : x ≠ y := fun e => hy (e ▸ hx)
    have := bound F y x
    exact (H.graph _ _ ne).mp ((F.pair _ _ ne).resolve_right (by omega))
  by_contra no
  have keep := skip y hs hy x hx no
  by_cases b : Below G F x y
  · have e₁ : F.c x y = 1 := by rw [H.adjusted x hx y hy,ite_eq_left b]
    obtain ⟨u,e,zero⟩ := b
    have hu : u ∉ A := fun hu => by
      have := H.between x hx u hu e.ne
      have := H.source x hx u e
      omega
    obtain ⟨t',_,full'⟩ := seen u hu
    obtain ⟨_,m,mid,fixed,moved⟩ := full' (keep _ e)
    have h := first.spread mid alt
    have e₂ := (H.graph _ _ e.ne).mpr e
    have := H.source _ hx _ e
    rw [fixed _ hx keep,moved _ hs hy zero] at h
    simp only [point,F.diag] at h
    omega
  have initial : Hit (fun _ => 0) w (fun _ => 0) := ⟨[],w,rfl,after_nil _⟩
  have h := first.spread initial alt
  have := H.adjusted x hx y hy
  rw [ite_eq_right b] at this
  simp only [point,F.diag] at h
  omega

/-- An open list visiting all non-source letters realizes a uniform
representing word. A transition out of a neighborhood letter across a
graph edge costs one extra unit. The two end positions cost two in total. -/
theorem short_word (H : Normalized G A D F)
    (skip : ∀ y ∉ S, y ∉ A → ∀ a ∈ A, ¬G.Adj a y → ∀ j, G.Adj a j → j ∈ S)
    (u : V) (vs : List V)
    (unique : (u :: vs).Nodup) (cover : ∀ v, v ∈ u :: vs ↔ v ∉ A)
    (budget : cost G S F u vs + 2 ≤ k) :
    ∃ out : List V, (∀ x, out.count x = k) ∧ Represents G out := by
  have nu := (cover u).mp List.mem_cons_self
  have low (x) : start A x ≤ F.point u 0 x := by
    by_cases hx : x ∈ A
    · have ne : x ≠ u := fun h => nu (h ▸ hx)
      simpa [start,hx,point] using in_pos H hx ne
    simp [start,hx]
  obtain ⟨w,walk,seen⟩ := realize (S := S) H (start_legal H) low vs unique (k := k) (by omega)
  have present (x) (hx : x ∈ A) : x ∈ w := by
    have h := congrFun walk.1 x
    simp [after,start,hx] at h
    exact List.count_pos_iff.mp (by omega)
  have init := seed_walk H present
  let out := seed A w ++ w
  have hw : F.Walk (fun _ => 0) (fun _ => k) out := F.join init walk
  have targets (v) (hv : v ∉ A) : Seen G A S F (fun _ => 0) out v :=
    (seen v ((cover v).mpr hv)).lift (fun _ h' => h'.right init.1)
  have copies (x) : out.count x = k := by simpa [after] using congrFun hw.1 x
  refine ⟨out,copies,fun x => List.count_pos_iff.mp (by rw [copies]; omega),?_⟩
  intro x y ne
  rw [← alternates_iff ne]
  refine ⟨fun alt => ?_,fun edge => F.edge_alternates hw x y ((H.graph _ _ ne).mpr edge)⟩
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A
    · exact (seed_not_alt hx hy ne (present x hx) alt).elim
    exact cross H skip hx hy targets alt
  by_cases hy : y ∈ A
  · exact (cross H skip hy hx targets (fun p q r h => (alt p q r h).symm)).symm
  have visits (v) (hv : v ∉ A) : F.Visits (fun _ => 0) out v := by
    obtain ⟨t,⟨p,q,e,eq⟩,_⟩ := targets _ hv
    exact ⟨p,q,t,e,eq⟩
  have he := F.visits_force (visits _ hx) (visits _ hy) alt
  exact (H.graph _ _ ne).mp ((F.pair _ _ ne).resolve_right (by omega))

theorem word (H : Normalized G A D F) (u : V) (vs : List V)
    (unique : (u :: vs).Nodup) (cover : ∀ v, v ∈ u :: vs ↔ v ∉ A)
    (budget : cost G (neighbors G A) F u vs + 2 ≤ k) :
    ∃ out : List V, (∀ x, out.count x = k) ∧ Represents G out :=
  short_word H (fun _ _ _ a ha _ _ e => mem_neighbors.mpr ⟨a,ha,e⟩) u vs unique cover budget

end
end KitaevTours.OpenList
