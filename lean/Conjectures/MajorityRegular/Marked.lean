module

public import Conjectures.MajorityRegular.Incident

/-!
# Majority three-colorings via marked single arcs at degree five

Omit selected single arcs from the primary potential on neighbouring
pairs. Among optima prefer fewer matching digons, then fewer matching
marked arcs. Changes at bad vertices need only preserve the first cost.
-/

@[expose] public section

namespace RegularMajority.Marked
noncomputable section
open Finset RegularMajority.Incident
open scoped Classical

variable {V : Type*} [Fintype V]
abbrev Graph (V : Type*) := V → V → Prop
abbrev same (V : Type*) : Scheme V := fun _ _ => Equiv.refl _
abbrev deg (G : Graph V) (x : V) := (univ.filter (G x)).card
abbrev hits (G : Graph V) (c : Paint V) (x : V) (a : Label) := out G (same V) c x a
abbrev fails (G : Graph V) (c : Paint V) (x : V) := Bad G (same V) (fun _ => 3) c x

def digon (G : Graph V) : Graph V := fun x y => G x y ∧ G y x
def single (G : Graph V) : Graph V := fun x y => G x y ∧ ¬ G y x
def pairs (G M : Graph V) : Graph V :=
  fun x y => (G x y ∧ ¬ M x y) ∨ (G y x ∧ ¬ M y x)
def predOnly (G M : Graph V) : Graph V :=
  fun x y => G y x ∧ ¬ G x y ∧ ¬ M y x

structure Data (G M : Graph V) : Prop where
  loopless : ∀ x, ¬ G x x
  outgoing : ∀ x, deg G x = 5
  incoming : ∀ x, deg (flip G) x = 5
  mark : ∀ x y, M x y → single G x y
  budget : ∀ x, 1 + 2 * deg M x ≤ deg (digon G) x + deg (flip M) x

variable {G M : Graph V} {c g : Paint V} {x y : V}

lemma hits_count (G : Graph V) (c : Paint V) (x : V) (a : Label) :
    hits G c x a = (univ.filter fun y => G x y ∧ c y = a).card := by
  rw [card_filter]
  rfl

lemma hits_le (G : Graph V) (c : Paint V) (x : V) (a : Label) :
    hits G c x a ≤ deg G x := by
  rw [hits_count]
  exact card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)

lemma contains_hit (h : G x y) (e : c y = a) : 0 < hits G c x a := by
  rw [hits_count]
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h,e⟩⟩

lemma every_hit (h : hits G c x a = deg G x) (e : G x y) : c y = a := by
  rw [hits_count] at h
  have sub : (univ.filter fun y => G x y ∧ c y = a) ⊆ univ.filter (G x) :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have eq := eq_of_subset_of_card_le sub h.ge
  have i : y ∈ univ.filter (G x) := mem_filter.mpr ⟨mem_univ _,e⟩
  rw [← eq] at i
  exact (mem_filter.mp i).2.2

lemma hits_sum (G : Graph V) (c : Paint V) (x : V) :
    ∑ a, hits G c x a = deg G x := by
  simp only [hits_count,deg,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases h : G x y <;> simp [h]

lemma inc_symm (G : Graph V) (sym : ∀ x y, G x y ↔ G y x)
    (c : Paint V) (x : V) (a : Label) :
    inc G (same V) c x a = 2 * hits G c x a := by
  rw [inc,two_mul]
  congr 1
  apply sum_congr rfl
  intro y _
  simp only [arc,same,Equiv.refl_apply,← sym x y,eq_comm (a := a)]
  by_cases h : G x y ∧ c y = a <;> simp [h]

lemma Data.loop (D : Data G M) : ∀ x, ¬pairs G M x x := by
  intro x
  simp [pairs,D.loopless]

lemma Data.arcs (D : Data G M) (x : V) :
    deg (pairs G M) x + deg (digon G) x + deg M x + deg (flip M) x = 10 := by
  have h : deg G x + deg (flip G) x = 10 := by rw [D.outgoing,D.incoming]
  rw [← h]
  simp only [deg,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have e := D.mark x y
  have f := D.mark y x
  unfold single at e f
  simp only [flip,pairs,digon]
  by_cases h : M x y
  · simp [h,(e h).1,(e h).2,show ¬ M y x from fun k => (e h).2 (f k).1]
  by_cases j : M y x
  · simp [j,h,(f j).1,(f j).2]
  by_cases g : G x y <;> by_cases k : G y x <;> simp [h,j,g,k]

lemma Data.incoming_bound (D : Data G M) (x : V) :
    deg (digon G) x + deg (flip M) x ≤ 5 := by
  rw [← D.incoming x]
  simp only [deg,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have f := D.mark y x
  unfold single at f
  simp only [digon,flip]
  by_cases h : M y x
  · simp [h,(f h).1,(f h).2]
  · by_cases e : G y x <;> by_cases e' : G x y <;> simp [e,e',h]

lemma Data.matches (D : Data G M) (c : Paint V) (x : V) (a : Label) :
    hits (pairs G M) c x a + hits M c x a =
      hits G c x a + hits (predOnly G M) c x a := by
  simp only [hits_count,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have e := D.mark x y
  have f := D.mark y x
  unfold single at e f
  simp only [pairs,predOnly]
  by_cases h : M x y
  · simp [h,(e h).1,(e h).2,show ¬ M y x from fun k => (e h).2 (f k).1]
  by_cases j : M y x
  · simp [j,h,(f j).1,(f j).2]
  by_cases g : G x y <;> by_cases k : G y x <;> simp [h,j,g,k]

lemma Data.digons (D : Data G M) (c : Paint V) (x : V) (a : Label) :
    hits (digon G) c x a ≤ hits (pairs G M) c x a := by
  rw [hits_count,hits_count]
  apply card_le_card
  intro y hy
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  obtain ⟨⟨e,f⟩,h⟩ := show digon G x y ∧ c y = a from (mem_filter.mp hy).2
  exact ⟨Or.inl ⟨e,fun m => (D.mark x y m).2 f⟩,h⟩

abbrev Opt (G M : Graph V) (g : Paint V) := MinCost (pairs G M) (same V) g

lemma Data.delta (D : Data G M) (c : Paint V) (x : V) (a : Label) :
    cost (pairs G M) (same V) (put c x a) + 2 * hits (pairs G M) c x (c x) =
    cost (pairs G M) (same V) c + 2 * hits (pairs G M) c x a := by
  have h := change_cost D.loop (same V) c x a
  have s (u v) : pairs G M u v ↔ pairs G M v u := or_comm
  rwa [inc_symm _ s,inc_symm _ s] at h

lemma Data.low (D : Data G M) (hc : Opt G M c) (x : V) (a : Label) :
    hits (pairs G M) c x (c x) ≤ hits (pairs G M) c x a := by
  have h := D.delta c x a
  have h' := hc (put c x a)
  omega

lemma Data.flat (D : Data G M) (hc : Opt G M c)
    (hb : 3 ≤ hits (pairs G M) c x (c x) + deg M x) :
    deg (digon G) x + deg (flip M) x = 1 + 2 * deg M x ∧
    (∀ a, hits (pairs G M) c x a + deg M x = 3) ∧
    (∀ a, Opt G M (put c x a)) := by
  have sum := hits_sum (pairs G M) c x
  rw [Fin.sum_univ_three] at sum
  have ar := D.arcs x
  have bud := D.budget x
  have h0 := D.low hc x 0
  have h1 := D.low hc x 1
  have h2 := D.low hc x 2
  have eq (a : Label) : hits (pairs G M) c x a + deg M x = 3 := by
    rcases labels a with rfl | rfl | rfl <;> omega
  refine ⟨by omega,eq,?_⟩
  intro a f
  have := D.delta c x a
  have := hc f
  have := eq a
  have := eq (c x)
  omega

lemma Data.bad (D : Data G M) (hc : Opt G M c) (hx : fails G c x) :
    deg (digon G) x + deg (flip M) x = 1 + 2 * deg M x ∧
    (∀ a, Opt G M (put c x a)) ∧
    (∀ y, M x y → c y = c x) ∧
    (∀ y, predOnly G M x y → c y ≠ c x) := by
  have h := D.matches c x (c x)
  have m := hits_le M c x (c x)
  change 3 ≤ hits G c x (c x) at hx
  obtain ⟨q,p,z⟩ := D.flat hc (x := x) (by omega)
  have t := p (c x)
  refine ⟨q,z,fun _ e => every_hit (by omega) e,?_⟩
  intro y hy he
  have h' := contains_hit hy he
  omega

def Best (G M : Graph V) (g : Paint V) : Prop :=
  Opt G M g ∧
  (∀ d, Opt G M d → cost (digon G) (same V) g ≤ cost (digon G) (same V) d) ∧
  (∀ d, Opt G M d → cost (digon G) (same V) g = cost (digon G) (same V) d →
    cost M (same V) g ≤ cost M (same V) d)

lemma best_exists (G M : Graph V) : ∃ g, Best G M g := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ (cost (pairs G M) (same V)) univ_nonempty
  let S := univ.filter (Opt G M)
  have ne : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,fun d => ha d (mem_univ _)⟩⟩
  obtain ⟨b,hb,k⟩ := exists_min_image S (cost (digon G) (same V)) ne
  let T := S.filter fun d => cost (digon G) (same V) b = cost (digon G) (same V) d
  have ne' : T.Nonempty := ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨g,hg,z⟩ := exists_min_image T (cost M (same V)) ne'
  obtain ⟨hs,e⟩ := mem_filter.mp hg
  refine ⟨g,(mem_filter.mp hs).2,?_,?_⟩
  · intro d hd
    exact e.ge.trans (k d (mem_filter.mpr ⟨mem_univ _,hd⟩))
  · intro d hd f
    exact z d (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,e.trans f⟩)

lemma Data.secondary (D : Data G M) (hg : Best G M g)
    (fre : ∀ a, Opt G M (put g x a)) (a : Label) :
    hits (digon G) g x (g x) ≤ hits (digon G) g x a ∧
      (hits (digon G) g x (g x) = hits (digon G) g x a →
        inc M (same V) g x (g x) ≤ inc M (same V) g x a) := by
  have h := hg.2.1 _ (fre a)
  have hl (x) : ¬digon G x x := fun e => D.loopless x e.1
  have s (u v) : digon G u v ↔ digon G v u := and_comm
  have eq := change_cost hl (same V) g x a
  rw [inc_symm _ s,inc_symm _ s] at eq
  refine ⟨by omega,?_⟩
  intro e
  have z := hg.2.2 _ (fre a) (by omega)
  have m := change_cost (G := M) (fun x k => D.loopless x (D.mark x x k).1) (same V) g x a
  omega

/-- At any tight vertex, matching a digon at the initial optimum
precludes matching two digons or three successors there. -/
lemma Data.initial (D : Data G M) (hg : Best G M g)
    (eq : deg (digon G) x + deg (flip M) x = 1 + 2 * deg M x)
    (hd : 0 < hits (digon G) g x (g x)) :
    hits (digon G) g x (g x) = 1 ∧ hits G g x (g x) < 3 := by
  have ar := D.arcs x
  have inb := D.incoming_bound x
  have dh : deg (digon G) x + deg M x ≤ 5 := by
    rw [← D.outgoing x]
    simp only [deg,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    have f := D.mark x y
    unfold single at f
    simp only [digon]
    by_cases h : M x y
    · simp [h,(f h).1,(f h).2]
    · by_cases e : G y x <;> by_cases e' : G x y <;> simp [e,e',h]
  have bound : deg (digon G) x ≤ 3 := by omega
  have hs := hits_sum (digon G) g x
  rw [Fin.sum_univ_three] at hs
  constructor
  · by_contra hn
    have cap := hits_le (digon G) g x (g x)
    have d := D.digons g x (g x)
    have fre := (D.flat hg.1 (x := x) (by omega)).2.2
    have h0 := (D.secondary hg fre 0).1
    have h1 := (D.secondary hg fre 1).1
    have h2 := (D.secondary hg fre 2).1
    omega
  · by_contra! hb
    obtain ⟨_,fre,hit,_⟩ := D.bad hg.1 (show fails G g x from hb)
    have q0 := D.secondary hg fre 0
    have q1 := D.secondary hg fre 1
    have q2 := D.secondary hg fre 2
    have mr : deg M x ≤ inc M (same V) g x (g x) := by
      have m : hits M g x (g x) = deg M x := by
        rw [hits_count]
        have e : (fun y => M x y ∧ g y = g x) = M x :=
          funext fun y => propext ⟨And.left,fun k => ⟨k,hit y k⟩⟩
        simp only [e,deg]
      exact m.ge.trans (Nat.le_add_right _ _)
    have sum : (∑ a, inc M (same V) g x a) = deg M x + deg (flip M) x :=
      sum_inc M (same V) g x
    rw [Fin.sum_univ_three] at sum
    have f0 := q0.2 (by omega)
    have f1 := q1.2 (by omega)
    have f2 := q2.2 (by omega)
    omega

/-- In a set with an initially matching incoming single arc at
each vertex, either nobody has moved or one marked arc permanently
prevents its tail from making a first move. -/
def Guard (G M : Graph V) (g c : Paint V) : Prop :=
  ∀ S : Finset V, S.Nonempty →
    (∀ y ∈ S, ∃ x ∈ S, single G x y ∧ g x = g y) →
    (∀ x ∈ S, c x = g x) ∨
    ∃ x ∈ S, ∃ y, M x y ∧ g x = g y ∧ c x = g x ∧ c y ≠ g x

lemma Data.guard (D : Data G M) (hc : Opt G M c) (lock : Guard G M g c)
    (hx : fails G c x) (ha : a ≠ g x) : Guard G M g (put c x a) := by
  obtain ⟨_,_,m,p⟩ := D.bad hc hx
  intro S ne pred
  rcases lock S ne pred with fix | ⟨u,hu,v,e,eq,h,k⟩
  · by_cases h : x ∈ S
    · obtain ⟨z,hz,⟨f,b⟩,eq⟩ := pred x h
      have l : z ≠ x := by rintro rfl; exact D.loopless _ f
      have j : M z x := by
        by_contra n
        exact p z ⟨f,b,n⟩ (by rw [fix z hz,eq,fix x h])
      right
      refine ⟨z,hz,x,j,eq,?_,?_⟩
      · rw [put_else _ _ _ l,fix z hz]
      · rw [put_here,eq]
        exact ha
    left
    intro z hz
    rw [put_else _ _ _ (show z ≠ x by rintro rfl; exact h hz),fix z hz]
  · right
    have l : u ≠ x := by
      rintro rfl
      exact k ((m v e).trans h)
    refine ⟨u,hu,v,e,eq,by rw [put_else _ _ _ l,h],?_⟩
    by_cases q : v = x
    · subst v
      rw [put_here,eq]
      exact ha
    rw [put_else _ _ _ q]
    exact k

variable {C : Finset (Paint V)}

structure Region (G M : Graph V) (g : Paint V) (C : Finset (Paint V)) : Prop where
  ne : C.Nonempty
  opt : ∀ c ∈ C, Opt G M c
  guard : ∀ c ∈ C, Guard G M g c
  step : ∀ c ∈ C, ∀ x, fails G c x → ∀ a, a ≠ g x → put c x a ∈ C

structure Stable (G M : Graph V) (g : Paint V) (C : Finset (Paint V)) : Prop
    extends Region G M g C where
  least : ∀ A, Region G M g A → C.card ≤ A.card

lemma Data.stable (D : Data G M) (hg : Best G M g) : ∃ C, Stable G M g C := by
  let R := univ.filter fun c => Opt G M c ∧ Guard G M g c
  have mem (c) : c ∈ R ↔ Opt G M c ∧ Guard G M g c := by simp [R]
  have h : Region G M g R := by
    refine ⟨⟨g,(mem g).2 ⟨hg.1,fun _ _ _ => Or.inl fun _ _ => rfl⟩⟩,
      fun c hc => ((mem c).1 hc).1,fun c hc => ((mem c).1 hc).2,?_⟩
    intro c hc x hx a ha
    obtain ⟨o,k⟩ := (mem c).1 hc
    exact (mem _).2 ⟨(D.bad o hx).2.1 a,D.guard o k hx ha⟩
  let A := univ.filter (Region G M g)
  have ne : A.Nonempty := ⟨R,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨C,hC,low⟩ := exists_min_image A card ne
  exact ⟨C,(mem_filter.mp hC).2,fun T t => low T (mem_filter.mpr ⟨mem_univ _,t⟩)⟩

lemma Stable.stays (h : Stable G M g C) (P : Paint V → Prop)
    (ne : ∃ c ∈ C, P c)
    (keep : ∀ c ∈ C, P c → ∀ x, fails G c x → ∀ a, a ≠ g x → P (put c x a)) :
    ∀ d ∈ C, P d := by
  let R := C.filter P
  have b : Region G M g R := by
    refine ⟨?_,fun c hc => h.opt c (mem_filter.mp hc).1,
      fun c hc => h.guard c (mem_filter.mp hc).1,?_⟩
    · obtain ⟨c,hc,hp⟩ := ne
      exact ⟨c,mem_filter.mpr ⟨hc,hp⟩⟩
    · intro c hc x hx a ha
      obtain ⟨k,p⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨h.step c k x hx a ha,keep c k p x hx a ha⟩
  intro d hd
  by_contra q
  exact (h.least R b).not_gt (card_lt_card (filter_ssubset.mpr ⟨d,hd,q⟩))

abbrev active (G : Graph V) (C : Finset (Paint V)) (x : V) :=
  ∃ c ∈ C, fails G c x

lemma Stable.varies (h : Stable G M g C) {d : Paint V}
    (hc : c ∈ C) (hd : d ∈ C) (e : c x ≠ d x) : active G C x := by
  by_contra n
  have k := h.stays (fun f => f x = c x) ⟨c,hc,rfl⟩ (by
    intro f hf eq y hy a _
    have ne : x ≠ y := by rintro rfl; exact n ⟨f,hf,hy⟩
    rw [put_else _ _ _ ne,eq])
  exact e (k d hd).symm

lemma Stable.avoids (h : Stable G M g C) (hx : active G C x) :
    ∀ c ∈ C, c x ≠ g x := by
  obtain ⟨c,hc,hx⟩ := hx
  obtain ⟨a,ha⟩ : ∃ a : Label, a ≠ g x := exists_ne _
  refine h.stays (fun f => f x ≠ g x)
    ⟨_,h.step c hc x hx a ha,by simpa using ha⟩ ?_
  intro d _ ne y _ b hb
  by_cases e : x = y
  · subst y
    simpa using hb
  rwa [put_else _ _ _ e]

lemma Stable.departs (h : Stable G M g C) (hx : active G C x)
    (a : Label) (ha : a ≠ g x) : ∃ c ∈ C, c x = a ∧ fails G c x := by
  obtain ⟨c,hc,bad⟩ := hx
  by_contra n
  have k := h.stays (fun f => f x = a)
    ⟨_,h.step c hc x bad a ha,put_here _ _ _⟩ (by
      intro d hd e y hy b _
      have ne : x ≠ y := by rintro rfl; exact n ⟨d,hd,e,hy⟩
      rwa [put_else _ _ _ ne])
  obtain ⟨b,hb,hba⟩ := spare (g x) a
  exact hba (by simpa using k _ (h.step c hc x bad b hb))

lemma Stable.sink (h : Stable G M g C) (ha : ∃ x, active G C x) :
    ∃ x, active G C x ∧ ∀ y, active G C y → G x y → g x = g y → G y x := by
  by_contra! n
  let S := univ.filter (active G C)
  have mem (x) : x ∈ S ↔ active G C x := by simp [S]
  obtain ⟨x,hx⟩ := ha
  have ne : S.Nonempty := ⟨x,(mem x).2 hx⟩
  have next (u) (hu : u ∈ S) : ∃ v ∈ S, single G u v ∧ g u = g v := by
    obtain ⟨v,hv,e,a,b⟩ := n u ((mem u).1 hu)
    exact ⟨v,(mem v).2 hv,⟨e,b⟩,a⟩
  obtain ⟨T,sub,nt,pred⟩ := incoming_core S ne next
  obtain ⟨c,hc⟩ := h.ne
  have never (z) (hz : z ∈ T) := h.avoids ((mem z).1 (sub hz)) c hc
  rcases h.guard c hc T nt pred with fix | ⟨u,hu,_,_,_,k,_⟩
  · obtain ⟨v,hv⟩ := nt
    exact never v hv (fix v hv)
  exact never u hu k

lemma Stable.initial_label (h : Stable G M g C) {d : Paint V}
    (hc : c ∈ C) (hd : d ∈ C) (e : c x ≠ d x)
    (m : c y = c x) (n : d y = d x) : active G C y ∧ g x = g y := by
  have hx := h.varies hc hd e
  have hy := h.varies hc hd (show c y ≠ d y by rw [m,n]; exact e)
  refine ⟨hy,identify _ _ _ _ e (h.avoids hx c hc) (h.avoids hx d hd) ?_ ?_⟩
  · rw [← m]
    exact h.avoids hy c hc
  · rw [← n]
    exact h.avoids hy d hd

lemma Stable.digon_hit (h : Stable G M g C) (D : Data G M)
    (sink : ∀ y, active G C y → G x y → g x = g y → G y x)
    (hc : c ∈ C) (bad : fails G c x) :
    ∃ y, active G C y ∧ digon G x y ∧ g x = g y ∧ c y = c x := by
  obtain ⟨b,hb,ne⟩ := spare (g x) (c x)
  obtain ⟨d,hd,e,k⟩ := h.departs ⟨c,hc,bad⟩ b hb
  have outdeg : (univ.filter (G x)).card < 2 * (fun _ : V => 3) x := by
    change deg G x < 2 * 3
    rw [D.outgoing]
    decide
  obtain ⟨y,edge,f,q⟩ := common_arc outdeg bad k
  change c y = c x at f
  change d y = d x at q
  obtain ⟨hy,j⟩ := h.initial_label hc hd (show c x ≠ d x by rw [e]; exact ne.symm) f q
  exact ⟨y,hy,⟨edge,sink y hy edge j⟩,j,f⟩

lemma Stable.tight (h : Stable G M g C) (D : Data G M) (hx : active G C x) :
    deg (digon G) x + deg (flip M) x = 1 + 2 * deg M x := by
  obtain ⟨c,hc,b⟩ := hx
  exact (D.bad (h.opt c hc) b).1

lemma Stable.partner (h : Stable G M g C) (D : Data G M) (hg : Best G M g)
    (hx : active G C x) (sink : ∀ y, active G C y → G x y → g x = g y → G y x) :
    ∃ y, active G C y ∧ digon G x y ∧ g x = g y ∧
      ∀ c ∈ C, fails G c x → c y = c x := by
  obtain ⟨c,hc,bad⟩ := hx
  obtain ⟨y,hy,e,j,_⟩ := h.digon_hit D sink hc bad
  refine ⟨y,hy,e,j,?_⟩
  intro d hd f
  obtain ⟨z,_,ez,jz,k⟩ := h.digon_hit D sink hd f
  have one := (D.initial hg (h.tight D ⟨c,hc,bad⟩) (contains_hit e j.symm)).1
  rw [hits_count] at one
  obtain ⟨w,hw⟩ := card_eq_one.mp one
  have eq (u) (edge : digon G x u) (m : g x = g u) : u = w :=
    mem_singleton.mp (hw ▸ (show u ∈ (univ.filter fun v => digon G x v ∧ g v = g x)
      from mem_filter.mpr ⟨mem_univ _,edge,m.symm⟩))
  rw [(eq y e j).trans (eq z ez jz).symm]
  exact k

/-- After x leaves while matching y, y must leave that color at a
time when x does not match it. Otherwise x could never move again. -/
lemma Stable.missed (h : Stable G M g C) (D : Data G M)
    (hx : active G C x) (edge : G x y) (matchAt : ∀ c ∈ C, fails G c x → c y = c x)
    (a : Label) (ha : a ≠ g x) :
    ∃ d ∈ C, d y = a ∧ d x ≠ a ∧ fails G d y := by
  have ne : y ≠ x := by rintro rfl; exact D.loopless _ edge
  obtain ⟨c,hc,eq,bad⟩ := h.departs hx a ha
  obtain ⟨b,hb,hba⟩ := spare (g x) a
  have e := matchAt c hc bad
  let P := fun d : Paint V => d y = a ∧ d x ≠ a
  have start : P (put c x b) := by
    unfold P
    rw [put_else _ _ _ ne,put_here]
    exact ⟨e.trans eq,hba⟩
  by_contra k
  have fixed : ∀ d ∈ C, P d := by
    refine h.stays P ⟨_,h.step c hc x bad b hb,start⟩ ?_
    intro d hd p z hz s _
    have zy : y ≠ z := by rintro rfl; exact k ⟨d,hd,p.1,p.2,hz⟩
    have zx : x ≠ z := by
      rintro rfl
      exact p.2 ((matchAt d hd hz).symm.trans p.1)
    unfold P
    rw [put_else _ _ _ zy,put_else _ _ _ zx]
    exact p
  exact (fixed c hc).2 eq

/-- Two departures from different colors, both missing a particular
initially matching successor, force at least three initial matches. -/
lemma Stable.two_misses (h : Stable G M g C) (D : Data G M)
    (edge : G y x) (matchInit : g x = g y)
    {d : Paint V} (hc : c ∈ C) (hd : d ∈ C)
    (ne : c y ≠ d y) (ec : c x ≠ c y) (ed : d x ≠ d y)
    (bc : fails G c y) (bd : fails G d y) : 3 ≤ hits G g y (g y) := by
  let L (p : Paint V) := univ.filter fun u => G y u ∧ p u = p y
  have mem (p : Paint V) (u) : u ∈ L p ↔ G y u ∧ p u = p y := by simp [L]
  have count (p : Paint V) : hits G p y (p y) = (L p).card := hits_count _ _ _ _
  have lt : (L c ∪ L d).card < 5 := by
    rw [← D.outgoing y]
    apply card_lt_card
    constructor
    · intro u hu
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases mem_union.mp hu with h | h
      · exact ((mem c u).1 h).1
      · exact ((mem d u).1 h).1
    · intro sub
      rcases mem_union.mp (sub (mem_filter.mpr ⟨mem_univ x,edge⟩)) with hc | hd
      · exact ec ((mem c x).1 hc).2
      · exact ed ((mem d x).1 hd).2
  have small : (L c ∩ L d).card < (L g).card := by
    apply card_lt_card
    constructor
    · intro u hu
      obtain ⟨i,j⟩ := mem_inter.mp hu
      obtain ⟨e,m⟩ := (mem c u).1 i
      exact (mem g u).2 ⟨e,(h.initial_label hc hd ne m ((mem d u).1 j).2).2.symm⟩
    · intro sub
      have cx := (mem_inter.mp (sub ((mem g x).2 ⟨edge,matchInit⟩))).1
      exact ec ((mem c x).1 cx).2
  have sum := card_union_add_card_inter (L c) (L d)
  change 3 ≤ hits G c y (c y) at bc
  change 3 ≤ hits G d y (d y) at bd
  rw [count] at bc bd ⊢
  omega

lemma Stable.no_moves (h : Stable G M g C) (D : Data G M) (hg : Best G M g) :
    ¬∃ x, active G C x := by
  intro q
  obtain ⟨x,hx,sink⟩ := h.sink q
  obtain ⟨y,hy,e,f,m⟩ := h.partner D hg hx sink
  obtain ⟨a,ha⟩ : ∃ a : Label, a ≠ g x := exists_ne _
  obtain ⟨b,hb,hba⟩ := spare (g x) a
  obtain ⟨c,hc,ca,cx,bc⟩ := h.missed D hx e.1 m a ha
  obtain ⟨d,hd,db,dx,bd⟩ := h.missed D hx e.1 m b hb
  have bad := h.two_misses D e.2 f hc hd
    (by rw [ca,db]; exact hba.symm) (by rwa [ca]) (by rwa [db]) bc bd
  have back : digon G y x := ⟨e.2,e.1⟩
  exact (D.initial hg (h.tight D hy) (contains_hit back f)).2.not_ge bad

/-- A marked-arc certificate for a majority coloring at degree five. -/
theorem marked_five (G M : V → V → Prop) (loopless : ∀ x, ¬G x x)
    (ho : ∀ x, (univ.filter (G x)).card = 5)
    (hi : ∀ y, (univ.filter fun x => G x y).card = 5)
    (hm : ∀ x y, M x y → G x y ∧ ¬G y x)
    (budget : ∀ x, 1 + 2 * (univ.filter (M x)).card ≤
      (univ.filter fun y => G x y ∧ G y x).card + (univ.filter fun y => M y x).card) :
    ∃ c : V → Fin 3, ∀ x, ((univ.filter (G x)).filter fun y => c y = c x).card ≤ 2 := by
  have count (x) :
      deg (digon G) x = (univ.filter fun y => G x y ∧ G y x).card := by
    apply congrArg Finset.card
    ext y
    simp [digon]
  have D : Data G M := ⟨loopless,ho,hi,hm,fun x => by rw [count]; exact budget x⟩
  obtain ⟨g,hg⟩ := best_exists G M
  obtain ⟨C,h⟩ := D.stable hg
  obtain ⟨c,hc⟩ := h.ne
  refine ⟨c,fun x => ?_⟩
  rw [filter_filter,← hits_count]
  by_contra! hx
  exact h.no_moves D hg ⟨x,c,hc,hx⟩

/-- Without marks, it suffices for every vertex to belong to a digon. -/
theorem with_digons (G : V → V → Prop) (loopless : ∀ x, ¬G x x)
    (ho : ∀ x, (univ.filter (G x)).card = 5)
    (hi : ∀ y, (univ.filter fun x => G x y).card = 5)
    (hd : ∀ x, ∃ y, G x y ∧ G y x) :
    ∃ c : V → Fin 3, ∀ x, ((univ.filter (G x)).filter fun y => c y = c x).card ≤ 2 := by
  apply marked_five G (fun _ _ => False) loopless ho hi (by simp)
  intro x
  obtain ⟨y,h⟩ := hd x
  have p : 0 < (univ.filter fun y => G x y ∧ G y x).card :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  simpa using p

end
end RegularMajority.Marked
