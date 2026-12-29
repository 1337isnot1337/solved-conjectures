import WildEighteenSeed

/-!
# Three exceptions in at most two homes

Designate a home with no exception as D. If the two other homes supply
three exceptional colours, order the two sharing a home by the number
of pairs internal to that home and apply the two profile cases.
-/

/-!
## Summing the regular and exceptional costs

For a clean seed with no exceptional edge, all three seed edges count
towards the regular cost. One point may be missed by the third exception.
-/

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} [DecidableEq V] [Fintype C]
variable {F : Factorization V C} {z a b d : V} {A B D : Finset V} {e g f : C}

attribute [local irreducible] ThreeProfile.price

private theorem three_prices {E G K : ThreeProfile} {r : ℕ}
    (t : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (cle : F.CleanThree z a b d) (eg : e ≠ g) (ef : e ≠ f) (gf : g ≠ f)
    (reg : ∀ c, c ≠ e → c ≠ g → c ≠ f → F.RegularThree z A B D c)
    (xe : F.edgeWeight a b d e = 0) (xg : F.edgeWeight a b d g = 0)
    (xf : F.edgeWeight a b d f = 0)
    (ue : F.rootWeight z a b d e = 0) (ug : F.rootWeight z a b d g = 0)
    (uf : F.rootWeight z a b d f = r) (lr : r ≤ 1)
    (pe : F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) e E)
    (pg : F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) g G)
    (pf : F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) f K)
    (lim : E.price + G.price + K.price + 512*8451 + r*15759360 ≤ 89579520) :
    F.ManySeven z 8451 := by
  let extra (c : C) := (if c = e then E.price else 0) + (if c = g then G.price else 0) +
    if c = f then K.price else 0
  let rebate (c : C) := (if c = e then 15759360 else 0) + (if c = g then 15759360 else 0) +
    if c = f then (1-r)*15759360 else 0
  have supply (c : C) : ∃ L : ThreeProfile,
      F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) c L ∧
      L.price + F.rootWeight z a b d c * 15759360 + rebate c =
        (1 + F.edgeWeight a b d c)*15759360 + extra c := by
    by_cases ce : c = e
    · subst c
      exact ⟨E, pe, by simp [ue, xe, extra, rebate, eg, ef, add_comm]⟩
    by_cases cg : c = g
    · subst c
      exact ⟨G, pg, by simp [ug, xg, extra, rebate, eg.symm, gf, add_comm]⟩
    by_cases cf : c = f
    · subst c
      refine ⟨K, pf, ?_⟩
      simp only [uf, xf, extra, rebate, ef.symm, gf.symm, ite_false, ite_true]
      omega
    simpa [extra, rebate, ce, cg, cf] using regular_profile t ha hb hd cle (reg c ce cg cf)
  choose L valid eq using supply
  have s := sum_congr (rfl : (univ : Finset C) = univ) (fun c _ => eq c)
  simp only [sum_add_distrib] at s
  rw [← sum_mul, ← sum_mul] at s
  have hx (x y : V) : ∑ c, F.threeHit x y c = 1 := by simp [threeHit]
  simp only [rootWeight, edgeWeight, sum_add_distrib, hx, sum_const, card_univ,
    t.num_colours F, nsmul_eq_mul, mul_one, extra, rebate, sum_ite_eq', mem_univ, ite_true] at s
  have ok : F.ThreePaid z (A.erase a) (B.erase b) (D.erase d) 8451 :=
    ⟨L, by omega, valid⟩
  obtain ⟨W, sz, good⟩ := ok.seed_wins t ha hb hd
  exact ⟨W, sz, fun P hp => (good P hp).1⟩

omit [Fintype C] in
private theorem absent_hit {c : C} (t : ThreeTeams z A B D)
    (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (na : F.mate c a ≠ z) (nb : F.mate c b ≠ z) (nd : F.mate c d ≠ z) :
    F.rootWeight z a b d c = 0 := by
  have miss (x : V) (hx : x ≠ z) (m : F.mate c x ≠ z) : F.colour z x ≠ c :=
    fun eq => m ((F.edge c x z hx).mp ((F.symm x z).trans eq))
  simp [rootWeight, threeHit,
    miss a (fun eq => t.rootA (eq ▸ ha)) na,
    miss b (fun eq => t.rootB (eq ▸ hb)) nb,
    miss d (fun eq => t.rootD (eq ▸ hd)) nd]

omit [Fintype C] in
theorem Seed18.indicators {i : ℕ} (s : F.Seed18 z A B D e g f i a b d)
    (t : ThreeTeams z A B D) (hi : i = 1 ∨ i = 2) :
    F.edgeWeight a b d e = 0 ∧ F.edgeWeight a b d g = 0 ∧ F.edgeWeight a b d f = 0 ∧
    F.rootWeight z a b d e = 0 ∧ F.rootWeight z a b d g = 0 ∧
    F.rootWeight z a b d f = 2-i := by
  have avoid (c : C) (h : F.Avoid18 a b d c) : F.edgeWeight a b d c = 0 := by
    simp [edgeWeight, threeHit, h.1, h.2.1, h.2.2]
  refine ⟨avoid _ s.ae, avoid _ s.ag, avoid _ s.af, ?_⟩
  have na {x : V} (h : x ∈ A) : x ≠ z := fun eq => t.rootA (eq ▸ h)
  have nb {x : V} (h : x ∈ B) : x ≠ z := fun eq => t.rootB (eq ▸ h)
  have nd {x : V} (h : x ∈ D) : x ≠ z := fun eq => t.rootD (eq ▸ h)
  have zero {c : C} := absent_hit (F := F) (c := c) t s.ha s.hb s.hd
  rcases hi with rfl|rfl
  · obtain ⟨ea, ga, eb, gb, fb⟩ := s.first rfl
    refine ⟨zero (na ea) (nd eb) (na s.ed), zero (nd ga) (nd gb) (nb s.gd), ?_⟩
    have af : F.colour z a ≠ f := fun eq =>
      na s.fa ((F.edge f a z (na s.ha)).mp ((F.symm a z).trans eq))
    have bf : F.colour z b = f :=
      (F.symm z b).trans ((F.edge f b z (nb s.hb)).mpr fb)
    have df : F.colour z d ≠ f := fun eq =>
      nb s.fd ((F.edge f d z (nd s.hd)).mp ((F.symm d z).trans eq))
    simp [rootWeight, threeHit, af, bf, df]
  · obtain ⟨ea, ga, h⟩ := s.second rfl
    have ok : F.mate e b ≠ z ∧ F.mate g b ≠ z ∧ F.mate f b ≠ z := by
      rcases h with ⟨x,y,w⟩ | ⟨x,y,w⟩ | ⟨x,y,w⟩
      · exact ⟨nb x,nd y,nd w⟩
      · exact ⟨nd x,nb y,nd w⟩
      · exact ⟨nd x,nd y,nb w⟩
    exact ⟨zero (nd ea) ok.1 (na s.ed), zero (na ga) ok.2.1 (nb s.gd),
      zero (na s.fa) ok.2.2 (nb s.fd)⟩

omit [Fintype C] in
theorem ThreeOutliers.neF (h : F.ThreeOutliers z A B D e g f) : e ≠ f ∧ g ≠ f := by
  exact ⟨fun eq => disjoint_left.mp h.teams.ab h.ea (eq.symm ▸ h.fb),
    fun eq => disjoint_left.mp h.teams.ab h.ga (eq.symm ▸ h.fb)⟩

end WildFour.Factorization

/-!
## The four exceptional profile calculations

A single seed already gives the required 8,451 partitions. In the first
case interchange A and B before applying the cyclic row formula.
-/

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} [DecidableEq V] [Fintype C]
variable {F : Factorization V C} {z a b d : V} {A B D : Finset V} {e g f : C}

omit [DecidableEq V] [Fintype C] in
private theorem rotate_weights (F : Factorization V C) (z a b d : V) (c : C) :
    F.edgeWeight b a d c = F.edgeWeight a b d c ∧
    F.rootWeight z b a d c = F.rootWeight z a b d c := by
  unfold edgeWeight rootWeight threeHit
  rw [F.symm b a]
  constructor <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem Seed18.first_wins (s : F.Seed18 z A B D e g f 1 a b d)
    (h : F.ThreeOutliers z A B D e g f) (m : F.Full18 z A B D e g f 1 0) :
    F.ManySeven z 8451 := by
  obtain ⟨xe,xg,xf,ue,ug,uf⟩ := s.indicators h.teams (.inl rfl)
  obtain ⟨pe,pg,pf⟩ := s.profiles_first h.teams m
  have cle : F.CleanThree z b a d :=
    ⟨s.cle.2.1, s.cle.1, fun eq => s.cle.2.2 (eq.trans (F.symm b a))⟩
  have rev := rotate_weights F z a b d
  refine three_prices h.teams.swapped s.hb s.ha s.hd cle h.eg h.neF.1 h.neF.2
    (fun c ce cg cf => (h.reg c ce cg cf).swapped)
    ((rev e).1.trans xe) ((rev g).1.trans xg) ((rev f).1.trans xf)
    ((rev e).2.trans ue) ((rev g).2.trans ug) ((rev f).2.trans uf)
    (by decide) pe pg pf ?_
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem Seed18.second_wins (s : F.Seed18 z A B D e g f 2 a b d)
    (h : F.ThreeOutliers z A B D e g f) (m : F.Full18 z A B D e g f 2 1) :
    F.ManySeven z 8451 := by
  obtain ⟨xe,xg,xf,ue,ug,uf⟩ := s.indicators h.teams (.inr rfl)
  rcases s.profiles_second h.teams m with ⟨pe,pg,pf⟩ | ⟨pe,pg,pf⟩ | ⟨pe,pg,pf⟩ <;>
    refine three_prices h.teams s.ha s.hb s.hd s.cle h.eg h.neF.1 h.neF.2
      h.reg xe xg xf ue ug uf (by decide) pe pg pf ?_ <;> decide +kernel

end WildFour.Factorization

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} [DecidableEq V] [Fintype C] {F : Factorization V C}
variable {z : V} {A B D : Finset V}

theorem ThreeOutliers.many {e g f : C} (h : F.ThreeOutliers z A B D e g f) :
    F.ManySeven z 8451 := by
  rcases h.full with m|m
  · obtain ⟨a,b,d,s⟩ := h.seed_first m
    exact s.first_wins h m
  · obtain ⟨a,b,d,s⟩ := h.seed_second m
    exact s.second_wins h m

private theorem double_home (t : ThreeTeams z A B D)
    (rd : ∀ c, F.mate c z ∈ D → F.RegularThree z A B D c)
    (cap : (univ.filter (fun c => ¬ F.RegularThree z A B D c)).card ≤ 3)
    (two : 1 < ((univ.filter (fun c => ¬ F.RegularThree z A B D c)).filter
      (fun c => F.mate c z ∈ A)).card) : F.ManySeven z 8451 := by
  let S := univ.filter (fun c => ¬ F.RegularThree z A B D c)
  obtain ⟨e, he, g, hg, eg⟩ := one_lt_card.mp two
  obtain ⟨se, ea⟩ := mem_filter.mp he
  obtain ⟨sg, ga⟩ := mem_filter.mp hg
  have ne := (mem_filter.mp se).2
  have ng := (mem_filter.mp sg).2
  have present : ∃ f ∈ S, F.mate f z ∈ B := by
    by_contra bad
    refine ne (t.one_home ea ?_ (fun c hc => (rd c hc).2.2 hc))
    intro c hc
    have reg : F.RegularThree z A B D c := by
      by_contra h
      exact bad ⟨c, mem_filter.mpr ⟨mem_univ _,h⟩,hc⟩
    exact reg.2.1 hc
  obtain ⟨f, sf, fb⟩ := present
  have ef : e ≠ f := fun eq => disjoint_left.mp t.ab (eq ▸ ea) fb
  have gf : g ≠ f := fun eq => disjoint_left.mp t.ab (eq ▸ ga) fb
  have nf := (mem_filter.mp sf).2
  have reg (c : C) (ce : c ≠ e) (cg : c ≠ g) (cf : c ≠ f) :
      F.RegularThree z A B D c := by
    by_contra bad
    have sub : ({c,e,g,f} : Finset C) ⊆ S :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,bad⟩)
        (insert_subset se (insert_subset sg (singleton_subset_iff.mpr sf)))
    have l := (card_le_card sub).trans cap
    rw [card_insert_of_notMem (by simp [ce,cg,cf]),
      card_insert_of_notMem (by simp [eg,ef]), card_pair gf] at l
    omega
  rcases le_total (F.ends A e).card (F.ends A g).card with h|h
  · exact (show F.ThreeOutliers z A B D e g f from ⟨t,eg,ea,ga,fb,h,ne,ng,nf,reg⟩).many
  · exact (show F.ThreeOutliers z A B D g e f from
      ⟨t,eg.symm,ga,ea,fb,h,ng,ne,nf,fun c cg ce => reg c ce cg⟩).many

/-- Three exceptions are allowed if some home is entirely regular. -/
theorem ThreeTeams.many18 (t : ThreeTeams z A B D)
    (rd : ∀ c, F.mate c z ∈ D → F.RegularThree z A B D c)
    (cap : (univ.filter (fun c => ¬ F.RegularThree z A B D c)).card ≤ 3) :
    F.ManySeven z 8451 := by
  let S := univ.filter (fun c => ¬ F.RegularThree z A B D c)
  by_cases small : S.card ≤ 2
  · obtain ⟨L,sz,good⟩ := t.many small
    exact ⟨L, le_trans (by decide) sz, good⟩
  by_cases two : 1 < (S.filter (fun c => F.mate c z ∈ A)).card
  · exact double_home t rd cap two
  have symm : univ.filter (fun c => ¬ F.RegularThree z B A D c) = S := by
    ext c
    simp only [S, mem_filter, mem_univ, true_and]
    exact not_congr ⟨fun h => h.swapped, fun h => h.swapped⟩
  refine double_home t.swapped (fun c hc => (rd c hc).swapped) (by rw [symm]; exact cap) ?_
  rw [symm]
  have sub : S.filter (fun c => F.mate c z ∉ A) ⊆ S.filter (fun c => F.mate c z ∈ B) := by
    intro c hc
    obtain ⟨h, na⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨h, ?_⟩
    rcases t.cases (F.mate c z) with eq|ha|hb|hd
    · exact False.elim (F.ne c z eq)
    · exact False.elim (na ha)
    · exact hb
    · exact False.elim ((mem_filter.mp h).2 (rd c hd))
  have lower : 1 < (S.filter (fun c => F.mate c z ∉ A)).card := by
    have := card_filter_add_card_filter_not (s := S) (fun c => F.mate c z ∈ A)
    omega
  exact lt_of_lt_of_le lower (card_le_card sub)

theorem ThreeTeams.fourteen18 [Fintype V] (t : ThreeTeams z A B D)
    (rd : ∀ c, F.mate c z ∈ D → F.RegularThree z A B D c)
    (cap : (univ.filter (fun c => ¬ F.RegularThree z A B D c)).card ≤ 3) :
    F.Winning14 z ∧ F.FullWinning14 := by
  have odd := (t.many18 rd cap).winning (by decide)
  exact ⟨odd, odd.restore⟩

end WildFour.Factorization
