import Conjectures.FiscusGridGame
import Mathlib.Tactic

/-!
# One-sided saturation in Vizing's conjecture

The weighted theorem follows the one-sided saturation argument of #2313.
We use FiscusGrid's domination predicate (#801). The equality case forces
a nontrivial join in the partner, yielding the strict inequality below.
-/

namespace VizingSaturation
open Finset FiscusGrid SimpleGraph

variable {V X Y : Type*}

noncomputable def cost (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, Dominates G S ∧ ∑ v ∈ S, w v = n}

noncomputable def gamma (G : SimpleGraph V) := cost G (fun _ => 1)

theorem cost_le {G : SimpleGraph V} (w : V → ℕ) {S : Finset V} (h : Dominates G S) :
    cost G w ≤ ∑ v ∈ S, w v := Nat.sInf_le ⟨S, h, rfl⟩

theorem gamma_le {G : SimpleGraph V} {S : Finset V} (h : Dominates G S) :
    gamma G ≤ S.card := by simpa [gamma] using cost_le (fun _ => 1) h

theorem minimum [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, Dominates G S ∧ S.card = gamma G := by
  let s := {n : ℕ | ∃ S : Finset V, Dominates G S ∧ ∑ _v ∈ S, (1 : ℕ) = n}
  have h : s.Nonempty := ⟨_, univ, fun x => ⟨x, mem_univ _, Or.inl rfl⟩, rfl⟩
  obtain ⟨S,hS,e⟩ := Nat.sInf_mem h
  exact ⟨S,hS,by simpa [gamma, cost, s] using e⟩

theorem gamma_bounds [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 < gamma G ∧ gamma G ≤ Fintype.card V := by
  obtain ⟨S,hS,e⟩ := minimum G
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨u,hu,_⟩ := hS v
  rw [← e]
  exact ⟨card_pos.mpr ⟨u, hu⟩, card_le_univ _⟩

variable [Fintype X] [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq X] [DecidableEq Y]

def size (A : X → V) (g : V) := #{x | A x = g}

def full (A : X → V) (D : Finset (X × Y)) : Finset V :=
  univ.filter fun g => ∀ x, A x = g → x ∈ D.image Prod.fst

omit [Fintype V] [DecidableEq X] in
theorem mass (A : X → V) (F : Finset V) :
    ∑ g ∈ F, size A g = #{x | A x ∈ F} :=
  sum_card_fiberwise_eq_card_filter univ F A

omit [Fintype Y] [DecidableEq Y] in
theorem full_mass (A : X → V) (D : Finset (X × Y)) :
    ∑ g ∈ full A D, size A g ≤ #(D.filter fun z => A z.1 ∈ full A D) := by
  rw [mass]
  apply le_trans _ (card_image_le (f := Prod.fst))
  apply card_le_card
  intro x hx
  have hg := (mem_filter.mp hx).2
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ((mem_filter.mp hg).2 x rfl)
  exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hz,hg⟩, rfl⟩

variable {G : SimpleGraph V} {K : SimpleGraph X} {H : SimpleGraph Y}
  {A : X → V} {D : Finset (X × Y)}
  (map : ∀ x u, K.Adj x u → A x = A u ∨ G.Adj (A x) (A u))
  (dom : Dominates (K □ H) D)

include map dom in
omit [Fintype Y] [DecidableEq Y] in
theorem column {g : V} (hg : g ∉ full A D) (y : Y) :
    ∃ z ∈ D, z.2 = y ∧ (A z.1 = g ∨ G.Adj (A z.1) g) := by
  simp only [full, mem_filter, mem_univ, true_and] at hg
  push Not at hg
  obtain ⟨x, hx, absent⟩ := hg
  obtain ⟨z,hz,hadj⟩ := dom (x,y)
  have ne : z.1 ≠ x := fun e => absent (mem_image.mpr ⟨z,hz,e⟩)
  rcases hadj with he | he
  · exact (ne (congrArg Prod.fst he)).elim
  rcases boxProd_adj.mp he with ⟨h,e⟩ | ⟨_,e⟩
  · exact ⟨z,hz,e, hx ▸ map z.1 x h⟩
  · exact (ne e).elim

include map dom in
/-- Project the smallest residual column after charging the full fibers. -/
theorem projection [Nonempty Y] :
    ∃ P : Finset V, Disjoint (full A D) P ∧ Dominates G (full A D ∪ P) ∧
      (∑ g ∈ full A D, size A g) + Fintype.card Y * P.card ≤ D.card := by
  let F := full A D
  let R := D.filter fun z => A z.1 ∉ F
  let C (y : Y) := R.filter fun z => z.2 = y
  obtain ⟨y,_,hy⟩ := exists_min_image univ (fun i => (C i).card) univ_nonempty
  let P := (C y).image fun z => A z.1
  refine ⟨P,disjoint_left.mpr ?_, ?_, ?_⟩
  · intro g hg hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp (mem_filter.mp hz).1).2 hg
  · intro g
    by_cases hg : g ∈ F
    · exact ⟨g,mem_union_left _ hg,Or.inl rfl⟩
    obtain ⟨z,hz,e,adj⟩ := column map dom hg y
    refine ⟨A z.1, ?_,adj⟩
    by_cases hf : A z.1 ∈ F
    · exact mem_union_left _ hf
    exact mem_union_right _ (mem_image.mpr ⟨z,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hz,hf⟩,e⟩,rfl⟩)
  · have bound : Fintype.card Y * P.card ≤ R.card := by
      have ht : ∑ _i : Y, P.card ≤ ∑ i : Y, (C i).card :=
        sum_le_sum fun i hi => card_image_le.trans (hy i hi)
      simpa [C, sum_card_fiberwise_eq_card_filter] using ht
    exact (Nat.add_le_add (full_mass A D) bound).trans_eq
      (card_filter_add_card_filter_not (fun z : X × Y => A z.1 ∈ F))

variable [Nonempty Y]

include map in
theorem weighted :
    cost G (fun g => min (size A g) (Fintype.card Y)) ≤ gamma (K □ H) := by
  obtain ⟨D,d,e⟩ := minimum (K □ H)
  obtain ⟨P,hp,h,b⟩ := projection map d
  rw [← e]
  apply le_trans (cost_le _ h)
  rw [sum_union hp]
  refine (Nat.add_le_add (sum_le_sum fun _ _ => min_le_left _ _) ?_).trans b
  simpa [mul_comm] using
    (sum_le_sum (s := P) fun g _ => min_le_right (size A g) (Fintype.card Y))

include map in
theorem uniform {t : ℕ} (ht : t ≤ Fintype.card Y) (hm : ∀ g, t ≤ size A g) :
    gamma G * t ≤ gamma (K □ H) := by
  obtain ⟨D,d,e⟩ := minimum (K □ H)
  obtain ⟨P,hp,h,b⟩ := projection map d
  rw [← e]
  apply le_trans (Nat.mul_le_mul_right t (gamma_le h))
  rw [card_union_of_disjoint hp, add_mul]
  apply le_trans _ b
  apply Nat.add_le_add
  · simpa using (sum_le_sum (s := full A D) fun g _ => hm g)
  · rw [mul_comm]
    exact Nat.mul_le_mul_right _ ht

include map in
theorem vizing (pres : gamma K = gamma G) (hm : ∀ g, gamma H ≤ size A g) :
    gamma K * gamma H ≤ gamma (K □ H) := by
  rw [pres]
  exact uniform (H := H) map (gamma_bounds H).2 hm

include map dom in
/-- At equality the occupied fibers form a minimum dominating set. Each
has the smallest allowed size, and every occupied row is used just once. -/
theorem equality (lt : gamma H < Fintype.card Y) (hm : ∀ g, gamma H ≤ size A g)
    (eq : D.card = gamma G * gamma H) :
    Dominates G (full A D) ∧ (full A D).card = gamma G ∧
      (∀ g ∈ full A D, size A g = gamma H) ∧
      (∀ z ∈ D, A z.1 ∈ full A D) ∧ Set.InjOn Prod.fst (D : Set (X × Y)) := by
  let F := full A D
  obtain ⟨P,hp,h,b⟩ := projection map dom
  have lo : F.card * gamma H ≤ ∑ g ∈ F, size A g := by
    simpa using (sum_le_sum (s := F) fun g _ => hm g)
  have ub : gamma G ≤ F.card + P.card := by
    simpa [F,card_union_of_disjoint hp] using gamma_le h
  have ht := (gamma_bounds H).1
  have pe : P = ∅ := by
    by_contra ne
    have t := Nat.mul_lt_mul_of_pos_right lt (card_pos.mpr (nonempty_iff_ne_empty.mpr ne))
    have u := Nat.mul_le_mul_right (gamma H) ub
    change (∑ g ∈ F, size A g) + _ ≤ D.card at b
    nlinarith
  subst P
  rw [union_empty] at h
  have fe : F.card = gamma G := by
    simp only [card_empty,add_zero] at ub
    apply le_antisymm _ ub
    apply Nat.le_of_mul_le_mul_right _ ht
    exact lo.trans ((Nat.le_add_right _ _).trans (b.trans_eq eq))
  have se : ∑ g ∈ F, size A g = D.card :=
    le_antisymm ((Nat.le_add_right _ _).trans b) (by rw [eq,← fe]; exact lo)
  have tight : ∀ g ∈ F, size A g = gamma H := by
    have hs : ∑ _g ∈ F, gamma H = ∑ g ∈ F, size A g := by simp [se,fe,eq]
    exact fun g hg => ((sum_eq_sum_iff_of_le (fun i _ => hm i)).mp hs g hg).symm
  have has : ∀ z ∈ D, A z.1 ∈ F := by
    have f : D.filter (fun z => A z.1 ∈ F) = D :=
      eq_of_subset_of_card_le (filter_subset _ _) (se.symm.le.trans (full_mass A D))
    exact fun z hz => (mem_filter.mp (show z ∈ D.filter (fun z => A z.1 ∈ F) from f.symm ▸ hz)).2
  refine ⟨h,fe,tight,has,card_image_iff.mp (le_antisymm card_image_le ?_)⟩
  rw [← se,mass]
  exact card_le_card fun x hx => (mem_filter.mp (mem_filter.mp hx).2).2 x rfl


include map dom in
/-- If the one-sided bound is attained with some columns left over, then
the partner graph is a nontrivial join. In particular it has domination
number at most two. -/
theorem join_of_equality [Nonempty V] (lt : gamma H < Fintype.card Y)
    (hm : ∀ g, gamma H ≤ size A g) (eq : D.card = gamma G * gamma H) :
    ∃ T : Finset Y, T.Nonempty ∧ (∃ b, b ∉ T) ∧
      ∀ a ∈ T, ∀ b ∉ T, H.Adj a b := by
  obtain ⟨hF,cF,tight,has,inj⟩ := equality map dom lt hm eq
  let F := full A D
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < F.card from (gamma_bounds G).1.trans_eq cF.symm)
  let R := D.filter fun z => A z.1 = f
  let T := R.image Prod.snd
  have small : T.card < Fintype.card Y := by
    apply lt_of_le_of_lt card_image_le
    have ir : Set.InjOn Prod.fst (R : Set (X × Y)) :=
      inj.mono (show (R : Set (X × Y)) ⊆ D from fun _ hz => (mem_filter.mp hz).1)
    rw [← card_image_iff.mpr ir]
    apply lt_of_le_of_lt _ ((tight f hf).trans_lt lt)
    apply card_le_card
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  obtain ⟨b,hb⟩ : ∃ b, b ∉ T := by
    by_contra! all
    exact small.not_ge (by simpa using card_le_card (show univ ⊆ T from fun i _ => all i))
  have iso : ∀ g ∈ F, ¬ G.Adj g f := by
    intro g hg adj
    have less : Dominates G (F.erase f) := by
      intro u
      by_cases hu : u ∈ F
      · by_cases e : u = f
        · subst u
          exact ⟨g,mem_erase.mpr ⟨adj.ne,hg⟩,Or.inr adj⟩
        exact ⟨u,mem_erase.mpr ⟨e,hu⟩,Or.inl rfl⟩
      obtain ⟨z,hz,hez,cover⟩ := column map dom hu b
      have ne : A z.1 ≠ f :=
        fun e => hb (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,e⟩,hez⟩)
      exact ⟨A z.1,mem_erase.mpr ⟨ne,has z hz⟩,cover⟩
    exact (card_erase_lt_of_mem hf).not_ge (cF.le.trans (gamma_le less))
  refine ⟨T,?_,⟨b,hb⟩,?_⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #{x | A x = f} from
      (gamma_bounds H).1.trans_le (hm f))
    have e := (mem_filter.mp hx).2
    obtain ⟨z,hz,hzx⟩ := mem_image.mp ((mem_filter.mp hf).2 x e)
    exact ⟨z.2,mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by rwa [hzx]⟩,rfl⟩⟩
  · intro a ha c hc
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨dz,ez⟩ := mem_filter.mp hz
    have miss : ∀ w ∈ D, w.2 = c → A w.1 ≠ f :=
      fun w hw e he => hc (mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,he⟩,e⟩)
    obtain ⟨w,hw,cover⟩ := dom (z.1,c)
    rcases cover with rfl | edge
    · exact (miss _ hw rfl ez).elim
    rcases boxProd_adj.mp edge with ⟨e,hc'⟩ | ⟨e,hx⟩
    · have cov : A w.1 = f ∨ G.Adj (A w.1) f := ez ▸ map w.1 z.1 e
      exact (cov.elim (miss w hw hc') (iso _ (has w hw))).elim
    · have wh : w = z := inj hw dz hx
      subst w
      exact e

include map in
/-- A nontrivial join is dominated by one vertex from each side. -/
theorem strict [Nonempty V] (ht : 2 < gamma H) (lt : gamma H < Fintype.card Y)
    (hm : ∀ g, gamma H ≤ size A g) :
    gamma G * gamma H < gamma (K □ H) := by
  apply lt_of_le_of_ne (uniform map lt.le hm)
  intro e
  obtain ⟨D,dom,eq⟩ := minimum (K □ H)
  obtain ⟨T,⟨a,ha⟩,⟨b,hb⟩,join⟩ := join_of_equality map dom lt hm (eq.trans e.symm)
  have d : Dominates H {a,b} := by
    intro u
    by_cases hu : u ∈ T
    · exact ⟨b,by simp,Or.inr (join u hu b hb).symm⟩
    exact ⟨a,by simp,Or.inr (join a ha u hu)⟩
  have ne : a ≠ b := fun h => hb (h ▸ ha)
  exact ht.not_ge ((gamma_le d).trans (by simp [ne]))

end VizingSaturation
