import WildThreeDefs
import WildFourBase

/-!
# Incidences of two exceptional matchings

For each vertex, the seven colours of a regular home exhaust all seven
possible partners in the appropriate team. When the vertex itself belongs
to that home, the root takes its place among the possible partners.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V]
variable (F : Factorization V C)

/-- A matching of home A pairs the root and A internally, and B with D. -/
def RegularHome (z : V) (A B D : Finset V) (c : C) : Prop :=
  (∀ x ∈ insert z A, F.mate c x ∈ insert z A) ∧
  (∀ x ∈ B, F.mate c x ∈ D) ∧ (∀ x ∈ D, F.mate c x ∈ B)

def RegularThree (z : V) (A B D : Finset V) (c : C) : Prop :=
  (F.mate c z ∈ A → F.RegularHome z A B D c) ∧
  (F.mate c z ∈ B → F.RegularHome z B D A c) ∧
  (F.mate c z ∈ D → F.RegularHome z D A B c)

/-- All colours except possibly e and f respect the prescribed teams. -/
structure TwoHomes (z : V) (A B D : Finset V) (e f : C) : Prop where
  teams : ThreeTeams z A B D
  ea : F.mate e z ∈ A
  fb : F.mate f z ∈ B
  reg : ∀ c, c ≠ e → c ≠ f → F.RegularThree z A B D c

variable {F} {z x : V} {A B D : Finset V} {c e f : C}

theorem ThreeTeams.swapped (h : ThreeTeams z A B D) : ThreeTeams z B A D :=
  ⟨h.sizeB, h.sizeA, h.sizeD, h.ab.symm, h.bd, h.ad,
    fun x => by rw [union_comm B A]; exact h.cover x⟩

theorem RegularHome.swapped (h : F.RegularHome z A B D c) :
    F.RegularHome z A D B c := ⟨h.1, h.2.2, h.2.1⟩

theorem RegularThree.swapped (h : F.RegularThree z A B D c) :
    F.RegularThree z B A D c :=
  ⟨fun hB => (h.2.1 hB).swapped, fun hA => (h.1 hA).swapped,
    fun hD => (h.2.2 hD).swapped⟩

theorem TwoHomes.swap (h : F.TwoHomes z A B D e f) : F.TwoHomes z B A D f e :=
  ⟨h.teams.swapped, h.fb, h.ea, fun c hf he => (h.reg c he hf).swapped⟩

theorem ThreeTeams.rootA (h : ThreeTeams z A B D) : z ∉ A :=
  fun hz => (h.cover z).mpr (mem_union_left _ (mem_union_left _ hz)) rfl

theorem ThreeTeams.rootB (h : ThreeTeams z A B D) : z ∉ B := h.swapped.rootA

theorem ThreeTeams.rootD (h : ThreeTeams z A B D) : z ∉ D :=
  fun hz => (h.cover z).mpr (mem_union_right _ hz) rfl

theorem ThreeTeams.cases (h : ThreeTeams z A B D) (x : V) :
    x = z ∨ x ∈ A ∨ x ∈ B ∨ x ∈ D := by
  by_cases hx : x = z
  · exact .inl hx
  right
  simpa only [mem_union, or_assoc] using (h.cover x).mp hx

theorem full_team_target {S T : Finset V} (hz : z ∉ S) (hs : S.card = 7)
    (ht : (T.erase x).card ≤ 7) (toT : ∀ c, F.mate c z ∈ S → F.mate c x ∈ T)
    (hc : F.mate c z ∉ S) : F.mate c x ∉ T := by
  let g (y : V) := F.mate (F.colour z y) x
  have m {y : V} (hy : y ∈ S) : F.mate (F.colour z y) z = y :=
    (F.edge _ _ _ (show z ≠ y from fun eq => hz (eq.symm ▸ hy))).mp rfl
  have inj : Set.InjOn g ↑S := by
    intro y hy w hw heq
    have co : F.colour z y = F.colour z w := by
      rw [← F.mate_colour (F.colour z y) x, ← F.mate_colour (F.colour z w) x]
      exact congrArg (F.colour x) heq
    exact (m hy).symm.trans (co ▸ m hw)
  have eq : S.image g = T.erase x := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨F.ne _ _, toT _ (by rwa [m hw])⟩
    · rwa [card_image_iff.mpr inj, hs]
  intro h
  obtain ⟨w, hw, heq⟩ := mem_image.mp
    (show F.mate c x ∈ S.image g by rw [eq]; exact mem_erase.mpr ⟨F.ne _ _, h⟩)
  have co : F.colour z w = c := by
    rw [← F.mate_colour (F.colour z w) x, ← F.mate_colour c x]
    exact congrArg (F.colour x) heq
  exact hc (by rw [← co, m hw]; exact hw)

private theorem room {S : Finset V} (hs : S.card = 7) :
    (S.erase x).card ≤ 7 := card_erase_le.trans hs.le

private theorem root_room {S : Finset V} (hs : S.card = 7) (hx : x ∈ S) :
    ((insert z S).erase x).card ≤ 7 := by
  rw [card_erase_of_mem (mem_insert_of_mem hx)]
  have := card_insert_le z S
  omega

namespace TwoHomes

theorem ne (h : F.TwoHomes z A B D e f) : e ≠ f :=
  fun he => disjoint_left.mp h.teams.ab (he ▸ h.ea) h.fb

private theorem route (h : F.TwoHomes z A B D e f) (x : V) (X Y Z : Finset V)
    (sx : (X.erase x).card ≤ 7) (sy : (Y.erase x).card ≤ 7) (sz : (Z.erase x).card ≤ 7)
    (all : ∀ y, y ∈ X ∨ y ∈ Y ∨ y ∈ Z)
    (ra : ∀ c, F.RegularHome z A B D c → F.mate c x ∈ X)
    (rb : ∀ c, F.RegularHome z B D A c → F.mate c x ∈ Y)
    (rd : ∀ c, F.RegularHome z D A B c → F.mate c x ∈ Z) :
    (F.mate e x ∈ X ∧ F.mate f x ∈ Y) ∨ (F.mate e x ∈ Y ∧ F.mate f x ∈ X) := by
  have t := h.teams
  have nfa := disjoint_left.mp t.ab.symm h.fb
  have neb := disjoint_left.mp t.ab h.ea
  have ned := disjoint_left.mp t.ad h.ea
  have nfd := disjoint_left.mp t.bd h.fb
  have dz (c : C) (hc : F.mate c z ∈ D) : F.mate c x ∈ Z :=
    rd c ((h.reg c (fun he => ned (he ▸ hc)) (fun hf => nfd (hf ▸ hc))).2.2 hc)
  have exy := (all (F.mate e x)).imp_right fun hy =>
    hy.resolve_right (full_team_target t.rootD t.sizeD sz dz ned)
  have fxy := (all (F.mate f x)).imp_right fun hy =>
    hy.resolve_right (full_team_target t.rootD t.sizeD sz dz nfd)
  rcases exy with ex | ey
  · refine .inl ⟨ex, fxy.resolve_left (full_team_target t.rootA t.sizeA sx ?_ nfa)⟩
    intro c hc
    by_cases he : c = e
    · exact he.symm ▸ ex
    exact ra c ((h.reg c he (fun hf => nfa (hf ▸ hc))).1 hc)
  · refine .inr ⟨ey, fxy.resolve_right fun fy => ?_⟩
    refine full_team_target t.rootB t.sizeB sy ?_ neb ey
    intro c hc
    by_cases hf : c = f
    · exact hf.symm ▸ fy
    exact rb c ((h.reg c (fun he => neb (he ▸ hc)) hf).2.1 hc)

theorem onA (h : F.TwoHomes z A B D e f) (hx : x ∈ A) :
    (F.mate e x ∈ insert z A ∧ F.mate f x ∈ D) ∨
    (F.mate e x ∈ D ∧ F.mate f x ∈ insert z A) := by
  have t := h.teams
  refine h.route x (insert z A) D B (root_room t.sizeA hx) (room t.sizeD) (room t.sizeB)
    ?_ (fun _ r => r.1 x (mem_insert_of_mem hx)) (fun _ r => r.2.2 x hx)
    (fun _ r => r.2.1 x hx)
  intro y
  rw [mem_insert]
  exact (t.cases y).elim (fun hz => .inl (.inl hz))
    (fun hy => hy.imp (fun ha => .inr ha) Or.symm)

theorem onD (h : F.TwoHomes z A B D e f) (hx : x ∈ D) :
    (F.mate e x ∈ B ∧ F.mate f x ∈ A) ∨ (F.mate e x ∈ A ∧ F.mate f x ∈ B) := by
  have t := h.teams
  refine h.route x B A (insert z D) (room t.sizeB) (room t.sizeA) (root_room t.sizeD hx)
    ?_ (fun _ r => r.2.2 x hx) (fun _ r => r.2.1 x hx)
    (fun _ r => r.1 x (mem_insert_of_mem hx))
  intro y
  rw [mem_insert]
  rcases t.cases y with hz|ha|hb|hd
  · exact .inr (.inr (.inl hz))
  · exact .inr (.inl ha)
  · exact .inl hb
  · exact .inr (.inr (.inr hd))

end TwoHomes
end WildFour.Factorization

/-! ## Counts of internal and crossing pairs before and after deleting a seed -/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)
variable {z a b : V} {A B D : Finset V} {e f : C}

theorem ends_erase (ha : a ∈ A) (c : C) :
    (F.ends A c).card = (F.ends (A.erase a) c).card + if F.mate c a ∈ A then 2 else 0 := by
  simpa only [insert_erase ha, mem_erase, F.ne c a, ne_eq, not_false_eq_true, true_and]
    using F.insert_count (notMem_erase a A) c

theorem between_symm (A B : Finset V) (c : C) :
    (F.between A B c).card = (F.between B A c).card := by
  refine card_bij (fun x _ => F.mate c x) ?_ (fun _ _ _ _ h => F.mate_inj c h) ?_
  · intro x hx
    obtain ⟨ha, hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hb, by rwa [F.invol]⟩
  · intro y hy
    obtain ⟨hb, ha⟩ := mem_filter.mp hy
    exact ⟨_, mem_filter.mpr ⟨ha, by rwa [F.invol]⟩, F.invol c y⟩

theorem between_erase_left (ha : a ∈ A) (B : Finset V) (c : C) :
    (F.between A B c).card = (F.between (A.erase a) B c).card +
      if F.mate c a ∈ B then 1 else 0 := by
  unfold between
  rw [filter_erase]
  split
  next hm => exact (card_erase_add_one (mem_filter.mpr ⟨ha, hm⟩)).symm
  next hm => rw [erase_eq_of_notMem (s := A.filter fun x => F.mate c x ∈ B) (a := a) (fun h => hm (mem_filter.mp h).2), Nat.add_zero]

theorem between_erase (ha : a ∈ A) (hb : b ∈ B) (c : C) :
    (F.between A B c).card + (if F.mate c a = b then 1 else 0) =
    (F.between (A.erase a) (B.erase b) c).card +
      (if F.mate c a ∈ B then 1 else 0) + (if F.mate c b ∈ A then 1 else 0) := by
  rw [F.between_symm A B, F.between_erase_left hb, F.between_symm (B.erase b),
    F.between_erase_left ha]
  by_cases h : F.mate c a = b
  · simp [h, hb, Nat.add_right_comm]
  · simp [mem_erase, h]

theorem ends_double (A : Finset V) (c : C) :
    (F.ends A c).card = 2 * ((F.ends A c).card / 2) := by
  induction A using Finset.induction_on with
  | empty => simp [ends]
  | @insert x A hx ih =>
    rw [F.insert_count hx]
    split <;> omega

end WildFour.Factorization

/-! ## Reduction to two distinct exceptional homes -/

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {A B D : Finset V} {e : C}

theorem ThreeTeams.rotate (t : ThreeTeams z A B D) : ThreeTeams z B D A where
  sizeA := t.sizeB
  sizeB := t.sizeD
  sizeD := t.sizeA
  ab := t.bd
  ad := t.ab.symm
  bd := t.ad.symm
  cover x := by rw [union_comm _ A, ← union_assoc]; exact t.cover x

theorem RegularThree.rotate (r : F.RegularThree z A B D e) :
    F.RegularThree z B D A e := ⟨r.2.1, r.2.2, r.1⟩

private theorem regular_cross (t : ThreeTeams z A B D) (ha : F.mate e z ∈ A)
    (rb : ∀ c, F.mate c z ∈ B → F.RegularHome z B D A c)
    (rd : ∀ c, F.mate c z ∈ D → F.RegularHome z D A B c)
    (x : V) (hx : x ∈ B) : F.mate e x ∈ D := by
  have nb : F.mate e x ∉ insert z B := by
    refine full_team_target t.rootB t.sizeB ?_
      (fun c hc => (rb c hc).1 x (mem_insert_of_mem hx)) (disjoint_left.mp t.ab ha)
    rw [card_erase_of_mem (mem_insert_of_mem hx), card_insert_of_notMem t.rootB, t.sizeB]
  have na : F.mate e x ∉ A := full_team_target t.rootD t.sizeD
    (card_erase_le.trans t.sizeA.le) (fun c hc => (rd c hc).2.2 x hx)
    (disjoint_left.mp t.ad ha)
  rw [mem_insert] at nb
  exact (((t.cases _).resolve_left (fun h => nb (.inl h))).resolve_left na).resolve_left
    (fun h => nb (.inr h))

/-- If the colours of two homes are regular, the third home is forced. -/
theorem ThreeTeams.one_home (t : ThreeTeams z A B D) (ha : F.mate e z ∈ A)
    (rb : ∀ c, F.mate c z ∈ B → F.RegularHome z B D A c)
    (rd : ∀ c, F.mate c z ∈ D → F.RegularHome z D A B c) :
    F.RegularThree z A B D e := by
  refine ⟨fun _ => ⟨?_, regular_cross t ha rb rd,
    regular_cross t.rotate.swapped.rotate.rotate ha (fun c hc => (rd c hc).swapped)
      (fun c hc => (rb c hc).swapped)⟩, rb e, rd e⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | h
  · exact mem_insert_of_mem ha
  have nd : F.mate e x ∉ D := full_team_target t.rootB t.sizeB
    (card_erase_le.trans t.sizeD.le) (fun c hc => (rb c hc).2.2 x h)
    (disjoint_left.mp t.ab ha)
  have nb : F.mate e x ∉ B := full_team_target t.rootD t.sizeD
    (card_erase_le.trans t.sizeB.le) (fun c hc => (rd c hc).2.1 x h)
    (disjoint_left.mp t.ad ha)
  rcases t.cases (F.mate e x) with hz|ha'|hb|hd
  · exact mem_insert.mpr (.inl hz)
  · exact mem_insert_of_mem ha'
  · exact False.elim (nb hb)
  · exact False.elim (nd hd)

theorem ThreeTeams.split_regular [Fintype C] (h : ThreeTeams z A B D)
    (hm : (univ.filter (fun c => ¬F.RegularThree z A B D c)).card ≤ 2) :
    (∀ c, F.RegularThree z A B D c) ∨ ∃ A' B' D' e f, F.TwoHomes z A' B' D' e f := by
  by_cases all : ∀ c, F.RegularThree z A B D c
  · exact .inl all
  right
  obtain ⟨e, bad⟩ := not_forall.mp all
  have solve {S T U : Finset V} (t : ThreeTeams z S T U)
      (r : ∀ c, F.RegularThree z S T U c ↔ F.RegularThree z A B D c)
      (ha : F.mate e z ∈ S) : ∃ X Y Z e f, F.TwoHomes z X Y Z e f := by
    have nb : ¬ F.RegularThree z S T U e := fun h => bad ((r e).mp h)
    have other : ∃ f, ¬F.RegularThree z S T U f ∧ (F.mate f z ∈ T ∨ F.mate f z ∈ U) := by
      by_contra hn
      refine nb (t.one_home ha ?_ ?_)
      · intro c hc
        have reg : F.RegularThree z S T U c := by
          by_contra hn'
          exact hn ⟨c, hn', .inl hc⟩
        exact reg.2.1 hc
      · intro c hc
        have reg : F.RegularThree z S T U c := by
          by_contra hn'
          exact hn ⟨c, hn', .inr hc⟩
        exact reg.2.2 hc
    obtain ⟨f, bf, hf⟩ := other
    have ef : e ≠ f := by
      rintro rfl
      exact hf.elim (disjoint_left.mp t.ab ha) (disjoint_left.mp t.ad ha)
    have reg (c : C) (ce : c ≠ e) (cf : c ≠ f) : F.RegularThree z S T U c := by
      apply (r c).mpr
      by_contra bc
      have sub : ({c,e,f} : Finset C) ⊆ univ.filter (fun i => ¬ F.RegularThree z A B D i) :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, bc⟩)
          (insert_subset (mem_filter.mpr ⟨mem_univ _, bad⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, fun h => bf ((r f).mpr h)⟩)))
      have h3 := (card_le_card sub).trans hm
      rw [card_insert_of_notMem (by simp [ce, cf]), card_pair ef] at h3
      omega
    rcases hf with hb|hd
    · exact ⟨_, _, _, e, f, t, ha, hb, reg⟩
    · exact ⟨_, _, _, f, e, t.rotate.rotate, hd, ha, fun c cf ce => (reg c ce cf).rotate.rotate⟩
  rcases h.cases (F.mate e z) with hz|ha|hb|hd
  · exact False.elim (F.ne e z hz)
  · exact solve h (fun _ => Iff.rfl) ha
  · exact solve h.rotate (fun _ => ⟨fun r => r.rotate.rotate, fun r => r.rotate⟩) hb
  · exact solve h.rotate.rotate (fun _ => ⟨fun r => r.rotate, fun r => r.rotate.rotate⟩) hd

end WildFour.Factorization

/-! ## The residual incidence table and the all-regular boundary case -/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {A B D : Finset V} {e f : C}

omit [DecidableEq V] in
private theorem split_card (S : Finset V) (p q : V → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ S, ¬p x ↔ q x) : (S.filter p).card + (S.filter q).card = S.card := by
  rw [← filter_congr (s := S) h]
  exact card_filter_add_card_filter_not p

private theorem split_at_root (S T : Finset V) (c : C) (hz : z ∉ S) (zt : z ∉ T)
    (dis : Disjoint S T) (h : ∀ x ∈ S, F.mate c x ∈ insert z S ∨ F.mate c x ∈ T) :
    (F.ends S c).card + (F.between S T c).card +
      (if F.mate c z ∈ S then 1 else 0) = S.card := by
  have first : (F.ends S c).card + (F.between S T c).card = (S.erase (F.mate c z)).card := by
    have erased (U : Finset V) (hu : z ∉ U) :
        F.between S U c = F.between (S.erase (F.mate c z)) U c := by
      unfold between
      rw [filter_erase, erase_eq_of_notMem]
      simp [F.invol, hu]
    change (F.between S S c).card + (F.between S T c).card = _
    rw [erased S hz, erased T zt]
    apply split_card
    intro x hx
    obtain ⟨hne, hs⟩ := mem_erase.mp hx
    constructor
    · intro hn
      rcases h x hs with hi | hi
      · rcases mem_insert.mp hi with he | he
        · exact False.elim (hne ((F.invol c x).symm.trans (congrArg (F.mate c) he)))
        · exact False.elim (hn he)
      · exact hi
    · exact fun ht hs => disjoint_left.mp dis hs ht
  rw [first]
  split
  next hm => exact card_erase_add_one hm
  next hm => rw [erase_eq_of_notMem hm, Nat.add_zero]

namespace TwoHomes

variable (h : F.TwoHomes z A B D e f)

include h

private theorem degA :
    (F.ends A e).card + (F.between A D e).card = 6 ∧
    (F.ends A f).card + (F.between A D f).card = 7 := by
  have t := h.teams
  have one := split_at_root (F := F) A D e t.rootA t.rootD t.ad
    (fun _ hx => (h.onA hx).imp And.left And.left)
  have two := split_at_root (F := F) A D f t.rootA t.rootD t.ad
    (fun _ hx => ((h.onA hx).imp And.right And.right).symm)
  rw [ite_eq_left h.ea, t.sizeA] at one
  rw [ite_eq_right (disjoint_left.mp t.ab.symm h.fb), t.sizeA] at two
  omega

private theorem degD :
    (F.between A D e).card + (F.between B D e).card = 7 ∧
    (F.between A D e).card + (F.between A D f).card = 7 := by
  have t := h.teams
  rw [F.between_symm A D, F.between_symm B D, F.between_symm A D f, ← t.sizeD]
  constructor
  · apply split_card
    intro x hx
    rcases h.onD hx with h1|h2
    · exact iff_of_true (disjoint_left.mp t.ab.symm h1.1) h1.1
    · exact iff_of_false (not_not.mpr h2.1) (disjoint_left.mp t.ab h2.1)
  · apply split_card
    intro x hx
    rcases h.onD hx with h1|h2
    · exact iff_of_true (disjoint_left.mp t.ab.symm h1.1) h1.2
    · exact iff_of_false (not_not.mpr h2.1) (disjoint_left.mp t.ab.symm h2.2)

/-- The two matchings have the same number of pairs in their respective homes. -/
theorem home_symm : (F.ends A e).card = (F.ends B f).card := by
  have := h.degA
  have := h.swap.degA
  have := h.degD
  have := h.swap.degD
  omega

theorem sizes {m : ℕ} (hm : (F.ends A e).card = 2 * m) :
    m ≤ 3 ∧ (F.ends B e).card = 6 - 2*m ∧ (F.between A D e).card = 6 - 2*m ∧
    (F.between B D e).card = 1 + 2*m := by
  have := h.degA
  have := h.swap.degA
  have := h.degD
  omega

private theorem full (hm : (F.ends A e).card = 6) : F.RegularHome z A B D e := by
  obtain ⟨_, _, ad, bd⟩ := h.sizes (m := 3) hm
  have t := h.teams
  refine ⟨?_, card_filter_eq_iff.mp (bd.trans t.sizeB.symm), ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | ha
    · exact mem_insert_of_mem h.ea
    exact ((h.onA ha).imp And.left And.left).resolve_right
      (card_filter_eq_zero_iff.mp ad x ha)
  · rw [F.between_symm] at bd
    exact card_filter_eq_iff.mp (bd.trans t.sizeD.symm)

theorem all_regular_of_full (hm : (F.ends A e).card = 6) :
    ∀ c, F.RegularThree z A B D c := by
  intro c
  have t := h.teams
  by_cases he : c = e
  · subst c
    exact ⟨fun _ => h.full hm, fun hb => False.elim (disjoint_left.mp t.ab h.ea hb),
      fun hd => False.elim (disjoint_left.mp t.ad h.ea hd)⟩
  by_cases hf : c = f
  · subst c
    exact ⟨fun ha => False.elim (disjoint_left.mp t.ab ha h.fb),
      fun _ => (h.swap.full (h.home_symm.symm.trans hm)).swapped,
      fun hd => False.elim (disjoint_left.mp t.bd h.fb hd)⟩
  exact h.reg c he hf

end TwoHomes
end WildFour.Factorization
