import WildThree

/-!
# Three exceptional colours with just two homes

The two exceptions whose missed point belongs to A are e and g, in
nondecreasing order of the number of AA pairs. The third is f.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

structure ThreeOutliers (z : V) (A B D : Finset V) (e g f : C) : Prop where
  teams : ThreeTeams z A B D
  eg : e ≠ g
  ea : F.mate e z ∈ A
  ga : F.mate g z ∈ A
  fb : F.mate f z ∈ B
  lt : (F.ends A e).card ≤ (F.ends A g).card
  badE : ¬ F.RegularThree z A B D e
  badG : ¬ F.RegularThree z A B D g
  badF : ¬ F.RegularThree z A B D f
  reg : ∀ c, c ≠ e → c ≠ g → c ≠ f → F.RegularThree z A B D c

namespace ThreeProfile
def left18 (i : ℕ) : ThreeProfile := ⟨i,3-i,0,0,6-2*i,1+2*i,1,0,0⟩
def right18 (k : ℕ) : ThreeProfile := ⟨3-k,k,0,0,1+2*k,6-2*k,0,1,0⟩
end ThreeProfile

def Full18 (z : V) (A B D : Finset V) (e g f : C) (i k : ℕ) : Prop :=
  F.ProfileMatches z A B D e (.left18 i) ∧
  F.ProfileMatches z A B D g (.left18 2) ∧
  F.ProfileMatches z A B D f (.right18 k)

def Avoid18 (a b d : V) (c : C) : Prop :=
  F.colour a b ≠ c ∧ F.colour a d ≠ c ∧ F.colour b d ≠ c

def Interior18 (B D : Finset V) (b : V) (e g f : C) : Prop :=
  (F.mate e b ∈ B ∧ F.mate g b ∈ D ∧ F.mate f b ∈ D) ∨
  (F.mate e b ∈ D ∧ F.mate g b ∈ B ∧ F.mate f b ∈ D) ∨
  (F.mate e b ∈ D ∧ F.mate g b ∈ D ∧ F.mate f b ∈ B)

structure Seed18 (z : V) (A B D : Finset V) (e g f : C) (i : ℕ) (a b d : V) : Prop where
  ha : a ∈ A
  hb : b ∈ B
  hd : d ∈ D
  cle : F.CleanThree z a b d
  ae : F.Avoid18 a b d e
  ag : F.Avoid18 a b d g
  af : F.Avoid18 a b d f
  ed : F.mate e d ∈ A
  gd : F.mate g d ∈ B
  fd : F.mate f d ∈ B
  fa : F.mate f a ∈ A
  first : i = 1 → F.mate e a ∈ A ∧ F.mate g a ∈ D ∧
    F.mate e b ∈ D ∧ F.mate g b ∈ D ∧ F.mate f b = z
  second : i = 2 → F.mate e a ∈ D ∧ F.mate g a ∈ A ∧ F.Interior18 B D b e g f

end WildFour.Factorization

/-!
## Routing the three exceptional matchings in two homes

Six regular colours of home B leave exactly one possible partner in
their target set. If e takes this place, the five regular colours of
home A and the two remaining exceptional colours must account for the
seven partners in the other target set.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z x : V} {A B D : Finset V} {e g f : C}

omit [DecidableEq V] in
private theorem mate_ne_colour (h : e ≠ g) : F.mate e z ≠ F.mate g z := by
  intro he
  apply h
  rw [← F.mate_colour e z, ← F.mate_colour g z, he]

/-- Replace the colour of B that need not respect its home by e. -/
private theorem last_place {Y : Finset V} (hz : z ∉ B) (sz : B.card = 7)
    (sy : (Y.erase x).card ≤ 7) (hf : F.mate f z ∈ B) (he : F.mate e z ∉ B)
    (hg : F.mate g z ∉ B) (eg : e ≠ g)
    (rb : ∀ c, F.mate c z ∈ B → c ≠ f → F.mate c x ∈ Y) (ey : F.mate e x ∈ Y) :
    F.mate g x ∉ Y := by
  let S := insert (F.mate e z) (B.erase (F.mate f z))
  have nz : z ∉ S := by simp [S, (F.ne e z).symm, hz]
  have size : S.card = 7 := by
    unfold S
    rw [card_insert_of_notMem (fun h => he (mem_erase.mp h).2), card_erase_add_one hf, sz]
  apply full_team_target nz size sy
  · intro c hc
    rcases mem_insert.mp hc with eq | hh
    · have ce : c = e := by rw [← F.mate_colour c z, ← F.mate_colour e z, eq]
      exact ce.symm ▸ ey
    obtain ⟨ne, hb⟩ := mem_erase.mp hh
    exact rb c hb (fun eq => ne (by rw [eq]))
  · intro hg'
    rcases mem_insert.mp hg' with eq | hh
    · exact mate_ne_colour eg eq.symm
    · exact hg (mem_erase.mp hh).2

private theorem home_room {S : Finset V} (hs : S.card = 7) (hx : x ∈ S) :
    ((insert z S).erase x).card ≤ 7 := by
  rw [card_erase_of_mem (mem_insert_of_mem hx)]
  have := card_insert_le z S
  omega

namespace ThreeOutliers

variable (h : F.ThreeOutliers z A B D e g f)
include h

private theorem route (x : V) (X Y Z : Finset V)
    (sx : (X.erase x).card ≤ 7) (sy : (Y.erase x).card ≤ 7) (sz : (Z.erase x).card ≤ 7)
    (all : ∀ y, y ∈ X ∨ y ∈ Y ∨ y ∈ Z)
    (ra : ∀ c, F.RegularHome z A B D c → F.mate c x ∈ X)
    (rb : ∀ c, F.RegularHome z B D A c → F.mate c x ∈ Y)
    (rd : ∀ c, F.RegularHome z D A B c → F.mate c x ∈ Z) :
    (F.mate e x ∈ Y ∧ F.mate g x ∈ X ∧ F.mate f x ∈ X) ∨
    (F.mate e x ∈ X ∧ F.mate g x ∈ Y ∧ F.mate f x ∈ X) ∨
    (F.mate e x ∈ X ∧ F.mate g x ∈ X ∧ F.mate f x ∈ Y) := by
  have t := h.teams
  have neb := disjoint_left.mp t.ab h.ea
  have ngb := disjoint_left.mp t.ab h.ga
  have nfa := disjoint_left.mp t.ab.symm h.fb
  have ned := disjoint_left.mp t.ad h.ea
  have ngd := disjoint_left.mp t.ad h.ga
  have nfd := disjoint_left.mp t.bd h.fb
  have dz (c : C) (hc : F.mate c z ∈ D) : F.mate c x ∈ Z :=
    rd c ((h.reg c (fun he => ned (he ▸ hc)) (fun hg => ngd (hg ▸ hc))
      (fun hf => nfd (hf ▸ hc))).2.2 hc)
  have xy (c : C) (hc : F.mate c z ∉ D) : F.mate c x ∈ X ∨ F.mate c x ∈ Y :=
    (all (F.mate c x)).imp_right fun hy =>
      hy.resolve_right (full_team_target t.rootD t.sizeD sz dz hc)
  have by' (c : C) (hc : F.mate c z ∈ B) (hf : c ≠ f) : F.mate c x ∈ Y :=
    rb c ((h.reg c (fun he => neb (he ▸ hc)) (fun hg => ngb (hg ▸ hc)) hf).2.1 hc)
  have outside (fy : F.mate f x ∈ Y) (c : C) (hc : F.mate c z ∉ B) : F.mate c x ∉ Y := by
    refine full_team_target t.rootB t.sizeB sy ?_ hc
    intro i hi
    by_cases hf : i = f
    · exact hf.symm ▸ fy
    exact by' i hi hf
  rcases xy e ned with ex | ey
  · rcases xy g ngd with gx | gy
    · refine .inr (.inr ⟨ex, gx, (xy f nfd).resolve_left
        (full_team_target t.rootA t.sizeA sx ?_ nfa)⟩)
      intro c hc
      by_cases he : c = e
      · exact he.symm ▸ ex
      by_cases hg : c = g
      · exact hg.symm ▸ gx
      exact ra c ((h.reg c he hg (fun hf => nfa (hf ▸ hc))).1 hc)
    · exact .inr (.inl ⟨ex, gy, (xy f nfd).resolve_right (fun fy => outside fy g ngb gy)⟩)
  · have gy := last_place t.rootB t.sizeB sy h.fb neb ngb h.eg by' ey
    exact .inl ⟨ey, (xy g ngd).resolve_right gy,
      (xy f nfd).resolve_right (fun fy => outside fy e neb ey)⟩

theorem onA (hx : x ∈ A) :
    (F.mate e x ∈ D ∧ F.mate g x ∈ insert z A ∧ F.mate f x ∈ insert z A) ∨
    (F.mate e x ∈ insert z A ∧ F.mate g x ∈ D ∧ F.mate f x ∈ insert z A) ∨
    (F.mate e x ∈ insert z A ∧ F.mate g x ∈ insert z A ∧ F.mate f x ∈ D) := by
  have t := h.teams
  refine h.route x (insert z A) D B (home_room t.sizeA hx) (card_erase_le.trans t.sizeD.le)
    (card_erase_le.trans t.sizeB.le) ?_ (fun _ r => r.1 x (mem_insert_of_mem hx))
    (fun _ r => r.2.2 x hx) (fun _ r => r.2.1 x hx)
  intro y
  rw [mem_insert]
  exact (t.cases y).elim (fun hz => .inl (.inl hz))
    (fun hy => hy.imp (fun ha => .inr ha) Or.symm)

theorem onB (hx : x ∈ B) :
    (F.mate e x ∈ insert z B ∧ F.mate g x ∈ D ∧ F.mate f x ∈ D) ∨
    (F.mate e x ∈ D ∧ F.mate g x ∈ insert z B ∧ F.mate f x ∈ D) ∨
    (F.mate e x ∈ D ∧ F.mate g x ∈ D ∧ F.mate f x ∈ insert z B) := by
  have t := h.teams
  refine h.route x D (insert z B) A (card_erase_le.trans t.sizeD.le) (home_room t.sizeB hx)
    (card_erase_le.trans t.sizeA.le) ?_ (fun _ r => r.2.1 x hx)
    (fun _ r => r.1 x (mem_insert_of_mem hx)) (fun _ r => r.2.2 x hx)
  intro y
  rw [mem_insert]
  rcases t.cases y with hz|ha|hb|hd
  · exact .inr (.inl (.inl hz))
  · exact .inr (.inr ha)
  · exact .inr (.inl (.inr hb))
  · exact .inl hd

theorem onD (hx : x ∈ D) :
    (F.mate e x ∈ A ∧ F.mate g x ∈ B ∧ F.mate f x ∈ B) ∨
    (F.mate e x ∈ B ∧ F.mate g x ∈ A ∧ F.mate f x ∈ B) ∨
    (F.mate e x ∈ B ∧ F.mate g x ∈ B ∧ F.mate f x ∈ A) := by
  have t := h.teams
  refine h.route x B A (insert z D) (card_erase_le.trans t.sizeB.le)
    (card_erase_le.trans t.sizeA.le) (home_room t.sizeD hx) ?_ (fun _ r => r.2.2 x hx)
    (fun _ r => r.2.1 x hx) (fun _ r => r.1 x (mem_insert_of_mem hx))
  intro y
  rw [mem_insert]
  rcases t.cases y with hz|ha|hb|hd
  · exact .inr (.inr (.inl hz))
  · exact .inr (.inl ha)
  · exact .inl hb
  · exact .inr (.inr (.inr hd))

end ThreeOutliers
end WildFour.Factorization

/-! ## The two possible profiles of three exceptional matchings -/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {A B D : Finset V} {c e g f : C}

private theorem count_at_home {S : Finset V} (root : z ∉ S) (rd : z ∉ D)
    (dis : Disjoint S D) (routes : ∀ x ∈ S, F.mate c x ∈ insert z S ∨ F.mate c x ∈ D) :
    (F.ends S c).card + (F.between S D c).card +
    (if F.mate c z ∈ S then 1 else 0) = S.card := by
  have point (x : V) (hx : x ∈ S) :
      (if F.mate c x ∈ S then 1 else 0) + (if F.mate c x ∈ D then 1 else 0) +
      (if x = F.mate c z then 1 else 0) = 1 := by
    have eq : x = F.mate c z ↔ F.mate c x = z :=
      ⟨fun h => by rw [h, F.invol], fun h => (F.invol c x).symm.trans (congrArg (F.mate c) h)⟩
    simp only [eq]
    rcases routes x hx with hi|hd
    · rcases mem_insert.mp hi with hz|hs
      · simp [hz, root, rd]
      · have ne : F.mate c x ≠ z := fun he => root (he ▸ hs)
        simp [hs, disjoint_left.mp dis hs, ne]
    · have ne : F.mate c x ≠ z := fun he => rd (he ▸ hd)
      simp [hd, disjoint_left.mp dis.symm hd, ne]
  have total := sum_const_nat point
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_boole, sum_boole, mul_one] at total
  exact total

private theorem profile_at_home (t : ThreeTeams z A B D)
    (ca : F.mate c z ∈ A) (bad : ¬ F.RegularThree z A B D c)
    (ra : ∀ x ∈ A, F.mate c x ∈ insert z A ∨ F.mate c x ∈ D)
    (rb : ∀ x ∈ B, F.mate c x ∈ insert z B ∨ F.mate c x ∈ D)
    (rd : ∀ x ∈ D, F.mate c x ∈ A ∨ F.mate c x ∈ B) :
    ∃ i : ℕ, i ≤ 2 ∧ F.ProfileMatches z A B D c (.left18 i) := by
  have na := disjoint_left.mp t.ab ca
  have nd := disjoint_left.mp t.ad ca
  have ac := count_at_home t.rootA t.rootD t.ad ra
  have bc := count_at_home t.rootB t.rootD t.bd rb
  rw [ite_eq_left ca, t.sizeA] at ac
  rw [ite_eq_right na, t.sizeB] at bc
  have dc : (F.between A D c).card + (F.between B D c).card = 7 := by
    rw [F.between_symm A D, F.between_symm B D, ← t.sizeD]
    have eq : (D.filter fun x => F.mate c x ∉ A) = F.between D B c := by
      apply filter_congr
      intro x hx
      exact ⟨fun hn => (rd x hx).resolve_left hn, fun hb => disjoint_left.mp t.ab.symm hb⟩
    rw [← eq]
    exact card_filter_add_card_filter_not _
  have ne : (F.ends A c).card ≠ 6 := by
    intro full
    have ad : (F.between A D c).card = 0 := by omega
    have bd : (F.between B D c).card = 7 := by omega
    apply bad
    refine ⟨fun _ => ⟨?_, card_filter_eq_iff.mp (bd.trans t.sizeB.symm), ?_⟩,
      fun hb => False.elim (na hb), fun hd => False.elim (nd hd)⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|ha
      · exact mem_insert_of_mem ca
      exact (ra x ha).resolve_right (card_filter_eq_zero_iff.mp ad x ha)
    · rw [F.between_symm] at bd
      exact card_filter_eq_iff.mp (bd.trans t.sizeD.symm)
  let i := (F.ends A c).card / 2
  have aa : (F.ends A c).card = 2*i := F.ends_double A c
  refine ⟨i, by omega, ⟨aa, ?_, ?_, ?_, ?_, ?_, ite_eq_left ca, ite_eq_right na,
    ite_eq_right nd⟩⟩
  · change _ = 2*(3-i)
    omega
  · apply card_filter_eq_zero_iff.mpr
    intro x hx
    exact (rd x hx).elim (fun ha => disjoint_left.mp t.ad ha) (fun hb => disjoint_left.mp t.bd hb)
  · apply card_filter_eq_zero_iff.mpr
    intro x hx hb
    rcases ra x hx with hi|hd
    · rcases mem_insert.mp hi with hz|ha
      · exact t.rootB (hz ▸ hb)
      · exact disjoint_left.mp t.ab ha hb
    · exact disjoint_left.mp t.bd hb hd
  · change _ = 6-2*i
    omega
  · change _ = 1+2*i
    omega

namespace ThreeOutliers

variable (h : F.ThreeOutliers z A B D e g f)
include h

private theorem directions (hc : c = e ∨ c = g ∨ c = f) :
    (∀ x ∈ A, F.mate c x ∈ insert z A ∨ F.mate c x ∈ D) ∧
    (∀ x ∈ B, F.mate c x ∈ insert z B ∨ F.mate c x ∈ D) ∧
    (∀ x ∈ D, F.mate c x ∈ A ∨ F.mate c x ∈ B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have r := h.onA hx
    rcases hc with rfl|rfl|rfl <;> tauto
  · intro x hx
    have r := h.onB hx
    rcases hc with rfl|rfl|rfl <;> tauto
  · intro x hx
    have r := h.onD hx
    rcases hc with rfl|rfl|rfl <;> tauto

/-- Every point of A belongs to exactly one exceptional crossing to D. -/
private theorem crossings :
    (F.between A D e).card + (F.between A D g).card + (F.between A D f).card = 7 := by
  have off {x : V} (hx : x ∈ insert z A) : x ∉ D := by
    rcases mem_insert.mp hx with rfl|ha
    · exact h.teams.rootD
    · exact disjoint_left.mp h.teams.ad ha
  have point (x : V) (hx : x ∈ A) :
      (if F.mate e x ∈ D then 1 else 0) + (if F.mate g x ∈ D then 1 else 0) +
      (if F.mate f x ∈ D then 1 else 0) = 1 := by
    rcases h.onA hx with ⟨he,hg,hf⟩|⟨he,hg,hf⟩|⟨he,hg,hf⟩
    · simp [he, off hg, off hf]
    · simp [off he, hg, off hf]
    · simp [off he, off hg, hf]
  have total := sum_const_nat point
  rw [sum_add_distrib, sum_add_distrib, sum_boole, sum_boole, sum_boole, h.teams.sizeA,
    mul_one] at total
  exact total

theorem full : F.Full18 z A B D e g f 1 0 ∨ F.Full18 z A B D e g f 2 1 := by
  obtain ⟨ea,eb,ed⟩ := h.directions (c := e) (.inl rfl)
  obtain ⟨ga,gb,gd⟩ := h.directions (c := g) (.inr (.inl rfl))
  obtain ⟨fa,fb,fd⟩ := h.directions (c := f) (.inr (.inr rfl))
  obtain ⟨i, li, pe⟩ := profile_at_home h.teams h.ea h.badE ea eb ed
  obtain ⟨j, lj, pg⟩ := profile_at_home h.teams h.ga h.badG ga gb gd
  obtain ⟨k, lk, pf'⟩ := profile_at_home h.teams.swapped h.fb (fun r => h.badF r.swapped)
    fb fa (fun x hx => (fd x hx).symm)
  have pf : F.ProfileMatches z A B D f (.right18 k) :=
    ⟨pf'.bb, pf'.aa, pf'.dd, (F.between_symm _ _ _).trans pf'.ab, pf'.bd, pf'.ad,
      pf'.b, pf'.a, pf'.d⟩
  have le : 2*i ≤ 2*j := pe.aa ▸ pg.aa ▸ h.lt
  have count : 6-2*i + (6-2*j) + (1+2*k) = 7 := by
    have eq := h.crossings
    rw [pe.ad, pg.ad, pf.ad] at eq
    exact eq
  have cases : (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 2 ∧ k = 1) := by omega
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .inl ⟨pe,pg,pf⟩
  · exact .inr ⟨pe,pg,pf⟩

end ThreeOutliers
end WildFour.Factorization
