import WildThreeIncidence

/-! # Choosing a clean transversal through one exceptional unmatched point -/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

/-- The seed contains the point missed by e but not the point missed by f.
For m below two we require b to lie on an internal B edge of e. -/
structure SpecialThree (z : V) (A B D : Finset V) (e f : C) (m : ℕ) (a b d : V) : Prop where
  ha : a ∈ A
  hb : b ∈ B
  hd : d ∈ D
  ea : a = F.mate e z
  fb : b ≠ F.mate f z
  clean : F.CleanThree z a b d
  ed : F.mate e d ∈ A
  fd : F.mate f d ∈ B
  off : F.mate f d ≠ b
  pick : m < 2 → F.mate e b ∈ B

variable {F} {z a b d : V} {A B D : Finset V} {e f : C} {m : ℕ}

namespace TwoHomes

theorem other (h : F.TwoHomes z A B D e f) : F.mate f (F.mate e z) ∈ D := by
  rcases h.onA h.ea with h1|h2
  · exact h1.2
  exact False.elim (h.teams.rootD (F.invol e z ▸ h2.1))

theorem choices (h : F.TwoHomes z A B D e f) (hm : (F.ends A e).card = 2*m)
    (low : m ≤ 2) : ∃ S : Finset (V × V × V),
    (6 - 2*m) * (if m = 1 then 1 else 3) ≤ S.card ∧
    ∀ p ∈ S, F.SpecialThree z A B D e f m p.1 p.2.1 p.2.2 := by
  let a := F.mate e z
  let X := F.between D A e
  let Y := if m = 2 then B.erase (F.mate f z) else F.ends B e
  let cut (d : V) : Finset V := {F.mate f d, F.mate (F.colour z d) a, F.mate (F.colour a d) z}
  let sec (d : V) := (Y \ cut d).image fun b => (a,b,d)
  have t := h.teams
  obtain ⟨_, bb, ad, _⟩ := h.sizes hm
  have count : X.card = 6 - 2*m := (F.between_symm D A e).trans ad
  have size : Y.card = if m = 1 then 4 else 6 := by
    unfold Y
    split
    next he => rw [card_erase_of_mem h.fb, t.sizeB, he]; decide
    next he => rw [bb]; split <;> omega
  have good (b : V) (hb : b ∈ Y) :
      b ∈ B ∧ b ≠ F.mate f z ∧ (m < 2 → F.mate e b ∈ B) := by
    unfold Y at hb
    split at hb
    next hm2 =>
      exact ⟨(mem_erase.mp hb).2, (mem_erase.mp hb).1, fun hn => False.elim (by omega)⟩
    next =>
      obtain ⟨hb, eb⟩ := mem_filter.mp hb
      refine ⟨hb, ?_, fun _ => eb⟩
      rintro rfl
      exact disjoint_left.mp t.bd eb h.swap.other
  have sep : (↑X : Set V).PairwiseDisjoint sec := by
    intro d _ w _ ne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨b, _, rfl⟩ := mem_image.mp hp
    obtain ⟨b', _, heq⟩ := mem_image.mp hq
    exact ne (congrArg (fun p : V × V × V => p.2.2) heq.symm)
  refine ⟨X.biUnion sec, ?_, ?_⟩
  · rw [card_biUnion sep, ← count]
    apply card_nsmul_le_sum X (fun d => (sec d).card) (if m = 1 then 1 else 3)
    intro d _
    have inj : Function.Injective (fun b : V => (a,b,d)) := by
      intro b b' heq
      exact congrArg (fun p : V × V × V => p.2.1) heq
    unfold sec
    rw [card_image_of_injective _ inj]
    have lc : (cut d).card ≤ 3 := card_le_three
    have le := card_le_card_sdiff_add_card (s := Y) (t := cut d)
    split <;> split at size <;> omega
  · intro p hp
    obtain ⟨d, hx, hw⟩ := mem_biUnion.mp hp
    obtain ⟨hd, ed⟩ := mem_filter.mp hx
    obtain ⟨b, hy, rfl⟩ := mem_image.mp hw
    obtain ⟨hb, ho⟩ := mem_sdiff.mp hy
    obtain ⟨hb, fb, pick⟩ := good b hb
    have fd := ((h.onD hd).resolve_left fun bad => disjoint_left.mp t.ab ed bad.1).2
    simp only [cut, mem_insert, mem_singleton, not_or] at ho
    have ha : a ∈ A := h.ea
    have ab : a ≠ b := fun he => disjoint_left.mp t.ab (he ▸ ha) hb
    have bd : b ≠ d := fun he => disjoint_left.mp t.bd (he ▸ hb) hd
    have zb : z ≠ b := fun he => t.rootB (he.symm ▸ hb)
    refine ⟨ha, hb, hd, rfl, fb, ⟨?_, ?_, ?_⟩, ed, fd, Ne.symm ho.1, pick⟩
    · change F.colour z (F.mate e z) ≠ F.colour b d
      rw [F.mate_colour, F.symm b d]
      intro he
      have eq := (F.edge e d b bd.symm).mp he.symm
      exact disjoint_left.mp t.ab (eq ▸ ed) hb
    · intro he
      exact ho.2.2 ((F.edge _ _ _ zb).mp he).symm
    · intro he
      exact ho.2.1 ((F.edge _ _ _ ab).mp he.symm).symm

end TwoHomes

theorem SpecialThree.edge_colours (s : F.SpecialThree z A B D e f m a b d)
    (h : F.TwoHomes z A B D e f) :
    F.colour a b ≠ e ∧ F.colour a d ≠ e ∧ F.colour b d ≠ e ∧
    F.colour a b ≠ f ∧ F.colour a d ≠ f ∧ F.colour b d ≠ f := by
  have t := h.teams
  have ab : a ≠ b := fun he => disjoint_left.mp t.ab (he ▸ s.ha) s.hb
  have bd : b ≠ d := fun he => disjoint_left.mp t.bd (he ▸ s.hb) s.hd
  have ad : a ≠ d := fun he => disjoint_left.mp t.ad (he ▸ s.ha) s.hd
  have ea : F.mate e a = z := by rw [s.ea, F.invol]
  have fa : F.mate f a ∈ D := by rw [s.ea]; exact h.other
  rw [F.symm b d, F.symm a d]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eq
    exact t.rootB (ea ▸ ((F.edge _ _ _ ab).mp eq).symm ▸ s.hb)
  · rw [F.symm d a]
    intro eq
    exact t.rootD (ea ▸ ((F.edge _ _ _ ad).mp eq).symm ▸ s.hd)
  · intro eq
    exact disjoint_left.mp t.ab (((F.edge _ _ _ bd.symm).mp eq) ▸ s.ed) s.hb
  · intro eq
    exact disjoint_left.mp t.bd s.hb (((F.edge _ _ _ ab).mp eq) ▸ fa)
  · intro eq
    exact disjoint_left.mp t.ab s.ha (((F.edge _ _ _ ad.symm).mp eq) ▸ s.fd)
  · exact fun eq => s.off ((F.edge _ _ _ bd.symm).mp eq)

end WildFour.Factorization

/-! ## Exceptional matching profiles after the seed has been removed -/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z a b d : V} {A B D : Finset V} {e f : C} {m k : ℕ}

private theorem TwoHomes.noD (h : F.TwoHomes z A B D e f) (d : V) :
    (F.ends (D.erase d) e).card = 0 := by
  apply card_filter_eq_zero_iff.mpr
  intro x hx hm
  have hd := (mem_erase.mp hm).2
  rcases h.onD (mem_erase.mp hx).2 with he|he
  · exact disjoint_left.mp h.teams.bd he.1 hd
  · exact disjoint_left.mp h.teams.ad he.1 hd

private theorem TwoHomes.noAB (h : F.TwoHomes z A B D e f) (a b : V) :
    (F.between (A.erase a) (B.erase b) e).card = 0 := by
  apply card_filter_eq_zero_iff.mpr
  intro x hx hm
  have hb := (mem_erase.mp hm).2
  rcases h.onA (mem_erase.mp hx).2 with he|he
  · rcases mem_insert.mp he.1 with hz|ha
    · exact h.teams.rootB (hz ▸ hb)
    · exact disjoint_left.mp h.teams.ab ha hb
  · exact disjoint_left.mp h.teams.bd hb he.1

namespace SpecialThree

private theorem b_choices (s : F.SpecialThree z A B D e f m a b d)
    (h : F.TwoHomes z A B D e f) :
    (F.mate e b ∈ B ∧ F.mate f b ∈ D) ∨ (F.mate e b ∈ D ∧ F.mate f b ∈ B) := by
  rcases h.swap.onA s.hb with h1|h2
  · rcases mem_insert.mp h1.1 with hz|hb
    · exact False.elim (s.fb ((F.invol f b).symm.trans (congrArg (F.mate f) hz)))
    · exact .inr ⟨h1.2, hb⟩
  · rcases mem_insert.mp h2.2 with hz|hb
    · have eq := (F.invol e b).symm.trans (congrArg (F.mate e) hz)
      exact False.elim (disjoint_left.mp h.teams.ab h.ea (eq ▸ s.hb))
    · exact .inl ⟨hb, h2.1⟩

private theorem profileE (s : F.SpecialThree z A B D e f m a b d)
    (h : F.TwoHomes z A B D e f) (hm : (F.ends A e).card = 2*m)
    (lm : m ≤ 2) (kb : (if F.mate e b ∈ B then 1 else 0) = k)
    (kd : (if F.mate e b ∈ D then 1 else 0) = 1-k) :
    F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) e (.excE m k) := by
  have t := h.teams
  obtain ⟨_, bb, ad, bd⟩ := h.sizes hm
  have ea : F.mate e a = z := by rw [s.ea, F.invol]
  have ne : F.mate e b ≠ d := by
    intro he
    have eq := (F.invol e b).symm.trans (congrArg (F.mate e) he)
    exact disjoint_left.mp t.ab s.ed (eq ▸ s.hb)
  have nda := disjoint_left.mp t.ab h.ea
  have ndd := disjoint_left.mp t.ad h.ea
  refine ⟨?_, ?_, h.noD d, h.noAB a b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [F.ends_erase s.ha, ea, ite_eq_right t.rootA, Nat.add_zero] at hm
    exact hm
  · change _ = 2*(3-m-k)
    rw [F.ends_erase s.hb] at bb
    by_cases he : F.mate e b ∈ B <;> simp only [he, ite_true, ite_false] at kb bb <;> omega
  · change _ = 5-2*m
    have del := F.between_erase s.ha s.hd e
    rw [ad, ea, ite_eq_right (show z ≠ d from fun he => t.rootD (he.symm ▸ s.hd)),
      ite_eq_right t.rootD, ite_eq_left s.ed] at del
    omega
  · change _ = 2*m+k
    have del := F.between_erase s.hb s.hd e
    rw [bd, ite_eq_right ne, kd, ite_eq_right (disjoint_left.mp t.ab s.ed)] at del
    split at kb <;> omega
  · exact ite_eq_right (fun hx => (mem_erase.mp hx).1 s.ea.symm)
  · exact ite_eq_right (fun hx => nda (mem_erase.mp hx).2)
  · exact ite_eq_right (fun hx => ndd (mem_erase.mp hx).2)

private theorem profileF (s : F.SpecialThree z A B D e f m a b d)
    (h : F.TwoHomes z A B D e f) (hm : (F.ends A e).card = 2*m)
    (lm : m ≤ 2) (kb : (if F.mate f b ∈ B then 1 else 0) = 1-k)
    (kd : (if F.mate f b ∈ D then 1 else 0) = k) :
    F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) f (.excF m k) := by
  have t := h.teams
  have bb := h.home_symm.symm.trans hm
  obtain ⟨_, aa, bd, ad⟩ := h.swap.sizes bb
  have fa : F.mate f a ∈ D := by rw [s.ea]; exact h.other
  have nad : F.mate f a ≠ d := by
    intro he
    have eq := (F.invol f a).symm.trans (congrArg (F.mate f) he)
    exact disjoint_left.mp t.ab (eq ▸ s.ha) s.fd
  have nbd : F.mate f b ≠ d := fun he =>
    s.off ((congrArg (F.mate f) he).symm.trans (F.invol f b))
  refine ⟨?_, ?_, h.swap.noD d, (F.between_symm _ _ _).trans (h.swap.noAB b a),
    ?_, ?_, ?_, ?_, ?_⟩
  · change _ = 2*(3-m)
    rw [F.ends_erase s.ha, ite_eq_right (disjoint_left.mp t.ad.symm fa)] at aa
    omega
  · change _ = 2*(m+k-1)
    rw [F.ends_erase s.hb] at bb
    have kl : k ≤ 1 := by split at kd <;> omega
    by_cases he : F.mate f b ∈ B <;> simp only [he, ite_true, ite_false] at kb bb <;> omega
  · change _ = 2*m
    have del := F.between_erase s.ha s.hd f
    rw [ad, ite_eq_right nad, ite_eq_left fa, ite_eq_right (disjoint_left.mp t.ab.symm s.fd)] at del
    omega
  · change _ = 5-2*m-k
    have del := F.between_erase s.hb s.hd f
    rw [bd, ite_eq_right nbd, kd, ite_eq_left s.fd] at del
    omega
  · exact ite_eq_right (fun hx => disjoint_left.mp t.ab (mem_erase.mp hx).2 h.fb)
  · exact ite_eq_left (mem_erase.mpr ⟨s.fb.symm, h.fb⟩)
  · exact ite_eq_right (fun hx => disjoint_left.mp t.bd h.fb (mem_erase.mp hx).2)

theorem profiles (s : F.SpecialThree z A B D e f m a b d) (h : F.TwoHomes z A B D e f)
    (hm : (F.ends A e).card = 2*m) (lm : m ≤ 2) :
    ∃ k : ℕ, k ≤ 1 ∧ (k = 0 → m = 2) ∧
    F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) e (.excE m k) ∧
    F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) f (.excF m k) := by
  rcases s.b_choices h with ⟨eb, fd⟩|⟨ed, fb⟩
  · exact ⟨1, le_rfl, by omega,
      s.profileE h hm lm (ite_eq_left eb) (ite_eq_right (disjoint_left.mp h.teams.bd eb)),
      s.profileF h hm lm (ite_eq_right (disjoint_left.mp h.teams.bd.symm fd)) (ite_eq_left fd)⟩
  · have nb := disjoint_left.mp h.teams.bd.symm ed
    have low : ¬m < 2 := fun hl => nb (s.pick hl)
    exact ⟨0, by decide, by omega, s.profileE h hm lm (ite_eq_right nb) (ite_eq_left ed),
      s.profileF h hm lm (ite_eq_left fb) (ite_eq_right (disjoint_left.mp h.teams.bd fb))⟩

end SpecialThree

end WildFour.Factorization

/-!
## The second matching at a crossing edge

If e joins d in D to A, then f joins d to B. Its endpoint in B lies
on an internal B edge of e. The corresponding statement for A follows
by swapping the roles of the exceptional colours.
-/

namespace WildFour.Factorization.TwoHomes
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z a b d : V} {A B D : Finset V} {e f : C}

theorem secondB (h : F.TwoHomes z A B D e f) (hd : d ∈ D) (ed : F.mate e d ∈ A) :
    F.mate f d ∈ B :=
  ((h.onD hd).resolve_left fun bad => disjoint_left.mp h.teams.ab ed bad.1).2

theorem second_internal (h : F.TwoHomes z A B D e f) (hb : b ∈ B) (fb : F.mate f b ∈ D) :
    F.mate e b ∈ B := by
  have t := h.teams
  have first : F.mate f b ∉ insert z B := by
    rw [mem_insert]
    exact fun ht => ht.elim (fun he => t.rootD (he ▸ fb)) (fun hy => disjoint_left.mp t.bd hy fb)
  have he := ((h.swap.onA hb).resolve_left fun bad => first bad.1).2
  rcases mem_insert.mp he with hz|he
  · have eq := (F.invol e b).symm.trans (congrArg (F.mate e) hz)
    exact False.elim (disjoint_left.mp t.ab h.ea (eq ▸ hb))
  · exact he

theorem secondBB (h : F.TwoHomes z A B D e f) (hd : d ∈ D) (ed : F.mate e d ∈ A) :
    F.mate f d ∈ F.ends B e := by
  have hb := h.secondB hd ed
  exact mem_filter.mpr ⟨hb, h.second_internal hb (by rwa [F.invol])⟩

theorem outside_between (h : F.TwoHomes z A B D e f) (d : V) :
    F.mate e z ∉ (F.between A D e).erase (F.mate e d) := by
  intro ha
  have hd := (mem_filter.mp (mem_erase.mp ha).2).2
  exact h.teams.rootD (F.invol e z ▸ hd)

theorem ordinary_sizes (h : F.TwoHomes z A B D e f) (hm : (F.ends A e).card = 2)
    (hd : d ∈ D) (ed : F.mate e d ∈ A) :
    ((F.between A D e).erase (F.mate e d)).card = 3 ∧
    ((F.between B D f).erase (F.mate f d)).card = 3 ∧
    F.mate e z ∉ (F.between A D e).erase (F.mate e d) ∧
    F.mate f z ∉ (F.between B D f).erase (F.mate f d) := by
  have left : F.mate e d ∈ F.between A D e := mem_filter.mpr ⟨ed, by rwa [F.invol]⟩
  have right : F.mate f d ∈ F.between B D f :=
    mem_filter.mpr ⟨h.secondB hd ed, by rwa [F.invol]⟩
  rw [card_erase_of_mem left, card_erase_of_mem right, (h.sizes (m := 1) hm).2.2.1,
    (h.swap.sizes (m := 1) (h.home_symm.symm.trans hm)).2.2.1]
  exact ⟨rfl, rfl, h.outside_between d, h.swap.outside_between d⟩

theorem ordinary_left (h : F.TwoHomes z A B D e f) (hd : d ∈ D) (ed : F.mate e d ∈ A)
    (hb : b ∈ (F.between B D f).erase (F.mate f d))
    (clean : F.CleanThree z (F.mate e z) b d) :
    F.SpecialThree z A B D e f 1 (F.mate e z) b d := by
  have ne : b ≠ F.mate f z := fun eq => h.swap.outside_between d (eq ▸ hb)
  obtain ⟨off, hb⟩ := mem_erase.mp hb
  obtain ⟨hb, fb⟩ := mem_filter.mp hb
  exact ⟨h.ea, hb, hd, rfl, ne, clean, ed, h.secondB hd ed, off.symm,
    fun _ => h.second_internal hb fb⟩

theorem ordinary_right (h : F.TwoHomes z A B D e f) (hd : d ∈ D) (ed : F.mate e d ∈ A)
    (ha : a ∈ (F.between A D e).erase (F.mate e d))
    (clean : F.CleanThree z a (F.mate f z) d) :
    F.SpecialThree z B A D f e 1 (F.mate f z) a d := by
  apply h.swap.ordinary_left hd (h.secondB hd ed) ha
  exact ⟨clean.2.1, clean.1, by rw [F.symm (F.mate f z) a]; exact clean.2.2⟩

end WildFour.Factorization.TwoHomes

/-!
## Ordinary seeds when each exceptional colour has one pair in its home

Take a and b from the endpoints of the remaining crossings to D in e
and f respectively. In e, deleting the seed removes two distinct AD
edges and a BB edge. The calculation for f follows by swapping A and B.
-/

namespace WildFour.Factorization.TwoHomes
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z a b d : V} {A B D : Finset V} {e f : C}

private theorem ordinary_first (h : F.TwoHomes z A B D e f) (hm : (F.ends A e).card = 2)
    (hd : d ∈ D) (ed : F.mate e d ∈ A)
    (ha : a ∈ (F.between A D e).erase (F.mate e d))
    (hb : b ∈ (F.between B D f).erase (F.mate f d)) :
    F.colour a b ≠ e ∧ F.colour a d ≠ e ∧ F.colour b d ≠ e ∧
    F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) e ⟨1,1,0,0,2,3,1,0,0⟩ := by
  have t := h.teams
  have za : F.mate e z ≠ a := fun he => h.outside_between d (he.symm ▸ ha)
  obtain ⟨off, ha⟩ := mem_erase.mp ha
  obtain ⟨ha, ea⟩ := mem_filter.mp ha
  obtain ⟨hb, fb⟩ := mem_filter.mp (mem_erase.mp hb).2
  have eb := h.second_internal hb fb
  have ab : a ≠ b := fun he => disjoint_left.mp t.ab (he ▸ ha) hb
  have ad : a ≠ d := fun he => disjoint_left.mp t.ad (he ▸ ha) hd
  have bd : b ≠ d := fun he => disjoint_left.mp t.bd (he ▸ hb) hd
  have nad : F.mate e a ≠ d := fun he =>
    off ((F.invol e a).symm.trans (congrArg (F.mate e) he))
  have nbd : F.mate e b ≠ d := fun he => disjoint_left.mp t.bd (he ▸ eb) hd
  have nab : F.mate e a ≠ b := fun he => disjoint_left.mp t.bd hb (he ▸ ea)
  obtain ⟨_, bb, ac, bc⟩ := h.sizes (m := 1) hm
  refine ⟨fun he => nab ((F.edge _ _ _ ab).mp he), fun he => nad ((F.edge _ _ _ ad).mp he),
    fun he => nbd ((F.edge _ _ _ bd).mp he), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [F.ends_erase ha, ite_eq_right (disjoint_left.mp t.ad.symm ea), Nat.add_zero] at hm
    exact hm
  · change _ = 2
    rw [F.ends_erase hb, ite_eq_left eb] at bb
    omega
  · apply card_filter_eq_zero_iff.mpr
    intro x hx hy
    have md := (mem_erase.mp hy).2
    rcases h.onD (mem_erase.mp hx).2 with he|he
    · exact disjoint_left.mp t.bd he.1 md
    · exact disjoint_left.mp t.ad he.1 md
  · apply card_filter_eq_zero_iff.mpr
    intro x hx hy
    have mb := (mem_erase.mp hy).2
    rcases h.onA (mem_erase.mp hx).2 with he|he
    · rcases mem_insert.mp he.1 with hz|ha'
      · exact t.rootB (hz ▸ mb)
      · exact disjoint_left.mp t.ab ha' mb
    · exact disjoint_left.mp t.bd mb he.1
  · change _ = 2
    have del := F.between_erase ha hd e
    rw [ac, ite_eq_right nad, ite_eq_left ea, ite_eq_left ed] at del
    omega
  · change _ = 3
    have del := F.between_erase hb hd e
    rw [bc, ite_eq_right nbd, ite_eq_right (disjoint_left.mp t.bd eb),
      ite_eq_right (disjoint_left.mp t.ab ed)] at del
    omega
  · exact ite_eq_left (mem_erase.mpr ⟨za, h.ea⟩)
  · exact ite_eq_right (fun hx => disjoint_left.mp t.ab h.ea (mem_erase.mp hx).2)
  · exact ite_eq_right (fun hx => disjoint_left.mp t.ad h.ea (mem_erase.mp hx).2)

theorem ordinary (h : F.TwoHomes z A B D e f) (hm : (F.ends A e).card = 2)
    (hd : d ∈ D) (ed : F.mate e d ∈ A)
    (ha : a ∈ (F.between A D e).erase (F.mate e d))
    (hb : b ∈ (F.between B D f).erase (F.mate f d)) :
    a ∈ A ∧ b ∈ B ∧ a ≠ F.mate e z ∧ b ≠ F.mate f z ∧
    F.colour a b ≠ e ∧ F.colour a d ≠ e ∧ F.colour b d ≠ e ∧
    F.colour a b ≠ f ∧ F.colour a d ≠ f ∧ F.colour b d ≠ f ∧
    F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) e ⟨1,1,0,0,2,3,1,0,0⟩ ∧
    F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) f ⟨1,1,0,0,3,2,0,1,0⟩ := by
  obtain ⟨abe, ade, bde, pe⟩ := h.ordinary_first hm hd ed ha hb
  obtain ⟨baf, bdf, adf, pf⟩ := h.swap.ordinary_first (h.home_symm.symm.trans hm) hd
    (h.secondB hd ed) hb ha
  exact ⟨(mem_filter.mp (mem_erase.mp ha).2).1, (mem_filter.mp (mem_erase.mp hb).2).1,
    fun he => h.outside_between d (he ▸ ha), fun he => h.swap.outside_between d (he ▸ hb),
    abe, ade, bde, by rwa [F.symm a b], adf, bdf, pe,
    ⟨pf.bb, pf.aa, pf.dd, (F.between_symm _ _ _).trans pf.ab, pf.bd, pf.ad, pf.b, pf.a, pf.d⟩⟩

end WildFour.Factorization.TwoHomes

/-!
## Weighted count of seeds when both exceptional colours have two home pairs

There are at least six seeds in this direction. A seed has weight one
when its B point belongs to an internal B pair of e. Otherwise it has
weight two. For a given d, one endpoint of the unique internal B pair
of e is the f partner of d and hence excluded. The weight-one seeds
therefore inject into the two available choices for d.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
    {z : V} {A B D : Finset V} {e f : C}

theorem TwoHomes.twice_seeds (h : F.TwoHomes z A B D e f)
    (hm : (F.ends A e).card = 4) :
    ∃ S : Finset (V × V × V),
      (10 ≤ ∑ p ∈ S, if F.mate e p.2.1 ∈ B then (1 : ℕ) else 2) ∧
      ∀ p ∈ S, F.SpecialThree z A B D e f 2 p.1 p.2.1 p.2.2 := by
  obtain ⟨S,size,good⟩ := h.choices (m := 2) hm le_rfl
  change 6 ≤ S.card at size
  obtain ⟨_,bb,ad,_⟩ := h.sizes (m := 2) hm
  change (F.ends B e).card = 2 at bb
  have two : (F.between D A e).card = 2 := (F.between_symm D A e).trans ad
  let light (p : V × V × V) := F.mate e p.2.1 ∈ B
  have few : (S.filter light).card ≤ 2 := by
    rw [← two]
    apply card_le_card_of_injOn (fun p : V × V × V => p.2.2)
    · intro p hp
      have sp := good p (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨sp.hd,sp.ed⟩
    intro p hp q hq same
    change p.2.2 = q.2.2 at same
    obtain ⟨ps,ep⟩ := mem_filter.mp hp
    obtain ⟨qs,eq⟩ := mem_filter.mp hq
    have sp := good p ps
    have sq := good q qs
    have single : ((F.ends B e).erase (F.mate f p.2.2)).card ≤ 1 := by
      rw [card_erase_of_mem (h.secondBB sp.hd sp.ed),bb]
    have x : p.2.1 ∈ (F.ends B e).erase (F.mate f p.2.2) :=
      mem_erase.mpr ⟨sp.off.symm,mem_filter.mpr ⟨sp.hb,ep⟩⟩
    have y : q.2.1 ∈ (F.ends B e).erase (F.mate f p.2.2) := by
      rw [same]
      exact mem_erase.mpr ⟨sq.off.symm,mem_filter.mpr ⟨sq.hb,eq⟩⟩
    exact Prod.ext (sp.ea.trans sq.ea.symm) (Prod.ext (card_le_one_iff.mp single x y) same)
  refine ⟨S,?_,good⟩
  have split := card_filter_add_card_filter_not (s := S) light
  rw [sum_ite (p := light) (fun _ => (1 : ℕ)) (fun _ => 2)]
  rw [sum_const_nat (m := 1) (fun _ _ => rfl), sum_const_nat (m := 2) (fun _ _ => rfl)]
  change 10 ≤ (S.filter light).card * 1 + (S.filter (fun p => ¬ light p)).card * 2
  omega

end WildFour.Factorization
