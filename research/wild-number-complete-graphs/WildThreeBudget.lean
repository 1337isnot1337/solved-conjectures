import WildThreeSeed

/-!
# Table of closed-side counts for the 19-colour assertion

The counts are on (6!)³ labelled fillings. They use the finite sum
and sublist coefficients directly, with kernel reduction.
-/
namespace WildFour.Factorization.ThreeProfile

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem regular_price {u v : ℕ} (h : u+v ≤ 1) :
    (regA u v).price + u*15759360 = (1+v)*15759360 ∧
    (regB u v).price + u*15759360 = (1+v)*15759360 ∧
    (regD u v).price + u*15759360 = (1+v)*15759360 := by
  have choices : (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by omega
  rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

end WildFour.Factorization.ThreeProfile

/-!
## The residual profile of a regular matching

Deleting the seed from a matching of home A leaves two or three AA
pairs, five or six BD pairs, and possibly the unmatched point in A.
The other homes follow by cyclic permutation.
-/
namespace WildFour.Factorization
open Finset ThreeProfile

variable {V C : Type*} [DecidableEq V]
variable {F : Factorization V C} {z a b d : V} {A B D : Finset V} {c : C}

theorem ProfileMatches.back {L : ThreeProfile} (h : F.ProfileMatches z B D A c L) :
    F.ProfileMatches z A B D c ⟨L.dd,L.aa,L.bb,L.ad,L.bd,L.ab,L.d,L.a,L.b⟩ :=
  ⟨h.dd, h.aa, h.bb, (F.between_symm _ _ _).trans h.ad,
    (F.between_symm _ _ _).trans h.bd, h.ab, h.d, h.a, h.b⟩

private theorem ends_none {X Y : Finset V} {x : V} (hxy : Disjoint X Y)
    (mate : ∀ y ∈ X, F.mate c y ∈ Y) :
    (F.ends (X.erase x) c).card = 0 := by
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro y hy
  obtain ⟨hx, hm⟩ := mem_filter.mp hy
  exact disjoint_left.mp hxy (mem_of_mem_erase hm) (mate y (mem_of_mem_erase hx))

private theorem cross_none {X Y Z : Finset V} {x y : V} (hxz : Disjoint X Z)
    (mate : ∀ w ∈ Y, F.mate c w ∈ Z) :
    (F.between (X.erase x) (Y.erase y) c).card = 0 := by
  rw [F.between_symm]
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro w hw
  obtain ⟨hy, hm⟩ := mem_filter.mp hw
  exact disjoint_left.mp hxz (mem_of_mem_erase hm) (mate w (mem_of_mem_erase hy))

variable [DecidableEq C]

def threeHit (F : Factorization V C) (x y : V) (c : C) : ℕ :=
  if F.colour x y = c then 1 else 0

def rootWeight (F : Factorization V C) (z a b d : V) (c : C) : ℕ :=
  F.threeHit z a c + F.threeHit z b c + F.threeHit z d c

def edgeWeight (F : Factorization V C) (a b d : V) (c : C) : ℕ :=
  F.threeHit a b c + F.threeHit a d c + F.threeHit b d c

private theorem home_profile (t : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (home : F.RegularHome z A B D c) (ma : F.mate c z ∈ A) (cle : F.CleanThree z a b d) :
    let u := F.rootWeight z a b d c
    let v := F.edgeWeight a b d c
    u + v ≤ 1 ∧
    F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) c (regA u v) := by
  have nz {x : V} {X : Finset V} (hx : x ∈ X) (hz : z ∉ X) : z ≠ x :=
    fun e => hz (e.symm ▸ hx)
  have ma0 : F.mate c z ∉ B := disjoint_left.mp t.ab ma
  have ma1 : F.mate c z ∉ D := disjoint_left.mp t.ad ma
  have zb : F.colour z b ≠ c :=
    fun h => ma0 (((F.edge c _ _ (nz hb t.rootB)).mp h).symm ▸ hb)
  have zd : F.colour z d ≠ c :=
    fun h => ma1 (((F.edge c _ _ (nz hd t.rootD)).mp h).symm ▸ hd)
  have ab : F.colour a b ≠ c := by
    rw [ne_eq, F.symm, F.edge c b a (fun e => disjoint_left.mp t.ab ha (e ▸ hb))]
    exact fun h => disjoint_left.mp t.ad ha (h ▸ home.2.1 b hb)
  have ad : F.colour a d ≠ c := by
    rw [ne_eq, F.symm, F.edge c d a (fun e => disjoint_left.mp t.ad ha (e ▸ hd))]
    exact fun h => disjoint_left.mp t.ab ha (h ▸ home.2.2 d hd)
  have internal : F.ends A c = A.erase (F.mate c z) := by
    ext x
    rw [ends, mem_filter, mem_erase]
    refine ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
    · intro eq
      exact t.rootA (by simpa only [eq, F.invol] using h.2)
    · refine (mem_insert.mp (home.1 x (mem_insert_of_mem h.2))).resolve_left ?_
      intro eq
      exact h.1 (F.mate_inj c (eq.trans (F.invol c z).symm))
  have aa := F.ends_erase ha c
  rw [internal, card_erase_of_mem ma, t.sizeA] at aa
  have cross : F.between B D c = B :=
    filter_eq_self.mpr (fun x hx => home.2.1 x hx)
  have bd := F.between_erase hb hd c
  rw [cross, t.sizeB, ite_eq_left (home.2.1 _ hb), ite_eq_left (home.2.2 _ hd)] at bd
  have hv : F.colour b d = c ↔ F.mate c b = d :=
    F.edge _ _ _ (fun e => disjoint_left.mp t.bd hb (e.symm ▸ hd))
  have hu : F.colour z a = c ↔ F.mate c z = a := F.edge _ _ _ (nz ha t.rootA)
  have he : F.mate c a ∈ A ↔ F.mate c z ≠ a := by
    have heq : a ∈ F.ends A c ↔ F.mate c a ∈ A := by
      rw [ends, mem_filter, and_iff_right ha]
    rw [← heq, internal, mem_erase, and_iff_left ha, ne_comm]
  simp only [rootWeight, edgeWeight, threeHit, ite_eq_right zb, ite_eq_right zd, ite_eq_right ab, ite_eq_right ad,
    add_zero, zero_add, hu, hv]
  constructor
  · split <;> split <;> try omega
    next x y => exact False.elim (cle.1 ((hu.mpr x).trans (hv.mpr y).symm))
  refine ⟨?_, ends_none t.bd home.2.1, ends_none t.bd.symm home.2.2,
    cross_none t.ad home.2.1, cross_none t.ab home.2.2, ?_, ?_, ?_, ?_⟩
  · simp only [regA]
    by_cases eq : F.mate c z = a <;> simp [he, eq] at aa ⊢ <;> omega
  · simp only [regA]
    omega
  · simp only [regA, mem_erase, ma, and_true]
    by_cases eq : F.mate c z = a <;> simp [eq]
  · simp [regA, ma0]
  · simp [regA, ma1]

omit [DecidableEq V] [DecidableEq C] in
private theorem clean_cycle (h : F.CleanThree z a b d) : F.CleanThree z b d a := by
  unfold CleanThree
  rw [F.symm d a, F.symm b a]
  exact ⟨h.2.1, h.2.2, h.1⟩

omit [DecidableEq V] in
private theorem root_cycle : F.rootWeight z b d a c = F.rootWeight z a b d c := by
  unfold rootWeight
  omega

omit [DecidableEq V] in
private theorem edge_cycle : F.edgeWeight b d a c = F.edgeWeight a b d c := by
  unfold edgeWeight threeHit
  rw [F.symm d a, F.symm b a]
  omega

theorem regular_profile (t : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (cle : F.CleanThree z a b d) (reg : F.RegularThree z A B D c) :
    ∃ L : ThreeProfile, F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) c L ∧
      L.price + F.rootWeight z a b d c * 15759360 = (1 + F.edgeWeight a b d c) * 15759360 := by
  rcases t.cases (F.mate c z) with h | h | h | h
  · exact False.elim (F.ne c z h)
  · obtain ⟨lim, pro⟩ := home_profile t ha hb hd (reg.1 h) h cle
    exact ⟨_, pro, (regular_price lim).1⟩
  · obtain ⟨lim, pro⟩ := home_profile t.rotate hb hd ha (reg.2.1 h) h (clean_cycle cle)
    rw [← root_cycle, ← edge_cycle]
    exact ⟨_, pro.back, (regular_price lim).2.1⟩
  · obtain ⟨lim, pro⟩ := home_profile t.rotate.rotate hd ha hb (reg.2.2 h) h
      (clean_cycle (clean_cycle cle))
    rw [← root_cycle, ← edge_cycle, ← root_cycle, ← edge_cycle]
    exact ⟨_, pro.back.back, (regular_price lim).2.2⟩

end WildFour.Factorization

/-!
## Total closed-side count for one clean seed

The three edges from the root and the three edges of the seed each
contribute three incidences over all colours. For two exceptions at most one
root incidence and no seed edges belong to the exceptional colours.
-/

namespace WildFour.Factorization
open Finset ThreeProfile

variable {V C : Type*} [DecidableEq V] [Fintype C]
variable {F : Factorization V C} {z a b d : V} {A B D : Finset V} {e f : C}

theorem ThreeTeams.num_colours (t : ThreeTeams z A B D) (F : Factorization V C) :
    Fintype.card C = 21 := by
  have eq : (univ : Finset C).card = (A ∪ B ∪ D).card := by
    refine card_bij (fun c _ => F.mate c z) (fun c _ => (t.cover _).mp (F.ne c z)) ?_ ?_
    · intro c _ c' _ h
      rw [← F.mate_colour c z, ← F.mate_colour c' z, h]
    · intro x hx
      exact ⟨F.colour z x, mem_univ _, (F.edge _ _ _ ((t.cover x).mpr hx).symm).mp rfl⟩
  rw [card_univ, card_union_of_disjoint (disjoint_union_left.mpr ⟨t.ad, t.bd⟩),
    card_union_of_disjoint t.ab, t.sizeA, t.sizeB, t.sizeD] at eq
  exact eq

variable [DecidableEq C]

attribute [local irreducible] ThreeProfile.price

private theorem sum_price (t : ThreeTeams z A B D)
    {n : ℕ} (extra rebate : C → ℕ)
    (total : (∑ c, extra c) + 512*n ≤ 42301440 + ∑ c, rebate c)
    (pointwise : ∀ c, ∃ L : ThreeProfile,
      F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) c L ∧
      L.price + F.rootWeight z a b d c * 15759360 + rebate c =
        (1 + F.edgeWeight a b d c)*15759360 + extra c) :
    F.ThreePaid z (A.erase a) (B.erase b) (D.erase d) n := by
  choose L valid eq using pointwise
  refine ⟨L, ?_, valid⟩
  have s := sum_congr (rfl : (univ : Finset C) = univ) (fun c _ => eq c)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul] at s
  have hx (x y : V) : ∑ c, F.threeHit x y c = 1 := by simp [threeHit]
  simp only [rootWeight, edgeWeight, sum_add_distrib, hx, sum_const, card_univ,
    t.num_colours F, nsmul_eq_mul, mul_one] at s
  omega

theorem all_regular_budget (t : ThreeTeams z A B D)
    (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (cle : F.CleanThree z a b d) (reg : ∀ c, F.RegularThree z A B D c) :
    F.ThreePaid z (A.erase a) (B.erase b) (D.erase d) 9504 := by
  classical
  refine sum_price t (fun _ => 0) (fun _ => 0) (by simp) ?_
  intro c
  simp only [add_zero]
  exact regular_profile t ha hb hd cle (reg c)

theorem TwoHomes.budget (h : F.TwoHomes z A B D e f)
    (fb : b ≠ F.mate f z)
    (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (cle : F.CleanThree z a b d)
    (abe : F.colour a b ≠ e) (ade : F.colour a d ≠ e) (bde : F.colour b d ≠ e)
    (abf : F.colour a b ≠ f) (adf : F.colour a d ≠ f) (bdf : F.colour b d ≠ f)
    {L M : ThreeProfile} {n : ℕ}
    (pe : F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) e L)
    (pf : F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) f M)
    (lim : L.price + M.price + 512*n ≤
      42301440 + ((if a = F.mate e z then 0 else 15759360) + 15759360)) :
    F.ThreePaid z (A.erase a) (B.erase b) (D.erase d) n := by
  let extra (c : C) := (if c = e then L.price else 0) + (if c = f then M.price else 0)
  let rebate (c : C) := (if c = e then (if a = F.mate e z then 0 else 15759360) else 0) +
    (if c = f then 15759360 else 0)
  have ef : e ≠ f := fun eq => disjoint_left.mp h.teams.ab h.ea (eq.symm ▸ h.fb)
  refine sum_price h.teams extra rebate ?_ ?_
  · simpa [extra, rebate, sum_add_distrib] using lim
  intro c
  have za (g : C) : F.colour z a = g ↔ a = F.mate g z := by
    rw [F.edge g z a (fun eq => h.teams.rootA (eq.symm ▸ ha)), eq_comm]
  have zb (g : C) (hg : F.mate g z ≠ b) : F.colour z b ≠ g :=
    fun eq => hg ((F.edge g z b (fun eq => h.teams.rootB (eq.symm ▸ hb))).mp eq)
  have zd (g : C) (hg : F.mate g z ∉ D) : F.colour z d ≠ g :=
    fun eq => hg (((F.edge g z d (fun eq => h.teams.rootD (eq.symm ▸ hd))).mp eq).symm ▸ hd)
  by_cases ce : c = e
  · subst c
    have eb : F.mate e z ≠ b := fun eq => disjoint_left.mp h.teams.ab h.ea (eq.symm ▸ hb)
    refine ⟨_, pe, ?_⟩
    simp only [rootWeight, edgeWeight, threeHit, za e, zb e eb,
      zd e (disjoint_left.mp h.teams.ad h.ea),
      abe, ade, bde, extra, rebate, ef, ite_true, ite_false]
    split <;> omega
  by_cases cf : c = f
  · subst c
    refine ⟨_, pf, ?_⟩
    have na : a ≠ F.mate f z := fun eq => disjoint_left.mp h.teams.ab (eq ▸ ha) h.fb
    simp [rootWeight, edgeWeight, threeHit, za f, na, zb f fb.symm, zd f (disjoint_left.mp h.teams.bd h.fb),
      abf, adf, bdf, extra, rebate, ef.symm, add_comm]
  simpa [extra, rebate, ce, cf] using regular_profile h.teams ha hb hd cle (h.reg c ce cf)

end WildFour.Factorization

/-!
## Individual guarantees for seeds in the two-exception case

A seed through one exceptional unmatched point contributes 9,504
or more surviving partitions. When m=2 its guaranteed contribution
is 12,000 times the weight in the two-choice argument. For m=1,
a seed through neither exceptional unmatched point in the grid
contributes at least twice 9,504.
-/

namespace WildFour.Factorization
open Finset ThreeProfile
open scoped Classical

variable {V C : Type*} [DecidableEq V] [Fintype C]
variable {F : Factorization V C} {z a b d : V} {A B D : Finset V} {e f : C}

def pickRate (F : Factorization V C) (B : Finset V) (e : C) (m : ℕ) (b : V) : ℕ :=
  if m = 2 then 12000 * (if F.mate e b ∈ B then 1 else 2) else 9504

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem rate_bound {m k : ℕ} (lm : m ≤ 2) (lk : k ≤ 1) (km : k = 0 → m = 2) :
    (excE m k).price + (excF m k).price +
      512 * (if m = 2 then 12000 * (if k = 1 then 1 else 2) else 9504) ≤
      42301440 + (0 + 15759360) := by
  have choices : (m = 0 ∧ k = 1) ∨ (m = 1 ∧ k = 1) ∨
      (m = 2 ∧ k = 1) ∨ (m = 2 ∧ k = 0) := by omega
  rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

theorem SpecialThree.paid {m : ℕ} (s : F.SpecialThree z A B D e f m a b d)
    (h : F.TwoHomes z A B D e f) (hm : (F.ends A e).card = 2*m) (lm : m ≤ 2) :
    F.ThreePaid z (A.erase a) (B.erase b) (D.erase d) (F.pickRate B e m b) := by
  obtain ⟨k, lk, km, pe, pf⟩ := s.profiles h hm lm
  obtain ⟨ab, ad, bd, ab', ad', bd'⟩ := s.edge_colours h
  have bb := (h.sizes hm).2.1
  rw [F.ends_erase s.hb, pe.bb] at bb
  change 2*(3-m-k) + _ = _ at bb
  have ke : F.mate e b ∈ B ↔ k = 1 := by
    split at bb
    next eb => exact iff_of_true eb (by omega)
    next eb => exact iff_of_false eb (by omega)
  refine h.budget s.fb s.ha s.hb s.hd s.clean ab ad bd ab' ad' bd' pe pf ?_
  rw [ite_eq_left s.ea]
  simp only [pickRate, ke]
  exact rate_bound lm lk km

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem ordinary_bound :
    price ⟨1,1,0,0,2,3,1,0,0⟩ + price ⟨1,1,0,0,3,2,0,1,0⟩ + 512*(9504*2) ≤
    42301440 + (15759360 + 15759360) := by decide +kernel

theorem TwoHomes.ordinary_paid (h : F.TwoHomes z A B D e f) (hm : (F.ends A e).card = 2)
    (hd : d ∈ D) (ed : F.mate e d ∈ A)
    (ha : a ∈ (F.between A D e).erase (F.mate e d))
    (hb : b ∈ (F.between B D f).erase (F.mate f d)) (cle : F.CleanThree z a b d) :
    F.ThreePaid z (A.erase a) (B.erase b) (D.erase d) (9504*2) := by
  obtain ⟨ha, hb, ea, fb, ab, ad, bd, ab', ad', bd', pe, pf⟩ := h.ordinary hm hd ed ha hb
  refine h.budget fb ha hb hd cle ab ad bd ab' ad' bd' pe pf ?_
  rw [ite_eq_right ea]
  exact ordinary_bound

end WildFour.Factorization
