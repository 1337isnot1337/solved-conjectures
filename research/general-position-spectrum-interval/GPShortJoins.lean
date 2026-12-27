import GPJoins

/-!
# Collinear triples in joins with short directed distances

Suppose that every triple in the independent part of a join is collinear.
If every finite directed distance within that part is at most four, each
such triple has exactly one comparable pair of outgoing profiles. This
bounds the independent part by four vertices. The last step of `small_case`
counts triples using the two remaining vertices to rule out an edge between them.
-/

namespace GPInterval.Two
open Finset

section

variable {V : Type*}

/-- A finite shortest directed distance, measured in arcs. -/
def Geo (D : Arcs V) (u v : V) (n : ℕ) : Prop :=
  Walk D n u v ∧ ∀ k < n, ¬ Walk D k u v

/-- Inclusion of outgoing profiles. For vertices of X all out-neighbours lie outside X. -/
def Incl (D : Arcs V) (u v : V) : Prop := ∀ y, D u y → D v y

/-- Profile comparability allows equal profiles. -/
def Comp (D : Arcs V) (u v : V) : Prop := Incl D u v ∨ Incl D v u

/-- Some ordering of the three vertices is collinear on a directed geodesic. -/
def Col (D : Arcs V) (a b c : V) : Prop :=
  Between D a b c ∨ Between D a c b ∨ Between D b a c ∨
    Between D b c a ∨ Between D c a b ∨ Between D c b a

/-- Every triple of distinct vertices of X is collinear. -/
def Triples (D : Arcs V) (X : Finset V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c → Col D a b c

/-- Only reachable ordered pairs impose a distance bound. -/
def Short (D : Arcs V) (X : Finset V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ n, Geo D a b n → n ≤ 4

/-- A reachable pair of maximum finite distance in X with distance at least five. -/
structure Long (D : Arcs V) (X : Finset V) (u v : V) (d : ℕ) : Prop where
  left : u ∈ X
  right : v ∈ X
  big : 5 ≤ d
  geo : Geo D u v d
  max : ∀ a ∈ X, ∀ b ∈ X, ∀ n, Geo D a b n → n ≤ d

/-- Ranks record finite distances from u. Every vertex of X occurs on a shortest
path from u to v, and the two reverse distances are two for distinct endpoints. -/
structure Layers (D : Arcs V) (X : Finset V) (u v : V) (d : ℕ) (l : V → ℕ) : Prop where
  rank : ∀ y n, Geo D u y n → l y = n
  bound : ∀ x ∈ X, l x ≤ d
  first : ∀ x ∈ X, Geo D u x (l x)
  last : ∀ x ∈ X, Geo D x v (d - l x)
  back : ∀ x ∈ X, x ≠ u → Geo D x u 2
  forth : ∀ x ∈ X, x ≠ v → Geo D v x 2

end

/-! ## Directed walks and shortest subwalks -/

section

variable {V : Type*} {D : Arcs V} {a b c : V} {m n : ℕ}

/-- Concatenation adds the lengths of directed walks. -/
theorem append (h : Walk D m a b) (g : Walk D n b c) : Walk D (m+n) a c := by
  induction m generalizing a with
  | zero =>
    rw [Walk] at h
    rwa [zero_add, h]
  | succ m ih =>
    rw [Walk] at h
    obtain ⟨z, haz, hzb⟩ := h
    rw [Nat.succ_add, Walk]
    exact ⟨z, haz, ih hzb⟩

/-- Peel the last arc from a walk of positive length. -/
theorem last_arc (h : Walk D (n+1) a b) : ∃ y, Walk D n a y ∧ D y b := by
  induction n generalizing a with
  | zero =>
    have hab : D a b := by simpa [Walk] using h
    exact ⟨a, rfl, hab⟩
  | succ n ih =>
    rw [Walk] at h
    obtain ⟨z, haz, hzb⟩ := h
    obtain ⟨y, hzy, hyb⟩ := ih hzb
    refine ⟨y, ?_, hyb⟩
    rw [Walk]
    exact ⟨z, haz, hzy⟩

/-- All shortest walks with the same ordered endpoints have equal length. -/
theorem geo_unique (h : Geo D a b m) (g : Geo D a b n) : m = n :=
  Nat.le_antisymm (le_of_not_gt fun hlt => h.2 n hlt g.1)
    (le_of_not_gt fun hlt => g.2 m hlt h.1)

/-- Replacing either piece by a shorter walk would shorten the whole walk. -/
theorem geo_split (h : Geo D a c (m+n)) (p : Walk D m a b) (q : Walk D n b c) :
    Geo D a b m ∧ Geo D b c n := by
  refine ⟨⟨p, ?_⟩, q, ?_⟩
  · intro k hk h'
    exact h.2 (k+n) (by omega) (append h' q)
  · intro k hk h'
    exact h.2 (m+k) (by omega) (append p h')

/-- A collinearity witness splits a finite distance as a sum of two distances. -/
theorem geo_between (h : Between D a b c) :
    ∃ m n, Geo D a b m ∧ Geo D b c n ∧ Geo D a c (m+n) := by
  obtain ⟨m, n, p, q, hmin⟩ := h
  have g : Geo D a c (m+n) := ⟨append p q, hmin⟩
  obtain ⟨gp, gq⟩ := geo_split g p q
  exact ⟨m, n, gp, gq, g⟩

/-- Deleting the first arc of a shortest walk gives a shortest suffix. -/
theorem geo_front (h : Geo D a b (n+1)) : ∃ y, D a y ∧ Geo D y b n := by
  have hw := h.1
  rw [Walk] at hw
  obtain ⟨y, hay, hyb⟩ := hw
  have p : Walk D 1 a y := by simpa [Walk] using hay
  rw [Nat.add_comm] at h
  exact ⟨y, hay, (geo_split h p hyb).2⟩

/-- Deleting the last arc of a shortest walk gives a shortest prefix. -/
theorem geo_back (h : Geo D a b (n+1)) : ∃ y, Geo D a y n ∧ D y b := by
  obtain ⟨y, hay, hyb⟩ := last_arc h.1
  have q : Walk D 1 y b := by simpa [Walk] using hyb
  exact ⟨y, (geo_split h hay q).1, hyb⟩

/-- A shortest walk between distinct vertices has positive length. -/
theorem geo_pos (h : Geo D a b n) (ne : a ≠ b) : 0 < n := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  exact ne h.1

/-- The shortest walk from a vertex to itself is empty. -/
theorem geo_zero (D : Arcs V) (a : V) : Geo D a a 0 :=
  ⟨rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩

end

/-!
## Two-step paths and shortcuts in an independent part

The vertices of the part have the same undirected neighbors. A failure
of profile inclusion supplies a two-step path. An inclusion lets us
change the first or last vertex of a positive-length walk.
-/

section

variable {V : Type*} {U D : Arcs V} {X : Finset V} {a b c : V} {n : ℕ}

/-- A walk between distinct vertices of the independent part uses at
least two arcs. -/
theorem walk_two (j : Join U X) (o : Orients U D) (ha : a ∈ X) (hb : b ∈ X)
    (ne : a ≠ b) (h : Walk D n a b) : 2 ≤ n := by
  cases n with
  | zero => exact (ne h).elim
  | succ n =>
    obtain ⟨v, hv, tail⟩ := h
    have hout := (j.adj a ha v).mp ((o a v).1 hv)
    cases n with
    | zero => exact (hout ((show v = b from tail).symm ▸ hb)).elim
    | succ n => omega

/-- A label in the first profile and absent from the second gives
exactly the middle vertex of a length-two geodesic. -/
theorem geo_two_iff (j : Join U X) (o : Orients U D) (ha : a ∈ X) (hb : b ∈ X) :
    Geo D a b 2 ↔ ¬ Incl D a b := by
  constructor
  · rintro ⟨⟨v, hav, w, hvw, hw⟩, _⟩ le
    have e : w = b := hw
    subst w
    exact (o v b).2.1 hvw (le v hav)
  · intro h
    obtain ⟨v, hv⟩ := not_forall.mp h
    obtain ⟨hav, hnb⟩ := not_imp.mp hv
    have hout := (j.adj a ha v).mp ((o a v).1 hav)
    have hvb := ((o b v).2.2 ((j.adj b hb v).mpr hout)).resolve_left hnb
    have ne : a ≠ b := fun e => hnb (e ▸ hav)
    exact ⟨⟨v, hav, b, hvb, rfl⟩, fun _ hlt walk => hlt.not_ge (walk_two j o ha hb ne walk)⟩

/-- If the starting profile contains the middle profile, bypass the
first segment by using the first arc of the second segment. -/
theorem no_start (j : Join U X) (o : Orients U D) (ha : a ∈ X) (hb : b ∈ X)
    (ab : a ≠ b) (bc : b ≠ c) (le : Incl D b a) : ¬ Between D a b c := by
  rintro ⟨m, n, left, right, shortest⟩
  have hm := walk_two j o ha hb ab left
  cases n with
  | zero => exact bc right
  | succ n =>
    obtain ⟨v, hv, tail⟩ := right
    exact shortest (n+1) (by omega) ⟨v, le v hv, tail⟩

private theorem replace_last (h : Walk D n a b) (pos : 0 < n)
    (redirect : ∀ v, D v b → D v c) : Walk D n a c := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    obtain ⟨v, hv, tail⟩ := h
    rcases n.eq_zero_or_pos with rfl | hn
    · have e : v = b := tail
      exact ⟨c, redirect a (e ▸ hv), rfl⟩
    exact ⟨v, hv, ih tail hn⟩

/-- Profile inclusion reverses inclusion of incoming neighborhoods.
Redirect the last arc into the middle vertex to reach the end directly. -/
theorem no_end (j : Join U X) (o : Orients U D) (hb : b ∈ X) (hc : c ∈ X)
    (ab : a ≠ b) (bc : b ≠ c) (le : Incl D c b) : ¬ Between D a b c := by
  rintro ⟨m, n, left, right, shortest⟩
  have hn := walk_two j o hb hc bc right
  apply shortest m (by omega)
  have hm : 0 < m := by
    cases m with
    | zero => exact (ab left).elim
    | succ m => omega
  refine replace_last left hm ?_
  intro v hv
  have hout := (j.adj b hb v).mp ((j.sym v b).mp ((o v b).1 hv))
  exact ((o c v).2.2 ((j.adj c hc v).mpr hout)).resolve_left
    (fun h => (o v b).2.1 hv (le v h))

end

/-! Triple collinearity and a maximum among finite directed distances. -/

section

variable {V : Type*}

/-- Without collinearity, the triple itself would witness a score of at least three. -/
theorem score_triples [Fintype V] (D : Arcs V) (X : Finset V) (sc : score D ≤ 2) :
    Triples D X := by
  classical
  intro a _ b _ c _ hab hac hbc
  by_contra bad
  have gen : General D {a, b, c} := by
    intro x hx y hy z hz hxy hyz hxz bet
    simp only [mem_insert, mem_singleton] at hx hy hz
    unfold Col at bad
    grind
  have small := (score_bound D _ gen).trans sc
  exact small.not_gt (two_lt_card.mpr ⟨a, by simp, b, by simp, c, by simp, hab, hac, hbc⟩)

/-- A geodesic longer than four guarantees the maximum is attained by a
reachable pair, even when unreachable pairs are assigned zero. -/
theorem longest (D : Arcs V) (X : Finset V) (large : ¬ Short D X) :
    ∃ u v d, Long D X u v d := by
  classical
  let dist (p : V × V) :=
    if h : ∃ n, Walk D n p.1 p.2 then Nat.find h else 0
  have value (a b : V) (n : ℕ) (geo : Geo D a b n) : dist (a, b) = n := by
    have reach : ∃ k, Walk D k a b := ⟨n, geo.1⟩
    simp only [dist, dite_eq_left reach]
    exact (Nat.find_eq_iff reach).mpr geo
  simp only [Short, not_forall, not_le] at large
  obtain ⟨a, ha, b, hb, n, geo, big⟩ := large
  have mem : (a, b) ∈ X ×ˢ X := mem_product.mpr ⟨ha, hb⟩
  obtain ⟨⟨u, v⟩, hv, best⟩ := exists_max_image (X ×ˢ X) dist ⟨_, mem⟩
  have hi : 5 ≤ dist (u, v) := (show 5 ≤ n from big).trans
    ((value a b n geo).symm.le.trans (best _ mem))
  refine ⟨u, v, dist (u, v), (mem_product.mp hv).1, (mem_product.mp hv).2, hi, ?_, ?_⟩
  · by_cases h : ∃ k, Walk D k u v
    · simp only [dist, dite_eq_left h]
      exact ⟨Nat.find_spec h, fun _ hk => Nat.find_min h hk⟩
    · simp [dist, h] at hi
  · intro x hx y hy k g
    exact (value x y k g).symm.le.trans (best (x, y) (mem_product.mpr ⟨hx, hy⟩))

end

/-! If all finite distances within an independent part are at most four,
a collinear triple in it has exactly one comparable pair of profiles.
The two endpoint profiles may be equal. -/

section

variable {V : Type*} {U D : Arcs V} {X : Finset V} {a b c : V}

/-- In a short collinear triple, the middle profile is incomparable with both
endpoint profiles. The endpoints have comparable profiles and distance four. -/
theorem short_middle (j : Join U X) (o : Orients U D) (sh : Short D X)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : Between D a b c) :
    Geo D a c 4 ∧ Incl D a c ∧ ¬ Comp D a b ∧ ¬ Comp D b c := by
  obtain ⟨m, n, left, right, whole⟩ := geo_between h
  have first := walk_two j o ha hb ab left.1
  have last := walk_two j o hb hc bc right.1
  have bound := sh a ha c hc _ whole
  have span := walk_two j o ha hc ac whole.1
  obtain rfl : m = 2 := by omega
  obtain rfl : n = 2 := by omega
  have incl : Incl D a c := by
    by_contra no
    exact whole.2 2 (by decide) ((geo_two_iff j o ha hc).mpr no).1
  exact ⟨whole, incl,
    fun h' => h'.elim ((geo_two_iff j o ha hb).mp left) (fun le => no_start j o ha hb ab bc le h),
    fun h' => h'.elim ((geo_two_iff j o hb hc).mp right) (fun le => no_end j o hb hc ab bc le h)⟩

private def ExactlyOne (P Q R : Prop) : Prop :=
  (P ∧ ¬ Q ∧ ¬ R) ∨ (¬ P ∧ Q ∧ ¬ R) ∨ (¬ P ∧ ¬ Q ∧ R)

/-- If every triple contains exactly one comparable pair, the comparable
pairs form a matching and removing the endpoints of one edge leaves a clique. -/
private theorem four (h : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c →
    ExactlyOne (Comp D a b) (Comp D a c) (Comp D b c)) : X.card ≤ 4 := by
  classical
  by_contra! big
  have edge : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Comp D x y := by
    obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.mp (show 2 < X.card by omega)
    rcases h a ha b hb c hc ab ac bc with h | h | h
    · exact ⟨a, ha, b, hb, ab, h.1⟩
    · exact ⟨a, ha, c, hc, ac, h.2.1⟩
    · exact ⟨b, hb, c, hc, bc, h.2.2⟩
  obtain ⟨x, hx, y, hy, xy, cmp⟩ := edge
  let T := (X.erase x).erase y
  have hT : 2 < T.card := by
    rw [show T = (X.erase x).erase y by rfl,
      card_erase_of_mem (mem_erase.mpr ⟨xy.symm, hy⟩), card_erase_of_mem hx]
    omega
  have rest (v) (hv : v ∈ T) : v ∈ X ∧ x ≠ v ∧ ¬ Comp D x v := by
    obtain ⟨vy, hv⟩ := mem_erase.mp hv
    obtain ⟨vx, hv⟩ := mem_erase.mp hv
    refine ⟨hv, vx.symm, ?_⟩
    rcases h x hx y hy v hv xy vx.symm vy.symm with h | h | h
    · exact h.2.1
    · exact (h.1 cmp).elim
    · exact (h.1 cmp).elim
  have clique (v w) (hv : v ∈ T) (hw : w ∈ T) (vw : v ≠ w) : Comp D v w := by
    obtain ⟨hv, xv, vx⟩ := rest v hv
    obtain ⟨hw, xw, wx⟩ := rest w hw
    rcases h x hx v hv w hw xv xw vw with h | h | h
    · exact (vx h.1).elim
    · exact (wx h.2.1).elim
    · exact h.2.2
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.mp hT
  rcases h a (rest _ ha).1 b (rest _ hb).1 c (rest _ hc).1 ab ac bc with h | h | h
  · exact h.2.1 (clique a c ha hc ac)
  · exact h.1 (clique a b ha hb ab)
  · exact h.1 (clique a b ha hb ab)

private theorem comp_rev (h : Comp D a b) : Comp D b a := h.symm

/-- If all finite distances within X are at most four and every triple is
collinear, then X has at most four vertices. -/
theorem short_four (j : Join U X) (o : Orients U D) (sh : Short D X) (tr : Triples D X) :
    X.card ≤ 4 := by
  refine four (D := D) ?_
  intro a ha b hb c hc ab ac bc
  rcases tr a ha b hb c hc ab ac bc with h | h | h | h | h | h
  · obtain ⟨_, p, q, r⟩ := short_middle j o sh ha hb hc ab ac bc h
    exact Or.inr (Or.inl ⟨q, Or.inl p, r⟩)
  · obtain ⟨_, p, q, r⟩ := short_middle j o sh ha hc hb ac ab bc.symm h
    exact Or.inl ⟨Or.inl p, q, fun t => r (comp_rev t)⟩
  · obtain ⟨_, p, q, r⟩ := short_middle j o sh hb ha hc ab.symm bc ac h
    exact Or.inr (Or.inr ⟨fun t => q (comp_rev t), r, Or.inl p⟩)
  · obtain ⟨_, p, q, r⟩ := short_middle j o sh hb hc ha bc ab.symm ac.symm h
    exact Or.inl ⟨Or.inr p, fun t => r (comp_rev t), q⟩
  · obtain ⟨_, p, q, r⟩ := short_middle j o sh hc ha hb ac.symm bc.symm ab h
    exact Or.inr (Or.inr ⟨r, fun t => q (comp_rev t), Or.inr p⟩)
  · obtain ⟨_, p, q, r⟩ := short_middle j o sh hc hb ha bc.symm ac.symm ab.symm h
    exact Or.inr (Or.inl ⟨fun t => r (comp_rev t), Or.inr p, fun t => q (comp_rev t)⟩)

end

/-! A short collinear triple needs two distinct outside vertices. If those
two vertices are adjacent, exactly one member of each triple sends an arc
to the tail of the oriented edge. Four triples on four vertices rule this out. -/

section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {U D : Arcs V} {X : Finset V} {a b c : V}

private theorem difference (j : Join U X) (o : Orients U D)
    (ha : a ∈ X) (inc : ¬ Comp D a b) :
    ∃ y ∈ univ \ X, D a y ∧ ¬ D b y := by
  by_contra! h
  exact inc (.inl fun y ay =>
    h y (mem_sdiff.mpr ⟨mem_univ _, (j.adj a ha y).mp ((o a y).1 ay)⟩) ay)

private noncomputable def sends (D : Arcs V) (a y : V) : ℕ := by
  classical
  exact if D a y then 1 else 0

/-- The ordered triple admits a geodesic a → u → b → v → c.
An arc u → v would give a shortcut, so the tail of any outside arc is v. -/
private theorem ordered (j : Join U X) (o : Orients U D) (sh : Short D X)
    (small : (univ \ X).card ≤ 2)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : Between D a b c) :
    (univ \ X).card = 2 ∧ ∀ y ∉ X, ∀ z ∉ X, D y z →
      sends D a y + sends D b y + sends D c y = 1 := by
  obtain ⟨g, _, left, right⟩ := short_middle j o sh ha hb hc ab ac bc h
  obtain ⟨u, hu, au, nbu⟩ := difference j o ha left
  obtain ⟨v, hv, bv, ncv⟩ := difference j o hb right
  have uv : u ≠ v := fun e => nbu (e.symm ▸ bv)
  have cover : {u, v} = univ \ X := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hu (singleton_subset_iff.mpr hv)
    · rwa [card_pair uv]
  refine ⟨by rw [← cover, card_pair uv], ?_⟩
  intro y hy z hz yz
  have outside (w) (hw : w ∉ X) : w = u ∨ w = v := by
    have hw' : w ∈ univ \ X := mem_sdiff.mpr ⟨mem_univ _, hw⟩
    simpa only [← cover, mem_insert, mem_singleton] using hw'
  have vc := ((o c v).2.2 ((j.adj c hc v).mpr (mem_sdiff.mp hv).2)).resolve_left ncv
  rcases outside y hy with yu | yv
  · subst y
    rcases outside z hz with zu | zv
    · subst z
      exact ((o u u).2.1 yz yz).elim
    · subst z
      exact (g.2 3 (by decide) ⟨u, au, v, yz, c, vc, rfl⟩).elim
  · subst y
    have nav : ¬ D a v := fun av => g.2 2 (by decide) ⟨v, av, c, vc, rfl⟩
    simp [sends, nav, bv, ncv]

private theorem unordered (j : Join U X) (o : Orients U D) (sh : Short D X)
    (tr : Triples D X) (small : (univ \ X).card ≤ 2)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (univ \ X).card = 2 ∧ ∀ y ∉ X, ∀ z ∉ X, D y z →
      sends D a y + sends D b y + sends D c y = 1 := by
  rcases tr a ha b hb c hc ab ac bc with h | h | h | h | h | h
  · exact ordered j o sh small ha hb hc ab ac bc h
  · simpa only [add_assoc, add_left_comm, add_comm] using
      ordered j o sh small ha hc hb ac ab bc.symm h
  · simpa only [add_assoc, add_left_comm, add_comm] using
      ordered j o sh small hb ha hc ab.symm bc ac h
  · simpa only [add_assoc, add_left_comm, add_comm] using
      ordered j o sh small hb hc ha bc ab.symm ac.symm h
  · simpa only [add_assoc, add_left_comm, add_comm] using
      ordered j o sh small hc ha hb ac.symm bc.symm ab h
  · simpa only [add_assoc, add_left_comm, add_comm] using
      ordered j o sh small hc hb ha bc.symm ac.symm ab.symm h

/-- A gap of at least two in the short case forces side sizes four and two.
Any arc between the two outside vertices would give four triples in which
exactly one vertex points to its tail. Each vertex occurs in three triples. -/
theorem small_case (j : Join U X) (o : Orients U D)
    (sh : Short D X) (tr : Triples D X)
    (pos : 1 ≤ (univ \ X).card) (big : (univ \ X).card + 1 < X.card) :
    X.card = 4 ∧ (univ \ X).card = 2 ∧ ∀ a ∉ X, ∀ b ∉ X, ¬ U a b := by
  have upper := short_four j o sh tr
  have small : (univ \ X).card ≤ 2 := by omega
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.mp (show 2 < X.card by omega)
  obtain ⟨two, abc⟩ := unordered j o sh tr small ha hb hc ab ac bc
  have four : X.card = 4 := by omega
  have less : #{a, b, c} < X.card := by
    have := card_insert_le a ({b, c} : Finset V)
    rw [card_pair bc] at this
    omega
  obtain ⟨d, hd, away⟩ := exists_mem_notMem_of_card_lt_card less
  simp only [mem_insert, mem_singleton, not_or] at away
  obtain ⟨da, db, dc⟩ := away
  -- Each vertex appears in three triples, so the sum of the four counts is divisible by three.
  have no_arc (y) (hy : y ∉ X) (z) (hz : z ∉ X) (yz : D y z) : False := by
    have h₁ := abc y hy z hz yz
    have h₂ := (unordered j o sh tr small hd hb hc db dc bc).2 y hy z hz yz
    have h₃ := (unordered j o sh tr small hd ha hc da dc ac).2 y hy z hz yz
    have h₄ := (unordered j o sh tr small hd ha hb da db ab).2 y hy z hz yz
    omega
  refine ⟨four, two, ?_⟩
  intro y hy z hz edge
  exact ((o y z).2.2 edge).elim (no_arc y hy z hz) (no_arc z hz y hy)

end

end GPInterval.Two
