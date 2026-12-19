import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi

namespace DallaraDumitrescuCubeCovering

/-! ## Planar data -/

/-- A closed axis-parallel planar square `[x, x+s] × [y, y+s]` with integer corner. -/
structure Sq where
  x : ℤ
  y : ℤ
  s : ℕ
  deriving DecidableEq, Repr

/-- Ajtai's planar gadget (Figure 5 of Dall'Ara–Dumitrescu), as in `PROOF.md`:
52 squares in `[0,14] × [0,6]`, given by lower-left corner and side. -/
def gadget : List Sq :=
  (List.range 14).map (fun u => ⟨u, 0, 1⟩) ++
  ([0, 3, 4, 9, 10, 13].map fun u => (⟨u, 1, 1⟩ : Sq)) ++
  ([0, 3, 4, 9, 10, 13].map fun u => (⟨u, 2, 1⟩ : Sq)) ++
  ([0, 1, 2, 11, 12, 13].map fun u => (⟨u, 3, 1⟩ : Sq)) ++
  ([2, 11].map fun u => (⟨u, 4, 1⟩ : Sq)) ++
  ((List.range 10).map fun u => (⟨(u : ℤ) + 2, 5, 1⟩ : Sq)) ++
  ([1, 5, 7, 11].map fun u => (⟨u, 1, 2⟩ : Sq)) ++
  ([3, 5, 7, 9].map fun u => (⟨u, 3, 2⟩ : Sq))

/-- Attach a gadget square to the outer horizontal edge of a quadrant square with
horizontal interval `[a, a+14]` and outer edge at height `σ·14`:
`(u, v) ↦ (a + u, σ (14 + v))`. -/
def attachUp (a : ℤ) (t : Sq) : Sq := ⟨a + t.x, 14 + t.y, t.s⟩
def attachDown (a : ℤ) (t : Sq) : Sq := ⟨a + t.x, -14 - t.y - t.s, t.s⟩

/-- The `208` small squares: four copies of the gadget. -/
def small : List Sq :=
  gadget.map (attachUp 0) ++ gadget.map (attachUp (-14)) ++
  gadget.map (attachDown (-14)) ++ gadget.map (attachDown 0)

/-- The four large squares of side `14` (the quadrants of `[-14,14]²`), all containing the
origin. -/
def largeF : Fin 4 → Sq := ![⟨0, 0, 14⟩, ⟨-14, 0, 14⟩, ⟨-14, -14, 14⟩, ⟨0, -14, 14⟩]

def large : List Sq := List.ofFn largeF

/-- Branching tiles: the copies of the side-two gadget tile with corner `(5,1)`. -/
def btF : Fin 4 → Sq := ![⟨5, 15, 2⟩, ⟨-9, 15, 2⟩, ⟨-9, -17, 2⟩, ⟨5, -17, 2⟩]

/-- Point certificate for the bound `76`. -/
def certFull : List (ℤ × ℤ) :=
  [(-13, -17), (-13, -15), (-13, 15), (-13, 17), (-11, -19), (-11, -17), (-11, -15), (-11, 15),
    (-11, 17), (-11, 19), (-9, -19), (-9, -17), (-9, -15), (-9, 15), (-9, 17), (-9, 19),
    (-7, -19), (-7, -17), (-7, -15), (-7, 15), (-7, 17), (-7, 19), (-5, -19), (-5, -17),
    (-5, -15), (-5, 15), (-5, 17), (-5, 19), (-3, -19), (-3, -17), (-3, -15), (-3, 15),
    (-3, 17), (-3, 19), (-1, -17), (-1, -15), (-1, 15), (-1, 17), (1, -17), (1, -15),
    (1, 15), (1, 17), (3, -19), (3, -17), (3, -15), (3, 15), (3, 17), (3, 19),
    (5, -19), (5, -17), (5, -15), (5, 15), (5, 17), (5, 19), (7, -19), (7, -17),
    (7, -15), (7, 15), (7, 17), (7, 19), (9, -19), (9, -17), (9, -15), (9, 15),
    (9, 17), (9, 19), (11, -19), (11, -17), (11, -15), (11, 15), (11, 17), (11, 19),
    (13, -17), (13, -15), (13, 15), (13, 17)]

def certIn0 : List (ℤ × ℤ) :=
  [(-13, -17), (-13, -15), (-13, 15), (-13, 17), (-11, -19), (-11, -17), (-11, -15), (-11, 15),
    (-11, 17), (-11, 19), (-9, -19), (-9, -17), (-9, -15), (-9, 15), (-9, 17), (-9, 19),
    (-7, -19), (-7, -17), (-7, -15), (-7, 15), (-7, 17), (-7, 19), (-5, -19), (-5, -17),
    (-5, -15), (-5, 15), (-5, 17), (-5, 19), (-3, -19), (-3, -17), (-3, -15), (-3, 15),
    (-3, 17), (-3, 19), (-1, -17), (-1, -15), (-1, 15), (-1, 17), (1, -17), (1, -15),
    (1, 15), (1, 17), (3, -19), (3, -17), (3, -15), (3, 16), (3, 17), (3, 19),
    (5, -19), (5, -17), (5, -15), (5, 19), (7, -19), (7, -17), (7, -15), (7, 19),
    (9, -19), (9, -17), (9, -15), (9, 19), (10, 16), (11, -19), (11, -17), (11, -15),
    (11, 17), (11, 17), (11, 19), (13, -17), (13, -15), (13, 15), (13, 17)]

def certOut0 : List (ℤ × ℤ) :=
  [(-13, -17), (-13, -15), (-13, 15), (-13, 17), (-11, -19), (-11, -17), (-11, -15), (-11, 15),
    (-11, 17), (-11, 19), (-9, -19), (-9, -17), (-9, -15), (-9, 15), (-9, 17), (-9, 19),
    (-7, -19), (-7, -17), (-7, -15), (-7, 15), (-7, 17), (-7, 19), (-5, -19), (-5, -17),
    (-5, -15), (-5, 15), (-5, 17), (-5, 19), (-3, -19), (-3, -17), (-3, -15), (-3, 15),
    (-3, 17), (-3, 19), (-1, -17), (-1, -15), (-1, 15), (-1, 17), (1, -17), (1, -15),
    (1, 15), (1, 17), (3, -19), (3, -17), (3, -15), (3, 17), (3, 17), (3, 19),
    (4, 16), (5, -19), (5, -17), (5, -15), (5, 19), (7, -19), (7, -17), (7, -15),
    (7, 17), (7, 17), (7, 19), (9, -19), (9, -17), (9, -15), (9, 16), (9, 17),
    (9, 19), (11, -19), (11, -17), (11, -15), (11, 16), (11, 17), (11, 19), (13, -17),
    (13, -15), (13, 16), (13, 17)]

def certIn1 : List (ℤ × ℤ) :=
  [(-13, -17), (-13, -15), (-13, 15), (-13, 17), (-11, -19), (-11, -17), (-11, -15), (-11, 16),
    (-11, 17), (-11, 19), (-9, -19), (-9, -17), (-9, -15), (-9, 19), (-7, -19), (-7, -17),
    (-7, -15), (-7, 19), (-5, -19), (-5, -17), (-5, -15), (-5, 19), (-4, 16), (-3, -19),
    (-3, -17), (-3, -15), (-3, 17), (-3, 17), (-3, 19), (-1, -17), (-1, -15), (-1, 16),
    (-1, 17), (1, -17), (1, -15), (1, 15), (1, 17), (3, -19), (3, -17), (3, -15),
    (3, 15), (3, 17), (3, 19), (5, -19), (5, -17), (5, -15), (5, 15), (5, 17),
    (5, 19), (7, -19), (7, -17), (7, -15), (7, 15), (7, 17), (7, 19), (9, -19),
    (9, -17), (9, -15), (9, 15), (9, 17), (9, 19), (11, -19), (11, -17), (11, -15),
    (11, 15), (11, 17), (11, 19), (13, -17), (13, -15), (13, 15), (13, 17)]

def certOut1 : List (ℤ × ℤ) :=
  [(-13, -17), (-13, -15), (-13, 15), (-13, 17), (-11, -19), (-11, -17), (-11, -15), (-11, 17),
    (-11, 17), (-11, 19), (-10, 16), (-9, -19), (-9, -17), (-9, -15), (-9, 19), (-7, -19),
    (-7, -17), (-7, -15), (-7, 17), (-7, 17), (-7, 19), (-5, -19), (-5, -17), (-5, -15),
    (-5, 15), (-5, 17), (-5, 19), (-3, -19), (-3, -17), (-3, -15), (-3, 15), (-3, 17),
    (-3, 19), (-1, -17), (-1, -15), (-1, 16), (-1, 17), (1, -17), (1, -15), (1, 15),
    (1, 17), (3, -19), (3, -17), (3, -15), (3, 15), (3, 17), (3, 19), (5, -19),
    (5, -17), (5, -15), (5, 15), (5, 17), (5, 19), (7, -19), (7, -17), (7, -15),
    (7, 15), (7, 17), (7, 19), (9, -19), (9, -17), (9, -15), (9, 15), (9, 17),
    (9, 19), (11, -19), (11, -17), (11, -15), (11, 15), (11, 17), (11, 19), (13, -17),
    (13, -15), (13, 15), (13, 17)]

def certIn2 : List (ℤ × ℤ) :=
  [(-13, -17), (-13, -16), (-13, 15), (-13, 17), (-11, -19), (-11, -17), (-11, -16), (-11, 15),
    (-11, 17), (-11, 19), (-9, -20), (-9, 15), (-9, 17), (-9, 19), (-7, -20), (-7, 15),
    (-7, 17), (-7, 19), (-5, -19), (-5, 15), (-5, 17), (-5, 19), (-4, -16), (-3, -19),
    (-3, -17), (-3, -17), (-3, 15), (-3, 17), (-3, 19), (-1, -17), (-1, -15), (-1, 15),
    (-1, 17), (1, -17), (1, -15), (1, 15), (1, 17), (3, -19), (3, -17), (3, -15),
    (3, 15), (3, 17), (3, 19), (5, -19), (5, -17), (5, -15), (5, 15), (5, 17),
    (5, 19), (7, -19), (7, -17), (7, -15), (7, 15), (7, 17), (7, 19), (9, -19),
    (9, -17), (9, -15), (9, 15), (9, 17), (9, 19), (11, -19), (11, -17), (11, -15),
    (11, 15), (11, 17), (11, 19), (13, -17), (13, -15), (13, 15), (13, 17)]

def certOut2 : List (ℤ × ℤ) :=
  [(-13, -17), (-13, -16), (-13, 15), (-13, 17), (-11, -19), (-11, -17), (-11, -17), (-11, 15),
    (-11, 17), (-11, 19), (-10, -16), (-9, -19), (-9, 15), (-9, 17), (-9, 19), (-7, -19),
    (-7, -17), (-7, -17), (-7, 15), (-7, 17), (-7, 19), (-5, -19), (-5, -17), (-5, -16),
    (-5, 15), (-5, 17), (-5, 19), (-3, -19), (-3, -17), (-3, -16), (-3, 15), (-3, 17),
    (-3, 19), (-1, -17), (-1, -15), (-1, 15), (-1, 17), (1, -17), (1, -15), (1, 15),
    (1, 17), (3, -19), (3, -17), (3, -15), (3, 15), (3, 17), (3, 19), (5, -19),
    (5, -17), (5, -15), (5, 15), (5, 17), (5, 19), (7, -19), (7, -17), (7, -15),
    (7, 15), (7, 17), (7, 19), (9, -19), (9, -17), (9, -15), (9, 15), (9, 17),
    (9, 19), (11, -19), (11, -17), (11, -15), (11, 15), (11, 17), (11, 19), (13, -17),
    (13, -15), (13, 15), (13, 17)]

def certIn3 : List (ℤ × ℤ) :=
  [(-13, -17), (-13, -15), (-13, 15), (-13, 17), (-11, -19), (-11, -17), (-11, -15), (-11, 15),
    (-11, 17), (-11, 19), (-9, -19), (-9, -17), (-9, -15), (-9, 15), (-9, 17), (-9, 19),
    (-7, -19), (-7, -17), (-7, -15), (-7, 15), (-7, 17), (-7, 19), (-5, -19), (-5, -17),
    (-5, -15), (-5, 15), (-5, 17), (-5, 19), (-3, -19), (-3, -17), (-3, -15), (-3, 15),
    (-3, 17), (-3, 19), (-1, -17), (-1, -15), (-1, 15), (-1, 17), (1, -17), (1, -16),
    (1, 15), (1, 17), (3, -19), (3, -17), (3, -15), (3, 15), (3, 17), (3, 19),
    (5, -20), (5, 15), (5, 17), (5, 19), (7, -20), (7, 15), (7, 17), (7, 19),
    (9, -19), (9, 15), (9, 17), (9, 19), (10, -16), (11, -19), (11, -17), (11, -17),
    (11, 15), (11, 17), (11, 19), (13, -17), (13, -16), (13, 15), (13, 17)]

def certOut3 : List (ℤ × ℤ) :=
  [(-13, -17), (-13, -15), (-13, 15), (-13, 17), (-11, -19), (-11, -17), (-11, -15), (-11, 15),
    (-11, 17), (-11, 19), (-9, -19), (-9, -17), (-9, -15), (-9, 15), (-9, 17), (-9, 19),
    (-7, -19), (-7, -17), (-7, -15), (-7, 15), (-7, 17), (-7, 19), (-5, -19), (-5, -17),
    (-5, -15), (-5, 15), (-5, 17), (-5, 19), (-3, -19), (-3, -17), (-3, -15), (-3, 15),
    (-3, 17), (-3, 19), (-1, -17), (-1, -15), (-1, 15), (-1, 17), (1, -17), (1, -15),
    (1, 15), (1, 17), (3, -19), (3, -17), (3, -17), (3, 15), (3, 17), (3, 19),
    (4, -16), (5, -19), (5, 15), (5, 17), (5, 19), (7, -19), (7, -17), (7, -17),
    (7, 15), (7, 17), (7, 19), (9, -19), (9, -17), (9, -16), (9, 15), (9, 17),
    (9, 19), (11, -19), (11, -17), (11, -15), (11, 15), (11, 17), (11, 19), (13, -17),
    (13, -15), (13, 15), (13, 17)]

def certInF : Fin 4 → List (ℤ × ℤ) := ![certIn0, certIn1, certIn2, certIn3]
def certOutF : Fin 4 → List (ℤ × ℤ) := ![certOut0, certOut1, certOut2, certOut3]

/-! ## Verified planar checker -/

/-- Closed planar squares meet. -/
def interB (p q : Sq) : Bool :=
  decide (p.x ≤ q.x + q.s) && decide (q.x ≤ p.x + p.s) &&
  decide (p.y ≤ q.y + q.s) && decide (q.y ≤ p.y + p.s)

/-- Closed planar squares meet (propositional form). -/
def inter (p q : Sq) : Prop :=
  p.x ≤ q.x + q.s ∧ q.x ≤ p.x + p.s ∧ p.y ≤ q.y + q.s ∧ q.y ≤ p.y + p.s

theorem interB_iff (p q : Sq) : interB p q = true ↔ inter p q := by
  simp [interB, inter, and_assoc]

theorem inter_self (p : Sq) : inter p p := by
  unfold inter; omega

/-- Open planar squares are disjoint. -/
def odisjB (p q : Sq) : Bool :=
  decide (p.x + p.s ≤ q.x) || decide (q.x + q.s ≤ p.x) ||
  decide (p.y + p.s ≤ q.y) || decide (q.y + q.s ≤ p.y)

/-- A lattice point lies in a closed square. -/
def memB (c : ℤ × ℤ) (p : Sq) : Bool :=
  decide (p.x ≤ c.1) && decide (c.1 ≤ p.x + p.s) && decide (p.y ≤ c.2) && decide (c.2 ≤ p.y + p.s)

/-- Number of certificate points (with multiplicity) in a square. -/
def cnt (C : List (ℤ × ℤ)) (p : Sq) : ℕ := C.countP (fun c => memB c p)

/-- Certificate check: every non-excluded small square of area `s²` contains at least
`s²` certificate points. -/
def certOK (C : List (ℤ × ℤ)) (excl : Sq → Bool) : Bool :=
  small.all (fun p => excl p || decide (p.s ^ 2 ≤ cnt C p))

theorem certFull_ok : certOK certFull (fun _ => false) = true := by decide +kernel
theorem certFull_length : certFull.length = 76 := by decide +kernel
theorem certIn_ok : ∀ q : Fin 4,
    certOK (certInF q) (fun p => interB p (largeF q) || interB p (btF q)) = true := by
  decide +kernel
theorem certIn_length : ∀ q : Fin 4, (certInF q).length = 71 := by decide +kernel
theorem certOut_ok : ∀ q : Fin 4,
    certOK (certOutF q) (fun p => interB p (largeF q) || decide (p = btF q)) = true := by
  decide +kernel
theorem certOut_length : ∀ q : Fin 4, (certOutF q).length = 75 := by decide +kernel
theorem bt_small : ∀ q : Fin 4, btF q ∈ small ∧ (btF q).s = 2 := by decide +kernel

/-- Points of a certificate: pairwise disjoint closed squares contain each point at most
once, so the total count is at most the certificate length. -/
theorem sum_cnt_le (C : List (ℤ × ℤ)) (Q : Finset Sq)
    (hQ : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ inter p q) :
    ∑ p ∈ Q, cnt C p ≤ C.length := by
  induction C with
  | nil => simp [cnt]
  | cons c C ih =>
    have h1 : ∑ p ∈ Q, (if memB c p = true then 1 else 0) ≤ 1 := by
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      apply Finset.card_le_one.2
      intro p hp q hq
      by_contra hne
      simp only [Finset.mem_filter] at hp hq
      apply hQ p hp.1 q hq.1 hne
      have h2 := hp.2
      have h3 := hq.2
      simp only [memB, Bool.and_eq_true, decide_eq_true_eq] at h2 h3
      unfold inter
      omega
    have h4 : ∀ p, cnt (c :: C) p = cnt C p + (if memB c p = true then 1 else 0) := by
      intro p
      simp [cnt, List.countP_cons]
    simp only [h4, Finset.sum_add_distrib, List.length_cons]
    omega

theorem cert_bound (C : List (ℤ × ℤ)) (excl : Sq → Bool) (hC : certOK C excl = true)
    (Q : Finset Sq) (hsub : ∀ p ∈ Q, p ∈ small) (hex : ∀ p ∈ Q, excl p = false)
    (hQ : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ inter p q) :
    ∑ p ∈ Q, p.s ^ 2 ≤ C.length := by
  refine le_trans (Finset.sum_le_sum fun p hp => ?_) (sum_cnt_le C Q hQ)
  have := List.all_eq_true.1 hC p (hsub p hp)
  simpa [hex p hp] using this

/-- Planar bound (Ajtai's gadget, four copies): pairwise disjoint small squares have total
area at most `76 = 4 · 19`. -/
theorem planar_full (Q : Finset Sq) (hsub : ∀ p ∈ Q, p ∈ small)
    (hQ : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ inter p q) :
    ∑ p ∈ Q, p.s ^ 2 ≤ 76 := by
  have := cert_bound certFull (fun _ => false) certFull_ok Q hsub (fun _ _ => rfl) hQ
  rwa [certFull_length] at this

/-- Planar bound when the squares meeting the large square `largeF q` are forbidden (in
particular the bottom row of the `q`-th gadget): total area at most `75 = 3 · 19 + 18`. -/
theorem planar_excl (q : Fin 4) (Q : Finset Sq) (hsub : ∀ p ∈ Q, p ∈ small)
    (hQ : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ inter p q)
    (hex : ∀ p ∈ Q, ¬ inter p (largeF q)) :
    ∑ p ∈ Q, p.s ^ 2 ≤ 75 := by
  by_cases hb : btF q ∈ Q
  · rw [← Finset.add_sum_erase Q _ hb, (bt_small q).2]
    have h := cert_bound (certInF q) _ (certIn_ok q) (Q.erase (btF q))
      (fun p hp => hsub p (Finset.mem_of_mem_erase hp))
      (fun p hp => by
        have hp' := Finset.mem_of_mem_erase hp
        have hne := Finset.ne_of_mem_erase hp
        have h1 := hex p hp'
        have h2 := hQ p hp' (btF q) hb hne
        rw [← interB_iff] at h1 h2
        simp [h1, h2])
      (fun p hp q' hq' hne => hQ p (Finset.mem_of_mem_erase hp) q'
        (Finset.mem_of_mem_erase hq') hne)
    rw [certIn_length] at h
    omega
  · have h := cert_bound (certOutF q) _ (certOut_ok q) Q hsub
      (fun p hp => by
        have h1 := hex p hp
        rw [← interB_iff] at h1
        have hne : p ≠ btF q := fun h => hb (h ▸ hp)
        simp [h1, hne])
      hQ
    rwa [certOut_length] at h

/-! ## Facts about the planar arrangement -/

/-- All planar squares (large and small). -/
def PSL : List Sq := large ++ small

def PS : Finset Sq := PSL.toFinset

theorem PSL_cases : ∀ p ∈ PSL, (p ∈ large ∧ p.s = 14) ∨ (p ∈ small ∧ (p.s = 1 ∨ p.s = 2)) := by
  decide +kernel

theorem large_inter : ∀ p ∈ large, ∀ q ∈ large, interB p q = true := by decide +kernel

theorem PSL_odisj : PSL.Pairwise (fun p q => odisjB p q = true) := by decide +kernel

theorem PSL_nodup : PSL.Nodup := by decide +kernel

theorem PSL_area : (PSL.map fun p => p.s ^ 2).sum = 1088 := by decide +kernel

theorem mem_PS {p : Sq} : p ∈ PS ↔ p ∈ PSL := List.mem_toFinset

theorem PS_cases {p : Sq} (hp : p ∈ PS) :
    (p ∈ large ∧ p.s = 14) ∨ (p ∈ small ∧ (p.s = 1 ∨ p.s = 2)) :=
  PSL_cases p (mem_PS.1 hp)

theorem PS_s_pos {p : Sq} (hp : p ∈ PS) : 0 < p.s := by
  rcases PS_cases hp with h | h <;> omega

theorem large_inter' {p q : Sq} (hp : p ∈ large) (hq : q ∈ large) : inter p q :=
  (interB_iff p q).1 (large_inter p hp q hq)

theorem odisjB_symm (p q : Sq) : odisjB p q = odisjB q p := by
  unfold odisjB
  cases decide (p.x + p.s ≤ q.x) <;> cases decide (q.x + q.s ≤ p.x) <;>
    cases decide (p.y + p.s ≤ q.y) <;> cases decide (q.y + q.s ≤ p.y) <;> rfl

theorem PS_odisj {p q : Sq} (hp : p ∈ PS) (hq : q ∈ PS) (hne : p ≠ q) :
    p.x + p.s ≤ q.x ∨ q.x + q.s ≤ p.x ∨ p.y + p.s ≤ q.y ∨ q.y + q.s ≤ p.y := by
  have : Std.Symm (fun p q : Sq => odisjB p q = true) :=
    ⟨fun a b h => by rwa [odisjB_symm]⟩
  have := PSL_odisj.forall (mem_PS.1 hp) (mem_PS.1 hq) hne
  simpa [odisjB, or_assoc] using this

theorem PS_area : ∑ p ∈ PS, p.s ^ 2 = 1088 := by
  rw [PS, List.sum_toFinset _ PSL_nodup, PSL_area]

theorem mem_large {p : Sq} : p ∈ large ↔ ∃ q, largeF q = p := List.mem_ofFn

attribute [irreducible] PS PSL small large

/-! ## The lifted family of cubes -/

/-- Index of a cube: a planar square `p` and a grid position `j` in the `k` extra
coordinates; the cube is `p × ∏ᵢ [jᵢ s, (jᵢ+1) s]`. -/
abbrev Idx (k : ℕ) := Σ _ : Sq, Fin k → ℕ

/-- Number of grid cells of side `s` in `[0, H]`, `H = 28 n`. -/
def rng (n : ℕ) (p : Sq) : ℕ := 28 * n / p.s

/-- All indices: every planar square, every grid position with `0 ≤ jᵢ < H/s`. -/
def I (k n : ℕ) : Finset (Idx k) :=
  PS.sigma fun p => Fintype.piFinset fun _ => Finset.range (rng n p)

theorem mem_I {k n : ℕ} {ι : Idx k} : ι ∈ I k n ↔ ι.1 ∈ PS ∧ ∀ i, ι.2 i < rng n ι.1 := by
  simp [I, Finset.mem_sigma, Fintype.mem_piFinset]

/-- Integer intersection test for two indexed cubes. -/
def iInter {k : ℕ} (ι ι' : Idx k) : Prop :=
  inter ι.1 ι'.1 ∧ ∀ i, ι.2 i * ι.1.s ≤ ι'.2 i * ι'.1.s + ι'.1.s ∧
    ι'.2 i * ι'.1.s ≤ ι.2 i * ι.1.s + ι.1.s

/-- Atoms: the even points `2 a`, `0 ≤ aᵢ ≤ 14 n`, of `[0, H]^k`. -/
def atoms (k n : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.range (14 * n + 1)

/-- The extra-coordinate box of `ι` contains the atom `2 a`. -/
def cov {k : ℕ} (ι : Idx k) (a : Fin k → ℕ) : Prop :=
  ∀ i, ι.2 i * ι.1.s ≤ 2 * a i ∧ 2 * a i ≤ ι.2 i * ι.1.s + ι.1.s

instance {k : ℕ} (ι : Idx k) (a : Fin k → ℕ) : Decidable (cov ι a) := by
  unfold cov; infer_instance

theorem iInter_of_cov {k : ℕ} {ι ι' : Idx k} {a : Fin k → ℕ} (h : cov ι a) (h' : cov ι' a)
    (hi : inter ι.1 ι'.1) : iInter ι ι' :=
  ⟨hi, fun i => by have := h i; have := h' i; omega⟩

/-- Fiber weight: the planar area for small cubes, a penalty `1` for large cubes. -/
def φ {k : ℕ} (ι : Idx k) : ℕ := if ι.1.s = 14 then 1 else ι.1.s ^ 2

section Core

variable {k n : ℕ} (T : Finset (Idx k)) (hT : T ⊆ I k n)
  (hdis : ∀ ι ∈ T, ∀ ι' ∈ T, ι ≠ ι' → ¬ iInter ι ι')
include hT hdis

/-- The fiber estimate at one atom: at most `76`, using the planar gadget bounds. -/
theorem per_atom (a : Fin k → ℕ) : ∑ ι ∈ T.filter (fun ι => cov ι a), φ ι ≤ 76 := by
  set P := T.filter (fun ι => cov ι a) with hP
  have hPT : ∀ ι ∈ P, ι ∈ T ∧ cov ι a := fun ι h => Finset.mem_filter.1 h
  have hPS : ∀ ι ∈ P, ι.1 ∈ PS := fun ι h => (mem_I.1 (hT (hPT ι h).1)).1
  rw [← Finset.sum_filter_add_sum_filter_not P (fun ι => ι.1.s = 14)]
  set Pl := P.filter (fun ι => ι.1.s = 14)
  set Ps := P.filter (fun ι => ¬ ι.1.s = 14)
  have hPl : ∑ ι ∈ Pl, φ ι = Pl.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun ι h => ?_
    simp [φ, (Finset.mem_filter.1 h).2]
  have hPs : ∑ ι ∈ Ps, φ ι = ∑ ι ∈ Ps, ι.1.s ^ 2 := by
    refine Finset.sum_congr rfl fun ι h => ?_
    simp [φ, (Finset.mem_filter.1 h).2]
  rw [hPl, hPs]
  -- distinct cubes over the same atom have disjoint planar squares
  have key : ∀ ι ∈ P, ∀ ι' ∈ P, ι ≠ ι' → ¬ inter ι.1 ι'.1 := by
    intro ι h ι' h' hne hi
    exact hdis ι (hPT ι h).1 ι' (hPT ι' h').1 hne
      (iInter_of_cov (hPT ι h).2 (hPT ι' h').2 hi)
  have hinj : Set.InjOn (fun ι : Idx k => ι.1) Ps := by
    intro ι h ι' h' heq
    by_contra hne
    exact key ι (Finset.mem_filter.1 h).1 ι' (Finset.mem_filter.1 h').1 hne
      (by simp only at heq; rw [heq]; exact inter_self _)
  rw [← Finset.sum_image (f := fun p : Sq => p.s ^ 2) hinj]
  set Q := Ps.image (fun ι : Idx k => ι.1)
  have hQsmall : ∀ p ∈ Q, p ∈ small := by
    intro p hp
    obtain ⟨ι, h, rfl⟩ := Finset.mem_image.1 hp
    have h1 := Finset.mem_filter.1 h
    rcases PS_cases (hPS ι h1.1) with h2 | h2
    · exact absurd h2.2 h1.2
    · exact h2.1
  have hQ : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ inter p q := by
    intro p hp q hq hne
    obtain ⟨ι, h, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨ι', h', rfl⟩ := Finset.mem_image.1 hq
    exact key ι (Finset.mem_filter.1 h).1 ι' (Finset.mem_filter.1 h').1
      (fun e => hne (e ▸ rfl))
  have hcard : Pl.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro ι h ι' h'
    by_contra hne
    have h1 := Finset.mem_filter.1 h
    have h2 := Finset.mem_filter.1 h'
    have l1 : ι.1 ∈ large := by
      rcases PS_cases (hPS ι h1.1) with h3 | h3
      · exact h3.1
      · omega
    have l2 : ι'.1 ∈ large := by
      rcases PS_cases (hPS ι' h2.1) with h3 | h3
      · exact h3.1
      · omega
    exact key ι h1.1 ι' h2.1 hne (large_inter' l1 l2)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
  · have := planar_full Q hQsmall hQ
    omega
  · obtain ⟨ιL, hL⟩ := Finset.card_eq_one.1 h1
    have hLmem : ιL ∈ Pl := by rw [hL]; exact Finset.mem_singleton_self _
    have hL1 := Finset.mem_filter.1 hLmem
    have hlarge : ιL.1 ∈ large := by
      rcases PS_cases (hPS ιL hL1.1) with h3 | h3
      · exact h3.1
      · omega
    obtain ⟨q, hq⟩ := mem_large.1 hlarge
    have hex : ∀ p ∈ Q, ¬ inter p (largeF q) := by
      intro p hp
      obtain ⟨ι, h, rfl⟩ := Finset.mem_image.1 hp
      have h3 := Finset.mem_filter.1 h
      rw [hq]
      exact key ι h3.1 ιL hL1.1 (fun e => h3.2 (e ▸ hL1.2))
    have := planar_excl q Q hQsmall hQ hex
    omega

omit hT hdis in
/-- Lower bound for the number of atoms in a box. -/
theorem card_cov (ι : Idx k) (hι : ι ∈ I k n) :
    (if ι.1.s = 14 then 8 else ι.1.s) ^ k ≤ ((atoms k n).filter (cov ι)).card := by
  obtain ⟨hp, hj⟩ := mem_I.1 hι
  have heq : (atoms k n).filter (cov ι) = Fintype.piFinset fun i =>
      (Finset.range (14 * n + 1)).filter
        (fun b => ι.2 i * ι.1.s ≤ 2 * b ∧ 2 * b ≤ ι.2 i * ι.1.s + ι.1.s) := by
    ext a
    simp only [atoms, cov, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, h2 i⟩
    · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  rw [heq, Fintype.card_piFinset]
  calc (if ι.1.s = 14 then 8 else ι.1.s) ^ k
      = ∏ _i : Fin k, (if ι.1.s = 14 then 8 else ι.1.s) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := by
      refine Finset.prod_le_prod fun i _ => ?_
      have hji := hj i
      unfold rng at hji
      set j := ι.2 i
      rcases PS_cases hp with ⟨_, hs⟩ | ⟨_, hs | hs⟩
      · rw [ite_eq_left hs]
        rw [hs] at hji ⊢
        calc 8 = (Finset.Icc (7 * j) (7 * j + 7)).card := by rw [Nat.card_Icc]; omega
          _ ≤ _ := Finset.card_le_card (fun b hb => by
            rw [Finset.mem_Icc] at hb
            rw [Finset.mem_filter, Finset.mem_range]
            omega)
      · rw [ite_eq_right (by omega)]
        rw [hs] at hji ⊢
        calc 1 = (Finset.Icc ((j + 1) / 2) ((j + 1) / 2)).card := by rw [Nat.card_Icc]; omega
          _ ≤ _ := Finset.card_le_card (fun b hb => by
            rw [Finset.mem_Icc] at hb
            rw [Finset.mem_filter, Finset.mem_range]
            omega)
      · rw [ite_eq_right (by omega)]
        rw [hs] at hji ⊢
        calc 2 = (Finset.Icc j (j + 1)).card := by rw [Nat.card_Icc]; omega
          _ ≤ _ := Finset.card_le_card (fun b hb => by
            rw [Finset.mem_Icc] at hb
            rw [Finset.mem_filter, Finset.mem_range]
            omega)

/-- At most `(H/28)^k = n^k` large cubes are selected. -/
theorem card_large : (T.filter (fun ι => ι.1.s = 14)).card ≤ n ^ k := by
  have := Finset.card_le_card_of_injOn (s := T.filter (fun ι => ι.1.s = 14))
    (t := Fintype.piFinset fun _ : Fin k => Finset.range n) (fun ι i => ι.2 i / 2)
    (fun ι h => by
      have h1 := Finset.mem_filter.1 h
      have h2 := (mem_I.1 (hT h1.1)).2
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      intro i
      have := h2 i
      unfold rng at this
      rw [h1.2] at this
      omega)
    (fun ι h ι' h' heq => by
      have h1 := Finset.mem_filter.1 h
      have h2 := Finset.mem_filter.1 h'
      by_contra hne
      apply hdis ι h1.1 ι' h2.1 hne
      have l1 : ι.1 ∈ large := by
        rcases PS_cases (mem_I.1 (hT h1.1)).1 with h3 | h3
        · exact h3.1
        · omega
      have l2 : ι'.1 ∈ large := by
        rcases PS_cases (mem_I.1 (hT h2.1)).1 with h3 | h3
        · exact h3.1
        · omega
      refine ⟨large_inter' l1 l2, fun i => ?_⟩
      have := congrFun heq i
      simp only at this
      rw [h1.2, h2.2]
      omega)
  simpa [Fintype.card_piFinset] using this

/-- The core counting estimate for a disjoint subfamily (in units of the unit cell). -/
theorem core : ∑ ι ∈ T, ι.1.s ^ (k + 2) ≤
    76 * (14 * n + 1) ^ k + n ^ k * (14 ^ (k + 2) - 8 ^ k) := by
  -- double counting over atoms
  have hdc : ∑ ι ∈ T, φ ι * ((atoms k n).filter (cov ι)).card =
      ∑ a ∈ atoms k n, ∑ ι ∈ T.filter (fun ι => cov ι a), φ ι := by
    simp_rw [Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_filter]
  have hatoms : (atoms k n).card = (14 * n + 1) ^ k := by
    simp [atoms, Fintype.card_piFinset]
  have hup : ∑ ι ∈ T, φ ι * ((atoms k n).filter (cov ι)).card ≤ 76 * (14 * n + 1) ^ k := by
    rw [hdc, ← hatoms, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ => per_atom T hT hdis a
  set Tl := T.filter (fun ι => ι.1.s = 14)
  set Ts := T.filter (fun ι => ¬ ι.1.s = 14)
  have hlow : ∑ ι ∈ Ts, ι.1.s ^ (k + 2) + Tl.card * 8 ^ k ≤
      ∑ ι ∈ T, φ ι * ((atoms k n).filter (cov ι)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun ι => ι.1.s = 14),
      add_comm (∑ ι ∈ Ts, ι.1.s ^ (k + 2))]
    apply add_le_add
    swap
    · apply Finset.sum_le_sum
      intro ι h
      have h1 := Finset.mem_filter.1 h
      have := card_cov ι (hT h1.1)
      rw [ite_eq_right h1.2] at this
      simp only [φ, ite_eq_right h1.2]
      calc ι.1.s ^ (k + 2) = ι.1.s ^ 2 * ι.1.s ^ k := by ring1
        _ ≤ _ := Nat.mul_le_mul_left _ this
    · rw [Finset.card_eq_sum_ones, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro ι h
      have h1 := Finset.mem_filter.1 h
      have := card_cov ι (hT h1.1)
      rw [ite_eq_left h1.2] at this
      simp only [φ, ite_eq_left h1.2]
      omega
  have hsplit : ∑ ι ∈ T, ι.1.s ^ (k + 2) = ∑ ι ∈ Ts, ι.1.s ^ (k + 2) + Tl.card * 14 ^ (k + 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun ι => ι.1.s = 14), add_comm]
    congr 1
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ι h => ?_
    rw [(Finset.mem_filter.1 h).2]; ring1
  have hm := card_large T hT hdis
  have hab : 8 ^ k ≤ 14 ^ (k + 2) :=
    (Nat.pow_le_pow_left (by norm_num) k).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have e1 : Tl.card * 14 ^ (k + 2) = Tl.card * 8 ^ k + Tl.card * (14 ^ (k + 2) - 8 ^ k) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hab]
  have e2 : Tl.card * (14 ^ (k + 2) - 8 ^ k) ≤ n ^ k * (14 ^ (k + 2) - 8 ^ k) :=
    Nat.mul_le_mul_right _ hm
  omega

end Core

/-! ## Cubes in `ℝ^d` and the quantity `F(Q^d)` -/

open MeasureTheory Set ENNReal Filter Topology

/-- The closed axis-parallel cube `∏ᵢ [aᵢ, aᵢ + s]` in `ℝ^d`. -/
def cube {d : ℕ} (a : Fin d → ℝ) (s : ℝ) : Set (Fin d → ℝ) := Set.Icc a (fun i => a i + s)

/-- For a finite family of cubes (each given by its corner and side length), the largest
volume of the union of a pairwise disjoint subfamily, divided by the volume of the union of
the whole family. Disjoint closed cubes have no common point. -/
noncomputable def disjointRatio {d : ℕ} (𝓕 : Finset ((Fin d → ℝ) × ℝ)) : ℝ≥0∞ :=
  (⨆ (T : Finset ((Fin d → ℝ) × ℝ)) (_ : T ⊆ 𝓕)
      (_ : (T : Set ((Fin d → ℝ) × ℝ)).PairwiseDisjoint (fun c => cube c.1 c.2)),
      volume (⋃ c ∈ T, cube c.1 c.2)) / volume (⋃ c ∈ 𝓕, cube c.1 c.2)

/-- `F(Q^d)`: the infimum of `disjointRatio` over all finite nonempty families of closed
axis-parallel cubes in `ℝ^d` with positive side lengths. -/
noncomputable def F (d : ℕ) : ℝ≥0∞ :=
  ⨅ (𝓕 : Finset ((Fin d → ℝ) × ℝ)) (_ : 𝓕.Nonempty) (_ : ∀ c ∈ 𝓕, 0 < c.2), disjointRatio 𝓕

/-- Corner of the indexed cube in `ℝ^(k+2)`: planar corner, then `jᵢ s` in the extra
coordinates. -/
noncomputable def corner {k : ℕ} (ι : Idx k) : Fin (k + 2) → ℝ :=
  Fin.cons (ι.1.x : ℝ) (Fin.cons (ι.1.y : ℝ) (fun i => ((ι.2 i * ι.1.s : ℕ) : ℝ)))

noncomputable def toCube {k : ℕ} (ι : Idx k) : (Fin (k + 2) → ℝ) × ℝ := (corner ι, (ι.1.s : ℝ))

/-- The finite family of cubes in `ℝ^(k+2)` with height `H = 28 n`. -/
noncomputable def fam (k n : ℕ) : Finset ((Fin (k + 2) → ℝ) × ℝ) := (I k n).image toCube

theorem corner_zero {k : ℕ} (ι : Idx k) : corner ι 0 = ι.1.x := rfl
theorem corner_one {k : ℕ} (ι : Idx k) : corner ι 1 = ι.1.y := rfl
theorem corner_ss {k : ℕ} (ι : Idx k) (i : Fin k) :
    corner ι i.succ.succ = ((ι.2 i * ι.1.s : ℕ) : ℝ) := rfl

theorem mem_cube_iff {k : ℕ} (a b x y s : ℝ) (f e : Fin k → ℝ) :
    (Fin.cons x (Fin.cons y e) : Fin (k + 2) → ℝ) ∈ cube (Fin.cons a (Fin.cons b f) : Fin (k + 2) → ℝ) s ↔
      (a ≤ x ∧ x ≤ a + s) ∧ (b ≤ y ∧ y ≤ b + s) ∧ ∀ i, f i ≤ e i ∧ e i ≤ f i + s := by
  simp only [cube, Set.mem_Icc, Pi.le_def, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, fun i => ⟨h3 i, h6 i⟩⟩
  · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩, h⟩
    exact ⟨⟨h1, h2, fun i => (h i).1⟩, h4, h5, fun i => (h i).2⟩

/-- An integer intersection gives a common real point of the two closed cubes. -/
theorem not_disjoint_of_iInter {k : ℕ} {ι ι' : Idx k} (h : iInter ι ι') :
    ¬ Disjoint (cube (toCube ι).1 (toCube ι).2) (cube (toCube ι').1 (toCube ι').2) := by
  obtain ⟨⟨hx1, hx2, hy1, hy2⟩, he⟩ := h
  rw [Set.not_disjoint_iff]
  refine ⟨Fin.cons ((max ι.1.x ι'.1.x : ℤ) : ℝ) (Fin.cons ((max ι.1.y ι'.1.y : ℤ) : ℝ)
    (fun i => ((max (ι.2 i * ι.1.s) (ι'.2 i * ι'.1.s) : ℕ) : ℝ))), ?_, ?_⟩
  · simp only [toCube, corner]
    rw [mem_cube_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
    · exact_mod_cast le_max_left _ _
    · exact_mod_cast (max_le (by omega) (by omega) : max ι.1.x ι'.1.x ≤ ι.1.x + ι.1.s)
    · exact_mod_cast le_max_left _ _
    · exact_mod_cast (max_le (by omega) (by omega) : max ι.1.y ι'.1.y ≤ ι.1.y + ι.1.s)
    · exact_mod_cast le_max_left _ _
    · have := he i
      exact_mod_cast (max_le (by omega) (by omega) :
        max (ι.2 i * ι.1.s) (ι'.2 i * ι'.1.s) ≤ ι.2 i * ι.1.s + ι.1.s)
  · simp only [toCube, corner]
    rw [mem_cube_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
    · exact_mod_cast le_max_right _ _
    · exact_mod_cast (max_le (by omega) (by omega) : max ι.1.x ι'.1.x ≤ ι'.1.x + ι'.1.s)
    · exact_mod_cast le_max_right _ _
    · exact_mod_cast (max_le (by omega) (by omega) : max ι.1.y ι'.1.y ≤ ι'.1.y + ι'.1.s)
    · exact_mod_cast le_max_right _ _
    · have := he i
      exact_mod_cast (max_le (by omega) (by omega) :
        max (ι.2 i * ι.1.s) (ι'.2 i * ι'.1.s) ≤ ι'.2 i * ι'.1.s + ι'.1.s)

theorem toCube_injOn {k n : ℕ} : Set.InjOn (toCube (k := k)) (I k n) := by
  rintro ⟨p, j⟩ hι ⟨p', j'⟩ hι' heq
  have hs := congrArg Prod.snd heq
  have hc := congrArg Prod.fst heq
  simp only [toCube, Nat.cast_inj] at hs
  have hx := congrFun hc 0
  have hy := congrFun hc 1
  simp only [toCube, corner_zero, corner_one, Int.cast_inj] at hx hy
  have hpos : 0 < p.s := PS_s_pos (mem_I.1 hι).1
  have hp : p = p' := by cases p; cases p'; simp_all
  subst hp
  have hj : j = j' := by
    funext i
    have := congrFun hc i.succ.succ
    simp only [toCube, corner_ss, Nat.cast_inj] at this
    exact Nat.eq_of_mul_eq_mul_right hpos this
  rw [hj]

/-- The open box of an indexed cube. -/
def obox {k : ℕ} (ι : Idx k) : Set (Fin (k + 2) → ℝ) :=
  Set.pi Set.univ fun i => Set.Ioo (corner ι i) (corner ι i + ι.1.s)

theorem obox_subset {k : ℕ} (ι : Idx k) : obox ι ⊆ cube (toCube ι).1 (toCube ι).2 := by
  intro z hz
  simp only [obox, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies] at hz
  exact ⟨fun i => (hz i).1.le, fun i => (hz i).2.le⟩

theorem obox_disjoint {k n : ℕ} {ι ι' : Idx k} (hι : ι ∈ I k n) (hι' : ι' ∈ I k n)
    (hne : ι ≠ ι') : Disjoint (obox ι) (obox ι') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  simp only [obox, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies] at hz hz'
  by_cases hp : ι.1 = ι'.1
  · obtain ⟨p, j⟩ := ι
    obtain ⟨p', j'⟩ := ι'
    simp only at hp
    subst hp
    have hj : j ≠ j' := fun h => hne (h ▸ rfl)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hj
    have h1 := hz i.succ.succ
    have h2 := hz' i.succ.succ
    simp only [corner_ss] at h1 h2
    have a1 : j i * p.s < j' i * p.s + p.s := by
      have := h1.1.trans h2.2; exact_mod_cast this
    have a2 : j' i * p.s < j i * p.s + p.s := by
      have := h2.1.trans h1.2; exact_mod_cast this
    have b1 : j i < j' i + 1 := by
      rw [← Nat.succ_mul] at a1
      exact Nat.lt_of_mul_lt_mul_right a1
    have b2 : j' i < j i + 1 := by
      rw [← Nat.succ_mul] at a2
      exact Nat.lt_of_mul_lt_mul_right a2
    omega
  · have hd := PS_odisj (mem_I.1 hι).1 (mem_I.1 hι').1 hp
    have h0 := hz 0
    have h0' := hz' 0
    have h1 := hz 1
    have h1' := hz' 1
    simp only [corner_zero, corner_one] at h0 h0' h1 h1'
    rcases hd with hd | hd | hd | hd
    · have : ((ι.1.x + ι.1.s : ℤ) : ℝ) ≤ ι'.1.x := by exact_mod_cast hd
      push_cast at this
      linarith [h0.2, h0'.1]
    · have : ((ι'.1.x + ι'.1.s : ℤ) : ℝ) ≤ ι.1.x := by exact_mod_cast hd
      push_cast at this
      linarith [h0'.2, h0.1]
    · have : ((ι.1.y + ι.1.s : ℤ) : ℝ) ≤ ι'.1.y := by exact_mod_cast hd
      push_cast at this
      linarith [h1.2, h1'.1]
    · have : ((ι'.1.y + ι'.1.s : ℤ) : ℝ) ≤ ι.1.y := by exact_mod_cast hd
      push_cast at this
      linarith [h1'.2, h1.1]

theorem volume_cube {d : ℕ} (a : Fin d → ℝ) (s : ℕ) :
    volume (cube a (s : ℝ)) = (s : ℝ≥0∞) ^ d := by
  rw [cube, Real.volume_Icc_pi]
  simp

theorem volume_obox {k : ℕ} (ι : Idx k) : volume (obox ι) = (ι.1.s : ℝ≥0∞) ^ (k + 2) := by
  rw [obox, Real.volume_pi_Ioo]
  simp

/-- Volume of the union of the family: `4 (L² + U) H^k = 1088 (28 n)^k`. -/
theorem volume_union_ge (k n : ℕ) :
    (((1088 * (28 * n) ^ k : ℕ)) : ℝ≥0∞) ≤ volume (⋃ c ∈ fam k n, cube c.1 c.2) := by
  rw [fam, Finset.set_biUnion_finset_image]
  calc (((1088 * (28 * n) ^ k : ℕ)) : ℝ≥0∞)
      = ∑ ι ∈ I k n, volume (obox ι) := by
        simp only [volume_obox]
        have : ∑ ι ∈ I k n, ι.1.s ^ (k + 2) = 1088 * (28 * n) ^ k := by
          rw [I, Finset.sum_sigma]
          simp only [Finset.sum_const, Fintype.card_piFinset, Finset.card_range,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [← PS_area, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hdvd : rng n p * p.s = 28 * n := by
            unfold rng
            rcases PS_cases hp with ⟨_, hs⟩ | ⟨_, hs | hs⟩ <;> rw [hs] <;> omega
          rw [← hdvd, mul_pow, pow_add]
          ring1
        rw [← this]
        push_cast
        rfl
    _ = volume (⋃ ι ∈ I k n, obox ι) := by
        rw [measure_biUnion_finset]
        · intro ι hι ι' hι' hne
          exact obox_disjoint hι hι' hne
        · intro ι _
          exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    _ ≤ _ := measure_mono (Set.iUnion₂_mono fun ι _ => obox_subset ι)

/-- Every disjoint subfamily has volume at most
`76 (14 n + 1)^k + n^k (14^(k+2) - 8^k)`. -/
theorem volume_disjoint_le (k n : ℕ) (T : Finset ((Fin (k + 2) → ℝ) × ℝ)) (hT : T ⊆ fam k n)
    (hpd : (T : Set ((Fin (k + 2) → ℝ) × ℝ)).PairwiseDisjoint (fun c => cube c.1 c.2)) :
    volume (⋃ c ∈ T, cube c.1 c.2) ≤
      ((76 * (14 * n + 1) ^ k + n ^ k * (14 ^ (k + 2) - 8 ^ k) : ℕ) : ℝ≥0∞) := by
  classical
  set T' := (I k n).filter (fun ι => toCube ι ∈ T)
  have hTeq : T = T'.image toCube := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, T']
    constructor
    · intro hc
      obtain ⟨ι, hι, rfl⟩ := Finset.mem_image.1 (hT hc)
      exact ⟨ι, ⟨hι, hc⟩, rfl⟩
    · rintro ⟨ι, ⟨_, hc⟩, rfl⟩
      exact hc
  have hT'I : T' ⊆ I k n := Finset.filter_subset _ _
  have hinj : Set.InjOn toCube (T' : Set (Idx k)) :=
    toCube_injOn.mono (fun ι h => hT'I h)
  have hdis : ∀ ι ∈ T', ∀ ι' ∈ T', ι ≠ ι' → ¬ iInter ι ι' := by
    intro ι h ι' h' hne hi
    have h1 := (Finset.mem_filter.1 h).2
    have h2 := (Finset.mem_filter.1 h').2
    have hne' : toCube ι ≠ toCube ι' := fun e => hne (hinj h h' e)
    exact not_disjoint_of_iInter hi (hpd h1 h2 hne')
  calc volume (⋃ c ∈ T, cube c.1 c.2)
      ≤ ∑ c ∈ T, volume (cube c.1 c.2) := measure_biUnion_finset_le _ _
    _ = ∑ ι ∈ T', volume (cube (toCube ι).1 (toCube ι).2) := by
        rw [hTeq, Finset.sum_image hinj]
    _ = ((∑ ι ∈ T', ι.1.s ^ (k + 2) : ℕ) : ℝ≥0∞) := by
        push_cast
        refine Finset.sum_congr rfl fun ι _ => ?_
        exact volume_cube _ _
    _ ≤ _ := by
        exact_mod_cast core T' hT'I hdis

theorem fam_nonempty (k n : ℕ) (hn : 0 < n) : (fam k n).Nonempty := by
  refine ⟨toCube (⟨largeF 0, fun _ => 0⟩ : Idx k), Finset.mem_image_of_mem _ ?_⟩
  rw [mem_I]
  refine ⟨?_, fun _ => ?_⟩
  · rw [mem_PS]
    unfold PSL
    exact List.mem_append_left _ (mem_large.2 ⟨0, rfl⟩)
  · show 0 < 28 * n / 14
    omega

theorem fam_pos (k n : ℕ) : ∀ c ∈ fam k n, 0 < c.2 := by
  intro c hc
  obtain ⟨ι, hι, rfl⟩ := Finset.mem_image.1 hc
  simp only [toCube, Nat.cast_pos]
  exact PS_s_pos (mem_I.1 hι).1

/-- The explicit finite upper bound for each height `H = 28 n`. -/
noncomputable def R (k : ℕ) (n : ℝ) : ℝ :=
  (76 * (1 / 2 + 1 / (28 * n)) ^ k + 196 * (1 / 2) ^ k - (2 / 7) ^ k) / 1088

/-- The explicit family `fam k n` in `ℝ^(k+2)` (height `H = 28 n`) has disjoint-subfamily
ratio at most `R k n`. -/
theorem disjointRatio_fam_le (k n : ℕ) (hn : 0 < n) :
    disjointRatio (fam k n) ≤ ENNReal.ofReal (R k n) := by
  have hD : (0 : ℝ) < ((1088 * (28 * n) ^ k : ℕ) : ℝ) := by
    have : 0 < 1088 * (28 * n) ^ k := by positivity
    exact_mod_cast this
  have hR : R k n = ((76 * (14 * n + 1) ^ k + n ^ k * (14 ^ (k + 2) - 8 ^ k) : ℕ) : ℝ) /
      ((1088 * (28 * n) ^ k : ℕ) : ℝ) := by
    have hab : 8 ^ k ≤ 14 ^ (k + 2) :=
      (Nat.pow_le_pow_left (by norm_num) k).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast [Nat.cast_sub hab]
    have e1 : ((14 : ℝ) * n + 1) ^ k = (28 * n) ^ k * (1 / 2 + 1 / (28 * n)) ^ k := by
      rw [← mul_pow]; congr 1; field_simp; ring1
    have e2 : (14 : ℝ) ^ (k + 2) = 196 * 28 ^ k * (1 / 2) ^ k := by
      rw [pow_add, show (14 : ℝ) = 28 * (1 / 2) by norm_num, mul_pow]; ring1
    have e3 : (8 : ℝ) ^ k = 28 ^ k * (2 / 7) ^ k := by
      rw [← mul_pow]; norm_num
    rw [e1, e2, e3, mul_pow]
    have h28 : (0 : ℝ) < 28 ^ k := by positivity
    have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    rw [R]
    field_simp
    ring1
  rw [hR, ENNReal.ofReal_div_of_pos hD, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  unfold disjointRatio
  apply ENNReal.div_le_div _ (volume_union_ge k n)
  exact iSup_le fun T => iSup_le fun hT => iSup_le fun hpd => volume_disjoint_le k n T hT hpd

theorem F_le_R (k n : ℕ) (hn : 0 < n) : F (k + 2) ≤ ENNReal.ofReal (R k n) :=
  (iInf_le_of_le (fam k n) (iInf_le_of_le (fam_nonempty k n hn)
      (iInf_le_of_le (fam_pos k n) le_rfl))).trans (disjointRatio_fam_le k n hn)

theorem tendsto_R (k : ℕ) :
    Tendsto (fun n : ℕ => R k ((n : ℝ) + 1)) atTop
      (𝓝 ((1 / 2 : ℝ) ^ (k + 2) - 1 / 1088 * (2 / 7 : ℝ) ^ k)) := by
  have h0 : Tendsto (fun n : ℕ => 1 / 2 + 1 / (28 * ((n : ℝ) + 1))) atTop (𝓝 (1 / 2 + 0)) := by
    refine tendsto_const_nhds.add ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 28 : ℝ)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    field_simp
  rw [add_zero] at h0
  have h1 := (((h0.pow k).const_mul 76).add_const (196 * (1 / 2 : ℝ) ^ k)).sub_const
    ((2 / 7 : ℝ) ^ k) |>.div_const 1088
  convert h1 using 1
  · ext n; simp only [R]
  · congr 1; ring

/-- **Main theorem.** For every `d ≥ 3`,
`F(Q^d) ≤ 2^{-d} - (1/1088) (2/7)^{d-2}`. -/
theorem F_le (d : ℕ) (hd : 3 ≤ d) :
    F d ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ d - 1 / 1088 * (2 / 7 : ℝ) ^ (d - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  refine ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_R k)) fun n => ?_
  have := F_le_R k (n + 1) (Nat.succ_pos n)
  simpa using this

/-- Strictness: for every `d ≥ 3`, `F(Q^d) < 2^{-d}`. -/
theorem F_lt (d : ℕ) (hd : 3 ≤ d) : F d < ENNReal.ofReal ((1 / 2 : ℝ) ^ d) := by
  refine (F_le d hd).trans_lt ?_
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have : (0 : ℝ) < 1 / 1088 * (2 / 7 : ℝ) ^ (d - 2) := by positivity
  linarith

end DallaraDumitrescuCubeCovering

#print axioms DallaraDumitrescuCubeCovering.F_lt
#print axioms DallaraDumitrescuCubeCovering.F_le
