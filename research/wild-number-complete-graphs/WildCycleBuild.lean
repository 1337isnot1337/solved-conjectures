import WildCycleMoves

/-!
# Independent decisions on all the cycles

The five zero-centre prisms have independent permutations. For
every one of the fifteen pairs we use one five-bit word. The
original colour of a point and its mate uses the same local
decision, so the permuted maps still form a factorization.
-/

namespace WildExchange.Cycles.Build
open WildFour Cyclic Pairs

abbrev Key := Layer × Fin 5
abbrev Plan := (Key → Fin 32) × (Fin 5 → Equiv.Perm Layer)

def tag (p : Port) : Key :=
  let j := Sample.first p
  let z := get (Sample.params p).2 j
  (j, if z = 1 then 0 else if z = 3 then 1 else if z = 4 then 2 else if z = 5 then 3 else 4)

def peer (p : Port) : Port :=
  let j := 2 * Sample.first p + 1 - p.2
  (get (Sample.params p).2 j,j)

def locate (p : Port) : Point → ℕ
  | none => 0
  | some (i,k) =>
    let z := (i - get (Sample.params p).2 k).val
    min z (11-z)

def turn (d : ℕ) : Fin 5 := ⟨(d-1)%5,Nat.mod_lt _ (by decide)⟩

def useAt (g : Plan) (p : Port) (d : ℕ) : Port :=
  if d = 0 then p else
  if p.1 = 0 then (0,g.2 (turn d) p.2)
  else if (g.1 (tag p)).val.testBit (d-1) then peer p else p

def raw (p : Port) := basic p.2 (Sample.params p).2

def shade (g : Plan) (x : Point) (p : Port) := useAt g p (locate p x)
def mate (g : Plan) (p : Port) (x : Point) := raw (shade g x p) x

private theorem back : ∀ (p : Port), p.1 ≠ 0 →
    (peer p).1 ≠ 0 ∧ peer (peer p) = p ∧ tag (peer p) = tag p ∧ peer p ≠ p := by
  decide +kernel

private theorem same : ∀ p x, p.1 ≠ 0 → locate (peer p) x = locate p x := by
  decide +kernel

private theorem zero : ∀ (p : Port) x (j : Layer),
    p.1 = 0 → locate (0,j) x = locate p x := by
  decide +kernel

private def reverse (g : Plan) : Plan := (g.1,fun i => (g.2 i).symm)

theorem undo (g : Plan) (x : Point) (p : Port) :
    shade (reverse g) x (shade g x p) = p := by
  unfold shade
  by_cases z : locate p x = 0
  · simp [useAt,z]
  by_cases h : p.1 = 0
  · have u : useAt g p (locate p x) = (0,g.2 (turn (locate p x)) p.2) := by
      simp [useAt,z,h]
    rw [u,zero p x _ h]
    simp [useAt,z,reverse]
    exact Prod.ext h.symm rfl
  obtain ⟨b,e,c,_⟩ := back p h
  by_cases r : (g.1 (tag p)).val.testBit (locate p x - 1)
  · have u : useAt g p (locate p x) = peer p := by simp [useAt,z,h,r]
    rw [u,same p x h]
    simp [useAt,z,reverse,b,c,r,e]
  simp [useAt,z,h,r,reverse]

private theorem stable : ∀ (p : Port) x,
    locate p (raw p x) = locate p x ∧
    (p.1 = 0 → ∀ j : Layer, locate p (raw (0,j) x) = locate p x) ∧
    (p.1 ≠ 0 → locate p (raw (peer p) x) = locate p x) := by
  decide +kernel

private theorem raw_ok : ∀ p x, raw p x ≠ x ∧ raw p (raw p x) = x := by
  decide +kernel

set_option maxHeartbeats 30000000

private theorem disjoint : ∀ x p q, raw p x = raw q x → p = q := by
  decide +kernel

private theorem along (g : Plan) (x : Point) (p : Port) :
    shade g (mate g p x) p = shade g x p := by
  apply congrArg (useAt g p)
  obtain ⟨a,b,c⟩ := stable p x
  unfold mate shade useAt
  split
  · exact a
  split
  · exact b ‹_› _
  split
  · exact c ‹_›
  exact a

private theorem twice (g : Plan) (p : Port) (x : Point) :
    mate g p (mate g p x) = x := by
  change raw (shade g (mate g p x) p) (raw (shade g x p) x) = x
  rw [along]
  exact (raw_ok _ _).2

theorem unique (g : Plan) (x : Point) {p q} (e : mate g p x = mate g q x) : p = q :=
  (undo g x p).symm.trans
    ((congrArg (shade (reverse g) x) (disjoint x _ _ e)).trans (undo g x q))

private theorem covers (g : Plan) (x y : Point) (h : x ≠ y) : ∃ p, mate g p x = y := by
  let f : Port → {z : Point // z ≠ x} := fun p => ⟨mate g p x,(raw_ok _ _).1⟩
  have inj : Function.Injective f := fun _ _ e => unique g x (congrArg Subtype.val e)
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [Ne,Fintype.card_subtype_compl,Point,Port,Block]⟩).2
  obtain ⟨p,hp⟩ := surj ⟨y,h.symm⟩
  exact ⟨p,congrArg Subtype.val hp⟩

noncomputable def palette (g : Plan) : Factorization Point Port where
  colour x y := if h : x ≠ y then (covers g x y h).choose else (0,0)
  symm := by
    intro x y
    by_cases h : x = y
    · subst x
      rfl
    rw [dite_eq_left h,dite_eq_left (Ne.symm h)]
    apply unique g x
    rw [(covers g x y h).choose_spec]
    exact ((congrArg (mate g _) (covers g y x (Ne.symm h)).choose_spec.symm).trans
      (twice g _ y)).symm
  mate := mate g
  ne p x := (raw_ok _ _).1
  edge p x y h := by
    rw [dite_eq_left h]
    exact ⟨fun e => e ▸ (covers g x y h).choose_spec,
      fun e => unique g x ((covers g x y h).choose_spec.trans e.symm)⟩

private theorem origin : ∀ p, raw p none = some p := by decide +kernel

theorem names (g : Plan) (p : Port) : (palette g).mate p none = some p :=
  origin p

theorem equal_shades {g h : Plan} (e : mate g = mate h) (x : Point) (p : Port) :
    shade g x p = shade h x p :=
  disjoint x _ _ (congrFun (congrFun e p) x)

private theorem scale : ∀ p x, locate p x ≤ 5 := by decide +kernel

def encoded (p : Port) (a d : ℕ) : Layer :=
  if d = 0 then p.2 else
  if p.1 = 0 then p.2 + ⟨a / 3^(d-1) % 3,Nat.mod_lt _ (by decide)⟩
  else if a.testBit (d-1) then 2 * Sample.first p + 1 - p.2 else p.2

theorem formula (p : Port) (a : ℕ) (x : Point) :
    variant p a x = basic (encoded p a (locate p x)) (Sample.params p).2 x := by
  cases x
  · exact (origin p).symm
  rfl

theorem convert (g : Plan) (p : Port) (a : ℕ)
    (ok : ∀ d, d ≤ 5 → (useAt g p d).2 = encoded p a d) :
    mate g p = variant p a := by
  have zeroCase : ∀ (u : Port), u.1 = 0 → ∀ i : Layer,
      (Sample.params (0,i)).2 = (Sample.params u).2 := by decide +kernel
  have pairCase : ∀ (u : Port), u.1 ≠ 0 →
      (Sample.params (peer u)).2 = (Sample.params u).2 := by decide +kernel
  funext x
  have e : (Sample.params (shade g x p)).2 = (Sample.params p).2 := by
    unfold shade useAt
    split
    · rfl
    split
    · exact zeroCase p ‹_› _
    split
    · exact pairCase p ‹_›
    rfl
  rw [formula,mate,raw,e,← ok _ (scale p x)]
  rfl

end WildExchange.Cycles.Build
