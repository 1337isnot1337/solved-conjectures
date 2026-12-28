import Mathlib.Data.List.Chain

/-!
# A small kernel-evaluated checker for unit-propagation refutations

The graph $`S_1(3,5)`$ has 80 vertices and 310 edges. A vertex is numbered by its
rank in lexicographic order. A literal `k < 620` says that the value of `f` at
`tl k` is smaller than at `hd k`; `k ^^^ 1` is the opposite direction of the same
edge. A clause is a natural number holding `literal + 1` in successive 10-bit
fields. The functions that run through the database are written with recursors so
that the kernel can evaluate them.
-/

namespace SimplifiedDeBruijn

/-- A binary trie, indexed by the bits of the index from the lowest one. -/
inductive Tr where
  | nil
  | leaf (v : Nat)
  | node (l r : Tr)

/-- Lookup in a trie. -/
noncomputable def Tr.get (t : Tr) : Nat → Nat :=
  Tr.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun v _ => v)
    (fun _ _ l r n => bif Nat.beq (n % 2) 0 then l (n / 2) else r (n / 2)) t

/-! ## The graph on vertex numbers -/

/-- First letter of the word with number `i`. -/
def c1 (i : Nat) : Nat := i / 16

/-- Second letter. -/
def c2 (i : Nat) : Nat := bif Nat.ble (c1 i) (i % 16 / 4) then i % 16 / 4 + 1 else i % 16 / 4

/-- Third letter. -/
def c3 (i : Nat) : Nat := bif Nat.ble (c2 i) (i % 4) then i % 4 + 1 else i % 4

/-- Adjacency of the words with numbers `i` and `j`. -/
def adjN (i j : Nat) : Bool :=
  Nat.blt i 80 && Nat.blt j 80 && !(Nat.beq i j) &&
    ((Nat.beq (c2 i) (c1 j) && Nat.beq (c3 i) (c2 j)) ||
      (Nat.beq (c2 j) (c1 i) && Nat.beq (c3 j) (c2 i)))

/-- The ends of the literals, 14 bits per literal. -/
def ends : Nat := 0x7f3e7bf7f3a73f7f366bf7f3263f7d3e7be7d2e5be7d2a53e7d264be7d2243e7b3e7bd7b1e3bd7b1a33d7b162bd7b1223d793e7bc790e1bc790a13c79060bc790203c773a73b753a73a733a739713a7386f366b76d366b66b366b569366b467326336532632633263161326305f3e7af5f3a72f5f366af5f3262f5f2e5af5eeddaf5d2e5ae5d2a52e5d264ae5d2242e5ceddae5b2e5ad5b1e3ad5b1a32d5b162ad5b1222d5aeddad592e5ac590e1ac590a12c59060ac590202c58eddac572a52b56fdfab56f9f2b56f5eab56f1e2b56e9d2b552a52a54eddaa54e9d2a54e5caa54e1c2a532a52952e9d2952ddba952d9b2952d5aa952d1a29512a52850e9d2850cd9a850c992850c58a850c18284f264a74ee5ca74d264a64ce5ca64b264a54ae5ca549264a448e5ca4472242346e1c23452242244e1c22432242142e1c21412242040e1c203f3e79f3f3a71f3f3669f3f3261f3f1e39f3eddb9f3e9d39f3d2e59e3d2a51e3d2649e3d2241e3d1e39e3cddb9e3c9d39e3b1e39d3b1a31d3b1629d3b1221d3addb9d3a9d39d391e39c390e19c390a11c390609c390201c38ddb9c389d39c371a31b36fdf9b36f9f1b36f5e9b36f1e1b36d9b1b369931b351a31a34edd9a34e9d1a34e5c9a34e1c1a34d9b1a349931a331a31932ddb9932d9b1932d5a9932d1a193299319311a31830d9b1830cd99830c991830c589830c181830993182f162972ed5a972ebd7972eb97172eb56972eb16172e952972d162962cd5a962cad5962ca95162ca54962ca14162c952962b162952ad5a952a9d3952a993152a952952a91215291629428d5a942895294288d194288911428850942881014271221326d1a132691213251221224d1a122491212231221122d1a112291211211221020d1a1020912101f3e78f1f3a70f1f3668f1f3260f1f0e18f1ecd98f1e8d18f1e4c98f1d2e58e1d2a50e1d2648e1d2240e1d0e18e1ccd98e1c8d18e1c4c98e1b1e38d1b1a30d1b1628d1b1220d1b0e18d1acd98d1a8d18d1a4c98d190e18c190a10c190608c190200c18cd98c188d18c184c98c170a10b16fdf8b16f9f0b16f5e8b16f1e0b16c990b168910b164890b150a10a14edd8a14e9d0a14e5c8a14e1c0a14c990a148910a144890a130a10912ddb8912d9b0912d5a8912d1a0912c990912891091248909110a10810cd98810c990810c588810c1808108910810489080f060870ec58870ebd7870eb97070eb56870eb16070e850870e448870d060860cc58860cad5860ca95060ca54860ca14060c850860c448860b060850ac58850a9d3850a993050a952850a912050a850850a44885090608408c5884088d1840889104088508408810040844884070200306c18030681003067cf830678f030674e830670e030640803050200204c18020481002046cd820468d020464c820460c020440802030200102c18010281001025cb810258b010254a810250a010240801010200000c18000081000004c980004890000448800040800

/-- The vertex that a literal puts first. -/
def tl (k : Nat) : Nat := (ends >>> (14 * k)) % 128

/-- The vertex that a literal puts second. -/
def hd (k : Nat) : Nat := (ends >>> (14 * k)) / 128 % 128

theorem ends_spec : ∀ k < 620, adjN (tl k) (hd k) = true ∧ tl (k ^^^ 1) = hd k ∧
    hd (k ^^^ 1) = tl k ∧ k ^^^ 1 < 620 := by decide +kernel

/-! ## Semantics -/

variable (f : Nat → Nat)

/-- The truth value of a literal. -/
def val (k : Nat) : Prop := k < 620 ∧ f (tl k) < f (hd k)

/-- The literals of a packed clause. -/
def lits (D : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => if D % 1024 = 0 then [] else (D % 1024 - 1) :: lits (D / 1024) n

/-- A clause holds if one of its literals is true. -/
def Holds (D : Nat) : Prop := ∃ k ∈ lits D 64, val f k

variable {f}

theorem val_asymm {k : Nat} (h : val f k) : ¬ val f (k ^^^ 1) := by
  rintro ⟨_, h'⟩
  obtain ⟨_, h1, h2, _⟩ := ends_spec k h.1
  rw [h1, h2] at h'
  exact Nat.lt_asymm h.2 h'

theorem val_total (hf : ∀ i j, i < 80 → j < 80 → f i = f j → i = j) {k : Nat} (hk : k < 620)
    (h : ¬ val f k) : val f (k ^^^ 1) := by
  obtain ⟨ha, h1, h2, h3⟩ := ends_spec k hk
  refine ⟨h3, ?_⟩
  rw [h1, h2]
  simp only [adjN, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at ha
  have hne : tl k ≠ hd k := Nat.ne_of_beq_eq_false ha.1.2
  have : f (tl k) ≠ f (hd k) := fun e => hne (hf _ _ ha.1.1.1 ha.1.1.2 e)
  have : ¬ f (tl k) < f (hd k) := fun e => h ⟨hk, e⟩
  omega

/-! ## Unit propagation -/

/-- Propagate one clause. `T` is the set of literals assumed true and `u` is one
more than the only unassigned literal seen so far. The result is `0` on a
conflict, and otherwise `T` with at most one literal added. -/
noncomputable def prop (T fuel : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => T)
    (fun _ ih D u =>
      bif Nat.beq (D % 1024) 0 then
        bif Nat.beq u 0 then 0 else T ||| (1 <<< (u - 1))
      else
        bif Nat.testBit T ((D % 1024 - 1) ^^^ 1) then ih (D / 1024) u
        else bif Nat.beq u 0 || Nat.beq u (D % 1024) then ih (D / 1024) (D % 1024)
        else T) fuel

/-- The assignment `T` is correct, and it contains the marker bit `620`. -/
def Good (f : Nat → Nat) (T : Nat) : Prop := T.testBit 620 = true ∧ ∀ k < 620, T.testBit k → val f k

theorem Good.ne_zero {T : Nat} (h : Good f T) : T ≠ 0 := by
  rintro rfl
  simp [Good] at h

theorem Good.add {T l : Nat} (h : Good f T) (hl : val f l) : Good f (T ||| (1 <<< l)) := by
  refine ⟨by rw [Nat.testBit_or, h.1]; rfl, fun k hk hb => ?_⟩
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq] at hb
  rcases hb with hb | rfl
  · exact h.2 k hk hb
  · exact hl

theorem good_prop {T : Nat} (hT : Good f T) (fuel D u : Nat)
    (h : (∃ k ∈ lits D fuel, val f k) ∨ (u ≠ 0 ∧ val f (u - 1))) : Good f (prop T fuel D u) := by
  induction fuel generalizing D u with
  | zero => exact hT
  | succ n ih =>
    change Good f (bif Nat.beq (D % 1024) 0 then
        bif Nat.beq u 0 then 0 else T ||| (1 <<< (u - 1))
      else
        bif Nat.testBit T ((D % 1024 - 1) ^^^ 1) then prop T n (D / 1024) u
        else bif Nat.beq u 0 || Nat.beq u (D % 1024) then prop T n (D / 1024) (D % 1024)
        else T)
    by_cases h0 : D % 1024 = 0
    · simp only [lits, ite_eq_left h0, List.not_mem_nil, false_and, exists_false, false_or] at h
      have : Nat.beq u 0 = false := by
        cases u
        · exact absurd rfl h.1
        · rfl
      rw [h0, this]
      exact hT.add h.2
    · have h0' : Nat.beq (D % 1024) 0 = false :=
        Bool.eq_false_iff.2 fun e => h0 (Nat.eq_of_beq_eq_true e)
      simp only [lits, ite_eq_right h0, List.mem_cons, exists_eq_or_imp] at h
      rw [h0', Bool.cond_false]
      cases ht : Nat.testBit T ((D % 1024 - 1) ^^^ 1)
      · rw [Bool.cond_false]
        cases hu : (Nat.beq u 0 || Nat.beq u (D % 1024))
        · exact hT
        · apply ih
          rcases h with (h | h) | h
          · exact Or.inr ⟨h0, h⟩
          · exact Or.inl h
          · rw [Bool.or_eq_true] at hu
            rcases hu with hu | hu
            · exact absurd (Nat.eq_of_beq_eq_true hu) h.1
            · exact Or.inr (Nat.eq_of_beq_eq_true hu ▸ h)
      · apply ih
        rcases h with (h | h) | h
        · have hk := (ends_spec _ h.1).2.2.2
          exact absurd (hT.2 _ hk ht) (val_asymm h)
        · exact Or.inl h
        · exact Or.inr h

/-- Assume all literals of a clause false; `none` if a literal is out of range. -/
noncomputable def start (fuel : Nat) : Nat → Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
    (fun _ ih D T =>
      bif Nat.beq (D % 1024) 0 then some T
      else bif Nat.blt (D % 1024 - 1) 620 then
        ih (D / 1024) (T ||| (1 <<< ((D % 1024 - 1) ^^^ 1)))
      else none) fuel

theorem good_start (hf : ∀ i j, i < 80 → j < 80 → f i = f j → i = j) (fuel D T R : Nat)
    (hT : Good f T) (hD : ¬ ∃ k ∈ lits D fuel, val f k) (h : start fuel D T = some R) :
    Good f R := by
  induction fuel generalizing D T with
  | zero => exact absurd h (by simp [start])
  | succ n ih =>
    change (bif Nat.beq (D % 1024) 0 then some T
      else bif Nat.blt (D % 1024 - 1) 620 then
        start n (D / 1024) (T ||| (1 <<< ((D % 1024 - 1) ^^^ 1))) else none) = some R at h
    by_cases h0 : D % 1024 = 0
    · rw [h0] at h
      cases h
      exact hT
    · have h0' : Nat.beq (D % 1024) 0 = false :=
        Bool.eq_false_iff.2 fun e => h0 (Nat.eq_of_beq_eq_true e)
      simp only [lits, ite_eq_right h0, List.mem_cons, exists_eq_or_imp, not_or] at hD
      rw [h0', Bool.cond_false] at h
      cases hk : Nat.blt (D % 1024 - 1) 620
      · rw [hk] at h
        simp at h
      · rw [hk, Bool.cond_true] at h
        exact ih _ _ (hT.add (val_total hf (by simpa using hk) hD.1)) hD.2 h

/-- Follow the hints of a learnt clause with number `i`. A hint `h` is stored as
`h + 1` in a 16-bit field. -/
noncomputable def follow (db : Tr) (i fuel : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih H T =>
      bif Nat.beq (H % 65536) 0 then false
      else bif Nat.blt (H % 65536 - 1) i then
        (fun R => bif Nat.beq R 0 then true else ih (H / 65536) R)
          (prop T 64 (db.get (H % 65536 - 1)) 0)
      else false) fuel

theorem follow_sound {db : Tr} {i : Nat} (hdb : ∀ j < i, Holds f (db.get j)) (fuel H T : Nat)
    (hT : Good f T) : follow db i fuel H T = false := by
  induction fuel generalizing H T with
  | zero => rfl
  | succ n ih =>
    change (bif Nat.beq (H % 65536) 0 then false
      else bif Nat.blt (H % 65536 - 1) i then
        (fun R => bif Nat.beq R 0 then true else follow db i n (H / 65536) R)
          (prop T 64 (db.get (H % 65536 - 1)) 0)
      else false) = false
    cases Nat.beq (H % 65536) 0
    · rw [Bool.cond_false]
      cases hlt : Nat.blt (H % 65536 - 1) i
      · rfl
      · have hR := good_prop hT 64 (db.get (H % 65536 - 1)) 0
          (Or.inl (hdb _ (by simpa using hlt)))
        have : Nat.beq (prop T 64 (db.get (H % 65536 - 1)) 0) 0 = false :=
          Bool.eq_false_iff.2 fun e => hR.ne_zero (Nat.eq_of_beq_eq_true e)
        simp only [Bool.cond_true, this, Bool.cond_false]
        exact ih _ _ hR
    · rfl

/-- Check learnt clause number `i` with hints `H`. -/
noncomputable def checkOne (db : Tr) (i H : Nat) : Bool :=
  (start 64 (db.get i) (1 <<< 620)).elim false (follow db i 1000 H)

set_option exponentiation.threshold 700 in
theorem holds_of_checkOne (hf : ∀ i j, i < 80 → j < 80 → f i = f j → i = j) {db : Tr}
    {i H : Nat} (hdb : ∀ j < i, Holds f (db.get j)) (h : checkOne db i H = true) :
    Holds f (db.get i) := by
  by_contra hD
  unfold checkOne at h
  cases hs : start 64 (db.get i) (1 <<< 620) with
  | none =>
    rw [hs] at h
    exact Bool.false_ne_true h
  | some R =>
    have h620 : Good f (1 <<< 620) := by
      refine ⟨by rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self], fun k hk hb => ?_⟩
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      omega
    have := good_start hf 64 _ _ R h620 hD hs
    rw [hs] at h
    simp only [Option.elim_some, follow_sound hdb 1000 H R this] at h
    exact Bool.false_ne_true h

/-- Check the learnt clauses numbered `i`, `i + 1`, ... -/
noncomputable def checkFrom (db : Tr) (hs : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun H _ ih i => checkOne db i H && ih (i + 1)) hs

theorem holds_of_checkFrom (hf : ∀ i j, i < 80 → j < 80 → f i = f j → i = j) {db : Tr}
    (hs : List Nat) (i n : Nat) (hn : hs.length = n) (h : checkFrom db hs i = true)
    (hdb : ∀ j < i, Holds f (db.get j)) : ∀ j < i + n, Holds f (db.get j) := by
  subst hn
  induction hs generalizing i with
  | nil => simpa using hdb
  | cons H hs ih =>
    change (checkOne db i H && checkFrom db hs (i + 1)) = true at h
    rw [Bool.and_eq_true] at h
    have h1 := holds_of_checkOne hf hdb h.1
    have := ih (i + 1) h.2 fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hdb j hj
      · exact h1
    intro j hj
    exact this j (by rw [List.length_cons] at hj; omega)

/-! ## Input clauses -/

/-- The vertex numbered `i` is joined to `j`, and `f` puts `i` first. -/
def Arc (f : Nat → Nat) (i j : Nat) : Prop := adjN i j = true ∧ f i < f j

/-- The properties of the order of first occurrences that the refutation uses:
it separates the 80 vertices, vertex `1` (the word `012`) comes before its
neighbours, and the orientation from earlier to later has no shortcut. -/
structure Order (f : Nat → Nat) : Prop where
  inj : ∀ i j, i < 80 → j < 80 → f i = f j → i = j
  source : ∀ y, adjN 1 y = true → f 1 < f y
  semi : ∀ p : List Nat, p.IsChain (Arc f) → ∀ a b, p.head? = some a → p.getLast? = some b →
    adjN a b = true → p.Pairwise (fun x y => adjN x y = true)

/-- All pairs of entries are adjacent. -/
def cliqueB : List Nat → Bool
  | [] => true
  | a :: p => p.all (adjN a) && cliqueB p

/-- Successive literals share a vertex, so that they describe a walk. -/
def walkB : List Nat → Bool
  | k :: k' :: ks => Nat.beq (tl k) (hd k') && walkB (k' :: ks)
  | _ => true

/-- A clause is an input clause if it says that vertex `1` precedes a neighbour,
or if it forbids an increasing walk which closes up, or which is a shortcut. -/
def inputB (D : Nat) : Bool :=
  match lits D 64 with
  | [] => false
  | k :: ks =>
    let a := hd k
    let p := a :: (k :: ks).map tl
    let b := p.getLast (List.cons_ne_nil _ _)
    (k :: ks).all (fun k => Nat.blt k 620) &&
      ((ks.isEmpty && Nat.beq (tl k) 1) ||
        (walkB (k :: ks) && (Nat.beq a b || (adjN a b && !cliqueB p))))

theorem pairwise_of_cliqueB (p : List Nat) (h : p.Pairwise fun x y => adjN x y = true) :
    cliqueB p = true := by
  induction h with
  | nil => rfl
  | cons h _ ih => simpa [cliqueB, ih, List.all_eq_true] using h

theorem isChain_of_walkB {f : Nat → Nat} (ho : Order f) (ks : List Nat)
    (hlt : ∀ k ∈ ks, k < 620) (hw : walkB ks = true) (hv : ∀ k ∈ ks, ¬ val f k) (k : Nat)
    (ks' : List Nat) (e : ks = k :: ks') : (hd k :: ks.map tl).IsChain (Arc f) := by
  induction ks generalizing k ks' with
  | nil => simp at e
  | cons k₀ rest ih =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    have hk := hlt k₀ (by simp)
    have harc : Arc f (hd k₀) (tl k₀) := by
      have ht := val_total ho.inj hk (hv k₀ (by simp))
      obtain ⟨_, h1, h2, h3⟩ := ends_spec k₀ hk
      refine ⟨?_, ?_⟩
      · have := (ends_spec _ h3).1
        rwa [h1, h2] at this
      · have := ht.2
        rwa [h1, h2] at this
    cases rest with
    | nil => simpa using harc
    | cons k₁ rest' =>
      simp only [walkB, Bool.and_eq_true] at hw
      have he : tl k₀ = hd k₁ := Nat.eq_of_beq_eq_true hw.1
      have := ih (fun k hk => hlt k (List.mem_cons_of_mem _ hk)) hw.2
        (fun k hk => hv k (List.mem_cons_of_mem _ hk)) k₁ rest' rfl
      rw [← he] at this
      exact List.IsChain.cons_cons harc this

theorem holds_of_inputB {f : Nat → Nat} (ho : Order f) {D : Nat} (h : inputB D = true) :
    Holds f D := by
  by_contra hD
  have hv : ∀ k ∈ lits D 64, ¬ val f k := fun k hk hv => hD ⟨k, hk, hv⟩
  unfold inputB at h
  revert h hv
  cases lits D 64 with
  | nil => simp
  | cons k ks =>
    intro h hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
    obtain ⟨hlt, h | ⟨hw, hc⟩⟩ := h
    · have hk : k < 620 := by simpa using hlt k (by simp)
      have h1 : tl k = 1 := Nat.eq_of_beq_eq_true h.2
      have ha := (ends_spec k hk).1
      rw [h1] at ha
      exact hv k (by simp) ⟨hk, h1 ▸ ho.source _ ha⟩
    · have hchain := isChain_of_walkB ho (k :: ks) (fun k hk => by simpa using hlt k hk) hw hv
        k ks rfl
      have hlast : (hd k :: (k :: ks).map tl).getLast? =
          some ((hd k :: (k :: ks).map tl).getLast (List.cons_ne_nil _ _)) :=
        List.getLast?_eq_some_getLast _
      rcases hc with hc | ⟨hadj, hnc⟩
      · have hinc : (hd k :: (k :: ks).map tl).Pairwise (fun x y => f x < f y) := by
          have : IsTrans Nat (fun x y => f x < f y) := ⟨fun _ _ _ => Nat.lt_trans⟩
          exact List.isChain_iff_pairwise.1 (hchain.imp fun _ _ h => h.2)
        rw [Nat.eq_of_beq_eq_true hc] at hinc hlast
        have hmem : (hd k :: (k :: ks).map tl).getLast (List.cons_ne_nil _ _) ∈
            (k :: ks).map tl := by
          rw [List.getLast_cons (by simp)]
          exact List.getLast_mem _
        exact Nat.lt_irrefl _ ((List.pairwise_cons.1 hinc).1 _ hmem)
      · have := ho.semi _ hchain _ _ rfl hlast hadj
        rw [pairwise_of_cliqueB _ this] at hnc
        exact Bool.false_ne_true hnc

/-- Check the input clauses numbered `i`, `i + 1`, ..., `i + n - 1`. -/
noncomputable def checkIn (db : Tr) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih i => inputB (db.get i) && ih (i + 1)) n

theorem holds_of_checkIn {f : Nat → Nat} (ho : Order f) {db : Tr} (n i : Nat)
    (h : checkIn db n i = true) (hdb : ∀ j < i, Holds f (db.get j)) :
    ∀ j < i + n, Holds f (db.get j) := by
  induction n generalizing i with
  | zero => simpa using hdb
  | succ n ih =>
    change (inputB (db.get i) && checkIn db n (i + 1)) = true at h
    rw [Bool.and_eq_true] at h
    have := ih (i + 1) h.2 fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hdb j hj
      · exact holds_of_inputB ho h.1
    intro j hj
    exact this j (by omega)

end SimplifiedDeBruijn
