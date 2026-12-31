import WildExchangeCuts

/-!
# Thirteen repairs with the same new failure

This example starts from the one-cut example of PR #3155, with changes of
colours on alternating cycles and a repartition of three matchings. Read
the rows from the low end, six bits per mate, starting with vertex zero.
The root is 33. See two-exchange.md for the independent graph check.
-/

namespace WildExchange.Example
open Finset WildFour

private def row (c : Fin 33) : ℕ :=
  match c.val with
  |  0 => 0x05e6e06987dd25c4524023d65d54cb28838d64c0c40061d4845
  |  1 => 0x00775c7de69b49434e4d85592422965c110f44380518b210321
  |  2 => 0x8211c829350d2cc4093db70401754569865d59e7c3392181091
  |  3 => 0x50b20a1c41965c365a06100914f40230d81e49f75b45c60e553
  |  4 => 0x54538c4144cf59109985c6c361d69f01e2442c720180a49718d
  |  5 => 0x4d22872060c555601864b8603c444c04e51f09d79c6906c9357
  |  6 => 0x3da2593033a07845455d209434185b45d1c87ca2c0598713406
  |  7 => 0x7114d01a105434810b25a7cc81e38f65258355815d1d72806c2
  |  8 => 0x74830085108428504718334f70b4894df4193a059561a51b5de
  |  9 => 0x08f4416c574e61918d20724a7c381a5840124d551770c42178b
  | 10 => 0x19755a0802de0d28137cc5983873513d46c510142128965d21c
  | 11 => 0x34041171d11805a1c830918b79f1438554825165d33db38a660
  | 12 => 0x29f8153971d131371479660668921d2d936140f6d2081005103
  | 13 => 0x5ce10d4cf49045584160575b65a7207820c928018751f2cc588
  | 14 => 0x6540525953cb84a31d7201de2056c40d76980114c240e3467c9
  | 15 => 0x15349d7965c720e6dc0d181f50a2d82463d035968c842544001
  | 16 => 0x39561424d0061df20381e41149312170a08c75765a04f58b15b
  | 17 => 0x4433c501960971b4d00865cd8567c748b30168439478881529d
  | 18 => 0x11864b34e1437e059745350154c01c7507861c224a6e168848f
  | 19 => 0x60459704831252179f2d915a2802461db5513dc34e4e0083750
  | 20 => 0x7965e154b24c18f7e074d0420ce61051a7006c51192074524ca
  | 21 => 0x0d90025c955380174a6c46902d21c818545670e3cd31485e61f
  | 22 => 0x7c185b48a7824cd3cc38865d1c65d561615c0d44502c025a804
  | 23 => 0x4862c91472151176026812a14110cd3807d379b7207593d650c
  | 24 => 0x25c15662028101d2de34e3071880945535db8504917c310f699
  | 25 => 0x6890c63c142108b28414044e4db75220761780d31e5567d9714
  | 26 => 0x6dd70e81f84a4065111170c559905e08921a30b0184954cd3c7
  | 27 => 0x1c279f2da65c6c948051521730d18a41174e61384f1050600d6
  | 28 => 0x40a69810c35f15e0d558f4930a15006dc1a020904b65d5d11ce
  | 29 => 0x58c3435124573d06a101d11c6d86417e028b146088253787395
  | 30 => 0x2cd18464258874725b29038005431380f8555da61f0de15c452
  | 31 => 0x31008f0db7196803861ca2c81207971614d405255635175f258
  | 32 => 0x21b51345080038214f49f79575c5991030471a12895cd3182da
  | _ => 0

private def partner (c : Fin 33) (x : Fin 34) : Fin 34 :=
  ⟨((row c >>> (6 * x.val)) % 64) % 34, Nat.mod_lt _ (by decide)⟩

private theorem matching : ∀ c x, partner c x ≠ x ∧ partner c (partner c x) = x := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem distinct : ∀ x c d, partner c x = partner d x → c = d := by
  decide +kernel

private theorem covered (x y : Fin 34) (h : x ≠ y) : ∃ c, partner c x = y := by
  let f : Fin 33 → {z : Fin 34 // z ≠ x} := fun c => ⟨partner c x, (matching c x).1⟩
  have inj : Function.Injective f := fun c d hd => distinct x c d (congrArg Subtype.val hd)
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [Ne, Fintype.card_subtype_compl]⟩).2
  obtain ⟨c, hc⟩ := surj ⟨y, h.symm⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- The palette of the example. -/
noncomputable def palette : Factorization (Fin 34) (Fin 33) where
  colour x y := if h : x ≠ y then (covered x y h).choose else 0
  symm := by
    intro x y
    by_cases h : x = y
    · subst y
      rfl
    have hr : y ≠ x := Ne.symm h
    rw [dite_eq_left h, dite_eq_left hr]
    exact distinct x _ _ ((covered x y h).choose_spec.trans
      ((congrArg (partner _) (covered y x hr).choose_spec.symm).trans
        (matching _ y).2).symm)
  mate := partner
  ne c x := (matching c x).1
  edge c x y h := by
    rw [dite_eq_left h]
    exact ⟨fun e => e ▸ (covered x y h).choose_spec,
      fun e => distinct x _ _ ((covered x y h).choose_spec.trans e.symm)⟩

private def pos (n : ℕ) : Port :=
  (⟨n / 3 % 11, Nat.mod_lt _ (by decide)⟩, ⟨n % 3, Nat.mod_lt _ (by decide)⟩)

/-- Consecutive triples in increasing order. -/
def start : Layout (Fin 34) where
  toFun
    | none => 33
    | some (b, i) => ⟨3 * b.val + i.val, by omega⟩
  invFun x := if x.val = 33 then none else some (pos x.val)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def move (x y : ℕ) : Move := (pos x, pos y)

private def paths : List (Move × Move) :=
  [(move 0 18, move 8 19),
   (move 0 21, move 1 3),
   (move 0 28, move 1 6),
   (move 0 31, move 1 11),
   (move 1 9, move 2 27),
   (move 1 24, move 0 21),
   (move 3 18, move 0 5),
   (move 3 21, move 1 26),
   (move 3 28, move 0 4),
   (move 3 31, move 2 4),
   (move 4 8, move 5 29),
   (move 4 9, move 0 11),
   (move 4 24, move 3 18)]

private def first : List Move := paths.map Prod.fst

private noncomputable def failed (P : Layout (Fin 34)) :=
  (List.finRange 33).filter (failedTest palette P)

private theorem reads (P : Layout (Fin 34)) : bad palette P = (failed P).toFinset := by
  ext c
  simp [mem_bad, failed, failedTest_iff]

theorem initial : bad palette start = {12} := by
  have h : failed start = [12] := by decide +kernel
  rw [reads, h]
  simp

-- For the moves outside the list, check just two distinct failed colours.
-- For each x in 0,...,5 read one twelve-bit entry per y in 6,...,32
-- from the low end. Each of the two six-bit fields names a colour.
private def witnesses (x : ℕ) : ℕ :=
  match x with
  | 0 => 0x10200048950400048044538480674424200024075b00074e4865cb75b5062c940d58b1404806c56cb
  | 1 => 0x5c11807565c71c674b74128000081f6d73413403837d46461416cd81c7c92802896c40001c3247386
  | 2 => 0x78b34064560f2481414895c064d7051844cb5cf2c15847c34c46d264b6040404816d774f7db381797
  | 3 => 0x1020004093c400048a5455047c61c424200028975b00075c28640b75b8062c95532c818534a6c52c0
  | 4 => 0x5c17c674f5c258679d74170b0007da45034140d5c35523c624144d70224554d242707000000240184
  | 5 => 0x70b3403c57133471c54890804cd3853443cb5d52c61027cf54448e2c33c44808125c27d87c77155c7
  | _ => 0

private def sample (s : Move) (offset : ℕ) : Fin 33 :=
  let x := 3 * s.1.1.val + s.1.2.val
  let y := 3 * s.2.1.val + s.2.2.val
  ⟨((witnesses x >>> (12 * (y-6) + offset)) % 64) % 33, Nat.mod_lt _ (by decide)⟩

private def two (s : Move) : Prop :=
  sample s 0 ≠ sample s 6 ∧
    failedTest palette (change start s) (sample s 0) = true ∧
    failedTest palette (change start s) (sample s 6) = true

private noncomputable instance (s : Move) : Decidable (two s) := by
  unfold two
  infer_instance

private def line (a : Block) (i : Fin 3) : Prop :=
  ∀ b : Block, 2 ≤ b.val → ∀ j : Fin 3,
    let s : Move := ((a, i), (b, j))
    if s ∈ first then failed (change start s) = [3] else two s

private noncomputable instance (a : Block) (i : Fin 3) : Decidable (line a i) := by
  unfold line
  infer_instance

-- Separate reductions keep kernel memory bounded.
private theorem l00 : line 0 0 := by decide +kernel
private theorem l01 : line 0 1 := by decide +kernel
private theorem l02 : line 0 2 := by decide +kernel
private theorem l10 : line 1 0 := by decide +kernel
private theorem l11 : line 1 1 := by decide +kernel
private theorem l12 : line 1 2 := by decide +kernel

private theorem crossing (a b : Block) (ha : a.val < 2) (hb : 2 ≤ b.val)
    (i j : Fin 3) :
    let s : Move := ((a, i), (b, j))
    if s ∈ first then failed (change start s) = [3] else two s := by
  have hh : line a i := by
    have ah : ∀ x : Block, x.val < 2 → x = 0 ∨ x = 1 := by decide +kernel
    have ih : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide +kernel
    rcases ah a ha with rfl | rfl <;> rcases ih i with rfl | rfl | rfl <;>
      first | exact l00 | exact l01 | exact l02 | exact l10 | exact l11 | exact l12
  exact hh b hb j

set_option maxHeartbeats 4000000 in
private theorem finishes : ∀ z ∈ paths,
    Separate z.1 z.2 ∧ z.2.1.1 < z.2.2.1 ∧ failed (change (change start z.1) z.2) = [] := by
  have h : (paths.all fun z =>
      decide (z.2.1 ≠ z.1.1 ∧ z.2.2 ≠ z.1.2 ∧ z.2.1 ≠ z.1.2 ∧ z.2.2 ≠ z.1.1 ∧
        (z.2.1.1 ≠ z.1.1.1 ∨ z.2.2.1 ≠ z.1.2.1) ∧ z.2.1.1 < z.2.2.1 ∧
        failed (change (change start z.1) z.2) = [])) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq, Separate, and_assoc] using h

private theorem first_cut : ∀ s ∈ first, s ∈ cross {0, 1} := by
  have h : (first.all fun s => decide (s.1.1.val < 2 ∧ 2 ≤ s.2.1.val)) = true := by
    decide +kernel
  intro s hs
  obtain ⟨a, b⟩ := of_decide_eq_true (List.all_eq_true.mp h s hs)
  simp only [cross, mem_product, mem_insert, mem_singleton, mem_univ, mem_sdiff, true_and,
    and_true, Fin.ext_iff]
  omega

private theorem alternatives (s : Move) (hs : s ∈ cross {0, 1}) :
    if s ∈ first then after palette start s = {3} else 2 ≤ (after palette start s).card := by
  simp only [cross, mem_product, mem_insert, mem_singleton, mem_univ, mem_sdiff, true_and,
    and_true, Fin.ext_iff] at hs
  have h := crossing s.1.1 s.2.1 (by omega) (by omega) s.1.2 s.2.2
  change (if s ∈ first then failed (change start s) = [3]
          else two s) at h
  unfold after
  by_cases h₀ : s ∈ first
  · rw [ite_eq_left h₀] at h ⊢
    rw [reads, h]
    simp
  · rw [ite_eq_right h₀] at h ⊢
    obtain ⟨ne, h₀, h₁⟩ := h
    exact one_lt_card.mpr ⟨_, (mem_bad _ _ _).mpr ((failedTest_iff _ _ _).mp h₀),
      _, (mem_bad _ _ _).mpr ((failedTest_iff _ _ _).mp h₁), ne⟩

private theorem first_moves :
    cheap (repairs palette start 12 {0, 1}) (after palette start) = first.toFinset := by
  ext s
  simp only [cheap, repairs, mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hc, _⟩, he⟩
    by_contra hn
    have ha := alternatives s hc
    rw [ite_eq_right hn] at ha
    omega
  · intro h
    have hc := first_cut s h
    have ha := alternatives s hc
    rw [ite_eq_left h] at ha
    simp [hc, ha]

/-- No crossing move wins. Exactly thirteen cost one, all break colour
three and all admit a separate winning second exchange. -/
theorem thirteen :
    let R := repairs palette start 12 {0, 1}
    let A := cheap R (after palette start)
    (∀ s ∈ R, (after palette start s).Nonempty) ∧ A.card = 13 ∧
      ∀ s ∈ A, after palette start s = {3} ∧ ∃ t, Separate s t ∧ t.1.1 < t.2.1 ∧
        bad palette (change (change start s) t) = ∅ := by
  have eq := first_moves
  dsimp only
  rw [eq]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have ha := alternatives s (repaired hs).1
    split at ha
    · rw [ha]
      exact singleton_nonempty _
    · exact card_pos.mp (by omega)
  · rw [List.toFinset_card_of_nodup (by decide +kernel : first.Nodup)]
    decide +kernel
  · intro s hs
    have h := List.mem_toFinset.mp hs
    have ha := alternatives s (first_cut _ h)
    rw [ite_eq_left h] at ha
    obtain ⟨⟨u,t⟩, ht, rfl⟩ := List.mem_map.mp h
    obtain ⟨sep, lt, win⟩ := finishes _ ht
    refine ⟨ha, t, sep, lt, ?_⟩
    rw [reads, win]
    rfl

private def smallSide : Finset (Option Block) := {some 0, some 1}

private theorem stays (a b : Block) (sameSide : a.val < 2 ↔ b.val < 2) (i j : Fin 3) :
    12 ∈ after palette start ((a, i), (b, j)) := by
  have closed : ∀ p : Option Port, p.map Prod.fst ∈ smallSide →
      (start.symm (palette.mate 12 (start p))).map Prod.fst ∈ smallSide := by
    decide +kernel
  let τ := Equiv.swap (some (a, i)) (some (b, j))
  have stable (p : Option Port) (hp : p.map Prod.fst ∈ smallSide) :
      (τ p).map Prod.fst ∈ smallSide := by
    unfold τ
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · subst p
      simp only [smallSide, Option.map_some, mem_insert, mem_singleton, Option.some.injEq,
        Fin.ext_iff] at hp ⊢
      omega
    · subst p
      simp only [smallSide, Option.map_some, mem_insert, mem_singleton, Option.some.injEq,
        Fin.ext_iff] at hp ⊢
      omega
    · exact hp
  apply (mem_bad _ _ _).mpr
  refine ⟨smallSide, by decide +kernel, by decide +kernel, fun p hp => ?_⟩
  rw [change, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.trans_apply]
  exact stable _ (closed _ (stable p hp))

/-- A win really needs at least two exchanges from this layout. -/
theorem no_single (s : Move) : (after palette start s).Nonempty := by
  have hc (t : Move) (a : t.1.1.val < 2) (b : 2 ≤ t.2.1.val) :
      (after palette start t).Nonempty := by
    have h := alternatives t (by
      simp only [cross, mem_product, mem_insert, mem_singleton, mem_univ, mem_sdiff,
        true_and, and_true, Fin.ext_iff]
      omega)
    split at h
    · rw [h]
      exact singleton_nonempty _
    · exact card_pos.mp (by omega)
  obtain ⟨⟨a, i⟩, b, j⟩ := s
  by_cases sameSide : a.val < 2 ↔ b.val < 2
  · exact ⟨12, stays a b sameSide i j⟩
  by_cases small : a.val < 2
  · exact hc _ small (by change 2 ≤ b.val; omega)
  have h := hc ((b, j), (a, i)) (by change b.val < 2; omega) (by change 2 ≤ a.val; omega)
  simpa only [after, change, Equiv.swap_comm (some (b,j)) (some (a,i))] using h

private def fromBlock (b : Block) : List Port := (List.finRange 3).map (Prod.mk b)

private def ordinary : List Port := (List.finRange 11).flatMap fromBlock

private theorem mem_ordinary : ∀ p, p ∈ ordinary := by decide +kernel

private def allowed (s t : Move) : Bool :=
  decide (t.1 ≠ s.1 ∧ t.2 ≠ s.2 ∧ t.1 ≠ s.2 ∧ t.2 ≠ s.1 ∧
    (t.1.1 ≠ s.1.1 ∨ t.2.1 ≠ s.2.1) ∧ t.1.1 < t.2.1)

private noncomputable def listWins (s : Move) :=
  (List.finRange 11).flatMap fun b =>
    winning (change start s) palette ((fromBlock b ×ˢ ordinary).filter (allowed s))

private noncomputable def tally (s : Move) := (listWins s).length

/-- Put the smaller block first, so each exchange is counted once. -/
noncomputable def continuations (s : Move) : Finset Move := by
  classical
  exact univ.filter fun t => Separate s t ∧ t.1.1 < t.2.1 ∧
    bad palette (change (change start s) t) = ∅

private theorem tally_eq (s : Move) : (continuations s).card = tally s := by
  let win (t : Move) := decide (bad palette (change (change start s) t) = ∅)
  have e : listWins s = ((ordinary ×ˢ ordinary).filter (allowed s)).filter win := by
    simp only [listWins, winning_spec, SProd.sprod, List.product, ordinary, List.flatMap_assoc,
      List.filter_flatMap, win]
  have h : (listWins s).Nodup := by
    have u : ordinary.Nodup := by decide +kernel
    rw [e]
    exact ((u.product u).filter _).filter _
  have eq : continuations s = (listWins s).toFinset := by
    ext t
    obtain ⟨u,v⟩ := t
    simp only [e, continuations, mem_filter, mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, List.mem_product, mem_ordinary, allowed, win,
      decide_eq_true_eq, Separate, and_assoc]
  rw [eq, List.toFinset_card_of_nodup h]
  rfl

-- Split each first exchange into two kernel reductions. No
-- cardinality depends on the choice of this partition.
private def firstBlocks := (List.finRange 11).take 3
private def lastBlocks := (List.finRange 11).drop 3

private noncomputable def part (s : Move) (bs : List Block) :=
  (bs.flatMap fun b =>
    winning (change start s) palette ((fromBlock b ×ˢ ordinary).filter (allowed s))).length

private theorem split_count (s : Move) :
    tally s = part s firstBlocks + part s lastBlocks := by
  unfold tally listWins part
  rw [← List.length_append, ← List.flatMap_append, firstBlocks, lastBlocks, List.take_append_drop]

set_option maxHeartbeats 5000000
private theorem left1 : part (move 0 18) firstBlocks = 1 := by decide +kernel
private theorem right1 : part (move 0 18) lastBlocks = 10 := by decide +kernel
private theorem left2 : part (move 0 21) firstBlocks = 9 := by decide +kernel
private theorem right2 : part (move 0 21) lastBlocks = 15 := by decide +kernel
private theorem left3 : part (move 0 28) firstBlocks = 19 := by decide +kernel
private theorem right3 : part (move 0 28) lastBlocks = 41 := by decide +kernel
private theorem left4 : part (move 0 31) firstBlocks = 14 := by decide +kernel
private theorem right4 : part (move 0 31) lastBlocks = 40 := by decide +kernel
private theorem left5 : part (move 1 9) firstBlocks = 7 := by decide +kernel
private theorem right5 : part (move 1 9) lastBlocks = 24 := by decide +kernel
private theorem left6 : part (move 1 24) firstBlocks = 10 := by decide +kernel
private theorem right6 : part (move 1 24) lastBlocks = 21 := by decide +kernel
private theorem left7 : part (move 3 18) firstBlocks = 28 := by decide +kernel
private theorem right7 : part (move 3 18) lastBlocks = 34 := by decide +kernel
private theorem left8 : part (move 3 21) firstBlocks = 10 := by decide +kernel
private theorem right8 : part (move 3 21) lastBlocks = 23 := by decide +kernel
private theorem left9 : part (move 3 28) firstBlocks = 10 := by decide +kernel
private theorem right9 : part (move 3 28) lastBlocks = 20 := by decide +kernel
private theorem left10 : part (move 3 31) firstBlocks = 21 := by decide +kernel
private theorem right10 : part (move 3 31) lastBlocks = 29 := by decide +kernel
private theorem left11 : part (move 4 8) firstBlocks = 13 := by decide +kernel
private theorem right11 : part (move 4 8) lastBlocks = 21 := by decide +kernel
private theorem left12 : part (move 4 9) firstBlocks = 26 := by decide +kernel
private theorem right12 : part (move 4 9) lastBlocks = 36 := by decide +kernel
private theorem left13 : part (move 4 24) firstBlocks = 10 := by decide +kernel
private theorem right13 : part (move 4 24) lastBlocks = 20 := by decide +kernel

private theorem tally1 : tally (move 0 18) = 11 := by rw [split_count, left1, right1]
private theorem tally2 : tally (move 0 21) = 24 := by rw [split_count, left2, right2]
private theorem tally3 : tally (move 0 28) = 60 := by rw [split_count, left3, right3]
private theorem tally4 : tally (move 0 31) = 54 := by rw [split_count, left4, right4]
private theorem tally5 : tally (move 1 9) = 31 := by rw [split_count, left5, right5]
private theorem tally6 : tally (move 1 24) = 31 := by rw [split_count, left6, right6]
private theorem tally7 : tally (move 3 18) = 62 := by rw [split_count, left7, right7]
private theorem tally8 : tally (move 3 21) = 33 := by rw [split_count, left8, right8]
private theorem tally9 : tally (move 3 28) = 30 := by rw [split_count, left9, right9]
private theorem tally10 : tally (move 3 31) = 50 := by rw [split_count, left10, right10]
private theorem tally11 : tally (move 4 8) = 34 := by rw [split_count, left11, right11]
private theorem tally12 : tally (move 4 9) = 62 := by rw [split_count, left12, right12]
private theorem tally13 : tally (move 4 24) = 30 := by rw [split_count, left13, right13]

private theorem totals : first.map tally =
    [11,24,60,54,31,31,62,33,30,50,34,62,30] := by
  simp only [first, paths, List.map_cons, List.map_nil,
    tally1, tally2, tally3, tally4, tally5, tally6, tally7, tally8, tally9, tally10, tally11, tally12, tally13]

/-- Every one of the thirteen first moves has at least eleven winning
continuations. There are exactly 512 eligible ordered pairs. -/
theorem paths_count :
    let A := cheap (repairs palette start 12 {0, 1}) (after palette start)
    (∑ s ∈ A, (continuations s).card) = 512 ∧
      ∀ s ∈ A, 11 ≤ (continuations s).card := by
  have nodup : first.Nodup := by decide +kernel
  dsimp only
  simp only [tally_eq, first_moves, List.sum_toFinset tally nodup, totals, List.mem_toFinset]
  constructor
  · decide
  · intro s hs
    have bound : ∀ v ∈ first.map tally, 11 ≤ v := by rw [totals]; decide
    exact bound _ (List.mem_map_of_mem hs)

end WildExchange.Example
