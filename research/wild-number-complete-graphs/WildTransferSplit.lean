import WildTransferBits

/-!
# A legal graph split from the support masks

The two masks partition the ordinary labels. A double supported on
one side and the root would occupy precisely a forbidden mask.
Doubles meeting both triples in two points use all four endpoints
away from the root and therefore contribute to the joint count.
-/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

private theorem split_labels : ∀ a ∈ splits, let b := 126 ^^^ a;
    (bits a).card = 3 ∧ (bits b).card = 3 ∧ Disjoint (bits a) (bits b) ∧
    1 ∉ bits a ∧ 1 ∉ bits b ∧ insert 1 (bits a ∪ bits b) = (64 :: vertices).toFinset ∧
    a + 1 < 128 ∧ b + 1 < 128 ∧ bits (a + 1) = insert 1 (bits a) ∧
    bits (b + 1) = insert 1 (bits b) := by
  decide +kernel

variable {V C : Type*} [DecidableEq V] [Fintype C] {F : Factorization V C}
    {z : V} {T : Finset V} {f : ℕ → V} {r : Row} {es : List ℕ}

/-- Every actual double occurs among the support masks. -/
private theorem represented (acc : Accounts F T f r es) {c : C} (hc : c ∈ F.doubles T) :
    ∃ e ∈ supports r es, decode f e = F.ends T c := by
  let p : Finset V → Bool := fun S => decide (S = F.ends T c)
  have empty : p ∅ = false := by
    have size := (mem_filter.mp hc).2
    have ne : ∅ ≠ F.ends T c := fun h => by rw [← h, card_empty] at size; contradiction
    simp [p, ne]
  have pos : 0 < ((F.doubles T).filter fun d => p (F.ends T d)).card :=
    card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, by simp [p]⟩⟩
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _
    (List.length_pos_iff.mp (pos.trans_le (acc p empty)))
  obtain ⟨h, eq⟩ := List.mem_filter.mp he
  exact ⟨e, h, of_decide_eq_true eq⟩

private theorem unblocked (nt : F.NoTriple T) (acc : Accounts F T f r es)
    {U : Finset V} (sub : U ⊆ T) (size : U.card = 4)
    (clear : ∀ e ∈ supports r es, decode f e ≠ U) : (F.doubles U).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  have base := (mem_filter.mp hc).2
  have closed : F.ends U c = U := eq_of_subset_of_card_le (filter_subset ..) (by omega)
  have incl : U ⊆ F.ends T c := by
    rw [← closed]
    intro u hu
    obtain ⟨h, hit⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨sub h, sub hit⟩
  have bound := card_le_card incl
  have := nt c
  have four : (F.ends T c).card = 4 := by omega
  obtain ⟨e, he, eq⟩ := represented acc (mem_filter.mpr ⟨mem_univ c, four⟩)
  exact clear e he (eq.trans (eq_of_subset_of_card_le incl (by omega)).symm)


private theorem label_one (inj : Set.InjOn f ↑(64 :: vertices).toFinset) (e : ℕ) :
    f 1 ∈ decode f e ↔ 1 ∈ bits e := by
  refine ⟨fun h => ?_, fun h => mem_image_of_mem f h⟩
  obtain ⟨i, hi, eq⟩ := mem_image.mp h
  have ident := inj (bits_subset e hi) (show 1 ∈ (64 :: vertices).toFinset by decide) eq
  exact ident ▸ hi

private theorem root_bound (inj : Set.InjOn f ↑(64 :: vertices).toFinset)
    (root : f 1 = z) (acc : Accounts F T f r es) :
    (rootedD F z T).card ≤ ((supports r es).filter fun e => e &&& 1 != 0).length := by
  have h := acc (fun S => decide (z ∈ S)) (by simp)
  have eq : (supports r es).filter (fun e => decide (z ∈ decode f e)) =
      (supports r es).filter (fun e => e &&& 1 != 0) := by
    refine List.filter_congr fun e _ => ?_
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, ← root, label_one inj]
    simp [bits, vertices]
  rw [eq] at h
  simpa only [rootedD, decide_eq_true_eq] using h

private theorem intersect (inj : Set.InjOn f ↑(64 :: vertices).toFinset) (e a : ℕ) :
    (decode f e ∩ decode f a).card = (bits (e &&& a)).card := by
  have both : Set.InjOn f (↑(bits e) ∪ ↑(bits a)) := by
    apply inj.mono
    exact Set.union_subset (bits_subset e) (bits_subset a)
  rw [decode, decode, ← image_inter_of_injOn _ _ both, bits_and]
  exact card_image_of_injOn (inj.mono ((inter_subset_left.trans (bits_subset e))))

private def across (z : V) (A B S : Finset V) : Bool :=
  decide (z ∉ S ∧ 2 ≤ (S ∩ A).card ∧ 2 ≤ (S ∩ B).card)

private theorem joint_mask (inj : Set.InjOn f ↑(64 :: vertices).toFinset) (root : f 1 = z)
    {e : ℕ} (small : e < 128) (a b : ℕ) :
    across z (decode f a) (decode f b) (decode f e) = joint a b e := by
  apply Bool.eq_iff_iff.mpr
  rw [across, decide_eq_true_eq, ← root, label_one inj, intersect inj, intersect inj]
  simp only [joint, Bool.and_eq_true, beq_iff_eq, bits_two (Nat.and_le_left.trans_lt small)]
  simp [bits, vertices, and_assoc]


private theorem joint_bound (inj : Set.InjOn f ↑(64 :: vertices).toFinset) (root : f 1 = z)
    (small : ∀ e ∈ supports r es, e < 128) (acc : Accounts F T f r es) {a b : ℕ}
    (sep : Disjoint (decode f a) (decode f b))
    (left : z ∉ decode f a) (right : z ∉ decode f b) :
    ((F.doubles T).filter fun c =>
      ((F.ends T c) ∩ decode f a).card = 2 ∧ ((F.ends T c) ∩ decode f b).card = 2).card ≤
      ((supports r es).filter (joint a b)).length := by
  let A := decode f a
  let B := decode f b
  have h := acc (across z A B) (by simp [across])
  have equality : (supports r es).filter (fun e => across z A B (decode f e)) =
      (supports r es).filter (joint a b) :=
    List.filter_congr fun e he => joint_mask inj root (small e he) a b
  rw [equality] at h
  refine le_trans (card_le_card ?_) h
  intro c hc
  obtain ⟨hd, ha, hb⟩ := mem_filter.mp hc
  have four := (mem_filter.mp hd).2
  have dis : Disjoint (F.ends T c ∩ A) (F.ends T c ∩ B) :=
    sep.mono inter_subset_right inter_subset_right
  have cover : (F.ends T c ∩ A) ∪ (F.ends T c ∩ B) = F.ends T c := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint dis, four, ha, hb]
  have away : z ∉ F.ends T c := by
    intro hz
    rcases mem_union.mp (cover.symm ▸ hz : z ∈ (F.ends T c ∩ A) ∪ (F.ends T c ∩ B)) with h | h
    · exact left (mem_inter.mp h).2
    exact right (mem_inter.mp h).2
  exact mem_filter.mpr ⟨hd, decide_eq_true ⟨away, ha.ge, hb.ge⟩⟩


private theorem win_lifts (inj : Set.InjOn f ↑(64 :: vertices).toFinset)
    (root : f 1 = z) (total : (64 :: vertices).toFinset.image f = T) (nt : F.NoTriple T)
    (small : ∀ e ∈ supports r es, e < 128) (acc : Accounts F T f r es) (win : Win r es) :
    GoodSplit F z T := by
  obtain ⟨a, ha, pass⟩ := win
  let b := 126 ^^^ a
  obtain ⟨left, right, sep, oneA, oneB, all, lowA, lowB, plusA, plusB⟩ := split_labels a ha
  obtain ⟨safe, score⟩ := pass
  have size (u) : (decode f u).card = (bits u).card :=
    card_image_of_injOn (inj.mono (bits_subset u))
  have apart : Disjoint (decode f a) (decode f b) := by
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i, hi, vi⟩ := mem_image.mp hv
    obtain ⟨j, hj, vj⟩ := mem_image.mp hv'
    have eq := inj (bits_subset a hi) (bits_subset b hj) (vi.trans vj.symm)
    exact disjoint_left.mp sep hi (eq.symm ▸ hj)
  have noA : z ∉ decode f a := by rw [← root, label_one inj]; exact oneA
  have noB : z ∉ decode f b := by rw [← root, label_one inj]; exact oneB
  have legal (u : ℕ) (three : (bits u).card = 3) (away : z ∉ decode f u)
      (low : u + 1 < 128) (plus : bits (u + 1) = insert 1 (bits u))
      (miss : ∀ e ∈ supports r es, e ≠ u + 1) :
      (F.doubles (insert z (decode f u))).card = 0 := by
    have side : decode f (u + 1) = insert z (decode f u) := by
      rw [decode, plus, image_insert, root]; rfl
    apply unblocked nt acc
    · rw [← side, ← total]
      exact image_subset_image (bits_subset _)
    · rw [card_insert_of_notMem away, size, three]
    intro e he eq
    exact miss e he ((decode_inj inj (small e he) low).mp (eq.trans side.symm))
  refine ⟨decode f a, decode f b, (size a).trans left, (size b).trans right, apart, ?_,
    legal a left noA lowA plusA (fun e he => (safe e he).1),
    legal b right noB lowB plusB (fun e he => (safe e he).2), ?_⟩
  · have eq : T = insert z (decode f a ∪ decode f b) := by
      rw [← total, ← all, image_insert, image_union, root]
      rfl
    rw [eq, erase_insert (by simp [noA, noB])]
  have bound := Nat.add_le_add (root_bound inj root acc)
    (Nat.mul_le_mul_left 3 (joint_bound inj root small acc apart noA noB))
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (bound.trans score) 36

/-- A winning assignment on the seven labels certifies an actual
legal split of score at most 46. -/
theorem wins_split {U : Finset V} {d : ℕ} {a b : C} {x : V}
    (m : Model F z U d r f a b) (out : x ∉ U) (nt : F.NoTriple (insert x U))
    (ad : Admissible r es) (acc : Accounts F (insert x U) (lab f x) r es) (win : Win r es) :
    GoodSplit F z (insert x U) := by
  have inj := lab_inj m.inj (show x ∉ vertices.toFinset.image f by rwa [m.image])
  have total := (lab_image f x).trans (congrArg (insert x) m.image)
  have root : lab f x 1 = z := by simp [lab, m.root]
  exact win_lifts inj root total nt (supports_lt m.standard ad) acc win

end WildFour.Factorization.Rooted.Transfer
