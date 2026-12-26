import Init

/-!
# Completeness of the ordered pair search at score 45

Given the two blank-use flags of each retained star and a mask of allowed
colours for each pair, the search cannot reject a properly coloured six.
There is no assumption of independence between the joining edges.
-/

namespace WildPair

structure Table where
  a : Nat → Bool
  b : Nat → Bool
  mask : Nat → Nat → Nat

def Table.blanks (p : Table) (u : Nat) := (p.a u).toNat + (p.b u).toNat

def uses (f : Nat → Bool) (xs : List Nat) := (xs.filter f).length

/-- The colours at each centre are pairwise distinct and lie in their masks.
Symmetry of the actual joining colours is not needed. -/
structure Proper (p : Table) (colour : Nat → Nat → Nat) (s : List Nat) : Prop where
  allowed : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (p.mask u v).testBit (colour u v)
  unique : ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, u ≠ v → u ≠ w →
    colour u v = colour u w → v = w

def consistent (p : Table) (s : List Nat) : Bool :=
  s.all fun u => s.all fun v =>
    let m := p.mask u v
    if u != v && m != 0 && m &&& (m - 1) == 0 then
      s.all fun w => u == w || v == w || m != p.mask u w
    else true

private theorem consistent_of_proper {p : Table} {colour : Nat → Nat → Nat}
    {xs s : List Nat} (good : Proper p colour s) (sub : xs ⊆ s) :
    consistent p xs = true := by
  simp only [consistent, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  intro u hu v hv
  split
  · rename_i h
    obtain ⟨⟨hne, hpos⟩, hsingle⟩ := h
    obtain ⟨i, hi⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hpos).mp hsingle
    apply List.all_eq_true.mpr
    intro w hw
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    by_cases huw : u = w
    · exact Or.inl (Or.inl huw)
    by_cases eq : p.mask u v = p.mask u w
    · have vbit := good.allowed u (sub hu) v (sub hv) hne
      have wbit := good.allowed u (sub hu) w (sub hw) huw
      rw [← eq] at wbit
      simp only [hi, Nat.testBit_two_pow, decide_eq_true_eq] at vbit wbit
      exact Or.inl (Or.inr (good.unique u (sub hu) v (sub hv) w (sub hw)
        hne huw (vbit.symm.trans wbit)))
    · exact Or.inr eq
  · rfl

/-- Input order is nonincreasing in the number of blanks. A skip recurses
on the tail. A take filters the tail against the new star. Fuel bounds the
remaining candidate length, so it can decrease on both branches. -/
def possible (p : Table) : Nat → Nat → Nat → Nat → List Nat → List Nat → Bool
  | _, 0, a, b, _, _ => a == 0 && b == 0
  | 0, _ + 1, _, _, _, _ => false
  | _ + 1, _ + 1, _, _, _, [] => false
  | fuel + 1, k + 1, a, b, s, u :: xs =>
    if a > k + 1 || b > k + 1 || k > xs.length || a + b > (k + 1) * p.blanks u
    then false
    else (consistent p (u :: s) &&
      possible p fuel k (a - (p.a u).toNat) (b - (p.b u).toNat) (u :: s)
        (xs.filter fun v => p.mask u v != 0)) ||
      possible p fuel (k + 1) a b s xs

def rank (p : Table) (u v : Nat) := decide (p.blanks v ≤ p.blanks u)

def search (p : Table) (n : Nat) :=
  let order := (List.range n).mergeSort (rank p)
  possible p order.length 6 2 2 [] order

private theorem uses_cons (f : Nat → Bool) (u : Nat) (xs : List Nat) :
    uses f (u :: xs) = (f u).toNat + uses f xs := by
  cases h : f u <;> simp [uses, h, Nat.add_comm]

private theorem combined (p : Table) {xs : List Nat} {m : Nat}
    (upper : ∀ u ∈ xs, p.blanks u ≤ m) :
    uses p.a xs + uses p.b xs ≤ xs.length * m := by
  induction xs with
  | nil => simp [uses]
  | cons u xs ih =>
    have head := upper u (by simp)
    have tail := ih (fun v hv => upper v (List.mem_cons_of_mem _ hv))
    rw [uses_cons, uses_cons, List.length_cons, Nat.succ_mul]
    unfold Table.blanks at head
    omega

def Ordered (p : Table) (xs : List Nat) :=
  xs.Pairwise (fun u v => p.blanks v ≤ p.blanks u)

private theorem complete {p : Table} {colour : Nat → Nat → Nat} {all : List Nat}
    (good : Proper p colour all)
    {fuel k a b : Nat} {s xs ys : List Nat} (enough : xs.length ≤ fuel)
    (sorted : Ordered p xs) (taken : s ⊆ all) (remaining : ys ⊆ all)
    (sub : ys.Sublist xs) (distinct : ys.Nodup) (len : ys.length = k)
    (ha : a ≤ uses p.a ys) (hb : b ≤ uses p.b ys) :
    possible p fuel k a b s xs = true := by
  induction fuel generalizing k a b s xs ys with
  | zero =>
    have := sub.length_le
    have hk : k = 0 := by omega
    rw [hk]
    unfold uses at ha hb
    have := List.length_filter_le p.a ys
    have := List.length_filter_le p.b ys
    simp [possible, show a = 0 by omega, show b = 0 by omega]
  | succ fuel ih =>
    cases k with
    | zero =>
      have := List.length_filter_le p.a ys
      have := List.length_filter_le p.b ys
      unfold uses at ha hb
      simp [possible, show a = 0 by omega, show b = 0 by omega]
    | succ k =>
      have hlen := sub.length_le
      cases xs with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons u xs =>
        have ⟨head, tail⟩ := List.pairwise_cons.mp sorted
        have hsum := combined p (xs := ys) (m := p.blanks u) (by
          intro v hv
          rcases List.mem_cons.mp (sub.subset hv) with rfl | hm
          · exact Nat.le_refl _
          · exact head _ hm)
        rw [len] at hsum
        have upperA : uses p.a ys ≤ ys.length := List.length_filter_le _ _
        have upperB : uses p.b ys ≤ ys.length := List.length_filter_le _ _
        simp only [List.length_cons] at hlen enough
        rw [possible, ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega),
          Bool.or_eq_true]
        cases sub with
        | cons _ rest =>
          exact Or.inr (ih (by omega) tail taken remaining rest distinct len ha hb)
        | cons_cons _ rest =>
          rename_i zs
          have hu := remaining (List.mem_cons_self ..)
          have rem : zs ⊆ all := fun _ hv => remaining (List.mem_cons_of_mem _ hv)
          have sel : u :: s ⊆ all := by
            intro v hv
            rcases List.mem_cons.mp hv with rfl | h
            · exact hu
            · exact taken h
          obtain ⟨fresh, nd⟩ := List.nodup_cons.mp distinct
          have keep : (zs.filter fun v => p.mask u v != 0) = zs := by
            apply List.filter_eq_self.mpr
            intro v hv
            have bit := good.allowed u hu v (rem hv) (by rintro rfl; contradiction)
            apply bne_iff_ne.mpr
            intro e
            simp [e] at bit
          have next := rest.filter (fun v => p.mask u v != 0)
          rw [keep] at next
          rw [uses_cons] at ha hb
          simp only [List.length_cons] at len
          apply Or.inl
          rw [Bool.and_eq_true]
          refine ⟨consistent_of_proper good sel,
            ih ?_ (List.Pairwise.sublist List.filter_sublist tail) sel rem next nd
              (by omega) (by omega) (by omega)⟩
          exact Nat.le_trans (List.length_filter_le _ _) (by omega)

/-- A negative search excludes any six distinct indices below n, in any
order, even if the masks overestimate the available joining colours. -/
theorem excludesSix {p : Table} {n : Nat} {six : List Nat}
    (excluded : search p n = false) (chosen : ∀ u ∈ six, u < n)
    (distinct : six.Nodup) (size : six.length = 6)
    (ha : 2 ≤ uses p.a six) (hb : 2 ≤ uses p.b six) (colour : Nat → Nat → Nat) :
    ¬ Proper p colour six := by
  intro good
  let order := (List.range n).mergeSort (rank p)
  have sorted : Ordered p order := by
    have h := List.pairwise_mergeSort (le := rank p)
      (by intros; simp only [rank, decide_eq_true_eq] at *; omega)
      (by intros; simp only [rank, Bool.or_eq_true, decide_eq_true_eq]; omega)
      (List.range n)
    exact h.imp (fun h => of_decide_eq_true h)
  have perm : order.Perm (List.range n) := List.mergeSort_perm _ _
  let xs := order.filter (fun u => u ∈ six)
  have sub : xs.Sublist order := List.filter_sublist
  have nd := (perm.symm.nodup List.nodup_range).sublist sub
  have eq : xs.Perm six := by
    apply (List.perm_ext_iff_of_nodup nd distinct).mpr
    intro u
    simp only [xs, List.mem_filter, decide_eq_true_eq, perm.mem_iff, List.mem_range]
    exact ⟨And.right, fun h => ⟨chosen u h, h⟩⟩
  have h : search p n = true :=
    complete good (Nat.le_refl _) sorted (List.nil_subset _) eq.subset sub nd
      (eq.length_eq.trans size)
      (by unfold uses at *; rw [(eq.filter p.a).length_eq]; exact ha)
      (by unfold uses at *; rw [(eq.filter p.b).length_eq]; exact hb)
  rw [excluded] at h
  contradiction

end WildPair
