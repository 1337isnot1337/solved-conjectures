import Conjectures.NonpowerWordRegions

/-! Consecutive arcs and bins of whole cycles. A partition with at most one
exception per block supplies both the geometric test and the phase budget. -/

namespace FerayNonpower

open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {W : Perm V} {s t : Finset V} {k : ℕ}

def ClosedBlock (W : Perm V) (s : Finset V) : Prop := ∀ z ∈ s, W z ∈ s

def arc (W : Perm V) (x : V) (d : ℕ) : Finset V :=
  (range d).image (fun i => (W ^ i) x)

theorem mem_arc {z x : V} {d : ℕ} :
    z ∈ arc W x d ↔ ∃ i < d, (W ^ i) x = z := by
  simp only [arc, mem_image, mem_range]

theorem arc_card_le (W : Perm V) (x : V) (d : ℕ) : (arc W x d).card ≤ d :=
  card_image_le.trans_eq (card_range _)

theorem arc_add (W : Perm V) (x : V) (a b : ℕ) :
    arc W x (a + b) = arc W x a ∪ arc W ((W ^ a) x) b := by
  ext z
  simp only [mem_arc,mem_union]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases h : i < a
    · exact Or.inl ⟨i,h,rfl⟩
    · exact Or.inr ⟨i-a, by omega, by rw [← mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]⟩
  · rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨i,by omega,rfl⟩
    · exact ⟨j+a,by omega,by rw [pow_add, mul_apply]⟩

def exits (W : Perm V) (s : Finset V) : Finset V := s.filter fun z => W z ∉ s

theorem arc_exits (W : Perm V) (x : V) (d : ℕ) : (exits W (arc W x d)).card ≤ 1 := by
  have last (z : V) (hz : z ∈ exits W (arc W x d)) : z = (W ^ (d - 1)) x := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp h1
    have he : ¬ i + 1 < d := fun h => h2 (mem_arc.mpr ⟨i+1,h,by rw [pow_succ', mul_apply]⟩)
    rw [show d - 1 = i by omega]
  exact card_le_one.mpr fun a ha b hb => (last a ha).trans (last b hb).symm

theorem arc_connected (W P : Perm V) (x : V) (d : ℕ)
    (h : ∀ z ∈ arc W x d, P z = W z) (y z : V) (hy : y ∈ arc W x d) (hz : z ∈ arc W x d) :
    P.SameCycle y z := by
  have path (i : ℕ) (hi : i < d) : (P ^ i) x = (W ^ i) x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have he : i < d := by omega
      rw [pow_succ', pow_succ' W, mul_apply, mul_apply, ih he, h _ (mem_arc.mpr ⟨i,he,rfl⟩)]
  have connected (v : V) (hv : v ∈ arc W x d) : P.SameCycle x v := by
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hv
    rw [← path i hi, sameCycle_pow_right]
  exact (connected y hy).symm.trans (connected z hz)

/-- A block is a union of whole cycles or one unbroken arc with no repeats. -/
def SmallBlock (W : Perm V) (k : ℕ) (s : Finset V) : Prop :=
  s.card ≤ 2*k ∧ (ClosedBlock W s ∨ ∃ x, s = arc W x s.card)

theorem block_exits (h : SmallBlock W k s) : (exits W s).card ≤ 1 := by
  rcases h.2 with hc | ⟨x,hx⟩
  · exact card_le_one.mpr fun z hz => ((mem_filter.mp hz).2 (hc z (mem_filter.mp hz).1)).elim
  · rw [hx]; exact arc_exits _ _ _

structure BlockPartition (W : Perm V) (k : ℕ) (s : Finset V) (L : Finset (Finset V)) : Prop where
  small : ∀ a ∈ L, SmallBlock W k a
  cover : ∀ z, z ∈ s ↔ ∃ a ∈ L, z ∈ a
  unique : ∀ a ∈ L, ∀ b ∈ L, ∀ z ∈ a, z ∈ b → a = b

theorem single_block (h : SmallBlock W k s) : BlockPartition W k s {s} := by
  constructor
  · simpa
  · simp
  · simp

theorem join_blocks {L K : Finset (Finset V)}
    (hs : BlockPartition W k s L) (ht : BlockPartition W k t K) (hd : Disjoint s t) :
    BlockPartition W k (s ∪ t) (L ∪ K) := by
  have cross {z a b} (ha : a ∈ L) (hb : b ∈ K) (za : z ∈ a) (zb : z ∈ b) : False :=
    disjoint_left.mp hd ((hs.cover z).mpr ⟨a,ha,za⟩) ((ht.cover z).mpr ⟨b,hb,zb⟩)
  constructor
  · intro a ha
    exact (mem_union.mp ha).elim (hs.small a) (ht.small a)
  · intro z
    simp only [mem_union, hs.cover, ht.cover]
    grind
  · intro a ha b hb z za zb
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hs.unique a ha b hb z za zb
    · exact (cross ha hb za zb).elim
    · exact (cross hb ha zb za).elim
    · exact ht.unique a ha b hb z za zb

/-- Split a long arc into blocks of sizes between k and 2k. The final block
absorbs the short remainder, so no extra color is needed at a cycle end. -/
theorem partition_arc (hk : 0 < k) (W : Perm V) (x : V) (m : ℕ) (hm : k ≤ m)
    (hc : (arc W x m).card = m) :
    ∃ L, BlockPartition W k (arc W x m) L ∧ L.card * k ≤ m := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases hsmall : m ≤ 2*k
    · have h : SmallBlock W k (arc W x m) :=
        ⟨hc.trans_le hsmall, Or.inr ⟨x,by rw [hc]⟩⟩
      exact ⟨_,single_block h, by simpa using hm⟩
    let A := arc W x k
    let B := arc W ((W ^ k) x) (m - k)
    have e : arc W x m = A ∪ B := by
      unfold A B
      rw [← arc_add, Nat.add_sub_of_le hm]
    rw [e] at hc ⊢
    have ha : A.card ≤ k := arc_card_le _ _ _
    have hb : B.card ≤ m-k := arc_card_le _ _ _
    have hsum := card_union_le A B
    have e1 : A.card = k := by omega
    have e2 : B.card = m-k := by omega
    have hd : Disjoint A B := card_union_eq_card_add_card.mp (by omega)
    have h : SmallBlock W k A := ⟨by omega, Or.inr ⟨x,by rw [e1]⟩⟩
    obtain ⟨L,hl,hcnt⟩ := ih (m-k) (by omega) ((W ^ k) x) (by omega) e2
    refine ⟨{A} ∪ L,join_blocks (single_block h) hl hd,?_⟩
    refine (Nat.mul_le_mul_right k (card_union_le {A} L)).trans ?_
    rw [card_singleton, Nat.add_mul, one_mul]
    omega

end
end FerayNonpower
