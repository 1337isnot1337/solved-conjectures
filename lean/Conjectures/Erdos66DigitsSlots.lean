module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsSlots.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsTransform

/-! A bijection at each leaf of the prefix tree. The buffer is counted
as the first slot. Its overflow comes from the index sum. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

def fillSlot (f j : ℕ) (d e : Bool) :=
  (univ : Finset (Fin f × Fin f)).filter (fun a ↦ a.1.val + a.2.val + d.toNat = j+f*e.toNat)

theorem fillSlot_card (f j : ℕ) (d e : Bool) : #(fillSlot f j d e) = fillers f j d e := by
  unfold fillers
  refine card_bij' (fun a _ ↦ (a.1.val,a.2.val))
    (fun b h ↦ (⟨b.1,mem_range.mp (mem_product.mp (mem_filter.mp h).1).1⟩,
      ⟨b.2,mem_range.mp (mem_product.mp (mem_filter.mp h).1).2⟩)) ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mk_mem_product (mem_range.mpr a.1.isLt) (mem_range.mpr a.2.isLt),
      (mem_filter.mp ha).2⟩
  · intro b hb
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] (E : Encoding m p)

abbrev Slots (f : ℕ) := Fin 33 → Fin f × Fin f

def delta (b : Bits) (w : WordPair m (ZMod p)) (i : Fin 33) :=
  Raw.bit (E.lowWord w.1 i) (E.lowWord w.2 i) (radix m p i) (incoming b i)

def completions (t : ℕ) (b : Bits) (w : WordPair m (ZMod p)) : Finset (Slots E.f) :=
  Fintype.piFinset (fun i ↦ fillSlot E.f (E.coins t i).val (E.delta b w i) (b i))

theorem card_completions (t : ℕ) (b : Bits) (w : WordPair m (ZMod p)) :
    #(E.completions t b w) =
      ∏ i, fillers E.f (E.coins t i).val (E.delta b w i) (b i) := by
  simp only [completions, Fintype.card_piFinset, fillSlot_card]

def slots (x : ℕ × ℕ) : Slots E.f := fun i ↦ (E.coins x.1 i,E.coins x.2 i)

def writes (w : WordPair m (ZMod p)) (s : Slots E.f) :=
  (E.write w.1 (fun i ↦ (s i).1), E.write w.2 (fun i ↦ (s i).2))

theorem reads_writes (w : WordPair m (ZMod p)) (s : Slots E.f) :
    E.reads (E.writes w s) = w :=
  Prod.ext (E.read_write _ _) (E.read_write _ _)

theorem slots_writes (w : WordPair m (ZMod p)) (s : Slots E.f) :
    E.slots (E.writes w s) = s := by
  funext i
  simp [slots, writes]

theorem writes_reads {x : ℕ × ℕ} {t : ℕ} (hx : x ∈ E.outer_pairs E.q t) :
    E.writes (E.reads x) (E.slots x) = x := by
  obtain ⟨⟨hx,hy⟩,_⟩ := mem_outer_pairs.mp hx
  exact Prod.ext (E.write_read (E.mem_D.mp hx).1) (E.write_read (E.mem_D.mp hy).1)

theorem mem_completions (t : ℕ) (b : Bits) (x : ℕ × ℕ) :
    E.slots x ∈ E.completions t b (E.reads x) ↔ E.CoinSum t x.1 x.2 b := by
  rw [completions, Fintype.mem_piFinset]
  simp only [slots, fillSlot, mem_filter, mem_univ, true_and, delta, reads, lowWord_read]
  rfl

theorem writes_complete {t : ℕ} (ht : t < E.q) {b : Bits} {w : WordPair m (ZMod p)}
    (hw : w ∈ E.branches t b) {s : Slots E.f} (hs : s ∈ E.completions t b w) :
    E.writes w s ∈ E.outer_pairs E.q t ∧
      E.bits (E.writes w s).1 (E.writes w s).2 = b := by
  let x := E.writes w s
  have he : E.reads x = w := E.reads_writes w s
  have he' : E.slots x = s := E.slots_writes w s
  have hC := (E.mem_completions t b x).mp (by rw [he, he']; exact hs)
  have hB : E.reads x ∈ E.branches t b := by rw [he]; exact hw
  obtain ⟨hx,hy,hl⟩ := (E.mem_branches t x.1 x.2 b).mp hB
  exact ⟨mem_outer_pairs.mpr ⟨⟨(E.mem_D).mpr ⟨E.write_lt _ _,hx⟩,
    (E.mem_D).mpr ⟨E.write_lt _ _,hy⟩⟩, (E.sum_iff ht).mpr ⟨b,hl,hC⟩⟩,
    (E.bits_eq ht hl hC).symm⟩

def path (x : ℕ × ℕ) := E.bits x.1 x.2

def restrict (t : ℕ) (S : Bits → Finset (WordPair m (ZMod p))) :=
  (E.outer_pairs E.q t).filter (fun x ↦ E.reads x ∈ S (E.path x))

theorem restricted_fiber {t : ℕ} (ht : t < E.q) {S : Bits → Finset (WordPair m (ZMod p))}
    (hS : ∀ b, S b ⊆ E.branches t b) (b : Bits) {w : WordPair m (ZMod p)} (hw : w ∈ S b) :
    #(((E.restrict t S).filter (fun x ↦ E.path x = b)).filter (fun x ↦ E.reads x = w)) =
      #(E.completions t b w) := by
  refine card_bij' (fun x _ ↦ E.slots x) (fun s _ ↦ E.writes w s) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    rw [← he, ← hb]
    exact (E.mem_completions _ _ _).mpr
      (E.coinSum_bits (mem_outer_pairs.mp (mem_filter.mp hx).1).2)
  · intro s hs
    obtain ⟨hx,hb⟩ := E.writes_complete ht (hS b hw) hs
    have he := E.reads_writes w s
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hx,?_⟩,hb⟩,he⟩
    rw [he,path,hb]
    exact hw
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [← he]
    exact E.writes_reads (mem_filter.mp (mem_filter.mp hx).1).1
  · exact fun _ _ ↦ E.slots_writes _ _

theorem univ_fibers {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α) (f : α → β) :
    #s = ∑ b, #(s.filter (fun x ↦ f x = b)) :=
  card_eq_sum_card_fiberwise (s := s) (f := f) (t := univ) fun x _ ↦ mem_univ (f x)

theorem restrict_card {t : ℕ} (ht : t < E.q) {S : Bits → Finset (WordPair m (ZMod p))}
    (hS : ∀ b, S b ⊆ E.branches t b) :
    #(E.restrict t S) =
      ∑ b, ∑ w ∈ S b, ∏ i, fillers E.f (E.coins t i).val (E.delta b w i) (b i) := by
  rw [univ_fibers (E.restrict t S) E.path]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [card_eq_sum_card_fiberwise (f := E.reads) (t := S b)]
  · refine sum_congr rfl fun w hw ↦ ?_
    rw [E.restricted_fiber ht hS b hw, E.card_completions]
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    rw [← hb]
    exact (mem_filter.mp hx).2

end Encoding
end Erdos66.Digit
