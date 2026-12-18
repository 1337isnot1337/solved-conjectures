module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsDictionary.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsTileLabels
public import Conjectures.Erdos66RemoteRecords

/-! The record at a target only needs a dictionary of active letters
at each depth. Its size is bounded by the number of prefixes, even
when many different complete words use the same letter. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Encoding
open Plane Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] {Q K H : ℕ}
    {E : Encoding m p} {θ δ : ℝ}

def depth (m : Fin 16 → ℕ) (i : Fin 16) := ∏ j ∈ Iic i, 2*m j

def capacity (m : Fin 16 → ℕ) (i : Fin 16) := 2^34 * depth m i

def alphabet (E : Encoding m p) (i : Fin 16) := (E.A i).labels ×ˢ (E.A i).labels

theorem labels_pos (hA : ∀ i, (E.A i).Good θ) (hm : ∀ i, 2 ≤ m i) (i : Fin 16) :
    0 < #(E.A i).labels := by
  let u : Fin (m i) := ⟨0,E.pos i⟩
  have hc : 0 < #((E.A i).E u) := by
    rw [(hA i).card u, ZMod.card]
    have hp : 0 < p := Fact.out (p := Nat.Prime p) |>.pos
    have hh := hm i
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hc
  exact card_pos.mpr ⟨_, Chart.mem_labels hx⟩

theorem alphabet_pos (hA : ∀ i, (E.A i).Good θ) (hm : ∀ i, 2 ≤ m i) (i : Fin 16) :
    0 < #(E.alphabet i) := by
  rw [alphabet,card_product]
  exact Nat.mul_pos (labels_pos hA hm i) (labels_pos hA hm i)

def unionAll {α : Type*} (A : Finset (ℕ × ℕ)) (F : α → Finset (ℕ × ℕ)) :=
  A.filter (fun c ↦ ∃ i, c ∈ F i)

theorem mem_unionAll {α : Type*} {A : Finset (ℕ × ℕ)} {F : α → Finset (ℕ × ℕ)}
    {x : ℕ × ℕ} : x ∈ unionAll A F ↔ x ∈ A ∧ ∃ i, x ∈ F i := mem_filter

theorem unionAll_size {α : Type*} [Fintype α] (F : α → Finset (ℕ × ℕ)) {k : ℕ}
    {A : Finset (ℕ × ℕ)} (hc : ∀ i, #(F i) ≤ k) :
    unionAll A F ⊆ A ∧ #(unionAll A F) ≤ Fintype.card α * k := by
  constructor
  · exact fun _ h ↦ (mem_unionAll.mp h).1
  · rw [← card_univ]
    refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul univ F k (fun i _ ↦ hc i))
    intro c h
    obtain ⟨i,hi⟩ := (mem_unionAll.mp h).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩

def entries (E : Encoding m p) (Q n : ℕ) (i : Fin 16) (h : Bool × Bits) :=
  (E.branches ((n+Q*h.1.toNat)%E.q) h.2).image (fun w ↦ pairLetters E.A E.shifts w i)

def dictionary (E : Encoding m p) (Q n : ℕ) (i : Fin 16) :=
  unionAll (E.alphabet i) (E.entries Q n i)

theorem path_count (k : ℕ) : Fintype.card (Bool × (Fin k → Bool)) = 2^(k+1) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_succ']

theorem dictionary_size (hA : ∀ i, (E.A i).Good θ)
    (hf : PrefixShift E.shifts) (h₁ : θ ≤ 1) (Q n : ℕ) (i : Fin 16) :
    E.dictionary Q n i ⊆ E.alphabet i ∧ #(E.dictionary Q n i) ≤ capacity m i := by
  rw [capacity, ← path_count 33]
  refine unionAll_size (E.entries Q n i) ?_
  intro h
  exact pairLetters_card hA hf h₁ (Nat.mod_lt _ E.I_pos) _ i

theorem membership {x : ℕ × ℕ} (hx : E.atDigit Q x)
    {n : ℕ} {e : Bool} (he : x.1+x.2 = n+Q*e.toNat) (i : Fin 16) :
    (E.letters x.1 i,E.letters x.2 i) ∈ E.entries Q n i (e,E.bitPair x) := by
  have h := hx.branch
  rw [he] at h
  unfold entries
  exact mem_image.mpr ⟨E.readPair x,h,rfl⟩

theorem mem_dictionary {x : ℕ × ℕ} (hx : E.atDigit Q x)
    {n : ℕ} {e : Bool} (he : x.1+x.2 = n+Q*e.toNat) (i : Fin 16) :
    (E.letters x.1 i,E.letters x.2 i) ∈ E.dictionary Q n i := by
  unfold dictionary
  refine mem_unionAll.mpr ⟨?_, (e,E.bitPair x), membership hx he i⟩
  exact pairLetters_mem hx.branch i

namespace Labeling
variable (Z : E.Labeling Q K H)

theorem dictionary_sound (n : ℕ) (e : Bool) (u v : Fin Q)
    (hr : 0 < Z.row n e u v) :
    ∃ a b : Aux m E.f K H, ∃ w z : Fin 16 → ℕ,
      Z.encode a w = u ∧ Z.encode b z = v ∧ ∀ i, (w i,z i) ∈ E.dictionary Q n i := by
  obtain ⟨x,hx,hu,hv⟩ := Labeled.entry_pos.mp hr
  obtain ⟨hs,he⟩ := Block.mem_pairs.mp hx
  have hh : E.atDigit Q x := hs
  exact ⟨Z.aux x.1,Z.aux x.2,E.letters x.1,E.letters x.2,
    (Z.encode_eq hh.lo).trans hu,(Z.encode_eq hh.hi).trans hv,
    mem_dictionary hh (n := n) (e := e) he⟩

theorem rows_eq :
    (Z.tile.table Z.tile).rows = (range Q).image Z.row := by
  ext r
  simp only [Labeled.rows,mem_image]
  rfl

end Labeling

theorem record_control (m : Fin 16 → ℕ) (f K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p Q H : ℕ} [Fact p.Prime] {E : Encoding m p}
      (Z : E.Labeling Q K H) {θ δ : ℝ}, E.f = f →
      (∀ i, 2 ≤ m i) → (∀ i, (E.A i).Good θ) → PrefixShift E.shifts →
      θ ≤ 1 → δ < 1/2 → E.OuterEstimates Q K θ δ →
      log #(Z.tile.table Z.tile).rows ≤
        (∑ i, (capacity m i:ℝ)*log #(E.alphabet i)) +
          C*(1+log (Fintype.card (Aux m E.f K H))) := by
  obtain ⟨C,hC,hr⟩ := records_bound (capacity m) (Labeling.maxRows m f K) (2^16)
  refine ⟨C,hC,?_⟩
  intro p Q H hp E Z θ δ hf hm hA hsh h₁ hδ he
  let _ : Nonempty (Aux m E.f K H) := ⟨Z.aux 0⟩
  rw [Z.rows_eq]
  refine hr (Aux m E.f K H) Q E.alphabet (range Q) Z.row Z.encode (E.dictionary Q)
    (alphabet_pos hA hm) (fun n _ ↦ dictionary_size hA hsh h₁ Q n)
    ?_ (fun n _ ↦ Z.edge hA hsh n) (fun n _ ↦ Z.dictionary_sound n)
  intro n hn
  rw [← hf]
  exact Z.row_total he hδ (mem_range.mp hn)

end Erdos66.Digit.Encoding
