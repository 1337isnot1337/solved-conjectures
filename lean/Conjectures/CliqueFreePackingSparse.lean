import Conjectures.CliqueFreePackingCompletion
import Conjectures.CliqueFreePackingRetention
import Conjectures.CliqueFreePackingRates

/-! Simultaneous completion of residual correspondence boards by
independent sparse sampling. The threshold is uniform in the number
of boards, with the dependence on the resource error made explicit. -/

namespace CliqueFreePacking.Sampling
open Finset Real Filter Asymptotics
open scoped Classical
noncomputable section

variable {B V : Type*} [Fintype B] [Fintype V] {k : ℕ}

def support (D : B → Board k V) (b : B) : Finset (Cell B k V) :=
  univ.filter fun a => a.1 = b ∧ a.2.1 ∈ (D b).rows ∧ a.2.2 ∈ (D b).cols ∧
    (D b).retained a.2.1 a.2.2

def conflicts (G : SimpleGraph V) (D : B → Board k V) (near : B → Finset B)
    (a : Cell B k V) : Finset (Cell B k V) :=
  univ.filter fun t => t.1 ∈ near a.1 ∧ a.1 ≠ t.1 ∧ t.2.1 = a.2.1 ∧
    t.2.2 ∈ (D t.1).cols ∧ a.2.1 ∈ (D t.1).rows ∧ (D t.1).retained a.2.1 t.2.2 ∧
    G.Adj a.2.2 t.2.2

theorem external (G : SimpleGraph V) (D : B → Board k V) (near : B → Finset B)
    (b : B) (a : Cell B k V) (ha : a ∈ support D b) :
    Disjoint (conflicts G D near a) (support D b) := by
  apply disjoint_left.mpr
  intro t ht hs
  exact (mem_filter.mp ht).2.2.1 ((mem_filter.mp ha).2.1.trans (mem_filter.mp hs).2.1.symm)

abbrev row (a : Cell B k V) := a.2.1
abbrev col (a : Cell B k V) := a.2.2

variable [DecidableEq B] [DecidableEq V]

theorem missed (G : SimpleGraph V) (D : B → Board k V) (near : B → Finset B)
    (b : B) (ω : Cell B k V → Bool) (hω : ω ∈ bad (successful D (keep G D near)) b) :
    ∃ X ⊆ (D b).rows, ∃ Y ⊆ (D b).cols, X.card + Y.card = (D b).rows.card + 1 ∧
      ∀ a ∈ available (box (support D b) row col X Y) (conflicts G D near) ω, ω a = false := by
  have h : ¬ (sampled (D b) (keep G D near ω b)).Hits := (mem_filter.mp hω).2
  unfold Board.Hits at h
  push Not at h
  obtain ⟨X,hx,Y,hy,he,hn⟩ := h
  refine ⟨X,hx,Y,hy,he,?_⟩
  rintro ⟨b',i,v⟩ ha
  simp only [available,box,support,mem_filter,mem_univ,true_and] at ha
  obtain ⟨⟨⟨hb,_,_,hl⟩,hi,hv⟩,hav⟩ := ha
  change b' = b at hb
  subst b'
  by_contra! hc
  refine hn i hi v hv ⟨hl,by simpa using hc,?_⟩
  intro t ht hne u hu hi' hr he'
  have h := hav (t,i,u) (by
    simp only [conflicts,mem_filter,mem_univ,true_and]
    exact ⟨ht,hne,hu,hi',hr,he'⟩)
  simp [h]

def exposure (w : Cell B k V → ℝ) (N : Cell B k V → Finset (Cell B k V))
    (S : Finset (Cell B k V)) := ∑ a ∈ S, w a * ∑ t ∈ N a, w t

/-- The same sufficiently large d works for all finite board systems
satisfying the size, matching, mass and conflict-exposure assumptions. -/
theorem sparse_completion {A c ε : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (he : 0 < ε)
    {loss : ℝ → ℝ} (hloss : loss =o[atTop] fun d => 1 / log d) :
    ∀ᶠ d : ℝ in atTop, ∀ {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]
      {k : ℕ} (G : SimpleGraph V) (D : B → Board k V) (near : B → Finset B)
      (w : Cell B k V → ℝ),
      (∀ v, ∃! b, v ∈ (D b).part) →
      (∀ b, b ∈ near b) → (∀ b t, b ∈ near t → t ∈ near b) →
      LocalConflicts G D near →
      (∀ b, ((near b).card:ℝ) ≤ 1 + d^A) → (∀ b, ((D b).rows.card:ℝ) ≤ d^A) →
      (∀ a, 0 ≤ w a) → (∀ a, d^ε * w a ≤ 1) →
      (∀ b, ∀ a ∈ support D b, ∀ a' ∈ support D b, ∀ i ∈ conflicts G D near a,
        i ∈ conflicts G D near a' → a = a') →
      (∀ b, ∀ i ∈ (D b).rows,
        exposure w (conflicts G D near) (resource (support D b) row i) ≤ loss d) →
      (∀ b, ∀ v ∈ (D b).cols,
        exposure w (conflicts G D near) (resource (support D b) col v) ≤ loss d) →
      (∀ b, ∀ X ⊆ (D b).rows, ∀ Y ⊆ (D b).cols, X.card + Y.card = (D b).rows.card + 1 →
        c * min X.card Y.card ≤ ∑ a ∈ box (support D b) row col X Y, w a) →
      ∃ T : Fin k → Set V, (∀ v, ∃! i, v ∈ T i) ∧
        (∀ i b, ∃! v, v ∈ T i ∧ v ∈ (D b).part) ∧
        (∀ i, (T i).Pairwise fun v u => ¬ G.Adj v u) ∧
        ∀ b i, (D b).old i ∈ T i.val := by
  filter_upwards [sampling_rates hA hc he,sampling_loss hA hc hloss,
    eventually_ge_atTop (0:ℝ)] with d rates hl hd
  intro B V _ _ _ _ k G D near w parts self sym localH degree size hw upper matching rows cols mass
  let L := (12*A+30) * log d / c
  let t := ⌊1 + d^A⌋₊
  have ht : (t:ℝ) ≤ 1 + d^A := Nat.floor_le (by positivity)
  obtain ⟨hL,hD,hr⟩ := rates
  have hp : ∀ a, L * w a ≤ 1 := fun a =>
    (mul_le_mul_of_nonneg_right hD (hw a)).trans (upper a)
  refine retention G D parts (fun a => L * w a) (fun a => mul_nonneg hL (hw a)) hp
    self sym localH (d:=t) (fun b => Nat.le_floor (degree b)) ?_
  intro b
  obtain ⟨hsmall,hrate⟩ := hr _ t (Nat.cast_nonneg _) (size b) (Nat.cast_nonneg _) ht
  rw [Nat.cast_mul,← sq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hrate
  refine board_bound row col (D b).square hw hL hp (by positivity) (fun a _ => upper a)
    (matching b) (external G D near b) ?_ ?_ (mass b) hsmall _ (missed G D near b)
  · exact fun i hi => (mul_le_mul_of_nonneg_left (rows b i hi) hL).trans hl
  · exact fun v hv => (mul_le_mul_of_nonneg_left (cols b v hv) hL).trans hl

end
end CliqueFreePacking.Sampling
