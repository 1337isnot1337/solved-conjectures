import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Boolean Circuits, TUZ Dispersers, Greedy Matching, and Polynomial Marks (`coloring.md` §§1–4)

Formalizes the four algebraic and combinatorial building blocks of
`results/bollobas-erdos-tuza-maximum-sets/coloring.md`:

1. Fan-in-2 Boolean circuits (`BoolCircuit nIn numGates`) and wire-consistency
   characterization (`BoolCircuit.wire_consistent_iff`).
2. Faithful statement of the external published theorem cited in `coloring.md` §1
   and `lines-review.md`: Ta-Shma–Umans–Zuckerman (2007), Definition 1.3 and
   Theorem 1.4 (`TUZDisperserHypothesis`), plus the complete proof of the
   bucket-replication lemma (`sparseAssignment_of_tuz`) producing the sparse
   assignment relations of `coloring.md` §1 for all `1 ≤ K ≤ 2^L`.
3. Stage-by-stage greedy matching lemma (`greedy_matching_stage`, `coloring.md` §4):
   from `≤ K` requests and `≤ K / 20` blocked buckets, greedily matches requests
   to distinct unblocked neighboring buckets leaving at most `⌊K / 2⌋` unmatched.
4. Binary-coefficient identifier polynomials `binPoly p L x ∈ (ZMod p)[X]` and
   the polynomial coincidence bound (`card_binPoly_coincidences_le`): distinct
   identifiers `< 2^L` agree on at most `L - 1` arguments in `Fin b` when `p > b`.
-/

namespace DensityFolkman

open Finset

/-! ## 1. Fan-in-2 Boolean circuits (`coloring.md` §§1–2) -/

/-- A fan-in-2 Boolean circuit with `nIn` input wires (`0 .. nIn - 1`) and
`numGates` gate wires (`nIn .. nIn + numGates - 1`), where gate `g` reads two
strictly earlier wires `inL g, inR g < nIn + g`. -/
structure BoolCircuit (nIn numGates : ℕ) where
  inL : (g : Fin numGates) → Fin (nIn + g.1)
  inR : (g : Fin numGates) → Fin (nIn + g.1)
  table : Fin numGates → Bool → Bool → Bool

/-- Evaluate wire `w < nIn + numGates` of circuit `C` on input `x : Fin nIn → Bool`. -/
def BoolCircuit.evalWire {nIn numGates : ℕ} (C : BoolCircuit nIn numGates)
    (x : Fin nIn → Bool) : (w : ℕ) → w < nIn + numGates → Bool
  | w, hw =>
    if h : w < nIn then x ⟨w, h⟩
    else
      let g : Fin numGates := ⟨w - nIn, by omega⟩
      let l := C.inL g
      let r := C.inR g
      C.table g
        (C.evalWire x l.1 (by omega))
        (C.evalWire x r.1 (by omega))
termination_by w => w
decreasing_by
  · have := l.2; dsimp only [g] at this; omega
  · have := r.2; dsimp only [g] at this; omega

/-- Output of a nonempty circuit (its last gate wire `nIn + numGates - 1`). -/
def BoolCircuit.eval {nIn numGates : ℕ} (C : BoolCircuit nIn numGates)
    (hpos : 0 < numGates) (x : Fin nIn → Bool) : Bool :=
  C.evalWire x (nIn + numGates - 1) (by omega)

/-- Wire-consistency characterization (`coloring.md` §2): a wire assignment
`val : Fin (nIn + numGates) → Bool` agrees with every gate's truth table iff
every wire equals `C.evalWire (fun i => val ⟨i.1, _⟩)`. -/
lemma BoolCircuit.wire_consistent_iff {nIn numGates : ℕ} (C : BoolCircuit nIn numGates)
    (val : Fin (nIn + numGates) → Bool) :
    (∀ g : Fin numGates,
      val ⟨nIn + g.1, by omega⟩ =
        C.table g (val ⟨(C.inL g).1, by omega⟩) (val ⟨(C.inR g).1, by omega⟩)) ↔
    (∀ w : Fin (nIn + numGates),
      val w = C.evalWire (fun i : Fin nIn => val ⟨i.1, by omega⟩) w.1 w.2) := by
  let x : Fin nIn → Bool := fun i => val ⟨i.1, by omega⟩
  constructor
  · intro hcons w
    -- Strong induction on `w.1`.
    suffices ∀ m (hm : m < nIn + numGates), val ⟨m, hm⟩ = C.evalWire x m hm from this w.1 w.2
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rw [BoolCircuit.evalWire]
      by_cases hlt : m < nIn
      · simp only [hlt, ↓reduceDIte, x]
      · simp only [hlt, ↓reduceDIte]
        let g : Fin numGates := ⟨m - nIn, by omega⟩
        have hgm : nIn + g.1 = m := by dsimp only [g]; omega
        have hgate := hcons g
        have hval_eq : val ⟨m, hm⟩ = val ⟨nIn + g.1, by omega⟩ := by
          congr 1; exact Fin.ext hgm.symm
        rw [hval_eq, hgate]
        have hl := ih (C.inL g).1 (by have := (C.inL g).2; omega) (by have := (C.inL g).2; omega)
        have hr := ih (C.inR g).1 (by have := (C.inR g).2; omega) (by have := (C.inR g).2; omega)
        rw [hl, hr]
  · intro heval g
    have h1 := heval ⟨nIn + g.1, by omega⟩
    rw [BoolCircuit.evalWire] at h1
    have hnot : ¬ (nIn + g.1 < nIn) := by omega
    simp only [hnot, ↓reduceDIte] at h1
    have hval_sub : nIn + g.1 - nIn = g.1 := Nat.add_sub_cancel_left nIn g.1
    have hg_eq : (⟨nIn + g.1 - nIn, by omega⟩ : Fin numGates) = g := Fin.ext hval_sub
    have h1' : val ⟨nIn + g.1, by omega⟩ =
        C.table g (C.evalWire x (C.inL g).1 (by have := (C.inL g).2; omega))
                  (C.evalWire x (C.inR g).1 (by have := (C.inR g).2; omega)) := by
      have hcong : ∀ g' : Fin numGates, g' = g →
          C.table g' (C.evalWire x (C.inL g').1 (by have := (C.inL g').2; omega))
                     (C.evalWire x (C.inR g').1 (by have := (C.inR g').2; omega)) =
          C.table g (C.evalWire x (C.inL g).1 (by have := (C.inL g).2; omega))
                    (C.evalWire x (C.inR g).1 (by have := (C.inR g).2; omega)) := by
        rintro g' rfl; rfl
      exact h1.trans (hcong _ hg_eq)
    rw [h1', heval ⟨(C.inL g).1, by omega⟩, heval ⟨(C.inR g).1, by omega⟩]

/-- Little-endian binary encoding of a natural number `x` in `L` bits. -/
def natBits (L : ℕ) (x : ℕ) : Fin L → Bool :=
  fun i => ((x / 2 ^ i.1) % 2 == 1)

lemma natBits_inj {L x y : ℕ} (hx : x < 2 ^ L) (hy : y < 2 ^ L)
    (heq : natBits L x = natBits L y) : x = y := by
  induction L generalizing x y with
  | zero => simp at hx hy; omega
  | succ L ih =>
    have h0 : x % 2 = y % 2 := by
      have hb := congrFun heq ⟨0, Nat.succ_pos L⟩
      simp only [natBits, pow_zero, Nat.div_one] at hb
      have hxm : x % 2 < 2 := Nat.mod_lt x (by norm_num)
      have hym : y % 2 < 2 := Nat.mod_lt y (by norm_num)
      rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx0 | hx1 <;>
        rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hy0 | hy1 <;>
        simp_all
    have hdiv : natBits L (x / 2) = natBits L (y / 2) := by
      ext i
      have hb := congrFun heq ⟨i.1 + 1, by omega⟩
      simp only [natBits] at hb ⊢
      have hpow : 2 ^ (i.1 + 1) = 2 * 2 ^ i.1 := by ring
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hb
      exact hb
    have hx' : x / 2 < 2 ^ L := Nat.div_lt_of_lt_mul (by linarith [show 2 ^ (L + 1) = 2 * 2 ^ L by ring])
    have hy' : y / 2 < 2 ^ L := Nat.div_lt_of_lt_mul (by linarith [show 2 ^ (L + 1) = 2 * 2 ^ L by ring])
    have hq := ih hx' hy' hdiv
    have h1 := Nat.div_add_mod x 2
    have h2 := Nat.div_add_mod y 2
    omega

/-! ## 2. Ta-Shma–Umans–Zuckerman Disperser Specification (`coloring.md` §1) -/

/-- External published theorem explicitly cited in `coloring.md` §1 and
`lines-review.md`: Ta-Shma, Umans, and Zuckerman (2007), Definition 1.3 and
Theorem 1.4 (explicit `(T, 1/2)`-dispersers with polynomial degree `D₀ = L^{O(1)}`,
right size `m ≥ Ω(T D₀ / L^3)`, and polynomial-size Boolean circuit for adjacency). -/
def TUZDisperserHypothesis : Prop :=
  ∃ (c_tuz d_tuz : ℕ), 1 ≤ c_tuz ∧ 1 ≤ d_tuz ∧
    ∀ (L T : ℕ), 2 ≤ L → 1 ≤ T → T ≤ 2 ^ L → (∃ e, T = 2 ^ e) →
      ∃ (D₀ m numGates : ℕ) (hg_pos : 0 < numGates) (Γ : Fin (2 ^ L) → Fin D₀ → Fin m)
        (C : Fin m → BoolCircuit L numGates),
        1 ≤ D₀ ∧ 1 ≤ m ∧
        D₀ ≤ c_tuz * L ^ d_tuz ∧
        numGates ≤ c_tuz * L ^ d_tuz ∧
        T * D₀ ≤ c_tuz * L ^ 3 * m ∧
        (∀ S : Finset (Fin (2 ^ L)), T ≤ S.card →
          m ≤ 2 * (S.biUnion (fun x => Finset.univ.image (Γ x))).card) ∧
        (∀ (y : Fin m) (x : Fin (2 ^ L)),
          (C y).eval hg_pos (natBits L x.1) = true ↔ ∃ s : Fin D₀, Γ x s = y)

/-- A sparse assignment relation at stage parameter `K` (`coloring.md` §1):
a bipartite graph on `Fin (2^L) × Fin M_K` with at most `K * D` buckets, left
degree at most `D`, every `⌈K/2⌉`-set having `≥ 4 K` neighbors, and adjacency
for each fixed bucket `z` decided by a fan-in-2 Boolean circuit of size `≤ S_c`. -/
structure SparseAssignmentGraph (L K D S_c : ℕ) where
  numBuckets : ℕ
  buckets_pos : 0 < numBuckets
  buckets_le : numBuckets ≤ K * D
  adjBool : Fin (2 ^ L) → Fin numBuckets → Bool
  left_deg_le : ∀ x : Fin (2 ^ L),
    (Finset.univ.filter (fun z : Fin numBuckets => adjBool x z = true)).card ≤ D
  expand : ∀ S : Finset (Fin (2 ^ L)), (K + 1) / 2 ≤ S.card →
    4 * K ≤ (Finset.univ.filter (fun z : Fin numBuckets => ∃ x ∈ S, adjBool x z = true)).card
  numGates : ℕ
  gates_pos : 0 < numGates
  gates_le : numGates ≤ S_c
  circuit : Fin numBuckets → BoolCircuit L numGates
  circuit_spec : ∀ (z : Fin numBuckets) (x : Fin (2 ^ L)),
    (circuit z).eval gates_pos (natBits L x.1) = true ↔ adjBool x z = true

/-- Prop-level adjacency relation of a `SparseAssignmentGraph` (automatically decidable). -/
def SparseAssignmentGraph.adj {L K D S_c : ℕ} (G : SparseAssignmentGraph L K D S_c)
    (x : Fin (2 ^ L)) (z : Fin G.numBuckets) : Prop :=
  G.adjBool x z = true

instance SparseAssignmentGraph.adjDec {L K D S_c : ℕ} (G : SparseAssignmentGraph L K D S_c) :
    DecidableRel G.adj :=
  fun x z => inferInstanceAs (Decidable (G.adjBool x z = true))

private lemma replicate_left_deg_le {L D₀ copies m : ℕ}
    (Γ : Fin (2 ^ L) → Fin D₀ → Fin m)
    (bAdj : Fin (2 ^ L) → Fin (copies * m) → Bool)
    (hbAdj : ∀ x z, bAdj x z = true ↔ ∃ s : Fin D₀, (Γ x s).1 = z.1 % m)
    (x : Fin (2 ^ L)) :
    (Finset.univ.filter (fun z : Fin (copies * m) => bAdj x z = true)).card ≤ copies * D₀ := by
  let f : Fin copies × Fin D₀ → Fin (copies * m) := fun p =>
    ⟨p.1.1 * m + (Γ x p.2).1, by
      have h1 : p.1.1 + 1 ≤ copies := p.1.2
      have h2 : (Γ x p.2).1 < m := (Γ x p.2).2
      nlinarith⟩
  have hsub : Finset.univ.filter (fun z : Fin (copies * m) => bAdj x z = true) ⊆
      (Finset.univ : Finset (Fin copies × Fin D₀)).image f := by
    intro z hz
    rcases (hbAdj x z).mp (Finset.mem_filter.mp hz).2 with ⟨s, hs⟩
    have hlt : z.1 < m * copies := Nat.lt_of_lt_of_eq z.2 (Nat.mul_comm copies m)
    refine Finset.mem_image.mpr ⟨(⟨z.1 / m, Nat.div_lt_of_lt_mul hlt⟩, s), Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only [f]
    rw [hs, Nat.mul_comm]
    exact Nat.div_add_mod z.1 m
  calc (Finset.univ.filter (fun z : Fin (copies * m) => bAdj x z = true)).card
      ≤ ((Finset.univ : Finset (Fin copies × Fin D₀)).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin copies × Fin D₀)).card := Finset.card_image_le
    _ = copies * D₀ := by simp

private def mkReplicatedSparseGraph {L K D₀ m copies numGates D : ℕ}
    (Γ : Fin (2 ^ L) → Fin D₀ → Fin m)
    (C : Fin m → BoolCircuit L numGates)
    (bAdj : Fin (2 ^ L) → Fin (copies * m) → Bool)
    (hbAdj_iff : ∀ x z, bAdj x z = true ↔ ∃ s : Fin D₀, (Γ x s).1 = z.1 % m)
    (hcopies_pos : 0 < copies) (hm_pos : 0 < m)
    (hcopies_le_K : copies * m ≤ K * D)
    (hcopies_D₀_le : copies * D₀ ≤ D)
    (h8K_le : 8 * K ≤ copies * m)
    (T : ℕ) (hT_le_half : T ≤ (K + 1) / 2)
    (hexp : ∀ S : Finset (Fin (2 ^ L)), T ≤ S.card →
      m ≤ 2 * (S.biUnion (fun x => Finset.univ.image (Γ x))).card)
    (hg_pos : 0 < numGates) (hg_le : numGates ≤ D)
    (hCspec : ∀ (y : Fin m) (x : Fin (2 ^ L)),
      (C y).eval hg_pos (natBits L x.1) = true ↔ ∃ s : Fin D₀, Γ x s = y) :
    SparseAssignmentGraph L K D D where
  numBuckets := copies * m
  buckets_pos := Nat.mul_pos hcopies_pos hm_pos
  buckets_le := hcopies_le_K
  adjBool := bAdj
  left_deg_le := fun x => le_trans (replicate_left_deg_le Γ bAdj hbAdj_iff x) hcopies_D₀_le
  expand := fun S hS => by
    have hST : T ≤ S.card := le_trans hT_le_half hS
    let Img : Finset (Fin m) := S.biUnion (fun x => Finset.univ.image (Γ x))
    have hImg_ge : m ≤ 2 * Img.card := hexp S hST
    let ProdSet : Finset (Fin copies × Fin m) := (Finset.univ : Finset (Fin copies)) ×ˢ Img
    let g : Fin copies × Fin m → Fin (copies * m) := fun p =>
      ⟨p.1.1 * m + p.2.1, by
        have h1 : p.1.1 + 1 ≤ copies := p.1.2
        have h2 : p.2.1 < m := p.2.2
        nlinarith⟩
    have hinj : Set.InjOn g (ProdSet : Set (Fin copies × Fin m)) := by
      intro p₁ _ p₂ _ heq
      have hv : p₁.1.1 * m + p₁.2.1 = p₂.1.1 * m + p₂.2.1 := congrArg Fin.val heq
      have hq : p₁.1.1 = p₂.1.1 := by
        have h1 : (p₁.1.1 * m + p₁.2.1) / m = p₁.1.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt p₁.2.2, add_zero]
        have h2 : (p₂.1.1 * m + p₂.2.1) / m = p₂.1.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt p₂.2.2, add_zero]
        rw [← h1, ← h2, hv]
      have hr : p₁.2.1 = p₂.2.1 := by rw [hq] at hv; omega
      exact Prod.ext (Fin.ext hq) (Fin.ext hr)
    have hsub : ProdSet.image g ⊆
        Finset.univ.filter (fun z : Fin (copies * m) => ∃ x ∈ S, bAdj x z = true) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨cp, y⟩, hmem, rfl⟩
      have hyImg : y ∈ Img := (Finset.mem_product.mp hmem).2
      rcases Finset.mem_biUnion.mp hyImg with ⟨x, hxS, hyx⟩
      rcases Finset.mem_image.mp hyx with ⟨s, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxS, (hbAdj_iff x _).mpr ⟨s, ?_⟩⟩
      dsimp only [g]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Γ x s).2]
    have hcard_ge : copies * Img.card ≤
        (Finset.univ.filter (fun z : Fin (copies * m) => ∃ x ∈ S, bAdj x z = true)).card := by
      calc copies * Img.card = ProdSet.card := by simp [ProdSet]
        _ = (ProdSet.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    nlinarith
  numGates := numGates
  gates_pos := hg_pos
  gates_le := hg_le
  circuit := fun z => C ⟨z.1 % m, Nat.mod_lt z.1 hm_pos⟩
  circuit_spec := fun z x => by
    rw [hCspec ⟨z.1 % m, Nat.mod_lt z.1 hm_pos⟩ x, hbAdj_iff]
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, congrArg Fin.val hs⟩
    · rintro ⟨s, hs⟩; exact ⟨s, Fin.ext hs⟩

/-- Derivation of the sparse assignment relation family of `coloring.md` §1 from
`TUZDisperserHypothesis`: bucket replication `⌈8 K / m⌉` for `K ≥ 3`, and
complete join to `4 K` buckets for `K = 1, 2`. -/
theorem sparseAssignment_of_tuz (htuz : TUZDisperserHypothesis) :
    ∃ (c_D d_D : ℕ), 1 ≤ c_D ∧ 1 ≤ d_D ∧
      ∀ (L K : ℕ), 2 ≤ L → 1 ≤ K → K ≤ 2 ^ L →
        Nonempty (SparseAssignmentGraph L K (c_D * L ^ d_D) (c_D * L ^ d_D)) := by
  rcases htuz with ⟨c₀, d₀, hc₀, hd₀, hdisp⟩
  let c_D : ℕ := 64 * c₀ + 16
  let d_D : ℕ := d₀ + 3
  refine ⟨c_D, d_D, by omega, by omega, ?_⟩
  intro L K hL hK hK_le
  have hL_ge2 : 2 ≤ L := hL
  have hL_pos : 0 < L := by omega
  have hL3 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL_pos
  have hLd₀ : 1 ≤ L ^ d₀ := Nat.one_le_pow d₀ L hL_pos
  have hLd : L ^ d₀ ≤ L ^ d_D := Nat.pow_le_pow_right hL_pos (by omega)
  have hL3_le : L ^ 3 ≤ L ^ d_D := Nat.pow_le_pow_right hL_pos (by omega)
  by_cases hK2 : K ≤ 2
  · -- Small case `K = 1, 2`: join every identifier to all `4 * K` buckets (1-gate constant-true circuit).
    have h4K_le : 4 * K ≤ c_D * L ^ d_D := by
      have h1 : 1 ≤ L ^ d_D := Nat.one_le_pow d_D L hL_pos
      dsimp only [c_D]; nlinarith
    let Ctrue : BoolCircuit L 1 := {
      inL := fun _ => ⟨0, by omega⟩
      inR := fun _ => ⟨0, by omega⟩
      table := fun _ _ _ => true
    }
    have hCtrue : ∀ x : Fin L → Bool, Ctrue.eval (by omega) x = true := by
      intro x
      unfold BoolCircuit.eval BoolCircuit.evalWire
      simp [Ctrue]
    refine ⟨{
      numBuckets := 4 * K
      buckets_pos := by omega
      buckets_le := by
        calc 4 * K = K * 4 := by ring
          _ ≤ K * (c_D * L ^ d_D) := Nat.mul_le_mul_left K (by
              have : 1 ≤ L ^ d_D := Nat.one_le_pow d_D L hL_pos
              dsimp only [c_D]; nlinarith)
      adjBool := fun _ _ => true
      left_deg_le := fun x => by
        simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
        exact h4K_le
      expand := fun S hS => by
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x₀, hx₀⟩ := hSne
        have hall : Finset.univ.filter (fun z : Fin (4 * K) => ∃ x ∈ S, true = true) = Finset.univ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨x₀, hx₀, trivial⟩
        rw [hall, Finset.card_univ, Fintype.card_fin]
      numGates := 1
      gates_pos := by omega
      gates_le := by
        have : 1 ≤ L ^ d_D := Nat.one_le_pow d_D L hL_pos
        dsimp only [c_D]; nlinarith
      circuit := fun _ => Ctrue
      circuit_spec := fun _ x => by simp [hCtrue]
    }⟩
  · -- General case `K ≥ 3`: threshold `T = 2^(Nat.log 2 ((K + 1) / 2))`, replicate `⌈8 K / m⌉` copies.
    have hK3 : 3 ≤ K := by omega
    let halfK : ℕ := (K + 1) / 2
    have hhalf_ge2 : 2 ≤ halfK := by dsimp only [halfK]; omega
    let e := Nat.log 2 halfK
    let T := 2 ^ e
    have hT_pos : 1 ≤ T := Nat.one_le_pow e 2 (by norm_num)
    have hT_le_half : T ≤ halfK := Nat.pow_log_le_self 2 (by omega)
    have hhalf_lt_2T : halfK < 2 * T := by
      simpa [T, e, pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) halfK
    have hK_le_4T : K ≤ 4 * T := by dsimp only [halfK] at hhalf_lt_2T; omega
    have hT_le_2L : T ≤ 2 ^ L := le_trans hT_le_half (by dsimp only [halfK]; omega)
    obtain ⟨D₀, m, numGates, hg_pos, Γ, C, hD₀_pos, hm_pos, hD₀_le, hg_le, hm_lower, hexp, hCspec⟩ :=
      hdisp L T hL hT_pos hT_le_2L ⟨e, rfl⟩
    -- Automatic upper bound `m ≤ 2 * T * D₀` from applying the disperser to any `T`-set.
    have hm_le : m ≤ 2 * T * D₀ := by
      have hT_le_univ : T ≤ (Finset.univ : Finset (Fin (2 ^ L))).card := by
        rw [Finset.card_univ, Fintype.card_fin]; exact hT_le_2L
      obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hT_le_univ
      have h1 := hexp S (le_of_eq hScard.symm)
      have h2 : (S.biUnion (fun x => Finset.univ.image (Γ x))).card ≤ T * D₀ := by
        calc (S.biUnion (fun x => Finset.univ.image (Γ x))).card
            ≤ ∑ x ∈ S, (Finset.univ.image (Γ x)).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ S, (Finset.univ : Finset (Fin D₀)).card :=
              Finset.sum_le_sum fun x _ => Finset.card_image_le
          _ = T * D₀ := by simp [hScard]
      calc m ≤ 2 * (S.biUnion (fun x => Finset.univ.image (Γ x))).card := h1
        _ ≤ 2 * (T * D₀) := Nat.mul_le_mul_left 2 h2
        _ = 2 * T * D₀ := by ring
    -- Number of copies `copies = ⌈8 K / m⌉`.
    let copies : ℕ := (8 * K + m - 1) / m
    have hcopies_pos : 0 < copies := by
      have : m ≤ 8 * K + m - 1 := by omega
      exact Nat.div_pos this hm_pos
    have h8K_le : 8 * K ≤ copies * m := by
      have h1 := Nat.div_add_mod (8 * K + m - 1) m
      have h2 := Nat.mod_lt (8 * K + m - 1) hm_pos
      rw [Nat.mul_comm] at h1
      dsimp only [copies]; omega
    have hcopies_m_le : copies * m ≤ 8 * K + m := by
      have h1 := Nat.div_mul_le_self (8 * K + m - 1) m
      dsimp only [copies]; omega
    have hcopies_le_K : copies * m ≤ K * (c_D * L ^ d_D) := by
      have h2TD : m ≤ K * (2 * D₀) := by
        have : 2 * T ≤ K + 1 := by dsimp only [halfK] at hT_le_half; omega
        have : 2 * T * D₀ ≤ (K + 1) * D₀ := Nat.mul_le_mul_right D₀ this
        have hK1 : K + 1 ≤ 2 * K := by omega
        calc m ≤ 2 * T * D₀ := hm_le
          _ ≤ (2 * K) * D₀ := by nlinarith
          _ = K * (2 * D₀) := by ring
      have h8D : 8 + 2 * D₀ ≤ c_D * L ^ d_D := by
        have h1 : 1 ≤ L ^ d_D := Nat.one_le_pow d_D L hL_pos
        dsimp only [c_D]
        have h2 : D₀ ≤ c₀ * L ^ d_D := le_trans hD₀_le (Nat.mul_le_mul_left c₀ hLd)
        nlinarith
      calc copies * m ≤ 8 * K + m := hcopies_m_le
        _ ≤ 8 * K + K * (2 * D₀) := Nat.add_le_add_left h2TD _
        _ = K * (8 + 2 * D₀) := by ring
        _ ≤ K * (c_D * L ^ d_D) := Nat.mul_le_mul_left K h8D
    have hcopies_D₀_le : copies * D₀ ≤ c_D * L ^ d_D := by
      -- `copies * m ≤ 8 * K + m` and `T * D₀ ≤ c₀ * L^3 * m` and `K ≤ 4 * T`:
      -- `(copies * D₀) * m = (copies * m) * D₀ ≤ (8 * K + m) * D₀ ≤ 32 * T * D₀ + m * D₀
      --  ≤ (32 * c₀ * L^3 + D₀) * m`.
      have hmul : (copies * D₀) * m ≤ (32 * c₀ * L ^ 3 + D₀) * m := by
        calc (copies * D₀) * m = (copies * m) * D₀ := by ring
          _ ≤ (8 * K + m) * D₀ := Nat.mul_le_mul_right D₀ hcopies_m_le
          _ = 8 * K * D₀ + m * D₀ := by ring
          _ ≤ 32 * (T * D₀) + m * D₀ := by nlinarith
          _ ≤ 32 * (c₀ * L ^ 3 * m) + m * D₀ := by nlinarith
          _ = (32 * c₀ * L ^ 3 + D₀) * m := by ring
      have h1 : copies * D₀ ≤ 32 * c₀ * L ^ 3 + D₀ := Nat.le_of_mul_le_mul_right hmul hm_pos
      have h2 : D₀ ≤ c₀ * L ^ d_D := le_trans hD₀_le (Nat.mul_le_mul_left c₀ hLd)
      have h3 : 32 * c₀ * L ^ 3 ≤ 32 * c₀ * L ^ d_D := Nat.mul_le_mul_left _ hL3_le
      dsimp only [c_D]; nlinarith
    obtain ⟨bAdj, hbAdj_iff⟩ : ∃ bAdj : Fin (2 ^ L) → Fin (copies * m) → Bool,
        ∀ x z, bAdj x z = true ↔ ∃ s : Fin D₀, (Γ x s).1 = z.1 % m :=
      ⟨fun x z => decide (∃ s : Fin D₀, (Γ x s).1 = z.1 % m), fun _ _ => decide_eq_true_iff⟩
    have hgates_le : numGates ≤ c_D * L ^ d_D := by
      have h1 : numGates ≤ c₀ * L ^ d_D := le_trans hg_le (Nat.mul_le_mul_left c₀ hLd)
      dsimp only [c_D]; nlinarith
    exact ⟨mkReplicatedSparseGraph Γ C bAdj hbAdj_iff hcopies_pos hm_pos hcopies_le_K
      hcopies_D₀_le h8K_le T hT_le_half hexp hg_pos hgates_le hCspec⟩

/-! ## 3. Stage-by-stage greedy matching lemma (`coloring.md` §4) -/

/-- Greedy matching lemma (`coloring.md` §4):
Given `Req ⊆ Id` (`|Req| ≤ K`), `Blocked ⊆ Bucket` (`|Blocked| ≤ K / 20`), and
a bipartite relation `adj` where every subset of size `≥ ⌈K/2⌉` has at least
`4 K` neighbors, there exists an injective assignment `match_map` on a subset
`Matched ⊆ Req` into `Blockedᶜ` along edges of `adj`, leaving at most `⌊K / 2⌋`
unmatched requests (`(Req \ Matched).card ≤ K / 2`). -/
theorem greedy_matching_stage {Id Bucket : Type*} [Fintype Bucket] [Nonempty Bucket]
    [DecidableEq Id] [DecidableEq Bucket]
    (K : ℕ) (adj : Id → Bucket → Prop) [DecidableRel adj]
    (hexp : ∀ S : Finset Id, (K + 1) / 2 ≤ S.card →
      4 * K ≤ (Finset.univ.filter (fun z : Bucket => ∃ x ∈ S, adj x z)).card)
    (Req : Finset Id) (hReq : Req.card ≤ K)
    (Blocked : Finset Bucket) (hBlocked : Blocked.card ≤ K / 20) :
    ∃ (Matched : Finset Id) (assign : Id → Bucket),
      Matched ⊆ Req ∧
      (Req \ Matched).card ≤ K / 2 ∧
      Set.InjOn assign (Matched : Set Id) ∧
      (∀ x ∈ Matched, assign x ∉ Blocked ∧ adj x (assign x)) := by
  -- Strong induction on maximum matching cardinality (maximize `Matched.card` up to `Req.card`).
  let Valid : Finset (Finset (Id × Bucket)) :=
    (Req ×ˢ Blockedᶜ).powerset.filter (fun M =>
      (∀ p ∈ M, adj p.1 p.2) ∧
      Set.InjOn Prod.fst (M : Set (Id × Bucket)) ∧
      Set.InjOn Prod.snd (M : Set (Id × Bucket)))
  have hemp : (∅ : Finset (Id × Bucket)) ∈ Valid := by
    simp [Valid]
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image Valid Finset.card ⟨∅, hemp⟩
  rcases Finset.mem_filter.mp hM_mem with ⟨hM_pow, hM_adj, hM_inj1, hM_inj2⟩
  have hM_sub : M ⊆ Req ×ˢ Blockedᶜ := Finset.mem_powerset.mp hM_pow
  let Matched : Finset Id := M.image Prod.fst
  let Used : Finset Bucket := M.image Prod.snd
  have hMatched_sub : Matched ⊆ Req := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact (Finset.mem_product.mp (hM_sub hp)).1
  have hUnmatched_le : (Req \ Matched).card ≤ K / 2 := by
    by_contra hgt
    push Not at hgt
    have hge : (K + 1) / 2 ≤ (Req \ Matched).card := by omega
    have hnbrs := hexp (Req \ Matched) hge
    -- Every neighbor `z` of `Req \ Matched` must lie in `Blocked ∪ Used`, else we can extend `M`!
    have hcov : Finset.univ.filter (fun z : Bucket => ∃ x ∈ Req \ Matched, adj x z) ⊆
        Blocked ∪ Used := by
      intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨x, hx, hadj⟩
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      have hxReq : x ∈ Req := (Finset.mem_sdiff.mp hx).1
      have hxNotM : x ∉ Matched := (Finset.mem_sdiff.mp hx).2
      have hnew_not : (x, z) ∉ M := fun hmem =>
        hxNotM (Finset.mem_image.mpr ⟨(x, z), hmem, rfl⟩)
      let M' := insert (x, z) M
      have hM'_mem : M' ∈ Valid := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact Finset.mem_product.mpr ⟨hxReq, Finset.mem_compl.mpr hnot.1⟩
          · exact hM_sub hp'
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hadj
          · exact hM_adj p hp'
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
            rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
          · rfl
          · exfalso; exact hxNotM (Finset.mem_image.mpr ⟨p₂, hp₂', heq.symm⟩)
          · exfalso; exact hxNotM (Finset.mem_image.mpr ⟨p₁, hp₁', heq⟩)
          · exact hM_inj1 hp₁' hp₂' heq
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
            rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
          · rfl
          · exfalso; exact hnot.2 (Finset.mem_image.mpr ⟨p₂, hp₂', heq.symm⟩)
          · exfalso; exact hnot.2 (Finset.mem_image.mpr ⟨p₁, hp₁', heq⟩)
          · exact hM_inj2 hp₁' hp₂' heq
      have hcard_lt : M.card < M'.card := by
        rw [Finset.card_insert_of_notMem hnew_not]; omega
      have hle := hM_max M' hM'_mem
      omega
    have hUsed_le : Used.card ≤ K := by
      calc Used.card ≤ M.card := Finset.card_image_le
        _ = Matched.card := (Finset.card_image_of_injOn hM_inj1).symm
        _ ≤ Req.card := Finset.card_le_card hMatched_sub
        _ ≤ K := hReq
    have hcard_cov := Finset.card_le_card hcov
    have hunion := Finset.card_union_le Blocked Used
    have hleR : (Req \ Matched).card ≤ K := le_trans (Finset.card_le_card Finset.sdiff_subset) hReq
    omega
  -- Extract the assignment function `assign : Id → Bucket` from `M`.
  classical
  have hdef : ∀ x ∈ Matched, ∃ z : Bucket, (x, z) ∈ M := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨⟨x', z⟩, hmem, rfl⟩
    exact ⟨z, hmem⟩
  obtain ⟨z₀⟩ := ‹Nonempty Bucket›
  let assign : Id → Bucket := fun x => if hx : x ∈ Matched then (hdef x hx).choose else z₀
  refine ⟨Matched, assign, hMatched_sub, hUnmatched_le, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ Matched := hx₁
    have hx₂' : x₂ ∈ Matched := hx₂
    have h1 : (x₁, assign x₁) ∈ M := by
      simp only [assign, hx₁', ↓reduceDIte]; exact (hdef x₁ hx₁').choose_spec
    have h2 : (x₂, assign x₂) ∈ M := by
      simp only [assign, hx₂', ↓reduceDIte]; exact (hdef x₂ hx₂').choose_spec
    exact congrArg Prod.fst (hM_inj2 h1 h2 heq)
  · intro x hx
    have hmem : (x, assign x) ∈ M := by
      simp only [assign, hx, ↓reduceDIte]; exact (hdef x hx).choose_spec
    exact ⟨Finset.mem_compl.mp (Finset.mem_product.mp (hM_sub hmem)).2, hM_adj _ hmem⟩

/-! ## 4. Binary-coefficient identifier polynomials & coincidence bound (`coloring.md` §§2, 4) -/

/-- Binary-coefficient polynomial over `ZMod p`:
`binPoly p L x = ∑ k < L, (if bit k of x then 1 else 0) * X^k`. -/
noncomputable def binPoly (p L x : ℕ) : Polynomial (ZMod p) :=
  ∑ k : Fin L, Polynomial.C (if natBits L x k then (1 : ZMod p) else 0) * Polynomial.X ^ k.1

lemma coeff_binPoly (p L x n : ℕ) :
    (binPoly p L x).coeff n =
      if h : n < L then (if natBits L x ⟨n, h⟩ then (1 : ZMod p) else 0) else 0 := by
  classical
  simp only [binPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < L
  · simp only [hn, ↓reduceDIte]
    have h1 : (∑ k : Fin L, if n = k.1 then (if natBits L x k then (1 : ZMod p) else 0) else 0) =
        ∑ k : Fin L, if k = ⟨n, hn⟩ then (if natBits L x k then (1 : ZMod p) else 0) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : n = k.1 ↔ k = ⟨n, hn⟩ := ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
      simp [hiff]
    rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hn, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : n ≠ k.1 := fun h => hn (h ▸ k.2)
    simp [hne]

lemma binPoly_ne_of_ne {p L x y : ℕ} [Fact p.Prime]
    (hx : x < 2 ^ L) (hy : y < 2 ^ L) (hxy : x ≠ y) :
    binPoly p L x ≠ binPoly p L y := by
  intro heq
  apply hxy
  apply natBits_inj hx hy
  ext k
  have hc := congrArg (fun P : Polynomial (ZMod p) => P.coeff k.1) heq
  rw [coeff_binPoly, coeff_binPoly] at hc
  simp only [k.2, ↓reduceDIte] at hc
  cases hx' : natBits L x k <;> cases hy' : natBits L y k
  · rfl
  · simp [hx', hy'] at hc
  · simp [hx', hy'] at hc
  · rfl

lemma natDegree_binPoly_lt {p L x : ℕ} (hL : 0 < L) :
    (binPoly p L x).natDegree < L := by
  by_cases h0 : binPoly p L x = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hL
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
    refine (Polynomial.degree_lt_iff_coeff_zero _ L).mpr fun m hm => ?_
    rw [coeff_binPoly]
    have hnot : ¬ m < L := by omega
    simp [hnot]

/-- Coincidence bound (`coloring.md` §4): for any prime `p > b` and distinct
identifiers `x ≠ y < 2^L`, the polynomials `binPoly p L x` and `binPoly p L y`
agree on at most `L - 1` arguments `j ∈ Fin b` (evaluated at `(j.1 + 1 : ZMod p)`). -/
theorem card_binPoly_coincidences_le {p L b x y : ℕ} [Fact p.Prime]
    (hL : 1 ≤ L) (hb : b < p) (hx : x < 2 ^ L) (hy : y < 2 ^ L) (hxy : x ≠ y) :
    (Finset.univ.filter (fun j : Fin b =>
      (binPoly p L x).eval ((j.1 + 1 : ℕ) : ZMod p) =
        (binPoly p L y).eval ((j.1 + 1 : ℕ) : ZMod p))).card ≤ L - 1 := by
  let Q : Polynomial (ZMod p) := binPoly p L x - binPoly p L y
  have hQ_ne : Q ≠ 0 := sub_ne_zero.mpr (binPoly_ne_of_ne hx hy hxy)
  have hQ_deg : Q.natDegree < L := by
    have h1 := natDegree_binPoly_lt (p := p) (L := L) (x := x) (by omega)
    have h2 := natDegree_binPoly_lt (p := p) (L := L) (x := y) (by omega)
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1 h2)
  let Hits := Finset.univ.filter (fun j : Fin b =>
    (binPoly p L x).eval ((j.1 + 1 : ℕ) : ZMod p) =
      (binPoly p L y).eval ((j.1 + 1 : ℕ) : ZMod p))
  let emb : Fin b → ZMod p := fun j => ((j.1 + 1 : ℕ) : ZMod p)
  have hemb_inj : Function.Injective emb := by
    intro j₁ j₂ heq
    have h1 : (j₁.1 + 1) % p = (j₂.1 + 1) % p := by
      have hv := congrArg ZMod.val heq
      dsimp only [emb] at hv
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact Fin.ext (by omega)
  have hsub : Hits.image emb ⊆ Q.roots.toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, sub_eq_zero]
    exact (Finset.mem_filter.mp hj).2
  calc Hits.card = (Hits.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ L - 1 := by omega

end DensityFolkman
