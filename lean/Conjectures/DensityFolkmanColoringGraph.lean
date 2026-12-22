import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanDefs
import Conjectures.DensityFolkmanAccounting
import Conjectures.DensityFolkmanRouting
import Conjectures.DensityFolkmanCircuit

/-!
# Deletion-Resistant Low-Chromatic Graph: Parameters & Bit/Tree Primitives (`coloring.md` §§2–3)

Provides the parameter structure and finite bit/tree primitives underlying the
deletion-resistant low-chromatic graph `FGraph` of
`results/bollobas-erdos-tuza-maximum-sets/coloring.md` §§2–3:
1. Binary-value evaluation (`bitsVal`), MSB-pivot comparison equivalences
   (`bitsVal_lt_iff_msb`, `bitsVal_le_iff_msb`), and `natBits` inversion.
2. `Addr t` binary-tree ancestor cut equivalence (`AddrTreeCuts`,
   `addrTreeCuts_injOn`, `exists_addrTreeCuts_of_strictMono`).
3. `ColoringParams` bundling the stage family of `SparseAssignmentGraph`s,
   sender/relay index types (`Snd`, `Rly`), active slot counts (`bS`, `bRin`,
   `bRout`, `rlySlots`), total ordinary unit count (`totalUnits`), and
   butterfly address stepping (`stepAddr`).
-/

namespace DensityFolkman

open Finset SimpleGraph

/-! ## 1. Little-endian `bitsVal` & MSB comparison characterization -/

/-- Value of a little-endian `L`-bit vector `m : Fin L → Bool`. -/
def bitsVal (L : ℕ) (m : Fin L → Bool) : ℕ :=
  ∑ i : Fin L, if m i then 2 ^ i.1 else 0

lemma bitsVal_lt_pow (L : ℕ) (m : Fin L → Bool) : bitsVal L m < 2 ^ L := by
  induction L with
  | zero => simp [bitsVal]
  | succ L ih =>
    unfold bitsVal
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i : Fin L => m i.castSucc)
    dsimp only [bitsVal] at h1
    have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
    cases m (Fin.last L) <;> simp <;> omega

lemma bitsVal_natBits {L x : ℕ} (hx : x < 2 ^ L) : bitsVal L (natBits L x) = x := by
  induction L generalizing x with
  | zero => simp at hx; simp [bitsVal, hx]
  | succ L ih =>
    unfold bitsVal
    rw [Fin.sum_univ_succ]
    have h0 : (if natBits (L + 1) x 0 then 2 ^ (0 : Fin (L + 1)).1 else 0) = x % 2 := by
      simp only [natBits, Fin.val_zero, pow_zero, Nat.div_one, beq_iff_eq]
      by_cases h : x % 2 = 1
      · simp [h]
      · simp [h]; omega
    have hrest : (∑ i : Fin L, if natBits (L + 1) x i.succ then 2 ^ i.succ.1 else 0) =
        2 * bitsVal L (natBits L (x / 2)) := by
      unfold bitsVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hbit : natBits (L + 1) x i.succ = natBits L (x / 2) i := by
        simp only [natBits, Fin.val_succ]
        rw [show 2 ^ (i.1 + 1) = 2 * 2 ^ i.1 by ring, ← Nat.div_div_eq_div_mul]
      rw [hbit]
      split_ifs <;> simp [pow_succ, mul_comm]
    have hx' : x / 2 < 2 ^ L :=
      Nat.div_lt_of_lt_mul (by linarith [show 2 ^ (L + 1) = 2 * 2 ^ L by ring])
    rw [h0, hrest, ih hx']
    have := Nat.div_add_mod x 2
    omega

private lemma fin_eq_last_or_castSucc {L : ℕ} (k : Fin (L + 1)) :
    k = Fin.last L ∨ ∃ k' : Fin L, k = k'.castSucc := by
  by_cases h : k.1 = L
  · left; exact Fin.ext h
  · right; exact ⟨⟨k.1, by omega⟩, Fin.ext rfl⟩

/-- MSB-comparison characterization: `bitsVal L m < bitsVal L c` iff there is a
highest bit `d : Fin L` where `m` and `c` differ, with `m d = false` and `c d = true`. -/
lemma bitsVal_lt_iff_msb (L : ℕ) (m c : Fin L → Bool) :
    bitsVal L m < bitsVal L c ↔
      ∃ d : Fin L, (∀ k : Fin L, d < k → m k = c k) ∧ m d = false ∧ c d = true := by
  induction L with
  | zero => simp [bitsVal]
  | succ L ih =>
    have hsplit : ∀ f : Fin (L + 1) → Bool,
        bitsVal (L + 1) f = bitsVal L (fun i => f i.castSucc) +
          (if f (Fin.last L) then 2 ^ L else 0) := by
      intro f; unfold bitsVal; rw [Fin.sum_univ_castSucc]; rfl
    rw [hsplit m, hsplit c]
    have hm_lt := bitsVal_lt_pow L (fun i => m i.castSucc)
    have hc_lt := bitsVal_lt_pow L (fun i => c i.castSucc)
    cases hmL : m (Fin.last L) <;> cases hcL : c (Fin.last L)
    · -- both false at MSB `L`
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [ih]
      constructor
      · rintro ⟨d, hgt, hmd, hcd⟩
        refine ⟨d.castSucc, fun k hk => ?_, hmd, hcd⟩
        rcases fin_eq_last_or_castSucc k with rfl | ⟨k', rfl⟩
        · exact hmL.trans hcL.symm
        · exact hgt k' (Fin.castSucc_lt_castSucc_iff.mp hk)
      · rintro ⟨d, hgt, hmd, hcd⟩
        rcases fin_eq_last_or_castSucc d with rfl | ⟨d', rfl⟩
        · simp [hcL] at hcd
        · exact ⟨d', fun k hk => hgt k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hk), hmd, hcd⟩
    · -- `m L = false`, `c L = true`: strictly less!
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor
      · intro _
        refine ⟨Fin.last L, fun k hk => ?_, hmL, hcL⟩
        exact absurd hk (not_lt_of_ge (Fin.le_last k))
      · intro _; omega
    · -- `m L = true`, `c L = false`: strictly greater!
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor
      · intro h; omega
      · rintro ⟨d, hgt, hmd, hcd⟩
        rcases fin_eq_last_or_castSucc d with rfl | ⟨d', rfl⟩
        · simp [hmL] at hmd
        · have heq := hgt (Fin.last L) (Fin.castSucc_lt_last d')
          simp [hmL, hcL] at heq
    · -- both true at MSB `L`
      simp only [↓reduceIte, Nat.add_lt_add_iff_right]
      rw [ih]
      constructor
      · rintro ⟨d, hgt, hmd, hcd⟩
        refine ⟨d.castSucc, fun k hk => ?_, hmd, hcd⟩
        rcases fin_eq_last_or_castSucc k with rfl | ⟨k', rfl⟩
        · exact hmL.trans hcL.symm
        · exact hgt k' (Fin.castSucc_lt_castSucc_iff.mp hk)
      · rintro ⟨d, hgt, hmd, hcd⟩
        rcases fin_eq_last_or_castSucc d with rfl | ⟨d', rfl⟩
        · simp [hmL] at hmd
        · exact ⟨d', fun k hk => hgt k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hk), hmd, hcd⟩

/-- Injectivity of `bitsVal L`. -/
lemma bitsVal_inj (L : ℕ) {m c : Fin L → Bool} (h : bitsVal L m = bitsVal L c) : m = c := by
  by_contra hne
  have hex : ∃ k : Fin L, m k ≠ c k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let S := (Finset.univ : Finset (Fin L)).filter (fun k => m k ≠ c k)
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let d := S.max' hSne
  have hd_mem : d ∈ S := Finset.max'_mem S hSne
  have hd_ne : m d ≠ c d := (Finset.mem_filter.mp hd_mem).2
  have hgt : ∀ k : Fin L, d < k → m k = c k := by
    intro k hk
    by_contra hk_ne
    have hle := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_ne⟩)
    exact not_lt_of_ge hle hk
  cases hm : m d <;> cases hc : c d
  · exact hd_ne (hm.trans hc.symm)
  · have hlt := (bitsVal_lt_iff_msb L m c).mpr ⟨d, hgt, hm, hc⟩
    omega
  · have hlt := (bitsVal_lt_iff_msb L c m).mpr ⟨d, fun k hk => (hgt k hk).symm, hc, hm⟩
    omega
  · exact hd_ne (hm.trans hc.symm)

lemma bitsVal_le_iff_msb (L : ℕ) (m c : Fin L → Bool) :
    bitsVal L m ≤ bitsVal L c ↔
      (∀ k : Fin L, m k = c k) ∨
      ∃ d : Fin L, (∀ k : Fin L, d < k → m k = c k) ∧ m d = false ∧ c d = true := by
  rw [Nat.le_iff_lt_or_eq, bitsVal_lt_iff_msb, or_comm]
  constructor
  · rintro (heq | hlt)
    · left; exact congrFun (bitsVal_inj L heq)
    · exact Or.inr hlt
  · rintro (hall | hlt)
    · left; congr 1; exact funext hall
    · exact Or.inr hlt

lemma bitsVal_pos_iff (L : ℕ) (m : Fin L → Bool) :
    0 < bitsVal L m ↔ ∃ k : Fin L, m k = true := by
  constructor
  · intro hpos
    by_contra hall; push Not at hall
    have hm0 : ∀ k : Fin L, m k = false := fun k => Bool.eq_false_iff.mpr (hall k)
    have : bitsVal L m = 0 := by simp [bitsVal, hm0]
    omega
  · rintro ⟨k, hk⟩
    have hle : (if m k then 2 ^ k.1 else 0) ≤ bitsVal L m := by
      unfold bitsVal
      exact Finset.single_le_sum (f := fun i : Fin L => if m i then 2 ^ i.1 else 0)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
    simp only [hk, ↓reduceIte] at hle
    have hpow : 0 < 2 ^ k.1 := by positivity
    omega

/-! ## 2. `Addr t` binary-tree ordering (`routing.md` §4) -/

/-- Big-endian natural value of `a : Addr t` (bit `0` is MSB, bit `t - 1` is LSB). -/
def addrVal {t : ℕ} (a : Addr t) : ℕ :=
  ∑ i : Fin t, if a i then 2 ^ (t - 1 - i.1) else 0

lemma addrVal_lt_iff_first_diff {t : ℕ} (a b : Addr t) :
    addrVal a < addrVal b ↔
      ∃ d : Fin t, (∀ i : Fin t, i < d → a i = b i) ∧ a d = false ∧ b d = true := by
  let rev : Fin t ≃ Fin t := Fin.revPerm
  have heq : ∀ x : Addr t, addrVal x = bitsVal t (fun i => x (rev i)) := by
    intro x
    unfold addrVal bitsVal
    refine (Fintype.sum_equiv rev _ _ fun i => ?_).symm
    simp only [rev, Fin.revPerm_apply, Fin.val_rev]
    congr 2
    have := i.2; omega
  rw [heq a, heq b, bitsVal_lt_iff_msb]
  constructor
  · rintro ⟨d, hgt, hda, hdb⟩
    refine ⟨rev d, fun i hi => ?_, hda, hdb⟩
    have hlt : d < rev i := by
      have h1 : (rev i).1 = t - 1 - i.1 := by simp [rev, Fin.val_rev]; omega
      have h2 : (rev d).1 = t - 1 - d.1 := by simp [rev, Fin.val_rev]; omega
      have hi' : i.1 < (rev d).1 := hi
      change d.1 < (rev i).1
      have := i.2; have := d.2; omega
    simpa [rev] using hgt (rev i) hlt
  · rintro ⟨d, hlt, hda, hdb⟩
    refine ⟨rev d, fun k hk => ?_, by simpa [rev] using hda, by simpa [rev] using hdb⟩
    apply hlt (rev k)
    change (rev k).1 < d.1
    have h1 : (rev k).1 = t - 1 - k.1 := by simp [rev, Fin.val_rev]; omega
    have h2 : (rev d).1 = t - 1 - d.1 := by simp [rev, Fin.val_rev]; omega
    have hk' : (rev d).1 < k.1 := hk
    have := k.2; have := d.2; omega

/-- Consistency of per-output cut assignments `cut : Addr t → Fin t → ℕ`:
two outputs in `O` sharing their prefix above depth `d` carry the same cut value
at depth `d`, left outputs satisfy `w a ≤ cut a d`, and right outputs satisfy
`cut a d < w a`. -/
def AddrTreeCuts {t : ℕ} (O : Finset (Addr t)) (w : Addr t → ℕ)
    (cut : Addr t → Fin t → ℕ) : Prop :=
  (∀ a ∈ O, ∀ b ∈ O, ∀ d : Fin t, (∀ i : Fin t, i < d → a i = b i) → cut a d = cut b d) ∧
  (∀ a ∈ O, ∀ d : Fin t, a d = false → w a ≤ cut a d) ∧
  (∀ a ∈ O, ∀ d : Fin t, a d = true → cut a d < w a)

theorem addrTreeCuts_injOn {t : ℕ} (O : Finset (Addr t)) (w : Addr t → ℕ)
    (cut : Addr t → Fin t → ℕ) (h : AddrTreeCuts O w cut) :
    Set.InjOn w (O : Set (Addr t)) := by
  intro a ha b hb heq
  by_contra hne
  have hex : ∃ i : Fin t, a i ≠ b i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let S := (Finset.univ : Finset (Fin t)).filter (fun i => a i ≠ b i)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let d := S.min' hSne
  have hd_ne : a d ≠ b d := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hpref : ∀ i : Fin t, i < d → a i = b i := by
    intro i hi
    by_contra hne'
    have hle := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
    exact not_lt_of_ge hle hi
  have hcut : cut a d = cut b d := h.1 a ha b hb d hpref
  cases ha' : a d <;> cases hb' : b d
  · exact hd_ne (ha'.trans hb'.symm)
  · have h1 := h.2.1 a ha d ha'
    have h2 := h.2.2 b hb d hb'
    omega
  · have h1 := h.2.1 b hb d hb'
    have h2 := h.2.2 a ha d ha'
    omega
  · exact hd_ne (ha'.trans hb'.symm)

theorem exists_addrTreeCuts_of_strictMono {t : ℕ} (O : Finset (Addr t)) (w : Addr t → ℕ)
    (hpos : ∀ a ∈ O, 0 < w a)
    (hmono : ∀ a ∈ O, ∀ b ∈ O, addrVal a < addrVal b → w a < w b) :
    ∃ cut : Addr t → Fin t → ℕ,
      AddrTreeCuts O w cut ∧
      ∀ a ∈ O, ∀ d : Fin t, cut a d = 0 ∨ ∃ b ∈ O, cut a d = w b := by
  classical
  let leftSet : Addr t → Fin t → Finset (Addr t) := fun a d =>
    O.filter (fun b => (∀ i : Fin t, i < d → b i = a i) ∧ b d = false)
  let cut : Addr t → Fin t → ℕ := fun a d =>
    if h : (leftSet a d).Nonempty then ((leftSet a d).image w).max' (h.image w) else 0
  refine ⟨cut, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a _ b _ d hpref
    have heq : leftSet a d = leftSet b d := by
      ext x; simp only [leftSet, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hp, hd⟩; exact ⟨hx, fun i hi => (hp i hi).trans (hpref i hi), hd⟩
      · rintro ⟨hx, hp, hd⟩; exact ⟨hx, fun i hi => (hp i hi).trans (hpref i hi).symm, hd⟩
    simp only [cut, heq]
  · intro a ha d had
    have hmem : a ∈ leftSet a d := Finset.mem_filter.mpr ⟨ha, fun _ _ => rfl, had⟩
    have hne : (leftSet a d).Nonempty := ⟨a, hmem⟩
    simp only [cut, hne, ↓reduceDIte]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem w hmem)
  · intro a ha d had
    by_cases hne : (leftSet a d).Nonempty
    · simp only [cut, hne, ↓reduceDIte]
      have hmax := Finset.max'_mem ((leftSet a d).image w) (hne.image w)
      rcases Finset.mem_image.mp hmax with ⟨b, hb, hwb⟩
      rw [← hwb]
      rcases Finset.mem_filter.mp hb with ⟨hbO, hbpref, hbd⟩
      have hlt : addrVal b < addrVal a :=
        (addrVal_lt_iff_first_diff b a).mpr ⟨d, hbpref, hbd, had⟩
      exact hmono b hbO a ha hlt
    · simp only [cut, hne, ↓reduceDIte]
      exact hpos a ha
  · intro a _ d
    by_cases hne : (leftSet a d).Nonempty
    · right
      simp only [cut, hne, ↓reduceDIte]
      have hmax := Finset.max'_mem ((leftSet a d).image w) (hne.image w)
      rcases Finset.mem_image.mp hmax with ⟨b, hb, hwb⟩
      exact ⟨b, (Finset.mem_filter.mp hb).1, hwb.symm⟩
    · left; simp only [cut, hne, ↓reduceDIte]

/-! ## 3. Concrete Parameters & Graph Construction (`coloring.md` §§2–3) -/

/-- Bundle of parameters for constructing the coloring-lemma graph `F` at order `N`. -/
structure ColoringParams where
  N : ℕ
  L : ℕ
  D : ℕ
  H : ℕ
  b : ℕ
  p : ℕ
  hp : Fact p.Prime
  numStages : ℕ
  hN : 2 ≤ N
  hL : 10 ≤ L
  h2N : 2 * N < 2 ^ L
  hD : 1 ≤ D
  hH : 1 ≤ H
  hH_le : H ≤ N
  hb_eq : b = 2 * D * L ^ 2 + 10
  hp_gt : b < p
  hp_le : p ≤ 2 * b
  hnumStages : numStages = Nat.log 2 H + 1
  hnumStages_le : numStages ≤ L
  stages : ∀ s : Fin numStages, SparseAssignmentGraph L (H / 2 ^ s.1) D D
  /-- Number of butterfly address bits `t` with `1 ≤ t ≤ L`, `M = 2^t ≥ #Snd, 100 H`. -/
  t : ℕ
  ht1 : 1 ≤ t
  htL : t ≤ L

attribute [instance] ColoringParams.hp

namespace ColoringParams

variable (P : ColoringParams)

/-- Stage threshold `K_s = ⌊H / 2^s⌋ ≥ 1`. -/
def stageK (s : Fin P.numStages) : ℕ := P.H / 2 ^ s.1

lemma stageK_pos (s : Fin P.numStages) : 1 ≤ P.stageK s := by
  have h1 : s.1 ≤ Nat.log 2 P.H := by have := Nat.lt_of_lt_of_eq s.2 P.hnumStages; omega
  have h2 : 2 ^ s.1 ≤ P.H := le_trans (Nat.pow_le_pow_right (by norm_num) h1)
    (Nat.pow_log_le_self 2 (by have := P.hH; omega))
  exact Nat.div_pos h2 (by positivity)

/-- Number of senders per bucket at stage `s`: `B_K = ⌈100 H / K⌉`. -/
def stageCopies (s : Fin P.numStages) : ℕ := (100 * P.H + P.stageK s - 1) / P.stageK s

lemma stageCopies_pos (s : Fin P.numStages) : 0 < P.stageCopies s := by
  have hk := P.stageK_pos s
  have : P.stageK s ≤ 100 * P.H + P.stageK s - 1 := by
    have := P.hH; omega
  exact Nat.div_pos this (by omega)

/-- Index of all senders across all stages. -/
abbrev Snd := Σ s : Fin P.numStages, Fin (P.stages s).numBuckets × Fin (P.stageCopies s)

/-- Number of copies per internal position of the butterfly network: `R_net = L^2`. -/
def R_net : ℕ := P.L ^ 2

lemma R_net_pos : 0 < P.R_net := by have := P.hL; dsimp only [R_net]; positivity

/-- Relay index `(col, addr, copy)` with `copy = 0` at inputs (`col = 0`) and outputs (`col = 2t`). -/
abbrev Rly :=
  { q : Fin (2 * P.t + 1) × Addr P.t × Fin P.R_net //
      (q.1.1 = 0 ∨ q.1.1 = 2 * P.t) → q.2.2.1 = 0 }

/-- Active slot count of every sender:
- `0` = port
- `1..L` = message bits
- `L+1, L+2, L+3` = positivity, `≤ N`, and self-exclusion checks
- `L+4 .. L+3+D` = circuit wire bits
- `L+4+D .. L+3+2D` = circuit gate tuples
- `L+4+2D .. L+3+2D+b*(L+1)` = polynomial prefix sums (`k = L` is test slot `j`!)
- remaining `b*L` = polynomial evaluation step slots. -/
def bS : ℕ := 4 + P.L + 2 * P.D + P.b * (2 * P.L + 1)

/-- Active slot count of an internal/input relay (`col < 2t`): port + `L` msg bits + `L` fwd slots. -/
def bRin : ℕ := 1 + 2 * P.L

/-- Active slot count of an output relay (`col = 2t`): `L` msg bits + `t * (2L + 1)` cut/cmp slots. -/
def bRout : ℕ := P.L + P.t * (2 * P.L + 1)

/-- Number of active slots (= ordinary units) of relay `r`. -/
def rlySlots (r : P.Rly) : ℕ := if r.1.1.1 = 2 * P.t then P.bRout else P.bRin

/-- Total number of ordinary units across all senders and relays. -/
def totalUnits : ℕ :=
  Fintype.card P.Snd * (P.bS - 1) + ∑ r : P.Rly, P.rlySlots r

/-- Butterfly next-step destination address from `(col, addr)` given `flip : Bool`. -/
def stepAddr (col : Fin (2 * P.t + 1)) (addr : Addr P.t) (flip : Bool) : Addr P.t :=
  fun i => if i.1 = col.1 % P.t then (if flip then !addr i else addr i) else addr i

lemma stepAddr_isButterfly {col : Fin (2 * P.t + 1)} (addr : Addr P.t) (flip : Bool) :
    IsButterflyStep col.1 addr (P.stepAddr col addr flip) := by
  intro i hi
  simp [stepAddr, hi]

lemma stepAddr_inj_of_eq {col : Fin (2 * P.t + 1)} {a₁ a₂ : Addr P.t} {f₁ f₂ : Bool}
    (hbit : a₁ ⟨col.1 % P.t, Nat.mod_lt _ P.ht1⟩ = a₂ ⟨col.1 % P.t, Nat.mod_lt _ P.ht1⟩)
    (heq : P.stepAddr col a₁ f₁ = P.stepAddr col a₂ f₂) : a₁ = a₂ := by
  ext i
  by_cases hi : i.1 = col.1 % P.t
  · have hi_eq : i = ⟨col.1 % P.t, Nat.mod_lt _ P.ht1⟩ := Fin.ext hi
    rw [hi_eq]; exact hbit
  · have := congrFun heq i
    simpa [stepAddr, hi] using this

end ColoringParams

end DensityFolkman
