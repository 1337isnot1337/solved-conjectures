import Conjectures.LinearChordFraction.Extend

/-!
# The induction statement and the invariant of the construction (Section 3 of PROOF.md)
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

/-- The statement proved by induction on `r` in Section 3 of PROOF.md, with uniform constants:
for every ratio `R` and all `τ, η > 0` there are `Δ, γ > 0` such that for every large `M` and every
offset `o` there is a bipartite graph on `A, B` (vertices `≥ o`) with `|B| = M`, `R|A| ≤ M`, every
vertex of `B` of degree exactly `r`, maximum degree at most `Δ`, local sparsity `(γ M, η)` and the
path-cover estimate `P(τ, C)`. -/
def IndStmt (r : ℕ) (C : ℝ) : Prop :=
  ∀ (R : ℕ) (τ η : ℝ), 1 ≤ R → 0 < τ → 0 < η →
    ∃ (Δ : ℕ) (γ : ℝ), 0 < γ ∧ ∃ M0 : ℕ, ∀ M ≥ M0, ∀ o : ℕ,
      ∃ (A B : Finset ℕ) (G : SimpleGraph ℕ),
        (∀ x ∈ A ∪ B, o ≤ x) ∧ Disjoint A B ∧ B.card = M ∧ R * A.card ≤ M ∧ 1 ≤ A.card ∧
        M ≤ Δ * A.card ∧
        (∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) ∧
        (∀ b ∈ B, (A.filter (G.Adj b)).card = r) ∧
        (∀ v, (nb G (A ∪ B) v).card ≤ Δ) ∧ LS G (γ * M) η ∧ PP G τ C

/-- Constants of the invariant. -/
structure Cst where
  D : ℕ
  γ : ℝ
  lam : ℝ
  σ : ℝ
  Lc : ℕ

/-- Admissible constants. -/
def Valid (σm : ℝ) (c : Cst) : Prop :=
  0 < c.γ ∧ 0 < c.lam ∧ c.lam ≤ 1 / 2 ∧ 0 ≤ c.σ ∧ c.σ < σm

/-- `c'` is weaker than `c`. -/
def Weaker (c c' : Cst) : Prop :=
  c.D ≤ c'.D ∧ c'.γ ≤ c.γ ∧ c'.lam ≤ c.lam ∧ c.σ ≤ c'.σ ∧ c.Lc ≤ c'.Lc

lemma Weaker.refl (c : Cst) : Weaker c c := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- The invariant maintained by the construction. -/
structure Inv (r : ℕ) (τ C : ℝ) (K : ℕ) (c : Cst) (Z : Finset ℕ) (m : ℕ) (pc : ℕ → Att)
    (q : ℕ) : Prop where
  st : Struct Z pc q r τ C K
  degEq : ∀ i < q, ∀ b ∈ (pc i).B, ((pc i).A.filter ((pc i).G.Adj b)).card = r
  lower : ∀ i < q, ∀ x ∈ (pc i).A ∪ (pc i).B, ∀ z ∈ Z, z < x
  Asmall : ∀ i < q, 4 * (pc i).A.card ≤ m
  maxdeg : ∀ v, (nb (Hg pc q) (Vs Z pc q) v).card ≤ c.D
  ls : LS (Hg pc q) (c.γ * m) c.σ
  last : ∀ i, i + 1 = q → c.lam * m ≤ (pc i).A.card
  size : (Vs Z pc q).card ≤ c.Lc * m

lemma Inv.mono {r : ℕ} {τ C : ℝ} {K : ℕ} {c c' : Cst} {Z : Finset ℕ} {m : ℕ} {pc : ℕ → Att}
    {q : ℕ} (h : Inv r τ C K c Z m pc q) (hw : Weaker c c') : Inv r τ C K c' Z m pc q := by
  obtain ⟨hD, hγ, hl, hσ, hL⟩ := hw
  refine ⟨h.st, h.degEq, h.lower, h.Asmall, fun v => le_trans (h.maxdeg v) hD,
    h.ls.mono (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)) hσ, ?_,
    le_trans h.size (Nat.mul_le_mul_right _ hL)⟩
  intro i hi
  exact le_trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (h.last i hi)

lemma Inv.hg_in {r : ℕ} {τ C : ℝ} {K : ℕ} {c : Cst} {Z : Finset ℕ} {m : ℕ} {pc : ℕ → Att}
    {q : ℕ} (h : Inv r τ C K c Z m pc q) {x y : ℕ} (hxy : (Hg pc q).Adj x y) :
    x ∈ Vs Z pc q ∧ y ∈ Vs Z pc q :=
  Hg_in_Vs (fun _ hi _ _ hh => h.st.G_mem hi hh) h.st.fZ hxy

/-- Attaching one more piece preserves the structural conditions. -/
lemma struct_extend {Z : Finset ℕ} {pc : ℕ → Att} {q r : ℕ} {τ C : ℝ} {K : ℕ}
    (hS : Struct Z pc q r τ C K) (P : Att)
    (hfresh : Disjoint (P.A ∪ P.B) (Vs Z pc q)) (hdAB : Disjoint P.A P.B)
    (hGedge : ∀ x y, P.G.Adj x y → (x ∈ P.A ∧ y ∈ P.B) ∨ (x ∈ P.B ∧ y ∈ P.A))
    (hfinj : Set.InjOn P.f P.B) (hfZ : ∀ b ∈ P.B, P.f b ∈ Z)
    (hdegB : ∀ b ∈ P.B, (P.A.filter (P.G.Adj b)).card ≤ r) (hPP : PP P.G (τ / 2) C)
    (hApos : 1 ≤ P.A.card) (hAhalf : ∀ i, i + 1 = q → 2 * P.A.card ≤ (pc i).A.card)
    (hLS : LS (Hg pc q) (K * P.A.card) (τ / 2)) (hSep : Sep (Hg pc q) (P.B.image P.f) K) :
    Struct Z (Function.update pc q P) (q + 1) r τ C K := by
  have hlt : ∀ i < q, Function.update pc q P i = pc i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  have hq : Function.update pc q P q = P := Function.update_self _ _ _
  have hHg : ∀ i ≤ q, Hg (Function.update pc q P) i = Hg pc i := fun i hi =>
    Hg_congr (fun j hj => hlt j (by omega))
  have hVs : ∀ i ≤ q, Vs Z (Function.update pc q P) i = Vs Z pc i := fun i hi =>
    Vs_congr (fun j hj => hlt j (by omega))
  have cases : ∀ i < q + 1, i < q ∨ i = q := fun i hi => by omega
  constructor
  · intro i hi
    rcases cases i hi with h | rfl
    · rw [hlt i h, hVs i h.le]; exact hS.fresh i h
    · rw [hq, hVs i le_rfl]; exact hfresh
  · intro i hi
    rcases cases i hi with h | rfl
    · rw [hlt i h]; exact hS.dAB i h
    · rw [hq]; exact hdAB
  · intro i hi
    rcases cases i hi with h | rfl
    · rw [hlt i h]; exact hS.Gedge i h
    · rw [hq]; exact hGedge
  · intro i hi
    rcases cases i hi with h | rfl
    · rw [hlt i h]; exact hS.finj i h
    · rw [hq]; exact hfinj
  · intro i hi
    rcases cases i hi with h | rfl
    · rw [hlt i h]; exact hS.fZ i h
    · rw [hq]; exact hfZ
  · intro i hi
    rcases cases i hi with h | rfl
    · rw [hlt i h]; exact hS.degB i h
    · rw [hq]; exact hdegB
  · intro i hi
    rcases cases i hi with h | rfl
    · rw [hlt i h]; exact hS.PPi i h
    · rw [hq]; exact hPP
  · intro i hi
    rcases cases i hi with h | rfl
    · rw [hlt i h]; exact hS.Apos i h
    · rw [hq]; exact hApos
  · intro i hi
    by_cases h : i + 1 < q
    · rw [hlt i (by omega), hlt (i + 1) h]; exact hS.Ahalf i h
    · have h' : i + 1 = q := by omega
      rw [hlt i (by omega), h', hq]; exact hAhalf i h'
  · intro i hi
    rcases cases i hi with h | rfl
    · rw [hlt i h, hHg i h.le]; exact hS.LSi i h
    · rw [hq, hHg i le_rfl]; exact hLS
  · intro i hi
    rcases cases i hi with h | rfl
    · rw [hlt i h, hHg i h.le]; exact hS.Sepi i h
    · rw [hq, hHg i le_rfl]; exact hSep

end

end LinearChordFraction
