module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraControl.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraColor

/-!
Section 2. Collision estimate for a whole family of multipliers.
The color set has size bounded by a constant times the d-th root of p.
-/

@[expose] public section

namespace Erdos66.Radicals.Model

open Finset

variable {M : Model} {p l k N H K : ℕ}

/-- The reference pair has radius z. The tested radii can be either sign of a
prescribed multiple of z. Distinct squares are tested in the auxiliary field. -/
def Controls {ι : Type} (φ : M.R →+* ZMod p) (l H k : ℕ) [Fact l.Prime]
    (C : ZMod p → ι) : Prop :=
  ∀ {I : Type} (T : Finset I) (t z : ZMod p) (r : I → ZMod p) (A B : I → M.R),
    z ≠ 0 → C (t + z) = C (t - z) →
    (∀ i ∈ T, C (t + r i) = C (t - r i)) →
    (∀ i ∈ T, Box M.e (A i) H ∧ Box M.e (B i) H) →
    (∀ i ∈ T, (φ (B i) * r i) ^ 2 = (φ (A i) * z) ^ 2) →
    (∀ ψ : M.R →+* ZMod l,
      (∀ i ∈ T, ψ (A i) ≠ 0 ∧ ψ (B i) ≠ 0) ∧
      Set.InjOn (fun i ↦ (ψ (A i) / ψ (B i)) ^ 2) (T : Set I)) →
    T.card < k

theorem controlled_packets [Fact p.Prime] [Fact l.Prime] (E : Expansion M (k ^ 2) l p)
    (hp : 2 < p) (hps : (M.C * N) ^ M.D < p) (hl : 2 < l)
    (hlK : l ^ (k ^ 2) ≤ K * N) (hs : M.Splits l) (H : ℕ) :
    ∃ C : ZMod p → Packet M (k ^ 2) (M.bins (k ^ 2) H K) l, Controls E.φ l H k C := by
  classical
  obtain ⟨ev, he⟩ := hs
  obtain ⟨C, hc⟩ := Erdos66.exists_layered_coloring l hl k
  refine ⟨E.packet (M.bins_pos _ H K) ev C, ?_⟩
  intro I T t z r A B hz hcZ hcR hbox heq hψ
  obtain ⟨j, hj⟩ := E.direction_ne hp ev he t z hz
  obtain ⟨hne, hi⟩ := hψ (ev j)
  let f := fun i ↦ ev j (A i) / ev j (B i)
  have hinj : Set.InjOn f (T : Set I) := by
    intro i h i' h' hf
    exact hi h h' (congrArg (fun x ↦ x ^ 2) hf)
  rw [← card_image_iff.mpr hinj]
  apply hc (E.vector (ev j) t) _ hj
  · intro x hx
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    exact div_ne_zero (hne i h).1 (hne i h).2
  · intro x hx y hy hxy
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    obtain ⟨i', h', rfl⟩ := mem_image.mp hy
    exact congrArg f (hi h h' hxy)
  · intro x hx
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    exact E.norm_collision hps (by omega) hlK ev C t z (r i)
      (hbox i h).1 (hbox i h).2 hcZ (hcR i h) (heq i h) j (hne i h).2

theorem controlled_coloring [Fact p.Prime] [Fact l.Prime] (φ : M.R →+* ZMod p)
    (hp : 2 < p) (hps : (M.C * N) ^ M.D < p) (hpl : p ≤ (2 * M.C * N) ^ M.D)
    (hN : 2 ≤ N) (hl : 2 < l) (hls : 2 * (M.radius * N) < l ^ (k ^ 2))
    (hlK : l ^ (k ^ 2) ≤ K * N) (hs : M.Splits l) (H : ℕ) :
    ∃ C : ZMod p → Fin (M.count (k ^ 2) (M.bins (k ^ 2) H K) l),
      Controls φ l H k C := by
  classical
  let d := k ^ 2
  let W := M.bins d H K
  obtain ⟨E, hE⟩ := expansion φ hp hps hpl hN (by omega) hls
  obtain ⟨C, hc⟩ := controlled_packets E hp hps hl hlK hs H
  have hcard : Fintype.card (Packet M d W l) = M.count d W l := by
    simp only [Packet, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, count, D]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun a ↦ e (C a), ?_⟩
  intro I T t z r A B hz hZ hR hb he hψ
  apply hc T t z r A B hz (e.injective hZ) (fun i h ↦ e.injective (hR i h)) hb _ hψ
  rwa [hE]

def factor (M : Model) (d H K : ℕ) : ℕ :=
  (((2 * M.bins d H K) ^ M.D) ^ d) ^ d * K ^ M.D

theorem count_le {d : ℕ} (hps : (M.C * N) ^ M.D < p)
    (hlK : l ^ d ≤ K * N) (H : ℕ) :
    M.count d (M.bins d H K) l ^ d ≤ M.factor d H K * p := by
  unfold count factor
  rw [mul_pow, mul_assoc, ← pow_mul l, mul_comm M.D d, pow_mul l]
  apply Nat.mul_le_mul_left
  have hN := Nat.le_mul_of_pos_left N M.hC
  have hn : N ^ M.D ≤ p := (Nat.pow_le_pow_left hN _).trans hps.le
  exact (Nat.pow_le_pow_left hlK M.D).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hn)

end Erdos66.Radicals.Model
