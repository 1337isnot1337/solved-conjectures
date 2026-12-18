import Conjectures.FastJLWalsh
import Conjectures.FastJLSplit

/-! A layer permutes inputs and then applies parallel Walsh gates.
Output and input labels refer to the same coordinate system at a cut. -/
namespace FastJL
open Finset Real Equiv
open scoped Classical
noncomputable section

structure Layer (I : Type) [Fintype I] (r : ℕ) (ρ : ℝ) where
  J : Type
  finite : Fintype J
  f : I → J
  g : I → J
  A : Rotation I
  split : ∀ s : Finset I, s.card ≤ r → Split g f s
  row : ∀ (x : V I) (i : I), 8*|A.act x i| ≤ ρ * ∑ j ∈ fiber f univ (g i), |x j|

attribute [instance] Layer.finite

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {r B n : ℕ} {ρ : ℝ}

theorem gate_sum (e : I ≃ J × K) (j : J) (v : I → ℝ) :
    ∑ i ∈ fiber (fun i => (e i).1) univ j, v i = ∑ k, v (e.symm (j,k)) := by
  rw [fiber,sum_filter,← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type,apply_symm_apply]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp
  intro l _ hl
  simp [hl]

theorem gate_card (e : I ≃ J × K) :
    Gates (fun i => (e i).1) (Fintype.card K) := by
  intro j
  have h := gate_sum e j (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact le_of_eq (Nat.cast_injective (R:=ℝ) h)

def wired (e : I ≃ J × K) (σ : Perm I) (H : Rotation K) :=
  (Rotation.perm σ).seq ((H.copies J).rename e)

theorem wired_flat (e : I ≃ J × K) (σ : Perm I) {H : Rotation K} (h : Flat H)
    (hb : 0 < Fintype.card K) (hh : 8 ≤ ρ * √(Fintype.card K:ℝ))
    (x : V I) (i : I) : 8 * |(wired e σ H).act x i| ≤ ρ *
      ∑ j ∈ fiber ((fun j => (e j).1) ∘ σ) univ (e i).1, |x j| := by
  erw [gate_sum (σ.trans e) (e i).1 (fun j => |x j|)]
  let y (k : K) := x (σ.symm (e.symm ((e i).1,k)))
  have hρ : 0 ≤ ρ := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ ρ * √(Fintype.card K:ℝ))
    (by positivity)
  refine (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y (e i).2) hρ

theorem layer_of_flat (e : I ≃ J × K) {H : Rotation K} (h : Flat H)
    (hc : H.cost ≤ 3*n*(Fintype.card K:ℝ))
    (hb : 2 ≤ Fintype.card K) (hh : 8 ≤ ρ * √(Fintype.card K:ℝ))
    (hr : Fintype.card K^8*r ≤ Fintype.card I) :
    ∃ L : Layer I r ρ, L.A.cost ≤ 3*n*(Fintype.card I:ℝ) := by
  have hi := Fintype.card_congr e
  rw [Fintype.card_prod] at hi
  have hj : Fintype.card J ≤ Fintype.card I := by
    rw [hi]
    exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨σ,hσ⟩ := wiring (gate_card e) hb hj hr
  refine ⟨⟨J,inferInstance,(fun i => (e i).1) ∘ σ,fun i => (e i).1,wired e σ H,
    fun _ hs => split_wires hσ hs,wired_flat e σ h (by omega) hh⟩,?_⟩
  change 0 + Fintype.card J * H.cost ≤ _
  rw [zero_add,hi,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)

theorem layer (hN : Fintype.card I = (Fintype.card I / B)*B) (hn : 2^n = B)
    (hb : 2 ≤ B) (hh : 8 ≤ ρ * √(B:ℝ)) (hr : B^8*r ≤ Fintype.card I) :
    ∃ L : Layer I r ρ, L.A.cost ≤ 3*n*(Fintype.card I:ℝ) := by
  obtain ⟨K,ft,H,hk,h,hc⟩ := walsh n
  rw [hn] at hk
  let e : I ≃ Fin (Fintype.card I / B) × K :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,hk]; exact hN)
  exact layer_of_flat e h hc (by rwa [hk]) (by rwa [hk]) (by rwa [hk])

end
end FastJL
