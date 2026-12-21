module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteRecords.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteDictionary

/-! Record count in §4.3. A coordinate stores each active pair of planar
labels only once, however many completed digit pairs use it. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote
namespace Records

variable {J : Type} [Fintype J] {Q L G : ℕ} {K : Fin 16 → ℕ} {A : Fin 16 → Finset (ℕ × ℕ)}

theorem book_card (K : Fin 16 → ℕ) (A : Fin 16 → Finset (ℕ × ℕ)) (L G : ℕ) (J : Type)
    [Fintype J] :
    Fintype.card (Book K A L G J) = (∏ i, (A i).card ^ K i) *
      (2*(Fintype.card J*(Fintype.card J*((∏ i, K i)*(G+1))))+1)^L := by
  unfold Book Dict Packet
  rw [Fintype.card_prod,Fintype.card_pi,Fintype.card_fun,Fintype.card_option]
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_pi,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_coe]

theorem image_le {T : Finset ℕ} {r : ℕ → Table Q}
    {encode : J → (Fin 16 → ℕ) → Fin Q}
    (h : ∀ t ∈ T, ∃ b : Book K A L G J, realizes encode b (r t)) :
    (T.image r).card ≤ Fintype.card (Book K A L G J) := by
  have he : ∀ x : T.image r, ∃ b : Book K A L G J, realizes encode b x.val := by
    intro x
    obtain ⟨t,ht,ht'⟩ := mem_image.mp x.property
    rw [← ht']
    exact h t ht
  choose b hb using he
  have hi : Function.Injective b := by
    intro x y hxy
    have hx := hb x
    rw [hxy] at hx
    exact Subtype.ext (unique hx (hb y))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective b hi

def unitCost (K : Fin 16 → ℕ) (G : ℕ) : ℝ := 2*((↑(∏ i, K i) : ℝ)*(G+1)) + 1

def overhead (K : Fin 16 → ℕ) (L G : ℕ) := 1 + (L : ℝ)*(log (unitCost K G)+2)

theorem unit_one (K : Fin 16 → ℕ) (G : ℕ) : 1 ≤ unitCost K G :=
  le_add_of_nonneg_left (by positivity)

theorem overhead_one (K : Fin 16 → ℕ) (L G : ℕ) : 1 ≤ overhead K L G :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (log_nonneg (unit_one _ _)) (by norm_num)))

theorem packet_cost {N : ℕ} (hN : 0 < N) (K : Fin 16 → ℕ) (L G : ℕ) :
    log (↑((2*(N*(N*((∏ i, K i)*(G+1))))+1)^L : ℕ) : ℝ) ≤
      overhead K L G * (1+log N) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_of_lt hN
  have hn' := zero_lt_one.trans_le hn
  have hu := zero_lt_one.trans_le (unit_one K G)
  have hp : (↑(2*(N*(N*((∏ i,K i)*(G+1))))+1 : ℕ) : ℝ) ≤ unitCost K G * (N:ℝ)^2 := by
    have h2 := one_le_pow₀ hn (n := 2)
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    unfold unitCost
    linarith only [h2]
  rw [Nat.cast_pow, log_pow]
  refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hp) (Nat.cast_nonneg _)).trans ?_
  rw [log_mul hu.ne' (by positivity), log_pow,Nat.cast_ofNat, overhead]
  have h0 := log_nonneg hn
  have h1 := log_nonneg (unit_one K G)
  linarith only [h0,Nat.cast_nonneg (α := ℝ) L,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (mul_nonneg h0 h1)]

theorem book_cost [Nonempty J] (ha : ∀ i, 0 < (A i).card) (K : Fin 16 → ℕ) (L G : ℕ) :
    log (Fintype.card (Book K A L G J)) ≤
      (∑ i, (K i : ℝ)*log (A i).card) + overhead K L G * (1+log (Fintype.card J)) := by
  have hd : 0 < ∏ i, (A i).card ^ K i := prod_pos fun i _ ↦ pow_pos (ha i) _
  rw [book_card,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_prod,
    log_prod (by intro i _; exact_mod_cast (pow_pos (ha i) (K i)).ne')]
  simp only [Nat.cast_pow,log_pow]
  refine add_le_add le_rfl ?_
  simpa only [Nat.cast_pow,log_pow] using packet_cost (Fintype.card_pos (α := J)) K L G

theorem log_mono_card {a b : ℕ} (h : a ≤ b) :
    log a ≤ log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.cast_zero,log_zero]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [Nat.cast_zero,log_zero]
    exact log_nonneg (by exact_mod_cast Nat.one_le_of_lt hb)
  exact log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr h)

end Records

theorem records_bound (K : Fin 16 → ℕ) (L G : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (J : Type) [Fintype J] [Nonempty J] (Q : ℕ)
      (A : Fin 16 → Finset (ℕ × ℕ)) (T : Finset ℕ)
      (row : ℕ → Bool → Fin Q → Fin Q → ℕ) (encode : J → (Fin 16 → ℕ) → Fin Q)
      (U : ℕ → Fin 16 → Finset (ℕ × ℕ)),
      (∀ i, 0 < (A i).card) →
      (∀ t ∈ T, ∀ i, U t i ⊆ A i ∧ (U t i).card ≤ K i) →
      (∀ t ∈ T, (∑ e, ∑ x, ∑ y, row t e x y) ≤ L) →
      (∀ t ∈ T, ∀ e x y, row t e x y ≤ G) →
      (∀ t ∈ T, ∀ e x y, 0 < row t e x y → ∃ a b : J, ∃ u v : Fin 16 → ℕ,
        encode a u = x ∧ encode b v = y ∧ ∀ i, (u i,v i) ∈ U t i) →
      log (T.image row).card ≤
        (∑ i, (K i : ℝ)*log (A i).card) + C*(1+log (Fintype.card J)) := by
  refine ⟨Records.overhead K L G,Records.overhead_one K L G,?_⟩
  intro J _ _ Q A T row encode U ha hu hl hg hw
  have hc := Records.image_le (T := T) (r := row) (encode := encode)
    (fun t ht ↦ Records.book_exists encode ha (hu t ht) (hl t ht) (hg t ht) (hw t ht))
  exact (Records.log_mono_card hc).trans (Records.book_cost ha K L G)

end Erdos66.Remote
