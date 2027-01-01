import SparseSampling
import SparseTrees

/-!
# Finite transfer from sampling estimates

All bounds used from geometry and the random experiment are hypotheses.
The conclusion concerns the induced graph on one set of vertices H.
-/

namespace SparseColour
open Finset
open scoped Classical
noncomputable section

variable {V R : Type*} [Fintype V] [DecidableEq V]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] (G : SimpleGraph V)

theorem price_le_holes {k t : ℕ} (ht : 0 < t) {A : Finset V}
    (f : V → Option (Fin k)) (proper : conflicts G f A = ∅) :
    price R G k t A ≤ (holes f A).card := by
  unfold price
  apply (div_le_iff₀ (show (0:R) < 2*t by positivity)).mpr
  rw [mul_comm]
  have h := cost_le G t A f
  rw [charge,proper,card_empty,add_zero] at h
  exact_mod_cast h

theorem price_one (k : ℕ) (A : Finset V) :
    ∃ f : V → Option (Fin k), conflicts G f A = ∅ ∧
      price R G k 1 A = (holes f A).card := by
  obtain ⟨f,proper,e⟩ := repair G k A
  refine ⟨f,proper,?_⟩
  rw [price,← e]
  push_cast
  ring

theorem finite_transfer {Ω : Type*} [Fintype Ω] (I : Finset ℕ) (pos : ∀ k ∈ I, 0 < k)
    {g r t : ℕ} (big : (4*I.card+2)*(4*I.card+2) < r) (kt : 8*I.card*r ≤ t)
    (i : Fin t) (D : ℕ → R) (a μ : R) (ha : 0 < a) (small : a ≤ 1/16)
    (gap : 1/2 ≤ ∑ k ∈ I, D k)
    (upper : ∀ A : Finset V, ∀ k ∈ I, ∃ f : V → Option (Fin k),
      conflicts G f A = ∅ ∧ (holes f A).card ≤ D k*A.card)
    (X F : Ω → Finset V) (w : Ω → R) (hw : ∀ o, 0 ≤ w o)
    (p : 0 < μ) (mean : ∑ o, w o * (X o).card = μ)
    (score : ((∑ k ∈ I, D k)-a/2)*μ ≤ ∑ o, w o *
      ((t : R)*(∑ l, total R G I 1 (thin (X o) i l)) / Fintype.card (V → Fin t)))
    (trim : ∑ o, w o * ((I.card : R)*(F o).card) ≤ a/4*μ)
    (square : ∀ o, NoSquare G (X o \ F o))
    (forest : ∀ o, ShortForests G (X o \ F o) g)
    (maximum : ∀ o, ∀ v ∈ X o \ F o,
      (I.card : R)*(neighbours G (X o \ F o) v).card < a*(↑(r*r) : R)) :
    ∃ o, ∃ H ⊆ X o \ F o, r*r ≤ H.card ∧ ShortForests G H g ∧
      (∀ k ∈ I, (D k - 3*a)*H.card ≤ price R G k t H) ∧
      (∀ S ⊆ H, 2*S.card ≤ H.card →
        gain a (X o \ F o).card (r*r) S.card ≤ (I.card : R)*(boundary G S (H \ S)).card ∧
        (t : R)*gain a (X o \ F o).card (r*r) S.card ≤ (I.card : R)*(arcs G S (H \ S)).card) ∧
      ∃ v ∈ H, let d := (neighbours G H v).card
               (∀ x ∈ H, d ≤ (neighbours G H x).card) ∧ t ≤ 4*I.card*d ∧
               ∀ S ⊆ H, 2*S.card ≤ H.card → 2 ≤ S.card →
                 d < (boundary G S (H \ S)).card := by
  have ht := Fin.pos i
  obtain ⟨o,ne,good⟩ := sampled G I X F w hw i (∑ k ∈ I, D k) a μ ha
    (by linarith) p mean score trim
  have cap (A : Finset V) (_ : A ⊆ X o \ F o) (k) (hk : k ∈ I) :
      price R G k t A ≤ D k*A.card := by
    obtain ⟨f,c,h⟩ := upper A k hk
    exact (price_le_holes G ht f c).trans h
  obtain ⟨H,sub,size,prices,cuts⟩ := witness G I t (by omega) ht kt pos _ ne
    (square o) D a ha small gap cap good
  have sq := restrict_square G (square o) sub
  obtain ⟨v,vH,degree,lower,sep⟩ := minimum_cut G I t big ht kt size sq ha cuts
  have h : neighbours G H v ⊆ neighbours G (X o \ F o) v := filter_subset_filter _ sub
  have e := mul_le_mul_of_nonneg_left (Nat.cast_le (α := R) |>.mpr (card_le_card h))
    (Nat.cast_nonneg I.card)
  exact ⟨o,H,sub,size,fun Y yH => forest o Y (yH.trans sub),prices,cuts,
    v,vH,degree,lower,sep (e.trans_lt (maximum o v (sub vH)))⟩

end
end SparseColour
