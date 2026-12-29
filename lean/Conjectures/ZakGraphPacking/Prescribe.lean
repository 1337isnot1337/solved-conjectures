import Conjectures.ZakGraphPacking.Extend

/-!
# Partners for the centers

`prescribe` packs two graphs once every vertex of large degree (a center) of either graph has a
linear number of candidates for its partner, compatible with the candidates on the other side.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

universe u v

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]
variable {G : SimpleGraph α} {H : SimpleGraph β}

/-- A choice of partners `y c`, `c ∈ C`, of degree at most `K`, outside `Z`, distinct, pairwise
nonadjacent and with no common neighbour outside `Z`. -/
structure Sel {ι : Type*} (H : SimpleGraph β) (Z : Finset β) (K : ℕ) (C : Finset ι)
    (Cand : ι → Finset β) (y : ι → β) : Prop where
  mem : ∀ c ∈ C, y c ∈ Cand c
  out : ∀ c ∈ C, y c ∉ Z
  deg : ∀ c ∈ C, H.degree (y c) ≤ K
  inj : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → y c ≠ y d
  nadj : ∀ c ∈ C, ∀ d ∈ C, ¬ H.Adj (y c) (y d)
  sep : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → ∀ z ∉ Z, H.Adj (y c) z → ¬ H.Adj (y d) z

lemma exists_sel {ι : Type*} (Z : Finset β) (C : Finset ι) (Cand : ι → Finset β)
    {K D S Δ m : ℕ} [Nonempty β] (hS : ∑ y, H.degree y ≤ S) (hD : S < (K + 1) * (D + 1))
    (hΔ : ∀ z ∉ Z, H.degree z ≤ Δ) (hm : ∀ c ∈ C, m ≤ (Cand c).card)
    (hn : D + Z.card + C.card * (1 + K + K * Δ) < m) :
    ∃ y : ι → β, Sel H Z K C Cand y := by
  induction C using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Classical.arbitrary β, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | insert c C hc ih =>
    rw [card_insert_of_notMem hc, add_mul] at hn
    obtain ⟨y, hy⟩ := ih (fun d hd => hm d (mem_insert_of_mem hd)) (by omega)
    set bad := C.biUnion fun d => ({y d} ∪ H.neighborFinset (y d)) ∪
      ((H.neighborFinset (y d)).filter fun z => z ∉ Z).biUnion fun z => H.neighborFinset z
    have hbad : bad.card ≤ C.card * (1 + K + K * Δ) := by
      refine card_biUnion_le_card_mul _ _ _ fun d hd => ?_
      refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans ?_) ?_)
      · rw [card_singleton, card_neighborFinset_eq_degree]
        exact Nat.add_le_add_left (hy.deg d hd) _
      · refine (card_biUnion_le_card_mul _ _ Δ fun z hz => ?_).trans ?_
        · rw [card_neighborFinset_eq_degree]
          exact hΔ z (mem_filter.mp hz).2
        · refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
          rw [card_neighborFinset_eq_degree]
          exact hy.deg d hd
    have hlt : ((univ.filter fun z => K < H.degree z) ∪ Z ∪ bad).card < (Cand c).card := by
      have a1 := card_union_le ((univ.filter fun z => K < H.degree z) ∪ Z) bad
      have a2 := card_union_le (univ.filter fun z => K < H.degree z) Z
      have a3 := card_high_le hS hD
      have a4 := hm c (mem_insert_self _ _)
      omega
    obtain ⟨w, hw, hw'⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_union, not_or] at hw'
    obtain ⟨⟨w1, w2⟩, w3⟩ := hw'
    have w1' : H.degree w ≤ K := by
      by_contra h
      exact w1 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have b1 : ∀ d ∈ C, w ≠ y d := fun d hd e => w3 (mem_biUnion.mpr ⟨d, hd, by simp [e]⟩)
    have b2 : ∀ d ∈ C, ¬ H.Adj (y d) w := fun d hd e =>
      w3 (mem_biUnion.mpr ⟨d, hd, by simp [e]⟩)
    have b3 : ∀ d ∈ C, ∀ z ∉ Z, H.Adj (y d) z → ¬ H.Adj w z := fun d hd z hz e e' =>
      w3 (mem_biUnion.mpr ⟨d, hd, mem_union_right _ (mem_biUnion.mpr ⟨z, mem_filter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr e, hz⟩, (mem_neighborFinset _ _ _).mpr e'.symm⟩)⟩)
    have e0 : Function.update y c w c = w := Function.update_self _ _ _
    have e1 : ∀ d ∈ C, Function.update y c w d = y d := fun d hd =>
      Function.update_of_ne (fun e => hc (by rwa [e] at hd)) _ _
    refine ⟨Function.update y c w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      rcases mem_insert.mp hd with rfl | hd1
      · rwa [e0]
      · rw [e1 d hd1]; exact hy.mem d hd1
    · intro d hd
      rcases mem_insert.mp hd with rfl | hd1
      · rwa [e0]
      · rw [e1 d hd1]; exact hy.out d hd1
    · intro d hd
      rcases mem_insert.mp hd with rfl | hd1
      · rwa [e0]
      · rw [e1 d hd1]; exact hy.deg d hd1
    · intro d hd d' hd' hne
      rcases mem_insert.mp hd with rfl | hd1 <;> rcases mem_insert.mp hd' with rfl | hd1'
      · exact absurd rfl hne
      · rw [e0, e1 d' hd1']; exact b1 d' hd1'
      · rw [e0, e1 d hd1]; exact (b1 d hd1).symm
      · rw [e1 d hd1, e1 d' hd1']; exact hy.inj d hd1 d' hd1' hne
    · intro d hd d' hd'
      rcases mem_insert.mp hd with rfl | hd1 <;> rcases mem_insert.mp hd' with rfl | hd1'
      · exact H.irrefl
      · rw [e0, e1 d' hd1']; exact fun e => b2 d' hd1' e.symm
      · rw [e0, e1 d hd1]; exact b2 d hd1
      · rw [e1 d hd1, e1 d' hd1']; exact hy.nadj d hd1 d' hd1'
    · intro d hd d' hd' hne z hz
      rcases mem_insert.mp hd with rfl | hd1 <;> rcases mem_insert.mp hd' with rfl | hd1'
      · exact absurd rfl hne
      · rw [e0, e1 d' hd1']; exact fun e e' => b3 d' hd1' z hz e' e
      · rw [e0, e1 d hd1]; exact b3 d hd1 z hz
      · rw [e1 d hd1, e1 d' hd1']; exact hy.sep d hd1 d' hd1' hne z hz

/-- The pairs formed by the centers of both graphs and their partners. -/
def pairUp (CG : Finset α) (y : α → β) (CH : Finset β) (x : β → α) : Finset (α × β) :=
  CG.image (fun c => (c, y c)) ∪ CH.image fun d => (x d, d)

lemma mem_pairUp {CG : Finset α} {y : α → β} {CH : Finset β} {x : β → α} {p : α × β} :
    p ∈ pairUp CG y CH x ↔ (p.1 ∈ CG ∧ p.2 = y p.1) ∨ (p.2 ∈ CH ∧ p.1 = x p.2) := by
  unfold pairUp
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨d, hd, rfl⟩)
    · exact Or.inl ⟨hc, rfl⟩
    · exact Or.inr ⟨hd, rfl⟩
  · rintro (⟨hc, e⟩ | ⟨hd, e⟩)
    · exact Or.inl ⟨p.1, hc, by rw [← e]⟩
    · exact Or.inr ⟨p.2, hd, by rw [← e]⟩

lemma flip_pairUp (CG : Finset α) (y : α → β) (CH : Finset β) (x : β → α) :
    flip (pairUp CG y CH x) = pairUp CH x CG y := by
  ext p; rw [mem_flip, mem_pairUp, mem_pairUp, or_comm]

lemma card_pairUp_le (CG : Finset α) (y : α → β) (CH : Finset β) (x : β → α) :
    (pairUp CG y CH x).card ≤ CG.card + CH.card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

section

variable {CG : Finset α} {y : α → β} {CH : Finset β} {x : β → α} {CandG : α → Finset β}
  {CandH : β → Finset α} {K : ℕ}

lemma isPP_pairUp (hy : Sel H CH K CG CandG y) (hx : Sel G CG K CH CandH x)
    (hc : ∀ c ∈ CG, ∀ b ∈ CandG c, ∀ d ∈ CH, ∀ a ∈ CandH d, G.Adj c a → ¬ H.Adj b d) :
    IsPP G H (pairUp CG y CH x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq e
    rcases mem_pairUp.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mem_pairUp.mp hq with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Prod.ext e (by rw [h2, h4, e])
    · exact absurd (by rw [← h4, ← e]; exact h1) (hx.out _ h3)
    · exact absurd (by rw [← h2, e]; exact h3) (hx.out _ h1)
    · by_contra hne
      refine hx.inj _ h1 _ h3 (fun e' => hne (Prod.ext e e')) ?_
      rw [← h2, ← h4, e]
  · intro p hp q hq e
    rcases mem_pairUp.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mem_pairUp.mp hq with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · by_contra hne
      refine hy.inj _ h1 _ h3 (fun e' => hne (Prod.ext e' e)) ?_
      rw [← h2, ← h4, e]
    · exact absurd (by rw [← h2, e]; exact h3) (hy.out _ h1)
    · exact absurd (by rw [← h4, ← e]; exact h1) (hy.out _ h3)
    · exact Prod.ext (by rw [h2, h4, e]) e
  · intro p hp q hq e
    rcases mem_pairUp.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mem_pairUp.mp hq with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h2, h4]; exact hy.nadj _ h1 _ h3
    · exact hc _ h1 _ (h2 ▸ hy.mem _ h1) _ h3 _ (h4 ▸ hx.mem _ h3) e
    · exact fun e' => hc _ h3 _ (h4 ▸ hy.mem _ h3) _ h1 _ (h2 ▸ hx.mem _ h1) e.symm e'.symm
    · rw [h2, h4] at e; exact absurd e (hx.nadj _ h1 _ h3)

lemma wL_pairUp (hy : Sel H CH K CG CandG y) (hx : Sel G CG K CH CandH x) {M : ℕ}
    (hM : ∀ d ∈ CH, H.degree d ≤ M) {a : α} (ha : a ∉ CG) :
    wL G H (pairUp CG y CH x) a ≤
      CG.card * K + if ∃ d ∈ CH, G.Adj (x d) a then M else 0 := by
  unfold wL pairUp
  refine (Nat.le_add_right _ _).trans ((sum_union_inter).le.trans (Nat.add_le_add ?_ ?_))
  · rw [sum_image fun a _ b _ e => congrArg Prod.fst e]
    refine sum_le_card_nsmul _ _ _ fun c hc => ?_
    dsimp only
    split_ifs
    · exact hy.deg c hc
    · exact Nat.zero_le _
  · rw [sum_image fun a _ b _ e => congrArg Prod.snd e]
    split_ifs with h
    · obtain ⟨d, hd, hda⟩ := h
      rw [sum_eq_single d]
      · dsimp only; rw [ite_eq_left hda]; exact hM d hd
      · intro d' hd' hne
        exact ite_eq_right (hx.sep d hd d' hd' hne.symm a ha hda)
      · exact fun h => absurd hd h
    · refine le_of_eq (sum_eq_zero fun d hd => ite_eq_right fun e => h ⟨d, hd, e⟩)

lemma card_heavy_le (hy : Sel H CH K CG CandG y) (hx : Sel G CG K CH CandH x) {n : ℕ}
    (hn : 100 * (CG.card * K) ≤ n) :
    ((freeL (pairUp CG y CH x)).filter fun a => n < 100 * wL G H (pairUp CG y CH x) a).card ≤
      CH.card * K := by
  have hsub : ((freeL (pairUp CG y CH x)).filter
      fun a => n < 100 * wL G H (pairUp CG y CH x) a) ⊆
      CH.biUnion fun d => G.neighborFinset (x d) := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_filter.mp ha
    have ha' : a ∉ CG := fun h => mem_freeL.mp h1 (a, y a) (mem_pairUp.mpr (Or.inl ⟨h, rfl⟩)) rfl
    have := wL_pairUp hy hx (M := CH.sup fun d => H.degree d) (fun d hd => le_sup (f := fun d => H.degree d) hd) ha'
    split_ifs at this with h
    · obtain ⟨d, hd, e⟩ := h
      exact mem_biUnion.mpr ⟨d, hd, (mem_neighborFinset _ _ _).mpr e⟩
    · omega
  refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun d hd => ?_)
  rw [card_neighborFinset_eq_degree]
  exact hx.deg d hd

end

set_option maxHeartbeats 800000 in
/-- **Packing with prescribed candidates for the partners of the centers.** -/
theorem prescribe {γ ρ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (hρ : 0 < ρ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ L : ℕ, 1 ≤ L → ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α]
      [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β) (n : ℕ),
      N ≤ n → Fintype.card α = n → Fintype.card β = n →
      ∑ x, G.degree x ≤ 6 * n → ∑ y, H.degree y ≤ 6 * n →
      (∀ x, (G.degree x : ℝ) ≤ (1 - γ) * n) → (∀ y, (H.degree y : ℝ) ≤ (1 - γ) * n) →
      ∀ (CG : Finset α) (CH : Finset β), CG.card ≤ L → CH.card ≤ L →
      (∀ x ∉ CG, (L * G.degree x : ℝ) ≤ κ * n) → (∀ y ∉ CH, (L * H.degree y : ℝ) ≤ κ * n) →
      ∀ (CandG : α → Finset β) (CandH : β → Finset α),
      (∀ c ∈ CG, ρ * n ≤ (CandG c).card) → (∀ d ∈ CH, ρ * n ≤ (CandH d).card) →
      (∀ c ∈ CG, ∀ b ∈ CandG c, ∀ d ∈ CH, ∀ a ∈ CandH d, G.Adj c a → ¬ H.Adj b d) →
      ∀ (Y : Finset α) (F : Finset β), (Y.card : ℝ) ≤ κ * n → (F.card : ℝ) ≤ (1 - γ) * n →
      (∀ c ∈ CG, c ∈ Y → ∀ b ∈ CandG c, b ∉ F) →
      (∀ d ∈ CH, ∀ a ∈ CandH d, a ∉ Y ∧ ∀ y ∈ Y, ¬ G.Adj a y) →
      ∃ f : α ≃ β, (∀ x y, G.Adj x y → ¬ H.Adj (f x) (f y)) ∧ ∀ y ∈ Y, f y ∉ F := by
  obtain ⟨δ, dpos, -, N, hN⟩ := extend.{u, v} (half_pos h0) (by linarith : γ / 2 ≤ 1)
  obtain ⟨K, hK⟩ := exists_nat_ge (24 / ρ)
  have hKρ : 24 ≤ K * ρ := by rwa [div_le_iff₀ hρ] at hK
  have K0 : (0 : ℝ) < K := by
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨min δ (ρ / (4 * K)), lt_min dpos (by positivity), fun L hL => ?_⟩
  set κ := min δ (ρ / (4 * K)) with hκ
  have κ1 : κ ≤ δ := min_le_left _ _
  have κ2 : K * κ ≤ ρ / 4 := by
    calc (K : ℝ) * κ ≤ K * (ρ / (4 * K)) := by gcongr; exact min_le_right _ _
      _ = ρ / 4 := by field_simp
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨N1, hN1⟩ := exists_nat_ge ((L * (4 + 2 * K) + 1) / (ρ / 8) + L * (K + 2) / δ +
    100 * (L * K) + L * K / (γ / 2))
  refine ⟨max N (N1 + 1), ?_⟩
  intro α β _ _ G H n hn cα cβ sG sH dG dH CG CH cG cH eG eH CandG CandH mG mH hc Y F cY cF
    hYG hYH
  have hn1 : (N1 : ℝ) + 1 ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have t1 : (0 : ℝ) < (L * (4 + 2 * K) + 1) / (ρ / 8) := by positivity
  have t2 : (0 : ℝ) < L * (K + 2) / δ := by positivity
  have t3 : (0 : ℝ) < 100 * (L * K) := by positivity
  have t4 : (0 : ℝ) < L * K / (γ / 2) := by positivity
  have u1 : L * (4 + 2 * K) + 1 ≤ ρ / 8 * (n : ℝ) := by
    have : (L * (4 + 2 * K) + 1) / (ρ / 8) ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have u2 : L * (K + 2) ≤ δ * (n : ℝ) := by
    have : L * (K + 2) / δ ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have u3 : 100 * (L * K) ≤ (n : ℝ) := by linarith
  have u4 : L * K ≤ γ / 2 * (n : ℝ) := by
    have : L * K / (γ / 2) ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have npos : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) N1]
  have npos' : 0 < n := by exact_mod_cast npos
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  have κ0 : 0 < κ := lt_min dpos (by positivity)
  -- one set of numbers serves both choices
  have num1 : 6 * n < (K + 1) * (6 * n / (K + 1) + 1) := by
    have := Nat.lt_div_mul_add (a := 6 * n) (b := K + 1) (by omega)
    calc 6 * n < 6 * n / (K + 1) * (K + 1) + (K + 1) := this
      _ = _ := by ring
  have num2 : ((6 * n / (K + 1) : ℕ) : ℝ) ≤ ρ / 4 * n := by
    refine (Nat.cast_div_le (α := ℝ)).trans ?_
    push_cast
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have κn : 0 ≤ κ * n / L := by positivity
  have num3 : ∀ a b : ℕ, a ≤ L → b ≤ L →
      6 * n / (K + 1) + a + b * (1 + K + K * ⌊κ * n / L⌋₊) < ⌈ρ * n⌉₊ := by
    intro a b ha hb
    have ha' : (a : ℝ) ≤ L := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ L := by exact_mod_cast hb
    refine Nat.lt_ceil.mpr ?_
    push_cast
    have e1 := Nat.floor_le κn
    have e2 : (b : ℝ) * (1 + K + K * ⌊κ * n / L⌋₊) ≤ L * (1 + K + K * (κ * n / L)) := by gcongr
    have e3 : (L : ℝ) * (1 + K + K * (κ * n / L)) = L * (1 + K) + (K * κ) * n := by
      field_simp
    have e4 : (K * κ) * n ≤ ρ / 4 * n := by gcongr
    have e5 : (0 : ℝ) < ρ * n := by positivity
    nlinarith
  have dfl : ∀ d : ℕ, (L * d : ℝ) ≤ κ * n → d ≤ ⌊κ * n / L⌋₊ := fun d hd => by
    rw [Nat.le_floor_iff κn, le_div_iff₀ (by linarith)]; linarith
  obtain ⟨y, hy⟩ := exists_sel (H := H) CH CG CandG sH num1 (fun z hz => dfl _ (eH z hz))
    (fun c hc => Nat.ceil_le.mpr (mG c hc)) (num3 _ _ cH cG)
  obtain ⟨x, hx⟩ := exists_sel (H := G) CG CH CandH sG num1 (fun z hz => dfl _ (eG z hz))
    (fun c hc => Nat.ceil_le.mpr (mH c hc)) (num3 _ _ cG cH)
  have hP := isPP_pairUp hy hx hc
  set P := pairUp CG y CH x with hPdef
  have fG : ∀ a ∈ freeL P, a ∉ CG := fun a ha h =>
    mem_freeL.mp ha (a, y a) (mem_pairUp.mpr (Or.inl ⟨h, rfl⟩)) rfl
  have fH : ∀ a ∈ freeR P, a ∉ CH := fun a ha h =>
    mem_freeR.mp ha (x a, a) (mem_pairUp.mpr (Or.inr ⟨h, rfl⟩)) rfl
  have small : ∀ d : ℕ, (L * d : ℝ) ≤ κ * n → (d : ℝ) ≤ δ * n := fun d hd => by
    have : (d : ℝ) ≤ L * d := le_mul_of_one_le_left (Nat.cast_nonneg _) L1
    have : κ * n ≤ δ * n := by gcongr
    linarith
  have hM : (0 : ℝ) ≤ (1 - γ) * n := mul_nonneg (by linarith) npos.le
  have LK : ∀ a : ℕ, a ≤ L → ((a * K : ℕ) : ℝ) ≤ L * K := fun a ha => by
    push_cast; have : (a : ℝ) ≤ L := by exact_mod_cast ha
    gcongr
  have hKn : ∀ a : ℕ, a ≤ L → 100 * (a * K) ≤ n := fun a ha => by
    have := LK a ha
    have : ((100 * (a * K) : ℕ) : ℝ) ≤ n := by push_cast at this ⊢; linarith
    exact_mod_cast this
  have wy : ∀ a ∈ Y, a ∈ freeL P → (wL G H P a : ℝ) ≤ L * K := by
    intro a haY ha
    have := wL_pairUp hy hx (M := ⌊(1 - γ) * n⌋₊)
      (fun d _ => (Nat.le_floor_iff hM).mpr (dH d)) (fG a ha)
    rw [ite_eq_right (fun ⟨d, hd, e⟩ => (hYH d hd _ (hx.mem d hd)).2 a haY e), add_zero] at this
    exact ((Nat.cast_le (α := ℝ)).mpr this).trans (LK _ cG)
  obtain ⟨f, f1, f2, f3⟩ := hN α β G H P n ((le_max_left _ _).trans hn) cα cβ hP sG sH
    (by
      have a1 : (P.card : ℝ) ≤ ((L + L : ℕ) : ℝ) := by
        exact_mod_cast (card_pairUp_le CG y CH x).trans (Nat.add_le_add cG cH)
      push_cast at a1
      nlinarith)
    (fun a ha => small _ (eG a (fG a ha))) (fun a ha => small _ (eH a (fH a ha)))
    (Y.filter fun a => a ∈ freeL P) F (fun a ha => (mem_filter.mp ha).2)
    (by
      have : ((Y.filter fun a => a ∈ freeL P).card : ℝ) ≤ Y.card := by
        exact_mod_cast card_filter_le _ _
      have : κ * n ≤ δ * n := by gcongr
      linarith)
    (fun a ha => by
      have := wL_pairUp hy hx (M := ⌊(1 - γ) * n⌋₊)
        (fun d _ => (Nat.le_floor_iff hM).mpr (dH d)) (fG a ha)
      have : wL G H P a ≤ CG.card * K + ⌊(1 - γ) * n⌋₊ :=
        this.trans (Nat.add_le_add_left (by split_ifs <;> simp) _)
      have a1 := (Nat.cast_le (α := ℝ)).mpr this
      rw [Nat.cast_add] at a1
      have := Nat.floor_le hM
      have := LK _ cG
      linarith)
    (fun a ha => by
      have := wy a (mem_filter.mp ha).1 (mem_filter.mp ha).2
      linarith)
    (fun a ha => by
      have := wL_pairUp hx hy (M := ⌊(1 - γ) * n⌋₊)
        (fun d _ => (Nat.le_floor_iff hM).mpr (dG d)) (fH a ha)
      rw [← flip_pairUp, wL_flip] at this
      have : wR G H P a ≤ CH.card * K + ⌊(1 - γ) * n⌋₊ :=
        this.trans (Nat.add_le_add_left (by split_ifs <;> simp) _)
      have a1 := (Nat.cast_le (α := ℝ)).mpr this
      rw [Nat.cast_add] at a1
      have := Nat.floor_le hM
      have := LK _ cH
      linarith)
    (by
      have := (Nat.cast_le (α := ℝ)).mpr (card_heavy_le hy hx (hKn _ cG))
      have := LK _ cH
      nlinarith)
    (by
      have := card_heavy_le hx hy (hKn _ cH)
      rw [← flip_pairUp, freeL_flip] at this
      simp only [wL_flip] at this
      have := (Nat.cast_le (α := ℝ)).mpr this
      have := LK _ cG
      nlinarith)
  refine ⟨f, f2, fun a ha => ?_⟩
  by_cases haf : a ∈ freeL P
  · exact f3 a (mem_filter.mpr ⟨ha, haf⟩)
  · obtain ⟨b, hb⟩ := not_mem_freeL.mp haf
    have e : f a = b := f1 _ hb
    rw [e]
    rcases mem_pairUp.mp hb with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · simp only at h2 h3
      exact hYG a h2 ha b (h3 ▸ hy.mem a h2)
    · simp only at h2 h3
      exact absurd ha (hYH b h2 a (h3 ▸ hx.mem b h2)).1

end

end ZakGraphPacking
