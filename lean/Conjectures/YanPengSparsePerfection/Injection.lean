import Conjectures.YanPengSparsePerfection.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Random injections: prescriptions and the switching coupling
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengSparsePerfection

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]

/-- Injectivity off the premapped set `U`. -/
def injOff (U : Finset α) (g : α → V) : Prop := ∀ u, u ∉ U → ∀ v, v ∉ U → g u = g v → u = v

instance (U : Finset α) : DecidablePred (injOff (V := V) U) := fun g => by
  unfold injOff; infer_instance

/-- Injections extending `f₀` on `U` that send the rest into `W`. -/
def Ωset (U : Finset α) (f₀ : α → V) (W : Finset V) : Finset (α → V) :=
  (Fintype.piFinset (fun u => if u ∈ U then {f₀ u} else W)).filter (injOff U)

/-- Those satisfying the prescription `h` on `D`. -/
def Ωh (U : Finset α) (f₀ : α → V) (W : Finset V) (D : Finset α) (h : α → V) : Finset (α → V) :=
  (Ωset U f₀ W).filter (fun g => ∀ u ∈ D, g u = h u)

theorem mem_Ωset {U : Finset α} {f₀ : α → V} {W : Finset V} {g : α → V} :
    g ∈ Ωset U f₀ W ↔ (∀ u ∈ U, g u = f₀ u) ∧ (∀ u, u ∉ U → g u ∈ W) ∧ injOff U g := by
  simp only [Ωset, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u hu => ?_, fun u hu => ?_, h2⟩
    · have := h1 u; rw [iteT hu] at this; exact mem_singleton.1 this
    · have := h1 u; rw [iteF hu] at this; exact this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun u => ?_, h3⟩
    by_cases hu : u ∈ U
    · rw [iteT hu]; exact mem_singleton.2 (h1 u hu)
    · rw [iteF hu]; exact h2 u hu

theorem mem_Ωh {U : Finset α} {f₀ : α → V} {W : Finset V} {D : Finset α} {h : α → V}
    {g : α → V} : g ∈ Ωh U f₀ W D h ↔ g ∈ Ωset U f₀ W ∧ ∀ u ∈ D, g u = h u := by
  simp [Ωh]

theorem Ωh_empty (U : Finset α) (f₀ : α → V) (W : Finset V) (h : α → V) :
    Ωh U f₀ W ∅ h = Ωset U f₀ W := by
  ext g; simp [Ωh]

theorem Ωh_insert (U : Finset α) (f₀ : α → V) (W : Finset V) (D : Finset α) (h : α → V) (v : α) :
    Ωh U f₀ W (insert v D) h = (Ωh U f₀ W D h).filter (fun g => g v = h v) := by
  ext g; simp only [mem_Ωh, mem_filter, mem_insert, forall_eq_or_imp]; tauto

theorem Ωh_subset (U : Finset α) (f₀ : α → V) (W : Finset V) (D : Finset α) (h : α → V) :
    Ωh U f₀ W D h ⊆ Ωset U f₀ W := filter_subset _ _

/-- Post-composition with a transposition of two images in `W` stays in `Ωset`. -/
theorem swap_mem_Ωset {U : Finset α} {f₀ : α → V} {W : Finset V} (hBW : ∀ u ∈ U, f₀ u ∉ W)
    {g : α → V} (hg : g ∈ Ωset U f₀ W) {z y : V} (hz : z ∈ W) (hy : y ∈ W) :
    (fun u => Equiv.swap z y (g u)) ∈ Ωset U f₀ W := by
  rw [mem_Ωset] at hg ⊢
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu v hv huv => h3 u hu v hv ((Equiv.swap z y).injective huv)⟩
  · rw [h1 u hu]
    have hW := hBW u hu
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hW (h ▸ hz)) (fun h => hW (h ▸ hy))
  · have hgu := h2 u hu
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact hy
    · exact hz
    · exact hgu

/-- The switching step: prescribing one more value. -/
theorem switch_step {U : Finset α} {f₀ : α → V} {W : Finset V} (hBW : ∀ u ∈ U, f₀ u ∉ W)
    {D : Finset α} {h : α → V} (hDU : ∀ u ∈ D, u ∉ U) {v : α} (hvD : v ∉ D) (hvU : v ∉ U)
    (hyW : h v ∈ W) (hyD : h v ∉ D.image h) (C : Finset (α → V))
    (hC : ∀ g ∈ Ωset U f₀ W, g ∉ C → (fun u => Equiv.swap (g v) (h v) (g u)) ∉ C) :
    (Ωh U f₀ W D h).card = (Ωh U f₀ W (insert v D) h).card * (W \ D.image h).card ∧
    (Ωh U f₀ W D h \ C).card ≤ (Ωh U f₀ W (insert v D) h \ C).card * (W \ D.image h).card := by
  set y := h v with hy
  set Ψ : (α → V) × V → (α → V) := fun p => fun u => Equiv.swap p.2 y (p.1 u) with hΨ
  set Z := W \ D.image h with hZ
  have hinj : Set.InjOn Ψ ↑(Ωh U f₀ W (insert v D) h ×ˢ Z) := by
    rintro ⟨τ, z⟩ hτ ⟨τ', z'⟩ hτ' heq
    simp only [coe_product, Set.mem_prod, mem_coe] at hτ hτ'
    have hτv : τ v = y := ((mem_Ωh.1 hτ.1).2 v (mem_insert_self v D))
    have hτv' : τ' v = y := ((mem_Ωh.1 hτ'.1).2 v (mem_insert_self v D))
    have hzz : z = z' := by
      have := congrFun heq v
      simp only [hΨ, hτv, hτv', Equiv.swap_apply_right] at this
      exact this
    subst hzz
    have : τ = τ' := by
      ext u
      have := congrFun heq u
      simp only [hΨ] at this
      exact (Equiv.swap z y).injective this
    rw [this]
  have hmaps : ∀ p ∈ Ωh U f₀ W (insert v D) h ×ˢ Z, Ψ p ∈ Ωh U f₀ W D h := by
    rintro ⟨τ, z⟩ hp
    rw [mem_product] at hp
    obtain ⟨hτ, hz⟩ := hp
    rw [mem_Ωh] at hτ ⊢
    rw [hZ, mem_sdiff] at hz
    refine ⟨swap_mem_Ωset hBW hτ.1 hz.1 hyW, fun u hu => ?_⟩
    have hτu : τ u = h u := hτ.2 u (mem_insert_of_mem hu)
    simp only [hΨ, hτu]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h'; exact hz.2 (h' ▸ mem_image_of_mem h hu)
    · intro h'; exact hyD (h' ▸ mem_image_of_mem h hu)
  have hpre : ∀ g ∈ Ωh U f₀ W D h,
      (fun u => Equiv.swap (g v) y (g u)) ∈ Ωh U f₀ W (insert v D) h ∧ g v ∈ Z ∧
      Ψ ((fun u => Equiv.swap (g v) y (g u)), g v) = g := by
    intro g hg
    rw [mem_Ωh] at hg
    have hgv : g v ∈ W := (mem_Ωset.1 hg.1).2.1 v hvU
    have hgvD : g v ∉ D.image h := by
      intro hm
      obtain ⟨u, hu, hu'⟩ := mem_image.1 hm
      have := (mem_Ωset.1 hg.1).2.2 u (hDU u hu) v hvU (by rw [hg.2 u hu, hu'])
      exact hvD (this ▸ hu)
    refine ⟨?_, mem_sdiff.2 ⟨hgv, hgvD⟩, ?_⟩
    · rw [mem_Ωh]
      refine ⟨swap_mem_Ωset hBW hg.1 hgv hyW, fun u hu => ?_⟩
      rcases mem_insert.1 hu with rfl | hu
      · simp only [Equiv.swap_apply_left, hy]
      · rw [hg.2 u hu]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h'; exact hgvD (h' ▸ mem_image_of_mem h hu)
        · intro h'; exact hyD (h' ▸ mem_image_of_mem h hu)
    · ext u
      simp only [hΨ, Equiv.swap_apply_self]
  constructor
  · rw [← card_product, ← card_image_of_injOn hinj]
    congr 1
    ext g
    constructor
    · intro hg
      obtain ⟨h1, h2, h3⟩ := hpre g hg
      exact mem_image.2 ⟨_, mem_product.2 ⟨h1, h2⟩, h3⟩
    · intro hg
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hg
      exact hmaps p hp
  · rw [← card_product]
    calc (Ωh U f₀ W D h \ C).card ≤ (((Ωh U f₀ W (insert v D) h \ C) ×ˢ Z).image Ψ).card := by
          apply card_le_card
          intro g hg
          rw [mem_sdiff] at hg
          obtain ⟨h1, h2, h3⟩ := hpre g hg.1
          refine mem_image.2 ⟨_, mem_product.2 ⟨mem_sdiff.2 ⟨h1, ?_⟩, h2⟩, h3⟩
          exact hC g (Ωh_subset U f₀ W D h hg.1) hg.2
      _ ≤ _ := card_image_le

/-- Prescription chain: conditioning on a prescription can only lower the chance of a
closed event, and the probability of a prescription is `1 / (|W|)_{|D|}`. -/
theorem prescription_bounds {U : Finset α} {f₀ : α → V} {W : Finset V} (hBW : ∀ u ∈ U, f₀ u ∉ W)
    {D₀ : Finset α} {h : α → V} (hDU : ∀ u ∈ D₀, u ∉ U) (hinj : Set.InjOn h ↑D₀)
    (hhW : ∀ u ∈ D₀, h u ∈ W) (C : Finset (α → V)) (hCsub : C ⊆ Ωset U f₀ W)
    (hC : ∀ g ∈ Ωset U f₀ W, g ∉ C → ∀ v ∈ D₀, (fun u => Equiv.swap (g v) (h v) (g u)) ∉ C) :
    (Ωset U f₀ W).card = (Ωh U f₀ W D₀ h).card * W.card.descFactorial D₀.card ∧
    (Ωh U f₀ W D₀ h ∩ C).card * (Ωset U f₀ W).card ≤ (Ωh U f₀ W D₀ h).card * C.card := by
  have main : ∀ D ⊆ D₀, (Ωset U f₀ W).card = (Ωh U f₀ W D h).card * W.card.descFactorial D.card ∧
      (Ωh U f₀ W D h ∩ C).card * (Ωset U f₀ W).card ≤ (Ωh U f₀ W D h).card * C.card := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      rw [Ωh_empty, inter_eq_right.2 hCsub]
      simp [mul_comm]
    | insert v D hvD ih =>
      intro hsub
      have hD : D ⊆ D₀ := (subset_insert v D).trans hsub
      obtain ⟨ih1, ih2⟩ := ih hD
      have hv0 : v ∈ D₀ := hsub (mem_insert_self v D)
      have hyD : h v ∉ D.image h := by
        intro hm
        obtain ⟨u, hu, hu'⟩ := mem_image.1 hm
        exact hvD (hinj (hD hu) hv0 hu' ▸ hu)
      obtain ⟨s1, s2⟩ := switch_step hBW (fun u hu => hDU u (hD hu)) hvD (hDU v hv0) (hhW v hv0)
        hyD C (fun g hg hgC => hC g hg hgC v hv0)
      have hZ : (W \ D.image h).card = W.card - D.card := by
        rw [card_sdiff_of_subset, card_image_of_injOn (hinj.mono (by exact_mod_cast hD))]
        intro y hy
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
        exact hhW u (hD hu)
      rw [hZ] at s1 s2
      set k := W.card - D.card
      constructor
      · rw [ih1, s1, card_insert_of_notMem hvD, Nat.descFactorial_succ]; ring
      · -- ratio inequality
        set a := (Ωh U f₀ W (insert v D) h).card
        set aC := (Ωh U f₀ W (insert v D) h ∩ C).card
        set b := (Ωh U f₀ W D h).card
        set bC := (Ωh U f₀ W D h ∩ C).card
        have e1 := card_sdiff_add_card_inter (Ωh U f₀ W (insert v D) h) C
        have e2 := card_sdiff_add_card_inter (Ωh U f₀ W D h) C
        -- k * aC ≤ bC
        have hk : k * aC ≤ bC := by
          have hb' : b = (Ωh U f₀ W (insert v D) h \ C).card * k + aC * k := by
            rw [s1]; have e1a : a = (Ωh U f₀ W (insert v D) h \ C).card + aC := e1.symm
            rw [e1a]; ring
          have : aC * k ≤ bC := by omega
          rw [mul_comm]; exact this
        rcases Nat.eq_zero_or_pos b with hb | hb
        · have : a = 0 := by
            have : a * k = 0 := by rw [← s1]; exact hb
            rcases Nat.mul_eq_zero.1 this with h0 | h0
            · exact h0
            · -- k = 0 forces b = 0 consistent; a ≤ b-filter
              have hsub2 : Ωh U f₀ W (insert v D) h ⊆ Ωh U f₀ W D h := by
                rw [Ωh_insert]; exact filter_subset _ _
              have := card_le_card hsub2
              omega
          have haC : aC ≤ a := card_le_card inter_subset_left
          have : aC = 0 := by omega
          simp [this]
        · -- aC * |Ω| = aC * b * desc ≤ ...
          have hsub2 : Ωh U f₀ W (insert v D) h ⊆ Ωh U f₀ W D h := by
            rw [Ωh_insert]; exact filter_subset _ _
          have h5 : aC * b ≤ a * bC := by
            calc aC * b = aC * (a * k) := by rw [s1]
              _ = a * (k * aC) := by ring
              _ ≤ a * bC := Nat.mul_le_mul_left a hk
          have h6 : aC * b * (Ωset U f₀ W).card ≤ a * bC * (Ωset U f₀ W).card :=
            Nat.mul_le_mul_right _ h5
          have h7 : a * bC * (Ωset U f₀ W).card ≤ a * (b * C.card) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left a ih2
          have h8 : aC * (Ωset U f₀ W).card * b ≤ a * C.card * b := by
            calc aC * (Ωset U f₀ W).card * b = aC * b * (Ωset U f₀ W).card := by ring
              _ ≤ a * (b * C.card) := h6.trans h7
              _ = a * C.card * b := by ring
          exact Nat.le_of_mul_le_mul_right h8 hb
  exact main D₀ (subset_refl _)

end YanPengSparsePerfection
