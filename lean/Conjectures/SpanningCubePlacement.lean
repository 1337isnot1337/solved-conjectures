import Conjectures.SpanningCubeHall

/-! # A random permutation with prescribed lists

A few exceptional positions are filled greedily, shortest list first. The
other positions get a uniformly random allowed completion. Exchanging two
values bounds the chance of any prescribed values.

This follows Section 7 of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026).
-/

noncomputable section
open scoped Classical
open Finset

namespace SpanningCube

variable {n : ℕ} {A : W n → Finset (W n)} {S : Finset (W n)}

private lemma greedy (hS : ∀ x ∈ S, 2 * #{z ∈ S | #(A z) ≤ #(A x)} ≤ #(A x)) (P : Finset (W n)) :
    P ⊆ S → ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (f : Ω → W n → W n), Weight w ∧
      (∀ o, 0 < w o → Set.InjOn (f o) P ∧ ∀ x ∈ P, f o x ∈ A x) ∧
      ∀ T ⊆ P, ∀ φ : W n → W n,
        Pr w (fun o => ∀ x ∈ T, f o x = φ x) ≤ ∏ x ∈ T, 2 / (#(A x) : ℝ) := by
  induction P using Finset.induction_on_max_value (fun x => #(A x)) with
  | empty =>
    intro _
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => id, ⟨by simp, by simp⟩, by simp, ?_⟩
    intro T hT φ
    obtain rfl := subset_empty.mp hT
    simp [Pr, E, ind]
  | insert x P hx hmax ih =>
    intro hPS
    obtain ⟨Ω, _, w, f, hw, hf, hj⟩ := ih ((subset_insert _ _).trans hPS)
    have cP : 2 * (#P + 1) ≤ #(A x) := by
      rw [← card_insert_of_notMem hx]
      refine (Nat.mul_le_mul_left 2 (card_le_card fun z hz => ?_)).trans
        (hS x (hPS (mem_insert_self x P)))
      refine mem_filter.mpr ⟨hPS hz, ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      exacts [le_rfl, hmax z hz]
    let B (o : Ω) : Finset (W n) := A x \ P.image (f o)
    have cB (o) : #(A x) ≤ 2 * #(B o) := by
      have a := le_card_sdiff (P.image (f o)) (A x)
      have b := card_image_le (s := P) (f := f o)
      simp only [B]; omega
    have B0 (o) : 0 < #(B o) := by have := cB o; omega
    refine ⟨Ω × W n, inferInstance, fun p => w p.1 * unif (B p.1) p.2,
      fun p => Function.update (f p.1) x p.2, hw.bind fun o => unif_weight (card_pos.mp (B0 o)),
      ?_, ?_⟩
    · rintro ⟨o, a⟩ h
      have h1 : 0 < w o := (hw.nonneg o).lt_of_ne fun e => by simp [← e] at h
      have h2 : 0 < unif (B o) a := pos_of_mul_pos_right h h1.le
      have h2 := mem_sdiff.mp (unif_pos h2)
      obtain ⟨i1, i2⟩ := hf o h1
      have eq : Set.EqOn (f o) (Function.update (f o) x a) P := fun z hz => by
        rw [Function.update_of_ne]; rintro rfl; exact hx hz
      refine ⟨?_, fun z hz => ?_⟩
      · rw [coe_insert, Set.injOn_insert (by simpa using hx)]
        refine ⟨i1.congr eq, ?_⟩
        change Function.update (f o) x a x ∉ Function.update (f o) x a '' P
        rw [← eq.image_eq, Function.update_self]
        simpa using h2.2
      · rcases mem_insert.mp hz with rfl | hz
        · simpa using h2.1
        · change Function.update (f o) x a z ∈ _
          rw [← eq hz]; exact i2 z hz
    · intro T hT φ
      have hT' : T.erase x ⊆ P := fun z hz =>
        (mem_insert.mp (hT (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
      have base := hj _ hT' φ
      rw [Pr, E_bind (w := w) (fun o => unif (B o))]
      by_cases hxT : x ∈ T
      swap
      · rw [erase_eq_of_notMem hxT] at base
        refine le_trans (E_mono hw fun o => ?_) base
        refine (E_mono (unif_weight (card_pos.mp (B0 o))) fun a => ind_mono fun h z hz => ?_).trans_eq
          (E_const (unif_weight (card_pos.mp (B0 o))) _)
        have := h z hz
        change Function.update (f o) x a z = φ z at this
        rwa [Function.update_of_ne (by rintro rfl; exact hxT hz)] at this
      · rw [← mul_prod_erase T _ hxT]
        have c0 : (0 : ℝ) < #(A x) := by exact_mod_cast (by omega : 0 < #(A x))
        refine le_trans (E_mono (g := fun o => 2 / (#(A x) : ℝ) *
          ind (∀ z ∈ T.erase x, f o z = φ z)) hw fun o => ?_) ?_
        · have wB := unif_weight (card_pos.mp (B0 o))
          have cb : (0 : ℝ) < #(B o) := by exact_mod_cast B0 o
          calc
            _ ≤ E (unif (B o)) (fun a => ind (∀ z ∈ T.erase x, f o z = φ z) * ind (a = φ x)) := by
              refine E_mono wB fun a => ?_
              rw [← ind_and]
              refine ind_mono fun h => ⟨fun z hz => ?_, by simpa using h x hxT⟩
              have := h z (mem_of_mem_erase hz)
              change Function.update (f o) x a z = φ z at this
              rwa [Function.update_of_ne (ne_of_mem_erase hz)] at this
            _ = ind (∀ z ∈ T.erase x, f o z = φ z) * Pr (unif (B o)) (fun a => a = φ x) := E_mul _
            _ ≤ ind (∀ z ∈ T.erase x, f o z = φ z) * (2 / #(A x)) := by
              refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
              rw [Pr_unif, div_le_div_iff₀ cb c0]
              have a : (#{a ∈ B o | a = φ x} : ℝ) ≤ 1 := by
                refine Nat.cast_le_one.mpr (card_le_one.mpr fun a ha b hb => ?_)
                exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
              have b : (#(A x) : ℝ) ≤ 2 * #(B o) := by exact_mod_cast cB o
              nlinarith
            _ = _ := mul_comm _ _
        · rw [E_mul]
          exact mul_le_mul_of_nonneg_left base (by positivity)

/-- A permutation that extends the values `g` on `S` and respects the lists elsewhere. -/
private def Extends (A : W n → Finset (W n)) (S : Finset (W n)) (g : W n → W n)
    (σ : Equiv.Perm (W n)) : Prop :=
  (∀ x ∈ S, σ x = g x) ∧ ∀ x ∉ S, σ x ∈ A x

/-- An event that depends only on the values at the positions in `T`. -/
def Reads (T : Finset (W n)) (B : Equiv.Perm (W n) → Prop) : Prop :=
  ∀ σ τ, (∀ x ∈ T, σ x = τ x) → B σ → B τ

section
variable {e : ℝ} (h1 : ∀ x ∉ S, (1 - e) * 2 ^ n ≤ #(A x))
  (h2 : ∀ a, (#{x | x ∉ S ∧ a ∉ A x} : ℝ) ≤ e * 2 ^ n) (h3 : (#S : ℝ) ≤ e * 2 ^ n)
include h1 h2 h3

private lemma completion (he : 4 * e < 1) {g : W n → W n} (hg : Set.InjOn g S) :
    ∃ σ, Extends A S g σ := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  let t (x : W n) : Finset (W n) := if x ∈ S then {g x} else A x \ S.image g
  have ht {x} (hx : x ∉ S) : t x = A x \ S.image g := ite_eq_right hx
  have key (Z : Finset (W n)) (hZ : ∀ x ∈ Z, x ∉ S) : #Z ≤ #(Z.biUnion t) := by
    rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have a : (1 - 2 * e) * 2 ^ n ≤ #(Z.biUnion t) := by
      have a1 := card_le_card (subset_biUnion_of_mem t hx)
      rw [ht (hZ x hx)] at a1
      have a2 := le_card_sdiff (S.image g) (A x)
      have a3 := card_image_le (s := S) (f := g)
      have a4 := h1 x (hZ x hx)
      have a5 : (#(A x) : ℝ) ≤ #(Z.biUnion t) + #S := by exact_mod_cast (by omega)
      linarith
    by_cases hc : (#Z : ℝ) ≤ (1 - 2 * e) * 2 ^ n
    · exact_mod_cast hc.trans a
    have sub : (S.image g)ᶜ ⊆ Z.biUnion t := by
      intro v hv
      by_contra hn
      have : Z ⊆ ({x | x ∉ S ∧ v ∉ A x} : Finset (W n)) := fun z hz => mem_filter.mpr ⟨mem_univ _, hZ z hz,
        fun h => hn (mem_biUnion.mpr ⟨z, hz, by
          rw [ht (hZ z hz)]; exact mem_sdiff.mpr ⟨h, mem_compl.mp hv⟩⟩)⟩
      have : (#Z : ℝ) ≤ #{x | x ∉ S ∧ v ∉ A x} := by exact_mod_cast card_le_card this
      have := h2 v
      nlinarith
    calc
      #Z ≤ #Sᶜ := card_le_card fun x hx => mem_compl.mpr (hZ x hx)
      _ = #(S.image g)ᶜ := by rw [card_compl, card_compl, card_image_of_injOn hg]
      _ ≤ _ := card_le_card sub
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp fun Z => by
    have d : Disjoint ((Z.filter (· ∈ S)).image g) ((Z.filter (· ∉ S)).biUnion t) := by
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨z, hz, hv'⟩ := mem_biUnion.mp hv'
      rw [ht (mem_filter.mp hz).2] at hv'
      exact (mem_sdiff.mp hv').2 (image_subset_image (fun x hx => (mem_filter.mp hx).2) hv)
    calc
      #Z = #(Z.filter (· ∈ S)) + #(Z.filter (· ∉ S)) :=
        (card_filter_add_card_filter_not (s := Z) (· ∈ S)).symm
      _ ≤ #((Z.filter (· ∈ S)).image g) + #((Z.filter (· ∉ S)).biUnion t) := by
        refine add_le_add (card_image_of_injOn (hg.mono fun x hx => ?_)).ge
          (key _ fun x hx => (mem_filter.mp hx).2)
        exact (mem_filter.mp (mem_coe.mp hx)).2
      _ = _ := (card_union_of_disjoint d).symm
      _ ≤ _ := card_le_card (union_subset (fun v hv => by
          obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
          have := mem_filter.mp hz
          exact mem_biUnion.mpr ⟨z, this.1, by simp [t, this.2]⟩)
        (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _)))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun x hx => ?_, fun x hx => ?_⟩
  · have := hft x
    simpa [t, hx] using this
  · have := hft x
    rw [ht hx] at this
    exact (mem_sdiff.mp this).1

private lemma switching (g : W n → W n) {T : Finset (W n)} (hT : (#T : ℝ) ≤ e * 2 ^ n)
    {B : Equiv.Perm (W n) → Prop} (hB : Reads T B) {x : W n} (hS : x ∉ S) (hx : x ∉ T) (a : W n) :
    (1 - 4 * e) * 2 ^ n * #{σ | Extends A S g σ ∧ B σ ∧ σ x = a} ≤
      #{σ | Extends A S g σ ∧ B σ} := by
  let M : Finset (Equiv.Perm (W n)) := {σ | Extends A S g σ ∧ B σ ∧ σ x = a}
  let G (σ : Equiv.Perm (W n)) : Finset (W n) := {z | z ∉ S ∧ z ∉ T ∧ σ z ∈ A x ∧ a ∈ A z}
  have big (σ : Equiv.Perm (W n)) : (1 - 4 * e) * 2 ^ n ≤ #(G σ) := by
    have c1 : #(univ : Finset (W n)) ≤ #(G σ) + #S + #T + #(A x)ᶜ + #{z | z ∉ S ∧ a ∉ A z} := by
      have c2 : #{z | σ z ∉ A x} ≤ #(A x)ᶜ :=
        card_le_card_of_injOn σ (fun z hz => by simpa using hz) σ.injective.injOn
      refine le_trans (card_le_card (t := G σ ∪ S ∪ T ∪ ({z | σ z ∉ A x} : Finset (W n)) ∪
        ({z | z ∉ S ∧ a ∉ A z} : Finset (W n))) fun z _ => ?_) ?_
      · simp only [G, mem_union, mem_filter, mem_univ, true_and]; tauto
      · refine (card_union_le _ _).trans (add_le_add_left ?_ _)
        refine (card_union_le _ _).trans (add_le_add ?_ c2)
        exact (card_union_le _ _).trans (add_le_add_left (card_union_le _ _) _)
    have c3 : #(A x)ᶜ + #(A x) = #(univ : Finset (W n)) := by
      rw [add_comm, card_add_card_compl, card_univ]
    have c4 : (#(univ : Finset (W n)) : ℝ) = 2 ^ n := by simp
    have c1 : (#(univ : Finset (W n)) : ℝ) ≤
      #(G σ) + #S + #T + #(A x)ᶜ + #{z | z ∉ S ∧ a ∉ A z} := by exact_mod_cast c1
    have c3 : (#(A x)ᶜ : ℝ) + #(A x) = #(univ : Finset (W n)) := by exact_mod_cast c3
    have := h1 x hS
    have := h2 a
    linarith
  have inj : #(M.sigma G) ≤ #{σ | Extends A S g σ ∧ B σ} := by
    refine card_le_card_of_injOn (fun p => p.1 * Equiv.swap x p.2) ?_ ?_
    · rintro ⟨σ, z⟩ hp
      obtain ⟨hσ, hz⟩ := mem_sigma.mp (mem_coe.mp hp)
      obtain ⟨⟨hσ1, hσ2⟩, hσB, hσx⟩ := (mem_filter.mp hσ).2
      obtain ⟨zS, zT, zx, za⟩ := (mem_filter.mp hz).2
      have same {w} (h1 : w ≠ x) (h2 : w ≠ z) : (σ * Equiv.swap x z) w = σ w := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ⟨fun w hw => ?_, fun w hw => ?_⟩, ?_⟩)
      · rw [same (by rintro rfl; exact hS hw) (by rintro rfl; exact zS hw), hσ1 w hw]
      · by_cases hwz : w = z
        · subst hwz; simpa [hσx] using za
        by_cases hwx : w = x
        · subst hwx; simpa using zx
        rw [same hwx hwz]; exact hσ2 w hw
      · refine hB σ _ (fun w hw => (same ?_ ?_).symm) hσB <;> rintro rfl <;> contradiction
    · rintro ⟨σ, z⟩ hp ⟨τ, w⟩ hq h
      have hp := (mem_filter.mp (mem_sigma.mp (mem_coe.mp hp)).1).2.2.2
      have hq := (mem_filter.mp (mem_sigma.mp (mem_coe.mp hq)).1).2.2.2
      simp only at h hp hq
      have e1 : (σ * Equiv.swap x z) z = a := by simp [hp]
      have e2 : (σ * Equiv.swap x z) w = a := by rw [h]; simp [hq]
      obtain rfl := (σ * Equiv.swap x z).injective (e1.trans e2.symm)
      rw [mul_right_cancel h]
  rw [card_sigma] at inj
  calc
    _ = ∑ σ ∈ M, (1 - 4 * e) * 2 ^ n := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ σ ∈ M, (#(G σ) : ℝ) := sum_le_sum fun σ _ => big σ
    _ ≤ _ := by exact_mod_cast inj

/-- A random permutation with prescribed lists and nearly independent values. -/
theorem exists_placement (he : 4 * e < 1)
    (hS : ∀ x ∈ S, 2 * #{z ∈ S | #(A z) ≤ #(A x)} ≤ #(A x)) :
    ∃ w : Equiv.Perm (W n) → ℝ, Weight w ∧ (∀ σ, 0 < w σ → ∀ x, σ x ∈ A x) ∧
      (∀ (T : Finset (W n)) (B : Equiv.Perm (W n) → Prop) (x a : W n), (#T : ℝ) ≤ e * 2 ^ n →
        Reads T B → x ∉ S → x ∉ T →
        (1 - 4 * e) * 2 ^ n * Pr w (fun σ => B σ ∧ σ x = a) ≤ Pr w B) ∧
      ∀ (T : Finset (W n)) (φ : W n → W n), (#T : ℝ) ≤ e * 2 ^ n →
        Pr w (fun σ => ∀ x ∈ T, σ x = φ x) ≤
          ∏ x ∈ T, if x ∈ S then 2 / (#(A x) : ℝ) else ((1 - 4 * e) * 2 ^ n)⁻¹ := by
  have m0 : (0 : ℝ) < (1 - 4 * e) * 2 ^ n := mul_pos (by linarith) (by positivity)
  obtain ⟨Ω, _, w, f, hw, hf, hj⟩ := greedy hS S subset_rfl
  let C (o : Ω) : Finset (Equiv.Perm (W n)) := {σ | Extends A S (f o) σ}
  let k (o : Ω) : Equiv.Perm (W n) → ℝ := if (C o).Nonempty then unif (C o) else unif univ
  have hk (o) : Weight (k o) := by
    simp only [k]; split_ifs with h
    exacts [unif_weight h, unif_weight univ_nonempty]
  have hC {o} (ho : 0 < w o) : k o = unif (C o) := by
    obtain ⟨σ, hσ⟩ := completion h1 h2 h3 he (hf o ho).1
    exact ite_eq_left ⟨σ, mem_filter.mpr ⟨mem_univ _, hσ⟩⟩
  let u (σ : Equiv.Perm (W n)) : ℝ := ∑ o, w o * k o σ
  have mix (g : Equiv.Perm (W n) → ℝ) : E u g = E w fun o => E (k o) g := by
    simp only [E, u, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hu : Weight u := by
    refine ⟨fun σ => sum_nonneg fun o _ => mul_nonneg (hw.nonneg _) ((hk o).nonneg _), ?_⟩
    have := mix fun _ => 1
    simp only [E_const (hk _), E_const hw] at this
    simpa [E] using this
  have sw (T : Finset (W n)) (B : Equiv.Perm (W n) → Prop) (x a : W n) (hT : (#T : ℝ) ≤ e * 2 ^ n)
      (hB : Reads T B) (hxS : x ∉ S) (hxT : x ∉ T) :
      (1 - 4 * e) * 2 ^ n * Pr u (fun σ => B σ ∧ σ x = a) ≤ Pr u B := by
    rw [Pr, Pr, mix, mix, ← E_mul]
    refine E_mono_supp hw fun o ho => ?_
    change _ * Pr (k o) (fun σ => B σ ∧ σ x = a) ≤ Pr (k o) B
    rw [hC ho, Pr_unif, Pr_unif, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simp only [C, filter_filter]
    exact switching h1 h2 h3 (f o) hT hB hxS hxT a
  refine ⟨u, hu, fun σ hσ x => ?_, sw, ?_⟩
  · obtain ⟨o, _, ho⟩ := exists_ne_zero_of_sum_ne_zero hσ.ne'
    have h1 : 0 < w o := (hw.nonneg o).lt_of_ne' (left_ne_zero_of_mul ho)
    have h2 : 0 < k o σ := ((hk o).nonneg σ).lt_of_ne' (right_ne_zero_of_mul ho)
    rw [hC h1] at h2
    have h2 := (mem_filter.mp (unif_pos h2)).2
    by_cases hx : x ∈ S
    · rw [h2.1 x hx]; exact (hf o h1).2 x hx
    · exact h2.2 x hx
  · have base (T : Finset (W n)) (hT : T ⊆ S) (φ : W n → W n) :
        Pr u (fun σ => ∀ x ∈ T, σ x = φ x) ≤ ∏ x ∈ T, 2 / (#(A x) : ℝ) := by
      refine le_trans ?_ (hj T hT φ)
      rw [Pr, mix]
      refine E_mono_supp hw fun o ho => ?_
      refine (E_mono_supp (hk o) (g := fun _ => ind (∀ x ∈ T, f o x = φ x)) fun σ hσ =>
        ind_mono fun h x hx => ?_).trans_eq (E_const (hk o) _)
      rw [hC ho] at hσ
      rw [← h x hx, (mem_filter.mp (unif_pos hσ)).2.1 x (hT hx)]
    intro T φ
    have step (U : Finset (W n)) : (∀ x ∈ U, x ∉ S) → ∀ P ⊆ S, (#(U ∪ P) : ℝ) ≤ e * 2 ^ n →
        Pr u (fun σ => ∀ x ∈ U ∪ P, σ x = φ x) ≤
          (∏ _x ∈ U, ((1 - 4 * e) * 2 ^ n)⁻¹) * ∏ x ∈ P, 2 / (#(A x) : ℝ) := by
      induction U using Finset.induction_on with
      | empty => intro _ P hP _; simpa using base P hP φ
      | insert x U hx ih =>
        intro hU P hP hc
        have xS := hU x (mem_insert_self _ _)
        have xT : x ∉ U ∪ P := by
          rw [mem_union, not_or]; exact ⟨hx, fun h => xS (hP h)⟩
        have hc' : (#(U ∪ P) : ℝ) ≤ e * 2 ^ n := le_trans (by
          exact_mod_cast card_le_card (union_subset_union_left (subset_insert _ _))) hc
        have a := ih (fun z hz => hU z (mem_insert_of_mem hz)) P hP hc'
        have b := sw (U ∪ P) (fun σ => ∀ x ∈ U ∪ P, σ x = φ x) x (φ x) hc'
          (fun σ τ h hσ z hz => (h z hz).symm.trans (hσ z hz)) xS xT
        rw [prod_insert hx, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ m0, mul_comm]
        refine le_trans (mul_le_mul_of_nonneg_left (Pr_mono hu fun σ _ h => ?_) m0.le) (b.trans a)
        exact ⟨fun z hz => h z (union_subset_union_left (subset_insert _ _) hz),
          h x (mem_union_left _ (mem_insert_self _ _))⟩
    intro hT
    have eq : T.filter (· ∉ S) ∪ T.filter (· ∈ S) = T := by
      ext z; simp only [mem_union, mem_filter]; tauto
    have := step (T.filter (· ∉ S)) (fun x hx => (mem_filter.mp hx).2) (T.filter (· ∈ S))
      (fun x hx => (mem_filter.mp hx).2) (by rw [eq]; exact hT)
    rw [eq] at this
    refine this.trans_eq ?_
    rw [prod_ite, mul_comm]

end

end SpanningCube
