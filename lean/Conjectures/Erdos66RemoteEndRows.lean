module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteEndRows.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteRows

/-! The zero shifts at the first four planes and the affine-line bound
at the last three planes. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {F : Type*} [Field F] [Fintype F] {D : Tests F} {w : Planes F → ℝ}
    {U : Endo F} {C : ℝ} {l s : ℕ}

def SparseLines (D : Tests F) (C : ℝ) : Prop :=
  ∀ i, ∀ a b : F × F, b ≠ 0 →
    ((univ.filter fun t : F ↦ a + t • b ∈ D i).card : ℝ) ≤ C

theorem initial_mass (h : GoodMap w C U) (hc : 1 ≤ C) (hw : WeightBound w C)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F) (v : Planes F) :
    mass w (live D 0 4 U v) ≤ 5*C^5*height (Fintype.card F)^3 * (Fintype.card F : ℝ)^12 := by
  let p := (Fintype.card F : ℝ)
  have hp : 1 ≤ p := by unfold p; exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  have hh := height_one hp
  let B := fun i : Fin 4 ↦ D (i.castLE (by decide))
  let f := fun x ↦ project (l := 4) (by decide) U (v-x)
  have hs : live D 0 4 U v ⊆ univ.filter (fun x ↦ f x ∈ Fintype.piFinset B) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    have ha := (mem_filter.mp hx).2 (i.castLE (by decide)) i.isLt
    simpa [B,f,project,trunc_apply] using ha
  apply (mass_mono hw.nonneg hs).trans
  unfold mass
  rw [← sum_fiberwise_eq_sum_filter]
  calc
    _ ≤ ∑ _a ∈ Fintype.piFinset B, 5*C*height p^3*p^8 :=
      sum_le_sum fun a _ ↦ h.four hc hw v a
    _ ≤ (C*p)^4 * (5*C*height p^3*p^8) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_card B fun i ↦ hd _) (by positivity)
    _ = 5*C^5*height p^3*p^12 := by ring

omit [Fintype F] in
theorem remaining_plane (h : l+s = 16) (hu : Function.Injective U) {x y v : Planes F}
    (hne : y ≠ x)
    (he : prefixKey h.le U v x = prefixKey h.le U v y) :
    ∃ j : Fin s, U (y-x) (index h.le j) ≠ 0 := by
  have hne' : U (y-x) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (hu.ne hne)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne'
  have hli : l ≤ i.val := by
    by_contra! hl
    have hp := (trunc_eq_iff (start_le h.le) _ _).mp he i hl
    simp only [map_sub,Pi.sub_apply] at hp
    apply hi
    rw [map_sub,Pi.sub_apply]
    change U y i - U x i = 0
    exact sub_eq_zero.mpr (by simpa using hp.symm)
  let j : Fin s := ⟨i.val-l,by omega⟩
  have hij : index h.le j = i := Fin.ext (Nat.add_sub_of_le hli)
  exact ⟨j, by rw [hij]; exact hi⟩

theorem selected_line {h : l+s ≤ 16} {v x y : Planes F} {k : Row F s}
    {S : Finset (Planes F)} (hd : SparseLines D C)
    (hs : ∀ z ∈ S, window h D (U (v-z)) k)
    (j : Fin s) (hj : U (y-x) (index h j) ≠ 0) :
    ((S ∩ line x y).card : ℝ) ≤ C := by
  let i := index h j
  let a := U (v-x) i - k j
  let b := -U (y-x) i
  let T := univ.filter fun t : F ↦ a + t • b ∈ D i
  have hsub : S ∩ line x y ⊆ T.image (fun t ↦ x + t • (y-x)) := by
    intro z hz
    obtain ⟨hz',hz''⟩ := mem_inter.mp hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz''
    refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    have he : a + t • b = U (v-(x+t • (y-x))) i - k j := by
      unfold a b
      rw [smul_neg, ← sub_eq_add_neg, sub_right_comm,sub_add_eq_sub_sub,
        map_sub U (v-x) (t • (y-x)),map_smul,Pi.sub_apply,Pi.smul_apply]
    rw [he]
    exact hs _ hz' j
  exact (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans
    (hd i a b (neg_ne_zero.mpr hj))

theorem final_row (h : GoodMap w C U) (hc : 1 ≤ C) (hw : WeightBound w C)
    (hu : Function.Injective U) (hd : SparseLines D C)
    (ht : tripleLimit C (Fintype.card F) 13 ≤ 1)
    (v : Planes F) (S : Finset (Planes F)) (a : Row F 13) (k : Row F 3) :
    mass w (rowPart (by decide) D U v S a k) ≤ 4*C^2 := by
  let T := rowPart (by decide) D U v S a k
  have he : ∀ x ∈ T, prefixKey (l := 13) (s := 3) (by decide) U v x = a :=
    fun _ hx ↦ (mem_filter.mp (mem_filter.mp hx).1).2
  have he' : ∀ x ∈ T, ∀ y ∈ T,
      project (l := 13) (by decide) U x = project (l := 13) (by decide) U y := by
    intro x hx y hy
    have hxy := (he x hx).trans (he y hy).symm
    simp only [prefixKey,map_sub,sub_right_inj] at hxy
    exact hxy
  have hT : localTriples w T ≤ 1 := (localTriples_le hw.nonneg _ T he').trans
    ((h.2 (13 : Fin 17) (by decide)).trans ht)
  have hc0 := zero_le_one.trans hc
  have hc2 := le_self_pow₀ hc (show 2 ≠ 0 by decide)
  rcases line_alternative hc0 hw.nonneg hw.point hT with h' | ⟨x,hx,y,hy,hne,ho⟩
  · exact h'.trans (by linarith only [hc,hc2])
  obtain ⟨j,hj⟩ := remaining_plane (l := 13) (s := 3) rfl hu hne ((he x hx).trans (he y hy).symm)
  have hl := selected_line (S := T) (v := v) (k := k) hd
    (fun _ hz ↦ (mem_filter.mp hz).2) j hj
  have hL := (mass_le_card hw.point (T ∩ line x y)).trans (mul_le_mul_of_nonneg_right hl hc0)
  change mass w T ≤ 4*C^2
  rw [← mass_split w T (line x y)]
  linarith only [hL,ho,hc,hc2]

end Erdos66.Remote
