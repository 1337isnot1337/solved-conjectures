import GrekosScalarRun
import GrekosScalarSeed

/-!
# Maximal sets of represented labels in a finite box

Use the scalar density estimate to seed the box. A maximal set gives
the complementary upper bound from the run argument, which is strictly
smaller than the seed density in the chosen dimension.
-/

namespace GrekosScalar
open GrekosOrderGrowth.Uniform GrekosGroupOrders Finset

variable {H : Type*} [AddCommGroup H] {m d : ℕ}
    {T A : Set H} {pool : Finset H} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

private abbrev Box (d : ℕ) := Fin d → Fin d

private def boxStep [NeZero d] (i : Fin d) : Equiv.Perm (Box d) where
  toFun w := Function.update w i (w i + 1)
  invFun w := Function.update w i (w i - 1)
  left_inv w := by simp
  right_inv w := by simp

private def topFace (i : Fin d) : Finset (Box d) :=
  univ.filter fun w => (w i).val + 1 = d

/-- Overwriting the top coordinate recovers disjoint copies of the face. -/
private theorem face_size (i : Fin d) :
    d * (topFace i).card ≤ Fintype.card (Box d) := by
  suffices h : ((univ : Finset (Fin d)) ×ˢ topFace i).card ≤ (univ : Finset (Box d)).card by
    simpa only [card_product, card_univ, Fintype.card_fin] using h
  refine card_le_card_of_injOn (fun p => Function.update p.2 i p.1)
    (fun _ _ => mem_univ _) ?_
  intro p hp q hq eq
  refine Prod.ext ?_ (funext fun j => ?_)
  · simpa using congrFun eq i
  · by_cases h : j = i
    · subst j
      have hp' := (mem_filter.mp (mem_product.mp hp).2).2
      have hq' := (mem_filter.mp (mem_product.mp hq).2).2
      exact Fin.ext (Nat.add_right_cancel (hp'.trans hq'.symm))
    simpa [h] using congrFun eq j

private def value (a : Fin d → H) (e : H) (w : Box d) : H :=
  ∑ i, (w i).val • (a i - e)

private def boxAxes [NeZero d] (a : Fin d → H) (e : H) :
    Axes a e (value a e) where
  step := boxStep
  face := topFace
  small := face_size
  shift i w hw := by
    have inc : (w i).val + 1 < d := by
      have h : (w i).val + 1 ≠ d := fun he => hw (mem_filter.mpr ⟨mem_univ _, he⟩)
      omega
    have eq (j : Fin d) : ((boxStep i w) j).val • (a j - e) =
        (w j).val • (a j - e) + if j = i then a i - e else 0 := by
      by_cases h : j = i
      · subst j
        simp [boxStep, Fin.val_add_one_of_lt' inc, add_smul]
      simp [boxStep, h]
    simp only [value, eq, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    abel

private def revAxes {a : Fin d → H} {e : H} {u : Λ → H}
    (ax : Axes a e u) : Axes a e (-u) where
  step i := (ax.step i).symm
  face i := (ax.face i).image (ax.step i)
  small i := by
    rw [card_image_of_injective _ (ax.step i).injective]
    exact ax.small i
  shift i w hw := by
    have h : (ax.step i).symm w ∉ ax.face i := fun mem =>
      hw (mem_image.mpr ⟨_, mem, (ax.step i).apply_symm_apply _⟩)
    have eq := ax.shift i _ h
    rw [Equiv.apply_symm_apply] at eq
    simp only [Pi.neg_apply]
    rw [eq]
    abel

/-- Maximize the number of represented labels over all translates and
offset maps with the given axes. Reversing the axes makes the opposite
sign admissible in the same maximization. -/
private theorem sparse_all [DecidableEq H] {a : Fin d → H} {e : H} {u : Λ → H}
    (hm : 2 ≤ m) (hyp : Hyp T A m pool) (hd : 0 < d)
    (inj : Function.Injective a) (ha : ∀ i, Bad T A m (a i))
    (he : e ∈ A) (hne : ∀ i, e ≠ a i)
    (ax : Axes a e u) (z : H) (W : Finset Λ)
    (rep : ∀ w ∈ W, z + u w ∈ Sums A m) :
    d * W.card ≤ 5*m^2 * Fintype.card Λ := by
  classical
  let candidates := (univ : Finset (Finset Λ)).filter fun V =>
    ∃ f : Λ → H, Nonempty (Axes a e f) ∧ ∃ y : H, ∀ v ∈ V, y + f v ∈ Sums A m
  have hw : W ∈ candidates := mem_filter.mpr ⟨mem_univ _, u, ⟨ax⟩, z, rep⟩
  obtain ⟨V, hv, best⟩ := exists_max_image candidates card ⟨W, hw⟩
  obtain ⟨f, ⟨af⟩, y, hy⟩ := (mem_filter.mp hv).2
  refine (Nat.mul_le_mul_left d (best W hw)).trans
    (sparse hm hyp hd inj ha he hne af y V hy ?_)
  intro b U hU
  refine best U (mem_filter.mpr ⟨mem_univ _, -f, ⟨revAxes af⟩, b, ?_⟩)
  simpa only [Pi.neg_apply, sub_eq_add_neg] using hU

/-- A lower density of 1/n for arbitrary finite nonempty tables forces
a pool bound by comparison with the upper density in dimension 6 m² n. -/
theorem pool_of_seed [DecidableEq H] {n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    (hyp : Hyp T A m pool)
    (seeded : ∀ (L : Type) [Fintype L] [DecidableEq L] [Nonempty L], m*n ≤ pool.card →
      ∀ u : L → H, ∃ (z : H) (W : Finset L), Fintype.card L ≤ n*W.card ∧
        ∀ w ∈ W, z + u w ∈ Sums A m) :
    pool.card < 6*m^2*n + 1 := by
  by_contra! many
  let d := 6*m^2*n
  have hm' : 0 < m := by omega
  have hd : 0 < d := by unfold d; positivity
  let : NeZero d := ⟨hd.ne'⟩
  have size : m*n ≤ pool.card := by
    have le : m ≤ 6*m^2 := by nlinarith
    exact (Nat.mul_le_mul_right _ le).trans ((Nat.le_succ d).trans many)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (d + 1)) ≤ Fintype.card pool by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact many)
  let a : Fin d → H := fun i => (b i.castSucc).val
  let e := (b (Fin.last d)).val
  have inj : Function.Injective a :=
    fun _ _ h => Fin.castSucc_injective _ (b.injective (Subtype.ext h))
  have ha : ∀ i, Bad T A m (a i) := fun i => hyp.bad _ (b i.castSucc).property
  have he : e ∈ A := (hyp.bad _ (b (Fin.last d)).property).1
  have hne : ∀ i, e ≠ a i :=
    fun i h => Fin.castSucc_ne_last i (b.injective (Subtype.ext h.symm))
  obtain ⟨z, W, dense, rep⟩ := seeded (Box d) size (value a e)
  have upper := sparse_all hm hyp hd inj ha he hne (boxAxes a e) z W rep
  have lower := Nat.mul_le_mul_left (6*m^2) dense
  rw [← Nat.mul_assoc] at lower
  have strict : 5*m^2 < 6*m^2 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  exact (Nat.mul_lt_mul_of_pos_right strict Fintype.card_pos).not_ge (lower.trans upper)

/-- The ordinary seed gives the uniform bound for all m ≥ 2. -/
theorem pool_lt [DecidableEq H] (hm : 2 ≤ m) (hyp : Hyp T A m pool) :
    pool.card < dim m + 1 :=
  pool_of_seed (n := N m) hm ((by decide : 0 < 4).trans_le (N_ge m hm)) hyp
    (fun _ _ _ _ size u => seed hm hyp size u)

end GrekosScalar
