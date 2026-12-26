import Conjectures.CillerueloQuasiSidon.RolesAlgebra
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card

/-!
# The orbit coordinates of the role-separating code (roles.md)

For a pair of parabolas `P_α, P_β` over a finite field with `2 ≠ 0` and
`α β (α + β) (α - β) ≠ 0`, the second preimage `σ = secondPreimage α β` is an involution of
`F × F`. roles.md makes one binary coordinate for every two-element orbit and uses three facts,
proved here:

* `card_orbitsFst`: every set `S_x` of orbits containing a point with first entry `x` has
  `|F| - 1` elements (and the same for second entries, `card_orbitsSnd`);
* `orbitsFst_deg`: each orbit lies in at most two of the sets `S_x`;
* `card_orbitsFst_inter_orbitsSnd`: `|S_x ∩ T_y| ≤ 2`.
-/

namespace CillerueloQuasiSidon

variable {F : Type*} [Field F]

/-- The involution `σ` on pairs. -/
noncomputable def sig (α β : F) (p : F × F) : F × F := secondPreimage α β p.1 p.2

/-- The two-element orbit through `p`. -/
noncomputable def orbit (α β : F) (p : F × F) : Sym2 (F × F) := s(p, sig α β p)

/-- The coordinates: all two-element orbits. -/
noncomputable def orbits [Fintype F] [DecidableEq F] (α β : F) : Finset (Sym2 (F × F)) :=
  (Finset.univ.filter fun p : F × F => sig α β p ≠ p).image (orbit α β)

/-- `S_x`: the orbits containing a point with first entry `x`. -/
noncomputable def orbitsFst [Fintype F] [DecidableEq F] (α β : F) (x : F) : Finset (Sym2 (F × F)) :=
  (orbits α β).filter fun e => ∃ q ∈ e, q.1 = x

/-- `T_y`: the orbits containing a point with second entry `y`. -/
noncomputable def orbitsSnd [Fintype F] [DecidableEq F] (α β : F) (y : F) : Finset (Sym2 (F × F)) :=
  (orbits α β).filter fun e => ∃ q ∈ e, q.2 = y

section

variable {α β : F} (h2 : (2 : F) ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hab : α + β ≠ 0)
  (hamb : α ≠ β)

include hab in
lemma sig_sig (p : F × F) : sig α β (sig α β p) = p := by
  unfold sig
  exact secondPreimage_involutive hab p.1 p.2

include h2 hab in
lemma sig_eq_self_iff (p : F × F) : sig α β p = p ↔ α * p.1 = β * p.2 := by
  unfold sig
  exact secondPreimage_eq_self_iff h2 hab

include h2 hab in
lemma sig_fst_ne {p : F × F} (hp : sig α β p ≠ p) : (sig α β p).1 ≠ p.1 := by
  intro h
  apply hp
  rw [sig_eq_self_iff h2 hab]
  unfold sig secondPreimage at h
  simp only at h
  field_simp at h
  have h3 : (2 : F) * (α * p.1 - β * p.2) = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 h2
  · linear_combination h4

include h2 hab in
lemma sig_snd_ne {p : F × F} (hp : sig α β p ≠ p) : (sig α β p).2 ≠ p.2 := by
  intro h
  apply hp
  rw [sig_eq_self_iff h2 hab]
  unfold sig secondPreimage at h
  simp only at h
  field_simp at h
  have h3 : (2 : F) * (α * p.1 - β * p.2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 h2
  · linear_combination h4

include hab in
lemma sig_ne_iff {p : F × F} : sig α β (sig α β p) ≠ sig α β p ↔ sig α β p ≠ p := by
  rw [sig_sig hab]
  exact ne_comm

include h2 hab in
lemma orbit_injOn_fst (x : F) :
    Set.InjOn (fun z => orbit α β (x, z)) {z | sig α β (x, z) ≠ (x, z)} := by
  intro z hz z' hz' h
  simp only [orbit] at h
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact (Prod.mk.inj h1).2
  · exfalso
    exact sig_fst_ne h2 hab hz' (by rw [← h1])

include h2 hab in
lemma orbit_injOn_snd (y : F) :
    Set.InjOn (fun z => orbit α β (z, y)) {z | sig α β (z, y) ≠ (z, y)} := by
  intro z hz z' hz' h
  simp only [orbit] at h
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact (Prod.mk.inj h1).1
  · exfalso
    exact sig_snd_ne h2 hab hz' (by rw [← h1])

variable [Fintype F] [DecidableEq F]

include hab in
/-- `S_x` is the image of the non-fixed points with first entry `x`. -/
lemma orbitsFst_eq (x : F) : orbitsFst α β x =
    (Finset.univ.filter fun z : F => sig α β (x, z) ≠ (x, z)).image
      (fun z => orbit α β (x, z)) := by
  ext e
  simp only [orbitsFst, orbits, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, q, hq, hqx⟩
    rcases Sym2.mem_iff.1 hq with rfl | rfl
    · subst hqx; exact ⟨q.2, hp, rfl⟩
    · subst hqx
      refine ⟨(sig α β p).2, (sig_ne_iff hab).2 hp, ?_⟩
      show orbit α β (sig α β p) = orbit α β p
      unfold orbit
      rw [sig_sig hab, Sym2.eq_swap]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨(x, z), hz, rfl⟩, (x, z), Sym2.mem_mk_left _ _, rfl⟩

include hab in
/-- `T_y` is the image of the non-fixed points with second entry `y`. -/
lemma orbitsSnd_eq (y : F) : orbitsSnd α β y =
    (Finset.univ.filter fun z : F => sig α β (z, y) ≠ (z, y)).image
      (fun z => orbit α β (z, y)) := by
  ext e
  simp only [orbitsSnd, orbits, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, q, hq, hqy⟩
    rcases Sym2.mem_iff.1 hq with rfl | rfl
    · subst hqy; exact ⟨q.1, hp, rfl⟩
    · subst hqy
      refine ⟨(sig α β p).1, (sig_ne_iff hab).2 hp, ?_⟩
      show orbit α β (sig α β p) = orbit α β p
      unfold orbit
      rw [sig_sig hab, Sym2.eq_swap]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨(z, y), hz, rfl⟩, (z, y), Sym2.mem_mk_left _ _, rfl⟩

include h2 hab hβ in
/-- `|S_x| = |F| - 1`. -/
theorem card_orbitsFst (x : F) : (orbitsFst α β x).card = Fintype.card F - 1 := by
  rw [orbitsFst_eq hab, Finset.card_image_of_injOn (by
    intro z hz z' hz' h
    exact orbit_injOn_fst h2 hab x (by simpa using hz) (by simpa using hz') h)]
  have : (Finset.univ.filter fun z : F => sig α β (x, z) ≠ (x, z)) =
      Finset.univ.erase (α * x / β) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [Ne, sig_eq_self_iff h2 hab]
    have key : α * x = β * z ↔ z = α * x / β := by
      rw [eq_div_iff hβ]; constructor <;> intro h <;> linear_combination -h
    exact not_congr key
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

include h2 hab hα in
/-- `|T_y| = |F| - 1`. -/
theorem card_orbitsSnd (y : F) : (orbitsSnd α β y).card = Fintype.card F - 1 := by
  rw [orbitsSnd_eq hab, Finset.card_image_of_injOn (by
    intro z hz z' hz' h
    exact orbit_injOn_snd h2 hab y (by simpa using hz) (by simpa using hz') h)]
  have : (Finset.univ.filter fun z : F => sig α β (z, y) ≠ (z, y)) =
      Finset.univ.erase (β * y / α) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [Ne, sig_eq_self_iff h2 hab]
    have key : α * z = β * y ↔ z = β * y / α := by
      rw [eq_div_iff hα]; constructor <;> intro h <;> linear_combination h
    exact not_congr key
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- Each orbit lies in at most two of the sets `S_x`. -/
theorem orbitsFst_deg (e : Sym2 (F × F)) (x y z : F) (hx : e ∈ orbitsFst α β x)
    (hy : e ∈ orbitsFst α β y) (hz : e ∈ orbitsFst α β z) : x = y ∨ x = z ∨ y = z := by
  simp only [orbitsFst, orbits, Finset.mem_filter, Finset.mem_image] at hx hy hz
  obtain ⟨⟨p, -, rfl⟩, qx, hqx, rfl⟩ := hx
  obtain ⟨-, qy, hqy, rfl⟩ := hy
  obtain ⟨-, qz, hqz, rfl⟩ := hz
  unfold orbit at hqx hqy hqz
  rcases Sym2.mem_iff.1 hqx with rfl | rfl <;> rcases Sym2.mem_iff.1 hqy with rfl | rfl <;>
    rcases Sym2.mem_iff.1 hqz with rfl | rfl <;> simp

include hab hamb in
/-- `|S_x ∩ T_y| ≤ 2`. -/
theorem card_orbitsFst_inter_orbitsSnd (x y : F) :
    (orbitsFst α β x ∩ orbitsSnd α β y).card ≤ 2 := by
  -- every such orbit is `orbit (x, z)` with `z = y` or `σ(x,z).2 = y`
  have hsub : orbitsFst α β x ∩ orbitsSnd α β y ⊆
      ({y, (y * (α + β) - 2 * α * x) / (α - β)} : Finset F).image
        (fun z => orbit α β (x, z)) := by
    intro e he
    rw [Finset.mem_inter] at he
    obtain ⟨hx, hy⟩ := he
    rw [orbitsFst_eq hab, Finset.mem_image] at hx
    obtain ⟨z, -, rfl⟩ := hx
    simp only [orbitsSnd, Finset.mem_filter] at hy
    obtain ⟨-, q, hq, hqy⟩ := hy
    rw [Finset.mem_image]
    refine ⟨z, ?_, rfl⟩
    unfold orbit at hq
    rcases Sym2.mem_iff.1 hq with rfl | rfl
    · simp [← hqy]
    · rw [Finset.mem_insert, Finset.mem_singleton]
      right
      unfold sig secondPreimage at hqy
      simp only at hqy
      have hamb' : α - β ≠ 0 := sub_ne_zero.2 hamb
      field_simp at hqy ⊢
      linear_combination hqy
  calc (orbitsFst α β x ∩ orbitsSnd α β y).card
      ≤ (({y, (y * (α + β) - 2 * α * x) / (α - β)} : Finset F).image
        (fun z => orbit α β (x, z))).card := Finset.card_le_card hsub
    _ ≤ ({y, (y * (α + β) - 2 * α * x) / (α - β)} : Finset F).card := Finset.card_image_le
    _ ≤ 2 := Finset.card_le_two

end

end CillerueloQuasiSidon
