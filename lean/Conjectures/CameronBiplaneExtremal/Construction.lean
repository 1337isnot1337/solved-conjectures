import Conjectures.CameronBiplaneExtremal.TypeTwo
import Conjectures.CameronBiplaneExtremal.Deletion
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The construction for a prime `r ≡ 1 (mod lam)`

`construction` applies the results on the blocks of the three types to `K = 𝔽_r` and
`F = 𝔽_{r²}`. The part size `k`, the numbers `M` and `J` of labels, and the prime `l` for the
traces are parameters; `CameronBiplaneExtremal.Bounds` chooses them.
-/

namespace CameronBiplaneExtremal

open Finset

section Classes

variable {K F : Type} [Field K] [Field F] [Algebra K F] {H : Subgroup Kˣ} [Fintype H]
  [Fintype F] [DecidableEq F]

/-- Every `q`-class has `(q - 1) / |H|` points. -/
lemma card_class (s : Option F) :
    ((points H).filter fun p => cl p = s).card * Fintype.card H = Fintype.card F - 1 := by
  obtain ⟨v, hv, hs⟩ : ∃ v : F × F, v ≠ 0 ∧ slope v = s := by
    rcases s with _ | s
    · exact ⟨(0, 1), by simp, by simp [slope]⟩
    · exact ⟨(1, s), by simp, by simp [slope]⟩
  subst hs
  have himg : ((points H).filter fun p => cl p = slope v)
      = (univ.erase (0 : F)).image fun t => orb H (t • v) := by
    ext p
    simp only [mem_filter, mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨hp, hc⟩
      obtain ⟨x, hx, rfl⟩ := mem_points.1 hp
      rw [cl_orb, eq_comm, slope_eq_iff_smul hv hx] at hc
      obtain ⟨t, rfl⟩ := hc
      exact ⟨t, fun h => hx (by rw [h, zero_smul]), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨orb_mem_points (smul_ne_zero ht hv), by rw [cl_orb, slope_smul ht]⟩
  have h1 := card_eq_sum_card_image (fun t : F => orb H (t • v)) (univ.erase (0 : F))
  have h2 : ∀ p ∈ (univ.erase (0 : F)).image (fun t => orb H (t • v)),
      ((univ.erase (0 : F)).filter fun t => orb H (t • v) = p).card = Fintype.card H := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
    have ht0 := (mem_erase.1 ht).1
    rw [← card_univ]
    symm
    refine card_bij (fun h _ => el F h * t) ?_ ?_ ?_
    · intro h _
      refine mem_filter.2 ⟨mem_erase.2 ⟨mul_ne_zero (el_ne_zero h) ht0, mem_univ _⟩, ?_⟩
      rw [mul_smul, ← smul_vec, orb_smul]
    · intro h _ h' _ e
      exact el_injective (mul_right_cancel₀ ht0 e)
    · intro t' ht'
      obtain ⟨_, h3⟩ := mem_filter.1 ht'
      obtain ⟨h, hh⟩ := orb_eq_iff.1 h3.symm
      rw [smul_smul] at hh
      exact ⟨h, mem_univ _, (el_smul_left_cancel hv hh).symm⟩
  rw [himg, ← card_univ (α := F), ← card_erase_of_mem (mem_univ (0 : F)), h1, sum_congr rfl h2,
    sum_const, smul_eq_mul]

variable (H) in
/-- There are `q + 1` classes. -/
lemma card_classes : ((points H).image (cl (F := F))).card = Fintype.card F + 1 := by
  have : (points H).image (cl (F := F)) = (univ : Finset (Option F)) := by
    refine eq_univ_of_forall fun s => mem_image.2 ?_
    rcases s with _ | s
    · exact ⟨orb H (0, 1), orb_mem_points (by simp), by rw [cl_orb]; simp [slope]⟩
    · exact ⟨orb H (1, s), orb_mem_points (by simp), by rw [cl_orb]; simp [slope]⟩
  rw [this, card_univ, Fintype.card_option]

/-- Every `r`-class has at most `r` points. -/
lemma card_ray_class [Fintype K] [DecidableEq K] (R : Finset (F × F)) :
    ((points H).filter fun p => ray (K := K) p = R).card ≤ Fintype.card K := by
  by_cases hne : ((points H).filter fun p => ray (K := K) p = R).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨hp, rfl⟩ := mem_filter.1 hp₀
    obtain ⟨x, hx, rfl⟩ := mem_points.1 hp
    refine le_trans (card_le_card (t := univ.image fun k : Kˣ => orb H (k • x)) ?_)
      (card_image_le.trans ?_)
    · intro p hp
      obtain ⟨hp, h⟩ := mem_filter.1 hp
      obtain ⟨y, hy, rfl⟩ := mem_points.1 hp
      obtain ⟨k, rfl⟩ := ray_eq_iff.1 h.symm
      exact mem_image_of_mem _ (mem_univ _)
    · rw [card_univ, Fintype.card_units]; exact Nat.sub_le _ _
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp

omit [Fintype F] in
lemma ray_cl [Fintype K] [DecidableEq K] {p p' : Finset (F × F)}
    (h : ray (K := K) p = ray (K := K) p') : cl p = cl p' := by
  have h1 : rep p' ∈ ray (K := K) p' := mem_image.2 ⟨1, mem_univ _, one_smul _ _⟩
  rw [← h] at h1
  obtain ⟨k, _, hk⟩ := mem_image.1 h1
  rw [units_smul_vec] at hk
  rw [cl, cl, ← hk, slope_smul (by simp)]

end Classes

/-- The multiplicative group of `𝔽_r` has a subgroup of every order that divides `r - 1`. -/
lemma exists_subgroup {r lam : ℕ} [Fact r.Prime] (h : lam ∣ r - 1) :
    ∃ H : Subgroup (ZMod r)ˣ, Nat.card H = lam := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod r)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hr : 0 < r - 1 := by have := (Fact.out : r.Prime).two_le; omega
  refine ⟨Subgroup.zpowers (g ^ ((r - 1) / lam)), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd hr h)
    (Nat.pos_of_dvd_of_pos h hr)).ne' (by rw [hg]; exact Nat.div_dvd_of_dvd h), hg,
    Nat.div_div_self h hr.ne']

/-- **The construction**, with the numbers of blocks of types 2 and 3 as `c₂` and `c₃`. The number
of points before the deletion is `N` with `N lam = r⁴ - 1`, and a `q`-class has `g` points with
`g lam = r² - 1`. -/
theorem construction {lam r k M J l g N : ℕ} (hr : r.Prime) (hlam : 2 ≤ lam)
    (hdvd : lam ∣ r - 1) (hg : g * lam = r ^ 2 - 1) (hN : N * lam = r ^ 4 - 1) (hk : 0 < k)
    (hkr : k ≤ r) (hM : 0 < M) (hJ : 0 < J) (hk5 : lam ^ 3 * k ^ 2 < r - 1) (hr3 : 3 < r)
    (hrl : lam + 1 < r) (hl : l.Prime) (hlaml : lam < l) (hl2 : r ≤ l ^ 2) :
    ∃ c₂ c₃ : ℕ,
      M ^ 2 * k * c₂ ≤ r * (M ^ 2 * (r ^ 2 * (r + 1) + k * (r ^ 2 * M)) + k * (4 * (r ^ 2) ^ 2))
        + M ^ 2 * k * (2 * r ^ 2) ∧
      J ^ 2 * c₃ ≤ J ^ 3 + J * ((r ^ 2 + 1) * (g * (2 * lam * l)) ^ 2)
        + ((N + c₂) * (r ^ 2 * (2 * lam * l)) ^ 3 + (N * (2 * lam * l) ^ 2) ^ 2) ∧
      ∀ n e f : ℕ, N = n + (e * g + f) → e + f + lam < r ^ 2 → c₃ + lam + 2 ≤ n →
        ∃ 𝓑 : Finset (Finset (Fin n)), IsSystem lam 𝓑 ∧ 𝓑.card ≤ N + (c₂ + c₃) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let K := ZMod r
  let F := GaloisField r 2
  let _ : Fintype F := Fintype.ofFinite F
  have hK : Fintype.card K = r := ZMod.card r
  have hF' : Fintype.card F = r ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card r 2 (by norm_num)
  have hF : Fintype.card F = Fintype.card K ^ 2 := by rw [hF', hK]
  obtain ⟨H, hH⟩ := exists_subgroup hdvd
  rw [Nat.card_eq_fintype_card] at hH
  obtain ⟨C⟩ := exists_coords (K := K) (F := F) hF
  obtain ⟨D, -⟩ := exists_twist (K := K) (F := F) hF (by rw [hK]; exact hr3)
  have hlam0 : 0 < lam := by omega
  have hPc : (points H : Finset (Finset (F × F))).card = N := by
    have h1 := card_points (F := F) (H := H)
    rw [hF', hH, ← pow_mul] at h1
    exact Nat.eq_of_mul_eq_mul_right hlam0 (h1.trans hN.symm)
  have hgc : ∀ s : Option F, ((points H).filter fun p => cl p = s).card = g := by
    intro s
    have h1 := card_class (H := H) s
    rw [hF', hH] at h1
    exact Nat.eq_of_mul_eq_mul_right hlam0 (h1.trans hg.symm)
  have huc : ((points H).image (cl (F := F))).card = r ^ 2 + 1 := by rw [card_classes H, hF']
  obtain ⟨I, hI, s₂, Y, Y1, Y2, Y3, Y4, Y5, Y6, Y7, Y8⟩ := typeTwo C D H hF hk hM
    (by rw [hH, hK]; exact hk5)
  rw [hF', hK] at Y8
  obtain ⟨T, hT, tr, t1, t2, t3, t4, t5, t6⟩ := exists_traces (points H) (ray (K := K) (F := F))
    hl hlaml fun R => (card_ray_class R).trans (by rw [hK]; exact hl2)
  let s₁ : Finset (Finset (F × F)) := points H
  let A : Finset (F × F) → Finset (Finset (F × F)) := fun p => blockB H (rep p)
  have Aρ : ∀ p, ∀ x ∈ A p, ∀ y ∈ A p, cl x = cl y → x = y := by
    intro p x hx y hy h
    obtain ⟨x, hx0, rfl⟩ := mem_points.1 (blockB_subset _ hx)
    obtain ⟨y, hy0, rfl⟩ := mem_points.1 (blockB_subset _ hy)
    rw [cl_orb, cl_orb] at h
    exact lemma1_class h hx hy
  have hYA : ∀ i ∈ s₁.disjSum s₂, ∀ x ∈ Sum.elim A Y i, ∀ y ∈ Sum.elim A Y i,
      ray (K := K) x = ray (K := K) y → x = y := by
    rintro (i | i) hi x hx y hy h
    · exact Aρ i x hx y hy (ray_cl h)
    · exact Y3 i (by simpa using hi) x hx y hy h
  obtain ⟨s₃, Z, Z1, Z2, Z3, Z4, Z5⟩ := grouping (X := points H) (c := cl (F := F))
    (ρ := ray (K := K) (F := F)) (fun _ _ h => ray_cl h) (tr := tr) (lam := lam)
    (D := 2 * lam * l) (g := g) (u := r ^ 2 + 1) (y := r ^ 2) (J := J) hJ t1 t2
    (fun t => card_pos.1 (lt_of_lt_of_le (by norm_num) (t3 t))) t4 t5 t6
    (s := s₁.disjSum s₂) (Y := Sum.elim A Y) (by
      rintro (i | i) hi
      · refine (card_le_card inter_subset_left).trans (le_of_eq ?_)
        rw [← hF']; exact card_blockB (rep_spec (by simpa [s₁] using hi)).1
      · refine (card_le_card inter_subset_left).trans ((Y2 i (by simpa using hi)).trans ?_)
        rw [hK, sq]; exact Nat.mul_le_mul_right _ hkr) hYA (fun q => (hgc q).le) huc.le
  rw [card_disjSum, hPc] at Z5
  refine ⟨s₂.card, s₃.card, Y8, Z5, ?_⟩
  intro n e f hn hef hs
  have := assemble (P := points H) (c := cl (F := F)) (ρ := ray (K := K) (F := F))
    (fun _ _ h => ray_cl h) (lam := lam) (g := g) (u := r ^ 2 + 1) (n := n) (e := e) (f := f)
    (a := r ^ 2) (r := r) hlam (fun q _ => hgc q) huc (hPc.trans hn) (by omega)
    (s₁ := s₁) (A := A) (fun i _ => blockB_subset _)
    (fun i hi => by rw [← hF']; exact (card_blockB (rep_spec hi).1).ge)
    (fun i _ => Aρ i)
    (fun i hi j hj hij => by
      rw [← hH]
      refine lemma1_inter (rep_spec hi).1 (rep_spec hj).1 ?_
      rwa [(rep_spec hi).2, (rep_spec hj).2])
    (fun x hx y hy h => by
      obtain ⟨x, hx0, rfl⟩ := mem_points.1 hx
      obtain ⟨y, hy0, rfl⟩ := mem_points.1 hy
      rw [cl_orb, cl_orb] at h
      rw [← hH]; exact lemma1_count hx0 hy0 h)
    (s₂ := s₂) (Y := Y) Y1 Y3 (fun i hi x hx => hK.symm.le.trans (Y4 i hi x hx))
    (by rw [← hH]; exact Y6)
    (fun i hi j _ => Y7 i hi _) (by rw [← hH]; exact Y5)
    (s₃ := s₃) (Z := Z) Z2 (fun i hi j hj => Z3 i hi (Sum.inl j) (by simpa using hj))
    (fun i hi j hj => Z3 i hi (Sum.inr j) (by simpa using hj)) Z4 (by omega) hrl hs
  rwa [hPc] at this

end CameronBiplaneExtremal
