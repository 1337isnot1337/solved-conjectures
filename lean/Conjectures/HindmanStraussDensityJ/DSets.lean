import Conjectures.EssentialCrMatrixPreimages.Positive
import Conjectures.HindmanStraussDensityJ.Density

/-!
# Idempotents with members of positive upper Banach density

A set of positive integer vectors is a D-set if it belongs to an additive idempotent ultrafilter all
of whose members have positive upper Banach density. The preimage of a D-set under an image partition
regular rational matrix is a D-set. The proof handles the layers of the matrix one after the other.
In each step the good inputs for the later layers form a member of an idempotent ultrafilter of the
same kind, because each member contains the finite sums of long sequences.
-/

open Finset Filter
open scoped Classical

namespace HindmanStraussDensityJ

open EssentialCrMatrixPreimages (im ImagePartitionRegular solPNat Regular Essential star_mem
  multiples_mem)
open EssentialCrMatrixPreimages.Scalar (toInt toInt_add)

attribute [local instance] Ultrafilter.add

variable {ι κ : Type} [Fintype κ]

/-- Some invariant mean that is concentrated on vectors with large entries gives the set positive
mass. -/
def Charged (B : Set (κ → ℤ)) : Prop := ∃ M : Mean (κ → ℤ), M.Inv ∧ Far M ∧ 0 < M.mass B

omit [Fintype κ] in
theorem regular_charged : Regular (Charged (κ := κ)) where
  empty := fun ⟨M, _, _, h⟩ => h.ne' M.mass_empty
  split := by
    rintro A B C ⟨M, h1, h2, h3⟩ h
    by_contra! hcon
    have h4 : M.mass B ≤ 0 := not_lt.1 fun h => hcon.1 ⟨M, h1, h2, h⟩
    have h5 : M.mass C ≤ 0 := not_lt.1 fun h => hcon.2 ⟨M, h1, h2, h⟩
    linarith [M.mass_mono h, M.mass_union_le B C]
  shift := by
    rintro x C ⟨M, h1, h2, h3⟩
    refine ⟨M, h1, h2, ?_⟩
    rw [← h1.mass x]
    simpa only [add_comm x] using h3

theorem density_pos_iff_charged {U : Set (κ → ℕ+)} :
    0 < upperBanachDensity U ↔ Charged (toZ '' U) := density_pos_iff

/-- The properties of positive upper Banach density that give idempotent ultrafilters. -/
theorem regular_density : Regular fun U : Set (κ → ℕ+) => 0 < upperBanachDensity U where
  empty := by
    rw [density_pos_iff_charged, Set.image_empty]
    exact regular_charged.empty
  split := by
    intro A B C h1 h2
    simp only [density_pos_iff_charged] at h1 ⊢
    exact regular_charged.split h1 (by rw [← Set.image_union]; exact Set.image_mono h2)
  shift := by
    intro x C h
    rw [density_pos_iff_charged] at h ⊢
    refine regular_charged.shift (toZ x) _ (regular_charged.mono h ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨x + y, hy, funext fun j => by simp [toZ]⟩

/-- The set belongs to an additive idempotent ultrafilter all of whose members have positive upper
Banach density. -/
def IsDSet (B : Set (κ → ℕ+)) : Prop := Essential (fun U => 0 < upperBanachDensity U) B

/-- The set of positive integers belongs to an additive idempotent ultrafilter all of whose members
have positive upper Banach density. -/
def IsDSetNat (C : Set ℕ+) : Prop := Essential (fun U => 0 < upperDensity U) C

/-- The members of an idempotent ultrafilter contain the sums of long sequences. -/
theorem exists_subsums {G : Type*} [AddCommGroup G] {q : Ultrafilter G} (hq : q + q = q) (n : ℕ) :
    ∀ W ∈ q, ∃ z : Fin n → G, z ∈ subsums (Fin n) W := by
  induction n with
  | zero => exact fun W _ => ⟨0, fun I hI => hI.elim fun i _ => i.elim0⟩
  | succ n ih =>
    intro W hW
    obtain ⟨z, hz⟩ := ih _ (star_mem hq hW)
    have h1 : (⋂ I : Finset (Fin n), {y | I.Nonempty → ∑ i ∈ I, z i + y ∈ W}) ∈ q := by
      refine iInter_mem.2 fun I => ?_
      by_cases hI : I.Nonempty
      · exact mem_of_superset (hz I hI).2 fun y hy _ => hy
      · exact mem_of_superset univ_mem fun y _ h => absurd h hI
    obtain ⟨y, hy, hyW⟩ := q.nonempty_of_mem (inter_mem h1 hW)
    refine ⟨Fin.cons y z, fun I hI => ?_⟩
    let I' : Finset (Fin n) := univ.filter fun j => j.succ ∈ I
    have h2 : ∑ i ∈ I, (Fin.cons y z : Fin (n + 1) → G) i =
        (if 0 ∈ I then y else 0) + ∑ i ∈ I', z i := by
      have h3 : ∀ f : Fin (n + 1) → G, ∑ i ∈ I, f i = ∑ i, if i ∈ I then f i else 0 := fun f => by
        rw [sum_ite_mem, univ_inter]
      rw [h3, Fin.sum_univ_succ, sum_filter]
      simp
    rw [h2]
    by_cases hI' : I'.Nonempty
    · split_ifs
      · rw [add_comm]; exact Set.mem_iInter.1 hy I' hI'
      · rw [zero_add]; exact (hz I' hI').1
    · have h0 : 0 ∈ I := by
        obtain ⟨i, hi⟩ := hI
        revert hi
        refine Fin.cases id (fun j hj => ?_) i
        exact absurd ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩ hI'
      rw [ite_eq_left h0, not_nonempty_iff_eq_empty.1 hI', sum_empty, add_zero]
      exact hyW

/-- The good inputs for the rows of rank at least `l` have positive mass. -/
theorem charged_stage [Finite ι] {A : Matrix ι κ ℚ} {ρ : ι → ℕ} {g : ℕ → κ → ℚ}
    (hg : ∀ l j, 0 ≤ g l j)
    (hAg : ∀ l i, (ρ i = l → (A.mulVec (g l)) i = 1) ∧ (l < ρ i → (A.mulVec (g l)) i = 0))
    {m : ℕ} (hm : ∀ i, ρ i < m) {p : Ultrafilter ℕ+} (hp : p + p = p)
    (hp' : ∀ P ∈ p, 0 < upperDensity P) (n : ℕ) : ∀ l, m ≤ l + n → ∀ N : ℕ, 0 < N →
      ∀ P ∈ p, Charged (stage A ρ (ints P) N l) := by
  induction n with
  | zero =>
    intro l hl N hN P _
    obtain ⟨M, h1, h2⟩ := exists_far κ
    have : NeZero N := ⟨hN.ne'⟩
    let φ : (κ → ℤ) →+ (κ → ZMod N) :=
      { toFun := fun X j => X j
        map_zero' := by ext; simp
        map_add' := fun X Y => by ext; simp }
    exact ⟨M, h1, h2, (h1.ker_pos φ).trans_le (M.mass_mono fun X hX =>
      ⟨fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hX j),
        fun i hi => absurd (hm i) (by omega)⟩)⟩
  | succ n ih =>
    intro l hl N hN P₀ hP₀
    obtain ⟨S⟩ := exists_step hg hAg l hN
    have hK : (0 : ℤ) < S.K := by exact_mod_cast S.K_pos
    have hP : P₀ ∩ {s | (S.K : ℤ) ∣ toInt s} ∈ p := inter_mem hP₀ (multiples_mem hp S.K S.K_pos)
    set P := P₀ ∩ {s | (S.K : ℤ) ∣ toInt s}
    -- an invariant mean on the integers for the set `P`
    obtain ⟨M₀, hM1, hM2, hM3⟩ := upperDensity_pos_iff.1 (hp' P hP)
    let ν₀ : Mean (Unit → ℤ) := M₀.map fun x _ => x
    have hν1 : ν₀.Inv := hM1.map (fun _ _ => rfl) fun x => ⟨x (), rfl⟩
    have hν2 : Far ν₀ := fun K => by
      rw [← hM2 K]
      exact congrArg M₀.mass (Set.ext fun x => ⟨fun h => h (), fun h _ => h⟩)
    let ν := ν₀.map fun x s => x s / (S.K : ℤ)
    have hV : M₀.mass (ints P) ≤ ν.mass (S.V Unit (ints P)) := by
      refine le_trans (M₀.mass_mono (B := (fun x (_ : Unit) => x) ⁻¹' subsums Unit (ints P))
        fun x hx I hI => ?_) (mass_floor_ge ν₀ fun x hx s => ?_)
      · rw [show I = {()} from hI.eq_singleton_default, sum_singleton]
        exact hx
      · have h4 := hx {s} (singleton_nonempty s)
        rw [sum_singleton] at h4
        obtain ⟨c, hc, h5⟩ := h4
        rw [← h5]
        exact hc.2
    have := Fintype.ofFinite ι
    obtain ⟨n', η, hη, h2⟩ := exists_recurrence {i // ρ i = l} hM3
    -- an idempotent for the inputs that are good for the later layers
    let 𝓕 : Filter (κ → ℤ) :=
      { sets := {B | ∃ P ∈ p, ∃ N : ℕ, 0 < N ∧ stage A ρ (ints P) N (l + 1) ⊆ B}
        univ_sets := ⟨_, hP, 1, one_pos, Set.subset_univ _⟩
        sets_of_superset := fun ⟨P, hP, N, hN, h1⟩ h2 => ⟨P, hP, N, hN, h1.trans h2⟩
        inter_sets := by
          rintro B D ⟨P, hP, N, hN, h1⟩ ⟨Q, hQ, N', hN', h2⟩
          refine ⟨P ∩ Q, inter_mem hP hQ, N * N', Nat.mul_pos hN hN', fun x hx =>
            ⟨h1 ⟨fun j => ?_, fun i hi => ?_⟩, h2 ⟨fun j => ?_, fun i hi => ?_⟩⟩⟩
          · exact (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (hx.1 j)
          · obtain ⟨y, ⟨c, hc, h3⟩, h4⟩ := hx.2 i hi
            exact ⟨y, ⟨c, hc.1, h3⟩, h4⟩
          · exact (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (hx.1 j)
          · obtain ⟨y, ⟨c, hc, h3⟩, h4⟩ := hx.2 i hi
            exact ⟨y, ⟨c, hc.2, h3⟩, h4⟩ }
    obtain ⟨q, hq, hq𝓕, hqL⟩ := regular_charged.exists_idempotent 𝓕
      (by
        rintro B ⟨P, hP, N, hN, h1⟩
        exact regular_charged.mono (ih (l + 1) (by omega) N hN P hP) h1)
      (by
        rintro B ⟨P, hP, N, hN, h1⟩
        refine ⟨_, star_mem hp hP, N, hN, fun x hx => ?_⟩
        have hx' : ∀ i, ∃ c : ℕ+, l + 1 ≤ ρ i → {y | c + y ∈ P} ∈ p ∧ im A x i = (toInt c : ℚ) := by
          intro i
          by_cases hi : l + 1 ≤ ρ i
          · obtain ⟨_, ⟨c, hc, rfl⟩, h3⟩ := hx.2 i hi
            exact ⟨c, fun _ => ⟨hc.2, h3⟩⟩
          · exact ⟨1, fun h => absurd h hi⟩
        choose c hc using hx'
        refine ⟨⋂ i, {y | l + 1 ≤ ρ i → c i + y ∈ P}, iInter_mem.2 fun i => ?_, N, hN,
          fun y hy => h1 ⟨fun j => dvd_add (hx.1 j) (hy.1 j), fun i hi => ?_⟩⟩
        · by_cases hi : l + 1 ≤ ρ i
          · exact mem_of_superset (hc i hi).1 fun y hy _ => hy
          · exact mem_of_superset univ_mem fun y _ h => absurd h hi
        · obtain ⟨_, ⟨b, hb, rfl⟩, h3⟩ := hy.2 i hi
          refine ⟨_, ⟨c i + b, Set.mem_iInter.1 hb i hi, rfl⟩, ?_⟩
          rw [map_add, Pi.add_apply, (hc i hi).2, h3, toInt_add]
          push_cast
          rfl)
    let Y : Set (κ → ℤ) := {x | (fun _ => x) ∈ S.good Unit (ints P) ν η}
    have hY : Y ∈ q := by
      by_contra hcon
      have h3 := Ultrafilter.compl_mem_iff_notMem.2 hcon
      obtain ⟨x, hx⟩ := exists_subsums hq n' _ (inter_mem h3 (hq𝓕 ⟨P, hP, S.N', S.N'_pos, subset_rfl⟩))
      have h6 : ∀ t j, (S.N' : ℤ) ∣ x t j := fun t j => by
        have := (hx {t} (singleton_nonempty t)).2.1 j
        rwa [sum_singleton] at this
      choose z hz using h6
      obtain ⟨J, hJ, h7⟩ := h2 (Unit → ℤ) ν (hν1.floor hK) (S.V Unit (ints P)) hV (Unit → κ → ℤ)
        (fun t _ => z t) fun i => S.row Unit i
      refine (hx J hJ).1 ⟨fun I hI => ?_, _, ?_, h7⟩
      · rw [show I = {()} from hI.eq_singleton_default, sum_singleton]
        exact (hx J hJ).2
      · funext s j
        simp only [Finset.sum_apply, hz, mul_sum]
    obtain ⟨M, h3, h4, h5⟩ := hqL Y hY
    obtain ⟨M', h6, h7, h8⟩ := S.exists_mean (hν1.floor hK) (hν2.floor hK) hη
      (M := M.map fun x _ => x) (h3.map (fun _ _ => rfl) fun x => ⟨x (), rfl⟩) (fun K => by
        rw [← h4 K]
        exact congrArg M.mass (Set.ext fun x => ⟨fun h => h (), fun h _ => h⟩)) h5
    refine ⟨M'.map fun X => X (), h6.map (fun _ _ => rfl) fun x => ⟨fun _ => x, rfl⟩, fun K => ?_,
      h8.trans_le (M'.mass_mono fun X hX => ?_)⟩
    · rw [← h7 K]
      exact congrArg M'.mass (Set.ext fun x => ⟨fun h _ => h, fun h => h ()⟩)
    · have h9 := hX {()} (singleton_nonempty _)
      rw [sum_singleton] at h9
      refine ⟨h9.1, fun i hi => ?_⟩
      obtain ⟨y, ⟨c, hc, h10⟩, h11⟩ := h9.2 i hi
      exact ⟨y, ⟨c, hc.1, h10⟩, h11⟩

/-- The preimage of a member of an idempotent ultrafilter whose members have positive density has
positive density. -/
theorem density_sol_pos [Finite ι] {A : Matrix ι κ ℚ} (hA : ImagePartitionRegular A)
    {p : Ultrafilter ℕ+} (hp : p + p = p) (hp' : ∀ P ∈ p, 0 < upperDensity P) {P : Set ℕ+}
    (hP : P ∈ p) : 0 < upperBanachDensity (solPNat A P) := by
  have := Fintype.ofFinite ι
  obtain ⟨ρ, g, hg, hAg⟩ := hA.exists_layers
  obtain ⟨M, h1, h2, h3⟩ := charged_stage hg hAg (m := univ.sup ρ + 1)
    (fun i => Nat.lt_succ_of_le (Finset.le_sup (mem_univ i))) hp hp' (univ.sup ρ + 1) 0 (by omega) 1
    one_pos P hP
  exact density_solPNat_pos h1 h2 (h3.trans_le (M.mass_mono fun x hx i => hx.2 i (Nat.zero_le _)))

/-- The preimage of a D-set under an image partition regular matrix is a D-set. -/
theorem isDSet_solPNat [Finite ι] {A : Matrix ι κ ℚ} (hA : ImagePartitionRegular A) {C : Set ℕ+}
    (hC : IsDSetNat C) : IsDSet (solPNat A C) := by
  obtain ⟨p, hp, hCp, hp'⟩ := hC
  rw [EssentialCrMatrixPreimages.solPNat_eq]
  refine EssentialCrMatrixPreimages.essential_sol A regular_density hp (fun P hP => ?_) hCp
  rw [← EssentialCrMatrixPreimages.solPNat_eq]
  exact density_sol_pos hA hp hp' hP

/-- A set of positive integer vectors of positive upper Banach density is a J-set. -/
theorem isJSet_of_density {U : Set (κ → ℕ+)} (h : 0 < upperBanachDensity U) :
    EssentialCrMatrixPreimages.IsJSet U := by
  obtain ⟨M, h1, h2, h3⟩ := density_pos_iff.1 h
  intro k _ x
  obtain ⟨n, η, hη, h4⟩ := exists_recurrence (Fin k) h3
  obtain ⟨J, hJ, h5⟩ := h4 (κ → ℤ) M h1 _ le_rfl (Fin k → κ → ℤ)
    (fun t c => toZ (x t c)) fun c => Pi.evalAddMonoidHom _ c
  rw [← M.mass_inter_of_one (h2 0)] at h5
  obtain ⟨t, h6, h7⟩ := M.nonempty_of_mass_pos (hη.trans_le h5)
  obtain ⟨a, rfl⟩ := exists_toZ h7
  refine ⟨a, J.map Fin.valEmbedding, hJ.map, fun c => ?_⟩
  obtain ⟨u, hu, h8⟩ := h6 c
  convert hu
  apply toZ_injective
  rw [h8]
  have h9 := EssentialCrMatrixPreimages.toInt_shiftSum_pi a (fun t => x t c) (J.map Fin.valEmbedding)
  rw [sum_map] at h9
  refine h9.trans ?_
  simp only [Pi.evalAddMonoidHom_apply, Finset.sum_apply]
  rfl

end HindmanStraussDensityJ
