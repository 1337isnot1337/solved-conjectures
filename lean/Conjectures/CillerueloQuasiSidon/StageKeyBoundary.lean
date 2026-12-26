import Conjectures.CillerueloQuasiSidon.StageTwoLeave
import Mathlib.Tactic

/-!
# Injectivity at a boundary from a decoding of the lower positions

`Stage.crs_inj_key`: two stages `s`, `u` with one secondary label each, the same active plane,
code modulus and lower modulus, the older one with the labels `i < n` of the directions `i`, the
younger one with the labels `j < m` of the directions `n + j`. If the sum of the lower values of a
retained pair determines both labels, the sum of the plane points and a key of each mark such that
a mark is determined by its label, code input, word, index, travel parameter and key, then the sum
of the values is injective on the retained pairs. The offsets are those of `exists_sec_stage`, the
shifts and `τ` those of `exists_boundary_data_two`, and `cross_inj` does the rest.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

set_option maxHeartbeats 2000000 in
/-- **Injectivity on the retained pairs** from a decoding of the lower positions. -/
theorem crs_inj_key {K : Type*} (s u : Stage) (n m : ℕ) (d : ℕ → ℤ × ℤ)
    (sn : s.n = n) (un : u.n = m) (sS : s.S = 1) (uS : u.S = 1) (hPeq : u.P = s.P)
    (hMeq : u.M = s.M) (hUeq : u.U₂ = s.U₂)
    (sρ : s.ρ = stageDelta / (2 * s.M * 2 ^ s.W)) (hρu : u.ρ = s.ρ)
    (sdir : ∀ i, s.dir i = dirZ s.P d i) (udir : ∀ j, u.dir j = dirZ u.P d (n + j))
    (hdet : ∀ i < n + m, ∀ j < n + m, i ≠ j → det2 (dirZ s.P d i) (dirZ s.P d j) ≠ 0)
    (D X1 : ℕ) (hDD : 64 * s.U₂ ≤ D * D) (hBq : 4 ^ (s.h + s.W) ≤ s.U₂ * u.Aq)
    (hX1 : X1 * D ≤ 2 ^ (s.h + s.W)) (hgap : 4 * s.X0 < X1) (huX : u.X0 ≤ X1)
    (hstepa : ∀ i < n, (s.step i).Prime ∧ s.step i ≤ 4 * s.X0)
    (hstepb : ∀ j < m, (u.step j).Prime ∧ X1 < u.step j ∧ u.step j ≤ 4 * X1)
    (hsh : ∀ i < n, ∀ w, s.shift i w ≤ s.X0 ^ 2)
    (hsh' : ∀ j < m, ∀ w, u.shift j w ≤ X1 ^ 2)
    (mm : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ)
    (hordk : ∀ i < mm, ordOf (wordE i) (idxE i) = i)
    (hlev : ∀ k < mm, (s.W + 1) / 2 ≤ levE k ∧ levE k < s.W ∧ IsLevel (levE k) (wordE k))
    (hidx : ∀ k < mm, idxE k < s.X0)
    (hdist : ∀ k < mm, ∀ k' < mm, wordE k = wordE k' → idxE k = idxE k' → k = k')
    (hcomp : ∀ l, (s.W + 1) / 2 ≤ l → l < s.W → ∀ w, IsLevel l w → ∀ x < s.X0,
      ∃ k < mm, wordE k = w ∧ idxE k = x)
    (hτr : ∀ i < n, ∀ j < m, ∀ k < mm, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2)
    (hτsep : ∀ i < n, ∀ j < m, ∀ k < mm, ∀ k' < mm, k ≠ k' →
        (∃ t ∈ ({0} : Finset ℤ), ∃ t' ∈ ({0} : Finset ℤ),
          obs (1 * u.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k)
            (idxE k) t =
          obs (1 * u.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k')
            (idxE k') t') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|)
    (hoffs : ∀ i < n, ∀ j < m, ∀ k < mm, ∀ (z : Fin s.Z),
      Near (((crd (s.dir i) (dirZ s.P d (n + j)) (s.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) /
        s.P - (((z.val : ℕ) : ℝ) + τ i j k) / s.M) s.ρ ∧
      Near (((crd (s.dir i) (dirZ s.P d (n + j)) (s.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) /
        s.P) s.ρ)
    (hoffu : ∀ j < m, ∀ i < n, ∀ w x (z : Fin u.Z),
      Near (((crd (dirZ u.P d i) (u.dir j) (u.off j 0 w x z)).1.val : ℝ) / u.P) u.ρ ∧
      Near (((crd (dirZ u.P d i) (u.dir j) (u.off j 0 w x z)).2.val : ℝ) / u.P -
        ((z.val : ℕ) : ℝ) / u.M) u.ρ)
    (key : s.Mk → K) (keyu : u.Mk → K)
    (dec : ∀ (μ μ' : s.Mk) (ν ν' : u.Mk), Crs s u μ ν → Crs s u μ' ν' →
      s.lower μ + u.lower ν = s.lower μ' + u.lower ν' →
      μ.1.1 = μ'.1.1 ∧ ν.1.1 = ν'.1.1 ∧ key μ = key μ' ∧ keyu ν = keyu ν' ∧
      s.pt μ + castPt hPeq (u.pt ν) = s.pt μ' + castPt hPeq (u.pt ν'))
    (hmk : ∀ a a' (μ μ' : s.Mk), μ ∈ s.marks a → μ' ∈ s.marks a' → μ.1.1 = μ'.1.1 →
      μ.1.2.2.val = μ'.1.2.2.val → μ.2.1 = μ'.2.1 → μ.2.2.1 = μ'.2.2.1 →
      μ.2.2.2.1 = μ'.2.2.2.1 → key μ = key μ' → μ = μ')
    (hmku : ∀ a a' (ν ν' : u.Mk), ν ∈ u.marks a → ν' ∈ u.marks a' → ν.1.1 = ν'.1.1 →
      ν.1.2.2.val = ν'.1.2.2.val → ν.2.1 = ν'.2.1 → ν.2.2.1 = ν'.2.2.1 →
      ν.2.2.2.1 = ν'.2.2.2.1 → keyu ν = keyu ν' → ν = ν')
    {μ μ' : s.Mk} {ν ν' : u.Mk} (hc : Crs s u μ ν) (hc' : Crs s u μ' ν')
    (hsum : s.val μ + u.val ν = s.val μ' + u.val ν') : μ = μ' ∧ ν = ν' := by
  classical
  have : Fact s.P.Prime := ⟨s.hP⟩
  have : Fact u.P.Prime := ⟨u.hP⟩
  have : NeZero s.M := ⟨s.hM.ne'⟩
  have facts : ∀ (μ : s.Mk) (ν : u.Mk), Stage.Crs s u μ ν →
      ∃ α β, (s.W + 1) / 2 ≤ α ∧ α < s.W ∧ μ ∈ s.marks α ∧ β < u.W ∧ ν ∈ u.marks β ∧
        μ.1.1 < n ∧ μ.1.2.1 = 0 ∧ ν.1.1 < m ∧ ν.1.2.1 = 0 := by
    rintro μ ν ⟨⟨α, h1, h2, h3⟩, β, hβ, h4⟩
    have q1 := s.mem_marks.1 h3
    have q2 := u.mem_marks.1 h4
    refine ⟨α, β, h1, h2, h3, hβ, h4, by rw [← sn]; exact q1.1, ?_, by rw [← un]; exact q2.1, ?_⟩
    · have := q1.2.1
      rw [sS] at this
      omega
    · have := q2.2.1
      rw [uS] at this
      omega
  have hord_spec : ∀ α (μ : s.Mk), (s.W + 1) / 2 ≤ α → α < s.W → μ ∈ s.marks α →
      ordOf μ.2.1 μ.2.2.1 < mm ∧ wordE (ordOf μ.2.1 μ.2.2.1) = μ.2.1 ∧
        idxE (ordOf μ.2.1 μ.2.2.1) = μ.2.2.1 ∧ levE (ordOf μ.2.1 μ.2.2.1) = α := by
    intro α μ ha1 ha2 hμ
    rw [s.mem_marks] at hμ
    obtain ⟨i, hi, e1, e2⟩ := hcomp α ha1 ha2 _ hμ.2.2.1 _ hμ.2.2.2.1
    have e : ordOf μ.2.1 μ.2.2.1 = i := by rw [← e1, ← e2]; exact hordk i hi
    rw [e]
    refine ⟨hi, e1, e2, ?_⟩
    have := (hlev _ hi).2.2
    rw [e1] at this
    exact isLevel_unique this hμ.2.2.1
  -- the data of `cross_inj` on the sum type
  have hzs : ∀ z : Fin s.Z, z.val < s.M := fun z => lt_of_lt_of_le z.isLt s.hZM
  have hzu : ∀ z : Fin u.Z, z.val < s.M := fun z => by
    have := lt_of_lt_of_le z.isLt u.hZM
    rwa [hMeq] at this
  have hzval : ∀ z : ℕ, z < s.M → ((z : ℕ) : ZMod s.M).val = z := fun z hz =>
    ZMod.val_natCast_of_lt hz
  have hzinj : ∀ z z' : ℕ, z < s.M → z' < s.M → (z : ZMod s.M) = z' → z = z' := by
    intro z z' h1 h2 h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
  have hδ0 : (0 : ℝ) ≤ stageDelta := Stage.delta_bounds.1
  have hρ0 : 0 ≤ s.ρ := by
    rw [sρ]; exact div_nonneg hδ0 (by positivity)
  have hρW : 4 * (s.M : ℝ) * s.ρ ≤ 2 * stageDelta / 2 ^ s.W := by
    have hM : (0 : ℝ) < s.M := by exact_mod_cast s.hM
    rw [sρ]
    apply le_of_eq
    field_simp
    ring
  set lab : s.Mk ⊕ u.Mk → ℕ := Sum.elim (fun μ => μ.1.1) (fun ν => ν.1.1) with hlab
  set ord : s.Mk ⊕ u.Mk → ℕ := Sum.elim (fun μ => ordOf μ.2.1 μ.2.2.1) (fun _ => 0) with hordd
  set word : s.Mk ⊕ u.Mk → ℕ := Sum.elim (fun _ => 0) (fun ν => ν.2.1) with hword
  set idx : s.Mk ⊕ u.Mk → ℕ := Sum.elim (fun _ => 0) (fun ν => ν.2.2.1) with hidxd
  set rr : s.Mk ⊕ u.Mk → ℕ := fun _ => 0 with hrr
  set trav : s.Mk ⊕ u.Mk → ℕ := Sum.elim (fun μ => μ.2.2.2.1) (fun ν => ν.2.2.2.1) with htrav
  set low : s.Mk ⊕ u.Mk → ℕ := Sum.elim (fun μ => if s.Valid μ then s.lower μ else 0)
    (fun ν => if u.Valid ν then u.lower ν else 0) with hlow
  set zc : s.Mk ⊕ u.Mk → ZMod s.M := Sum.elim (fun μ => ((μ.1.2.2.val : ℕ) : ZMod s.M))
    (fun ν => ((ν.1.2.2.val : ℕ) : ZMod s.M)) with hzc
  set off : s.Mk ⊕ u.Mk → ZMod s.P × ZMod s.P := Sum.elim
    (fun μ => s.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2)
    (fun ν => castPt hPeq (u.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2)) with hoff
  set dir : s.Mk ⊕ u.Mk → ZMod s.P × ZMod s.P := Sum.elim
    (fun μ => dirZ s.P d μ.1.1) (fun ν => dirZ s.P d (n + ν.1.1)) with hdir
  set keyf : s.Mk ⊕ u.Mk → K := Sum.elim key keyu with hkeyf
  set Rel : s.Mk ⊕ u.Mk → s.Mk ⊕ u.Mk → Prop := fun x y =>
    ∃ μ ν, x = Sum.inl μ ∧ y = Sum.inr ν ∧ Stage.Crs s u μ ν with hRel
  have key2 := cross_inj (κ := s.Mk ⊕ u.Mk) (K := K) (P := s.P) (M := s.M) (W := s.W)
    s.ρ (2 * stageDelta) hρ0 (by linarith) (by unfold stageDelta; norm_num) hρW
    s.U₂ s.Aq u.Aq 1 s.X0 s.X0 mm s.step u.step s.shift u.shift (fun _ => {0})
    wordE idxE levE τ le_rfl hidx (fun k hk => (hlev k hk).2.1)
    hdist lab ord word idx rr trav low zc off dir keyf Rel
    ?hord ?hτr ?hQ ?hunit ?hsep ?hXQ ?hS ?hτsep ?hr ?hbelow ?hdet ?htrav ?hoffC ?hlow ?hCL
    ?hoffO ?hoffN ?hCR
    (μ := Sum.inl μ) (ν := Sum.inr ν) (μ' := Sum.inl μ') (ν' := Sum.inr ν')
    ⟨μ, ν, rfl, rfl, hc⟩ ⟨μ', ν', rfl, rfl, hc'⟩ ?hsum
  · exact ⟨Sum.inl_injective key2.1, Sum.inr_injective key2.2⟩
  case hord =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, h1, h2, h3, -⟩ := facts μ ν h
    exact (hord_spec α μ h1 h2 h3).1
  case hτr =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, h1, h2, h3, -, -, hi, -, hj, -⟩ := facts μ ν h
    exact hτr _ hi _ hj _ (hord_spec α μ h1 h2 h3).1
  case hQ =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, -, -, -, -, -, -, -, hj, -⟩ := facts μ ν h
    show 0 < 1 * u.step ν.1.1
    rw [one_mul]
    exact (hstepb _ hj).1.pos
  case hunit =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, -, -, -, -, -, hi, -, hj, -⟩ := facts μ ν h
    show IsUnit ((s.step μ.1.1 : ℕ) : ZMod (1 * u.step ν.1.1))
    rw [one_mul, ZMod.isUnit_iff_coprime]
    have q1 := hstepa _ hi
    have q2 := hstepb _ hj
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q2.1).2 fun hdvd => ?_)
    have := Nat.le_of_dvd q1.1.pos hdvd
    omega
  case hsep =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩ e he hne
    rw [diffSet_singleton_zero, diffSet_singleton_zero, Finset.mem_singleton] at he
    subst he
    exact absurd Int.cast_zero hne
  case hXQ =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, -, -, -, -, -, -, -, hj, -⟩ := facts μ ν h
    show s.X0 ≤ 1 * u.step ν.1.1
    have := hstepb _ hj
    omega
  case hS =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩ t ht
    obtain ⟨α, β, -, -, -, -, -, -, -, hj, -⟩ := facts μ ν h
    rw [Finset.mem_singleton] at ht
    subst ht
    have := (hstepb _ hj).1.pos
    show 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < ((1 * u.step ν.1.1 : ℕ) : ℤ)
    exact ⟨le_rfl, by rw [one_mul]; exact_mod_cast this⟩
  case hτsep =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩ i hi' j hj' hne hobs
    obtain ⟨α, β, -, -, -, -, -, hi, -, hj, -⟩ := facts μ ν h
    change ∃ t ∈ ({0} : Finset ℤ), ∃ t' ∈ ({0} : Finset ℤ), obs (1 * u.step ν.1.1)
      (s.step μ.1.1) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift μ.1.1) (wordE i) (idxE i) t =
      obs (1 * u.step ν.1.1) (s.step μ.1.1) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift μ.1.1)
        (wordE j) (idxE j) t' at hobs
    exact hτsep _ hi _ hj i hi' j hj' hne hobs
  case hr =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    show ((0 : ℕ) : ℤ) ∈ ({0} : Finset ℤ)
    simp
  case hbelow =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, h1, h2, h3, hb, h4', hi, -, hj, -⟩ := facts μ ν h
    obtain ⟨-, k2, k3, -⟩ := hord_spec α μ h1 h2 h3
    have q := s.mem_marks.1 h3
    have q' := u.mem_marks.1 h4'
    have hy : ν.2.2.1 < X1 := lt_of_lt_of_le q'.2.2.2.1 huX
    show s.Aq * wordE (ordOf μ.2.1 μ.2.2.1) + s.step μ.1.1 * idxE (ordOf μ.2.1 μ.2.2.1) +
      s.shift μ.1.1 (wordE (ordOf μ.2.1 μ.2.2.1)) + 0 +
      1 * (u.step ν.1.1 * ν.2.2.1 + u.shift ν.1.1 ν.2.1) < 1 * u.Aq
    rw [k2, k3]
    exact below_arith s.U₂ s.Aq u.Aq D s.h s.W s.X0 X1 α _ _ _ _ _ _ _ hDD
      s.hAq_le hBq hX1 (by omega) h2 q.2.2.1.2 (hstepa _ hi).2 q.2.2.2.1
      (by rw [← sq]; exact hsh _ hi _) (hstepb _ hj).2.2 hy (by rw [← sq]; exact hsh' _ hj _)
  case hdet =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, -, -, -, -, -, hi, -, hj, -⟩ := facts μ ν h
    exact hdet _ (by omega) _ (by omega) (by omega)
  case htrav =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, h1, h2, h3, hb, h4', -⟩ := facts μ ν h
    obtain ⟨-, -, -, k4⟩ := hord_spec α μ h1 h2 h3
    show (μ.2.2.2.1 : ℝ) * s.M * 2 ^ levE (ordOf μ.2.1 μ.2.2.1) ≤ 2 * stageDelta * s.P ∧
      (ν.2.2.2.1 : ℝ) * s.M ≤ 2 * stageDelta * s.P
    have hP0 : (0 : ℝ) ≤ s.P := Nat.cast_nonneg _
    constructor
    · rw [k4]
      have := s.trav_bound h2 (s.mem_marks.1 h3).2.2.2.2.1
      nlinarith
    · have := u.trav_bound hb (u.mem_marks.1 h4').2.2.2.2.1
      rw [hMeq, hPeq] at this
      have h1 : (ν.2.2.2.1 : ℝ) * s.M ≤ (ν.2.2.2.1 : ℝ) * s.M * 2 ^ β :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      nlinarith
  case hoffC =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, h1, h2, h3, hb, h4', hi, hσ, hj, hσ'⟩ := facts μ ν h
    obtain ⟨k1, k2, k3, -⟩ := hord_spec α μ h1 h2 h3
    have A : Near (((crd (dirZ s.P d μ.1.1) (dirZ s.P d (n + ν.1.1))
          (s.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2)).1.val : ℝ) / s.P -
        (((μ.1.2.2.val : ℕ) : ℝ) + τ μ.1.1 ν.1.1 (ordOf μ.2.1 μ.2.2.1)) / s.M) s.ρ ∧
        Near (((crd (dirZ s.P d μ.1.1) (dirZ s.P d (n + ν.1.1))
          (s.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2)).2.val : ℝ) / s.P) s.ρ := by
      have := hoffs _ hi _ hj _ k1 μ.1.2.2
      rw [k2, k3, sdir, ← hσ] at this
      exact this
    have B : Near (((crd (dirZ u.P d μ.1.1) (dirZ u.P d (n + ν.1.1))
          (u.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2)).1.val : ℝ) / u.P) s.ρ ∧
        Near (((crd (dirZ u.P d μ.1.1) (dirZ u.P d (n + ν.1.1))
          (u.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2)).2.val : ℝ) / u.P -
          ((ν.1.2.2.val : ℕ) : ℝ) / s.M) s.ρ := by
      have := hoffu ν.1.1 hj μ.1.1 hi ν.2.1 ν.2.2.1 ν.1.2.2
      rw [udir, ← hσ', hρu, hMeq] at this
      exact this
    have cast : ∀ {q : ℕ} [Fact q.Prime] (e : q = s.P) (x : ZMod q × ZMod q) (l l' : ℕ),
        ((crd (dirZ s.P d l) (dirZ s.P d l') (castPt e x)).1.val : ℝ) =
          ((crd (dirZ q d l) (dirZ q d l') x).1.val : ℝ) ∧
        ((crd (dirZ s.P d l) (dirZ s.P d l') (castPt e x)).2.val : ℝ) =
          ((crd (dirZ q d l) (dirZ q d l') x).2.val : ℝ) := by
      intro q _ e x l l'
      subst e
      exact ⟨rfl, rfl⟩
    have C := cast hPeq (u.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2) μ.1.1 (n + ν.1.1)
    show Near (((crd (dirZ s.P d μ.1.1) (dirZ s.P d (n + ν.1.1))
          (s.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2)).1.val : ℝ) / s.P -
        ((((μ.1.2.2.val : ℕ) : ZMod s.M).val : ℝ) +
          τ μ.1.1 ν.1.1 (ordOf μ.2.1 μ.2.2.1)) / s.M) s.ρ ∧
      Near (((crd (dirZ s.P d μ.1.1) (dirZ s.P d (n + ν.1.1))
          (s.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2)).2.val : ℝ) / s.P) s.ρ ∧
      Near (((crd (dirZ s.P d μ.1.1) (dirZ s.P d (n + ν.1.1))
          (castPt hPeq (u.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2))).1.val : ℝ) / s.P) s.ρ ∧
      Near (((crd (dirZ s.P d μ.1.1) (dirZ s.P d (n + ν.1.1))
          (castPt hPeq (u.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2))).2.val : ℝ) / s.P -
        ((((ν.1.2.2.val : ℕ) : ZMod s.M).val : ℝ)) / s.M) s.ρ
    rw [hzval _ (hzs _), hzval _ (hzu _), C.1, C.2]
    rw [show (s.P : ℝ) = (u.P : ℝ) by rw [hPeq]] at A ⊢
    exact ⟨A.1, A.2, B.1, B.2⟩
  case hlow =>
    have hU0 : 0 < s.U₂ := by
      refine Nat.pos_of_ne_zero fun e => ?_
      have := s.hAq_ge
      rw [e, zero_mul] at this
      exact absurd this (not_le.2 (by positivity))
    rintro (μ | ν)
    · show 2 * (if s.Valid μ then s.lower μ else 0) < s.U₂
      split_ifs with hv
      · exact s.two_mul_lower_lt hv
      · omega
    · show 2 * (if u.Valid ν then u.lower ν else 0) < s.U₂
      split_ifs with hv
      · have := u.two_mul_lower_lt hv
        rwa [hUeq] at this
      · omega
  case hCL =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ hl
    have v1 := Stage.crs_valid h
    have v2 := Stage.crs_valid h'
    change (if s.Valid μ then s.lower μ else 0) + (if u.Valid ν then u.lower ν else 0) =
      (if s.Valid μ' then s.lower μ' else 0) + (if u.Valid ν' then u.lower ν' else 0) at hl
    rw [ite_eq_left v1.1, ite_eq_left v1.2, ite_eq_left v2.1, ite_eq_left v2.2] at hl
    obtain ⟨c1, c2, c3, c4, c5⟩ := dec μ μ' ν ν' h h' hl
    refine ⟨c1, c2, ?_, ?_, ?_, ?_, ?_⟩
    · show dirZ s.P d μ.1.1 = dirZ s.P d μ'.1.1
      rw [c1]
    · show dirZ s.P d (n + ν.1.1) = dirZ s.P d (n + ν'.1.1)
      rw [c2]
    · exact c3
    · exact c4
    · show s.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2 +
          smul2 (μ.2.2.2.1 : ZMod s.P) (dirZ s.P d μ.1.1) +
        (castPt hPeq (u.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2) +
          smul2 (ν.2.2.2.1 : ZMod s.P) (dirZ s.P d (n + ν.1.1))) =
        s.off μ'.1.1 μ'.1.2.1 μ'.2.1 μ'.2.2.1 μ'.1.2.2 +
          smul2 (μ'.2.2.2.1 : ZMod s.P) (dirZ s.P d μ'.1.1) +
        (castPt hPeq (u.off ν'.1.1 ν'.1.2.1 ν'.2.1 ν'.2.2.1 ν'.1.2.2) +
          smul2 (ν'.2.2.2.1 : ZMod s.P) (dirZ s.P d (n + ν'.1.1)))
      unfold Stage.pt at c5
      rw [sdir, sdir, udir, udir, castPt_add_smul_dirZ hPeq,
        castPt_add_smul_dirZ hPeq] at c5
      exact c5
  case hoffO =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 e3 -
    obtain ⟨α, β, h1, h2, h3, -, -, -, hσ, -⟩ := facts μ ν h
    obtain ⟨α', β', h1', h2', h3', -, -, -, hσ', -⟩ := facts μ' ν' h'
    obtain ⟨-, k2, k3, -⟩ := hord_spec α μ h1 h2 h3
    obtain ⟨-, k2', k3', -⟩ := hord_spec α' μ' h1' h2' h3'
    have e1' : μ.1.1 = μ'.1.1 := e1
    have e2' : ordOf μ.2.1 μ.2.2.1 = ordOf μ'.2.1 μ'.2.2.1 := e2
    have e3' : ((μ.1.2.2.val : ℕ) : ZMod s.M) = ((μ'.1.2.2.val : ℕ) : ZMod s.M) := e3
    have hw : μ.2.1 = μ'.2.1 := by rw [← k2, ← k2', e2']
    have hx : μ.2.2.1 = μ'.2.2.1 := by rw [← k3, ← k3', e2']
    have hz : μ.1.2.2 = μ'.1.2.2 := Fin.ext (hzinj _ _ (hzs _) (hzs _) e3')
    show s.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2 = s.off μ'.1.1 μ'.1.2.1 μ'.2.1 μ'.2.2.1 μ'.1.2.2
    rw [e1', hσ, hσ', hw, hx, hz]
  case hoffN =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 e3 - e5 -
    obtain ⟨α, β, -, -, -, -, -, -, -, -, hσ⟩ := facts μ ν h
    obtain ⟨α', β', -, -, -, -, -, -, -, -, hσ'⟩ := facts μ' ν' h'
    have e1' : ν.1.1 = ν'.1.1 := e1
    have e2' : ν.2.1 = ν'.2.1 := e2
    have e3' : ν.2.2.1 = ν'.2.2.1 := e3
    have e5' : ((ν.1.2.2.val : ℕ) : ZMod s.M) = ((ν'.1.2.2.val : ℕ) : ZMod s.M) := e5
    have hz : ν.1.2.2 = ν'.1.2.2 := Fin.ext (hzinj _ _ (hzu _) (hzu _) e5')
    show castPt hPeq (u.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2) =
      castPt hPeq (u.off ν'.1.1 ν'.1.2.1 ν'.2.1 ν'.2.2.1 ν'.1.2.2)
    rw [e1', hσ, hσ', e2', e3', hz]
  case hCR =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ - e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
    obtain ⟨α, β, h1, h2, h3, hb, h4', -, hσs, -, hσ⟩ := facts μ ν h
    obtain ⟨α', β', h1', h2', h3', hb', h4'', -, hσs', -, hσ'⟩ := facts μ' ν' h'
    obtain ⟨-, k2, k3, -⟩ := hord_spec α μ h1 h2 h3
    obtain ⟨-, k2', k3', -⟩ := hord_spec α' μ' h1' h2' h3'
    have e1' : μ.1.1 = μ'.1.1 := e1
    have e2' : ordOf μ.2.1 μ.2.2.1 = ordOf μ'.2.1 μ'.2.2.1 := e2
    have e3' : ((μ.1.2.2.val : ℕ) : ZMod s.M) = ((μ'.1.2.2.val : ℕ) : ZMod s.M) := e3
    have hw : μ.2.1 = μ'.2.1 := by rw [← k2, ← k2', e2']
    have hx : μ.2.2.1 = μ'.2.2.1 := by rw [← k3, ← k3', e2']
    have hz : μ.1.2.2.val = μ'.1.2.2.val := hzinj _ _ (hzs _) (hzs _) e3'
    have hz2 : ν.1.2.2.val = ν'.1.2.2.val :=
      hzinj _ _ (hzu _) (hzu _) (show ((ν.1.2.2.val : ℕ) : ZMod s.M) = _ from e10)
    refine ⟨congrArg Sum.inl ?_, congrArg Sum.inr ?_⟩
    · exact hmk _ _ μ μ' h3 h3' e1' hz hw hx e5 e4
    · exact hmku _ _ ν ν' h4' h4'' e6 hz2 e7 e8 e12 e11
  case hsum =>
    obtain ⟨α, β, h1, h2, h3, hbb', h4', -⟩ := facts μ ν hc
    obtain ⟨α', β', h1', h2', h3', hbb'', h4'', -⟩ := facts μ' ν' hc'
    have old : ∀ (μ : s.Mk) α, (s.W + 1) / 2 ≤ α → α < s.W → μ ∈ s.marks α →
        oldVal s.U₂ s.Aq s.step s.shift μ.1.1 (wordE (ordOf μ.2.1 μ.2.2.1))
          (idxE (ordOf μ.2.1 μ.2.2.1)) (if s.Valid μ then s.lower μ else 0) = s.val μ := by
      intro μ α h1 h2 h3
      obtain ⟨-, k2, k3, -⟩ := hord_spec α μ h1 h2 h3
      rw [ite_eq_left ⟨α, h2, h3⟩, k2, k3]
      simp only [oldVal, Stage.val, markVal]
    have new : ∀ ν : u.Mk, u.Valid ν →
        newVal s.U₂ 1 u.Aq u.step u.shift ν.1.1 ν.2.1 ν.2.2.1 0
          (if u.Valid ν then u.lower ν else 0) = u.val ν := by
      intro ν hν
      rw [ite_eq_left hν]
      unfold newVal
      rw [← hUeq]
      simp [Stage.val, markVal]
    show oldVal s.U₂ s.Aq s.step s.shift μ.1.1 (wordE (ordOf μ.2.1 μ.2.2.1))
        (idxE (ordOf μ.2.1 μ.2.2.1)) (if s.Valid μ then s.lower μ else 0) +
      newVal s.U₂ 1 u.Aq u.step u.shift ν.1.1 ν.2.1 ν.2.2.1 0
        (if u.Valid ν then u.lower ν else 0) =
      oldVal s.U₂ s.Aq s.step s.shift μ'.1.1 (wordE (ordOf μ'.2.1 μ'.2.2.1))
        (idxE (ordOf μ'.2.1 μ'.2.2.1)) (if s.Valid μ' then s.lower μ' else 0) +
      newVal s.U₂ 1 u.Aq u.step u.shift ν'.1.1 ν'.2.1 ν'.2.2.1 0
        (if u.Valid ν' then u.lower ν' else 0)
    rw [old μ α h1 h2 h3, old μ' α' h1' h2' h3', new ν ⟨β, hbb', h4'⟩, new ν' ⟨β', hbb'', h4''⟩]
    exact hsum


end Stage

end CillerueloQuasiSidon
