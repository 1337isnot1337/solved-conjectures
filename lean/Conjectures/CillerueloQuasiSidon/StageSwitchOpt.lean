import Conjectures.CillerueloQuasiSidon.StageSwitch
import Mathlib.Tactic

open Finset

namespace CillerueloQuasiSidon

/-- The older stage of a change of plane: active at position `1`, with a line of the younger plane
`𝔽_{P'}^2` at position `3`, the point chosen by `sB`. -/
structure SwitchOldOpt (p P' : ℕ) [Fact P'.Prime] (d d' : ℕ → ℤ × ℤ) (c : ℕ) (rad : ℕ → ℕ) (s : Stage)
    (sB : s.Mk → ℕ) (dO : s.Mk → ℕ) : Prop where
  hS : s.S = 1
  hdir : ∀ i, s.dir i = dirZ s.P d (c + i)
  hρ : s.ρ = stageDelta / (2 * s.M * 2 ^ s.W)
  hsB : ∀ μ, s.Valid μ → sB μ < P'
  hdO : ∀ μ, 2 * dO μ < rad 2
  hlower : ∀ μ : s.Mk, s.Valid μ → s.lower μ =
    lowerOf rad 5 p s.P (((c + μ.1.1 : ℕ)) : ZMod p) (s.pt μ)
      (fun k => if k = 3 then
        ptPack P' (smul2 (sB μ : ZMod P') (dirZ P' d' (c + μ.1.1))) else if k = 2 then dO μ else 0)
  hmk : ∀ (a a' : ℕ) (μ μ' : s.Mk), a < s.W → a' < s.W → μ ∈ s.marks a → μ' ∈ s.marks a' →
    μ.1.1 = μ'.1.1 → μ.1.2.2.val = μ'.1.2.2.val → μ.2.1 = μ'.2.1 → μ.2.2.1 = μ'.2.2.1 →
    μ.2.2.2.1 = μ'.2.2.2.1 → sB μ = sB μ' → dO μ = dO μ' → μ = μ'

/-- The younger stage of a change of plane: active at position `3`, with a line of the older plane
`𝔽_P^2` at position `1`, the point chosen by `sA`. -/
structure SwitchNewOpt (p P : ℕ) [Fact P.Prime] (d d' : ℕ → ℤ × ℤ) (c : ℕ) (rad : ℕ → ℕ) (t : Stage)
    (sA : t.Mk → ℕ) (dN : t.Mk → ℕ) : Prop where
  hS : t.S = 1
  hdir : ∀ i, t.dir i = dirZ t.P d' (c + i)
  hρ : t.ρ = stageDelta / (2 * t.M * 2 ^ t.W)
  hsA : ∀ ν, t.Valid ν → sA ν < P
  hdN : ∀ ν, 2 * dN ν < rad 2
  hlower : ∀ ν : t.Mk, t.Valid ν → t.lower ν =
    lowerOf rad 5 p P (((c + ν.1.1 : ℕ)) : ZMod p)
      (smul2 (sA ν : ZMod P) (dirZ P d (c + ν.1.1)))
      (fun k => if k = 3 then ptPack t.P (t.pt ν) else if k = 2 then dN ν else 0)
  hmk : ∀ (a a' : ℕ) (ν ν' : t.Mk), a < t.W → a' < t.W → ν ∈ t.marks a → ν' ∈ t.marks a' →
    ν.1.1 = ν'.1.1 → ν.1.2.2.val = ν'.1.2.2.val → ν.2.1 = ν'.2.1 → ν.2.2.1 = ν'.2.2.1 →
    ν.2.2.2.1 = ν'.2.2.2.1 → sA ν = sA ν' → dN ν = dN ν' → ν = ν'

namespace Stage

/-- **Injectivity on the retained pairs of a change of the active plane.** `m, wordE, idxE, levE,
τ` are the boundary data of `exists_shifts_tau` with the inserted digit `0`; `hoffs` is the first
coordinate of the offsets of the older stage in its plane towards the younger class, `hofft` the
second coordinate of the offsets of the younger stage in its plane towards the older class. -/
theorem crs_inj_switch_opt (s t : Stage) (p c c' : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (d d' : ℕ → ℤ × ℤ) (rad : ℕ → ℕ) (sB : s.Mk → ℕ) (sA : t.Mk → ℕ) (dO : s.Mk → ℕ) (dN : t.Mk → ℕ)
    (hs : SwitchOldOpt p t.P d d' c rad s sB dO) (ht : SwitchNewOpt p s.P d d' c' rad t sA dN)
    (hdecD : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Crs s t μ ν → Crs s t μ' ν' → μ.1.1 = μ'.1.1 →
      ν.1.1 = ν'.1.1 → dO μ + dN ν = dO μ' + dN ν' → dO μ = dO μ' ∧ dN ν = dN ν')
    (hrad0 : rad 0 = 4 * p ^ 2) (hrad1 : rad 1 = 4 * s.P ^ 2)
    (hrad3 : rad 3 = 4 * t.P ^ 2) (hrad4 : 0 < rad 4) (hU : s.U₂ = ∏ j ∈ range 5, rad j) (hUt : t.U₂ = s.U₂)
    (hn : t.n = s.n) (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p)
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ s.P d i) (dirZ s.P d j) ≠ 0)
    (hdet' : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ t.P d' i) (dirZ t.P d' j) ≠ 0)
    (hQ : ∀ j < s.n, 0 < t.step j)
    (hunit : ∀ i < s.n, ∀ j < s.n, IsUnit ((s.step i : ℕ) : ZMod (t.step j)))
    (hXQ : ∀ j < s.n, s.X0 ≤ t.step j)
    (hbelow : ∀ (μ : s.Mk) (ν : t.Mk) (a b : ℕ), a < s.W → μ ∈ s.marks a → b < t.W →
      ν ∈ t.marks b →
      s.Aq * μ.2.1 + s.step μ.1.1 * μ.2.2.1 + s.shift μ.1.1 μ.2.1 +
        (t.step ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1) < t.Aq)
    (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hlev : ∀ k < m, (s.W + 1) / 2 ≤ levE k ∧ levE k < s.W ∧ IsLevel (levE k) (wordE k))
    (hidx : ∀ k < m, idxE k < s.X0)
    (hdist : ∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k')
    (hcomp : ∀ l, (s.W + 1) / 2 ≤ l → l < s.W → ∀ w, IsLevel l w → ∀ x < s.X0,
      ∃ k < m, wordE k = w ∧ idxE k = x)
    (hτr : ∀ i < s.n, ∀ j < s.n, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2)
    (hτsep : ∀ i < s.n, ∀ j < s.n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (t.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k)
            (idxE k) u =
          obs (t.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k')
            (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|)
    (hoffs : ∀ i < s.n, ∀ j < s.n, ∀ k < m, ∀ (z : Fin s.Z),
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) /
        s.P - (((z.val : ℕ) : ℝ) + τ i j k) / s.M) s.ρ)
    (hofft : ∀ j < t.n, ∀ i < s.n, ∀ w x (z : Fin t.Z),
      Near (((crd (dirZ t.P d' (c + i)) (t.dir j) (t.off j 0 w x z)).2.val : ℝ) / t.P -
        ((z.val : ℕ) : ℝ) / t.M) t.ρ)
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Crs s t μ ν) (hc' : Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  classical
  have : NeZero s.M := ⟨s.hM.ne'⟩
  have : NeZero t.M := ⟨t.hM.ne'⟩
  have : NeZero s.P := ⟨s.hP.ne_zero⟩
  have : NeZero t.P := ⟨t.hP.ne_zero⟩
  -- the enumeration of the old inputs
  set ordOf : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordOf
  have hord_spec : ∀ a (μ : s.Mk), (s.W + 1) / 2 ≤ a → a < s.W → μ ∈ s.marks a →
      ordOf μ.2.1 μ.2.2.1 < m ∧ wordE (ordOf μ.2.1 μ.2.2.1) = μ.2.1 ∧
        idxE (ordOf μ.2.1 μ.2.2.1) = μ.2.2.1 ∧ levE (ordOf μ.2.1 μ.2.2.1) = a := by
    intro a μ ha1 ha2 hμ
    rw [s.mem_marks] at hμ
    obtain ⟨k, hk, e1, e2⟩ := hcomp a ha1 ha2 _ hμ.2.2.1 _ hμ.2.2.2.1
    have hex : ∃ k, k < m ∧ wordE k = μ.2.1 ∧ idxE k = μ.2.2.1 := ⟨k, hk, e1, e2⟩
    have e : ordOf μ.2.1 μ.2.2.1 = hex.choose := by simp only [hordOf, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    refine ⟨q1, q2, q3, ?_⟩
    have := (hlev _ q1).2.2
    rw [q2] at this
    exact isLevel_unique this hμ.2.2.1
  -- the data of `cross_inj_switch_layout` on the sum type
  set lab : s.Mk ⊕ t.Mk → ℕ := Sum.elim (fun μ => c + μ.1.1) (fun ν => c' + ν.1.1) with hlab
  set ord : s.Mk ⊕ t.Mk → ℕ := Sum.elim (fun μ => ordOf μ.2.1 μ.2.2.1) (fun _ => 0) with hord
  set word : s.Mk ⊕ t.Mk → ℕ := Sum.elim (fun _ => 0) (fun ν => ν.2.1) with hword
  set idx : s.Mk ⊕ t.Mk → ℕ := Sum.elim (fun _ => 0) (fun ν => ν.2.2.1) with hidxd
  set trav : s.Mk ⊕ t.Mk → ℕ := Sum.elim (fun μ => μ.2.2.2.1) (fun ν => ν.2.2.2.1) with htrav
  set zc : s.Mk ⊕ t.Mk → ZMod s.M :=
    Sum.elim (fun μ => ((μ.1.2.2.val : ℕ) : ZMod s.M)) (fun _ => 0) with hzc
  set zc' : s.Mk ⊕ t.Mk → ZMod t.M :=
    Sum.elim (fun _ => 0) (fun ν => ((ν.1.2.2.val : ℕ) : ZMod t.M)) with hzc'
  set off : s.Mk ⊕ t.Mk → ZMod s.P × ZMod s.P := Sum.elim
    (fun μ => s.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2) (fun _ => 0) with hoff
  set off' : s.Mk ⊕ t.Mk → ZMod t.P × ZMod t.P := Sum.elim (fun _ => 0)
    (fun ν => t.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2) with hoff'
  set SA : s.Mk ⊕ t.Mk → ZMod s.P :=
    Sum.elim (fun _ => 0) (fun ν => (sA ν : ZMod s.P)) with hSA
  set SB : s.Mk ⊕ t.Mk → ZMod t.P :=
    Sum.elim (fun μ => (sB μ : ZMod t.P)) (fun _ => 0) with hSB
  set R : s.Mk ⊕ t.Mk → s.Mk ⊕ t.Mk → Prop := fun x y =>
    ∃ μ ν, x = Sum.inl μ ∧ y = Sum.inr ν ∧ Crs s t μ ν with hR
  have facts : ∀ (μ : s.Mk) (ν : t.Mk), Crs s t μ ν →
      ∃ a b, (s.W + 1) / 2 ≤ a ∧ a < s.W ∧ μ ∈ s.marks a ∧ b < t.W ∧ ν ∈ t.marks b ∧
        μ.1.1 < s.n ∧ ν.1.1 < s.n ∧ μ.1.2.1 = 0 ∧ ν.1.2.1 = 0 := by
    rintro μ ν ⟨⟨a, h1, h2, h3⟩, b, hb, h4⟩
    have q1 := (s.mem_marks.1 h3)
    have q2 := (t.mem_marks.1 h4)
    refine ⟨a, b, h1, h2, h3, hb, h4, q1.1, hn ▸ q2.1, ?_, ?_⟩
    · have := q1.2.1; rw [hs.hS] at this; omega
    · have := q2.2.1; rw [ht.hS] at this; omega
  have hzval : ∀ z : Fin s.Z, z.val < s.M := fun z => lt_of_lt_of_le z.isLt s.hZM
  have hzval' : ∀ z : Fin t.Z, z.val < t.M := fun z => lt_of_lt_of_le z.isLt t.hZM
  have hcast : ∀ {q a b : ℕ}, a < q → b < q → (a : ZMod q) = (b : ZMod q) → a = b := by
    intro q a b ha hb h
    have := (ZMod.natCast_eq_natCast_iff' a b q).1 h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hδ0 : (0 : ℝ) ≤ stageDelta := Stage.delta_bounds.1
  have hρ0 : 0 ≤ s.ρ := by
    rw [hs.hρ]; exact div_nonneg hδ0 (by positivity)
  have hρW : 4 * (s.M : ℝ) * s.ρ ≤ 2 * stageDelta / 2 ^ s.W := by
    have hM : (0 : ℝ) < s.M := by exact_mod_cast s.hM
    rw [hs.hρ]
    apply le_of_eq
    field_simp
    ring
  have hρ' : 2 * (t.M : ℝ) * t.ρ ≤ 2 * stageDelta := by
    refine le_trans (Stage.two_M_rho t) ?_
    linarith
  have key := cross_inj_switch_layout (κ := s.Mk ⊕ t.Mk) (P := s.P) (M := s.M) (P' := t.P)
    (M' := t.M) (W := s.W) (p := p) s.ρ (2 * stageDelta) hρ0 (by linarith)
    (by unfold stageDelta; norm_num) hρW t.ρ hρ' s.U₂ s.Aq t.Aq 1 s.X0 s.X0 m 5
    (fun g => s.step (g - c)) (fun g => t.step (g - c')) (fun g w => s.shift (g - c) w)
    (fun g w => t.shift (g - c') w) (fun _ => {0}) wordE idxE levE
    (fun g g' k => τ (g - c) (g' - c') k) le_rfl hidx (fun k hk => (hlev k hk).2.1) hdist lab ord
    word idx (fun _ => 0) trav zc off zc' off' SA SB (Sum.elim (fun μ k => if k = 2 then dO μ else 0) (fun ν k => if k = 2 then dN ν else 0)) R
  have key2 := key ?hord ?hτr ?hQ ?hunit ?hsep ?hXQ ?hS ?hτsep ?hr ?hbelow d d' rad hrad0 hrad1
    hrad3 (by norm_num) ?hoth ?hdec hU h2ne (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)) hdisj ?hlt ?hcl
    ?hdet ?hdet' ?htrav ?hoffC ?hoffO ?hoffN ?hmkO ?hmkN
    (μ := Sum.inl μ) (ν := Sum.inr ν) (μ' := Sum.inl μ') (ν' := Sum.inr ν')
    ⟨μ, ν, rfl, rfl, hc⟩ ⟨μ', ν', rfl, rfl, hc'⟩ ?hsum
  · exact ⟨Sum.inl_injective key2.1, Sum.inr_injective key2.2⟩
  case hord =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, h1, h2, h3, -⟩ := facts μ ν h
    exact (hord_spec a μ h1 h2 h3).1
  case hτr =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, h1, h2, h3, -, -, hi, hj, -⟩ := facts μ ν h
    simp only [hlab, hord, Sum.elim_inl, Sum.elim_inr, Nat.add_sub_cancel_left]
    exact hτr _ hi _ hj _ (hord_spec a μ h1 h2 h3).1
  case hQ =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, -, -, -, -, -, -, hj, -⟩ := facts μ ν h
    simp only [hlab, Sum.elim_inr, Nat.add_sub_cancel_left, one_mul]
    exact hQ _ hj
  case hunit =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, -, -, -, -, -, hi, hj, -⟩ := facts μ ν h
    have e1 : lab (Sum.inl μ) - c = μ.1.1 := Nat.add_sub_cancel_left _ _
    have e2 : lab (Sum.inr ν) - c' = ν.1.1 := Nat.add_sub_cancel_left _ _
    rw [e1, e2, one_mul]
    exact hunit _ hi _ hj
  case hsep =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩ x hx hne
    rw [diffSet_singleton_zero, diffSet_singleton_zero, Finset.mem_singleton] at hx
    subst hx
    exact absurd Int.cast_zero hne
  case hXQ =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, -, -, -, -, -, -, hj, -⟩ := facts μ ν h
    simp only [hlab, Sum.elim_inr, Nat.add_sub_cancel_left, one_mul]
    exact hXQ _ hj
  case hS =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩ u hu
    obtain ⟨a, b, -, -, -, -, -, -, hj, -⟩ := facts μ ν h
    rw [Finset.mem_singleton] at hu
    subst hu
    simp only [hlab, Sum.elim_inr, Nat.add_sub_cancel_left]
    exact ⟨le_rfl, by simpa using hQ _ hj⟩
  case hτsep =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩ k hk k' hk' hne hobs
    obtain ⟨a, b, -, -, -, -, -, hi, hj, -⟩ := facts μ ν h
    have e1 : lab (Sum.inl μ) - c = μ.1.1 := Nat.add_sub_cancel_left _ _
    have e2 : lab (Sum.inr ν) - c' = ν.1.1 := Nat.add_sub_cancel_left _ _
    rw [e1, e2] at hobs ⊢
    rw [one_mul] at hobs
    exact hτsep _ hi _ hj k hk k' hk' hne hobs
  case hr =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    simp
  case hbelow =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, h1, h2, h3, hb, h4, -⟩ := facts μ ν h
    obtain ⟨-, k2, k3, -⟩ := hord_spec a μ h1 h2 h3
    simp only [hlab, hord, hword, hidxd, Sum.elim_inl, Sum.elim_inr, Nat.add_sub_cancel_left,
      one_mul, add_zero, k2, k3]
    exact hbelow μ ν a b h2 h3 hb h4
  case hoth =>
    intro x k h1 h2 h3
    rcases (by omega : k = 2 ∨ k = 4) with rfl | rfl
    · rcases x with μ | ν
      · simpa using hs.hdO μ
      · simpa using ht.hdN ν
    · rcases x with μ | ν <;> simpa using hrad4
  case hdec =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 hk k hk1 hk2 hk3
    rcases (by omega : k = 2 ∨ k = 4) with rfl | rfl
    · have := hk 2 (by omega) hk2 (by omega)
      simp only [Sum.elim_inl, Sum.elim_inr, ite_true] at this ⊢
      simp only [hlab, Sum.elim_inl, Sum.elim_inr] at e1 e2
      exact hdecD μ μ' ν ν' h h' (by omega) (by omega) this
    · simp
  case hlt =>
    rintro l (hl | hl) <;> simp only [Set.mem_Ico] at hl <;> omega
  case hcl =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, -, -, -, -, -, hi, hj, -⟩ := facts μ ν h
    simp only [hlab, Sum.elim_inl, Sum.elim_inr, Set.mem_Ico]
    omega
  case hdet =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, -, -, -, -, -, hi, hj, -⟩ := facts μ ν h
    simp only [hlab, Sum.elim_inl, Sum.elim_inr]
    refine hdet _ (by omega) _ (by omega) fun e => ?_
    exact Set.disjoint_left.1 hdisj (show c + μ.1.1 ∈ Set.Ico c (c + s.n) from ⟨by omega, by omega⟩)
      (show c + μ.1.1 ∈ Set.Ico c' (c' + s.n) from ⟨by omega, by omega⟩)
  case hdet' =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, -, -, -, -, -, hi, hj, -⟩ := facts μ ν h
    simp only [hlab, Sum.elim_inl, Sum.elim_inr]
    refine hdet' _ (by omega) _ (by omega) fun e => ?_
    exact Set.disjoint_left.1 hdisj (show c + μ.1.1 ∈ Set.Ico c (c + s.n) from ⟨by omega, by omega⟩)
      (show c + μ.1.1 ∈ Set.Ico c' (c' + s.n) from ⟨by omega, by omega⟩)
  case htrav =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, h1, h2, h3, hb, h4, -⟩ := facts μ ν h
    obtain ⟨-, -, -, k4⟩ := hord_spec a μ h1 h2 h3
    simp only [htrav, hord, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rw [k4]
      have := s.trav_bound h2 (s.mem_marks.1 h3).2.2.2.2.1
      have hP : (0 : ℝ) ≤ s.P := Nat.cast_nonneg _
      nlinarith
    · have := t.trav_bound hb (t.mem_marks.1 h4).2.2.2.2.1
      have hP : (0 : ℝ) ≤ t.P := Nat.cast_nonneg _
      have h1 : (ν.2.2.2.1 : ℝ) * t.M ≤ (ν.2.2.2.1 : ℝ) * t.M * 2 ^ b :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      nlinarith
  case hoffC =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, h1, h2, h3, hb, h4, hi, hj, hσ, hσ'⟩ := facts μ ν h
    obtain ⟨k1, k2, k3, -⟩ := hord_spec a μ h1 h2 h3
    simp only [hlab, hord, hoff, hoff', hzc, hzc', Sum.elim_inl, Sum.elim_inr,
      Nat.add_sub_cancel_left]
    have A := hoffs _ hi _ hj _ k1 μ.1.2.2
    rw [k2, k3, hs.hdir] at A
    have B := hofft ν.1.1 (hn.symm ▸ hj) μ.1.1 hi ν.2.1 ν.2.2.1 ν.1.2.2
    rw [ht.hdir] at B
    rw [hσ, hσ', ZMod.val_natCast_of_lt (hzval _), ZMod.val_natCast_of_lt (hzval' _)]
    exact ⟨A, B⟩
  case hoffO =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 e3
    obtain ⟨a, b, h1, h2, h3, -, -, -, -, hσ, -⟩ := facts μ ν h
    obtain ⟨a', b', h1', h2', h3', -, -, -, -, hσ', -⟩ := facts μ' ν' h'
    obtain ⟨-, k2, k3, -⟩ := hord_spec a μ h1 h2 h3
    obtain ⟨-, k2', k3', -⟩ := hord_spec a' μ' h1' h2' h3'
    simp only [hlab, hord, hzc, Sum.elim_inl] at e1 e2 e3
    have hi : μ.1.1 = μ'.1.1 := by omega
    have hw : μ.2.1 = μ'.2.1 := by rw [← k2, ← k2', e2]
    have hx : μ.2.2.1 = μ'.2.2.1 := by rw [← k3, ← k3', e2]
    have hz : μ.1.2.2 = μ'.1.2.2 := Fin.ext (hcast (hzval _) (hzval _) e3)
    simp only [hoff, Sum.elim_inl]
    rw [hi, hσ, hσ', hw, hx, hz]
  case hoffN =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 e3 - e5
    obtain ⟨a, b, -, -, -, -, -, -, -, -, hσ⟩ := facts μ ν h
    obtain ⟨a', b', -, -, -, -, -, -, -, -, hσ'⟩ := facts μ' ν' h'
    simp only [hlab, hword, hidxd, hzc', Sum.elim_inr] at e1 e2 e3 e5
    have hi : ν.1.1 = ν'.1.1 := by omega
    have hz : ν.1.2.2 = ν'.1.2.2 := Fin.ext (hcast (hzval' _) (hzval' _) e5)
    simp only [hoff', Sum.elim_inr]
    rw [hi, hσ, hσ', e2, e3, hz]
  case hmkO =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 e3 e4 e5 ehD
    obtain ⟨a, b, h1, h2, h3, -⟩ := facts μ ν h
    obtain ⟨a', b', h1', h2', h3', -⟩ := facts μ' ν' h'
    obtain ⟨-, k2, k3, -⟩ := hord_spec a μ h1 h2 h3
    obtain ⟨-, k2', k3', -⟩ := hord_spec a' μ' h1' h2' h3'
    simp only [hlab, hord, hzc, htrav, hSB, Sum.elim_inl] at e1 e2 e3 e4 e5
    exact congrArg Sum.inl (hs.hmk a a' μ μ' h2 h2' h3 h3' (by omega)
      (hcast (hzval _) (hzval _) e3) (by rw [← k2, ← k2', e2]) (by rw [← k3, ← k3', e2]) e4
      (hcast (hs.hsB μ ⟨a, h2, h3⟩) (hs.hsB μ' ⟨a', h2', h3'⟩) e5)
      (by simpa using ehD 2 le_rfl (by norm_num) (by norm_num)))
  case hmkN =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 e3 - e5 e6 e7 ehD
    obtain ⟨a, b, -, -, -, hb, h4, -⟩ := facts μ ν h
    obtain ⟨a', b', -, -, -, hb', h4', -⟩ := facts μ' ν' h'
    simp only [hlab, hword, hidxd, hzc', htrav, hSA, Sum.elim_inr] at e1 e2 e3 e5 e6 e7
    exact congrArg Sum.inr (ht.hmk b b' ν ν' hb hb' h4 h4' (by omega)
      (hcast (hzval' _) (hzval' _) e5) e2 e3 e6
      (hcast (ht.hsA ν ⟨b, hb, h4⟩) (ht.hsA ν' ⟨b', hb', h4'⟩) e7)
      (by simpa using ehD 2 le_rfl (by norm_num) (by norm_num)))
  case hsum =>
    obtain ⟨a, b, h1, h2, h3, hbb, h4, -⟩ := facts μ ν hc
    obtain ⟨a', b', h1', h2', h3', hbb', h4', -⟩ := facts μ' ν' hc'
    have old : ∀ (μ : s.Mk) a, (s.W + 1) / 2 ≤ a → a < s.W → μ ∈ s.marks a →
        oldVal s.U₂ s.Aq (fun g => s.step (g - c)) (fun g w => s.shift (g - c) w)
          (c + μ.1.1) (wordE (ordOf μ.2.1 μ.2.2.1)) (idxE (ordOf μ.2.1 μ.2.2.1))
          (lowerOf rad 5 p s.P (((c + μ.1.1 : ℕ)) : ZMod p)
            (s.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2 +
              smul2 (μ.2.2.2.1 : ZMod s.P) (dirZ s.P d (c + μ.1.1)))
            (fun k => if k = 3 then
              ptPack t.P (smul2 (sB μ : ZMod t.P) (dirZ t.P d' (c + μ.1.1))) else if k = 2 then dO μ else 0)) =
          s.val μ := by
      intro μ a h1 h2 h3
      obtain ⟨-, k2, k3, -⟩ := hord_spec a μ h1 h2 h3
      rw [k2, k3, val_eq_oldVal s c μ, hs.hlower μ ⟨a, h2, h3⟩]
      unfold pt
      rw [hs.hdir]
    have new : ∀ ν : t.Mk, t.Valid ν →
        newVal s.U₂ 1 t.Aq (fun g => t.step (g - c')) (fun g w => t.shift (g - c') w)
          (c' + ν.1.1) ν.2.1 ν.2.2.1 0
          (lowerOf rad 5 p s.P (((c' + ν.1.1 : ℕ)) : ZMod p)
            (smul2 (sA ν : ZMod s.P) (dirZ s.P d (c' + ν.1.1)))
            (fun k => if k = 3 then
              ptPack t.P (t.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2 +
                smul2 (ν.2.2.2.1 : ZMod t.P) (dirZ t.P d' (c' + ν.1.1))) else if k = 2 then dN ν else 0)) = t.val ν := by
      intro ν hν
      rw [val_eq_newVal t c' ν, hUt, ht.hlower ν hν]
      unfold pt
      rw [ht.hdir]
    simp only [hlab, hord, hword, hidxd, htrav, hoff, hoff', hSA, hSB, Sum.elim_inl,
      Sum.elim_inr]
    rw [old μ a h1 h2 h3, old μ' a' h1' h2' h3', new ν ⟨b, hbb, h4⟩, new ν' ⟨b', hbb', h4'⟩]
    exact hsum

end Stage

end CillerueloQuasiSidon
