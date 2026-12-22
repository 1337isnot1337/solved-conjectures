import Conjectures.PermExpandersToolsSq

/-!
# Normal Subgroup + Quotient Combination and Balanced Normal Series Tree (`tools.md` §2)

Formalizes `results/permutation-group-expanders/tools.md` §2:
- `extConst`, `two_le_extConst`, `normal_extension_good`, and `normal_series_tree`.
-/

namespace PermExpanders

open scoped BigOperators Classical

section NormalSeriesTree

/-- Absolute extension constant `C_ext ≥ 2` for combining a normal subgroup and quotient
(`tools.md` §2). -/
def extConst : ℕ := 2 * ampConst * (8 ^ 128) ^ 12

lemma two_le_extConst : 2 ≤ extConst := by
  unfold extConst
  have h8 : 1 ≤ (8 ^ 128) ^ 12 := Nat.one_le_pow 12 _ (Nat.one_le_pow 128 8 (by norm_num))
  exact le_trans (by norm_num : 2 ≤ 2 * 1 * 1)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 one_le_ampConst) h8)

/-- **Normal Extension with Good Lists (`tools.md` §2):**
Combining good lists of lengths `m₁, m₂` for `N ◁ G` and `G ⧸ N` produces a good list
for `G` of length `≤ extConst * (m₁ + m₂)`. -/
theorem normal_extension_good (hGG : GabberGalilBound)
    {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Fintype N] [Fintype (G ⧸ N)]
    {m₁ m₂ : ℕ} {S₁ : Fin m₁ → N} {S₂ : Fin m₂ → G ⧸ N}
    (hS₁ : IsGoodList S₁) (hS₂ : IsGoodList S₂) :
    ∃ (m : ℕ) (S : Fin m → G), m ≤ extConst * (m₁ + m₂) ∧ IsGoodList S := by
  obtain ⟨m₀, S₀, hm₀, hbias₀⟩ := normal_extension_unequal_seven_eighths N hS₁ hS₂
  have hrew : (7 : ℝ) / 8 = 1 - 1 / (8 : ℕ) := by norm_num
  rw [hrew] at hbias₀
  obtain ⟨m', S', hm', hgood⟩ := amplify_gap hGG (M := 8) (by norm_num) hbias₀
  refine ⟨m', S', ?_, hgood⟩
  calc
    m' ≤ ampConst * m₀ * 8 ^ ampExp := hm'
    _ ≤ ampConst * (2 * (m₁ + m₂)) * 8 ^ ampExp :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm₀)
    _ = extConst * (m₁ + m₂) := by
        unfold extConst
        rw [pow_ampExp_eq 8]
        generalize ((8 ^ 128) ^ 12 : ℕ) = c8
        ring

/-- **Balanced Normal Series Tree (`tools.md` §2):**
Given a chain `⊤ = N 0 ≥ N 1 ≥ ... ≥ N l = ⊥` (`l ≥ 1`) in which EVERY `N i` is normal
in `G`, and good lists of lengths `cost i` for each successive quotient
`N i ⧸ (N (i+1)).subgroupOf (N i)`, there is a good list for `G` of length
`≤ extConst ^ (Nat.clog 2 l) * ∑ i : Fin l, cost i`. -/
theorem normal_series_tree.{u} (hGG : GabberGalilBound) :
    ∀ (l : ℕ), 1 ≤ l →
      ∀ {G : Type u} [Group G] [Fintype G]
        (N : Fin (l + 1) → Subgroup G) (cost : Fin l → ℕ),
        N 0 = ⊤ →
        N ⟨l, Nat.lt_succ_self l⟩ = ⊥ →
        (hnorm : ∀ j, (N j).Normal) →
        (∀ j : Fin l, N ⟨j.1 + 1, by omega⟩ ≤ N ⟨j.1, by omega⟩) →
        (∀ j : Fin l,
          let Nj := N ⟨j.1, by omega⟩
          let Nj1 := N ⟨j.1 + 1, by omega⟩
          have : (Nj1.subgroupOf Nj).Normal := (hnorm ⟨j.1 + 1, by omega⟩).comap _
          ∃ (m : ℕ) (S : Fin m → ↥Nj ⧸ Nj1.subgroupOf Nj),
          m ≤ cost j ∧ IsGoodList S) →
        ∃ (m : ℕ) (S : Fin m → G),
          m ≤ extConst ^ (Nat.clog 2 l) * (∑ j : Fin l, cost j) ∧ IsGoodList S := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro hl G _ _ N cost h0 hlast hnorm hanti hfact
    -- Helper: lift/transport a good list across any subgroup-quotient isomorphism.
    by_cases hl1 : l = 1
    · subst hl1
      let N0 := N ⟨0, by omega⟩
      let N1 := N ⟨1, by omega⟩
      have : (N1.subgroupOf N0).Normal := (hnorm ⟨1, by omega⟩).comap _
      obtain ⟨m, S, hm, hgood⟩ := hfact ⟨0, by omega⟩
      have hN0 : N0 = ⊤ := h0
      have hN1 : N1 = ⊥ := hlast
      let e₁ : N0 ≃* G :=
        (MulEquiv.subgroupCongr hN0).trans Subgroup.topEquiv
      have hsub_bot : N1.subgroupOf N0 = ⊥ := by
        ext ⟨x, hx⟩
        simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot, Subtype.ext_iff,
          OneMemClass.coe_one, hN1]
      let e₂ : (↥N0 ⧸ N1.subgroupOf N0) ≃* N0 :=
        (QuotientGroup.quotientMulEquivOfEq hsub_bot).trans (QuotientGroup.quotientBot)
      let e : (↥N0 ⧸ N1.subgroupOf N0) ≃* G :=
        e₂.trans e₁
      refine ⟨m, fun i => e (S i), ?_, hasBias_mulEquiv e hgood⟩
      simp only [Nat.clog_one_right, pow_zero, one_mul, Fin.sum_univ_one]
      exact hm
    · -- Split at `k = l / 2` (`1 ≤ k < l`, `1 ≤ l - k < l`).
      let k := l / 2
      have hk1 : 1 ≤ k := by omega
      have hkl : k < l := by omega
      have hlk1 : 1 ≤ l - k := by omega
      have hlkl : l - k < l := by omega
      let Nk : Subgroup G := N ⟨k, by omega⟩
      have : Nk.Normal := hnorm ⟨k, by omega⟩
      -- Bottom half: chain in `Nk` of length `l - k`.
      let Nbot : Fin (l - k + 1) → Subgroup Nk := fun j =>
        (N ⟨k + j.1, by omega⟩).subgroupOf Nk
      have hNbot_norm : ∀ j, (Nbot j).Normal := fun j =>
        (hnorm ⟨k + j.1, by omega⟩).comap Nk.subtype
      have hNbot_anti : ∀ j : Fin (l - k),
          Nbot ⟨j.1 + 1, by omega⟩ ≤ Nbot ⟨j.1, by omega⟩ := fun j => by
        intro x hx
        exact hanti ⟨k + j.1, by omega⟩ hx
      have hNbot_fact : ∀ j : Fin (l - k),
          let Nbj := Nbot ⟨j.1, by omega⟩
          let Nbj1 := Nbot ⟨j.1 + 1, by omega⟩
          have : (Nbj1.subgroupOf Nbj).Normal := (hNbot_norm ⟨j.1 + 1, by omega⟩).comap _
          ∃ (m : ℕ) (S : Fin m → ↥Nbj ⧸ Nbj1.subgroupOf Nbj),
            m ≤ cost ⟨k + j.1, by omega⟩ ∧ IsGoodList S := by
        intro j
        have : ((N ⟨k + j.1 + 1, by omega⟩).subgroupOf (N ⟨k + j.1, by omega⟩)).Normal :=
          (hnorm ⟨k + j.1 + 1, by omega⟩).comap _
        obtain ⟨m, S, hm, hgood⟩ := hfact ⟨k + j.1, by omega⟩
        have hle_k : N ⟨k + j.1, by omega⟩ ≤ Nk := by
          have : ∀ (d : ℕ) (hd : k + d ≤ l), N ⟨k + d, by omega⟩ ≤ Nk := by
            intro d
            induction d with
            | zero => intro _; exact le_rfl
            | succ d ihd =>
              intro hd
              exact (hanti ⟨k + d, by omega⟩).trans (ihd (by omega))
          exact this j.1 (by omega)
        -- `Nbot j ≃* N (k + j)` cleanly via subtype inclusion.
        let e_sub : N ⟨k + j.1, by omega⟩ ≃* Nbot ⟨j.1, by omega⟩ :=
          { toFun := fun x => ⟨⟨x.1, hle_k x.2⟩, x.2⟩
            invFun := fun y => ⟨y.1.1, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        have hmap_eq :
            ((N ⟨k + j.1 + 1, by omega⟩).subgroupOf (N ⟨k + j.1, by omega⟩)).map
              e_sub.toMonoidHom =
            (Nbot ⟨j.1 + 1, by omega⟩).subgroupOf (Nbot ⟨j.1, by omega⟩) := by
          ext ⟨⟨x, hxk⟩, hx⟩
          simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, e_sub, Nbot,
            MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk, Equiv.coe_fn_mk]
          constructor
          · rintro ⟨⟨y, hy⟩, hy1, heq⟩
            have hxy : y = x := congrArg (fun z : Nbot ⟨j.1, by omega⟩ => z.1.1) heq
            subst hxy
            simpa [Nat.add_assoc] using hy1
          · intro hx1
            exact ⟨⟨x, hx⟩, by simpa [Nat.add_assoc] using hx1, rfl⟩
        have : ((Nbot ⟨j.1 + 1, by omega⟩).subgroupOf (Nbot ⟨j.1, by omega⟩)).Normal :=
          (hNbot_norm ⟨j.1 + 1, by omega⟩).comap _
        let e_q0 := QuotientGroup.congr _ _ e_sub hmap_eq
        exact ⟨m, fun i => e_q0 (S i), hm, hasBias_mulEquiv e_q0 hgood⟩
      obtain ⟨m_bot, S_bot, hm_bot, hgood_bot⟩ :=
        ih (l - k) hlkl hlk1 (G := Nk) Nbot (fun j => cost ⟨k + j.1, by omega⟩)
          (by
            ext ⟨x, hx⟩
            simp only [Nbot, Subgroup.mem_subgroupOf, Subgroup.mem_top, iff_true]
            exact hx)
          (by
            ext ⟨x, hx⟩
            have hkl_eq : (⟨k + (l - k), by omega⟩ : Fin (l + 1)) = ⟨l, Nat.lt_succ_self l⟩ :=
              Fin.ext (by dsimp; omega)
            change x ∈ N ⟨k + (l - k), by omega⟩ ↔ (⟨x, hx⟩ : Nk) = 1
            rw [hkl_eq, hlast, Subgroup.mem_bot]
            exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
          hNbot_norm hNbot_anti hNbot_fact
      -- Top half: chain in `G ⧸ Nk` of length `k`.
      let mk := QuotientGroup.mk' Nk
      let Ntop : Fin (k + 1) → Subgroup (G ⧸ Nk) := fun j =>
        (N ⟨j.1, by omega⟩).map mk
      have hle_Nk : ∀ j : Fin (k + 1), Nk ≤ N ⟨j.1, by omega⟩ := by
        intro j
        have hstep : ∀ (d : ℕ) (hd : j.1 + d ≤ k), N ⟨j.1 + d, by omega⟩ ≤ N ⟨j.1, by omega⟩ := by
          intro d
          induction d with
          | zero => intro _; exact le_rfl
          | succ d ihd =>
            intro hd
            exact (hanti ⟨j.1 + d, by omega⟩).trans (ihd (by omega))
        simpa [Nk, show j.1 + (k - j.1) = k by omega] using hstep (k - j.1) (by omega)
      have hNtop_norm : ∀ j, (Ntop j).Normal := fun j =>
        (hnorm ⟨j.1, by omega⟩).map mk (QuotientGroup.mk'_surjective Nk)
      have hNtop_anti : ∀ j : Fin k, Ntop ⟨j.1 + 1, by omega⟩ ≤ Ntop ⟨j.1, by omega⟩ := fun j =>
        Subgroup.map_mono (hanti ⟨j.1, by omega⟩)
      have hNtop_fact : ∀ j : Fin k,
          let Ntj := Ntop ⟨j.1, by omega⟩
          let Ntj1 := Ntop ⟨j.1 + 1, by omega⟩
          have : (Ntj1.subgroupOf Ntj).Normal := (hNtop_norm ⟨j.1 + 1, by omega⟩).comap _
          ∃ (m : ℕ) (S : Fin m → ↥Ntj ⧸ Ntj1.subgroupOf Ntj),
            m ≤ cost ⟨j.1, by omega⟩ ∧ IsGoodList S := by
        intro j
        let Nj := N ⟨j.1, by omega⟩
        let Nj1 := N ⟨j.1 + 1, by omega⟩
        let Ntj := Ntop ⟨j.1, by omega⟩
        let Ntj1 := Ntop ⟨j.1 + 1, by omega⟩
        have : (Nj1.subgroupOf Nj).Normal := (hnorm ⟨j.1 + 1, by omega⟩).comap _
        have : (Ntj1.subgroupOf Ntj).Normal := (hNtop_norm ⟨j.1 + 1, by omega⟩).comap _
        obtain ⟨m, S, hm, hgood⟩ := hfact ⟨j.1, by omega⟩
        -- Surjective homomorphism from `Nj ⧸ Nj1` onto `Ntj ⧸ Ntj1`!
        let ψ : Nj →* ↥Ntj ⧸ Ntj1.subgroupOf Ntj :=
          (QuotientGroup.mk' (Ntj1.subgroupOf Ntj)).comp
            { toFun := fun x => ⟨mk x.1, ⟨x.1, x.2, rfl⟩⟩
              map_one' := by ext; exact map_one mk
              map_mul' := fun x y => by ext; exact map_mul mk x.1 y.1 }
        have hψ_ker : Nj1.subgroupOf Nj ≤ ψ.ker := by
          intro x hx
          rw [MonoidHom.mem_ker]
          change QuotientGroup.mk (⟨mk x.1, ⟨x.1, x.2, rfl⟩⟩ : Ntj) = 1
          rw [QuotientGroup.eq_one_iff]
          exact ⟨x.1, hx, rfl⟩
        let φ := QuotientGroup.lift (Nj1.subgroupOf Nj) ψ hψ_ker
        have hφ_surj : Function.Surjective φ := by
          intro q
          induction q using QuotientGroup.induction_on with
          | H y =>
            rcases y.2 with ⟨x, hx, hxe⟩
            refine ⟨QuotientGroup.mk ⟨x, hx⟩, ?_⟩
            change QuotientGroup.mk (⟨mk x, ⟨x, hx, rfl⟩⟩ : Ntj) = QuotientGroup.mk y
            congr 1
            exact Subtype.ext hxe
        exact ⟨m, fun i => φ (S i), hm, hasBias_map_surjective φ hφ_surj hgood⟩
      obtain ⟨m_top, S_top, hm_top, hgood_top⟩ :=
        ih k hkl hk1 (G := G ⧸ Nk) Ntop (fun j => cost ⟨j.1, by omega⟩)
          (by
            ext q
            induction q using QuotientGroup.induction_on with
            | H g => simp [Ntop, mk, h0])
          (by
            ext q
            induction q using QuotientGroup.induction_on with
            | H g =>
              simp only [Ntop, mk, Subgroup.mem_map, Subgroup.mem_bot]
              constructor
              · rintro ⟨x, hx, hxe⟩
                rw [← hxe]
                exact (QuotientGroup.eq_one_iff x).mpr hx
              · intro h1
                exact ⟨g, (QuotientGroup.eq_one_iff g).mp h1, rfl⟩)
          hNtop_norm hNtop_anti hNtop_fact
      obtain ⟨m_all, S_all, hm_all, hgood_all⟩ :=
        normal_extension_good hGG Nk hgood_bot hgood_top
      -- Arithmetic on `Nat.clog 2`: `max (clog 2 k) (clog 2 (l - k)) + 1 ≤ clog 2 l`.
      have hclog_k : Nat.clog 2 k + 1 ≤ Nat.clog 2 l := by
        have h1 : k ≤ (l + 1) / 2 := by omega
        have h2 : Nat.clog 2 l = Nat.clog 2 ((l + 1) / 2) + 1 := by
          rw [Nat.clog_of_one_lt (by norm_num) (by omega), show l + 2 - 1 = l + 1 by omega]
        rw [h2]
        exact Nat.add_le_add_right (Nat.clog_mono_right 2 h1) 1
      have hclog_lk : Nat.clog 2 (l - k) + 1 ≤ Nat.clog 2 l := by
        have h1 : l - k = (l + 1) / 2 := by omega
        have h2 : Nat.clog 2 l = Nat.clog 2 ((l + 1) / 2) + 1 := by
          rw [Nat.clog_of_one_lt (by norm_num) (by omega), show l + 2 - 1 = l + 1 by omega]
        rw [h2, h1]
      have hC1 : 1 ≤ extConst := le_trans (by norm_num) two_le_extConst
      have hpow_k : extConst * extConst ^ Nat.clog 2 k ≤ extConst ^ Nat.clog 2 l := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hC1 hclog_k
      have hpow_lk : extConst * extConst ^ Nat.clog 2 (l - k) ≤ extConst ^ Nat.clog 2 l := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hC1 hclog_lk
      have hsum_split :
          (∑ j : Fin (l - k), cost ⟨k + j.1, by omega⟩) +
          (∑ j : Fin k, cost ⟨j.1, by omega⟩) = ∑ j : Fin l, cost j := by
        rw [add_comm]
        let e : Fin k ⊕ Fin (l - k) ≃ Fin l :=
          { toFun := fun s => match s with
              | Sum.inl i => ⟨i.1, by omega⟩
              | Sum.inr j => ⟨k + j.1, by omega⟩
            invFun := fun i =>
              if h : i.1 < k then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - k, by omega⟩
            left_inv := fun s => by
              cases s with
              | inl i =>
                dsimp only
                rw [dite_eq_left i.isLt]
              | inr j =>
                dsimp only
                rw [dite_eq_right (by omega : ¬ k + j.1 < k)]
                congr 1
                exact Fin.ext (by dsimp; omega)
            right_inv := fun i => by
              by_cases h : i.1 < k
              · dsimp only
                rw [dite_eq_left h]
              · dsimp only
                rw [dite_eq_right h]
                exact Fin.ext (by dsimp; omega) }
        exact (Fintype.sum_sum_type (fun s => cost (e s))).symm.trans
          (Fintype.sum_equiv e (fun s => cost (e s)) cost (fun _ => rfl))
      refine ⟨m_all, S_all, ?_, hgood_all⟩
      calc
        m_all ≤ extConst * (m_bot + m_top) := hm_all
        _ ≤ extConst * (extConst ^ Nat.clog 2 (l - k) *
              (∑ j : Fin (l - k), cost ⟨k + j.1, by omega⟩) +
            extConst ^ Nat.clog 2 k * (∑ j : Fin k, cost ⟨j.1, by omega⟩)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hm_bot hm_top)
        _ = (extConst * extConst ^ Nat.clog 2 (l - k)) *
              (∑ j : Fin (l - k), cost ⟨k + j.1, by omega⟩) +
            (extConst * extConst ^ Nat.clog 2 k) * (∑ j : Fin k, cost ⟨j.1, by omega⟩) := by ring
        _ ≤ extConst ^ Nat.clog 2 l * (∑ j : Fin (l - k), cost ⟨k + j.1, by omega⟩) +
            extConst ^ Nat.clog 2 l * (∑ j : Fin k, cost ⟨j.1, by omega⟩) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hpow_lk) (Nat.mul_le_mul_right _ hpow_k)
        _ = extConst ^ Nat.clog 2 l *
              ((∑ j : Fin (l - k), cost ⟨k + j.1, by omega⟩) +
               ∑ j : Fin k, cost ⟨j.1, by omega⟩) := by ring
        _ = extConst ^ Nat.clog 2 l * ∑ j : Fin l, cost j := by rw [hsum_split]

end NormalSeriesTree


end PermExpanders
