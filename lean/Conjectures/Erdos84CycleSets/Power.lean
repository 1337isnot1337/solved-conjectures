import Conjectures.Erdos84CycleSets.FewCert
import Conjectures.Erdos84CycleSets.FewRich
import Conjectures.Erdos84CycleSets.Support
import Conjectures.Erdos84CycleSets.Thinning
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The power saving

The theorem of `POWER.md` and its corollary in `SQUARE-ROOT.md`.
-/

set_option linter.style.header false

open Finset Filter SimpleGraph

namespace Erdos84CycleSets

/-- Sections 1 and 3 of `POWER.md` for one graph. If the lengths of `G` contain no certificate and
`G` has a long cycle, then the rim and few further edges generate a set `S₀` that retains every
length which is isolated on the right and not rich. -/
lemma exists_thin_spectrum {C : ℝ} {n q m : ℕ} {G : SimpleGraph (Fin n)}
    (hsupp : ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → n < q + p.length →
        (({x | ∃ y, G.Adj x y ∧ s(x, y) ∉ p.edges} : Set (Fin n)).ncard : ℝ) ≤ C)
    (hthin : ∀ (U : Finset (Fin n))
      (F : Finset (Sym2 (Fin n))), (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet →
      (∀ e ∈ F, ∀ x ∈ e, x ∈ U) →
        ∃ F₀ ⊆ F, #F₀ ≤ #U * 2 ^ (8 * rootLog n) ∧ ∀ m ∈ cycleLengths G,
          (∀ i, 1 ≤ i → i ≤ 2 * rootLog n → m + i ∉ cycleLengths G) →
            ¬ Rich (cycleLengths G) (2 ^ rootLog n) m →
              m ∈ cycleLengths (G.deleteEdges (F \ F₀ : Set (Sym2 (Fin n)))))
    (hm : C * 2 ^ (8 * rootLog n) ≤ m) (hlong : ∃ ℓ ∈ cycleLengths G, n < q + ℓ) :
    ∃ S₀ ∈ unionSpectra n m, S₀ ⊆ cycleLengths G ∧ ∀ ℓ ∈ cycleLengths G,
      (∀ i, 1 ≤ i → i ≤ 2 * rootLog n → ℓ + i ∉ cycleLengths G) →
        ¬ Rich (cycleLengths G) (2 ^ rootLog n) ℓ → ℓ ∈ S₀ := by
  classical
  obtain ⟨ℓ, ⟨v, p, hp, rfl⟩, hlen⟩ := hlong
  have hr := exists_rim hp
  have h3 := hr.three_le
  set W : Set (Fin n) := {x | ∃ y, G.Adj x y ∧ s(x, y) ∉ p.edges} with hW
  have hWc : (W.ncard : ℝ) ≤ C := hsupp v p hp hlen
  set U : Finset (Fin n) := univ.filter (· ∈ W) with hU
  have hUc : #U = W.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [hU]
  set F : Finset (Sym2 (Fin n)) := univ.filter fun e => e ∈ G.edgeSet ∧ e ∉ p.edges with hF
  obtain ⟨F₀, hF₀, hF₀c, hkeep⟩ := hthin U F (fun e he => by
      have := mem_coe.1 he
      rw [hF, mem_filter] at this
      exact this.2.1) (fun e he x hx => by
      obtain ⟨-, h4, h5⟩ := mem_filter.1 he
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
      exact mem_filter.2 ⟨mem_univ _, y, h4, h5⟩)
  have hends : ∀ e : Sym2 (Fin n), ∃ x : Fin n × Fin n, s(x.1, x.2) = e := fun e =>
    Sym2.ind (fun x y => ⟨(x, y), rfl⟩) e
  choose g hg using hends
  set P : Finset (ShortPath (Fin n)) := F₀.image fun e => ((g e).1, none, (g e).2) with hP
  have hGH : G.deleteEdges (F \ F₀ : Set (Sym2 (Fin n))) ≤ unionGraph p.getVert p.length P := by
    intro x y hxy
    rw [deleteEdges_adj] at hxy
    obtain ⟨h4, h5⟩ := hxy
    have hstep : ∀ x y, (∃ i, 1 ≤ i ∧ i < p.length ∧ x = p.getVert i ∧ y = p.getVert (i + 1)) ∨
        (x = p.getVert p.length ∧ y = p.getVert 1) ∨ (∃ r ∈ (P : Set (ShortPath (Fin n))), r.Step x y) ∨
        x = y ∨ s(x, y) ∉ p.edges ∧ s(x, y) ∉ F₀ ∨ (unionGraph p.getVert p.length P).Adj x y := by
      intro x y
      by_cases hxy : x = y
      · exact .inr (.inr (.inr (.inl hxy)))
      by_cases h6 : s(x, y) ∈ p.edges
      · obtain ⟨i, hi, h7⟩ := p.mk_mem_edges_iff_exists.1 h6
        refine .inr (.inr (.inr (.inr (.inr ?_))))
        rw [unionGraph, fromRel_adj]
        refine ⟨hxy, ?_⟩
        have h8 : (∃ j, 1 ≤ j ∧ j < p.length ∧ p.getVert i = p.getVert j ∧
            p.getVert (i + 1) = p.getVert (j + 1)) ∨
            (p.getVert i = p.getVert p.length ∧ p.getVert (i + 1) = p.getVert 1) := by
          rcases Nat.eq_zero_or_pos i with rfl | h9
          · exact .inr ⟨by simp, rfl⟩
          · exact .inl ⟨i, h9, hi, rfl, rfl⟩
        rcases Sym2.eq_iff.1 h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl (h8.elim .inl fun h => .inr (.inl h))
        · exact .inr (h8.elim .inl fun h => .inr (.inl h))
      by_cases h7 : s(x, y) ∈ F₀
      · refine .inr (.inr (.inr (.inr (.inr ?_))))
        rw [unionGraph, fromRel_adj]
        refine ⟨hxy, ?_⟩
        have h8 : ((g s(x, y)).1, none, (g s(x, y)).2) ∈ (P : Set (ShortPath (Fin n))) :=
          mem_coe.2 (mem_image_of_mem _ h7)
        rcases Sym2.eq_iff.1 (hg s(x, y)) with ⟨h9, h10⟩ | ⟨h9, h10⟩
        · exact .inl (.inr (.inr ⟨_, h8, h9.symm, h10.symm⟩))
        · exact .inr (.inr (.inr ⟨_, h8, h9.symm, h10.symm⟩))
      · exact .inr (.inr (.inr (.inr (.inl ⟨h6, h7⟩))))
    have hrel : ∀ {x y}, x ≠ y → ((∃ i, 1 ≤ i ∧ i < p.length ∧ x = p.getVert i ∧
        y = p.getVert (i + 1)) ∨ (x = p.getVert p.length ∧ y = p.getVert 1) ∨
        ∃ r ∈ (P : Set (ShortPath (Fin n))), r.Step x y) →
        (unionGraph p.getVert p.length P).Adj x y := fun hne h => by
      rw [unionGraph, fromRel_adj]; exact ⟨hne, .inl h⟩
    rcases hstep x y with h6 | h6 | h6 | h6 | h6 | h6
    · exact hrel h4.ne (.inl h6)
    · exact hrel h4.ne (.inr (.inl h6))
    · exact hrel h4.ne (.inr (.inr h6))
    · exact absurd h6 h4.ne
    · exact absurd ⟨mem_coe.2 (mem_filter.2 ⟨mem_univ _, h4, h6.1⟩), fun h => h6.2 (mem_coe.1 h)⟩ h5
    · exact h6
  refine ⟨cycleLengths (unionGraph p.getVert p.length P), ⟨p.getVert, p.length, P, h3,
    hr.le_card, hr.inj, ?_, rfl⟩, cycleLengths_mono (unionGraph_le hr ?_), fun ℓ h4 h5 h6 =>
      cycleLengths_mono hGH (hkeep ℓ h4 h5 h6)⟩
  · have h4 : ((#F₀ : ℕ) : ℝ) ≤ m := by
      calc ((#F₀ : ℕ) : ℝ) ≤ (#U : ℝ) * 2 ^ (8 * rootLog n) := by exact_mod_cast hF₀c
        _ ≤ C * 2 ^ (8 * rootLog n) := by rw [hUc]; gcongr
        _ ≤ m := hm
    exact card_image_le.trans (by exact_mod_cast h4)
  · intro r hrP x y hxy
    obtain ⟨e, he, rfl⟩ := mem_image.1 (mem_coe.1 hrP)
    obtain ⟨rfl, rfl⟩ := hxy
    have h4 := (mem_filter.1 (hF₀ he)).2.1
    rw [← hg e] at h4
    exact h4

/-- The sets counted in Section 3 of `POWER.md` are few. -/
lemma card_isolated_class {n q m ρ : ℕ} (hn : 2 * (2 * rootLog n + 1) ≤ n)
    (hρ : 4 * (2 * rootLog n + 1) * ρ ≤ n) {𝒟 : Finset (Finset ℕ)}
    (hD : ∀ S ∈ 𝒟, S ⊆ Icc 1 n ∧ #(richSet n (2 ^ rootLog n) (S : Set ℕ)) ≤ ρ ∧
      ∃ S₀ ∈ unionSpectra n m, S₀ ⊆ (S : Set ℕ) ∧ ∀ ℓ ∈ S,
        (∀ i, 1 ≤ i → i ≤ 2 * rootLog n → ℓ + i ∉ S) → ¬ Rich (S : Set ℕ) (2 ^ rootLog n) ℓ →
          ℓ ∈ S₀)
    (hnum : ((Nat.clog 2 n + 1 : ℕ) : ℝ) * (3 * m + 1 + ρ) + q ≤
      n / (4 * (2 * rootLog n + 1) * 2 ^ (2 * rootLog n + 1))) :
    (#𝒟 : ℝ) ≤ 2 ^ ((n : ℝ) - q) := by
  classical
  set w := 2 * rootLog n + 1 with hw
  obtain ⟨𝒰, hU, hUc⟩ := exists_unionSpectra n m
  let φ : Set ℕ → Finset ℕ := fun C => (Icc 1 n).filter (· ∈ C)
  set 𝒯 := (𝒰.image φ) ×ˢ ((Icc 1 n).powerset.filter fun R => #R ≤ ρ) with hT
  let Pt : Finset ℕ × Finset ℕ → Finset (Finset ℕ) := fun p =>
    (Icc 1 n).powerset.filter fun S => ∀ i < n / w, i * w + 1 ∉ p.2 →
      (i * w + 1 ∈ p.1 → (S ∩ Icc (i * w + 1) (i * w + w)).Nonempty) ∧
      (i * w + 1 ∉ p.1 → S ∩ Icc (i * w + 1) (i * w + w) ≠ {i * w + 1})
  have hcov : 𝒟 ⊆ 𝒯.biUnion Pt := by
    intro S hS
    obtain ⟨h1, h2, S₀, h3, h4, h5⟩ := hD S hS
    refine mem_biUnion.2 ⟨(φ S₀, richSet n (2 ^ rootLog n) (S : Set ℕ)), mem_product.2
      ⟨mem_image_of_mem _ (hU h3), mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), h2⟩⟩,
      mem_filter.2 ⟨mem_powerset.2 h1, fun i hi hiR => ⟨fun h6 => ?_, fun h6 h7 => h6 ?_⟩⟩⟩
    · have h7 := (mem_filter.1 h6).2
      exact ⟨_, mem_inter.2 ⟨h4 h7, mem_Icc.2 ⟨le_rfl, by omega⟩⟩⟩
    · have h8 : i * w + 1 ∈ S := by
        have : i * w + 1 ∈ S ∩ Icc (i * w + 1) (i * w + w) := by rw [h7]; exact mem_singleton_self _
        exact (mem_inter.1 this).1
      refine mem_filter.2 ⟨h1 h8, h5 _ h8 (fun j hj1 hj2 h9 => ?_) fun h9 =>
        hiR (mem_filter.2 ⟨h1 h8, h9⟩)⟩
      have h10 : i * w + 1 + j ∈ S ∩ Icc (i * w + 1) (i * w + w) :=
        mem_inter.2 ⟨h9, mem_Icc.2 ⟨by omega, by omega⟩⟩
      rw [h7, mem_singleton] at h10
      omega
  set L := Nat.clog 2 n with hL
  have hn1 : n + 1 ≤ 2 ^ (L + 1) := by
    have h5 : n ≤ 2 ^ L := le_two_pow_clog n
    rw [pow_succ]; omega
  have hTc : #𝒯 ≤ 2 ^ ((L + 1) * (3 * m + 1 + ρ)) := by
    rw [hT, card_product]
    have h1 := card_small_subsets (Icc 1 n) ρ
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    calc _ ≤ (n + 1) ^ (3 * m + 1) * (n + 1) ^ ρ := Nat.mul_le_mul (card_image_le.trans hUc) h1
      _ = (n + 1) ^ (3 * m + 1 + ρ) := by rw [← pow_add]
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left hn1 _
  have hw1 : 1 ≤ w := by omega
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw1
  have hg : (n : ℝ) / (4 * w * 2 ^ w) ≤ ((n / w : ℕ) - ρ) / 2 ^ w := by
    have h1 : (n : ℝ) / (2 * w) ≤ (n / w : ℕ) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 := Nat.lt_div_mul_add (a := n) (b := w) hw1
      have h3 : 1 ≤ n / w := (Nat.one_le_div_iff hw1).2 (by omega)
      have h4 := Nat.mul_le_mul_right w h3
      have h5 : n ≤ n / w * (2 * w) := by
        rw [show n / w * (2 * w) = n / w * w + n / w * w by ring]; omega
      exact_mod_cast h5
    have h2 : (ρ : ℝ) ≤ n / (4 * w) := by
      rw [le_div_iff₀ (by positivity)]
      have : ρ * (4 * w) ≤ n := by rw [mul_comm]; exact hρ
      exact_mod_cast this
    have h3 : (n : ℝ) / (4 * w * 2 ^ w) = (n / (2 * w) - n / (4 * w)) / 2 ^ w := by
      field_simp; ring
    rw [h3]
    gcongr
  have hPt : ∀ p ∈ 𝒯, (#(Pt p) : ℝ) ≤ 2 ^ ((n : ℝ) - n / (4 * w * 2 ^ w)) := by
    intro p hp
    obtain ⟨-, h1⟩ := mem_product.1 hp
    have h2 := (mem_filter.1 h1).2
    refine (card_blocks hw1 p.1 p.2).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (sub_le_sub_left (hg.trans ?_) _))
    gcongr
  have h1 : (#𝒟 : ℝ) ≤ #𝒯 * 2 ^ ((n : ℝ) - n / (4 * w * 2 ^ w)) := by
    have h2 : (#𝒟 : ℝ) ≤ ∑ p ∈ 𝒯, (#(Pt p) : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    refine h2.trans ((sum_le_card_nsmul _ _ _ hPt).trans (le_of_eq ?_))
    rw [nsmul_eq_mul]
  have h2 : (#𝒯 : ℝ) ≤ 2 ^ (((L + 1 : ℕ) : ℝ) * (3 * m + 1 + ρ)) := by
    have h3 : (#𝒯 : ℝ) ≤ (2 : ℝ) ^ ((L + 1) * (3 * m + 1 + ρ) : ℕ) := by exact_mod_cast hTc
    refine h3.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  calc (#𝒟 : ℝ) ≤ _ := h1
    _ ≤ 2 ^ (((L + 1 : ℕ) : ℝ) * (3 * m + 1 + ρ)) * 2 ^ ((n : ℝ) - n / (4 * w * 2 ^ w)) := by gcongr
    _ = 2 ^ (((L + 1 : ℕ) : ℝ) * (3 * m + 1 + ρ) + ((n : ℝ) - n / (4 * w * 2 ^ w))) := by
        rw [Real.rpow_add (by norm_num)]
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h3 : (w : ℝ) = 2 * rootLog n + 1 := by rw [hw]; push_cast; ring
        rw [h3]
        linarith

/-- The numerical estimate behind the choice of the parameters. -/
private lemma numerics {C : ℝ} (hC : 0 < C) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1) : ∀ᶠ n : ℕ in atTop,
    ∀ q m ρ : ℕ, (q : ℝ) ≤ (n : ℝ) ^ γ → (ρ : ℝ) ≤ (n : ℝ) ^ γ →
      (m : ℝ) ≤ C * (n : ℝ) ^ γ * (Nat.clog 2 n : ℝ) ^ 12 * 2 ^ (8 * rootLog n) + 1 →
        2 * (2 * rootLog n + 1) ≤ n ∧ 4 * (2 * rootLog n + 1) * ρ ≤ n ∧
        ((Nat.clog 2 n + 1 : ℕ) : ℝ) * (3 * m + 1 + ρ) + q ≤
          n / (4 * (2 * rootLog n + 1) * 2 ^ (2 * rootLog n + 1)) := by
  filter_upwards [tendsto_clog.eventually_ge_atTop 1, eventually_ge_atTop 1,
    eventually_clog_pow_le (24 * (6 * C + 11)) 13,
    eventually_two_pow_le 12 (show 0 < 1 - γ by linarith)] with n hL hn1 hlog hpow
  intro q m ρ hq hρ hm
  set L := Nat.clog 2 n with hLdef
  set k := rootLog n with hk
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (n : ℝ) ^ γ := ⟨_, rfl⟩
  rw [← hX] at hq hρ hm
  have hX0 : 0 < X := hX ▸ Real.rpow_pos_of_pos hn0 _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ k := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ one_le_pow₀ (by norm_num)
  have hkK : (2 * k + 1 : ℝ) ≤ 3 * K := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : (k : ℝ) ≤ K := by rw [hK]; exact_mod_cast h1.le
    linarith
  rw [← hK] at hlog
  have hpow' : K ^ 12 * X ≤ n := by
    have h1 : K ^ 12 ≤ (n : ℝ) ^ (1 - γ) := by
      refine le_trans (le_of_eq ?_) hpow
      rw [hK, ← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
    calc K ^ 12 * X ≤ (n : ℝ) ^ (1 - γ) * X := by gcongr
      _ = n := by rw [hX, ← Real.rpow_add hn0]; simp
  rw [show (2 : ℝ) ^ (8 * k) = K ^ 8 by rw [hK, ← pow_mul, mul_comm]] at hm
  have hL12 : 1 ≤ (L : ℝ) ^ 12 := one_le_pow₀ hL1
  have hL13 : 1 ≤ (L : ℝ) ^ 13 := one_le_pow₀ hL1
  have hK8 : 1 ≤ K ^ 8 := one_le_pow₀ hK1
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_rpow (by exact_mod_cast hn1) hγ0
  have hK24 : 24 * (6 * C + 11) ≤ K := by
    refine le_trans ?_ hlog
    exact le_mul_of_one_le_right (by positivity) hL13
  have hK12 : 12 ≤ K := by linarith
  have hKX : 12 * K * X ≤ n := by
    refine le_trans ?_ hpow'
    have h1 : K ^ 2 ≤ K ^ 12 := pow_le_pow_right₀ hK1 (by norm_num)
    have h2 : 12 * K ≤ K ^ 12 := by nlinarith
    gcongr
  have hw : (2 : ℝ) ^ (2 * k + 1) = 2 * K ^ 2 := by rw [hK, ← pow_mul, pow_succ]; ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (2 * (2 * k + 1) : ℝ) ≤ n := by
      refine le_trans ?_ hKX
      calc (2 * (2 * k + 1) : ℝ) ≤ 12 * K := by linarith
        _ ≤ 12 * K * X := le_mul_of_one_le_right (by linarith) hX1
    exact_mod_cast h1
  · have h1 : (4 * (2 * k + 1) * ρ : ℝ) ≤ n := by
      refine le_trans ?_ hKX
      calc (4 * (2 * k + 1) * ρ : ℝ) ≤ 4 * (3 * K) * X := by gcongr
        _ = _ := by ring
    exact_mod_cast h1
  rw [hw, le_div_iff₀ (by positivity)]
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = X * (L : ℝ) ^ 12 * K ^ 8 := ⟨_, rfl⟩
  have hY1 : X ≤ Y := by
    rw [hY, mul_assoc]
    exact le_mul_of_one_le_right hX0.le (one_le_mul_of_one_le_of_one_le hL12 hK8)
  have h1 : (3 * m + 1 + ρ : ℝ) ≤ (3 * C + 5) * Y := by
    have : C * X * (L : ℝ) ^ 12 * K ^ 8 = C * Y := by rw [hY]; ring
    rw [this] at hm
    linarith
  have h2 : ((L + 1 : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
  have hY0 : 0 < Y := hX0.trans_le hY1
  have h3 : ((L + 1 : ℕ) : ℝ) * (3 * m + 1 + ρ) + q ≤ (6 * C + 11) * (L * Y) := by
    have h4 : Y ≤ L * Y := le_mul_of_one_le_left hY0.le hL1
    calc ((L + 1 : ℕ) : ℝ) * (3 * m + 1 + ρ) + q ≤ 2 * L * ((3 * C + 5) * Y) + L * Y := by
          refine add_le_add (mul_le_mul h2 h1 (by positivity) (by positivity)) (by linarith)
      _ = _ := by ring
  have h5 : 4 * (2 * k + 1 : ℝ) * (2 * K ^ 2) ≤ 24 * K ^ 3 := by
    calc 4 * (2 * k + 1 : ℝ) * (2 * K ^ 2) ≤ 4 * (3 * K) * (2 * K ^ 2) := by gcongr
      _ = _ := by ring
  calc _ ≤ (6 * C + 11) * (L * Y) * (24 * K ^ 3) := by gcongr
    _ = 24 * (6 * C + 11) * (L : ℝ) ^ 13 * (K ^ 11 * X) := by rw [hY]; ring
    _ ≤ K * (K ^ 11 * X) := by gcongr
    _ = K ^ 12 * X := by ring
    _ ≤ n := hpow'

/-- The theorem for exponents above `1/2`. -/
private lemma power_saving_large {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    (hroot : α ^ 3 - 4 * α + 2 = 0) {θ : ℝ} (hθ0 : 1 / 2 < θ) (hθ : θ < 1 / α) :
    ∀ᶠ n : ℕ in atTop, (numSpectra n : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ θ) := by
  classical
  have hα : 5 / 3 < α := by nlinarith [sq_nonneg (α - 5 / 3), sq_nonneg (α + 5 / 3)]
  obtain ⟨θ', hθ1, hθ2⟩ := exists_between hθ
  have hθ'0 : 0 < θ' := by linarith
  obtain ⟨β, hβ1, hβ2⟩ := exists_between ((lt_one_div hθ'0 (show 0 < α by linarith)).1 hθ2)
  have hβ0 : 0 < β := by linarith
  have hγ : θ' * β < 1 := by
    rw [lt_div_iff₀ hθ'0] at hβ2; linarith
  obtain ⟨C, hC, hsupp⟩ := support_lemma
  filter_upwards [hsupp, thinning_lemma, numerics hC (mul_pos hθ'0 hβ0).le hγ,
    few_rich h1 hroot hβ1 (show (0 : ℝ) < 0.49 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num),
    few_certificates (show (0 : ℝ) < 0.49 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num),
    (tendsto_rpow_atTop (show 0 < θ by linarith)).comp tendsto_natCast_atTop_atTop
      |>.eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show 0 < θ' - θ by linarith)).comp tendsto_natCast_atTop_atTop
      |>.eventually_ge_atTop 5,
    eventually_ge_atTop 1] with n hsupp hthin hnum hrich hcert hθn hθn' hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  simp only [Function.comp_apply] at hθn hθn'
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (n : ℝ) ^ θ := ⟨_, rfl⟩
  rw [← hz] at hθn ⊢
  set q := ⌈4 * z⌉₊ with hq
  have hq1 : 4 * z ≤ q := Nat.le_ceil _
  have hq2 : (q : ℝ) ≤ (n : ℝ) ^ θ' := by
    have h3 : (q : ℝ) ≤ 4 * z + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have h4 : (n : ℝ) ^ θ' = z * (n : ℝ) ^ (θ' - θ) := by
      rw [hz, ← Real.rpow_add hn0]; congr 1; ring
    rw [h4]; nlinarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hq49 : (n : ℝ) ^ (0.49 : ℝ) ≤ q := by
    have h3 : (n : ℝ) ^ (0.49 : ℝ) ≤ z :=
      hz ▸ Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num; linarith)
    linarith
  have hθ'1 : θ' < 1 := by nlinarith
  have hqn : q ≤ n := by
    have h3 : (n : ℝ) ^ θ' ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1' hθ'1.le
    rw [Real.rpow_one] at h3
    exact_mod_cast hq2.trans h3
  have hqβ : (q : ℝ) ^ β ≤ (n : ℝ) ^ (θ' * β) := by
    rw [Real.rpow_mul hn0.le]; exact Real.rpow_le_rpow hq0 hq2 hβ0.le
  have hq1' : (1 : ℝ) ≤ q := by linarith
  have hq53 : (q : ℝ) ^ (5 / 3 : ℝ) ≤ (n : ℝ) ^ (θ' * β) :=
    (Real.rpow_le_rpow_of_exponent_le hq1' (by linarith)).trans hqβ
  have hqq : (q : ℝ) ≤ (n : ℝ) ^ (θ' * β) := by
    refine le_trans ?_ hqβ
    calc (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1' (by linarith)
  set B : ℝ := C * (q : ℝ) ^ (5 / 3 : ℝ) * (Nat.clog 2 n : ℝ) ^ 12 with hB
  have hB0 : 0 ≤ B := by positivity
  set m := ⌈B * 2 ^ (8 * rootLog n)⌉₊ with hm
  set ρ := ⌊(q : ℝ) ^ β⌋₊ with hρ
  obtain ⟨hn2, hn3, hn4⟩ := hnum q m ρ hqq ((Nat.floor_le (by positivity)).trans hqβ) (by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [hB]
    gcongr)
  obtain ⟨𝒜, hA, hAc⟩ := hcert q hq49 hqn
  set ℬ := (Icc 1 n).powerset.filter fun S : Finset ℕ =>
    (q : ℝ) ^ β < #(richSet n (2 ^ rootLog n) (S : Set ℕ)) with hℬ
  have hBc : (#ℬ : ℝ) ≤ 2 ^ ((n : ℝ) - q + 1 / 4 * q) := hrich q hq49 hqn
  let φ : Set ℕ → Finset ℕ := fun C => (Icc 1 n).filter (· ∈ C)
  have hφ : ∀ G : SimpleGraph (Fin n), (φ (cycleLengths G) : Set ℕ) = cycleLengths G := by
    intro G
    ext x
    simp only [φ, coe_filter, Set.mem_ofPred_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have := cycleLengths_subset_Icc G h
    rw [Set.mem_Icc] at this
    rw [mem_Icc]; omega
  set 𝒰 : Finset (Finset ℕ) := univ.image fun G : SimpleGraph (Fin n) => φ (cycleLengths G) with h𝒰
  have hU : numSpectra n = #𝒰 := by
    rw [numSpectra, ← Set.ncard_coe_finset 𝒰]
    have h3 : Set.range (cycleLengths : SimpleGraph (Fin n) → Set ℕ) =
        (fun S : Finset ℕ => (S : Set ℕ)) '' (𝒰 : Set (Finset ℕ)) := by
      ext S
      constructor
      · rintro ⟨G, rfl⟩
        exact ⟨_, mem_coe.2 (mem_image_of_mem _ (mem_univ G)), hφ G⟩
      · rintro ⟨T, hT, rfl⟩
        obtain ⟨G, -, rfl⟩ := mem_image.1 (mem_coe.1 hT)
        exact ⟨G, (hφ G).symm⟩
    rw [h3, Set.ncard_image_of_injective _ coe_injective]
  set 𝒟 := 𝒰 \ (𝒜 ∪ ℬ ∪ (Icc 1 (n - q)).powerset) with h𝒟
  have hDc : (#𝒟 : ℝ) ≤ 2 ^ ((n : ℝ) - q) := by
    refine card_isolated_class (m := m) (ρ := ρ) hn2 hn3 (fun S hS => ?_) hn4
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hS
    obtain ⟨G, -, rfl⟩ := mem_image.1 h3
    have h5 : φ (cycleLengths G) ⊆ Icc 1 n := filter_subset _ _
    simp only [mem_union, not_or] at h4
    obtain ⟨⟨h6, h7⟩, h8⟩ := h4
    have hno : NoCertificate n q (Nat.clog 2 n) (cycleLengths G) := by
      by_contra h
      exact h6 (hA _ h5 (by rw [hφ]; exact h))
    have hmem : ∀ x, x ∈ φ (cycleLengths G) ↔ x ∈ cycleLengths G := fun x => by
      rw [← mem_coe, hφ]
    refine ⟨h5, ?_, ?_⟩
    · refine Nat.le_floor ?_
      by_contra! h
      exact h7 (mem_filter.2 ⟨mem_powerset.2 h5, h⟩)
    · have hlong : ∃ ℓ ∈ cycleLengths G, n < q + ℓ := by
        by_contra! h
        refine h8 (mem_powerset.2 fun x hx => ?_)
        have h9 := h x ((hmem x).1 hx)
        have h10 := mem_Icc.1 (h5 hx)
        rw [mem_Icc]; omega
      obtain ⟨S₀, h9, h10, h11⟩ := exists_thin_spectrum (m := m)
        (hsupp q hq49 hqn G hno) (hthin G) (Nat.le_ceil _) hlong
      refine ⟨S₀, h9, by rw [hφ]; exact h10, fun ℓ hℓ h12 h13 => ?_⟩
      rw [hφ] at h13
      exact h11 ℓ ((hmem ℓ).1 hℓ) (fun i hi hi' h => h12 i hi hi' ((hmem _).2 h)) h13
  have hlow : (#(Icc 1 (n - q)).powerset : ℝ) ≤ 2 ^ ((n : ℝ) - q) := by
    rw [card_powerset, Nat.card_Icc, Nat.add_sub_cancel, ← Nat.cast_sub hqn, Real.rpow_natCast]
    push_cast; rfl
  have hcov : #𝒰 ≤ #𝒟 + (#𝒜 + #ℬ + #(Icc 1 (n - q)).powerset) := by
    have h3 : 𝒰 ⊆ 𝒟 ∪ (𝒜 ∪ ℬ ∪ (Icc 1 (n - q)).powerset) := by
      rw [h𝒟, sdiff_union_self_eq_union]; exact subset_union_left
    refine (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hcov' : (#𝒰 : ℝ) ≤ #𝒟 + (#𝒜 + #ℬ + #(Icc 1 (n - q)).powerset) := by exact_mod_cast hcov
  rw [hU]
  have e1 : (2 : ℝ) ^ ((n : ℝ) - q) ≤ 2 ^ ((n : ℝ) - z - 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e2 : (2 : ℝ) ^ ((n : ℝ) - q + 1 / 4 * q) ≤ 2 ^ ((n : ℝ) - z - 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e3 : (2 : ℝ) ^ ((n : ℝ) - z) = 4 * 2 ^ ((n : ℝ) - z - 2) := by
    rw [Real.rpow_sub (by norm_num) _ 2]; norm_num; ring
  rw [e3]
  linarith

/-- **Power saving** (`POWER.md`). Let `α` be the root of `x³ - 4 x + 2` in `(1, 2)` and let
`θ < 1 / α`. Then for all sufficiently large `n`, at most `2 ^ (n - n ^ θ)` sets are the set of
cycle lengths of a graph on `n` vertices. -/
theorem power_saving {α : ℝ} (h1 : 1 < α) (h2 : α < 2) (hroot : α ^ 3 - 4 * α + 2 = 0) {θ : ℝ}
    (hθ : θ < 1 / α) :
    ∀ᶠ n : ℕ in atTop, (numSpectra n : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ θ) := by
  have h3 : 1 / 2 < 1 / α := one_div_lt_one_div_of_lt (by linarith) h2
  obtain ⟨θ', h4, h5⟩ := exists_between (max_lt hθ h3)
  filter_upwards [power_saving_large h1 h2 hroot ((le_max_right _ _).trans_lt h4) h5,
    eventually_ge_atTop 1] with n h6 h7
  refine h6.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_left ?_ _))
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h7) ((le_max_left _ _).trans h4.le)

/-- The explicit exponent `0.5969`. -/
theorem power_saving_explicit :
    ∀ᶠ n : ℕ in atTop, (numSpectra n : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ (0.5969 : ℝ)) := by
  obtain ⟨α, ⟨h1, h2, hroot⟩, ⟨-, h3⟩, -⟩ := existsUnique_root
  refine power_saving h1 h2 hroot ?_
  rw [lt_div_iff₀ (by linarith)]
  norm_num at h3 ⊢
  linarith

/-- **Square-root saving** (`SQUARE-ROOT.md`). For every constant `η`, at most `2 ^ (n - η √n)` sets
are the set of cycle lengths of a graph on `n` vertices, for all sufficiently large `n`. -/
theorem sqrt_saving (η : ℝ) :
    ∀ᶠ n : ℕ in atTop, (numSpectra n : ℝ) ≤ 2 ^ ((n : ℝ) - η * √(n : ℝ)) := by
  filter_upwards [power_saving_explicit, eventually_ge_atTop 1,
    (tendsto_rpow_atTop (show (0 : ℝ) < 0.0969 by norm_num)).comp tendsto_natCast_atTop_atTop
      |>.eventually_ge_atTop η] with n h1 h2 h3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h2
  refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_left ?_ _))
  have h4 : (n : ℝ) ^ (0.5969 : ℝ) = (n : ℝ) ^ (0.0969 : ℝ) * √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]; norm_num
  rw [h4]
  exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)

end Erdos84CycleSets
