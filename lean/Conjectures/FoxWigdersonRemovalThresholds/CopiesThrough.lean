import Conjectures.FoxWigdersonRemovalThresholds.CliqueEdges
import Conjectures.FoxWigdersonRemovalThresholds.Rate

/-!
# Copies through a vertex or an edge

If a vertex lies in many cliques `K_r`, or an edge lies in many cliques `K_r`, then many copies of a
graph `H` with chromatic number `r` and a critical edge `xy` use this vertex as `x`, or this edge as
`xy`. This is steps (1) and (2) of Proposition 8 of the second text.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph GoddardLyle

local notation "‖" s "‖" => ((Finset.card s : ℕ) : ℝ)

open Classical in
/-- Many tuples give many copies that extend a given map on `S`. -/
theorem copies_through {W : Type*} [Fintype W] (H : SimpleGraph W) {q : ℕ} (χ : W → Fin q)
    (S : Finset W) (hχ : ∀ u ∉ S, ∀ v ∉ S, H.Adj u v → χ u ≠ χ v) {β : ℝ} (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (σ : W → V)
      (B : (Fin q → V) → Prop), n₀ ≤ Fintype.card V → 0 < Fintype.card V → Set.InjOn σ S →
      β * (Fintype.card V : ℝ) ^ q ≤ ‖univ.filter B‖ →
      (∀ u ∈ S, ∀ v ∈ S, H.Adj u v → G.Adj (σ u) (σ v)) →
      (∀ z, B z → ∀ i j, i ≠ j → G.Adj (z i) (z j)) →
      (∀ z, B z → ∀ u ∈ S, ∀ w ∉ S, H.Adj u w → G.Adj (σ u) (z (χ w))) →
      c * (Fintype.card V : ℝ) ^ (Fintype.card W - S.card) ≤
        Nat.card {f : Copy H G // ∀ u ∈ S, f u = σ u} := by
  let W' := {w : W // w ∉ S}
  have hW' : Fintype.card W' = Fintype.card W - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  set b := β ^ (Fintype.card W' ^ q) with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge
    (2 * ((Fintype.card W' : ℝ) ^ 2 + Fintype.card W' * S.card) / b)
  refine ⟨b / 2, by positivity, n₀, fun V _ G σ B hn hV hσ hB h1 h2 h3 => ?_⟩
  have : Nonempty V := Fintype.card_pos_iff.1 hV
  have h4 := blowup_count_injective (fun w : W' => χ w) B hβ.le hB (S.image σ) (by
    rw [div_le_iff₀' hb0] at hn₀
    have h5 : ‖S.image σ‖ ≤ S.card := Nat.cast_le.2 card_image_le
    have h6 : (n₀ : ℝ) ≤ Fintype.card V := Nat.cast_le.2 hn
    calc _ ≤ 2 * ((Fintype.card W' : ℝ) ^ 2 + Fintype.card W' * S.card) := by gcongr
      _ ≤ b * n₀ := hn₀
      _ ≤ _ := by gcongr)
  rw [← hW']
  obtain ⟨F, hF, h4⟩ : ∃ F : Finset (W' → V), (∀ ψ ∈ F, (Function.Injective ψ ∧
      ∀ u, ψ u ∉ S.image σ) ∧ ∀ u v : W', (χ u = χ v → u = v) →
        ∃ s, B s ∧ s (χ u) = ψ u ∧ s (χ v) = ψ v) ∧
          b / 2 * (Fintype.card V : ℝ) ^ Fintype.card W' ≤ ‖F‖ :=
    ⟨_, fun ψ h => ((@mem_filter _ _ (_) _ _).1 h).2, h4⟩
  refine h4.trans ?_
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.cast_le]
  have : Finite {f : Copy H G // ∀ u ∈ S, f u = σ u} :=
    Finite.of_injective (fun f => (f.1 : W → V)) fun f g h => Subtype.ext (DFunLike.coe_injective h)
  let g : (W' → V) → W → V := fun ψ w => if h : w ∈ S then σ w else ψ ⟨w, h⟩
  have g1 : ∀ ψ w, w ∈ S → g ψ w = σ w := fun ψ w h => dite_eq_left h
  have g2 : ∀ ψ w (h : w ∉ S), g ψ w = ψ ⟨w, h⟩ := fun ψ w h => dite_eq_right h
  have key : ∀ ψ : W' → V, (Function.Injective ψ ∧ ∀ u, ψ u ∉ S.image σ) →
      (∀ u v : W', (χ u = χ v → u = v) → ∃ s, B s ∧ s (χ u) = ψ u ∧ s (χ v) = ψ v) →
        (∀ {u v}, H.Adj u v → G.Adj (g ψ u) (g ψ v)) ∧ Function.Injective (g ψ) := by
    rintro ψ ⟨p1, p2⟩ p3
    have hmix : ∀ u ∈ S, ∀ v ∉ S, H.Adj u v → G.Adj (g ψ u) (g ψ v) := by
      intro u hu v hv huv
      obtain ⟨s, hs, h5, -⟩ := p3 ⟨v, hv⟩ ⟨v, hv⟩ fun _ => rfl
      rw [g1 _ _ hu, g2 _ _ hv, ← h5]
      exact h3 s hs u hu v hv huv
    refine ⟨fun {u v} huv => ?_, fun u v huv => ?_⟩
    · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · rw [g1 _ _ hu, g1 _ _ hv]
        exact h1 u hu v hv huv
      · exact hmix u hu v hv huv
      · exact (hmix v hv u hu huv.symm).symm
      · have hne := hχ u hu v hv huv
        obtain ⟨s, hs, h5, h6⟩ := p3 ⟨u, hu⟩ ⟨v, hv⟩ fun h => absurd h hne
        rw [g2 _ _ hu, g2 _ _ hv, ← h5, ← h6]
        exact h2 s hs _ _ hne
    · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · rw [g1 _ _ hu, g1 _ _ hv] at huv
        exact hσ hu hv huv
      · rw [g1 _ _ hu, g2 _ _ hv] at huv
        exact absurd (mem_image.2 ⟨u, hu, huv⟩) (p2 ⟨v, hv⟩)
      · rw [g2 _ _ hu, g1 _ _ hv] at huv
        exact absurd (mem_image.2 ⟨v, hv, huv.symm⟩) (p2 ⟨u, hu⟩)
      · rw [g2 _ _ hu, g2 _ _ hv] at huv
        exact congrArg Subtype.val (p1 huv)
  refine Nat.card_le_card_of_injective (fun ψ => ⟨⟨⟨g ψ.1,
    (key ψ.1 (hF _ ψ.2).1 (hF _ ψ.2).2).1⟩,
    (key ψ.1 (hF _ ψ.2).1 (hF _ ψ.2).2).2⟩, fun u hu => g1 _ u hu⟩) ?_
  rintro ⟨ψ, h5⟩ ⟨ψ', h6⟩ h
  refine Subtype.ext (funext fun w => ?_)
  have h7 : g ψ w = g ψ' w := DFunLike.congr_fun (congrArg Subtype.val h) w.1
  rwa [g2 _ _ w.2, g2 _ _ w.2] at h7

section

variable {W : Type*} [Fintype W] {H : SimpleGraph W} {p : ℕ} {x y : W}

omit [Fintype W] in
/-- A colouring of `H - xy` in which `x` and `y` have the first colour. -/
theorem exists_critical_coloring (hχ : H.chromaticNumber = (p + 3 : ℕ)) (hxy : IsCriticalEdge H x y) :
    ∃ χ : W → Fin (p + 2), χ x = 0 ∧ χ y = 0 ∧
      ∀ u v, H.Adj u v → s(u, v) ≠ s(x, y) → χ u ≠ χ v := by
  obtain ⟨hadj, hlt⟩ := hxy
  rw [hχ] at hlt
  obtain ⟨c⟩ : (H.deleteEdges {s(x, y)}).Colorable (p + 2) := by
    rw [← chromaticNumber_le_iff_colorable]
    exact Order.le_of_lt_add_one (by exact_mod_cast hlt)
  have hval : ∀ u v, H.Adj u v → s(u, v) ≠ s(x, y) → c u ≠ c v := fun u v huv h =>
    c.valid (by rw [deleteEdges_adj]; exact ⟨huv, h⟩)
  have heq : c x = c y := by
    by_contra h
    have h1 : H.Colorable (p + 2) := ⟨Coloring.mk c fun {u v} huv => by
      by_cases h2 : s(u, v) = s(x, y)
      · rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h, fun e => h e.symm]
      · exact hval u v huv h2⟩
    have h2 := h1.chromaticNumber_le
    rw [hχ] at h2
    exact absurd h2 (by exact_mod_cast (by omega : ¬ p + 3 ≤ p + 2))
  let e := Equiv.swap (c x) 0
  exact ⟨fun u => e (c u), Equiv.swap_apply_left _ _, by
    change e (c y) = 0
    rw [← heq]
    exact Equiv.swap_apply_left _ _, fun u v huv h he => hval u v huv h (e.injective he)⟩

open Classical in
/-- Step (1): a vertex in many cliques lies in many copies of `H`. -/
theorem copies_through_vertex (hχ : H.chromaticNumber = (p + 3 : ℕ)) (hxy : IsCriticalEdge H x y)
    {η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      (v : V), n₀ ≤ Fintype.card V →
      η * (Fintype.card V : ℝ) ^ (p + 2) ≤ ‖univ.filter fun z : Fin (p + 2) → V => Extends G {v} z‖ →
      c * (Fintype.card V : ℝ) ^ (Fintype.card W - 1) ≤ Nat.card {f : Copy H G // f x = v} := by
  obtain ⟨χ, -, -, h1⟩ := exists_critical_coloring hχ hxy
  obtain ⟨c, hc, n₀, h⟩ := copies_through H χ {x} (fun u hu v hv huv => h1 u v huv fun h => by
    rw [mem_singleton] at hu hv
    rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨-, rfl⟩
    exacts [hu rfl, hv rfl]) hη
  refine ⟨c, hc, n₀, fun V _ G v hn hd => ?_⟩
  have h2 := h V G (fun _ => v) (Extends G {v}) hn (Fintype.card_pos_iff.2 ⟨v⟩) (by simp) hd
    (fun u hu w hw huw => by
      rw [mem_singleton] at hu hw
      exact absurd (hu.trans hw.symm) huw.ne)
    (fun z hz => hz.2) fun z hz _ _ w _ _ => hz.1 _ v (by simp)
  rw [card_singleton] at h2
  refine h2.trans (le_of_eq ?_)
  simp only [mem_singleton, forall_eq]

/-- `p + 1` vertices have at least `n / (2 p + 3)` common neighbours. -/
theorem card_common_ge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ}
    (hα : 0 ≤ α) (hd : ∀ x, ∑ z, (miss G x z : ℝ) ≤ (2 / (2 * p + 3) - α) * Fintype.card V)
    {T : Finset V} (hT : T.card ≤ p + 1) :
    1 / (2 * p + 3) * (Fintype.card V : ℝ) ≤ ‖goodSet G ∅ T‖ := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (card_good_ge hd ∅ T)
  have h1 : (T.card : ℝ) ≤ p + 1 := by exact_mod_cast hT
  have h2 : (0 : ℝ) < 1 / (2 * p + 3) := by positivity
  have h3 : 1 / (2 * p + 3) * (2 * p + 3 : ℝ) = 1 := by field_simp
  have h4 : (0 : ℝ) ≤ T.card * α := by positivity
  rw [card_empty]
  push_cast
  nlinarith

open Classical in
/-- Step (2): an edge in many cliques lies in many copies of `H`. -/
theorem copies_through_edge (hχ : H.chromaticNumber = (p + 3 : ℕ)) (hxy : IsCriticalEdge H x y)
    {κ : ℝ} (hκ : 0 < κ) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      (a b : V) (α : ℝ), n₀ ≤ Fintype.card V → 0 ≤ α →
      (∀ x, ∑ z, (miss G x z : ℝ) ≤ (2 / (2 * p + 3) - α) * Fintype.card V) → G.Adj a b →
      κ * (Fintype.card V : ℝ) ^ (p + 1) ≤
        ‖univ.filter fun z : Fin (p + 1) → V => Extends G {a, b} z‖ →
      c * (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
        Nat.card {f : Copy H G // f x = a ∧ f y = b} := by
  obtain ⟨χ, hx, hy, h1⟩ := exists_critical_coloring hχ hxy
  have hne := hxy.1.ne
  obtain ⟨c, hc, n₀, h⟩ := copies_through H χ {x, y} (fun u hu v hv huv => h1 u v huv fun h => by
    rw [mem_insert, mem_singleton, not_or] at hu hv
    rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨-, rfl⟩
    exacts [hu.1 rfl, hv.1 rfl]) (β := κ * (1 / (2 * p + 3))) (by positivity)
  refine ⟨c, hc, n₀, fun V _ G a b α hn hα hd hab hk => ?_⟩
  let B : (Fin (p + 2) → V) → Prop := fun z =>
    Extends G {a, b} (Fin.tail z) ∧ ∀ i, G.Adj (Fin.tail z i) (z 0)
  have hB : κ * (1 / (2 * p + 3)) * (Fintype.card V : ℝ) ^ (p + 2) ≤ ‖univ.filter B‖ := by
    have h2 : ∑ z ∈ univ.filter (fun z : Fin (p + 1) → V => Extends G {a, b} z),
        (goodSet G ∅ (univ.image z)).card ≤ (univ.filter B).card := by
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun q => Fin.cons q.2 q.1) (fun q hq => ?_)
        fun q _ q' _ he => ?_
      · obtain ⟨h3, h4⟩ := mem_sigma.1 hq
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        simp only [B, Fin.tail_cons, Fin.cons_zero]
        exact ⟨(mem_filter.1 h3).2, fun i => (mem_goodSet.1 h4).1 _ (mem_image_of_mem _ (mem_univ i))⟩
      · obtain ⟨h3, h4⟩ := Fin.cons_injective2 he
        exact Sigma.ext h4 (heq_of_eq h3)
    refine le_trans ?_ (Nat.cast_le (α := ℝ).2 h2)
    rw [Nat.cast_sum]
    refine le_trans ?_ (card_nsmul_le_sum _ _ _ fun z _ => card_common_ge hα hd
      (card_image_le.trans (by simp) : (univ.image z).card ≤ p + 1))
    rw [nsmul_eq_mul]
    calc _ = κ * (Fintype.card V : ℝ) ^ (p + 1) * (1 / (2 * p + 3) * (Fintype.card V : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)
  let σ : W → V := fun u => if u = x then a else b
  have hσx : σ x = a := ite_eq_left rfl
  have hσy : σ y = b := ite_eq_right hne.symm
  have hσ : ∀ u ∈ ({x, y} : Finset W), (u = x ∧ σ u = a) ∨ (u = y ∧ σ u = b) := by
    intro u hu
    rcases mem_insert.1 hu with rfl | hu
    · exact .inl ⟨rfl, hσx⟩
    · obtain rfl := mem_singleton.1 hu
      exact .inr ⟨rfl, hσy⟩
  have h2 := h V G σ B hn (Fintype.card_pos_iff.2 ⟨a⟩) (by
      intro u hu v hv huv
      rcases hσ u hu with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;> rcases hσ v hv with ⟨rfl, e2⟩ | ⟨rfl, e2⟩
      · rfl
      · exact absurd (e1.symm.trans (huv.trans e2)) hab.ne
      · exact absurd (e2.symm.trans (huv.symm.trans e1)) hab.ne
      · rfl) (by convert hB) (by
      intro u hu v hv huv
      rcases hσ u hu with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;> rcases hσ v hv with ⟨rfl, e2⟩ | ⟨rfl, e2⟩
      · exact absurd rfl huv.ne
      · rw [e1, e2]
        exact hab
      · rw [e1, e2]
        exact hab.symm
      · exact absurd rfl huv.ne) (by
      intro z hz i j hij
      obtain ⟨h3, h4⟩ := hz
      refine Fin.cases (fun h => ?_) (fun i h => ?_) i hij
      · refine Fin.cases (fun h => absurd rfl h) (fun j _ => (h4 j).symm) j h
      · refine Fin.cases (fun _ => h4 i) (fun j h => h3.2 i j fun e => h (by rw [e])) j h) (by
      intro z hz u hu w hw huw
      have h3 : χ w ≠ 0 := by
        have h4 : χ u = 0 := by
          rcases hσ u hu with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [hx, hy]
        rw [← h4]
        refine (h1 u w huw fun h => hw ?_).symm
        rcases Sym2.eq_iff.1 h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h3
      rw [← hj]
      refine hz.1.1 j _ ?_
      rcases hσ u hu with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> simp)
  rw [card_pair hne] at h2
  refine h2.trans (le_of_eq ?_)
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, hσx, hσy]

end

end FoxWigdersonRemovalThresholds
