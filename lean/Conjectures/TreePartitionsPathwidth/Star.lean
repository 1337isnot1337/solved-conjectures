import Conjectures.TreePartitionsPathwidth.Cells
import Conjectures.TreePartitionsPathwidth.Filling

/-!
# One bag and its cells

After the choice of the cuts for one piece, the remaining vertices are divided into cells, and every
cell is a piece with a smaller potential.
-/

namespace TreePartitionsPathwidth

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
lemma Filled.mono_root {S N₀ N₁ : Finset V} {M n : ℕ} (h : Filled G S N₀ M n)
    (hN : ∀ v ∈ S, v ∈ N₁ → v ∈ N₀) : Filled G S N₁ M n := by
  obtain ⟨X, i, r, par, ht, lo, hi, f, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨X, i, r, par, ht, lo, hi, f, h1, h2, h3, h4, h5, h6, fun v hv hv' => h7 v hv (hN v hv hv')⟩

/-- Every piece `(U, p, q, R)` whose potential is less than `k + 1` has a filling with bags of at most
`M` vertices and with a tree of pathwidth at most `k`. -/
def AllFilled (G : SimpleGraph V) (lo hi : V → ℕ) (m b M k : ℕ) : Prop :=
  ∀ (p q w : ℕ) (U R : Finset V), p < q → (∀ v ∈ U, lo v ≤ q ∧ p ≤ hi v) → R.card ≤ m →
    (∀ i, p ≤ i → i ≤ q → (bag lo hi U i).card ≤ w) → w ≤ m → pot m b w R.card < k + 1 →
    Filled G (rest lo hi U R p q) (nb G (placed lo hi U R p q)) M k

variable {lo hi : V → ℕ} {d : ℕ}

/-- The bag `{v | κ v = none}` of a piece, and the fillings of its cells `{v | κ v = some c}`. -/
lemma exists_star (h : ∀ v, lo v ≤ hi v) (hadj : ∀ u v, G.Adj u v → lo u ≤ hi v)
    (hdeg : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ d) (hd : 0 < d) {p q : ℕ} (hpq : p < q)
    {m w M k L : ℕ} (b : ℕ) {U R : Finset V} (hU : ∀ v ∈ U, lo v ≤ q ∧ p ≤ hi v)
    (hR : R.card ≤ m) (hw : ∀ i, p ≤ i → i ≤ q → (bag lo hi U i).card ≤ w) (hwm : w ≤ m)
    (hbase : R.Nonempty ∨ ∀ i, p < i → i < q → ∃ v ∈ bag lo hi U i, lo v ≤ p ∨ q ≤ hi v)
    (hL : q < L) (hpot : pot m b w R.card < k + 2) (ih : AllFilled G lo hi m b M k) :
    ∃ κ : V → Option (Fin L),
      ((rest lo hi U R p q).filter fun v => κ v = none).card ≤ (32 * d + 2 * b) * m ∧
      (∀ v ∈ rest lo hi U R p q, v ∈ nb G (placed lo hi U R p q) → κ v = none) ∧
      (∀ u ∈ rest lo hi U R p q, ∀ v ∈ rest lo hi U R p q, ∀ c c', G.Adj u v → κ u = some c →
        κ v = some c' → c = c') ∧
      ∀ c, Filled G ((rest lo hi U R p q).filter fun v => κ v = some c)
        (univ.filter fun v => ∃ u ∈ rest lo hi U R p q, κ u = none ∧ G.Adj u v) M k := by
  obtain ⟨X, hX, hpX, hqX, hcard, hcell⟩ := exists_cells h hadj hdeg hd hpq b hU hR hw hwm hbase
  set S := rest lo hi U R p q with hSdef
  set Q := placed lo hi U R p q with hQdef
  have hS : ∀ v ∈ S, p < lo v ∧ hi v < q := fun v hv => by
    have := mem_rest.1 hv; exact ⟨this.2.1, this.2.2.1⟩
  let hit : V → Prop := fun v => (∃ x ∈ X, lo v ≤ x ∧ x ≤ hi v) ∨ v ∈ nb G Q
  let pre : V → ℕ := fun v => (X.filter fun x => x < lo v).sup id
  have hpreL : ∀ v, pre v < L := fun v =>
    lt_of_le_of_lt (Finset.sup_le fun x hx => (hX x (mem_filter.1 hx).1).2) hL
  have hpre : ∀ v ∈ S, pre v ∈ X ∧ pre v < lo v := fun v hv => by
    obtain ⟨x, hx, hx'⟩ := exists_mem_eq_sup (X.filter fun x => x < lo v)
      ⟨p, mem_filter.2 ⟨hpX, (hS v hv).1⟩⟩ id
    have : pre v = x := hx'
    rw [this]
    exact mem_filter.1 hx
  have hpre_le : ∀ v, ∀ x ∈ X, x < lo v → x ≤ pre v := fun v x hx hx' =>
    le_sup (f := id) (mem_filter.2 ⟨hx, hx'⟩)
  let κ : V → Option (Fin L) := fun v => if hit v then none else some ⟨pre v, hpreL v⟩
  have hκn : ∀ v, κ v = none ↔ hit v := fun v => by
    by_cases hv : hit v <;> simp [κ, hv]
  have hκs : ∀ v c, κ v = some c ↔ ¬ hit v ∧ pre v = c := fun v c => by
    by_cases hv : hit v <;> simp [κ, hv, Fin.ext_iff]
  refine ⟨κ, ?_, ?_, ?_, ?_⟩
  · simp only [hκn]
    exact hcard
  · intro v _ hv
    exact (hκn v).2 (Or.inr hv)
  · intro u hu v hv c c' huv hc hc'
    obtain ⟨hu1, hu2⟩ := (hκs u c).1 hc
    obtain ⟨hv1, hv2⟩ := (hκs v c').1 hc'
    have key : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ¬ hit u → pre v ≤ pre u := by
      intro u hu v hv huv hu1
      obtain ⟨h1, h2⟩ := hpre v hv
      have h3 := hadj v u huv.symm
      refine hpre_le u _ h1 ?_
      by_contra h4
      exact hu1 (Or.inl ⟨_, h1, by omega, by omega⟩)
    have h1 := key u hu v hv huv hu1
    have h2 := key v hv u hu huv.symm hv1
    exact Fin.ext (by omega)
  · intro c
    rcases (S.filter fun v => κ v = some c).eq_empty_or_nonempty with he | ⟨v₀, hv₀⟩
    · rw [he]
      exact filled_empty _ _ _
    obtain ⟨hv₀, hc₀⟩ := mem_filter.1 hv₀
    obtain ⟨hc₀, hc₁⟩ := (hκs _ _).1 hc₀
    obtain ⟨hxX, hxv⟩ := hpre v₀ hv₀
    rw [hc₁] at hxX hxv
    set x : ℕ := (c : ℕ) with hx
    have hne : (X.filter fun z => x < z).Nonempty := ⟨q, mem_filter.2 ⟨hqX, by
      have := hS v₀ hv₀; have := h v₀; omega⟩⟩
    obtain ⟨hyX, hxy⟩ := mem_filter.1 (min'_mem _ hne)
    have hymin : ∀ z ∈ X, x < z → (X.filter fun z => x < z).min' hne ≤ z := fun z hz hz' =>
      min'_le _ _ (mem_filter.2 ⟨hz, hz'⟩)
    generalize (X.filter fun z => x < z).min' hne = y at hyX hxy hymin
    have hstrict : ∀ v ∈ S, ¬ hit v → pre v = x → x < lo v ∧ hi v < y := by
      intro v hv h1 h2
      have h3 := (hpre v hv).2
      refine ⟨by omega, ?_⟩
      by_contra h4
      by_cases h5 : y < lo v
      · have := hpre_le v y hyX h5; omega
      · exact h1 (Or.inl ⟨y, hyX, by omega, by omega⟩)
    have hxy' : x + 1 < y := by
      have := hstrict v₀ hv₀ hc₀ hc₁
      have := h v₀
      omega
    have hgap : ∀ z ∈ X, ¬ (x < z ∧ z < y) := fun z hz hz' => by
      have := hymin z hz hz'.1; omega
    obtain ⟨w', hw'w, hw', hr', hpot'⟩ := hcell x y (hX x hxX).1 hxy' (hX y hyX).2 hgap
    let U' := (U \ Q).filter fun v => x < hi v ∧ lo v < y
    let R' := (S ∩ nb G Q).filter fun v => x < lo v ∧ hi v < y
    have hUQ : ∀ v, v ∈ U \ Q ↔ v ∈ S := by
      intro v
      rw [mem_sdiff, mem_placed, mem_rest]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by by_contra h3; exact h2 ⟨h1, by omega⟩, by
          by_contra h3; exact h2 ⟨h1, by omega⟩, fun h3 => h2 ⟨h1, Or.inr (Or.inr h3)⟩⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, fun h5 => ?_⟩
        rcases h5.2 with h6 | h6 | h6
        · omega
        · omega
        · exact h4 h6
    have hfill := ih x y w' U' R' (by omega) (fun v hv => by
        have := (mem_filter.1 hv).2; omega) hr' (by
        intro i hi1 hi2
        have key : ∀ j, x < j → j < y → (∀ v, x < hi v → lo v < y → lo v ≤ i → i ≤ hi v →
            lo v ≤ j ∧ j ≤ hi v) → (bag lo hi U' i).card ≤ w' := by
          intro j hj1 hj2 hj
          refine (card_le_card fun v hv => ?_).trans (hw' j hj1 hj2)
          obtain ⟨hv1, hv2, hv3⟩ := mem_bag.1 hv
          obtain ⟨hv1, hv4, hv5⟩ := mem_filter.1 hv1
          exact mem_bag.2 ⟨hv1, hj v hv4 hv5 hv2 hv3⟩
        rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
        · exact key (x + 1) (by omega) hxy' fun v h1 h2 h3 h4 => by omega
        rcases Nat.eq_or_lt_of_le hi2 with rfl | hi2
        · exact key (i - 1) (by omega) (by omega) fun v h1 h2 h3 h4 => by omega
        · exact key i hi1 hi2 fun v h1 h2 h3 h4 => ⟨h3, h4⟩) (hw'w.trans hwm) (by linarith)
    have hrest : rest lo hi U' R' x y = S.filter fun v => κ v = some c := by
      ext v
      rw [mem_rest, mem_filter, mem_filter, mem_filter, hUQ, hκs]
      constructor
      · rintro ⟨⟨h1, -⟩, h2, h3, h4⟩
        have h5 : v ∉ nb G Q := fun h5 => h4 ⟨mem_inter.2 ⟨h1, h5⟩, h2, h3⟩
        have hv := h v
        refine ⟨h1, ?_, ?_⟩
        · rintro (⟨z, hz, h6, h7⟩ | h6)
          · exact hgap z hz ⟨by omega, by omega⟩
          · exact h5 h6
        · obtain ⟨h6, h7⟩ := hpre v h1
          have h8 := hpre_le v x hxX h2
          have h9 := hgap _ h6
          omega
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨h4, h5⟩ := hstrict v h1 h2 h3
        have hv := h v
        refine ⟨⟨h1, by omega, by omega⟩, h4, h5, fun h6 => h2 (Or.inr ?_)⟩
        exact (mem_inter.1 h6.1).2
    rw [hrest] at hfill
    refine hfill.mono_root fun v hv hv' => ?_
    obtain ⟨hv, hvc⟩ := mem_filter.1 hv
    obtain ⟨h1, h2⟩ := (hκs _ _).1 hvc
    obtain ⟨h3, h4⟩ := hstrict v hv h1 h2
    obtain ⟨-, u, hu, huc, huv⟩ := mem_filter.1 hv'
    have h5 := hadj u v huv
    have h6 := hadj v u huv.symm
    refine mem_nb.2 ⟨u, mem_placed.2 ⟨mem_filter.2 ⟨(hUQ u).2 hu, by omega, by omega⟩, ?_⟩, huv⟩
    by_cases h7 : x < lo u ∧ hi u < y
    · refine Or.inr (Or.inr (mem_filter.2 ⟨mem_inter.2 ⟨hu, ?_⟩, h7⟩))
      refine ((hκn u).1 huc).resolve_left ?_
      rintro ⟨z, hz, h8, h9⟩
      exact hgap z hz ⟨by omega, by omega⟩
    · omega

end TreePartitionsPathwidth
