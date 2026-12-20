import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Order.Zorn
import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Erdős–Galvin–Hajnal Problem 8/D: the repeated-pair configuration `T₆`

Formalization of the repository result `results/erdos-galvin-hajnal-repeated-pair-partition`.

* **Part 1 (positive direction).** `positive_direction` / `pairRainbow_implies_arrowT6`: if every
  two-bounded coloring of `[ω₁]²` has an uncountable rainbow set (the consistent
  Todorčević / Abraham–Cummings–Smyth rainbow relation, entering only as the explicit hypothesis
  `PairRainbow Omega1`), then every triple system on `ω₁` with no uncountable independent set
  contains `T₆ = {abc, abd, cde, aef}`, i.e. `ℵ₁ → (ℵ₁, T₆)³`.
* **Part 2 (combinatorial core of the negative forcing), as plain poset theorems.** The poset
  `Cond` of finite canonical `T₅`/`T₆`-free triple systems ordered by induced extension;
  free amalgamation of a thinned finite family (`Amalgam.union`, `Amalgam.union_extends`);
  the marked-triple density step (`Amalgam.marked_triple`); the Δ-system lemma
  (`delta_system`); thinning (`exists_thinned`); the Knaster property and ccc
  (`omega1_knaster`, `omega1_ccc`); and the uncountable density statement (`omega1_density`).

Forcing metatheory (generic extensions, preservation of `ω₁` and CH) and the independence
conclusion are not formalized.
-/

open Set Finset Cardinal

namespace EGHRepeatedPairPartition

universe u

section Basic

variable {V : Type u} [DecidableEq V]

/-- A triple system is a family of three-element subsets. -/
def IsTripleSystem (H : Set (Finset V)) : Prop := ∀ t ∈ H, t.card = 3

/-- `X` is independent in `H` when it contains no triple of `H`. -/
def IsIndependent (H : Set (Finset V)) (X : Set V) : Prop := ∀ t ∈ H, ¬ ((t : Set V) ⊆ X)

/-- `H` contains (not necessarily induced) a copy of
`T₆ = {abc, abd, cde, aef}` on six distinct vertices. -/
def ContainsT6 (H : Set (Finset V)) : Prop :=
  ∃ a b c d e f : V, [a, b, c, d, e, f].Nodup ∧
    ({a, b, c} : Finset V) ∈ H ∧ ({a, b, d} : Finset V) ∈ H ∧
    ({c, d, e} : Finset V) ∈ H ∧ ({a, e, f} : Finset V) ∈ H

/-- `H` contains (not necessarily induced) a copy of the Pasch configuration
`T₅ = {ABC, CDE, AEF, BDF}` on six distinct vertices. -/
def ContainsT5 (H : Set (Finset V)) : Prop :=
  ∃ a b c d e f : V, [a, b, c, d, e, f].Nodup ∧
    ({a, b, c} : Finset V) ∈ H ∧ ({c, d, e} : Finset V) ∈ H ∧
    ({a, e, f} : Finset V) ∈ H ∧ ({b, d, f} : Finset V) ∈ H

/-- A coloring of pairs (values on non-pairs are irrelevant) is two-bounded when every
color is used on at most two pairs. -/
def TwoBounded {κ : Type*} (c : Finset V → κ) : Prop :=
  ∀ p q r : Finset V, p.card = 2 → q.card = 2 → r.card = 2 →
    c p = c q → c p = c r → p = q ∨ p = r ∨ q = r

/-- `X` is rainbow for the pair coloring `c`: distinct pairs inside `X` get distinct colors. -/
def IsRainbow {κ : Type*} (c : Finset V → κ) (X : Set V) : Prop :=
  ∀ p q : Finset V, p.card = 2 → q.card = 2 → (p : Set V) ⊆ X → (q : Set V) ⊆ X →
    c p = c q → p = q

/-- The pair-rainbow relation for `V`: every two-bounded coloring of `[V]²` has an
uncountable rainbow subset. -/
def PairRainbow (V : Type u) [DecidableEq V] : Prop :=
  ∀ (κ : Type u) (c : Finset V → κ), TwoBounded c → ∃ X : Set V, ¬ X.Countable ∧ IsRainbow c X

end Basic

/-! ## Part 1: the positive direction under the pair-rainbow relation -/

section Positive

variable {V : Type u} [LinearOrder V]

omit [LinearOrder V] in
lemma nodup6 {a b c d e f : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e) (h5 : a ≠ f)
    (h6 : b ≠ c) (h7 : b ≠ d) (h8 : b ≠ e) (h9 : b ≠ f) (h10 : c ≠ d) (h11 : c ≠ e)
    (h12 : c ≠ f) (h13 : d ≠ e) (h14 : d ≠ f) (h15 : e ≠ f) : [a, b, c, d, e, f].Nodup := by
  simp [*]

/-- The common-completion set `Z(a; b, f) = {z ∉ {a,b,f} : abz, afz ∈ H}`. -/
def Z (H : Set (Finset V)) (a b f : V) : Set V :=
  {z | z ≠ a ∧ z ≠ b ∧ z ≠ f ∧ ({a, b, z} : Finset V) ∈ H ∧ ({a, z, f} : Finset V) ∈ H}

/-- If some `Z(a; b, f)` is uncountable, it is not independent and a triple `cde` inside it
produces a copy of `T₆`. -/
lemma Z_countable {H : Set (Finset V)} (hH : IsTripleSystem H)
    (hind : ∀ X, IsIndependent H X → X.Countable) (hT6 : ¬ ContainsT6 H)
    {a b f : V} (hab : a ≠ b) (haf : a ≠ f) (hbf : b ≠ f) : (Z H a b f).Countable := by
  by_contra hZ
  have hni : ¬ IsIndependent H (Z H a b f) := fun h => hZ (hind _ h)
  simp only [IsIndependent, not_forall, not_not] at hni
  obtain ⟨t, htH, htZ⟩ := hni
  obtain ⟨c, d, e, hcd, hce, hde, rfl⟩ := Finset.card_eq_three.1 (hH t htH)
  have hc : c ∈ Z H a b f := htZ (by simp)
  have hd : d ∈ Z H a b f := htZ (by simp)
  have he : e ∈ Z H a b f := htZ (by simp)
  obtain ⟨hca, hcb, hcf, hc1, -⟩ := hc
  obtain ⟨hda, hdb, hdf, hd1, -⟩ := hd
  obtain ⟨hea, heb, hef, -, he2⟩ := he
  exact hT6 ⟨a, b, c, d, e, f,
    nodup6 hab hca.symm hda.symm hea.symm haf hcb.symm hdb.symm heb.symm hbf hcd hce hcf hde
      hdf hef, hc1, hd1, htH, he2⟩

/-- The closure property: within `S`, the lower link of every vertex is a matching. -/
def Good (H : Set (Finset V)) (S : Set V) : Prop :=
  ∀ z ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ f ∈ S, a < z → b < z → f < z → a ≠ b → a ≠ f → b ≠ f →
    z ∉ Z H a b f

/-- The closure step: an uncountable set on which every lower link is a matching. -/
lemma exists_good_uncountable {H : Set (Finset V)} (hseg : ∀ b : V, (Iic b).Countable)
    (hunc : ¬ (univ : Set V).Countable)
    (hZ : ∀ a b f : V, a ≠ b → a ≠ f → b ≠ f → (Z H a b f).Countable) :
    ∃ M : Set V, Good H M ∧ ¬ M.Countable := by
  obtain ⟨M, hM⟩ := zorn_subset {S | Good H S} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    have merge : ∀ s₁ ∈ c, ∀ s₂ ∈ c, ∃ s ∈ c, s₁ ⊆ s ∧ s₂ ⊆ s := by
      intro s₁ h₁ s₂ h₂
      rcases hchain.total h₁ h₂ with h | h
      · exact ⟨s₂, h₂, h, le_rfl⟩
      · exact ⟨s₁, h₁, le_rfl, h⟩
    intro z hz a ha b hb f hf
    obtain ⟨s₁, h₁, hz₁⟩ := hz
    obtain ⟨s₂, h₂, ha₂⟩ := ha
    obtain ⟨s₃, h₃, hb₃⟩ := hb
    obtain ⟨s₄, h₄, hf₄⟩ := hf
    obtain ⟨s₅, h₅, h15, h25⟩ := merge s₁ h₁ s₂ h₂
    obtain ⟨s₆, h₆, h36, h46⟩ := merge s₃ h₃ s₄ h₄
    obtain ⟨s, hs, h5s, h6s⟩ := merge s₅ h₅ s₆ h₆
    exact hc hs z (h5s (h15 hz₁)) a (h5s (h25 ha₂)) b (h6s (h36 hb₃)) f (h6s (h46 hf₄)))
  refine ⟨M, hM.prop, fun hMc => ?_⟩
  set B : Set V := ⋃ a ∈ M, ⋃ b ∈ M, ⋃ f ∈ M, {z | a ≠ b ∧ a ≠ f ∧ b ≠ f ∧ z ∈ Z H a b f}
    with hBdef
  have hB : B.Countable := by
    refine hMc.biUnion fun a _ => hMc.biUnion fun b _ => hMc.biUnion fun f _ => ?_
    by_cases h : a ≠ b ∧ a ≠ f ∧ b ≠ f
    · exact (hZ a b f h.1 h.2.1 h.2.2).mono (fun z hz => hz.2.2.2)
    · exact countable_empty.mono (fun z hz => h ⟨hz.1, hz.2.1, hz.2.2.1⟩)
  have hU : (B ∪ ⋃ m ∈ M, Iic m).Countable := hB.union (hMc.biUnion fun m _ => hseg m)
  obtain ⟨z, hz⟩ : ∃ z, z ∉ B ∪ ⋃ m ∈ M, Iic m := by
    by_contra h
    push Not at h
    exact hunc (hU.mono fun x _ => h x)
  have hzM : ∀ m ∈ M, m < z := fun m hm =>
    lt_of_not_ge (fun hle => hz (Or.inr (mem_biUnion hm hle)))
  have inM : ∀ {x w : V}, x ∈ insert z M → w ∈ M → x < w → x ∈ M := by
    intro x w hx hw hxw
    rcases hx with rfl | hx
    · exact absurd (lt_trans hxw (hzM w hw)) (lt_irrefl _)
    · exact hx
  have hgood : Good H (insert z M) := by
    intro w hw a ha b hb f hf haw hbw hfw hab haf hbf
    rcases hw with rfl | hwM
    · have ha' : a ∈ M := ha.resolve_left (ne_of_lt haw)
      have hb' : b ∈ M := hb.resolve_left (ne_of_lt hbw)
      have hf' : f ∈ M := hf.resolve_left (ne_of_lt hfw)
      intro hwZ
      apply hz
      left
      simp only [hBdef, mem_iUnion]
      exact ⟨a, ha', b, hb', f, hf', hab, haf, hbf, hwZ⟩
    · exact hM.prop w hwM a (inM ha hwM haw) b (inM hb hwM hbw) f (inM hf hwM hfw)
        haw hbw hfw hab haf hbf
  have hzin : z ∈ M := hM.2 hgood (subset_insert z M) (Set.mem_insert z M)
  exact lt_irrefl z (hzM z hzin)

/-- The pair coloring: a pair inside a triple `t ⊆ M` of `H` that contains the apex (largest
vertex) of `t` gets color `t`; every other pair gets its own color. -/
noncomputable def col (H : Set (Finset V)) (M : Set V) (q : Finset V) : Finset V := by
  classical
  exact if h : ∃ t ∈ H, (t : Set V) ⊆ M ∧ q ⊆ t ∧ ∃ z ∈ q, ∀ y ∈ t, y ≤ z then h.choose else q

lemma col_pos {H : Set (Finset V)} {M : Set V} {q : Finset V}
    (h : ∃ t ∈ H, (t : Set V) ⊆ M ∧ q ⊆ t ∧ ∃ z ∈ q, ∀ y ∈ t, y ≤ z) :
    col H M q ∈ H ∧ ((col H M q : Set V) ⊆ M) ∧ q ⊆ col H M q ∧
      ∃ z ∈ q, ∀ y ∈ col H M q, y ≤ z := by
  classical
  have : col H M q = h.choose := by simp [col, h]
  rw [this]
  exact h.choose_spec

lemma col_neg {H : Set (Finset V)} {M : Set V} {q : Finset V}
    (h : ¬ ∃ t ∈ H, (t : Set V) ⊆ M ∧ q ⊆ t ∧ ∃ z ∈ q, ∀ y ∈ t, y ≤ z) : col H M q = q := by
  classical
  simp [col, h]

/-- In a three-element set, at most two two-element subsets contain a fixed element. -/
lemma three_pairs {t p q r : Finset V} {z : V} (ht : t.card = 3)
    (hp : p.card = 2) (hq : q.card = 2) (hr : r.card = 2) (hpt : p ⊆ t) (hqt : q ⊆ t)
    (hrt : r ⊆ t) (hzp : z ∈ p) (hzq : z ∈ q) (hzr : z ∈ r) : p = q ∨ p = r ∨ q = r := by
  have hz : z ∈ t := hpt hzp
  have hte : (t.erase z).card = 2 := by rw [card_erase_of_mem hz, ht]
  obtain ⟨α, β, hαβ, hαβe⟩ := card_eq_two.1 hte
  have key : ∀ s : Finset V, s.card = 2 → s ⊆ t → z ∈ s → s = {z, α} ∨ s = {z, β} := by
    intro s hs hst hzs
    have h1 : (s.erase z).card = 1 := by rw [card_erase_of_mem hzs, hs]
    obtain ⟨x, hx⟩ := card_eq_one.1 h1
    have hxs : x ∈ s.erase z := by rw [hx]; exact mem_singleton_self x
    have hxt : x ∈ t.erase z := mem_erase.2 ⟨(mem_erase.1 hxs).1, hst (mem_erase.1 hxs).2⟩
    have hseq : s = {z, x} := by rw [← hx, insert_erase hzs]
    rw [hαβe] at hxt
    rcases Finset.mem_insert.1 hxt with rfl | hxt
    · exact Or.inl hseq
    · rw [Finset.mem_singleton] at hxt
      subst hxt
      exact Or.inr hseq
  rcases key p hp hpt hzp with rfl | rfl <;> rcases key q hq hqt hzq with rfl | rfl <;>
    rcases key r hr hrt hzr with rfl | rfl <;> simp

lemma col_twoBounded {H : Set (Finset V)} (hH : IsTripleSystem H) (M : Set V) :
    TwoBounded (col H M) := by
  intro p q r hp hq hr hpq hpr
  by_cases h : ∃ t ∈ H, (t : Set V) ⊆ M ∧ p ⊆ t ∧ ∃ z ∈ p, ∀ y ∈ t, y ≤ z
  · obtain ⟨htH, -, hpt, zp, hzp, hzpmax⟩ := col_pos h
    have htc : (col H M p).card = 3 := hH _ htH
    have side : ∀ s : Finset V, s.card = 2 → col H M p = col H M s →
        s ⊆ col H M p ∧ ∃ z ∈ s, ∀ y ∈ col H M p, y ≤ z := by
      intro s hs hps
      by_cases hs' : ∃ t ∈ H, (t : Set V) ⊆ M ∧ s ⊆ t ∧ ∃ z ∈ s, ∀ y ∈ t, y ≤ z
      · obtain ⟨-, -, hst, zs, hzs, hzsmax⟩ := col_pos hs'
        rw [hps]
        exact ⟨hst, zs, hzs, hzsmax⟩
      · rw [col_neg hs'] at hps
        rw [hps] at htc
        omega
    obtain ⟨hqt, zq, hzq, hzqmax⟩ := side q hq hpq
    obtain ⟨hrt, zr, hzr, hzrmax⟩ := side r hr hpr
    have e1 : zq = zp := le_antisymm (hzpmax _ (hqt hzq)) (hzqmax _ (hpt hzp))
    have e2 : zr = zp := le_antisymm (hzpmax _ (hrt hzr)) (hzrmax _ (hpt hzp))
    subst e1 e2
    exact three_pairs htc hp hq hr hpt hqt hrt hzp hzq hzr
  · rw [col_neg h] at hpq hpr
    have other : ∀ s : Finset V, s.card = 2 → p = col H M s → p = s := by
      intro s hs hps
      by_cases hs' : ∃ t ∈ H, (t : Set V) ⊆ M ∧ s ⊆ t ∧ ∃ z ∈ s, ∀ y ∈ t, y ≤ z
      · obtain ⟨htH, -⟩ := col_pos hs'
        have := hH _ htH
        rw [← hps] at this
        omega
      · rwa [col_neg hs'] at hps
    exact Or.inl (other q hq hpq)

/-- A three-element set containing two distinct points `x, z` is `{x, z, w}`. -/
lemma eq_triple_of_mem {t : Finset V} (ht : t.card = 3) {x z : V} (hx : x ∈ t) (hz : z ∈ t)
    (hxz : x ≠ z) : ∃ w, w ≠ x ∧ w ≠ z ∧ t = {x, z, w} := by
  have hz' : z ∈ t.erase x := mem_erase.2 ⟨hxz.symm, hz⟩
  have h1 : ((t.erase x).erase z).card = 1 := by
    rw [card_erase_of_mem hz', card_erase_of_mem hx, ht]
  obtain ⟨w, hw⟩ := card_eq_one.1 h1
  have hwm : w ∈ (t.erase x).erase z := by rw [hw]; exact mem_singleton_self w
  refine ⟨w, (mem_erase.1 (mem_erase.1 hwm).2).1, (mem_erase.1 hwm).1, ?_⟩
  rw [← hw, insert_erase hz', insert_erase hx]

/-- In a good set, a pair containing the apex lies in at most one triple with that apex. -/
lemma uniq_apex {H : Set (Finset V)} (hH : IsTripleSystem H) {M : Set V} (hM : Good H M)
    {t t' : Finset V} (ht : t ∈ H) (ht' : t' ∈ H) (htM : (t : Set V) ⊆ M)
    (ht'M : (t' : Set V) ⊆ M) {x z : V} (hxt : x ∈ t) (hzt : z ∈ t) (hxt' : x ∈ t')
    (hzt' : z ∈ t') (hxz : x ≠ z) (hmax : ∀ y ∈ t, y ≤ z) (hmax' : ∀ y ∈ t', y ≤ z) :
    t = t' := by
  obtain ⟨w, hwx, hwz, rfl⟩ := eq_triple_of_mem (hH t ht) hxt hzt hxz
  obtain ⟨w', hw'x, hw'z, rfl⟩ := eq_triple_of_mem (hH t' ht') hxt' hzt' hxz
  by_cases hww : w = w'
  · rw [hww]
  exfalso
  have hxlt : x < z := lt_of_le_of_ne (hmax x (by simp)) hxz
  have hwlt : w < z := lt_of_le_of_ne (hmax w (by simp)) hwz
  have hw'lt : w' < z := lt_of_le_of_ne (hmax' w' (by simp)) hw'z
  refine hM z (htM (by simp)) x (htM (by simp)) w (htM (by simp)) w' (ht'M (by simp))
    hxlt hwlt hw'lt hwx.symm hw'x.symm hww ⟨hxlt.ne', hwlt.ne', hw'lt.ne', ?_, ?_⟩
  · have : ({x, w, z} : Finset V) = {x, z, w} := by ext; simp; tauto
    rw [this]; exact ht
  · exact ht'

lemma col_eq_of_apex {H : Set (Finset V)} (hH : IsTripleSystem H) {M : Set V} (hM : Good H M)
    {t : Finset V} (ht : t ∈ H) (htM : (t : Set V) ⊆ M) {x z : V} (hxt : x ∈ t) (hzt : z ∈ t)
    (hxz : x ≠ z) (hmax : ∀ y ∈ t, y ≤ z) : col H M {x, z} = t := by
  have hex : ∃ t ∈ H, (t : Set V) ⊆ M ∧ ({x, z} : Finset V) ⊆ t ∧
      ∃ z' ∈ ({x, z} : Finset V), ∀ y ∈ t, y ≤ z' := by
    refine ⟨t, ht, htM, ?_, z, by simp, hmax⟩
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  obtain ⟨h1, h2, h3, z', hz', hz'max⟩ := col_pos hex
  have hxlt : x < z := lt_of_le_of_ne (hmax x hxt) hxz
  have hz'z : z' = z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · exact absurd (hz'max z (h3 (by simp))) (not_le.2 hxlt)
    · rfl
  subst hz'z
  exact (uniq_apex hH hM ht h1 htM h2 hxt hzt (h3 (by simp)) (h3 (by simp)) hxz hmax hz'max).symm

/-- Rainbow implies independent: within a good set, the two apex pairs of a triple share a
color. -/
lemma indep_of_rainbow {H : Set (Finset V)} (hH : IsTripleSystem H) {M Y : Set V}
    (hM : Good H M) (hYM : Y ⊆ M)
    (hrb : ∀ x ∈ Y, ∀ w ∈ Y, ∀ z ∈ Y, x ≠ z → w ≠ z →
      col H M {x, z} = col H M {w, z} → x = w) : IsIndependent H Y := by
  intro t ht htY
  have htc := hH t ht
  have hne : t.Nonempty := by rw [← card_pos, htc]; omega
  set z := t.max' hne with hzdef
  have hzt : z ∈ t := max'_mem t hne
  have hmax : ∀ y ∈ t, y ≤ z := fun y hy => le_max' t y hy
  have h2 : (t.erase z).card = 2 := by rw [card_erase_of_mem hzt, htc]
  obtain ⟨x, w, hxw, hxwe⟩ := card_eq_two.1 h2
  have hx : x ∈ t.erase z := by rw [hxwe]; simp
  have hw : w ∈ t.erase z := by rw [hxwe]; simp
  have htM : (t : Set V) ⊆ M := htY.trans hYM
  have e1 := col_eq_of_apex hH hM ht htM (mem_erase.1 hx).2 hzt (mem_erase.1 hx).1 hmax
  have e2 := col_eq_of_apex hH hM ht htM (mem_erase.1 hw).2 hzt (mem_erase.1 hw).1 hmax
  exact hxw (hrb x (htY (mem_erase.1 hx).2) w (htY (mem_erase.1 hw).2) z (htY hzt)
    (mem_erase.1 hx).1 (mem_erase.1 hw).1 (e1.trans e2.symm))

/-- **Positive direction, abstract form.** Let `V` be linearly ordered, uncountable, with all
initial segments `Iic b` countable, and such that every uncountable subset is equinumerous
with `V`. If `V` satisfies the pair-rainbow relation, then every triple system on `V` with no
uncountable independent set contains `T₆`. -/
theorem positive_abstract (hseg : ∀ b : V, (Iic b).Countable)
    (hunc : ¬ (univ : Set V).Countable) (hequiv : ∀ S : Set V, ¬ S.Countable → Nonempty (V ≃ S))
    (hR : PairRainbow V) (H : Set (Finset V)) (hH : IsTripleSystem H)
    (hind : ∀ X : Set V, IsIndependent H X → X.Countable) : ContainsT6 H := by
  by_contra hT6
  obtain ⟨M, hM, hMunc⟩ := exists_good_uncountable hseg hunc
    (fun a b f hab haf hbf => Z_countable hH hind hT6 hab haf hbf)
  obtain ⟨e⟩ := hequiv M hMunc
  let g : V ↪ V := ⟨fun v => (e v : V), fun x y h => e.injective (Subtype.ext h)⟩
  let c' : Finset V → Finset V := fun p => col H M (p.map g)
  have hc' : TwoBounded c' := by
    intro p q r hp hq hr hpq hpr
    rcases col_twoBounded hH M (p.map g) (q.map g) (r.map g) (by simpa using hp)
      (by simpa using hq) (by simpa using hr) hpq hpr with h | h | h
    · exact Or.inl (Finset.map_inj.1 h)
    · exact Or.inr (Or.inl (Finset.map_inj.1 h))
    · exact Or.inr (Or.inr (Finset.map_inj.1 h))
  obtain ⟨X, hXunc, hXrb⟩ := hR (Finset V) c' hc'
  set Y := g '' X with hYdef
  have hYM : Y ⊆ M := by
    rintro _ ⟨v, -, rfl⟩
    exact (e v).2
  have hYunc : ¬ Y.Countable := fun hY =>
    hXunc ((hY.preimage g.injective).mono (subset_preimage_image g X))
  have hYind : IsIndependent H Y := by
    refine indep_of_rainbow hH hM hYM ?_
    rintro _ ⟨x0, hx0, rfl⟩ _ ⟨w0, hw0, rfl⟩ _ ⟨z0, hz0, rfl⟩ hxz hwz hcol
    have hxz0 : x0 ≠ z0 := fun h => hxz (by rw [h])
    have hwz0 : w0 ≠ z0 := fun h => hwz (by rw [h])
    have key := hXrb {x0, z0} {w0, z0} (card_pair hxz0) (card_pair hwz0)
      (by intro y hy; simp only [coe_insert, coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hy; rcases hy with rfl | rfl <;> assumption)
      (by intro y hy; simp only [coe_insert, coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hy; rcases hy with rfl | rfl <;> assumption)
      (by simpa [c'] using hcol)
    have : x0 ∈ ({w0, z0} : Finset V) := by rw [← key]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · rw [h]
    · exact absurd h hxz0
  exact hYunc (hind Y hYind)

end Positive

/-! ### Specialization to `ω₁` -/

section Omega1

open Ordinal

/-- `ω₁`, as the set of countable ordinals. -/
abbrev Omega1 : Type 1 := Set.Iio (ω₁ : Ordinal.{0})

/-- The partition arrow `ℵ₁ → (ℵ₁, T₆)³` on `ω₁`: every triple system on `ω₁` has an uncountable
independent set or contains a copy of `T₆`. -/
def ArrowT6 : Prop :=
  ∀ H : Set (Finset Omega1), IsTripleSystem H →
    (∃ X : Set Omega1, ¬ X.Countable ∧ IsIndependent H X) ∨ ContainsT6 H

lemma omega1_mk : #Omega1 = ℵ₁ := by
  simp [Omega1, mk_Iio_ordinal, card_omega]

lemma omega1_seg (b : Omega1) : (Iic b).Countable := by
  have h : (Iic (b : Ordinal.{0})).Countable := by
    rw [← Set.Iio_insert]
    exact (countable_Iio_of_lt_omega_one b.2).insert _
  exact (h.preimage Subtype.val_injective).mono (fun x hx => hx)

lemma omega1_unc : ¬ (univ : Set Omega1).Countable := by
  rw [countable_univ_iff, ← mk_le_aleph0_iff, omega1_mk]
  exact not_le.2 aleph0_lt_aleph_one

lemma omega1_equiv (S : Set Omega1) (hS : ¬ S.Countable) : Nonempty (Omega1 ≃ S) := by
  rw [← Cardinal.eq]
  refine le_antisymm ?_ (mk_set_le S)
  rw [omega1_mk, aleph_one_le_iff, lt_iff_not_ge, le_aleph0_iff_set_countable]
  exact hS

/-- **Part 1, positive direction (Problem 8/D under the rainbow relation).** If every
two-bounded coloring of `[ω₁]²` has an uncountable rainbow set, then every triple system on
`ω₁` without an uncountable independent set contains `T₆ = {abc, abd, cde, aef}`. -/
theorem positive_direction (hR : PairRainbow Omega1) (H : Set (Finset Omega1))
    (hH : IsTripleSystem H) (hind : ∀ X : Set Omega1, IsIndependent H X → X.Countable) :
    ContainsT6 H := by
  convert positive_abstract omega1_seg omega1_unc omega1_equiv hR H hH hind

/-- **Part 1, arrow form.** The pair-rainbow relation on `ω₁` implies
`ℵ₁ → (ℵ₁, T₆)³`. -/
theorem pairRainbow_implies_arrowT6 (hR : PairRainbow Omega1) : ArrowT6 := by
  intro H hH
  by_cases h : ∃ X : Set Omega1, ¬ X.Countable ∧ IsIndependent H X
  · exact Or.inl h
  · right
    push Not at h
    exact positive_direction hR H hH (fun X hX => by
      by_contra hc
      exact h X hc hX)

end Omega1

/-! ## Part 2: the combinatorial core of the negative forcing -/

section Forcing

variable {V : Type u} [LinearOrder V]

/-- The distinctness tactic for six-element lists, from pairwise inequalities in context. -/
macro "nd_tac" : tactic =>
  `(tactic| (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, or_false, not_false_eq_true, and_true]; (repeat' constructor); (all_goals first | assumption | exact Ne.symm ‹_›)))

omit [LinearOrder V] in
lemma nodup6_elim {a b c d e f : V} (h : [a, b, c, d, e, f].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ c ≠ d ∧
      c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    or_false, and_true] at h
  tauto

/-- The canonical property: if two distinct triples share a pair `{a, b}`, then `a` and `b`
lie below the remaining vertex of each triple, i.e. the shared pair is the set of the two least
vertices of each triple. -/
def Canonical (H : Set (Finset V)) : Prop :=
  ∀ t ∈ H, ∀ t' ∈ H, t ≠ t' → ∀ a b : V, a ∈ t → a ∈ t' → b ∈ t → b ∈ t' → a ≠ b →
    ∀ c ∈ t, c ≠ a → c ≠ b → a < c ∧ b < c

/-- A forcing condition: a finite vertex set `D` (of countable ordinals in the application)
with a triple system on `D` that is canonical and omits `T₅` and `T₆`. -/
structure IsCond (D : Finset V) (H : Set (Finset V)) : Prop where
  sub : ∀ t ∈ H, t ⊆ D
  card : IsTripleSystem H
  canon : Canonical H
  noT5 : ¬ ContainsT5 H
  noT6 : ¬ ContainsT6 H

variable (V) in
/-- The forcing poset of finite canonical `T₅`/`T₆`-free triple systems. -/
structure Cond where
  D : Finset V
  H : Set (Finset V)
  isCond : IsCond D H

/-- `q ≤ p`: `q` is an induced extension of `p`. -/
def Extends (q p : Cond V) : Prop :=
  p.D ⊆ q.D ∧ ∀ t : Finset V, t ⊆ p.D → (t ∈ q.H ↔ t ∈ p.H)

lemma Extends.refl (p : Cond V) : Extends p p := ⟨subset_rfl, fun _ _ => Iff.rfl⟩

lemma Extends.trans {r q p : Cond V} (h₁ : Extends r q) (h₂ : Extends q p) : Extends r p :=
  ⟨h₂.1.trans h₁.1, fun t ht => (h₁.2 t (ht.trans h₂.1)).trans (h₂.2 t ht)⟩

/-- Two conditions are compatible when they have a common extension. -/
def Compatible (p q : Cond V) : Prop := ∃ r : Cond V, Extends r p ∧ Extends r q

lemma mem_triple_cases {t : Finset V} (ht : t.card = 3) {a b c y : V} (ha : a ∈ t) (hb : b ∈ t)
    (hc : c ∈ t) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hy : y ∈ t) :
    y = a ∨ y = b ∨ y = c := by
  obtain ⟨w, -, -, rfl⟩ := eq_triple_of_mem ht ha hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hy
  rcases hc with h | h | h
  · exact absurd h hca
  · exact absurd h hcb
  · subst h; exact hy

/-- A thinned finite family of conditions over a common root `R`: pairwise intersections of
supports are `R`, petals lie above the root, and for all `i, j` there is a map `ψ i j` from the
support of `P i` to that of `P j`, injective, fixing the root, and carrying triples to triples.
(An order isomorphism over `R` that is an isomorphism of triple systems is such a map.) -/
structure Amalgam {ι : Type*} (P : ι → Cond V) (R : Finset V) (ψ : ι → ι → V → V) : Prop where
  root_sub : ∀ i, R ⊆ (P i).D
  inter : ∀ i j, i ≠ j → ∀ x ∈ (P i).D, x ∈ (P j).D → x ∈ R
  above : ∀ i, ∀ r ∈ R, ∀ x ∈ (P i).D, x ∉ R → r < x
  maps : ∀ i j, ∀ x ∈ (P i).D, ψ i j x ∈ (P j).D
  inj : ∀ i j, Set.InjOn (ψ i j) ((P i).D : Set V)
  fix : ∀ i j, ∀ r ∈ R, ψ i j r = r
  hom : ∀ i j, ∀ t ∈ (P i).H, t.image (ψ i j) ∈ (P j).H

namespace Amalgam

variable {ι : Type*} {P : ι → Cond V} {R : Finset V} {ψ : ι → ι → V → V}

/-- The triples of the free union. -/
def UH (P : ι → Cond V) : Set (Finset V) := {t | ∃ i, t ∈ (P i).H}

lemma nonroot (A : Amalgam P R ψ) {i j : ι} {x : V} (hx : x ∈ (P i).D) (hxR : x ∉ R) :
    ψ i j x ∉ R := by
  intro h
  have h1 : ψ i j (ψ i j x) = ψ i j x := A.fix i j _ h
  have h2 : ψ i j x ∈ (P i).D := A.root_sub i h
  exact hxR (A.inj i j h2 hx h1 ▸ h)

lemma image3 (f : V → V) (a b c : V) :
    ({a, b, c} : Finset V).image f = {f a, f b, f c} := by
  simp [Finset.image_insert, Finset.image_singleton]

lemma sub_of_mem {i : ι} {t : Finset V} (h : t ∈ (P i).H) : t ⊆ (P i).D :=
  (P i).isCond.sub t h

lemma mem_of_sub (A : Amalgam P R ψ) {i : ι} {t : Finset V} (ht : t ∈ UH P)
    (hsub : t ⊆ (P i).D) : t ∈ (P i).H := by
  classical
  obtain ⟨j, hj⟩ := ht
  by_cases hji : j = i
  · subst hji; exact hj
  have hR : ∀ x ∈ t, x ∈ R := fun x hx => A.inter j i hji x (sub_of_mem hj hx) (hsub hx)
  have := A.hom j i t hj
  have heq : t.image (ψ j i) = t := by
    rw [Finset.image_congr (g := id) (fun x hx => A.fix j i x (hR x hx)), Finset.image_id]
  rwa [heq] at this

lemma mem_of_petal (A : Amalgam P R ψ) {i : ι} {t : Finset V} (ht : t ∈ UH P) {x : V}
    (hxt : x ∈ t) (hx : x ∈ (P i).D) (hxR : x ∉ R) : t ∈ (P i).H := by
  classical
  obtain ⟨j, hj⟩ := ht
  by_cases hji : j = i
  · subst hji; exact hj
  · exact absurd (A.inter j i hji x (sub_of_mem hj hxt) hx) hxR

lemma canonical (A : Amalgam P R ψ) : Canonical (UH P) := by
  classical
  rintro t ⟨i, hi⟩ t' ⟨j, hj⟩ htt' a b hat hat' hbt hbt' hab c hct hca hcb
  by_cases hij : i = j
  · subst hij
    exact (P i).isCond.canon t hi t' hj htt' a b hat hat' hbt hbt' hab c hct hca hcb
  have haR := A.inter i j hij a (sub_of_mem hi hat) (sub_of_mem hj hat')
  have hbR := A.inter i j hij b (sub_of_mem hi hbt) (sub_of_mem hj hbt')
  by_cases hcR : c ∈ R
  · have htj : t ∈ (P j).H := by
      refine A.mem_of_sub ⟨i, hi⟩ (fun y hy => ?_)
      rcases mem_triple_cases ((P i).isCond.card t hi) hat hbt hct hab hca hcb hy with
        rfl | rfl | rfl
      · exact A.root_sub j haR
      · exact A.root_sub j hbR
      · exact A.root_sub j hcR
    exact (P j).isCond.canon t htj t' hj htt' a b hat hat' hbt hbt' hab c hct hca hcb
  · have hc := sub_of_mem hi hct
    exact ⟨A.above i a haR c hc hcR, A.above i b hbR c hc hcR⟩


end Amalgam

macro "tri_tac" : tactic =>
  `(tactic| (first
    | rfl
    | (ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
        (intro h; rcases h with h | h | h <;> simp only [h, true_or, or_true]))))

omit [LinearOrder V] in
lemma mem_perm {H : Set (Finset V)} {s s' : Finset V} (h : s ∈ H) (e : s = s') : s' ∈ H :=
  e ▸ h

lemma not_mem3 {x a b c : V} (h1 : x ≠ a) (h2 : x ≠ b) (h3 : x ≠ c) :
    x ∉ ({a, b, c} : Finset V) := by
  simp [h1, h2, h3]

lemma sub3 {D : Finset V} {a b c : V} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) :
    ({a, b, c} : Finset V) ⊆ D := by
  simp [Finset.insert_subset_iff, ha, hb, hc]

omit [LinearOrder V] in
lemma ne_of_mem_not_mem {s s' : Finset V} {x : V} (h : x ∈ s) (h' : x ∉ s') : s ≠ s' :=
  fun e => h' (e ▸ h)

namespace Amalgam

variable {ι : Type*} {P : ι → Cond V} {R : Finset V} {ψ : ι → ι → V → V}

/-- The free union omits `T₆` (the repeated-pair configuration). -/
lemma noT6 (A : Amalgam P R ψ) : ¬ ContainsT6 (UH P) := by
  classical
  rintro ⟨a, b, c, d, e, f, hnd, hABC, hABD, hCDE, hAEF⟩
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ :=
    nodup6_elim hnd
  have hcan := A.canonical
  have hne : ({a, b, c} : Finset V) ≠ {a, b, d} :=
    ne_of_mem_not_mem (x := c) (by simp) (not_mem3 hac.symm hbc.symm hcd)
  have h1 := hcan _ hABC _ hABD hne a b (by simp) (by simp) (by simp) (by simp) hab c (by simp)
    hac.symm hbc.symm
  have h2 := hcan _ hABD _ hABC hne.symm a b (by simp) (by simp) (by simp) (by simp) hab d
    (by simp) had.symm hbd.symm
  obtain ⟨i, hi⟩ := hCDE
  have hcD : c ∈ (P i).D := sub_of_mem hi (by simp)
  have hdD : d ∈ (P i).D := sub_of_mem hi (by simp)
  have heD : e ∈ (P i).D := sub_of_mem hi (by simp)
  obtain ⟨j, hj⟩ := hABC
  have key : ∀ y, y ∈ (P j).D → y < c → y ∈ (P i).D := by
    intro y hy hyc
    by_cases hji : j = i
    · subst hji; exact hy
    by_cases hyR : y ∈ R
    · exact A.root_sub i hyR
    · have hcR := A.inter j i hji c (sub_of_mem hj (by simp)) hcD
      exact absurd (A.above j c hcR y hy hyR) (not_lt.2 hyc.le)
  have haD := key a (sub_of_mem hj (by simp)) h1.1
  have hbD := key b (sub_of_mem hj (by simp)) h1.2
  have hABCi : ({a, b, c} : Finset V) ∈ (P i).H := A.mem_of_sub ⟨j, hj⟩ (sub3 haD hbD hcD)
  have hABDi : ({a, b, d} : Finset V) ∈ (P i).H := A.mem_of_sub hABD (sub3 haD hbD hdD)
  obtain ⟨l, hl⟩ := hAEF
  by_cases hfD : f ∈ (P i).D
  · have hAEFi := A.mem_of_sub ⟨l, hl⟩ (sub3 haD heD hfD)
    exact (P i).isCond.noT6 ⟨a, b, c, d, e, f, hnd, hABCi, hABDi, hi, hAEFi⟩
  have hli : l ≠ i := by rintro rfl; exact hfD (sub_of_mem hl (by simp))
  have haR := A.inter l i hli a (sub_of_mem hl (by simp)) haD
  have heR := A.inter l i hli e (sub_of_mem hl (by simp)) heD
  have hfDl : f ∈ (P l).D := sub_of_mem hl (by simp)
  have hfR : f ∉ R := fun h => hfD (A.root_sub i h)
  obtain ⟨f', hf'⟩ : ∃ f', f' = ψ l i f := ⟨_, rfl⟩
  have hf'D : f' ∈ (P i).D := hf' ▸ A.maps l i f hfDl
  have hf'R : f' ∉ R := hf' ▸ A.nonroot hfDl hfR
  have hAEF' : ({a, e, f'} : Finset V) ∈ (P i).H := by
    have := A.hom l i _ hl
    rwa [image3, A.fix l i a haR, A.fix l i e heR, ← hf'] at this
  have hf'a : a ≠ f' := fun h => hf'R (h ▸ haR)
  have hf'e : e ≠ f' := fun h => hf'R (h ▸ heR)
  have hf'b : b ≠ f' := by
    intro hbf'
    rw [← hbf'] at hAEF'
    have hbR : b ∉ R := hbf' ▸ hf'R
    have hne2 : ({a, e, b} : Finset V) ≠ {a, b, c} :=
      ne_of_mem_not_mem (x := e) (by simp) (not_mem3 hae.symm hbe.symm hce.symm)
    have := (P i).isCond.canon _ hAEF' _ hABCi hne2 a b (by simp) (by simp) (by simp) (by simp)
      hab e (by simp) hae.symm hbe.symm
    exact absurd (A.above i e heR b hbD hbR) (not_lt.2 this.2.le)
  have hf'c : c ≠ f' := by
    intro hcf'
    rw [← hcf'] at hAEF'
    have hne2 : ({a, b, c} : Finset V) ≠ {a, e, c} :=
      ne_of_mem_not_mem (x := b) (by simp) (not_mem3 hab.symm hbe hbc)
    have := (P i).isCond.canon _ hABCi _ hAEF' hne2 a c (by simp) (by simp) (by simp) (by simp)
      hac b (by simp) hab.symm hbc
    exact absurd this.2 (not_lt.2 h1.2.le)
  have hf'd : d ≠ f' := by
    intro hdf'
    rw [← hdf'] at hAEF'
    have hne2 : ({a, b, d} : Finset V) ≠ {a, e, d} :=
      ne_of_mem_not_mem (x := b) (by simp) (not_mem3 hab.symm hbe hbd)
    have := (P i).isCond.canon _ hABDi _ hAEF' hne2 a d (by simp) (by simp) (by simp) (by simp)
      had b (by simp) hab.symm hbd
    exact absurd this.2 (not_lt.2 h2.2.le)
  exact (P i).isCond.noT6 ⟨a, b, c, d, e, f', by nd_tac, hABCi, hABDi, hi, hAEF'⟩

/-- The projection step for the Pasch configuration: a copy whose vertex `x` is a petal
vertex and whose two triples through `x` and two triples through the opposite vertex `y`
are as displayed. -/
lemma pasch_core (A : Amalgam P R ψ) {x y r11 r12 r21 r22 : V} {i : ι}
    (hnd : [r11, r12, x, r22, r21, y].Nodup) (hx : x ∈ (P i).D) (hxR : x ∉ R)
    (h1 : ({x, r11, r12} : Finset V) ∈ UH P) (h2 : ({x, r21, r22} : Finset V) ∈ UH P)
    (h3 : ({y, r11, r21} : Finset V) ∈ UH P) (h4 : ({y, r12, r22} : Finset V) ∈ UH P) :
    False := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := nodup6_elim hnd
  have t1 := A.mem_of_petal h1 (by simp) hx hxR
  have t2 := A.mem_of_petal h2 (by simp) hx hxR
  have r11D : r11 ∈ (P i).D := sub_of_mem t1 (by simp)
  have r12D : r12 ∈ (P i).D := sub_of_mem t1 (by simp)
  have r21D : r21 ∈ (P i).D := sub_of_mem t2 (by simp)
  have r22D : r22 ∈ (P i).D := sub_of_mem t2 (by simp)
  by_cases hyD : y ∈ (P i).D
  · have s1 := A.mem_of_sub h3 (sub3 hyD r11D r21D)
    have s2 := A.mem_of_sub h4 (sub3 hyD r12D r22D)
    exact (P i).isCond.noT5 ⟨r11, r12, x, r22, r21, y, hnd, mem_perm t1 (by tri_tac),
      mem_perm t2 (by tri_tac), mem_perm s1 (by tri_tac), mem_perm s2 (by tri_tac)⟩
  obtain ⟨j, hj⟩ := h3
  have hyDj : y ∈ (P j).D := sub_of_mem hj (by simp)
  have hji : j ≠ i := by rintro rfl; exact hyD hyDj
  have hyR : y ∉ R := fun h => hyD (A.root_sub i h)
  have s2 := A.mem_of_petal h4 (by simp) hyDj hyR
  have r11R := A.inter j i hji r11 (sub_of_mem hj (by simp)) r11D
  have r21R := A.inter j i hji r21 (sub_of_mem hj (by simp)) r21D
  have r12R := A.inter j i hji r12 (sub_of_mem s2 (by simp)) r12D
  have r22R := A.inter j i hji r22 (sub_of_mem s2 (by simp)) r22D
  obtain ⟨y', hy'⟩ : ∃ y', y' = ψ j i y := ⟨_, rfl⟩
  have hy'R : y' ∉ R := hy' ▸ A.nonroot hyDj hyR
  have s1' : ({y', r11, r21} : Finset V) ∈ (P i).H := by
    have := A.hom j i _ hj
    rwa [image3, A.fix j i _ r11R, A.fix j i _ r21R, ← hy'] at this
  have s2' : ({y', r12, r22} : Finset V) ∈ (P i).H := by
    have := A.hom j i _ s2
    rwa [image3, A.fix j i _ r12R, A.fix j i _ r22R, ← hy'] at this
  have m1 : r11 ≠ y' := fun h => hy'R (h ▸ r11R)
  have m2 : r12 ≠ y' := fun h => hy'R (h ▸ r12R)
  have m3 : r21 ≠ y' := fun h => hy'R (h ▸ r21R)
  have m4 : r22 ≠ y' := fun h => hy'R (h ▸ r22R)
  by_cases hyx : x = y'
  · subst hyx
    have hne : ({x, r11, r12} : Finset V) ≠ {x, r11, r21} :=
      ne_of_mem_not_mem (x := r12) (by simp) (not_mem3 n6 n1.symm n8)
    have := (P i).isCond.canon _ t1 _ s1' hne x r11 (by simp) (by simp) (by simp) (by simp)
      n2.symm r12 (by simp) n6 n1.symm
    exact absurd (A.above i r12 r12R x hx hxR) (not_lt.2 this.1.le)
  · exact (P i).isCond.noT5 ⟨r11, r12, x, r22, r21, y', by nd_tac, mem_perm t1 (by tri_tac),
      mem_perm t2 (by tri_tac), mem_perm s1' (by tri_tac), mem_perm s2' (by tri_tac)⟩

/-- The free union omits `T₅` (the Pasch configuration). -/
lemma noT5 (A : Amalgam P R ψ) : ¬ ContainsT5 (UH P) := by
  classical
  rintro ⟨a, b, c, d, e, f, hnd, hABC, hCDE, hAEF, hBDF⟩
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ :=
    nodup6_elim hnd
  by_cases hall : a ∈ R ∧ b ∈ R ∧ c ∈ R ∧ d ∈ R ∧ e ∈ R ∧ f ∈ R
  · obtain ⟨ha, hb, hc, hd, he, hf⟩ := hall
    obtain ⟨i, hi⟩ := hABC
    have hs := A.root_sub i
    exact (P i).isCond.noT5 ⟨a, b, c, d, e, f, hnd, hi,
      A.mem_of_sub hCDE (sub3 (hs hc) (hs hd) (hs he)),
      A.mem_of_sub hAEF (sub3 (hs ha) (hs he) (hs hf)),
      A.mem_of_sub hBDF (sub3 (hs hb) (hs hd) (hs hf))⟩
  simp only [not_and_or] at hall
  rcases hall with h | h | h | h | h | h
  · obtain ⟨i, hi⟩ := hABC
    exact A.pasch_core (x := a) (y := d) (r11 := b) (r12 := c) (r21 := f) (r22 := e)
      (by nd_tac) (sub_of_mem hi (by simp)) h ⟨i, hi⟩ (mem_perm hAEF (by tri_tac))
      (mem_perm hBDF (by tri_tac)) (mem_perm hCDE (by tri_tac))
  · obtain ⟨i, hi⟩ := hABC
    exact A.pasch_core (x := b) (y := e) (r11 := a) (r12 := c) (r21 := f) (r22 := d)
      (by nd_tac) (sub_of_mem hi (by simp)) h (mem_perm ⟨i, hi⟩ (by tri_tac))
      (mem_perm hBDF (by tri_tac)) (mem_perm hAEF (by tri_tac)) (mem_perm hCDE (by tri_tac))
  · obtain ⟨i, hi⟩ := hABC
    exact A.pasch_core (x := c) (y := f) (r11 := a) (r12 := b) (r21 := e) (r22 := d)
      hnd (sub_of_mem hi (by simp)) h (mem_perm ⟨i, hi⟩ (by tri_tac))
      (mem_perm hCDE (by tri_tac)) (mem_perm hAEF (by tri_tac)) (mem_perm hBDF (by tri_tac))
  · obtain ⟨i, hi⟩ := hCDE
    exact A.pasch_core (x := d) (y := a) (r11 := c) (r12 := e) (r21 := b) (r22 := f)
      (by nd_tac) (sub_of_mem hi (by simp)) h (mem_perm ⟨i, hi⟩ (by tri_tac))
      (mem_perm hBDF (by tri_tac)) (mem_perm hABC (by tri_tac)) (mem_perm hAEF (by tri_tac))
  · obtain ⟨i, hi⟩ := hCDE
    exact A.pasch_core (x := e) (y := b) (r11 := c) (r12 := d) (r21 := a) (r22 := f)
      (by nd_tac) (sub_of_mem hi (by simp)) h (mem_perm ⟨i, hi⟩ (by tri_tac))
      (mem_perm hAEF (by tri_tac)) (mem_perm hABC (by tri_tac)) (mem_perm hBDF (by tri_tac))
  · obtain ⟨i, hi⟩ := hAEF
    exact A.pasch_core (x := f) (y := c) (r11 := a) (r12 := e) (r21 := b) (r22 := d)
      (by nd_tac) (sub_of_mem hi (by simp)) h (mem_perm ⟨i, hi⟩ (by tri_tac))
      (mem_perm hBDF (by tri_tac)) (mem_perm hABC (by tri_tac)) (mem_perm hCDE (by tri_tac))

/-- The free union of a thinned finite family, as a condition. -/
def union [Fintype ι] (A : Amalgam P R ψ) : Cond V where
  D := Finset.univ.biUnion (fun i => (P i).D)
  H := UH P
  isCond :=
    { sub := by
        rintro t ⟨i, hi⟩ x hx
        exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, sub_of_mem hi hx⟩
      card := by
        rintro t ⟨i, hi⟩
        exact (P i).isCond.card t hi
      canon := A.canonical
      noT5 := A.noT5
      noT6 := A.noT6 }

/-- **Free amalgamation.** The free union of a thinned finite family is a condition (canonical,
omitting `T₅` and `T₆`) that extends every member. -/
theorem union_extends [Fintype ι] (A : Amalgam P R ψ) (i : ι) : Extends A.union (P i) := by
  refine ⟨fun x hx => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩, fun t ht => ⟨?_, ?_⟩⟩
  · intro h; exact A.mem_of_sub h ht
  · intro h; exact ⟨i, h⟩

/-- Any two members of a thinned finite family are compatible. -/
theorem compatible_of_amalgam [Fintype ι] (A : Amalgam P R ψ) (i j : ι) :
    Compatible (P i) (P j) :=
  ⟨A.union, A.union_extends i, A.union_extends j⟩

section Marked

lemma mark_idx (A : Amalgam P R ψ) {m : ι → V} (hmD : ∀ i, m i ∈ (P i).D)
    (hmR : ∀ i, m i ∉ R) {p l : ι} (h : m p ∈ (P l).D) : p = l := by
  by_contra hpl
  exact hmR p (A.inter p l hpl _ (hmD p) h)

/-- An old triple contains at most one mark. -/
lemma old_one_mark (A : Amalgam P R ψ) {m : ι → V} (hmD : ∀ i, m i ∈ (P i).D)
    (hmR : ∀ i, m i ∉ R) {t : Finset V} (ht : t ∈ UH P) {p q : ι} (hp : m p ∈ t)
    (hq : m q ∈ t) : p = q := by
  obtain ⟨l, hl⟩ := ht
  rw [A.mark_idx hmD hmR (sub_of_mem hl hp), A.mark_idx hmD hmR (sub_of_mem hl hq)]

/-- The Pasch step for the marked triple: old triples through three distinct marks, pairwise
meeting at `x, y, z`. -/
lemma core5e (A : Amalgam P R ψ) {m : ι → V} (hmD : ∀ i, m i ∈ (P i).D)
    (hmR : ∀ i, m i ∉ R) (hψm : ∀ i j, ψ i j (m i) = m j) {p q r : ι} {x y z : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hux : m p ≠ x) (hyu : y ≠ m p) (hyx : y ≠ x)
    (hyz : y ≠ z)
    (h1 : ({m p, x, y} : Finset V) ∈ UH P) (h2 : ({m q, x, z} : Finset V) ∈ UH P)
    (h3 : ({m r, y, z} : Finset V) ∈ UH P) : False := by
  have t1 := A.mem_of_petal h1 (by simp) (hmD p) (hmR p)
  have t2 := A.mem_of_petal h2 (by simp) (hmD q) (hmR q)
  have t3 := A.mem_of_petal h3 (by simp) (hmD r) (hmR r)
  have hxR := A.inter q p hpq.symm x (sub_of_mem t2 (by simp)) (sub_of_mem t1 (by simp))
  have hyR := A.inter r p hpr.symm y (sub_of_mem t3 (by simp)) (sub_of_mem t1 (by simp))
  have hzR := A.inter r q hqr.symm z (sub_of_mem t3 (by simp)) (sub_of_mem t2 (by simp))
  have t2' : ({m p, x, z} : Finset V) ∈ (P p).H := by
    have := A.hom q p _ t2
    rwa [image3, hψm, A.fix q p x hxR, A.fix q p z hzR] at this
  have hne : ({m p, x, y} : Finset V) ≠ {m p, x, z} :=
    ne_of_mem_not_mem (x := y) (by simp) (not_mem3 hyu hyx hyz)
  have := (P p).isCond.canon _ t1 _ t2' hne (m p) x (by simp) (by simp) (by simp) (by simp)
    hux y (by simp) hyu hyx
  exact absurd (A.above p y hyR (m p) (hmD p) (hmR p)) (not_lt.2 this.1.le)

/-- `core5e` phrased with marks given as vertices. -/
lemma core5e' (A : Amalgam P R ψ) {m : ι → V} (hmD : ∀ i, m i ∈ (P i).D)
    (hmR : ∀ i, m i ∉ R) (hψm : ∀ i j, ψ i j (m i) = m j) {u v w x y z : V}
    (hu : ∃ p, u = m p) (hv : ∃ q, v = m q) (hw : ∃ r, w = m r) (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hux : u ≠ x) (hyu : y ≠ u) (hyx : y ≠ x) (hyz : y ≠ z)
    (h1 : ({u, x, y} : Finset V) ∈ UH P) (h2 : ({v, x, z} : Finset V) ∈ UH P)
    (h3 : ({w, y, z} : Finset V) ∈ UH P) : False := by
  obtain ⟨p, rfl⟩ := hu
  obtain ⟨q, rfl⟩ := hv
  obtain ⟨r, rfl⟩ := hw
  exact A.core5e hmD hmR hψm (p := p) (q := q) (r := r) (fun h => huv (h ▸ rfl))
    (fun h => huw (h ▸ rfl)) (fun h => hvw (h ▸ rfl)) hux hyu hyx hyz h1 h2 h3

lemma two_marks_old (A : Amalgam P R ψ) {m : ι → V} (hmD : ∀ i, m i ∈ (P i).D)
    (hmR : ∀ i, m i ∉ R) {t : Finset V} (ht : t ∈ UH P) {u v : V} (hu : ∃ p, u = m p)
    (hv : ∃ q, v = m q) (huv : u ≠ v) (hut : u ∈ t) (hvt : v ∈ t) : False := by
  obtain ⟨p, rfl⟩ := hu
  obtain ⟨q, rfl⟩ := hv
  exact huv (A.old_one_mark hmD hmR ht hut hvt ▸ rfl)

lemma old_of_ne {t e : Finset V} (ht : t ∈ UH P ∪ {e}) (hne : t ≠ e) : t ∈ UH P := by
  rcases ht with ht | ht
  · exact ht
  · exact absurd ht hne

omit [LinearOrder V] in
lemma mem_marks [DecidableEq V] {m : ι → V} {i j k : ι} {x : V} (hx : x ∈ ({m i, m j, m k} : Finset V)) : ∃ p, x = m p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h <;> exact ⟨_, h⟩

lemma marked_canonical (A : Amalgam P R ψ) {m : ι → V} (hmD : ∀ i, m i ∈ (P i).D)
    (hmR : ∀ i, m i ∉ R) {i j k : ι} : Canonical (UH P ∪ {({m i, m j, m k} : Finset V)}) := by
  rintro t ht t' ht' htt' a b hat hat' hbt hbt' hab c hct hca hcb
  rcases ht with ht | ht <;> rcases ht' with ht' | ht'
  · exact A.canonical t ht t' ht' htt' a b hat hat' hbt hbt' hab c hct hca hcb
  · rw [Set.mem_singleton_iff] at ht'
    subst ht'
    exact (A.two_marks_old hmD hmR ht (mem_marks hat') (mem_marks hbt') hab
      hat hbt).elim
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    exact (A.two_marks_old hmD hmR ht' (mem_marks hat) (mem_marks hbt) hab
      hat' hbt').elim
  · rw [Set.mem_singleton_iff] at ht ht'
    exact absurd (ht.trans ht'.symm) htt'

lemma marked_noT5 (A : Amalgam P R ψ) {m : ι → V} (hmD : ∀ i, m i ∈ (P i).D)
    (hmR : ∀ i, m i ∉ R) (hψm : ∀ i j, ψ i j (m i) = m j) {i j k : ι} : ¬ ContainsT5 (UH P ∪ {({m i, m j, m k} : Finset V)}) := by
  rintro ⟨a, b, c, d, e, f, hnd, h1, h2, h3, h4⟩
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ :=
    nodup6_elim hnd
  set E : Finset V := {m i, m j, m k} with hE
  have mk : ∀ {x : V} {t : Finset V}, t = E → x ∈ t → ∃ p, x = m p := fun ht hx =>
    mem_marks (ht ▸ hx)
  by_cases k1 : ({a, b, c} : Finset V) = E
  · have o2 := old_of_ne h2 (k1 ▸ ne_of_mem_not_mem (x := d) (by simp) (not_mem3 had.symm
      hbd.symm hcd.symm))
    have o3 := old_of_ne h3 (k1 ▸ ne_of_mem_not_mem (x := e) (by simp) (not_mem3 hae.symm
      hbe.symm hce.symm))
    have o4 := old_of_ne h4 (k1 ▸ ne_of_mem_not_mem (x := d) (by simp) (not_mem3 had.symm
      hbd.symm hcd.symm))
    exact A.core5e' hmD hmR hψm (u := c) (v := a) (w := b) (x := e) (y := d) (z := f)
      (mk k1 (by simp)) (mk k1 (by simp)) (mk k1 (by simp)) hac.symm hbc.symm hab hce
      hcd.symm hde hdf (mem_perm o2 (by tri_tac)) o3 o4
  by_cases k2 : ({c, d, e} : Finset V) = E
  · have o1 := old_of_ne h1 k1
    have o3 := old_of_ne h3 (k2 ▸ ne_of_mem_not_mem (x := a) (by simp) (not_mem3 hac had hae))
    have o4 := old_of_ne h4 (k2 ▸ ne_of_mem_not_mem (x := b) (by simp) (not_mem3 hbc hbd hbe))
    exact A.core5e' hmD hmR hψm (u := c) (v := e) (w := d) (x := a) (y := b) (z := f)
      (mk k2 (by simp)) (mk k2 (by simp)) (mk k2 (by simp)) hce hcd hde.symm hac.symm
      hbc hab.symm hbf (mem_perm o1 (by tri_tac)) (mem_perm o3 (by tri_tac))
      (mem_perm o4 (by tri_tac))
  by_cases k3 : ({a, e, f} : Finset V) = E
  · have o1 := old_of_ne h1 k1
    have o2 := old_of_ne h2 k2
    have o4 := old_of_ne h4 (k3 ▸ ne_of_mem_not_mem (x := b) (by simp) (not_mem3 hab.symm hbe
      hbf))
    exact A.core5e' hmD hmR hψm (u := a) (v := e) (w := f) (x := c) (y := b) (z := d)
      (mk k3 (by simp)) (mk k3 (by simp)) (mk k3 (by simp)) hae haf hef hac hab.symm hbc
      hbd (mem_perm o1 (by tri_tac)) (mem_perm o2 (by tri_tac)) (mem_perm o4 (by tri_tac))
  by_cases k4 : ({b, d, f} : Finset V) = E
  · have o1 := old_of_ne h1 k1
    have o2 := old_of_ne h2 k2
    have o3 := old_of_ne h3 k3
    exact A.core5e' hmD hmR hψm (u := b) (v := d) (w := f) (x := c) (y := a) (z := e)
      (mk k4 (by simp)) (mk k4 (by simp)) (mk k4 (by simp)) hbd hbf hdf hbc hab hac hae
      (mem_perm o1 (by tri_tac)) (mem_perm o2 (by tri_tac)) (mem_perm o3 (by tri_tac))
  exact A.noT5 ⟨a, b, c, d, e, f, hnd, old_of_ne h1 k1, old_of_ne h2 k2, old_of_ne h3 k3,
    old_of_ne h4 k4⟩

lemma marked_noT6 (A : Amalgam P R ψ) {m : ι → V} (hmD : ∀ i, m i ∈ (P i).D)
    (hmR : ∀ i, m i ∉ R) (hψm : ∀ i j, ψ i j (m i) = m j) {i j k : ι} : ¬ ContainsT6 (UH P ∪ {({m i, m j, m k} : Finset V)}) := by
  rintro ⟨a, b, c, d, e, f, hnd, h1, h2, h3, h4⟩
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ :=
    nodup6_elim hnd
  set E : Finset V := {m i, m j, m k} with hE
  have mk : ∀ {x : V} {t : Finset V}, t = E → x ∈ t → ∃ p, x = m p := fun ht hx =>
    mem_marks (ht ▸ hx)
  have n12 : ({a, b, c} : Finset V) ≠ {a, b, d} :=
    ne_of_mem_not_mem (x := c) (by simp) (not_mem3 hac.symm hbc.symm hcd)
  by_cases k1 : ({a, b, c} : Finset V) = E
  · have o2 := old_of_ne h2 (k1 ▸ n12.symm)
    exact A.two_marks_old hmD hmR o2 (mk k1 (by simp)) (mk k1 (by simp)) hab (by simp) (by simp)
  by_cases k2 : ({a, b, d} : Finset V) = E
  · have o1 := old_of_ne h1 k1
    exact A.two_marks_old hmD hmR o1 (mk k2 (by simp)) (mk k2 (by simp)) hab (by simp) (by simp)
  have o1 := old_of_ne h1 k1
  have o2 := old_of_ne h2 k2
  by_cases k3 : ({c, d, e} : Finset V) = E
  · have o4 := old_of_ne h4 (k3 ▸ ne_of_mem_not_mem (x := a) (by simp) (not_mem3 hac had hae))
    obtain ⟨p, hp⟩ := mk k3 (x := c) (by simp)
    obtain ⟨q, hq⟩ := mk k3 (x := d) (by simp)
    obtain ⟨r, hr⟩ := mk k3 (x := e) (by simp)
    have t1 := A.mem_of_petal o1 (x := c) (by simp) (hp ▸ hmD p) (hp ▸ hmR p)
    have t2 := A.mem_of_petal o2 (x := d) (by simp) (hq ▸ hmD q) (hq ▸ hmR q)
    have t4 := A.mem_of_petal o4 (x := e) (by simp) (hr ▸ hmD r) (hr ▸ hmR r)
    have hpq : p ≠ q := fun h => hcd (by rw [hp, hq, h])
    have hpr : p ≠ r := fun h => hce (by rw [hp, hr, h])
    have haR := A.inter p q hpq a (sub_of_mem t1 (by simp)) (sub_of_mem t2 (by simp))
    have hbR := A.inter p q hpq b (sub_of_mem t1 (by simp)) (sub_of_mem t2 (by simp))
    have t1' : ({a, b, e} : Finset V) ∈ (P r).H := by
      have := A.hom p r _ t1
      rwa [image3, A.fix p r a haR, A.fix p r b hbR, hp, hψm, ← hr] at this
    have hne : ({a, b, e} : Finset V) ≠ {a, e, f} :=
      ne_of_mem_not_mem (x := b) (by simp) (not_mem3 hab.symm hbe hbf)
    have := (P r).isCond.canon _ t1' _ t4 hne a e (by simp) (by simp) (by simp) (by simp) hae
      b (by simp) hab.symm hbe
    exact absurd (A.above r b hbR e (hr ▸ hmD r) (hr ▸ hmR r)) (not_lt.2 this.2.le)
  have o3 := old_of_ne h3 k3
  by_cases k4 : ({a, e, f} : Finset V) = E
  · obtain ⟨p, hp⟩ := mk k4 (x := a) (by simp)
    obtain ⟨q, hq⟩ := mk k4 (x := e) (by simp)
    have t1 := A.mem_of_petal o1 (x := a) (by simp) (hp ▸ hmD p) (hp ▸ hmR p)
    have t3 := A.mem_of_petal o3 (x := e) (by simp) (hq ▸ hmD q) (hq ▸ hmR q)
    have hpq : p ≠ q := fun h => hae (by rw [hp, hq, h])
    have hcR := A.inter p q hpq c (sub_of_mem t1 (by simp)) (sub_of_mem t3 (by simp))
    have := A.canonical _ o1 _ o2 n12 a b (by simp) (by simp) (by simp) (by simp) hab c
      (by simp) hac.symm hbc.symm
    exact absurd (A.above p c hcR a (hp ▸ hmD p) (hp ▸ hmR p)) (not_lt.2 this.1.le)
  exact A.noT6 ⟨a, b, c, d, e, f, hnd, o1, o2, o3, old_of_ne h4 k4⟩

/-- **Density step (combinatorial core).** For a thinned finite family with marks `m l` in the
petals occupying the same role (`ψ l l' (m l) = m l'`), adding the triple of three marks to the
free union gives a condition extending every member. -/
theorem marked_triple [Fintype ι] (A : Amalgam P R ψ) {m : ι → V}
    (hmD : ∀ i, m i ∈ (P i).D) (hmR : ∀ i, m i ∉ R) (hψm : ∀ i j, ψ i j (m i) = m j)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ r : Cond V, ({m i, m j, m k} : Finset V) ∈ r.H ∧ ∀ l, Extends r (P l) := by
  have hmne : ∀ {p q : ι}, p ≠ q → m p ≠ m q := fun {p q} hpq h =>
    hpq (A.mark_idx hmD hmR (h ▸ hmD q))
  let r : Cond V :=
    { D := Finset.univ.biUnion (fun i => (P i).D)
      H := UH P ∪ {({m i, m j, m k} : Finset V)}
      isCond :=
        { sub := by
            rintro t (⟨l, hl⟩ | ht) x hx
            · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, sub_of_mem hl hx⟩
            · rw [Set.mem_singleton_iff] at ht
              subst ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hmD i⟩
              · exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hmD j⟩
              · exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hmD k⟩
          card := by
            rintro t (⟨l, hl⟩ | ht)
            · exact (P l).isCond.card t hl
            · rw [Set.mem_singleton_iff] at ht
              subst ht
              exact Finset.card_eq_three.2 ⟨_, _, _, hmne hij, hmne hik, hmne hjk, rfl⟩
          canon := A.marked_canonical hmD hmR
          noT5 := A.marked_noT5 hmD hmR hψm
          noT6 := A.marked_noT6 hmD hmR hψm } }
  refine ⟨r, Or.inr rfl, fun l => ⟨fun x hx => Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hx⟩,
    fun t ht => ⟨?_, fun h => Or.inl ⟨l, h⟩⟩⟩⟩
  rintro (h | h)
  · exact A.mem_of_sub h ht
  · rw [Set.mem_singleton_iff] at h
    subst h
    exfalso
    by_cases hli : l = i
    · subst hli
      exact hmR j (A.inter j l (Ne.symm hij) _ (hmD j) (ht (by simp)))
    · exact hmR i (A.inter i l (Ne.symm hli) _ (hmD i) (ht (by simp)))

end Marked

end Amalgam

/-- Adding any vertex as an isolated vertex is an extension. -/
theorem exists_extends_mem (p : Cond V) (α : V) : ∃ q : Cond V, Extends q p ∧ α ∈ q.D := by
  let q : Cond V :=
    { D := insert α p.D
      H := p.H
      isCond := ⟨fun t ht => (p.isCond.sub t ht).trans (Finset.subset_insert _ _),
        p.isCond.card, p.isCond.canon, p.isCond.noT5, p.isCond.noT6⟩ }
  exact ⟨q, ⟨Finset.subset_insert _ _, fun _ _ => Iff.rfl⟩, Finset.mem_insert_self _ _⟩

/-! ### Uncountable families: Δ-system, thinning, Knaster, density -/

lemma exists_uncountable_fiber {κ β : Type*} [Countable β] {A : Set κ} (hA : ¬ A.Countable)
    (g : κ → β) : ∃ b, ¬ {a | a ∈ A ∧ g a = b}.Countable := by
  by_contra h
  push Not at h
  apply hA
  exact (countable_iUnion h).mono (fun a ha => mem_iUnion.2
    ⟨g a, show a ∈ {a | a ∈ A ∧ g a = g a} from ⟨ha, rfl⟩⟩)

lemma exists_three {κ : Type*} {s : Set κ} (hs : ¬ s.Countable) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have hinf : s.Infinite := fun hfin => hs hfin.countable
  classical
  obtain ⟨t, hts, htc⟩ := hinf.exists_subset_card_eq 3
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 htc
  exact ⟨i, hts (by simp), j, hts (by simp), k, hts (by simp), hij, hik, hjk⟩

/-- **Δ-system lemma.** Every uncountable family of finite sets has an uncountable
subfamily forming a Δ-system (all pairwise intersections equal a common root `R`). -/
theorem delta_system {κ α : Type*} [DecidableEq α] (F : κ → Finset α) {A : Set κ}
    (hA : ¬ A.Countable) :
    ∃ B ⊆ A, ¬ B.Countable ∧ ∃ R : Finset α, ∀ i ∈ B, ∀ j ∈ B, i ≠ j → F i ∩ F j = R := by
  obtain ⟨n, hn⟩ := exists_uncountable_fiber hA (fun i => (F i).card)
  suffices key : ∀ (n : ℕ) (F : κ → Finset α) (A : Set κ), ¬ A.Countable →
      (∀ i ∈ A, (F i).card = n) →
      ∃ B ⊆ A, ¬ B.Countable ∧ ∃ R : Finset α, ∀ i ∈ B, ∀ j ∈ B, i ≠ j → F i ∩ F j = R by
    obtain ⟨B, hB, hBu, R, hR⟩ := key n F _ hn (fun i hi => hi.2)
    exact ⟨B, hB.trans (fun i hi => hi.1), hBu, R, hR⟩
  intro n
  induction n with
  | zero =>
    intro F A hA hc
    exact ⟨A, subset_rfl, hA, ∅, fun i hi j _ _ => by rw [card_eq_zero.1 (hc i hi)]; simp⟩
  | succ n ih =>
    intro F A hA hc
    by_cases hx : ∃ x, ¬ {i | i ∈ A ∧ x ∈ F i}.Countable
    · obtain ⟨x, hx⟩ := hx
      obtain ⟨B, hBA, hB, R, hR⟩ := ih (fun i => (F i).erase x) _ hx
        (fun i hi => by rw [card_erase_of_mem hi.2, hc i hi.1]; rfl)
      refine ⟨B, hBA.trans (fun i hi => hi.1), hB, insert x R, fun i hi j hj hij => ?_⟩
      rw [← hR i hi j hj hij, Finset.insert_inter_distrib, Finset.insert_erase (hBA hi).2,
        Finset.insert_erase (hBA hj).2]
    · push Not at hx
      obtain ⟨M, hM⟩ := zorn_subset
        {B : Set κ | B ⊆ A ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (F i) (F j)} (by
          intro c hc hchain
          refine ⟨⋃₀ c, ⟨fun i ⟨s, hs, his⟩ => (hc hs).1 his, ?_⟩,
            fun s hs => subset_sUnion_of_mem hs⟩
          rintro i ⟨s₁, h₁, hi⟩ j ⟨s₂, h₂, hj⟩ hij
          rcases hchain.total h₁ h₂ with h | h
          · exact (hc h₂).2 i (h hi) j hj hij
          · exact (hc h₁).2 i hi j (h hj) hij)
      refine ⟨M, hM.prop.1, fun hMc => ?_, ∅, fun i hi j hj hij =>
        disjoint_iff_inter_eq_empty.1 (hM.prop.2 i hi j hj hij)⟩
      set C : Set α := ⋃ i ∈ M, ((F i : Finset α) : Set α) with hC
      have hCc : C.Countable := hMc.biUnion fun i _ => (F i).countable_toSet
      set Bad : Set κ := ⋃ x ∈ C, {i | i ∈ A ∧ x ∈ F i} with hBad
      have hBadc : Bad.Countable := hCc.biUnion fun x _ => hx x
      obtain ⟨i, hiA, hi⟩ : ∃ i ∈ A, i ∉ M ∪ Bad := by
        by_contra h
        push Not at h
        exact hA ((hMc.union hBadc).mono h)
      have hdisj : ∀ j ∈ M, Disjoint (F i) (F j) := by
        intro j hj
        rw [Finset.disjoint_left]
        intro y hyi hyj
        apply hi
        right
        exact mem_biUnion (x := y) (mem_biUnion hj hyj) ⟨hiA, hyi⟩
      have hins : insert i M ∈
          {B : Set κ | B ⊆ A ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (F i) (F j)} := by
        refine ⟨insert_subset hiA hM.prop.1, ?_⟩
        rintro a (rfl | ha) b (rfl | hb) hab
        · exact absurd rfl hab
        · exact hdisj b hb
        · exact (hdisj a ha).symm
        · exact hM.prop.2 a ha b hb hab
      exact hi (Or.inl (hM.2 hins (subset_insert _ _) (mem_insert _ _)))

/-- Deleting the countably many petals with a vertex not above the root. -/
lemma root_below {κ : Type*} (hseg : ∀ b : V, (Iic b).Countable) (F : κ → Finset V)
    {B : Set κ} (hB : ¬ B.Countable) (R : Finset V)
    (hR : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → F i ∩ F j = R) :
    ∃ B' ⊆ B, ¬ B'.Countable ∧ ∀ i ∈ B', ∀ r ∈ R, ∀ x ∈ F i, x ∉ R → r < x := by
  set Bad : Set κ := {i | i ∈ B ∧ ∃ x ∈ F i, x ∉ R ∧ ∃ r ∈ R, x ≤ r} with hBad
  have hBadc : Bad.Countable := by
    have hS : (⋃ r ∈ (R : Set V), Iic r).Countable := R.countable_toSet.biUnion fun r _ => hseg r
    refine (hS.biUnion fun x _ => ?_).mono
      (s₂ := ⋃ x ∈ (⋃ r ∈ (R : Set V), Iic r), {i | i ∈ B ∧ x ∈ F i ∧ x ∉ R}) ?_
    · refine Set.Subsingleton.countable ?_
      rintro i ⟨hi, hxi, hxR⟩ j ⟨hj, hxj, -⟩
      by_contra hij
      have : x ∈ F i ∩ F j := Finset.mem_inter.2 ⟨hxi, hxj⟩
      rw [hR i hi j hj hij] at this
      exact hxR this
    · rintro i ⟨hi, x, hx, hxR, r, hr, hxr⟩
      exact mem_biUnion (x := x) (mem_biUnion (x := r) hr hxr) ⟨hi, hx, hxR⟩
  refine ⟨B \ Bad, sdiff_subset, fun h => hB ((h.union hBadc).mono (fun i hi => ?_)), ?_⟩
  · by_cases hb : i ∈ Bad
    · exact Or.inr hb
    · exact Or.inl ⟨hi, hb⟩
  · rintro i ⟨hi, hnb⟩ r hr x hx hxR
    by_contra hrx
    exact hnb ⟨hi, x, hx, hxR, r, hr, not_lt.1 hrx⟩

/-! #### Coding finite conditions over a fixed root -/

/-- Position of `x` in the finite set `s`. -/
noncomputable def enc (s : Finset V) (x : V) : ℕ :=
  if h : x ∈ s then ((s.orderIsoOfFin rfl).symm ⟨x, h⟩ : ℕ) else 0

/-- The element of `s` in position `k` (or the default `x₀`). -/
noncomputable def dec (s : Finset V) (x₀ : V) (k : ℕ) : V :=
  if h : k < s.card then ((s.orderIsoOfFin rfl ⟨k, h⟩ : s) : V) else x₀

lemma dec_enc {s : Finset V} (x₀ : V) {x : V} (hx : x ∈ s) : dec s x₀ (enc s x) = x := by
  have hlt : enc s x < s.card := by
    simp only [enc, hx, dite_true]
    exact ((s.orderIsoOfFin rfl).symm ⟨x, hx⟩).2
  simp only [dec, hlt, dite_true]
  have : (⟨enc s x, hlt⟩ : Fin s.card) = (s.orderIsoOfFin rfl).symm ⟨x, hx⟩ := by
    ext; simp [enc, hx]
  rw [this, OrderIso.apply_symm_apply]

/-- The code of a vertex of a condition with support `D` over the root `R`: root vertices by
their position in `R`, petal vertices by their position in `D \ R`. -/
noncomputable def code (R D : Finset V) (x : V) : ℕ ⊕ ℕ :=
  if x ∈ R then .inl (enc R x) else .inr (enc (D \ R) x)

noncomputable def decode (R D : Finset V) (x₀ : V) : ℕ ⊕ ℕ → V :=
  Sum.elim (dec R x₀) (dec (D \ R) x₀)

lemma decode_code {R D : Finset V} (x₀ : V) {x : V} (hx : x ∈ D) :
    decode R D x₀ (code R D x) = x := by
  by_cases hxR : x ∈ R
  · simp [code, decode, hxR, dec_enc x₀ hxR]
  · simp [code, decode, hxR, dec_enc x₀ (Finset.mem_sdiff.2 ⟨hx, hxR⟩)]

lemma code_root {R D D' : Finset V} {r : V} (hr : r ∈ R) : code R D r = code R D' r := by
  simp [code, hr]

open Classical in
/-- The isomorphism type of a condition over the root `R`, with a marked vertex. -/
noncomputable def ctype (R : Finset V) (p : Cond V) (mk : V) :
    Finset (ℕ ⊕ ℕ) × Finset (Finset (ℕ ⊕ ℕ)) × (ℕ ⊕ ℕ) :=
  (p.D.image (code R p.D),
    (p.D.powerset.filter (fun t => t ∈ p.H)).image (fun t => t.image (code R p.D)),
    code R p.D mk)

/-- A thinned uncountable family: a Δ-system with root `R` below all petals, all members of
the same isomorphism type over `R` (with marks in the same role). -/
structure Thinned {κ : Type*} (p : κ → Cond V) (B : Set κ) (R : Finset V) (mk : κ → V) :
    Prop where
  inter : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → (p i).D ∩ (p j).D = R
  above : ∀ i ∈ B, ∀ r ∈ R, ∀ x ∈ (p i).D, x ∉ R → r < x
  type : ∀ i ∈ B, ∀ j ∈ B, ctype R (p i) (mk i) = ctype R (p j) (mk j)
  two : ∃ i ∈ B, ∃ j ∈ B, i ≠ j

/-- **Thinning.** Every uncountable family of conditions (with marked vertices) has an
uncountable thinned subfamily. -/
theorem exists_thinned {κ : Type*} (hseg : ∀ b : V, (Iic b).Countable) (p : κ → Cond V)
    (mk : κ → V) {A : Set κ} (hA : ¬ A.Countable) :
    ∃ B ⊆ A, ¬ B.Countable ∧ ∃ R : Finset V, Thinned p B R mk := by
  obtain ⟨B₁, hB₁A, hB₁, R, hR⟩ := delta_system (fun i => (p i).D) hA
  obtain ⟨B₂, hB₂, hB₂u, habove⟩ := root_below hseg (fun i => (p i).D) hB₁ R hR
  obtain ⟨τ, hτ⟩ := exists_uncountable_fiber hB₂u (fun i => ctype R (p i) (mk i))
  refine ⟨_, fun i hi => hB₁A (hB₂ hi.1), hτ, R, ⟨fun i hi j hj hij => hR i (hB₂ hi.1) j
    (hB₂ hj.1) hij, fun i hi => habove i hi.1, fun i hi j hj => hi.2.trans hj.2.symm, ?_⟩⟩
  obtain ⟨i, hi, j, hj, _, _, hij, -, -⟩ := exists_three hτ
  exact ⟨i, hi, j, hj, hij⟩

/-- The maps `ψ` between members of a thinned family. -/
noncomputable def thinψ {κ ι : Type*} (p : κ → Cond V) (R : Finset V) (x₀ : V) (f : ι → κ)
    (a b : ι) : V → V :=
  fun x => decode R (p (f b)).D x₀ (code R (p (f a)).D x)

/-- **A thinned family is an amalgamation family.** Any finite injective selection from a
thinned family satisfies the hypotheses of the free-amalgamation theorem. -/
theorem thinned_amalgam {κ ι : Type*} {p : κ → Cond V} {B : Set κ} {R : Finset V}
    {mk : κ → V} (T : Thinned p B R mk) (x₀ : V) {f : ι → κ} (hf : Function.Injective f)
    (hfB : ∀ a, f a ∈ B) : Amalgam (fun a => p (f a)) R (thinψ p R x₀ f) := by
  classical
  have hroot : ∀ a, R ⊆ (p (f a)).D := by
    intro a
    obtain ⟨i, hi, j, hj, hij⟩ := T.two
    by_cases hia : i = f a
    · rw [← T.inter (f a) (hfB a) j hj (hia ▸ hij)]; exact Finset.inter_subset_left
    · rw [← T.inter (f a) (hfB a) i hi (Ne.symm hia)]; exact Finset.inter_subset_left
  have himg : ∀ a b, (p (f a)).D.image (code R (p (f a)).D) =
      (p (f b)).D.image (code R (p (f b)).D) := fun a b =>
    congrArg Prod.fst (T.type (f a) (hfB a) (f b) (hfB b))
  have hH : ∀ a b, ((p (f a)).D.powerset.filter (fun t => t ∈ (p (f a)).H)).image
      (fun t => t.image (code R (p (f a)).D)) =
      ((p (f b)).D.powerset.filter (fun t => t ∈ (p (f b)).H)).image
      (fun t => t.image (code R (p (f b)).D)) := by
    intro a b
    have := congrArg (fun z => z.2.1) (T.type (f a) (hfB a) (f b) (hfB b))
    simpa [ctype] using this
  -- a code of a vertex of `P a` is the code of a vertex of `P b`
  have hcode : ∀ a b, ∀ x ∈ (p (f a)).D, ∃ y ∈ (p (f b)).D,
      code R (p (f b)).D y = code R (p (f a)).D x := by
    intro a b x hx
    have : code R (p (f a)).D x ∈ (p (f b)).D.image (code R (p (f b)).D) := by
      rw [← himg a b]; exact Finset.mem_image_of_mem _ hx
    simpa using this
  refine
    { root_sub := hroot
      inter := fun a b hab x hx hy => by
        have := Finset.mem_inter.2 ⟨hx, hy⟩
        rwa [T.inter (f a) (hfB a) (f b) (hfB b) (hf.ne hab)] at this
      above := fun a => T.above (f a) (hfB a)
      maps := ?_
      inj := ?_
      fix := ?_
      hom := ?_ }
  · intro a b x hx
    obtain ⟨y, hy, hyx⟩ := hcode a b x hx
    simp only [thinψ, ← hyx, decode_code x₀ hy]
    exact hy
  · intro a b x hx x' hx' h
    obtain ⟨y, hy, hyx⟩ := hcode a b x hx
    obtain ⟨y', hy', hyx'⟩ := hcode a b x' hx'
    simp only [thinψ, ← hyx, ← hyx', decode_code x₀ hy, decode_code x₀ hy'] at h
    subst h
    rw [← decode_code (R := R) x₀ hx, ← decode_code (R := R) x₀ hx', ← hyx, ← hyx']
  · intro a b r hr
    simp only [thinψ]
    rw [code_root (D' := (p (f b)).D) hr, decode_code x₀ (hroot b hr)]
  · intro a b t ht
    have hmem : t.image (code R (p (f a)).D) ∈ ((p (f b)).D.powerset.filter
        (fun t => t ∈ (p (f b)).H)).image (fun t => t.image (code R (p (f b)).D)) := by
      rw [← hH a b]
      exact Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((p (f a)).isCond.sub t ht), ht⟩)
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.1 hmem
    obtain ⟨ht'D, ht'H⟩ := Finset.mem_filter.1 ht'
    have ht'D := Finset.mem_powerset.1 ht'D
    have : t.image (thinψ p R x₀ f a b) = t' := by
      have e1 : t.image (thinψ p R x₀ f a b) =
          (t.image (code R (p (f a)).D)).image (decode R (p (f b)).D x₀) := by
        rw [Finset.image_image]; rfl
      rw [e1, ← heq, Finset.image_image]
      have hid : ∀ y ∈ t', (decode R (p (f b)).D x₀ ∘ code R (p (f b)).D) y = id y :=
        fun y hy => decode_code x₀ (ht'D hy)
      rw [Finset.image_congr hid, Finset.image_id]
    rw [this]
    exact ht'H

lemma thinned_mark {κ ι : Type*} {p : κ → Cond V} {B : Set κ} {R : Finset V}
    {mk : κ → V} (T : Thinned p B R mk) (x₀ : V) {f : ι → κ}
    (hfB : ∀ a, f a ∈ B) (hmk : ∀ a, mk (f a) ∈ (p (f a)).D) (a b : ι) :
    thinψ p R x₀ f a b (mk (f a)) = mk (f b) := by
  have := congrArg (fun z => z.2.2) (T.type (f a) (hfB a) (f b) (hfB b))
  simp only [ctype] at this
  simp only [thinψ, this, decode_code x₀ (hmk b)]

/-- **Knaster property.** Every uncountable family of conditions has an uncountable
subfamily any finitely many members of which have a common extension. -/
theorem knaster {κ : Type*} (hseg : ∀ b : V, (Iic b).Countable) (x₀ : V) (p : κ → Cond V)
    {A : Set κ} (hA : ¬ A.Countable) :
    ∃ B ⊆ A, ¬ B.Countable ∧
      ∀ F : Finset κ, (F : Set κ) ⊆ B → ∃ r : Cond V, ∀ i ∈ F, Extends r (p i) := by
  obtain ⟨B, hBA, hB, R, T⟩ := exists_thinned hseg p (fun _ => x₀) hA
  refine ⟨B, hBA, hB, fun F hF => ?_⟩
  have Am := thinned_amalgam T x₀ (f := fun a : F => (a : κ)) Subtype.val_injective
    (fun a => hF a.2)
  exact ⟨Am.union, fun i hi => Am.union_extends ⟨i, hi⟩⟩

/-- Knaster, pairwise form: an uncountable subfamily of pairwise compatible conditions. -/
theorem knaster_pairwise {κ : Type*} (hseg : ∀ b : V, (Iic b).Countable) (x₀ : V)
    (p : κ → Cond V) {A : Set κ} (hA : ¬ A.Countable) :
    ∃ B ⊆ A, ¬ B.Countable ∧ ∀ i ∈ B, ∀ j ∈ B, Compatible (p i) (p j) := by
  classical
  obtain ⟨B, hBA, hB, h⟩ := knaster hseg x₀ p hA
  refine ⟨B, hBA, hB, fun i hi j hj => ?_⟩
  obtain ⟨r, hr⟩ := h {i, j} (by
    intro x hx
    simp only [coe_insert, coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption)
  exact ⟨r, hr i (by simp), hr j (by simp)⟩

/-- **ccc.** Among uncountably many conditions, two distinct ones are compatible
(every antichain is countable). -/
theorem ccc {κ : Type*} (hseg : ∀ b : V, (Iic b).Countable) (x₀ : V) (p : κ → Cond V)
    {A : Set κ} (hA : ¬ A.Countable) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ Compatible (p i) (p j) := by
  obtain ⟨B, hBA, hB, h⟩ := knaster_pairwise hseg x₀ p hA
  obtain ⟨i, hi, j, hj, _, _, hij, -, -⟩ := exists_three hB
  exact ⟨i, hBA hi, j, hBA hj, hij, h i hi j hj⟩

/-- **Density (combinatorial core of "no uncountable independent set").** Given uncountably
many conditions `p i` with pairwise distinct marked vertices `x i` in their supports, three of
them have a common extension containing the triple of their marks. -/
theorem density_marked_triple {κ : Type*} (hseg : ∀ b : V, (Iic b).Countable) (x₀ : V)
    (p : κ → Cond V) (x : κ → V) {A : Set κ} (hA : ¬ A.Countable)
    (hxD : ∀ i ∈ A, x i ∈ (p i).D) (hinj : Set.InjOn x A) :
    ∃ i ∈ A, ∃ j ∈ A, ∃ k ∈ A, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ r : Cond V,
      ({x i, x j, x k} : Finset V) ∈ r.H ∧
        Extends r (p i) ∧ Extends r (p j) ∧ Extends r (p k) := by
  obtain ⟨B, hBA, hB, R, T⟩ := exists_thinned hseg p x hA
  have hroot : {i | i ∈ B ∧ x i ∈ R}.Countable := by
    refine Set.MapsTo.countable_of_injOn (t := (R : Set V)) (f := x) (fun i hi => hi.2)
      (hinj.mono (fun i hi => hBA hi.1)) R.countable_toSet
  have hB' : ¬ {i | i ∈ B ∧ x i ∉ R}.Countable := fun h =>
    hB ((h.union hroot).mono (fun i hi => by
      by_cases hx : x i ∈ R
      · exact Or.inr ⟨hi, hx⟩
      · exact Or.inl ⟨hi, hx⟩))
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := exists_three hB'
  let f : Fin 3 → κ := ![i, j, k]
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hfB : ∀ a, f a ∈ B := by
    intro a; fin_cases a
    · exact hi.1
    · exact hj.1
    · exact hk.1
  have hfR : ∀ a, x (f a) ∉ R := by
    intro a; fin_cases a
    · exact hi.2
    · exact hj.2
    · exact hk.2
  have hmk : ∀ a, x (f a) ∈ (p (f a)).D := fun a => hxD _ (hBA (hfB a))
  have Am := thinned_amalgam T x₀ hf hfB
  obtain ⟨r, hr, hext⟩ := Am.marked_triple (m := fun a => x (f a)) hmk hfR
    (thinned_mark T x₀ hfB hmk) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  exact ⟨i, hBA hi.1, j, hBA hj.1, k, hBA hk.1, hij, hik, hjk, r, hr, hext 0, hext 1, hext 2⟩

end Forcing

/-! ### The forcing poset on `ω₁` -/

section ForcingOmega1

open Ordinal

/-- The ordinal `0` as an element of `ω₁`. -/
def omega1Zero : Omega1 := ⟨0, Ordinal.omega0_pos.trans omega0_lt_omega_one⟩

/-- **Knaster property of the poset on `ω₁`.** -/
theorem omega1_knaster {κ : Type*} (p : κ → Cond Omega1) {A : Set κ} (hA : ¬ A.Countable) :
    ∃ B ⊆ A, ¬ B.Countable ∧ ∀ i ∈ B, ∀ j ∈ B, Compatible (p i) (p j) :=
  knaster_pairwise omega1_seg omega1Zero p hA

/-- **ccc of the poset on `ω₁`.** -/
theorem omega1_ccc {κ : Type*} (p : κ → Cond Omega1) {A : Set κ} (hA : ¬ A.Countable) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ Compatible (p i) (p j) :=
  ccc omega1_seg omega1Zero p hA

/-- **Density of the poset on `ω₁` (combinatorial core).** -/
theorem omega1_density {κ : Type*} (p : κ → Cond Omega1) (x : κ → Omega1) {A : Set κ}
    (hA : ¬ A.Countable) (hxD : ∀ i ∈ A, x i ∈ (p i).D) (hinj : Set.InjOn x A) :
    ∃ i ∈ A, ∃ j ∈ A, ∃ k ∈ A, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ r : Cond Omega1,
      ({x i, x j, x k} : Finset Omega1) ∈ r.H ∧
        Extends r (p i) ∧ Extends r (p j) ∧ Extends r (p k) := by
  convert density_marked_triple omega1_seg omega1Zero p x hA hxD hinj

end ForcingOmega1

end EGHRepeatedPairPartition
