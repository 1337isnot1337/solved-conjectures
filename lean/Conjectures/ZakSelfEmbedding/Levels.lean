import Conjectures.ZakSelfEmbedding.Subcubic

/-!
# Graphs of maximum degree at least four

`small_main`: a graph of order at most fourteen and maximum degree at least four with
`e(F) + Δ(F) ≤ 2n - 7` embeds in its complement.  The auxiliary statements `u9` to `u14` treat
graphs `F` of order `m` without isolated vertices and with `e(F) + max (Δ(F), 4) ≤ m + 7`.
-/

open Finset

namespace ZakSelfEmbedding

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- All degrees are at most `D`. -/
def DegLE (F : SimpleGraph V) (D : ℕ) : Prop := ∀ x, F.degree x ≤ D

/-- There is no isolated vertex. -/
def NoIso (F : SimpleGraph V) : Prop := ∀ x, F.degree x ≠ 0

lemma degLE_del {F : SimpleGraph V} {D : ℕ} (hD : ∀ x, F.degree x ≤ D) (s : Finset V) :
    DegLE (del F s) D := fun x => by
  convert del_degree_le hD s x

omit [Fintype V] in
lemma InCode.mono {F F' : SimpleGraph V} {n T : ℕ} (h : F ≤ F') (hT : InCode F' n T) :
    InCode F n T := by
  obtain ⟨φ, h1, h2, h3⟩ := hT
  exact ⟨φ, h1, h2, fun x y hxy => h3 x y (h hxy)⟩

/-- The graphs of order `m` without isolated vertices and with maximum degree `D` and
`m + 7 - D` edges which do not embed in their complements. -/
structure Exact (F : SimpleGraph V) (m D : ℕ) : Prop where
  card : Fintype.card V = m
  le : ∀ x, F.degree x ≤ D
  max : ∃ x, F.degree x = D
  iso : ∀ x, F.degree x ≠ 0
  size : esz F + D = m + 7
  np : ¬ SelfPacks F

/-- The hypotheses of the statements `u9` to `u14`. -/
structure Level (F : SimpleGraph V) (m : ℕ) : Prop where
  card : Fintype.card V = m
  iso : ∀ x, F.degree x ≠ 0
  four : esz F + 4 ≤ m + 7
  size : ∀ x, esz F + F.degree x ≤ m + 7

lemma Exact.level {F : SimpleGraph V} {m D : ℕ} (h : Exact F m D) (hD : 4 ≤ D) : Level F m :=
  ⟨h.card, h.iso, by have := h.size; omega, fun x => by
    have := h.size; have := h.le x; omega⟩

lemma exists_max [Nonempty V] (F : SimpleGraph V) : ∃ v, ∀ x, F.degree x ≤ F.degree v := by
  obtain ⟨v, hv⟩ := F.exists_maximal_degree_vertex
  exact ⟨v, fun x => hv ▸ F.degree_le_maxDegree x⟩

lemma Level.exact {F : SimpleGraph V} {m : ℕ} {L : List ℕ} (h : Level F m) (hm : 9 ≤ m)
    (hm' : m ≤ 14) (hF : ¬ SelfPacks F) (h4 : ∃ x, 4 ≤ F.degree x)
    (H : ∀ F' : SimpleGraph V, ∀ D, 4 ≤ D → D ≤ 8 → Exact F' m D → ∃ M ∈ L, InCode F' m M) :
    ∃ M ∈ L, InCode F m M := by
  have hV := h.card
  obtain ⟨x, hx⟩ := h4
  have : Nonempty V := ⟨x⟩
  obtain ⟨v, hv⟩ := exists_max F
  have hvx := hv x
  have hs := h.size v
  by_cases h9 : 9 ≤ F.degree v
  · exact absurd (packs_of_esz (by omega)) hF
  obtain ⟨F', h1, h2, h3⟩ := exists_completion F (D := F.degree v) (t := m + 7 - F.degree v) hv
    (by omega) (by
      rw [hV]
      have h5 : 4 ≤ F.degree v := by omega
      have h6 : F.degree v ≤ 8 := by omega
      interval_cases F.degree v <;> omega)
  have hle : ∀ y, F.degree y ≤ F'.degree y := fun y => degree_le_of_le h1
  obtain ⟨M, hM, hin⟩ := H F' (F.degree v) (by omega) (by omega)
    ⟨hV, h2, ⟨v, le_antisymm (h2 v) (hle v)⟩, fun y hy => h.iso y (by have := hle y; omega),
      by omega, fun hp => hF (hp.mono h1)⟩
  exact ⟨M, hM, hin.mono h1⟩

/-- Either some vertex of degree one can be removed or the rule for such vertices holds. -/
lemma leaf_or_obeys (F : SimpleGraph V) (n : ℕ) :
    (∃ u w, F.Adj u w ∧ F.degree u = 1 ∧ F.degree w ≠ 1 ∧ 2 * F.degree w ≠ n) ∨
      Obeys F (leafRule n) false := by
  by_cases h : ∃ u w, F.Adj u w ∧ F.degree u = 1 ∧ F.degree w ≠ 1 ∧ 2 * F.degree w ≠ n
  · exact Or.inl h
  refine Or.inr ⟨fun x y _ => ?_, by simp⟩
  have e : ∀ a b, leafRule n a b = if a = 1 then if b = 1 then 0 else if 2 * b = n then 0 else 1
      else if b = 1 then if 2 * a = n then 0 else 1 else 0 := fun a b => by
    change ifb (Nat.beq a 1) (ifb (Nat.beq b 1) 0 (ifb (Nat.beq (2 * b) n) 0 1))
      (ifb (Nat.beq b 1) (ifb (Nat.beq (2 * a) n) 0 1) 0) = _
    simp only [ifb_eq, Nat.beq_eq]
  rw [e]
  constructor
  · intro h1 hxy
    split_ifs at h1 with a b c b c
    · exact h ⟨x, y, hxy, a, b, c⟩
    · exact h ⟨y, x, hxy.symm, b, a, c⟩
  · intro h1
    split_ifs at h1 <;> omega

/-- The neighbour of a vertex of degree one. -/
lemma nbr_unique {F : SimpleGraph V} {u w : V} (hu : F.degree u = 1) (huw : F.Adj u w) :
    ∀ y, F.Adj u y → y = w := by
  obtain ⟨w', _, h⟩ := exists_leaf_nbr hu
  exact fun y hy => (h y hy).trans (h w huw).symm

/-- Deletion of a vertex whose neighbours have degree at least two. -/
lemma iso_del {F : SimpleGraph V} {u : V} (hiso : ∀ x, F.degree x ≠ 0)
    (h : ∀ w, F.Adj u w → F.degree w ≠ 1) : NoIso (del F {u}) := by
  intro x
  have : ∃ y ∈ F.neighborFinset x.1, y ≠ u := by
    by_contra hc
    push Not at hc
    have h1 : F.neighborFinset x.1 ⊆ {u} := fun y hy => mem_singleton.mpr (hc y hy)
    have h2 := card_le_card h1
    rw [card_neighborFinset_eq_degree, card_singleton] at h2
    have h3 := hiso x.1
    obtain ⟨y, hy⟩ := (F.degree_pos_iff_exists_adj x.1).mp (Nat.pos_of_ne_zero h3)
    have := hc y (by simpa using hy)
    exact h x.1 (this ▸ hy.symm) (by omega)
  obtain ⟨y, hy, hyu⟩ := this
  refine (((del F {u}).degree_pos_iff_exists_adj x).mpr ⟨⟨y, by simpa using hyu⟩, ?_⟩).ne'
  simpa using hy

/-- Removal of a vertex of degree one passes to the previous level. -/
lemma Exact.del_leaf {F : SimpleGraph V} {m D : ℕ} (h : Exact F (m + 1) D) (hD : 4 ≤ D) {u w : V}
    (huw : F.Adj u w) (hu : F.degree u = 1) (hw : F.degree w ≠ 1)
    (hw' : 2 * F.degree w ≠ m + 1) : Level (del F {u}) m ∧ ¬ SelfPacks (del F {u}) := by
  have h1 := edges_del_of_mem F (mem_singleton_self u)
  have h2 := h.size
  refine ⟨⟨by rw [card_del_one, h.card]; rfl, iso_del h.iso fun w' hw'' => ?_, by omega,
    fun x => ?_⟩, fun hp => h.np (selfPacks_of_leaf huw (nbr_unique hu huw) (h.card ▸ hw')
      (packOff_of_del hp))⟩
  · rw [nbr_unique hu huw w' hw'']; exact hw
  · have := degLE_del h.le {u} x
    omega

lemma Level.fits {F : SimpleGraph V} {m : ℕ} {exc : ℕ} {iso : Bool} {prs : List ℕ} (h : Level F m)
    (h0 : 0 < m) (hm : m ≤ 15) (hprs : prs = pairs m) :
    Fits F m ⟨4, m + 3, m + 7, iso, exc, prs⟩ :=
  Capped.fits ⟨by have := h.four; omega, fun x _ => h.size x⟩ h0 hm h.card hprs (by omega)

/-- The step from one level to the next for graphs with a removable vertex of degree one. -/
lemma Exact.ext {F : SimpleGraph V} {m D : ℕ} {L L' prs : List ℕ} (h : Exact F (m + 1) D)
    (hD : 4 ≤ D) (hm : m < 15) (hprs : prs = pairs (m + 1))
    (hc : ExtCert (m + 1) L' ⟨4, m + 1 + 3, m + 1 + 7, true, 0, prs⟩ m (subs m 1) L)
    (hprev : ∀ u, Level (del F {u}) m → ¬ SelfPacks (del F {u}) →
      ∃ M ∈ L, InCode (del F {u}) m M)
    (hl : ∃ u w, F.Adj u w ∧ F.degree u = 1 ∧ F.degree w ≠ 1 ∧ 2 * F.degree w ≠ m + 1) :
    ∃ M ∈ L', InCode F (m + 1) M := by
  obtain ⟨u, w, huw, hu, hw, hw'⟩ := hl
  obtain ⟨h1, h2⟩ := h.del_leaf hD huw hu hw hw'
  obtain ⟨M, hM, hin⟩ := hprev u h1 h2
  obtain ⟨w', hw'', hin'⟩ := exists_ext hm hin
  rw [hu] at hw''
  exact (hc.sound ((h.level hD).fits (by omega) (by omega) hprs) h.np
    ⟨M, hM, w', hw'', hin'⟩).elim h.np fun _ => h.iso

/-- The certificates of one level. -/
lemma Exact.cert {F : SimpleGraph V} {m k : ℕ} {L : List ℕ} {md : ℕ → ℕ → ℕ} {r2 lf : Bool}
    (h : Exact F m (k + 2)) (h0 : 0 < m) (hm : m ≤ 15) (hO : Obeys F md r2)
    (hlf : lf = true ∨ ∀ x, F.degree x ≠ 1)
    (hc : ∀ v ∈ (vecs k m (2 * (m + 7 - (k + 2))) 0).filter (okv (k + 2) lf), Cert m L md r2 v) :
    ∃ M ∈ L, InCode F m M :=
  cert_level h0 hm h.card hO (by have := h.size; omega) h.le h.iso h.max hlf h.np hc

lemma no_vecs {P : List (ℕ × ℕ) → Prop} {l : List (List (ℕ × ℕ))} {D : ℕ} {lf : Bool}
    (h : l.filter (okv D lf) = []) : ∀ v ∈ l.filter (okv D lf), P v := by simp [h]

lemma obeys_free (F : SimpleGraph V) : Obeys F free false :=
  ⟨fun _ _ _ => ⟨fun h => absurd h (by simp [free]), fun h => absurd h (by simp [free])⟩,
    by simp⟩

/-! ## Levels nine to twelve -/

lemma le_three {F : SimpleGraph V} (h : ¬ ∃ x, 4 ≤ F.degree x) : ∀ x, F.degree x ≤ 3 := by
  push Not at h
  exact fun x => Nat.lt_succ_iff.mp (h x)

lemma u9 {F : SimpleGraph V} (h : Level F 9) (hF : ¬ SelfPacks F) :
    ∃ M ∈ listL9, InCode F 9 M := by
  by_cases h4 : ∃ x, 4 ≤ F.degree x
  · refine h.exact (by norm_num) (by norm_num) hF h4 fun F' D hD hD' hE => ?_
    interval_cases D
    · exact hE.cert (by norm_num) (by norm_num) (obeys_free F') (Or.inl rfl) cU9D4
    · exact hE.cert (by norm_num) (by norm_num) (obeys_free F') (Or.inl rfl) cU9D5
    · exact hE.cert (by norm_num) (by norm_num) (obeys_free F') (Or.inl rfl) cU9D6
    · exact hE.cert (by norm_num) (by norm_num) (obeys_free F') (Or.inl rfl) cU9D7
    · exact hE.cert (by norm_num) (by norm_num) (obeys_free F') (Or.inl rfl) cU9D8
  · obtain ⟨M, hM, hin⟩ := t9 h.card (le_three h4) hF
    exact ⟨M, (by decide +kernel : ∀ M ∈ listT9, M ∈ listL9) M hM, hin⟩

lemma u10 {F : SimpleGraph V} (h : Level F 10) (hF : ¬ SelfPacks F) :
    ∃ M ∈ listL10, InCode F 10 M := by
  by_cases h4 : ∃ x, 4 ≤ F.degree x
  · refine h.exact (by norm_num) (by norm_num) hF h4 fun F' D hD hD' hE => ?_
    rcases leaf_or_obeys F' 10 with hl | hO
    · exact hE.ext hD (by norm_num) (by decide) cX10 (fun u => u9) hl
    interval_cases D
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU10D4
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU10D5
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU10D6
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU10D7
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU10D8
  · obtain ⟨M, hM, hin⟩ := t10 h.card (le_three h4) hF
    exact ⟨M, (by decide +kernel : ∀ M ∈ listT10, M ∈ listL10) M hM, hin⟩

lemma u11 {F : SimpleGraph V} (h : Level F 11) (hF : ¬ SelfPacks F) :
    ∃ M ∈ listL11, InCode F 11 M := by
  by_cases h4 : ∃ x, 4 ≤ F.degree x
  · refine h.exact (by norm_num) (by norm_num) hF h4 fun F' D hD hD' hE => ?_
    rcases leaf_or_obeys F' 11 with hl | hO
    · exact hE.ext hD (by norm_num) (by decide) cX11 (fun u => u10) hl
    interval_cases D
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU11D4
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU11D5
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU11D6
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU11D7
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU11D8
  · obtain ⟨M, hM, hin⟩ := t11 h.card (le_three h4) hF
    exact ⟨M, (by decide +kernel : ∀ M ∈ listT11, M ∈ listL11) M hM, hin⟩

lemma u12 {F : SimpleGraph V} (h : Level F 12) (hF : ¬ SelfPacks F) :
    ∃ M ∈ listL12, InCode F 12 M := by
  by_cases h4 : ∃ x, 4 ≤ F.degree x
  · refine h.exact (by norm_num) (by norm_num) hF h4 fun F' D hD hD' hE => ?_
    rcases leaf_or_obeys F' 12 with hl | hO
    · exact hE.ext hD (by norm_num) (by decide) cX12 (fun u => u11) hl
    interval_cases D
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU12D4
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU12D5
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU12D6
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU12D7
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU12D8
  · exact (cDT12L.sound (h.fits (by norm_num) (by norm_num) (by decide)) hF
      (t12 h.card (le_three h4) hF)).elim hF fun _ => h.iso

/-! ## Smaller bounds at orders eight to eleven, isolated vertices allowed -/

lemma v8 {F : SimpleGraph V} (hV : Fintype.card V = 8) (hD : ∀ x, F.degree x ≤ 4)
    (h : esz F ≤ 7) (hF : ¬ SelfPacks F) : ∃ M ∈ listN8, InCode F 8 M := by
  obtain ⟨F', h1, h2, h3⟩ := exists_completion F hD h (by rw [hV]; norm_num)
  obtain ⟨v, g1, g2, -⟩ := exists_vec F' (k := 2) hV (congrArg (2 * ·) h3) h2
  have hz : cnt F' univ 0 < 9 := Nat.lt_succ_of_le (hV ▸ card_filter_le univ _)
  obtain ⟨M, hM, hin⟩ := cert_sound (by norm_num) (by norm_num) hV (obeys_free F') g2
    (cV8 v (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hz, g1⟩)) fun hp => hF (hp.mono h1)
  exact ⟨M, hM, hin.mono h1⟩

lemma Capped.no_code {F : SimpleGraph V} {n c t s : ℕ} {iso : Bool} {prs Ms : List ℕ}
    (hc : DescCert n [] ⟨c, t, s, iso, 0, prs⟩ Ms) (h : Capped F c t s) (h0 : 0 < n)
    (hn : n ≤ 15) (hV : Fintype.card V = n) (hprs : prs = pairs n) (hs : s ≤ t + (c + 1))
    (hiso : iso = true → ∀ x, F.degree x ≠ 0) (hF : ¬ SelfPacks F)
    (hM : ∃ M ∈ Ms, InCode F n M) : False := by
  obtain ⟨M, hM, _⟩ := (hc.sound (h.fits h0 hn hV hprs hs) hF hM).elim hF hiso
  exact absurd hM (by simp)

/-- Deletion of an isolated vertex and a vertex of maximum degree. -/
lemma exists_del_two {F : SimpleGraph V} (hF : ¬ SelfPacks F) {v z : V} (hz : F.degree z = 0)
    (hv : 4 ≤ F.degree v) : v ≠ z ∧ ¬ SelfPacks (del F {v, z}) ∧
      esz (del F {v, z}) + F.degree v ≤ esz F ∧
      Fintype.card {x // x ∉ ({v, z} : Finset V)} = Fintype.card V - 2 := by
  have hvz : v ≠ z := by rintro rfl; omega
  exact ⟨hvz, not_packs_del_isolated hF v hz, edges_del_of_mem F (by simp), card_del_two hvz⟩

lemma v9 {F : SimpleGraph V} (hV : Fintype.card V = 9) (h : Capped F 4 8 0) : SelfPacks F := by
  by_contra hF
  by_cases h4 : ∃ x, 4 ≤ F.degree x
  · obtain ⟨v, hv⟩ := h4
    have h1 := h.1
    have hD : ∀ x, F.degree x ≤ 4 := fun x => by
      by_contra hc
      have := h.2 x (by omega)
      omega
    by_cases hz : ∃ z, F.degree z = 0
    · obtain ⟨z, hz⟩ := hz
      obtain ⟨-, h2, h3, h5⟩ := exists_del_two hF hz hv
      exact h2 (packs_of_esz (by omega))
    · push Not at hz
      exact h.no_code cDL9 (by norm_num) (by norm_num) hV (by decide) (by norm_num) (fun _ => hz)
        hF (u9 ⟨hV, hz, by omega, fun x => by have := hD x; omega⟩ hF)
  · exact hF (s9 hV (le_three h4) h.1)

lemma v10 {F : SimpleGraph V} (hV : Fintype.card V = 10) (h : Capped F 4 11 14) :
    SelfPacks F := by
  by_contra hF
  have h1 := h.1
  by_cases h4 : ∃ x, 4 ≤ F.degree x
  · obtain ⟨x, hx⟩ := h4
    have : Nonempty V := ⟨x⟩
    obtain ⟨v, hv⟩ := exists_max F
    have hv4 := hx.trans (hv x)
    by_cases hz : ∃ z, F.degree z = 0
    · obtain ⟨z, hz⟩ := hz
      obtain ⟨hvz, h2, h3, h5⟩ := exists_del_two hF hz hv4
      rcases hv4.eq_or_lt with hv4 | hv5
      swap
      · have := h.2 v hv5
        exact h2 (packs_of_esz (by omega))
      -- the exceptional graph of order eight
      rw [Finset.pair_comm] at h2 h3 h5
      obtain ⟨M, hM, hin⟩ := v8 (by omega) (degLE_del (hv4 ▸ hv) _) (by omega) h2
      obtain ⟨φ, hφ⟩ := exists_lab_of_del hin
      have hNz : F.neighborFinset z \ {v} = ∅ := by
        rw [card_eq_zero.mp ((F.card_neighborFinset_eq_degree z).trans hz), empty_sdiff]
      have a1 := (Lab.add (u := z) (i := 8) (by norm_num) (by simpa using hvz.symm) hφ hNz rfl).2
      rw [image_empty, sum_empty] at a1
      have a2 := Lab.add (s := ∅) (i := 9) (by norm_num) (notMem_empty v) (by simpa using a1)
        (sdiff_empty) rfl
      have hmem : (F.neighborFinset v).image (Function.update φ z 8) ∈
          (range 8).powersetCard 4 := by
        have h6 := mem_powersetCard.mp a2.1
        rw [card_neighborFinset_eq_degree, ← hv4] at h6
        refine mem_powersetCard.mpr ⟨fun a ha => ?_, h6.2⟩
        obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
        rw [mem_neighborFinset] at hy
        have hyz : y ≠ z := fun e => no_adj_of_degree_eq_zero hz v (e ▸ hy.symm)
        rw [Function.update_of_ne hyz]
        exact mem_range.mpr (hφ.2.1 y (by simp [hyz, hy.ne.symm]))
      obtain ⟨M', hM', _⟩ := (cX8.sound (h.fits (by norm_num) (by norm_num) hV (by decide)
        (by norm_num)) hF ⟨ins 8 0 M, (by decide +kernel : ∀ M ∈ listN8, ins 8 0 M ∈ listM8) M hM,
          _, mem_subs hmem, a2.2.inCode⟩).elim hF (by simp)
      exact absurd hM' (by simp)
    · push Not at hz
      refine h.no_code cDL10 (by norm_num) (by norm_num) hV (by decide) (by norm_num)
        (fun _ => hz) hF (u10 ⟨hV, hz, by omega, fun x => ?_⟩ hF)
      by_cases hx5 : 4 < F.degree x
      · have := h.2 x hx5; omega
      · omega
  · exact hF (s10 hV (le_three h4) h1)

lemma v11 {F : SimpleGraph V} (hV : Fintype.card V = 11) (h : Capped F 4 12 15)
    (hF : ¬ SelfPacks F) : IsException F := by
  have h1 := h.1
  by_cases h4 : ∃ x, 4 ≤ F.degree x
  · exfalso
    obtain ⟨x, hx⟩ := h4
    have : Nonempty V := ⟨x⟩
    obtain ⟨v, hv⟩ := exists_max F
    have hv4 := hx.trans (hv x)
    by_cases hz : ∃ z, F.degree z = 0
    · obtain ⟨z, hz⟩ := hz
      obtain ⟨hvz, h2, h3, h5⟩ := exists_del_two hF hz hv4
      rcases hv4.eq_or_lt with hv4 | hv5
      · exact h2 (v9 (by omega) ⟨by omega, fun y hy => by
          have := degLE_del (hv4 ▸ hv) _ y; omega⟩)
      · have := h.2 v hv5
        exact h2 (packs_of_esz (by omega))
    · push Not at hz
      refine h.no_code cDL11 (by norm_num) (by norm_num) hV (by decide) (by norm_num)
        (fun _ => hz) hF (u11 ⟨hV, hz, by omega, fun x => ?_⟩ hF)
      by_cases hx5 : 4 < F.degree x
      · have := h.2 x hx5; omega
      · omega
  · exact s11 hV (le_three h4) h1 hF

lemma v12 {F : SimpleGraph V} (hV : Fintype.card V = 12) (h14 : esz F ≤ 14)
    (h : ∀ x, esz F + F.degree x ≤ 17) : SelfPacks F := by
  by_contra hF
  by_cases h4 : ∃ x, 4 ≤ F.degree x
  · obtain ⟨x, hx⟩ := h4
    have : Nonempty V := ⟨x⟩
    obtain ⟨v, hv⟩ := exists_max F
    have hv4 := hx.trans (hv x)
    have hhv := h v
    by_cases hz : ∃ z, F.degree z = 0
    · obtain ⟨z, hz⟩ := hz
      obtain ⟨-, h2, h3, h5⟩ := exists_del_two hF hz hv4
      refine h2 (v10 (by omega) ⟨by omega, fun y _ => ?_⟩)
      have := degLE_del hv {v, z} y
      omega
    · push Not at hz
      have h1 : Capped F 4 14 18 := ⟨by omega, fun y _ => by have := h y; omega⟩
      exact h1.no_code cDL12 (by norm_num) (by norm_num) hV (by decide) (by norm_num)
        (fun _ => hz) hF (u12 ⟨hV, hz, by omega, fun y => by have := h y; omega⟩ hF)
  · exact hF (packs_of_descent cDT12 (by norm_num) (by norm_num) hV (by decide) (le_three h4)
      (by omega) (t12 hV (le_three h4)))

/-! ## Levels thirteen and fourteen -/

/-- Deletion of a component `K₂` and a vertex of maximum degree. -/
lemma Exact.del_edge {F : SimpleGraph V} {m D : ℕ} (h : Exact F m D) (hD : 4 ≤ D) {p q v : V}
    (hpq : F.Adj p q) (hp : F.degree p = 1) (hq : F.degree q = 1) (hv : F.degree v = D) :
    v ≠ p ∧ v ≠ q ∧ ¬ SelfPacks (del F {p, q, v}) ∧ esz (del F {p, q, v}) + 2 * D + 1 ≤ m + 7 ∧
      Fintype.card {x // x ∉ ({p, q, v} : Finset V)} = m - 3 := by
  have hvp : v ≠ p := by rintro rfl; omega
  have hvq : v ≠ q := by rintro rfl; omega
  have h1 := edges_del_edge F hpq hvp hvq
  have h2 := h.size
  refine ⟨hvp, hvq, fun hs => h.np (selfPacks_of_edge (nbr_unique hp hpq)
    (nbr_unique hq hpq.symm) hvp hvq (packOff_of_del hs)), by omega, ?_⟩
  rw [card_del, h.card, card_insert_of_notMem (by simp [hpq.ne, hvp.symm]), card_pair hvq.symm]

/-- A vertex of degree two with two neighbours of degree two can be deleted. -/
lemma Exact.obeys_two {F : SimpleGraph V} {m : ℕ} (h : Exact F (m + 1) 4) (hm : 12 ≤ m)
    (hO : Obeys F (leafRule (m + 1)) false) (h1 : ∀ x, F.degree x ≠ 1)
    (hprev : ∀ u, Level (del F {u}) m → esz (del F {u}) ≤ m + 2 → SelfPacks (del F {u})) :
    Obeys F (leafRule (m + 1)) true := by
  refine ⟨hO.1, fun _ x hx => ?_⟩
  by_contra hc
  push Not at hc
  have hx2 : F.degree x = 2 := by have := h.iso x; have := h1 x; omega
  have hs := h.size
  have he := edges_del_of_mem F (mem_singleton_self x)
  refine h.np (selfPacks_of_insert (D := 4) (δ := 2) h.le
    (fun y hy => Nat.lt_succ_iff.mp (hc y hy)) (by norm_num) (by rw [h.card]; omega)
    (packOff_of_del (hprev x ⟨by rw [card_del_one, h.card]; rfl, iso_del h.iso fun w _ => h1 w,
      by omega, fun y => ?_⟩ (by omega))))
  have := degLE_del h.le {x} y
  omega

lemma u13 {F : SimpleGraph V} (h : Level F 13) : SelfPacks F := by
  by_contra hF
  have hfalse : ¬ ∃ M ∈ ([] : List ℕ), InCode F 13 M := by simp
  by_cases h4 : ∃ x, 4 ≤ F.degree x
  · refine hfalse (h.exact (by norm_num) (by norm_num) hF h4 fun F' D hD hD' hE => ?_)
    rcases leaf_or_obeys F' 13 with hl | hO
    · exact hE.ext hD (by norm_num) (by decide) cX13 (fun u => u12) hl
    have h1 : ∀ x, F'.degree x ≠ 1 := by
      intro u hu
      obtain ⟨w, huw, -⟩ := exists_leaf_nbr hu
      have hw : F'.degree w = 1 := by
        by_contra hw
        exact (hO.1 u w huw.ne.symm).1 (by
          rw [hu]
          change ifb (Nat.beq (F'.degree w) 1) 0 (ifb (Nat.beq (2 * F'.degree w) 13) 0 1) = 1
          simp only [ifb_eq, Nat.beq_eq]
          rw [ite_eq_right hw, ite_eq_right (by omega)]) huw
      obtain ⟨v, hv⟩ := hE.max
      obtain ⟨-, -, g1, g2, g3⟩ := hE.del_edge hD huw hu hw hv
      rcases Nat.lt_or_ge D 6 with h6 | h6
      · refine g1 (v10 (by omega) ⟨by omega, fun y _ => ?_⟩)
        have := degLE_del hE.le {u, w, v} y
        omega
      · exact g1 (packs_of_esz (by omega))
    interval_cases D
    · refine hE.cert (by norm_num) (by norm_num) (hE.obeys_two (by norm_num) hO h1
        fun u hu he => ?_) (Or.inr h1) cU13D4
      by_contra hn
      refine Capped.no_code cDL12 ⟨he, fun y hy => ?_⟩ (by norm_num) (by norm_num) hu.card
        (by decide) (by norm_num) (fun _ => hu.iso) hn (u12 hu hn)
      have := degLE_del hE.le {u} y
      omega
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inr h1) cU13D5
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inr h1)
        (no_vecs (lf := false) (by decide +kernel))
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inr h1)
        (no_vecs (lf := false) (by decide +kernel))
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inr h1)
        (no_vecs (lf := false) (by decide +kernel))
  · exact hF (packs_of_descent cDT13 (by norm_num) (by norm_num) h.card (by decide) (le_three h4)
      (by have := h.four; omega) (t13 h.card (le_three h4)))

lemma exception_eleven {F : SimpleGraph V} (hV : Fintype.card V = 11) (h : IsException F) :
    esz F = 12 ∧ InCode F 11 code11 := by
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · refine ⟨?_, fun x => (e x : ℕ), fun x y hxy => e.injective (Fin.ext hxy), fun x => (e x).2,
      fun x y hxy => ?_⟩
    · rw [esz_eq, e.card_edgeFinset_eq, k4s_two.1]
    · exact (by decide +kernel : ∀ a b : Fin 11, (k4s 2 11).Adj a b → Adj' code11 a b) _ _
        (e.map_rel_iff.mpr hxy)
  · have := Fintype.card_congr e.toEquiv
    rw [hV, Fintype.card_fin] at this
    omega

/-- Graphs of order fourteen with a component `K₂`. -/
lemma Exact.no_edge {F : SimpleGraph V} {D : ℕ} (h : Exact F 14 D) (hD : 4 ≤ D) {p q : V}
    (hpq : F.Adj p q) (hp : F.degree p = 1) (hq : F.degree q = 1) : False := by
  obtain ⟨v, hv⟩ := h.max
  obtain ⟨hvp, hvq, g1, g2, g3⟩ := h.del_edge hD hpq hp hq hv
  by_cases h6 : 6 ≤ D
  · exact g1 (packs_of_esz (by omega))
  obtain ⟨h12, hin⟩ := exception_eleven g3 (v11 g3 ⟨by omega, fun y _ => by
    have := degLE_del h.le {p, q, v} y; omega⟩ g1)
  obtain rfl : D = 4 := by omega
  obtain ⟨φ, hφ⟩ := exists_lab_of_del hin
  have hqN : F.neighborFinset q \ {p, v} = ∅ := by
    rw [sdiff_eq_empty_iff_subset]
    intro y hy
    rw [mem_neighborFinset] at hy
    simp [nbr_unique hq hpq.symm y hy]
  have hpN : F.neighborFinset p \ {v} = {q} := by
    ext y
    rw [mem_sdiff, mem_neighborFinset, mem_singleton, mem_singleton]
    exact ⟨fun hy => nbr_unique hp hpq y hy.1, fun hy => hy ▸ ⟨hpq, hvq.symm⟩⟩
  have a1 := (Lab.add (u := q) (s := {p, v}) (i := 11) (by norm_num)
    (by simp [hpq.ne.symm, hvq.symm])
    (by rwa [insert_comm]) hqN rfl).2
  rw [image_empty, sum_empty] at a1
  have a2 := (Lab.add (u := p) (s := {v}) (i := 12) (by norm_num)
    (by simpa using hvp.symm) a1 hpN rfl).2
  rw [image_singleton, Function.update_self, sum_singleton] at a2
  have a3 := Lab.add (s := ∅) (i := 13) (by norm_num) (notMem_empty v)
    (by simpa using a2) sdiff_empty rfl
  have hw := mem_subs a3.1
  rw [card_neighborFinset_eq_degree, hv] at hw
  obtain ⟨M, hM, _⟩ := (cX14K.sound ((h.level hD).fits (by norm_num) (by norm_num) (by decide))
    h.np ⟨_, (by decide +kernel : ins 12 (2 ^ 11) (ins 11 0 code11) ∈ listK13), _, hw,
      a3.2.inCode⟩).elim h.np fun _ => h.iso
  exact absurd hM (by simp)

lemma u14 {F : SimpleGraph V} (h : Level F 14) : SelfPacks F := by
  by_contra hF
  by_cases h4 : ∃ x, 4 ≤ F.degree x
  · refine absurd (h.exact (L := []) (by norm_num) (by norm_num) hF h4
      fun F' D hD hD' hE => ?_) (by simp)
    rcases leaf_or_obeys F' 14 with ⟨u, w, huw, hu, hw, hw'⟩ | hO
    · obtain ⟨g1, g2⟩ := hE.del_leaf hD huw hu hw hw'
      exact absurd (u13 g1) g2
    have h1 : D < 7 → ∀ x, F'.degree x ≠ 1 := by
      intro h7 u hu
      obtain ⟨w, huw, -⟩ := exists_leaf_nbr hu
      refine hE.no_edge hD huw hu ?_
      by_contra hw
      have := hE.le w
      exact (hO.1 u w huw.ne.symm).1 (by
        rw [hu]
        change ifb (Nat.beq (F'.degree w) 1) 0 (ifb (Nat.beq (2 * F'.degree w) 14) 0 1) = 1
        simp only [ifb_eq, Nat.beq_eq]
        rw [ite_eq_right hw, ite_eq_right (by omega)]) huw
    interval_cases D
    · exact hE.cert (by norm_num) (by norm_num) (hE.obeys_two (by norm_num) hO
        (h1 (by norm_num)) fun u hu _ => u13 hu) (Or.inr (h1 (by norm_num))) cU14D4
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inr (h1 (by norm_num))) cU14D5
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inr (h1 (by norm_num)))
        (no_vecs (lf := false) (by decide +kernel))
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU14D7
    · exact hE.cert (by norm_num) (by norm_num) hO (Or.inl rfl) cU14D8
  · have hx := exists_low (le_three h4) (by have := h.four; have := h.card; omega)
    have h18 := h.four
    have hE := s14 h.card (le_three h4) (by omega) hF
    rcases hE with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · have := Fintype.card_congr e.toEquiv
      rw [h.card, Fintype.card_fin] at this
      omega
    · refine h.iso (e.symm 13) ?_
      rw [e.symm.degree_eq]
      decide +kernel

/-! ## The bound of the conjecture -/

/-- The case of maximum degree at least four. -/
theorem small_main {F : SimpleGraph V} (hn : Fintype.card V ≤ 14)
    (h : ∀ x, esz F + F.degree x + 7 ≤ 2 * Fintype.card V) (h4 : ∃ x, 4 ≤ F.degree x)
    (hF : ¬ SelfPacks F) : IsException F := by
  obtain ⟨x, hx⟩ := h4
  have : Nonempty V := ⟨x⟩
  obtain ⟨v, hv⟩ := exists_max F
  have hv4 := hx.trans (hv x)
  have hhv := h v
  rcases Nat.lt_or_ge (Fintype.card V) 10 with h9 | h10
  · exact absurd (packs_of_esz (by omega)) hF
  -- without an isolated vertex
  have iso : (∀ x, F.degree x ≠ 0) ∨ ∃ s : Finset V, ¬ SelfPacks (del F s) ∧
      Fintype.card {x // x ∉ s} = Fintype.card V - 2 ∧ esz (del F s) + F.degree v ≤ esz F ∧
      DegLE (del F s) (F.degree v) := by
    by_cases hz : ∃ z, F.degree z = 0
    · obtain ⟨z, hz⟩ := hz
      obtain ⟨-, h2, h3, h5⟩ := exists_del_two hF hz hv4
      exact Or.inr ⟨_, h2, h5, h3, degLE_del hv _⟩
    · push Not at hz
      exact Or.inl hz
  interval_cases hV : Fintype.card V
  · exact absurd (v10 hV ⟨by omega, fun y _ => by have := h y; omega⟩) hF
  · exact v11 hV ⟨by omega, fun y _ => by have := h y; omega⟩ hF
  · exfalso
    exact hF (v12 hV (by omega) fun y => by have := h y; omega)
  · exfalso
    rcases iso with hz | ⟨s, g1, g2, g3, g4⟩
    · exact hF (u13 ⟨hV, hz, by omega, fun y => by have := h y; omega⟩)
    · have g5 : Fintype.card {x // x ∉ s} = 11 := by omega
      have := (exception_eleven g5
        (v11 g5 ⟨by omega, fun y _ => by have := g4 y; omega⟩ g1)).1
      omega
  · exfalso
    rcases iso with hz | ⟨s, g1, g2, g3, g4⟩
    · exact hF (u14 ⟨hV, hz, by omega, fun y => by have := h y; omega⟩)
    · have g5 : Fintype.card {x // x ∉ s} = 12 := by omega
      exact g1 (v12 g5 (by omega) fun y => by have := g4 y; omega)

end ZakSelfEmbedding
