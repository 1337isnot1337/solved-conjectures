import Conjectures.LinearChordFraction.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.List.Chain
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Components inside a vertex set, and counting connected sets

`comp O W x` is the component of `x` in the subgraph of `O` induced by `W`; `rt O W` is the set
of component minima.  We prove the per-component local-sparsity bound and the generating-function
estimate `∑_{W ⊆ V} y^|W| x^{#components} ≤ (1+x)^|V|` for `y ≤ 1/(2(Δ+1)²)`.
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

/-- Adjacency inside `W`. -/
def RelW (O : SimpleGraph ℕ) (W : Finset ℕ) (a b : ℕ) : Prop := O.Adj a b ∧ a ∈ W ∧ b ∈ W

/-- Reachability inside `W`. -/
def ReachW (O : SimpleGraph ℕ) (W : Finset ℕ) : ℕ → ℕ → Prop := Relation.ReflTransGen (RelW O W)

variable {O : SimpleGraph ℕ}

lemma reachW_symm {W : Finset ℕ} {a b : ℕ} (h : ReachW O W a b) : ReachW O W b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.1.symm, hbc.2.2, hbc.2.1⟩ ih

lemma reachW_trans {W : Finset ℕ} {a b c : ℕ} (h1 : ReachW O W a b) (h2 : ReachW O W b c) :
    ReachW O W a c := Relation.ReflTransGen.trans h1 h2

lemma reachW_mem {W : Finset ℕ} {a b : ℕ} (h : ReachW O W a b) (ha : a ∈ W) : b ∈ W := by
  induction h with
  | refl => exact ha
  | tail _ hbc _ => exact hbc.2.2

/-- The component of `x` inside `W`. -/
def comp (O : SimpleGraph ℕ) (W : Finset ℕ) (x : ℕ) : Finset ℕ := W.filter (ReachW O W x)

/-- Minima of the components of `W`. -/
def rt (O : SimpleGraph ℕ) (W : Finset ℕ) : Finset ℕ :=
  W.filter (fun x => ∀ y ∈ W, ReachW O W x y → x ≤ y)

lemma comp_sub (W : Finset ℕ) (x : ℕ) : comp O W x ⊆ W := Finset.filter_subset _ _

lemma mem_comp_self {W : Finset ℕ} {x : ℕ} (hx : x ∈ W) : x ∈ comp O W x :=
  Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩

lemma rt_sub (W : Finset ℕ) : rt O W ⊆ W := Finset.filter_subset _ _

lemma exists_root {W : Finset ℕ} {v : ℕ} (hv : v ∈ W) : ∃ ρ ∈ rt O W, v ∈ comp O W ρ := by
  have hne : (comp O W v).Nonempty := ⟨v, mem_comp_self hv⟩
  set ρ := (comp O W v).min' hne with hρ
  have hρmem : ρ ∈ comp O W v := Finset.min'_mem _ _
  have hρW : ρ ∈ W := (Finset.mem_filter.mp hρmem).1
  have hvρ : ReachW O W v ρ := (Finset.mem_filter.mp hρmem).2
  refine ⟨ρ, Finset.mem_filter.mpr ⟨hρW, ?_⟩, Finset.mem_filter.mpr ⟨hv, reachW_symm hvρ⟩⟩
  intro y hy hρy
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy, reachW_trans hvρ hρy⟩)

lemma comp_disjoint {W : Finset ℕ} {ρ ρ' : ℕ} (hρ : ρ ∈ rt O W) (hρ' : ρ' ∈ rt O W)
    (hne : ρ ≠ ρ') : Disjoint (comp O W ρ) (comp O W ρ') := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  have h1 := (Finset.mem_filter.mp hv).2
  have h2 := (Finset.mem_filter.mp hv').2
  have h12 : ReachW O W ρ ρ' := reachW_trans h1 (reachW_symm h2)
  have a := (Finset.mem_filter.mp hρ).2 ρ' (rt_sub W hρ') h12
  have b := (Finset.mem_filter.mp hρ').2 ρ (rt_sub W hρ) (reachW_symm h12)
  exact hne (le_antisymm a b)

lemma comp_pairwise (W : Finset ℕ) : ((rt O W : Finset ℕ) : Set ℕ).PairwiseDisjoint (comp O W) :=
  fun _ hρ _ hρ' hne => comp_disjoint hρ hρ' hne

lemma biUnion_comp (W : Finset ℕ) : (rt O W).biUnion (comp O W) = W := by
  ext v
  constructor
  · intro hv
    obtain ⟨ρ, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact comp_sub W ρ hv
  · intro hv
    obtain ⟨ρ, hρ, hvρ⟩ := exists_root (O := O) hv
    exact Finset.mem_biUnion.mpr ⟨ρ, hρ, hvρ⟩

lemma card_eq_sum_comp (W : Finset ℕ) : W.card = ∑ ρ ∈ rt O W, (comp O W ρ).card := by
  conv_lhs => rw [← biUnion_comp (O := O) W]
  exact Finset.card_biUnion (comp_pairwise W)

lemma ep_le_sum_comp (W : Finset ℕ) : ep O W ≤ ∑ ρ ∈ rt O W, ep O (comp O W ρ) := by
  unfold ep
  have hsub : (W ×ˢ W).filter (fun q => O.Adj q.1 q.2) ⊆ (rt O W).biUnion
      (fun ρ => ((comp O W ρ) ×ˢ (comp O W ρ)).filter (fun q => O.Adj q.1 q.2)) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨ρ, hρ, hx⟩ := exists_root (O := O) hq.1.1
    refine Finset.mem_biUnion.mpr ⟨ρ, hρ, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    have hxr := (Finset.mem_filter.mp hx).2
    exact ⟨⟨hx, Finset.mem_filter.mpr ⟨hq.1.2,
      Relation.ReflTransGen.tail hxr ⟨hq.2, hq.1.1, hq.1.2⟩⟩⟩, hq.2⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Reachability inside `W` from `ρ` stays in the component of `ρ`. -/
lemma reach_comp {W : Finset ℕ} {ρ v : ℕ} (_hρ : ρ ∈ W) (h : ReachW O W ρ v) :
    ReachW O (comp O W ρ) ρ v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    refine Relation.ReflTransGen.tail ih ⟨hbc.1, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hbc.2.1, hb⟩
    · exact Finset.mem_filter.mpr ⟨hbc.2.2, Relation.ReflTransGen.tail hb hbc⟩

/-- Local sparsity applied to each component. -/
lemma LS.comp_bound {σ a : ℝ} (h : LS O a σ) (W : Finset ℕ) (hW : (W.card : ℝ) ≤ a) :
    (ep O W : ℝ) ≤ 2 * (1 + σ) * W.card - 2 * (rt O W).card := by
  have h1 : (ep O W : ℝ) ≤ ∑ ρ ∈ rt O W, (ep O (comp O W ρ) : ℝ) := by
    exact_mod_cast ep_le_sum_comp W
  have h2 : ∀ ρ ∈ rt O W, (ep O (comp O W ρ) : ℝ) ≤ 2 * (1 + σ) * (comp O W ρ).card - 2 := by
    intro ρ hρ
    apply h _ ⟨ρ, mem_comp_self (rt_sub W hρ)⟩
    have : (comp O W ρ).card ≤ W.card := Finset.card_le_card (comp_sub W ρ)
    have : ((comp O W ρ).card : ℝ) ≤ W.card := by exact_mod_cast this
    linarith
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h3
  have h4 : (W.card : ℝ) = ∑ ρ ∈ rt O W, ((comp O W ρ).card : ℝ) := by
    exact_mod_cast card_eq_sum_comp W
  rw [h4]
  linarith

/-! ### Walks as lists and connected sets -/

/-- Lists `[v_n, …, v_0]` with `v_0 = ρ`, consecutive entries adjacent, all entries in `V`. -/
def Wk (O : SimpleGraph ℕ) (V : Finset ℕ) (ρ : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[ρ]}
  | n + 1 => (Wk O V ρ n).biUnion (fun l => (nb O V (l.headD ρ)).image (fun y => y :: l))

lemma card_Wk_le (V : Finset ℕ) (ρ Δ : ℕ) (hΔ : ∀ v, (nb O V v).card ≤ Δ) (n : ℕ) :
    (Wk O V ρ n).card ≤ Δ ^ n := by
  induction n with
  | zero => simp [Wk]
  | succ n ih =>
    simp only [Wk]
    calc _ ≤ ∑ l ∈ Wk O V ρ n, ((nb O V (l.headD ρ)).image (fun y => y :: l)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ Wk O V ρ n, Δ :=
          Finset.sum_le_sum (fun l _ => (Finset.card_image_le).trans (hΔ _))
      _ = (Wk O V ρ n).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Δ ^ n * Δ := Nat.mul_le_mul_right _ ih
      _ = Δ ^ (n + 1) := by ring

lemma mem_Wk {V : Finset ℕ} {ρ : ℕ} : ∀ (n : ℕ) (l : List ℕ), l.length = n + 1 →
    l.getLast? = some ρ → l.IsChain O.Adj → (∀ v ∈ l, v ∈ V) → l ∈ Wk O V ρ n := by
  intro n
  induction n with
  | zero =>
    intro l hl hlast _ _
    match l, hl with
    | [a], _ => simp at hlast; simp [Wk, hlast]
  | succ n ih =>
    intro l hl hlast hch hV
    match l, hl with
    | a :: b :: l', hl =>
      simp only [Wk]
      refine Finset.mem_biUnion.mpr ⟨b :: l', ?_, ?_⟩
      · apply ih
        · simp at hl ⊢; omega
        · simpa using hlast
        · exact (List.isChain_cons_cons.mp hch).2
        · intro v hv; exact hV v (List.mem_cons_of_mem _ hv)
      · refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
        rw [List.headD_cons, nb, Finset.mem_filter]
        exact ⟨hV a (by simp), (List.isChain_cons_cons.mp hch).1.symm⟩

/-- Connected subsets of `V` containing `ρ`. -/
def Conn (O : SimpleGraph ℕ) (V : Finset ℕ) (ρ : ℕ) : Finset (Finset ℕ) :=
  V.powerset.filter (fun C => ρ ∈ C ∧ ∀ v ∈ C, ReachW O C ρ v)

lemma exists_exit {r : ℕ → ℕ → Prop} {S : Finset ℕ} {a b : ℕ} (h : Relation.ReflTransGen r a b)
    (ha : a ∈ S) (hb : b ∉ S) : ∃ c d, r c d ∧ c ∈ S ∧ d ∉ S := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b' c' _ hbc ih =>
    by_cases hb' : b' ∈ S
    · exact ⟨b', c', hbc, hb', hb⟩
    · exact ih hb'

/-- A connected set of size `u` is covered by a walk of length `2(u-1)` ending at the root. -/
lemma cover_walk {V C : Finset ℕ} {ρ : ℕ} (hC : C ∈ Conn O V ρ) :
    ∃ l ∈ Wk O V ρ (2 * (C.card - 1)), l.toFinset = C := by
  obtain ⟨hCV, hρ, hconn⟩ := by simpa [Conn] using hC
  have key : ∀ n, 1 ≤ n → n ≤ C.card → ∃ S ⊆ C, S.card = n ∧ ∃ l : List ℕ,
      l.length = 2 * (n - 1) + 1 ∧ l.getLast? = some ρ ∧ l.IsChain O.Adj ∧ l.toFinset = S := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _ hn
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        exact ⟨{ρ}, by simpa using hρ, by simp, [ρ], by simp, by simp, by simp, by simp⟩
      obtain ⟨S, hSC, hScard, l, hlen, hlast, hch, hlS⟩ := ih hpos (by omega)
      have hρS : ρ ∈ S := by
        rw [← hlS]; exact List.mem_toFinset.mpr (List.mem_of_getLast? hlast)
      obtain ⟨x, hxC, hxS⟩ : ∃ x ∈ C, x ∉ S := by
        by_contra hcon
        push Not at hcon
        have := Finset.card_le_card hcon
        omega
      obtain ⟨s, c, hsc, hsS, hcS⟩ := exists_exit (hconn x hxC) hρS hxS
      have hsl : s ∈ l := by rw [← List.mem_toFinset, hlS]; exact hsS
      obtain ⟨l1, l2, hl12⟩ := List.append_of_mem hsl
      refine ⟨insert c S, ?_, ?_, l1 ++ s :: c :: s :: l2, ?_, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hsc.2.2 hSC
      · rw [Finset.card_insert_of_notMem hcS, hScard]
      · have := congrArg List.length hl12
        simp only [List.length_append, List.length_cons] at this ⊢
        omega
      · rw [hl12] at hlast
        cases l2 with
        | nil => simpa using hlast
        | cons z l2' => simpa using hlast
      · rw [hl12] at hch
        rw [List.isChain_split] at hch ⊢
        refine ⟨hch.1, ?_⟩
        rw [List.isChain_cons_cons, List.isChain_cons_cons]
        exact ⟨hsc.1, hsc.1.symm, hch.2⟩
      · rw [← hlS, hl12]
        ext v
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_insert]
        tauto
  obtain ⟨S, hSC, hScard, l, hlen, hlast, hch, hlS⟩ :=
    key C.card (Finset.card_pos.mpr ⟨ρ, hρ⟩) le_rfl
  have hSeq : S = C := Finset.eq_of_subset_of_card_le hSC (by omega)
  refine ⟨l, mem_Wk _ l hlen hlast hch ?_, hlS.trans hSeq⟩
  intro v hv
  exact hCV (hSC (by rw [← hlS]; exact List.mem_toFinset.mpr hv))

lemma card_conn_le (V : Finset ℕ) (ρ Δ u : ℕ) (hΔ : ∀ v, (nb O V v).card ≤ Δ) :
    ((Conn O V ρ).filter (fun C => C.card = u)).card ≤ Δ ^ (2 * (u - 1)) := by
  have hsub : (Conn O V ρ).filter (fun C => C.card = u) ⊆
      (Wk O V ρ (2 * (u - 1))).image List.toFinset := by
    intro C hC
    obtain ⟨hC, hu⟩ := Finset.mem_filter.mp hC
    obtain ⟨l, hl, hlC⟩ := cover_walk hC
    rw [hu] at hl
    exact Finset.mem_image.mpr ⟨l, hl, hlC⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (card_Wk_le V ρ Δ hΔ _))

/-- The generating function of connected sets through a fixed vertex is at most one. -/
lemma sum_conn_le_one (V : Finset ℕ) (ρ Δ : ℕ) (hΔ : ∀ v, (nb O V v).card ≤ Δ) (y : ℝ)
    (hy0 : 0 ≤ y) (hy : y * (2 * ((Δ : ℝ) + 1) ^ 2) ≤ 1) :
    ∑ C ∈ Conn O V ρ, y ^ C.card ≤ 1 := by
  have hmaps : ∀ C ∈ Conn O V ρ, C.card ∈ Finset.range (V.card + 1) := by
    intro C hC
    have : C ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card this))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hΔ' : ∀ v, (nb O V v).card ≤ Δ + 1 := fun v => (hΔ v).trans (Nat.le_succ _)
  have hterm : ∀ u ∈ Finset.range (V.card + 1),
      ∑ C ∈ (Conn O V ρ).filter (fun C => C.card = u), y ^ C.card ≤
        (if u = 0 then 0 else y * (1 / 2) ^ (u - 1)) := by
    intro u _
    rw [Finset.sum_congr rfl (fun C hC => by rw [(Finset.mem_filter.mp hC).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    split_ifs with hu
    · subst hu
      have : (Conn O V ρ).filter (fun C => C.card = 0) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro C hC h0
        have := (Finset.mem_filter.mp hC).2.1
        rw [Finset.card_eq_zero] at h0
        subst h0; simp at this
      rw [this]; simp
    · have hc := card_conn_le V ρ (Δ + 1) u hΔ'
      have hc' : (((Conn O V ρ).filter (fun C => C.card = u)).card : ℝ) ≤
          (((Δ : ℝ) + 1) ^ 2) ^ (u - 1) := by
        rw [← pow_mul]; exact_mod_cast hc
      have hyu : y ^ u = y * y ^ (u - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hyu]
      have hb : ((Δ : ℝ) + 1) ^ 2 * y ≤ 1 / 2 := by nlinarith
      have h2 : (((Δ : ℝ) + 1) ^ 2) ^ (u - 1) * y ^ (u - 1) ≤ (1 / 2) ^ (u - 1) := by
        rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity) hb
      calc (((Conn O V ρ).filter (fun C => C.card = u)).card : ℝ) * (y * y ^ (u - 1))
          ≤ (((Δ : ℝ) + 1) ^ 2) ^ (u - 1) * (y * y ^ (u - 1)) := by
            apply mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = y * ((((Δ : ℝ) + 1) ^ 2) ^ (u - 1) * y ^ (u - 1)) := by ring
        _ ≤ y * (1 / 2) ^ (u - 1) := mul_le_mul_of_nonneg_left h2 hy0
  calc _ ≤ ∑ u ∈ Finset.range (V.card + 1), (if u = 0 then 0 else y * (1 / 2 : ℝ) ^ (u - 1)) :=
        Finset.sum_le_sum hterm
    _ = ∑ u ∈ Finset.range V.card, y * (1 / 2 : ℝ) ^ u := by
        rw [Finset.sum_range_succ']
        simp
    _ = y * ∑ u ∈ Finset.range V.card, (1 / 2 : ℝ) ^ u := by rw [Finset.mul_sum]
    _ ≤ y * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hy0
    _ ≤ 1 := by
        have h1 : (1 : ℝ) ≤ ((Δ : ℝ) + 1) ^ 2 := by
          have : (1 : ℝ) ≤ (Δ : ℝ) + 1 := by linarith [(Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)]
          nlinarith
        have h2 : y * 2 ≤ y * (2 * ((Δ : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hy0
        linarith

lemma comp_mem_conn {V W : Finset ℕ} (hWV : W ⊆ V) {ρ : ℕ} (hρ : ρ ∈ W) :
    comp O W ρ ∈ Conn O V ρ := by
  simp only [Conn, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨(comp_sub W ρ).trans hWV, mem_comp_self hρ, ?_⟩
  intro v hv
  exact reach_comp hρ (Finset.mem_filter.mp hv).2

/-- Generating function over sets with a prescribed root set. -/
lemma sum_rt_eq_le (V R : Finset ℕ) (y : ℝ) (hy0 : 0 ≤ y) :
    ∑ W ∈ V.powerset.filter (fun W => rt O W = R), y ^ W.card ≤
      ∏ ρ ∈ R, ∑ C ∈ Conn O V ρ, y ^ C.card := by
  set 𝒲 := V.powerset.filter (fun W => rt O W = R) with h𝒲
  let g : Finset ℕ → ((ρ : ℕ) → ρ ∈ R → Finset ℕ) := fun W ρ _ => comp O W ρ
  have hpow : ∀ W ∈ 𝒲, y ^ W.card = ∏ x ∈ R.attach, y ^ (g W x.1 x.2).card := by
    intro W hW
    have hR := (Finset.mem_filter.mp hW).2
    rw [Finset.prod_attach R (fun ρ => y ^ (comp O W ρ).card), Finset.prod_pow_eq_pow_sum,
      ← hR, ← card_eq_sum_comp]
  have hinj : Set.InjOn g 𝒲 := by
    intro W hW W' hW' heq
    have hR := (Finset.mem_filter.mp hW).2
    have hR' := (Finset.mem_filter.mp hW').2
    have key : ∀ (A B : Finset ℕ), rt O A = R → rt O B = R → g A = g B → A ⊆ B := by
      intro A B hA hB hAB v hv
      obtain ⟨ρ, hρ, hvρ⟩ := exists_root (O := O) hv
      have hρR : ρ ∈ R := hA ▸ hρ
      have := congrFun (congrFun hAB ρ) hρR
      simp only [g] at this
      rw [this] at hvρ
      exact comp_sub B ρ hvρ
    exact Finset.Subset.antisymm (key W W' hR hR' heq) (key W' W hR' hR heq.symm)
  have hmaps : ∀ W ∈ 𝒲, g W ∈ R.pi (Conn O V) := by
    intro W hW
    rw [Finset.mem_pi]
    intro ρ hρ
    have hR := (Finset.mem_filter.mp hW).2
    have hWV : W ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
    exact comp_mem_conn hWV (rt_sub W (hR ▸ hρ))
  calc ∑ W ∈ 𝒲, y ^ W.card = ∑ W ∈ 𝒲, ∏ x ∈ R.attach, y ^ (g W x.1 x.2).card :=
        Finset.sum_congr rfl hpow
    _ = ∑ p ∈ 𝒲.image g, ∏ x ∈ R.attach, y ^ (p x.1 x.2).card := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ p ∈ R.pi (Conn O V), ∏ x ∈ R.attach, y ^ (p x.1 x.2).card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hp
          exact hmaps W hW
        · intro _ _ _; positivity
    _ = ∏ ρ ∈ R, ∑ C ∈ Conn O V ρ, y ^ C.card :=
        (Finset.prod_sum R (Conn O V) (fun _ C => y ^ C.card)).symm

/-- **Generating function estimate.** -/
theorem sum_powerset_rt_le (V : Finset ℕ) (Δ : ℕ) (hΔ : ∀ v, (nb O V v).card ≤ Δ) (y x : ℝ)
    (hy0 : 0 ≤ y) (hy : y * (2 * ((Δ : ℝ) + 1) ^ 2) ≤ 1) (hx : 0 ≤ x) :
    ∑ W ∈ V.powerset, y ^ W.card * x ^ (rt O W).card ≤ (1 + x) ^ V.card := by
  have hmaps : ∀ W ∈ V.powerset, rt O W ∈ V.powerset := fun W hW =>
    Finset.mem_powerset.mpr ((rt_sub W).trans (Finset.mem_powerset.mp hW))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc _ = ∑ R ∈ V.powerset, x ^ R.card *
        ∑ W ∈ V.powerset.filter (fun W => rt O W = R), y ^ W.card := by
        apply Finset.sum_congr rfl
        intro R _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro W hW
        rw [(Finset.mem_filter.mp hW).2, mul_comm]
    _ ≤ ∑ R ∈ V.powerset, x ^ R.card * 1 := by
        apply Finset.sum_le_sum
        intro R _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc _ ≤ ∏ ρ ∈ R, ∑ C ∈ Conn O V ρ, y ^ C.card := sum_rt_eq_le V R y hy0
          _ ≤ 1 := by
              apply Finset.prod_le_one₀
              · intro _ _; positivity
              · intro ρ _; exact sum_conn_le_one V ρ Δ hΔ y hy0 hy
    _ = (x + 1) ^ V.card := by
        rw [← Finset.sum_pow_mul_eq_add_pow]
        simp
    _ = (1 + x) ^ V.card := by rw [add_comm]

end

end LinearChordFraction
