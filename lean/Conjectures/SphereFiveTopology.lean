import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Covers without triple points on a space whose circle-valued maps lift

On a compact connected space where every continuous map to the circle lifts to the line, take
finitely many closed sets that cover the space, with no three of them meeting. For every
continuous self-map `a`, one of the sets contains a connected subset with points `x` and `a x`.
-/

open Set Topology

namespace SphereFive

variable {S : Type*} [TopologicalSpace S]

/-- Continuous maps to the circle lift to the real line. -/
def Lifts (S : Type*) [TopologicalSpace S] : Prop :=
  ∀ c : C(S, Circle), ∃ F : C(S, ℝ), ∀ x, Circle.exp (F x) = c x

/-- A continuous integer-valued function is constant on a preconnected set. -/
theorem int_const {K : Set S} (hK : IsPreconnected K) {h : S → ℝ} (hc : ContinuousOn h K)
    (hZ : ∀ x ∈ K, ∃ n : ℤ, h x = n) {x y : S} (hx : x ∈ K) (hy : y ∈ K) : h x = h y := by
  have key : ∀ x ∈ K, ∀ y ∈ K, ¬ h x < h y := by
    intro x hx y hy hlt
    obtain ⟨a, ha⟩ := hZ x hx
    obtain ⟨b, hb⟩ := hZ y hy
    rw [ha, hb] at hlt
    have hab : a+1 ≤ b := by exact_mod_cast hlt
    have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    obtain ⟨z, hz, h1⟩ := hK.intermediate_value hx hy hc
      (show (a:ℝ)+1/2 ∈ Icc (h x) (h y) by rw [ha, hb]; constructor <;> linarith)
    obtain ⟨n, hn⟩ := hZ z hz
    rw [hn] at h1
    have h2 : (2*n : ℝ) = 2*a+1 := by linarith
    have h3 : 2*n = 2*a+1 := by exact_mod_cast h2
    omega
  exact le_antisymm (not_lt.mp (key y hy x hx)) (not_lt.mp (key x hx y hy))

/-- The part of the space outside a connected closed set splits according to a splitting of the
boundary. -/
theorem branch [NormalSpace S] (hl : Lifts S) {K L X Y : Set S} (hK : IsClosed K)
    (hL : IsClosed L) (hX : IsClosed X) (hY : IsClosed Y) (hKL : K ∪ L = univ)
    (hb : K ∩ L = X ∪ Y) (hXY : Disjoint X Y) (hKc : IsPreconnected K) :
    ∃ P P' : Set S, IsClosed P ∧ IsClosed P' ∧ P ∪ P' = L ∧ Disjoint P P' ∧
      P ∩ K = X ∧ P' ∩ K = Y := by
  classical
  obtain ⟨f, f0, f1, -⟩ := exists_continuous_zero_one_of_isClosed hY hX hXY.symm
  have hpi : (2*Real.pi : ℝ) ≠ 0 := by positivity
  let c : S → Circle := fun x => if x ∈ K then Circle.exp (2*Real.pi*f x) else 1
  have cL : ∀ x ∈ L, c x = 1 := by
    intro x hx
    by_cases h : x ∈ K
    · have h2 : x ∈ X ∪ Y := hb ▸ ⟨h, hx⟩
      simp only [c, h, ite_true]
      rcases h2 with h2 | h2
      · rw [f1 h2]; simp
      · rw [f0 h2]; simp
    · simp only [c, h, ite_false]
  have hc : Continuous c := by
    rw [← continuousOn_univ, ← hKL]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK hL
    · refine ContinuousOn.congr (f := fun x => Circle.exp (2*Real.pi*f x))
        (by fun_prop) fun x hx => ?_
      simp only [c, hx, ite_true]
    · exact continuousOn_const.congr cL
  obtain ⟨F, hF⟩ := hl ⟨c, hc⟩
  have FL : ∀ x ∈ L, ∃ n : ℤ, F x/(2*Real.pi) = n := by
    intro x hx
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp ((hF x).trans (cL x hx))
    exact ⟨n, by rw [hn]; field_simp⟩
  have FK : ∀ x ∈ K, ∃ n : ℤ, F x/(2*Real.pi)-f x = n := by
    intro x hx
    have h : Circle.exp (F x) = Circle.exp (2*Real.pi*f x) := by
      rw [hF x]; simp only [ContinuousMap.coe_mk, c, hx, ite_true]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp h
    exact ⟨n, by rw [hn]; field_simp; ring⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, ∀ x ∈ K, F x/(2*Real.pi)-f x = a := by
    rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, fun x hx => absurd hx (notMem_empty x)⟩
    · obtain ⟨a, ha⟩ := FK x hx
      exact ⟨a, fun y hy => (int_const hKc (by fun_prop) FK hy hx).trans ha⟩
  have cF : Continuous fun x => F x/(2*Real.pi) := by fun_prop
  refine ⟨L ∩ {x | F x/(2*Real.pi) = a+1}, L ∩ ({x | F x/(2*Real.pi) ≤ a+1/2} ∪
    {x | (a:ℝ)+3/2 ≤ F x/(2*Real.pi)}), hL.inter (isClosed_eq cF continuous_const),
    hL.inter ((isClosed_le cF continuous_const).union (isClosed_le continuous_const cF)),
    ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm (union_subset inter_subset_left inter_subset_left) fun x hx => ?_
    obtain ⟨n, hn⟩ := FL x hx
    rcases lt_trichotomy n (a+1) with h | h | h
    · right
      refine ⟨hx, Or.inl ?_⟩
      have h2 : (n:ℝ) ≤ a := by exact_mod_cast Int.lt_add_one_iff.mp h
      rw [mem_ofPred_eq, hn]; linarith
    · left
      refine ⟨hx, ?_⟩
      rw [mem_ofPred_eq, hn, h]; push_cast; ring
    · right
      refine ⟨hx, Or.inr ?_⟩
      have h2 : (a:ℝ)+1+1 ≤ n := by exact_mod_cast h
      rw [mem_ofPred_eq, hn]; linarith
  · rw [disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2 | h2⟩ <;> rw [mem_ofPred_eq] at h1 h2 <;> linarith
  · ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : x ∈ X ∪ Y := hb ▸ ⟨h3, h1⟩
      refine h4.resolve_right fun h5 => ?_
      have h6 := ha x h3
      rw [f0 h5, h2] at h6; simp at h6
    · intro h
      have h1 : x ∈ K ∩ L := hb ▸ Or.inl h
      refine ⟨⟨h1.2, ?_⟩, h1.1⟩
      have h6 := ha x h1.1
      rw [f1 h] at h6
      rw [mem_ofPred_eq]; simp only [Pi.one_apply] at h6; linarith
  · ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : x ∈ X ∪ Y := hb ▸ ⟨h3, h1⟩
      refine h4.resolve_left fun h5 => ?_
      have h6 := ha x h3
      rw [f1 h5] at h6; simp only [Pi.one_apply] at h6
      rcases h2 with h2 | h2 <;> rw [mem_ofPred_eq] at h2 <;> linarith
    · intro h
      have h1 : x ∈ K ∩ L := hb ▸ Or.inr h
      refine ⟨⟨h1.2, Or.inl ?_⟩, h1.1⟩
      have h6 := ha x h1.1
      rw [f0 h] at h6
      rw [mem_ofPred_eq]; simp only [Pi.zero_apply] at h6; linarith

/-- A preconnected set inside two disjoint closed sets that meets the first lies in it. -/
theorem sub_left {K P P' : Set S} (hK : IsPreconnected K) (hP : IsClosed P) (hP' : IsClosed P')
    (hd : Disjoint P P') (hs : K ⊆ P ∪ P') (hn : (K ∩ P).Nonempty) : K ⊆ P := by
  intro x hx
  by_contra h
  have h2 : x ∈ P' := (hs hx).resolve_left h
  obtain ⟨y, -, h3, h4⟩ := isPreconnected_closed_iff.mp hK P P' hP hP' hs hn ⟨x, hx, h2⟩
  exact disjoint_left.mp hd h3 h4

/-- The case of finitely many connected closed sets. -/
theorem connected_cover [NormalSpace S] [ConnectedSpace S] (hl : Lifts S) {ι : Type*}
    [Finite ι] {G : ι → Set S} (hG : ∀ i, IsClosed (G i)) (hGc : ∀ i, IsPreconnected (G i))
    (hGn : ∀ i, (G i).Nonempty) (hcov : ∀ x, ∃ i, x ∈ G i)
    (h3 : ∀ x i j k, i ≠ j → i ≠ k → j ≠ k → x ∈ G i → x ∈ G j → x ∉ G k)
    {a : S → S} (ha : Continuous a) (hi : ∀ i, ∀ x ∈ G i, a x ∉ G i) : False := by
  classical
  let L (k : ι) : Set S := {x | ∃ i, i ≠ k ∧ x ∈ G i}
  have hL (k : ι) : IsClosed (L k) := by
    have : L k = ⋃ i ∈ {i | i ≠ k}, G i := by ext x; simp [L]
    rw [this]; exact (toFinite _).isClosed_biUnion fun i _ => hG i
  have inL {k : ι} {x : S} (h : x ∉ G k) : x ∈ L k := by
    obtain ⟨i, hx⟩ := hcov x
    exact ⟨i, fun e => h (e ▸ hx), hx⟩
  have ex (k l : ι) : ∃ P P' : Set S, k ≠ l → IsClosed P ∧ IsClosed P' ∧ P ∪ P' = L k ∧
      Disjoint P P' ∧ P ∩ G k = G k ∩ G l ∧
        P' ∩ G k = G k ∩ {x | ∃ i, i ≠ k ∧ i ≠ l ∧ x ∈ G i} := by
    by_cases hkl : k = l
    · exact ⟨∅, ∅, fun h => absurd hkl h⟩
    have hY : IsClosed {x | ∃ i, i ≠ k ∧ i ≠ l ∧ x ∈ G i} := by
      have : {x | ∃ i, i ≠ k ∧ i ≠ l ∧ x ∈ G i} = ⋃ i ∈ {i | i ≠ k ∧ i ≠ l}, G i := by
        ext x; simp [and_assoc]
      rw [this]; exact (toFinite _).isClosed_biUnion fun i _ => hG i
    obtain ⟨P, P', h⟩ := branch hl (hG k) (hL k) ((hG k).inter (hG l)) ((hG k).inter hY)
      (eq_univ_of_forall fun x => by
        by_cases h : x ∈ G k
        · exact Or.inl h
        · exact Or.inr (inL h))
      (by
        ext x
        constructor
        · rintro ⟨h1, i, h2, h4⟩
          by_cases h5 : i = l
          · exact Or.inl ⟨h1, h5 ▸ h4⟩
          · exact Or.inr ⟨h1, i, h2, h5, h4⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, i, h2, -, h4⟩)
          · exact ⟨h1, l, Ne.symm hkl, h2⟩
          · exact ⟨h1, i, h2, h4⟩)
      (disjoint_left.mpr (by
        rintro x ⟨h1, h2⟩ ⟨-, i, h4, h5, h6⟩
        exact h3 x k l i hkl h4.symm h5.symm h1 h2 h6)) (hGc k)
    exact ⟨P, P', fun _ => h⟩
  choose P P' hP using ex
  have clop {Z : Set S} (h1 : IsClosed Z) (h2 : IsClosed Zᶜ) (hn : ∃ x, x ∉ Z) (x : S) :
      x ∉ Z := by
    rcases isClopen_iff.mp ⟨h1, isClosed_compl_iff.mp h2⟩ with h | h
    · rw [h]; exact notMem_empty x
    · obtain ⟨y, hy⟩ := hn; exact absurd (h ▸ mem_univ y) hy
  -- the image of each set lies in one branch
  have dir (k : ι) : ∃ l, k ≠ l ∧ a '' G k ⊆ P k l := by
    by_contra hcon
    push Not at hcon
    have hsub : a '' G k ⊆ L k := by
      rintro _ ⟨x, hx, rfl⟩; exact inL (hi k x hx)
    have hac : IsPreconnected (a '' G k) := (hGc k).image a ha.continuousOn
    let Q : Set S := L k ∩ ⋂ l ∈ {l | k ≠ l}, P' k l
    have hQ : IsClosed Q := (hL k).inter (isClosed_biInter fun l hl => (hP k l hl).2.1)
    have hQc : Qᶜ = G k ∪ ⋃ l ∈ {l | k ≠ l}, P k l := by
      ext y
      constructor
      · intro hy
        by_contra h
        rw [mem_union, not_or] at h
        refine hy ⟨inL h.1, mem_iInter₂.mpr fun l hl => ?_⟩
        have h1 : y ∈ P k l ∪ P' k l := (hP k l hl).2.2.1 ▸ inL h.1
        exact h1.resolve_left fun h2 => h.2 (mem_iUnion₂.mpr ⟨l, hl, h2⟩)
      · rintro (hy | hy) ⟨⟨i, h1, h2⟩, h4⟩
        · have h5 := mem_iInter₂.mp h4 i h1.symm
          have h6 : y ∈ G k ∩ {x | ∃ j, j ≠ k ∧ j ≠ i ∧ x ∈ G j} :=
            (hP k i h1.symm).2.2.2.2.2 ▸ ⟨h5, hy⟩
          obtain ⟨-, j, h7, h8, h9⟩ := h6
          exact h3 y k i j h1.symm h7.symm h8.symm hy h2 h9
        · obtain ⟨l, hl, h5⟩ := mem_iUnion₂.mp hy
          exact disjoint_left.mp (hP k l hl).2.2.2.1 h5 (mem_iInter₂.mp h4 l hl)
    obtain ⟨x, hx⟩ := hGn k
    have hxQ : x ∉ Q := fun h => (hQc ▸ Or.inl hx : x ∈ Qᶜ) h
    refine clop hQ (hQc ▸ (hG k).union ((toFinite _).isClosed_biUnion fun l hl => (hP k l hl).1))
      ⟨x, hxQ⟩ (a x) ⟨hsub ⟨x, hx, rfl⟩, mem_iInter₂.mpr fun l hl => ?_⟩
    have h1 : a x ∈ P k l ∪ P' k l := (hP k l hl).2.2.1 ▸ hsub ⟨x, hx, rfl⟩
    refine h1.resolve_left fun h2 => hcon l hl ?_
    exact sub_left hac (hP k l hl).1 (hP k l hl).2.1 (hP k l hl).2.2.2.1
      ((hP k l hl).2.2.1 ▸ hsub) ⟨a x, ⟨x, hx, rfl⟩, h2⟩
  have main : ∀ N k l, k ≠ l → a '' G k ⊆ P k l → {i | i ≠ k ∧ G i ⊆ P k l}.ncard = N → False := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N IH =>
    intro k l hkl hT hN
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hP k l hkl
    -- the two sets meet
    obtain ⟨z, hz⟩ : (G k ∩ G l).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      obtain ⟨x, hx⟩ := hGn k
      have h1 : ∀ y ∈ P k l, y ∉ G k := fun y hy hy2 => by
        have : y ∈ G k ∩ G l := c5 ▸ ⟨hy, hy2⟩
        rw [h] at this; exact this
      have h2 : (P k l)ᶜ = G k ∪ P' k l := by
        ext y
        constructor
        · intro hy
          by_cases h4 : y ∈ G k
          · exact Or.inl h4
          · exact Or.inr ((c3 ▸ inL h4 : y ∈ P k l ∪ P' k l).resolve_left hy)
        · rintro (hy | hy) h4
          · exact h1 y h4 hy
          · exact disjoint_left.mp c4 h4 hy
      exact clop c1 (h2 ▸ (hG k).union c2) ⟨x, fun h4 => h1 x h4 hx⟩ (a x) (hT ⟨x, hx, rfl⟩)
    have hz1 : z ∈ P k l := (c5 ▸ hz : z ∈ P k l ∩ G k).1
    have hdisj {i j : ι} (hij : i ≠ j) : L i ⊆ P i j ∪ P' i j := (hP i j hij).2.2.1 ▸ Subset.rfl
    -- a set lies in one branch of another set if it has a point there
    have hGl : G l ⊆ P k l := by
      -- points of `G l` outside `G k` lie in the branches, and the rest is the intersection
      refine sub_left (hGc l) c1 c2 c4 (fun y hy => ?_) ⟨z, hz.2, hz1⟩
      exact hdisj hkl ⟨l, hkl.symm, hy⟩
    obtain ⟨j, hlj, hj⟩ := dir l
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hP l j hlj
    by_cases hjk : j = k
    · subst hjk
      -- both images point at each other
      let I : Set S := (P j l ∩ P l j) \ (G j ∪ G l)
      have hIc : Iᶜ = (G j ∪ G l) ∪ (P' j l ∪ P' l j) := by
        ext y
        constructor
        · intro hy
          by_contra h
          rw [mem_union, mem_union, mem_union, not_or, not_or, not_or] at h
          obtain ⟨⟨h1, h2⟩, h4, h5⟩ := h
          exact hy ⟨⟨(hdisj hkl (inL h1)).resolve_right h4, (hdisj hlj (inL h2)).resolve_right h5⟩,
            fun h => h.elim h1 h2⟩
        · rintro (hy | hy | hy) ⟨⟨h1, h2⟩, h4⟩
          · exact h4 hy
          · exact disjoint_left.mp c4 h1 hy
          · exact disjoint_left.mp d4 h2 hy
      have hI : I = (P j l ∩ P l j) ∩ {x | ∃ i, i ≠ j ∧ i ≠ l ∧ x ∈ G i} := by
        ext y
        constructor
        · rintro ⟨h1, h2⟩
          rw [mem_union, not_or] at h2
          obtain ⟨i, hyi⟩ := hcov y
          exact ⟨h1, i, fun e => h2.1 (e ▸ hyi), fun e => h2.2 (e ▸ hyi), hyi⟩
        · rintro ⟨h1, i, h2, h4, h5⟩
          refine ⟨h1, ?_⟩
          rintro (h6 | h6)
          · have h7 : y ∈ G j ∩ G l := c5 ▸ ⟨h1.1, h6⟩
            exact h3 y j l i hkl h2.symm h4.symm h7.1 h7.2 h5
          · have h7 : y ∈ G l ∩ G j := d5 ▸ ⟨h1.2, h6⟩
            exact h3 y j l i hkl h2.symm h4.symm h7.2 h7.1 h5
      have hY : IsClosed {x | ∃ i, i ≠ j ∧ i ≠ l ∧ x ∈ G i} := by
        have : {x | ∃ i, i ≠ j ∧ i ≠ l ∧ x ∈ G i} = ⋃ i ∈ {i | i ≠ j ∧ i ≠ l}, G i := by
          ext x; simp [and_assoc]
        rw [this]; exact (toFinite _).isClosed_biUnion fun i _ => hG i
      have h1 := clop (hI ▸ (c1.inter d1).inter hY)
        (hIc ▸ ((hG j).union (hG l)).union (c2.union d2))
        ⟨z, fun h => h.2 (Or.inl hz.1)⟩ (a z)
      have h2 : a z ∈ P j l ∩ P l j := ⟨hT ⟨z, hz.1, rfl⟩, hj ⟨z, hz.2, rfl⟩⟩
      have h4 : a z ∈ G j ∪ G l := by_contra fun h => h1 ⟨h2, h⟩
      rcases h4 with h4 | h4
      · exact hi j z hz.1 h4
      · exact hi l z hz.2 h4
    · have hGk : G k ⊆ P' l j := by
        refine sub_left (hGc k) d2 d1 d4.symm (fun y hy => ?_) ⟨z, hz.1, ?_⟩
        · rw [union_comm]; exact hdisj hlj ⟨k, hkl, hy⟩
        · have : z ∈ P' l j ∩ G l := d6 ▸ ⟨hz.2, k, hkl, Ne.symm hjk, hz.1⟩
          exact this.1
      have hR (y : S) : y ∉ P l j ∩ P' k l := by
        obtain ⟨x, hx⟩ := hGn k
        refine clop (d1.inter c2) ?_ ⟨x, fun h => disjoint_left.mp d4 h.1 (hGk hx)⟩ y
        have : (P l j ∩ P' k l)ᶜ = (G l ∪ P' l j) ∪ (G k ∪ P k l) := by
          ext y
          constructor
          · intro hy
            by_contra h
            rw [mem_union, mem_union, mem_union, not_or, not_or, not_or] at h
            obtain ⟨⟨h1, h2⟩, h4, h5⟩ := h
            exact hy ⟨(hdisj hlj (inL h1)).resolve_right h2,
              (hdisj hkl (inL h4)).resolve_left h5⟩
          · rintro ((hy | hy) | hy | hy) ⟨h1, h2⟩
            · exact disjoint_left.mp c4 (hGl hy) h2
            · exact disjoint_left.mp d4 h1 hy
            · exact disjoint_left.mp d4 h1 (hGk hy)
            · exact disjoint_left.mp c4 hy h2
        rw [this]; exact ((hG l).union d2).union ((hG k).union c1)
      have hsub : P l j ⊆ P k l := by
        intro y hy
        have h1 : y ∉ G k := fun h => disjoint_left.mp d4 hy (hGk h)
        exact (hdisj hkl (inL h1)).resolve_right fun h => hR y ⟨hy, h⟩
      refine IH _ ?_ l j hlj hj rfl
      rw [← hN]
      refine ncard_lt_ncard ⟨?_, ?_⟩ (toFinite _)
      · rintro i ⟨-, h2⟩
        refine ⟨?_, h2.trans hsub⟩
        rintro rfl
        obtain ⟨x, hx⟩ := hGn i
        exact disjoint_left.mp d4 (h2 hx) (hGk hx)
      · intro h
        exact (h ⟨hkl.symm, hGl⟩ : l ≠ l ∧ _).1 rfl
  obtain ⟨k, -⟩ := hcov (Classical.arbitrary S)
  obtain ⟨l, hkl, hT⟩ := dir k
  exact main _ k l hkl hT rfl

theorem isClosed_componentIn {F : Set S} (hF : IsClosed F) (x : S) :
    IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · refine isClosed_of_closure_subset ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset F x) hF)
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

/-- One set of a cover without triple points contains a connected set with a point and its image. -/
theorem exists_component [CompactSpace S] [T2Space S] [ConnectedSpace S] [LocallyConnectedSpace S]
    (hl : Lifts S) {κ : Type*} {F F' : κ → Set S} (hFF : ∀ i, F i ⊆ interior (F' i))
    (hcov : ∀ x, ∃ i, x ∈ F i)
    (h3 : ∀ x i j k, i ≠ j → i ≠ k → j ≠ k → x ∈ F' i → x ∈ F' j → x ∉ F' k)
    {a : S → S} (ha : Continuous a) :
    ∃ i, ∃ K ⊆ F' i, IsPreconnected K ∧ ∃ x ∈ K, a x ∈ K := by
  by_contra hcon
  push Not at hcon
  choose lab hlab using hcov
  have cap (x : S) : ∃ V : Set S, IsOpen V ∧ x ∈ V ∧ IsPreconnected V ∧
      closure V ⊆ F' (lab x) := by
    have h1 : interior (F' (lab x)) ∈ 𝓝 x := isOpen_interior.mem_nhds (hFF _ (hlab x))
    obtain ⟨U, hU, hUc, hUF⟩ := exists_mem_nhds_isClosed_subset h1
    obtain ⟨V, hV, hVo, hxV, hVc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x U hU
    exact ⟨V, hVo, hxV, hVc.isPreconnected,
      (closure_minimal hV hUc).trans (hUF.trans interior_subset)⟩
  choose V hVo hxV hVc hVF using cap
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo fun x _ =>
    mem_iUnion.mpr ⟨x, hxV x⟩
  let T (i : κ) : Set S := ⋃ x ∈ {x | x ∈ t ∧ lab x = i}, closure (V x)
  have hTF (i : κ) : T i ⊆ F' i := by
    intro y hy
    obtain ⟨x, ⟨-, rfl⟩, hx⟩ := mem_iUnion₂.mp hy
    exact hVF x hx
  have hTc (i : κ) : IsClosed (T i) :=
    (t.finite_toSet.subset fun x hx => hx.1).isClosed_biUnion fun x _ => isClosed_closure
  have hTx (x : S) (hx : x ∈ t) : closure (V x) ⊆ T (lab x) := fun y hy =>
    mem_iUnion₂.mpr ⟨x, ⟨hx, rfl⟩, hy⟩
  have hcomp (x : S) (hx : x ∈ t) : closure (V x) ⊆ connectedComponentIn (T (lab x)) x :=
    (hVc x).closure.subset_connectedComponentIn (subset_closure (hxV x)) (hTx x hx)
  let comps : Set (Set S) := (fun x => connectedComponentIn (T (lab x)) x) '' (t : Set S)
  have hfin : Finite comps := (t.finite_toSet.image _).to_subtype
  have lift (K : comps) : ∃ i, K.1 ⊆ T i ∧ ∀ y ∈ K.1, K.1 = connectedComponentIn (T i) y := by
    obtain ⟨_, x, hx, rfl⟩ := K
    exact ⟨lab x, connectedComponentIn_subset _ _, fun y hy => connectedComponentIn_eq hy⟩
  refine connected_cover hl (ι := comps) (G := fun K => K.1) ?_ ?_ ?_ ?_ ?_ ha ?_
  · rintro ⟨_, x, hx, rfl⟩; exact isClosed_componentIn (hTc _) x
  · rintro ⟨_, x, hx, rfl⟩; exact isPreconnected_connectedComponentIn
  · rintro ⟨_, x, hx, rfl⟩; exact ⟨x, hcomp x hx (subset_closure (hxV x))⟩
  · intro y
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    exact ⟨⟨_, x, hx, rfl⟩, hcomp x hx (subset_closure hy)⟩
  · intro y K₁ K₂ K₃ h12 h13 h23 y1 y2 y3
    obtain ⟨i, i1, i2⟩ := lift K₁
    obtain ⟨j, j1, j2⟩ := lift K₂
    obtain ⟨k, k1, k2⟩ := lift K₃
    have hij : i ≠ j := by
      rintro rfl; exact h12 (Subtype.ext ((i2 y y1).trans (j2 y y2).symm))
    have hik : i ≠ k := by
      rintro rfl; exact h13 (Subtype.ext ((i2 y y1).trans (k2 y y3).symm))
    have hjk : j ≠ k := by
      rintro rfl; exact h23 (Subtype.ext ((j2 y y2).trans (k2 y y3).symm))
    exact h3 y i j k hij hik hjk (hTF i (i1 y1)) (hTF j (j1 y2)) (hTF k (k1 y3))
  · intro K x hx
    obtain ⟨i, i1, i2⟩ := lift K
    refine hcon i K.1 (i1.trans (hTF i)) ?_ x hx
    rw [i2 x hx]; exact isPreconnected_connectedComponentIn

end SphereFive
