import Conjectures.ChenPrescribedParityMarker.Paths
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.ZMod.Basic

/-!
# Packing and covering paths of odd label

Let `c` two-colour the vertices.  A path from `a` to `b` has odd label if its number of edges has
the other parity than `c a + c b`.  For every set `A` there are either `K` disjoint paths of odd
label with ends in `A`, or at most `2 * K` vertices that meet all of them.  The proof applies
Tutte's theorem to two copies of the graph.
-/

namespace ChenPrescribedParityMarker

/-- The label of a path with vertex list `l` from `a` to `b`: its number of edges plus the colours
of its ends, modulo two. -/
def lab {V : Type} (c : V → Bool) (l : List V) (a b : V) : ℕ :=
  (l.length + 1 + (c a).toNat + (c b).toNat) % 2

/-- `F` is a family of disjoint paths of odd label inside `R`, with both ends and no other vertices
in `A`. -/
def OddFam {V : Type} (G : SimpleGraph V) (c : V → Bool) (R A : Finset V) (F : Finset (List V)) :
    Prop :=
  (∀ l ∈ F, ∃ a b, a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ LP G l a b ∧ lab c l a b = 1 ∧ (∀ v ∈ l, v ∈ R) ∧
    ∀ v ∈ l, v ∈ A → v = a ∨ v = b) ∧
  ∀ l ∈ F, ∀ m ∈ F, l ≠ m → ∀ v ∈ l, v ∉ m

/-- The adjacency of two copies of `G`, with the two copies of each vertex joined. -/
def DAdj {V : Type} (G : SimpleGraph V) (p q : V × Bool) : Prop :=
  (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)

/-- The copies that are kept: both copies outside `A`, and the copy of colour `c v` in `A`. -/
def Kept {V : Type} (c : V → Bool) (R A : Finset V) (p : V × Bool) : Prop :=
  p.1 ∈ R ∧ (p.1 ∈ A → p.2 = c p.1)

lemma extract {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (μ : V × Bool → V × Bool)
    (n : ℕ) : ∀ (R A : Finset V) (c : V → Bool) (r : ℕ) (X : Finset (V × Bool)), R.card ≤ n → A ⊆ R →
      (∀ p, Kept c R A p → Kept c R A (μ p) ∧ μ (μ p) = p ∧ (μ p = p ∨ DAdj G p (μ p))) →
      (∀ p, Kept c R A p → μ p = p → p ∈ X) → X.card ≤ r →
      ∃ F, OddFam G c R A F ∧ A.card ≤ r + 2 * F.card := by
  induction n with
  | zero =>
    intro R A c r X hR hA _ _ _
    have : R = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    have : A = ∅ := Finset.subset_empty.mp hA
    subst this
    exact ⟨∅, by simp [OddFam], by simp⟩
  | succ n ih =>
    intro R A c r X hR hA hμ hX hr
    by_cases hA0 : A = ∅
    · subst hA0; exact ⟨∅, by simp [OddFam], by simp⟩
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
    have haR := hA ha
    have hRe : (R.erase a).card ≤ n := by rw [Finset.card_erase_of_mem haR]; omega
    have hAe := Finset.card_erase_add_one ha
    have kp : Kept c R A (a, c a) := ⟨haR, fun _ => rfl⟩
    have uniq : ∀ q, Kept c R A q → q.1 = a → q = (a, c a) := by
      rintro ⟨u, ε⟩ ⟨_, h2⟩ h
      simp only at h h2
      subst h
      rw [h2 ha]
    obtain ⟨k1, k2, k3⟩ := hμ _ kp
    rcases k3 with k3 | ⟨k3, k4⟩ | ⟨k3, k4⟩
    · -- unmatched
      have hmem := hX _ kp k3
      have hXe := Finset.card_erase_add_one hmem
      have key : ∀ q, Kept c (R.erase a) (A.erase a) q ↔ Kept c R A q ∧ q.1 ≠ a := by
        intro q; simp only [Kept, Finset.mem_erase]; tauto
      obtain ⟨F, hF, hFc⟩ := ih (R.erase a) (A.erase a) c (r - 1) (X.erase (a, c a)) hRe
        (Finset.erase_subset_erase a hA) (by
          intro q hq
          obtain ⟨q1, q2⟩ := (key q).mp hq
          obtain ⟨m1, m2, m3⟩ := hμ q q1
          refine ⟨(key _).mpr ⟨m1, fun h => q2 ?_⟩, m2, m3⟩
          have := uniq _ m1 h
          rw [this, k3] at m2
          rw [← m2]) (by
          intro q hq hqq
          obtain ⟨q1, q2⟩ := (key q).mp hq
          exact Finset.mem_erase.mpr ⟨fun h => q2 (by rw [h]), hX q q1 hqq⟩) (by omega)
      refine ⟨F, ⟨?_, hF.2⟩, by omega⟩
      intro l hl
      obtain ⟨x, y, h1, h2, h3, h4, h5, h6, h7⟩ := hF.1 l hl
      refine ⟨x, y, Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, h3, h4, h5,
        fun v hv => Finset.mem_of_mem_erase (h6 v hv), fun v hv hvA => h7 v hv ?_⟩
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (h6 v hv), hvA⟩
    · obtain ⟨⟨u, ε⟩, hu⟩ : ∃ q, μ (a, c a) = q := ⟨_, rfl⟩
      rw [hu] at k1 k2 k3 k4
      simp only at k3 k4
      subst k4
      have hua : u ≠ a := fun h => G.loopless.irrefl a (h ▸ k3)
      have huR : u ∈ R := k1.1
      by_cases huA : u ∈ A
      · -- both ends in `A`
        have hcu : c a = c u := k1.2 huA
        have huAe : u ∈ A.erase a := Finset.mem_erase.mpr ⟨hua, huA⟩
        have hAe2 := Finset.card_erase_add_one huAe
        have key : ∀ q, Kept c ((R.erase a).erase u) ((A.erase a).erase u) q ↔
            Kept c R A q ∧ q.1 ≠ a ∧ q.1 ≠ u := by
          intro q; simp only [Kept, Finset.mem_erase]; tauto
        have uniq2 : ∀ q, Kept c R A q → q.1 = u → q = (u, c a) := by
          rintro ⟨w, ε⟩ ⟨_, h2⟩ h
          simp only at h h2
          subst h
          rw [h2 huA, hcu]
        obtain ⟨F, hF, hFc⟩ := ih ((R.erase a).erase u) ((A.erase a).erase u) c r X
          ((Finset.card_le_card (Finset.erase_subset _ _)).trans hRe)
          (Finset.erase_subset_erase u (Finset.erase_subset_erase a hA)) (by
            intro q hq
            obtain ⟨q1, q2, q3⟩ := (key q).mp hq
            obtain ⟨m1, m2, m3⟩ := hμ q q1
            refine ⟨(key _).mpr ⟨m1, fun h => q3 ?_, fun h => q2 ?_⟩, m2, m3⟩
            · have := uniq _ m1 h
              rw [this, hu] at m2
              rw [← m2]
            · have := uniq2 _ m1 h
              rw [this, k2] at m2
              rw [← m2]) (fun q hq hqq => hX q ((key q).mp hq).1 hqq) hr
        have hFR : ∀ l ∈ F, ∀ v ∈ l, v ≠ u ∧ v ≠ a ∧ v ∈ R := by
          intro l hl v hv
          obtain ⟨x, y, h1, h2, h3, h4, h5, h6, h7⟩ := hF.1 l hl
          have := h6 v hv
          simp only [Finset.mem_erase] at this; tauto
        have hnot : [a, u] ∉ F := fun h => (hFR _ h a (by simp)).2.1 rfl
        refine ⟨insert [a, u] F, ⟨?_, ?_⟩, by rw [Finset.card_insert_of_notMem hnot]; omega⟩
        · intro l hl
          rcases Finset.mem_insert.mp hl with rfl | hl
          · refine ⟨a, u, ha, huA, hua.symm, ?_, ?_, ?_, ?_⟩
            · exact ⟨by simp [hua.symm], by simp [k3], by simp, by simp⟩
            · simp only [lab, hcu, List.length_cons, List.length_nil]; omega
            · intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
            · intro v hv _; simpa using hv
          · obtain ⟨x, y, h1, h2, h3, h4, h5, h6, h7⟩ := hF.1 l hl
            simp only [Finset.mem_erase] at h1 h2
            refine ⟨x, y, h1.2.2, h2.2.2, h3, h4, h5, fun v hv => (hFR l hl v hv).2.2, ?_⟩
            intro v hv hvA
            have := hFR l hl v hv
            exact h7 v hv (by simp only [Finset.mem_erase]; tauto)
        · intro l hl m hm hlm v hv hv'
          rcases Finset.mem_insert.mp hl with rfl | hl
          · rcases Finset.mem_insert.mp hm with rfl | hm
            · exact hlm rfl
            · have := hFR m hm v hv'
              simp at hv; tauto
          · rcases Finset.mem_insert.mp hm with rfl | hm
            · have := hFR l hl v hv
              simp at hv'; tauto
            · exact hF.2 l hl m hm hlm v hv hv'
      · -- continue the path at `u`
        let c' : V → Bool := Function.update c u (!c a)
        have c'u : c' u = !c a := by simp [c']
        have c'v : ∀ v, v ≠ u → c' v = c v := fun v hv => by simp [c', hv]
        have huAe : u ∉ A.erase a := fun h => huA (Finset.mem_of_mem_erase h)
        have key : ∀ q, Kept c' (R.erase a) (insert u (A.erase a)) q ↔
            Kept c R A q ∧ q ≠ (a, c a) ∧ q ≠ (u, c a) := by
          rintro ⟨v, ε⟩
          simp only [Kept, Finset.mem_erase, Finset.mem_insert, ne_eq, Prod.mk.injEq, not_and]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨⟨h2, fun h => ?_⟩, fun h => absurd h h1, fun h => ?_⟩
            · have : v ≠ u := fun e => huA (e ▸ h)
              rw [← c'v v this]; exact h3 (Or.inr ⟨h1, h⟩)
            · have := h3 (Or.inl h)
              rw [h, c'u] at this
              rw [this]; simp
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩
            have hva : v ≠ a := fun e => h3 e (by rw [← e]; exact h2 (e ▸ ha))
            refine ⟨⟨hva, h1⟩, ?_⟩
            rintro (h | ⟨_, h⟩)
            · rw [h, c'u]
              have := h4 h
              revert this
              cases ε <;> cases c a <;> simp
            · have : v ≠ u := fun e => huA (e ▸ h)
              rw [c'v v this]; exact h2 h
        obtain ⟨F, hF, hFc⟩ := ih (R.erase a) (insert u (A.erase a)) c' r X hRe (by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact Finset.mem_erase.mpr ⟨hua, huR⟩
            · exact Finset.erase_subset_erase a hA hv) (by
            intro q hq
            obtain ⟨q1, q2, q3⟩ := (key q).mp hq
            obtain ⟨m1, m2, m3⟩ := hμ q q1
            refine ⟨(key _).mpr ⟨m1, fun h => q3 ?_, fun h => q2 ?_⟩, m2, m3⟩
            · rw [h, hu] at m2; exact m2.symm
            · rw [h, k2] at m2; exact m2.symm) (fun q hq hqq => hX q ((key q).mp hq).1 hqq) hr
        rw [Finset.card_insert_of_notMem huAe] at hFc
        have hFa : ∀ l ∈ F, ∀ v ∈ l, v ≠ a ∧ v ∈ R := by
          intro l hl v hv
          obtain ⟨x, y, h1, h2, h3, h4, h5, h6, h7⟩ := hF.1 l hl
          exact Finset.mem_erase.mp (h6 v hv)
        have keep : ∀ l ∈ F, u ∉ l → ∃ x y, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ LP G l x y ∧ lab c l x y = 1 ∧
            (∀ v ∈ l, v ∈ R) ∧ ∀ v ∈ l, v ∈ A → v = x ∨ v = y := by
          intro l hl hul
          obtain ⟨x, y, h1, h2, h3, h4, h5, h6, h7⟩ := hF.1 l hl
          have hxu : x ≠ u := fun h => hul (h ▸ h4.start_mem)
          have hyu : y ≠ u := fun h => hul (h ▸ h4.end_mem)
          have h1' := (Finset.mem_insert.mp h1).resolve_left hxu
          have h2' := (Finset.mem_insert.mp h2).resolve_left hyu
          refine ⟨x, y, Finset.mem_of_mem_erase h1', Finset.mem_of_mem_erase h2', h3, h4, ?_,
            fun v hv => (hFa l hl v hv).2, ?_⟩
          · simpa only [lab, c'v x hxu, c'v y hyu] using h5
          · intro v hv hvA
            exact h7 v hv (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hFa l hl v hv).1, hvA⟩))
        by_cases hl0 : ∃ l0 ∈ F, u ∈ l0
        · obtain ⟨l0, hl0, hul0⟩ := hl0
          obtain ⟨y, l1, hl1, hlen, hmem, hyA, hyu, hlab, hint⟩ : ∃ y l1, LP G l1 u y ∧
              l1.length = l0.length ∧ (∀ v, v ∈ l1 ↔ v ∈ l0) ∧ y ∈ A.erase a ∧ y ≠ u ∧
              lab c' l0 u y = 1 ∧ ∀ v ∈ l0, v ∈ A → v = y := by
            obtain ⟨x, y, h1, h2, h3, h4, h5, h6, h7⟩ := hF.1 l0 hl0
            have hAu : ∀ v, v ∈ A → v ≠ u := fun v hv h => huA (h ▸ hv)
            have hA' : ∀ v ∈ l0, v ∈ A → v = x ∨ v = y := fun v hv hvA =>
              h7 v hv (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hFa l0 hl0 v hv).1, hvA⟩))
            rcases h7 u hul0 (Finset.mem_insert_self _ _) with e | e
            · subst e
              refine ⟨y, l0, h4, rfl, by simp, (Finset.mem_insert.mp h2).resolve_left h3.symm,
                h3.symm, h5, fun v hv hvA => (hA' v hv hvA).resolve_left (hAu v hvA)⟩
            · subst e
              refine ⟨x, l0.reverse, h4.rev, by simp, by simp,
                (Finset.mem_insert.mp h1).resolve_left h3, h3, ?_,
                fun v hv hvA => (hA' v hv hvA).resolve_right (hAu v hvA)⟩
              rw [← h5]; simp only [lab]; omega
          have hother : ∀ l ∈ F.erase l0, l ∈ F ∧ u ∉ l := by
            intro l hl
            obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hl
            exact ⟨h2, fun h => hF.2 l h2 l0 hl0 h1 u h hul0⟩
          have hanl : a ∉ l1 := fun h => (hFa l0 hl0 a ((hmem a).mp h)).1 rfl
          have hnot : a :: l1 ∉ F.erase l0 := fun h =>
            (hFa _ (Finset.mem_of_mem_erase h) a (by simp)).1 rfl
          have hlp : LP G (a :: l1) a y := by
            have h0 : LP G ([a] ++ [u]) a u := ⟨by simp [hua.symm], by simp [k3], by simp, by simp⟩
            obtain ⟨l2, rfl⟩ : ∃ l2, l1 = u :: l2 := by
              cases l1 with
              | nil => simp [LP] at hl1
              | cons d l2 => have := hl1.2.2.1; simp at this; exact ⟨l2, by rw [this]⟩
            exact LP.join h0 hl1 (by
              intro v hv; rw [List.mem_singleton] at hv; subst hv
              exact fun h => hanl (List.mem_cons_of_mem _ h))
          refine ⟨insert (a :: l1) (F.erase l0), ⟨?_, ?_⟩, ?_⟩
          · intro l hl
            rcases Finset.mem_insert.mp hl with rfl | hl
            · obtain ⟨hya, hyA⟩ := Finset.mem_erase.mp hyA
              refine ⟨a, y, ha, hyA, hya.symm, hlp, ?_, ?_, ?_⟩
              · simp only [lab, c'u, c'v y hyu, List.length_cons, hlen] at hlab ⊢
                revert hlab
                cases c a <;> cases c y <;> simp <;> omega
              · intro v hv
                rcases List.mem_cons.mp hv with rfl | hv
                · exact haR
                · exact (hFa l0 hl0 v ((hmem v).mp hv)).2
              · intro v hv hvA
                rcases List.mem_cons.mp hv with rfl | hv
                · exact Or.inl rfl
                · exact Or.inr (hint v ((hmem v).mp hv) hvA)
            · obtain ⟨h1, h2⟩ := hother l hl
              exact keep l h1 h2
          · have cross : ∀ m ∈ F.erase l0, ∀ v ∈ a :: l1, v ∉ m := by
              intro m hm v hv hvm
              obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hm
              rcases List.mem_cons.mp hv with rfl | hv
              · exact (hFa m h2 v hvm).1 rfl
              · exact hF.2 m h2 l0 hl0 h1 v hvm ((hmem v).mp hv)
            intro l hl m hm hlm v hv hvm
            rcases Finset.mem_insert.mp hl with rfl | hl
            · rcases Finset.mem_insert.mp hm with rfl | hm
              · exact hlm rfl
              · exact cross m hm v hv hvm
            · rcases Finset.mem_insert.mp hm with rfl | hm
              · exact cross l hl v hvm hv
              · exact hF.2 l (hother l hl).1 m (hother m hm).1 hlm v hv hvm
          · rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one hl0]; omega
        · push Not at hl0
          exact ⟨F, ⟨fun l hl => keep l hl (hl0 l hl), hF.2⟩, by omega⟩
    · exfalso
      have := uniq _ k1 k3.symm
      rw [this] at k4
      exact k4 rfl

/-- The covering half, in an abstract form.  `pr v ε` says that the copy `(v, ε)` survives and
`κ v ε` is its component. -/
lemma no_odd {V K : Type} {G : SimpleGraph V} {A B Z : Finset V} {c : V → Bool}
    (pr : V → Bool → Prop) (κ : V → Bool → K) (ch : V → Prop) (hAB : A ⊆ B)
    (h1 : ∀ u v ε, G.Adj u v → pr u ε → pr v ε → κ u ε = κ v ε)
    (h2 : ∀ v, v ∉ B → (∀ ε, pr v ε) ∧ κ v false = κ v true)
    (h3 : ∀ v, ch v → ∃ ε, pr v ε) (h3' : ∀ v ε, v ∈ A → pr v ε → ε = c v)
    (h4 : ∀ u v ε δ, ch u → ch v → pr u ε → pr v δ → κ u ε = κ v δ → u = v)
    (hZ : ∀ v ∈ B, v ∉ Z → ch v) :
    ∀ (l : List V) (v b : V), LP G l v b → b ∈ A → (∀ u ∈ l, u ∉ Z) →
      (∀ ε, ch v → pr v ε → (l.length + 1 + ε.toNat + (c b).toNat) % 2 = 0) ∧
      (∀ s δ, v ∉ B → ch s → pr s δ → s ∉ l → κ v false = κ s δ → False) := by
  intro l
  induction l with
  | nil => intro v b h; simp [LP] at h
  | cons d l ih =>
    intro v b hl hb hlZ
    have hd : d = v := by simpa using hl.2.2.1
    subst hd
    cases l with
    | nil =>
      have hdb : d = b := by simpa using hl.2.2.2
      subst hdb
      refine ⟨fun ε hc hp => ?_, fun s δ hdB => absurd (hAB hb) hdB⟩
      rw [h3' d ε hb hp]
      simp; omega
    | cons w l =>
      have hdw := (List.isChain_cons_cons.mp hl.2.1).1
      have hlw : LP G (w :: l) w b := LP.right (l1 := [d]) hl
      have hdl : d ∉ w :: l := (List.nodup_cons.mp hl.1).1
      obtain ⟨i1, i2⟩ := ih w b hlw hb (fun u hu => hlZ u (List.mem_cons_of_mem _ hu))
      constructor
      · intro ε hc hp
        by_cases hw : w ∈ B
        · have hcw := hZ w hw (hlZ w (by simp))
          obtain ⟨ε', hp'⟩ := h3 w hcw
          have hne : ε' ≠ ε := by
            rintro rfl
            exact hdw.ne (h4 d w _ _ hc hcw hp hp' (h1 d w _ hdw hp hp'))
          have := i1 ε' hcw hp'
          simp only [List.length_cons] at this ⊢
          revert this hne
          cases ε <;> cases ε' <;> simp; omega
        · exfalso
          obtain ⟨j1, j2⟩ := h2 w hw
          refine i2 d ε hw hc hp hdl ?_
          have := h1 d w ε hdw hp (j1 ε)
          cases ε
          · exact this.symm
          · rw [j2]; exact this.symm
      · intro s δ hd hs hp hsl hκ
        obtain ⟨j1, j2⟩ := h2 d hd
        by_cases hw : w ∈ B
        · have hcw := hZ w hw (hlZ w (by simp))
          obtain ⟨ε', hp'⟩ := h3 w hcw
          have e1 := h1 d w ε' hdw (j1 ε') hp'
          have e2 : κ w ε' = κ s δ := by
            rw [← e1, ← hκ]
            cases ε'
            · rfl
            · exact j2.symm
          exact hsl (h4 w s _ _ hcw hs hp' hp e2 ▸ by simp)
        · obtain ⟨k1, k2⟩ := h2 w hw
          refine i2 s δ hw hs hp (fun h => hsl (List.mem_cons_of_mem _ h)) ?_
          rw [← h1 d w false hdw (j1 _) (k1 _)]; exact hκ

/-- The kept copies, as a type. -/
abbrev TT {V : Type} (c : V → Bool) (A : Finset V) := {p : V × Bool // p.1 ∈ A → p.2 = c p.1}

/-- Two copies of `G` with `r` further vertices joined to everything. -/
def Aux {V : Type} (G : SimpleGraph V) (c : V → Bool) (A : Finset V) (r : ℕ) :
    SimpleGraph (TT c A ⊕ Fin r) where
  Adj x y := match x, y with
    | .inl p, .inl q => DAdj G p.1 q.1
    | .inr i, .inr j => i ≠ j
    | _, _ => True
  symm := ⟨by
    rintro (p | i) (q | j) h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h1.symm, h2.symm⟩
    · trivial
    · trivial
    · exact Ne.symm h⟩
  loopless := ⟨by
    rintro (p | i) h
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact G.loopless.irrefl _ h1
      · exact h2 rfl
    · exact h rfl⟩

lemma card_TT {V : Type} [Fintype V] [DecidableEq V] (c : V → Bool) (A : Finset V) :
    (Fintype.card (TT c A) + A.card) % 2 = 0 := by
  have h : Fintype.card (TT c A) + A.card = 2 * Fintype.card V := by
    have e : Fintype.card (V × Bool) = 2 * Fintype.card V := by
      rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
    rw [← e, Fintype.card_subtype, ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (V × Bool)))
        (fun p => p.1 ∈ A → p.2 = c p.1)]
    congr 1
    symm
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_imp] at hp
      exact hp.1
    · rintro ⟨v, ε⟩ hp ⟨w, δ⟩ hq h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_imp] at hp hq h
      subst h
      have h1 := hp.2; have h2 := hq.2
      rw [Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      revert h1 h2
      cases ε <;> cases δ <;> cases c v <;> simp
    · intro v hv
      exact ⟨(v, !c v), by simp [hv], rfl⟩
  omega

lemma matching_case {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V → Bool)
    (A : Finset V) (r : ℕ) (M : (Aux G c A r).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ F, OddFam G c Finset.univ A F ∧ A.card ≤ r + 2 * F.card := by
  classical
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose w hw hwu using hM
  have hinv : ∀ x, w (w x) = x := fun x => (hwu (w x) x (hw x).symm).symm
  let μ : V × Bool → V × Bool := fun p =>
    if h : p.1 ∈ A → p.2 = c p.1 then
      match w (.inl ⟨p, h⟩) with
      | .inl q => q.1
      | .inr _ => p
    else p
  have hk : ∀ p, Kept c Finset.univ A p ↔ (p.1 ∈ A → p.2 = c p.1) := by simp [Kept]
  have hl : ∀ p (h : p.1 ∈ A → p.2 = c p.1) q, w (.inl ⟨p, h⟩) = .inl q → μ p = q.1 := by
    intro p h q e; simp only [μ, dite_eq_left h, e]
  have hr : ∀ p (h : p.1 ∈ A → p.2 = c p.1) i, w (.inl ⟨p, h⟩) = .inr i → μ p = p := by
    intro p h q e; simp only [μ, dite_eq_left h, e]
  let X : Finset (V × Bool) := Finset.univ.filter
    (fun p => ∃ h : p.1 ∈ A → p.2 = c p.1, ∃ i, w (.inl ⟨p, h⟩) = .inr i)
  refine extract G μ _ Finset.univ A c r X le_rfl (Finset.subset_univ _) ?_ ?_ ?_
  · intro p hp
    have h := (hk p).mp hp
    rcases e : w (.inl ⟨p, h⟩) with q | i
    · have e1 := hl p h q e
      have e2 : w (.inl ⟨q.1, q.2⟩) = .inl ⟨p, h⟩ := by
        have := hinv (.inl ⟨p, h⟩); rw [e] at this; exact this
      have hadj := (hw (.inl ⟨p, h⟩)).adj_sub
      rw [e] at hadj
      refine ⟨(hk _).mpr (e1 ▸ q.2), ?_, Or.inr (e1 ▸ hadj)⟩
      rw [e1]; exact hl q.1 q.2 _ e2
    · have e1 := hr p h i e
      rw [e1]; exact ⟨hp, e1, Or.inl rfl⟩
  · intro p hp hpp
    have h := (hk p).mp hp
    rcases e : w (.inl ⟨p, h⟩) with q | i
    · exfalso
      have e1 := hl p h q e
      have hadj := (hw (.inl ⟨p, h⟩)).adj_sub
      rw [e] at hadj
      have : q = ⟨p, h⟩ := Subtype.ext (by rw [← e1, hpp])
      rw [this] at hadj
      exact (Aux G c A r).loopless.irrefl _ hadj
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, i, e⟩
  · have hX : ∀ p ∈ X, ∃ i, ∃ h : p.1 ∈ A → p.2 = c p.1, w (.inl ⟨p, h⟩) = .inr i := by
      intro p hp
      obtain ⟨_, h, i, e⟩ := Finset.mem_filter.mp hp
      exact ⟨i, h, e⟩
    by_cases hX0 : X = ∅
    · rw [hX0]; simp
    obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
    have : Nonempty (Fin r) := ⟨(hX p0 hp0).choose⟩
    choose! f hf using hX
    have := Finset.card_le_card_of_injOn (s := X) (t := Finset.univ) f (by simp) (by
      intro p hp q hq hpq
      obtain ⟨h1, e1⟩ := hf p hp
      obtain ⟨h2, e2⟩ := hf q hq
      have h3 : w (.inl ⟨p, h1⟩) = w (.inl ⟨q, h2⟩) := by rw [e1, e2, hpq]
      have h4 := congrArg w h3
      rw [hinv, hinv] at h4
      have := Sum.inl.inj h4
      exact congrArg Subtype.val this)
    simpa using this

/-- The component of a surviving copy. -/
noncomputable def comp {V : Type} {G : SimpleGraph V} {c : V → Bool} {A : Finset V} {r : ℕ}
    (S : Set (TT c A ⊕ Fin r)) (v : V) (ε : Bool) :
    Option ((⊤ : (Aux G c A r).Subgraph).deleteVerts S).coe.ConnectedComponent :=
  open Classical in
  if h : ∃ h : v ∈ A → ε = c v, (Sum.inl ⟨(v, ε), h⟩ : TT c A ⊕ Fin r) ∉ S then
    some (SimpleGraph.connectedComponentMk _ ⟨Sum.inl ⟨(v, ε), h.1⟩, by simpa using h.2⟩) else none

/-- The copy `(v, ε)` survives the deletion of `S`. -/
def Surv {V : Type} {c : V → Bool} {A : Finset V} {r : ℕ} (S : Set (TT c A ⊕ Fin r))
    (v : V) (ε : Bool) : Prop :=
  ∃ h : v ∈ A → ε = c v, (Sum.inl ⟨(v, ε), h⟩ : TT c A ⊕ Fin r) ∉ S

lemma comp_some {V : Type} {G : SimpleGraph V} {c : V → Bool} {A : Finset V} {r : ℕ}
    {S : Set (TT c A ⊕ Fin r)} {v : V} {ε : Bool} (h : Surv S v ε) :
    comp (G := G) S v ε = some (SimpleGraph.connectedComponentMk _
      ⟨Sum.inl ⟨(v, ε), h.1⟩, by simpa using h.2⟩) := by
  unfold comp; exact dite_eq_left h

lemma violator_universal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V → Bool)
    (A : Finset V) (r : ℕ) (heven : (A.card + r) % 2 = 0)
    (S : Set (TT c A ⊕ Fin r)) (hS : (Aux G c A r).IsTutteViolator S) (i : Fin r) :
    Sum.inr i ∈ S := by
  classical
  by_contra hi
  let D := ((⊤ : (Aux G c A r).Subgraph).deleteVerts S).coe
  have hS' : S.ncard < D.oddComponents.ncard := hS
  have hone : ∀ C : D.ConnectedComponent,
      C = D.connectedComponentMk ⟨Sum.inr i, by simpa using hi⟩ := by
    intro C
    induction C using SimpleGraph.ConnectedComponent.ind with | _ x
    obtain ⟨x, hx⟩ := x
    by_cases hxi : x = Sum.inr i
    · subst hxi; rfl
    · apply SimpleGraph.ConnectedComponent.sound
      apply SimpleGraph.Adj.reachable
      have hadj : (Aux G c A r).Adj x (Sum.inr i) := by
        rcases x with p | j
        · trivial
        · exact fun h => hxi (by rw [h])
      have hx' : x ∉ S := by simpa using hx
      simp [D, hadj, hx', hi]
  have hle : D.oddComponents.ncard ≤ 1 := by
    rw [Set.ncard_le_one (Set.toFinite _)]
    intro a _ b _; rw [hone a, hone b]
  have h0 : S.ncard = 0 := by omega
  rw [Set.ncard_eq_zero (Set.toFinite _)] at h0
  have hpos : 0 < D.oddComponents.ncard := by omega
  obtain ⟨C, hC⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  have hall : C.supp = Set.univ := by
    ext x
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    rw [hone C, hone (D.connectedComponentMk x)]
  have hodd : Odd C.supp.ncard := hC
  rw [hall, Set.ncard_univ] at hodd
  have hcard : Nat.card ((⊤ : (Aux G c A r).Subgraph).deleteVerts S).verts
      = Fintype.card (TT c A) + r := by
    rw [Nat.card_coe_set_eq]
    subst h0
    simp [Set.ncard_univ]
  rw [hcard] at hodd
  have := card_TT c A
  rw [Nat.odd_iff] at hodd
  omega

lemma odd_single {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V → Bool)
    (A : Finset V) (r : ℕ) (S : Set (TT c A ⊕ Fin r)) (hu : ∀ i, Sum.inr i ∈ S)
    (C : ((⊤ : (Aux G c A r).Subgraph).deleteVerts S).coe.ConnectedComponent)
    (hC : Odd C.supp.ncard) :
    ∃ v ε, Surv S v ε ∧ comp S v ε = some C ∧ ¬ Surv S v (!ε) := by
  classical
  by_contra hcon
  push Not at hcon
  let W : Finset (V × Bool) :=
    Finset.univ.filter (fun p => Surv S p.1 p.2 ∧ comp (G := G) S p.1 p.2 = some C)
  have hW : ∀ p, p ∈ W ↔ Surv S p.1 p.2 ∧ comp (G := G) S p.1 p.2 = some C := by simp [W]
  have hcard : W.card = C.supp.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun p hp => ⟨Sum.inl ⟨p, ((hW p).mp hp).1.1⟩, by
      simpa using ((hW p).mp hp).1.2⟩) ?_ ?_ ?_
    · intro p hp
      have h := ((hW p).mp hp).2
      rw [comp_some ((hW p).mp hp).1] at h
      exact Set.mem_toFinset.mpr (Option.some.inj h)
    · intro p hp q hq h
      have := congrArg Subtype.val h
      simpa using this
    · rintro ⟨x, hxS⟩ hxC
      have hxC := Set.mem_toFinset.mp hxC
      have hxS' : x ∉ S := by simpa using hxS
      rcases x with ⟨⟨v, ε⟩, h⟩ | i
      · have hs : Surv S v ε := ⟨h, hxS'⟩
        exact ⟨(v, ε), (hW _).mpr ⟨hs, by rw [comp_some hs]; exact congrArg some hxC⟩, rfl⟩
      · exact absurd (hu i) hxS'
  have hinv : ∀ p ∈ W, (p.1, !p.2) ∈ W := by
    intro p hp
    obtain ⟨h1, h2⟩ := (hW p).mp hp
    have h3 := hcon p.1 p.2 h1 h2
    refine (hW _).mpr ⟨h3, ?_⟩
    rw [← h2, comp_some h1, comp_some h3]
    congr 1
    apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    have hadj : (Aux G c A r).Adj (Sum.inl ⟨(p.1, !p.2), h3.1⟩) (Sum.inl ⟨(p.1, p.2), h1.1⟩) :=
      Or.inr ⟨rfl, by simp⟩
    have h4 := h1.2
    have h5 := h3.2
    simp only [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
      SimpleGraph.Subgraph.verts_top, Set.mem_univ, SimpleGraph.Subgraph.top_adj, true_and]
    exact ⟨h5, h4, hadj⟩
  have hz : ((W.card : ℕ) : ZMod 2) = 0 := by
    rw [Finset.cast_card]
    refine Finset.sum_involution (fun p _ => (p.1, !p.2)) ?_ ?_ ?_ ?_
    · intro p _; decide
    · intro p _ _ he
      have := congrArg Prod.snd he
      simp at this
    · exact hinv
    · intro p _; simp
  rw [ZMod.natCast_eq_zero_iff, hcard] at hz
  rw [Nat.odd_iff] at hC
  omega

lemma violator_case {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V → Bool)
    (A : Finset V) (r : ℕ) (heven : (A.card + r) % 2 = 0)
    (S : Set (TT c A ⊕ Fin r)) (hS : (Aux G c A r).IsTutteViolator S) :
    ∃ Z : Finset V, Z.card ≤ A.card - r ∧ ∀ l a b, a ∈ A → b ∈ A → a ≠ b → LP G l a b →
      lab c l a b = 1 → ∃ v ∈ l, v ∈ Z := by
  classical
  have hu := violator_universal G c A r heven S hS
  have hS' : S.ncard < ((⊤ : (Aux G c A r).Subgraph).deleteVerts S).coe.oddComponents.ncard := hS
  have hsing := fun C : ((⊤ : (Aux G c A r).Subgraph).deleteVerts S).coe.oddComponents =>
    odd_single G c A r S hu C.1 C.2
  choose f φ f1 f2 f3 using hsing
  have funi : ∀ C ε, Surv S (f C) ε → ε = φ C := by
    intro C ε h
    by_contra hne
    have : ε = !φ C := by revert hne; cases ε <;> cases φ C <;> simp
    exact f3 C (this ▸ h)
  have finj : Function.Injective f := by
    intro C C' h
    have h1 : φ C' = φ C := funi C _ (h ▸ f1 C')
    have h2 := f2 C'
    rw [← h, h1, f2 C] at h2
    exact Subtype.ext (Option.some.inj h2)
  let Ch : Finset V := Finset.univ.image f
  have hCh : Ch.card = ((⊤ : (Aux G c A r).Subgraph).deleteVerts S).coe.oddComponents.ncard := by
    rw [Finset.card_image_of_injective _ finj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  let Y : Finset V := Finset.univ.filter (fun v => v ∉ A ∧ ∃ ε, ¬ Surv S v ε)
  let B : Finset V := A ∪ Y
  have hChB : Ch ⊆ B := by
    intro v hv
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hv
    by_cases h : f C ∈ A
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, _, f3 C⟩)
  have hY : Y.card + r ≤ S.ncard := by
    have hy : ∀ v ∈ Y, ∃ p : TT c A, p.1.1 = v ∧ Sum.inl p ∈ S := by
      intro v hv
      obtain ⟨_, h1, ε, h2⟩ := Finset.mem_filter.mp hv
      by_contra hn
      push Not at hn
      exact h2 ⟨fun h => absurd h h1, hn ⟨(v, ε), fun h => absurd h h1⟩ rfl⟩
    have : Y.card + r = (Y.disjSum (Finset.univ : Finset (Fin r))).card := by simp
    rw [this, Set.ncard_eq_toFinset_card']
    choose g g1 g2 using hy
    refine Finset.card_le_card_of_injOn
      (fun x => match x with
        | .inl v => if h : v ∈ Y then .inl (g v h) else .inl ⟨(v, c v), fun _ => rfl⟩
        | .inr i => .inr i) ?_ ?_
    · rintro (v | i) hx
      · have hv : v ∈ Y := by simpa using hx
        simp only [dite_eq_left hv, Set.coe_toFinset]
        exact g2 v hv
      · simpa using hu i
    · rintro (v | i) hx (w | j) hy hxy
      · have hv : v ∈ Y := by simpa using hx
        have hw : w ∈ Y := by simpa using hy
        simp only [dite_eq_left hv, dite_eq_left hw, Sum.inl.injEq] at hxy
        rw [← g1 v hv, ← g1 w hw, hxy]
      · simp only at hxy
        split_ifs at hxy
      · simp only at hxy
        split_ifs at hxy
      · simpa using hxy
  refine ⟨B \ Ch, ?_, ?_⟩
  · have h1 := Finset.card_sdiff_add_card_eq_card hChB
    have h2 : B.card ≤ A.card + Y.card := Finset.card_union_le _ _
    omega
  · intro l a b ha hb hab hl hlab
    by_contra hcon
    push Not at hcon
    have h1 := (no_odd (A := A) (B := B) (Z := B \ Ch) (c := c) (Surv S) (comp (G := G) S)
      (fun v => v ∈ Ch) Finset.subset_union_left ?_ ?_ ?_ ?_ ?_ ?_ l a b hl hb hcon).1 (c a)
    · have haCh : a ∈ Ch := by
        by_contra h
        exact hcon a hl.start_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha, h⟩)
      obtain ⟨C, _, hC⟩ := Finset.mem_image.mp haCh
      have hs := f1 C
      rw [hC] at hs
      obtain ⟨hs1, hs2⟩ := hs
      have hs3 : Surv S a (c a) := by
        have := hs1 ha
        rw [← this]; exact ⟨hs1, hs2⟩
      have := h1 haCh hs3
      simp only [lab] at hlab
      omega
    · intro u v ε huv hu hv
      rw [comp_some hu, comp_some hv]
      congr 1
      apply SimpleGraph.ConnectedComponent.sound
      apply SimpleGraph.Adj.reachable
      have hadj : (Aux G c A r).Adj (Sum.inl ⟨(u, ε), hu.1⟩) (Sum.inl ⟨(v, ε), hv.1⟩) :=
        Or.inl ⟨huv, rfl⟩
      simp [hadj, hu.2, hv.2]
    · intro v hv
      have hv1 : v ∉ A := fun h => hv (Finset.mem_union_left _ h)
      have hv2 : ∀ ε, Surv S v ε := by
        intro ε
        by_contra h
        exact hv (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, ε, h⟩))
      refine ⟨hv2, ?_⟩
      rw [comp_some (hv2 false), comp_some (hv2 true)]
      congr 1
      apply SimpleGraph.ConnectedComponent.sound
      apply SimpleGraph.Adj.reachable
      have hadj : (Aux G c A r).Adj (Sum.inl ⟨(v, false), (hv2 false).1⟩)
          (Sum.inl ⟨(v, true), (hv2 true).1⟩) := Or.inr ⟨rfl, by simp⟩
      simp [hadj, (hv2 false).2, (hv2 true).2]
    · intro v hv
      obtain ⟨C, _, hC⟩ := Finset.mem_image.mp hv
      exact ⟨φ C, hC ▸ f1 C⟩
    · intro v ε hv h
      exact h.1 hv
    · intro u v ε δ hu hv h1 h2 h3
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨C', _, rfl⟩ := Finset.mem_image.mp hv
      rw [funi C ε h1, funi C' δ h2, f2, f2] at h3
      rw [Subtype.ext (Option.some.inj h3)]
    · intro v hv hvZ
      by_contra h
      exact hvZ (Finset.mem_sdiff.mpr ⟨hv, h⟩)

/-- Either `K` disjoint paths of odd label with ends in `A`, or `2 * K` vertices meeting all. -/
theorem odd_paths {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (A : Finset V) (K : ℕ) :
    (∃ F, OddFam G c Finset.univ A F ∧ F.card = K) ∨
    ∃ Z : Finset V, Z.card ≤ 2 * K ∧ ∀ l a b, a ∈ A → b ∈ A → a ≠ b → LP G l a b →
      lab c l a b = 1 → ∃ v ∈ l, v ∈ Z := by
  classical
  by_cases hA : A.card ≤ 2 * K
  · right
    exact ⟨A, hA, fun l a b ha _ _ hl _ => ⟨a, hl.start_mem, ha⟩⟩
  push Not at hA
  by_cases hM : ∃ M : (Aux G c A (A.card - 2 * K)).Subgraph, M.IsPerfectMatching
  · left
    obtain ⟨M, hM⟩ := hM
    obtain ⟨F, hF, hFc⟩ := matching_case G c A _ M hM
    obtain ⟨F', hF', hc⟩ := Finset.exists_subset_card_eq (show K ≤ F.card by omega)
    exact ⟨F', ⟨fun l hl => hF.1 l (hF' hl), fun l hl m hm => hF.2 l (hF' hl) m (hF' hm)⟩, hc⟩
  · right
    rw [SimpleGraph.tutte] at hM
    push Not at hM
    obtain ⟨S, hS⟩ := hM
    obtain ⟨Z, hZ, h⟩ := violator_case G c A _ (by omega) S hS
    exact ⟨Z, by omega, h⟩

end ChenPrescribedParityMarker
