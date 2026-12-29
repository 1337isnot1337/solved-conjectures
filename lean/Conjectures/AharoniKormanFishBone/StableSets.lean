import Conjectures.AharoniKormanFishBone.Bands
import Conjectures.AharoniKormanFishBone.Counterexample

/-!
# Every poset of finite width has a `κ`-stable subset

Sections 6 and 7 of the written proof: the steps (6.1) and (6.2), Lemma 14, Kőnig's lemma, and
Theorem 2.
-/

set_option linter.unusedSectionVars false

universe u

namespace AharoniKormanFishBone

open Cardinal Set

variable {P : Type u} [PartialOrder P] {κ : Cardinal.{u}}

/-- **Kőnig's lemma** for a sequence of finite nonempty types in which every element of the next
type has a predecessor. -/
lemma konig {α : ℕ → Type u} [∀ n, Finite (α n)] [∀ n, Nonempty (α n)]
    (r : ∀ n, α n → α (n + 1) → Prop) (h : ∀ n b, ∃ a, r n a b) :
    ∃ x : ∀ n, α n, ∀ n, r n (x n) (x (n + 1)) := by
  classical
  have h1 : ∀ N, ∀ b : α N, ∃ x : ∀ n, α n, x N = b ∧ ∀ n < N, r n (x n) (x (n + 1)) := by
    intro N
    induction N with
    | zero =>
      exact fun b => ⟨Function.update (fun n => Classical.arbitrary _) 0 b, by simp, by simp⟩
    | succ N ih =>
      intro b
      obtain ⟨a, ha⟩ := h N b
      obtain ⟨x, hx, hx'⟩ := ih a
      refine ⟨Function.update x (N + 1) b, by simp, fun n hn => ?_⟩
      rw [Function.update_of_ne (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · rw [Function.update_of_ne (by omega)]
        exact hx' n hn
      · rw [Function.update_self, hx]; exact ha
  choose x _ hx' using fun N => h1 N (Classical.arbitrary _)
  obtain ⟨χ, hχ⟩ := Finset.rado_selection (β := α) fun s => x (s.sup id)
  refine ⟨χ, fun n => ?_⟩
  obtain ⟨t, ht, ht'⟩ := hχ {n, n + 1}
  rw [ht' n (by simp), ht' (n + 1) (by simp)]
  refine hx' _ n (Nat.lt_of_succ_le ?_)
  exact Finset.le_sup (f := id) (ht (by simp : n + 1 ∈ ({n, n + 1} : Finset ℕ)))

namespace Band

variable {B z : Set P}

/-- The choice of `c_n` and `a_{n+1}` in Section 6, with the properties (6.1) and (6.2). -/
lemma exists_step [ChainCover P] (hκ : ℵ₀ ≤ κ) (hb : Band κ B z) {a s : P} (ha : a ∈ z)
    (hs : s ∈ z) : ∃ d ∈ z, ∃ a' ∈ z, s ≤ a' ∧ a ≤ d ∧ (EndsIn κ B a d).Nonempty ∧
      (∀ h ⊆ B, DEnd κ h → (∀ x ∈ h, ¬ x < a') → ∀ x ∈ h, d < x) ∧
      ∀ h ⊆ B, DEnd κ h → (∀ x ∈ h, d < x) → ∀ T, Stable κ (B ∩ Lo h) T →
        ∃ f ⊆ T, f ∈ EndsIn κ B a d := by
  obtain ⟨a₁, ha₁, -, h1⟩ := hb.lemma_10_2 hκ ha
  obtain ⟨e₀, he₀B, he₀, h2⟩ := hb.lemma_9 hκ (hb.zB ha₁)
  obtain ⟨x₀, hx₀⟩ := he₀.1
  obtain ⟨b, hbz, hxb, -⟩ := hb.exists_upper hκ (he₀B hx₀) ha
  obtain ⟨d, hd, hbd, h3⟩ := hb.lemma_10_2 hκ hbz
  obtain ⟨a₂, ha₂, -, h4⟩ := hb.lemma_10_2 hκ hd
  obtain ⟨a', ha', h5, h6⟩ : ∃ q ∈ z, a₂ ≤ q ∧ s ≤ q := by
    rcases hb.hz.2.1 a₂ ha₂ s hs with h | h
    · exact ⟨s, hs, h, le_rfl⟩
    · exact ⟨a₂, ha₂, le_rfl, h⟩
  have he := (he₀.tail hκ hx₀).1
  set e := e₀ ∩ Iic x₀
  have heB : e ⊆ B := fun x hx => he₀B hx.1
  have hae : ∀ x ∈ e, a < x := fun x hx => h1 e₀ he₀B he₀ h2 x hx.1
  have heb : ∀ x ∈ e, x < b := fun x hx => lt_of_le_of_lt hx.2 hxb
  have hE : e ∈ EndsIn κ B a d :=
    ⟨he, heB, fun x hx => ⟨(hae x hx).not_gt, (heb x hx).trans_le hbd⟩⟩
  refine ⟨d, hd, a', ha', h6, ?_, ⟨e, hE⟩, fun h hhB hh h7 => h4 h hhB hh fun x hx h8 =>
    h7 x hx (h8.trans_le h5), fun h hhB hh h7 T hT => ?_⟩
  · obtain ⟨x, hx⟩ := he.1
    exact (((hae x hx).trans (heb x hx)).trans_le hbd).le
  by_cases h8 : e ⊆ T
  · exact ⟨e, h8, hE⟩
  obtain ⟨s, hse, hsT⟩ := not_subset.1 h8
  have h9 := hT.le (x := s) ⟨heB hse, fun x hx =>
    ((heb s hse).trans_le hbd).trans (h7 x hx)⟩ hsT
  obtain ⟨f, hf, hf' | hf'⟩ := exists_end hκ h9
  · have hfB : f ⊆ B := fun x hx => (hT.subset (hf hx).2).1
    obtain ⟨y, hy, hyd⟩ : ∃ y ∈ f, y < d := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y, hy⟩ := hf'.1
      exact (hf hy).1.1 ((heb s hse).trans (h3 f hfB hf' hcon y hy)).le
    exact ⟨f ∩ Iic y, fun x hx => (hf hx.1).2, (hf'.tail hκ hy).1, fun x hx => hfB hx.1,
      fun x hx => ⟨fun h10 => (hf hx.1).1.2 (h10.trans (hae s hse)).le,
        lt_of_le_of_lt hx.2 hyd⟩⟩
  · exact absurd hf' (hb.no_uEnd_Lo hh.1 hhB f fun x hx => hT.subset (hf hx).2)

/-- The relation `l → h` of Section 7. -/
def Arrow (κ : Cardinal.{u}) (B l h : Set P) : Prop :=
  (∀ t ∈ l, t ∈ Lo h) ∧ ∃ S, Stable κ (B ∩ Lo h) S ∧ Reaches κ S l

/-- **Lemma 14**, for one step of the construction in Section 6. -/
theorem lemma_14 [ChainCover P] (hκ : ℵ₀ ≤ κ) (hb : Band κ B z) {st : Set P → P}
    (hst : ∀ l ⊆ B, DEnd κ l → st l ∈ l ∧ ∀ h ⊆ B, DEnd κ h → (∃ t ∈ l, t ∈ Lo h) →
      (∃ x ∈ h, x < st l) → ∃ S, Stable κ (B ∩ Lo h) S ∧ Reaches κ S l)
    {a d : P} {F : Set (Set P)} (hF : F ⊆ EndsIn κ B a d)
    (hcov : ∀ h ∈ EndsIn κ B a d, ∃ l ∈ F, Near l (st l) h)
    (h62 : ∀ h ⊆ B, DEnd κ h → (∀ x ∈ h, d < x) → ∀ T, Stable κ (B ∩ Lo h) T →
        ∃ f ⊆ T, f ∈ EndsIn κ B a d)
    {h : Set P} (hhB : h ⊆ B) (hh : DEnd κ h) (hdh : ∀ x ∈ h, d < x) :
    ∃ l ∈ F, Arrow κ B l h := by
  obtain ⟨T, hT⟩ := lemma_5_2 hκ (hb.no_uEnd_Lo hh.1 hhB)
  obtain ⟨f, hfT, hf⟩ := h62 h hhB hh hdh T hT
  obtain ⟨l, hl, hn⟩ := hcov f hf
  have hlE := hF hl
  exact ⟨l, hl, fun t ht x hx => (hlE.2.2 t ht).2.trans (hdh x hx),
    lemma_12 (hst l hlE.2.1 hlE.1).2 hT hf.1 hfT hn⟩

/-- Section 7: the band of a counterexample does not exist. -/
theorem false [ChainCover P] (hκ : ℵ₀ ≤ κ) (hb : Band κ B z) : False := by
  obtain ⟨zs, hzs, -, hcof⟩ := hb.lemma_10_1 hκ
  have hst : ∀ l : Set P, ∃ s, l ⊆ B → DEnd κ l → s ∈ l ∧ ∀ h ⊆ B, DEnd κ h →
      (∃ t ∈ l, t ∈ Lo h) → (∃ x ∈ h, x < s) →
        ∃ S, Stable κ (B ∩ Lo h) S ∧ Reaches κ S l := by
    intro l
    by_cases h : l ⊆ B ∧ DEnd κ l
    · obtain ⟨s, hs, h1⟩ := hb.lemma_11 hκ h.1 h.2
      exact ⟨s, fun _ _ => ⟨hs, h1⟩⟩
    · exact ⟨hb.hz.1.some, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose st hst using hst
  choose d hd a' ha' h1 h2 h3 h4 h5 using fun (a : z) (n : ℕ) =>
    hb.exists_step hκ a.2 (hzs n)
  let A : ℕ → z := fun n => Nat.rec ⟨_, hb.hz.1.some_mem⟩ (fun n a => ⟨a' a n, ha' a n⟩) n
  let D : ℕ → P := fun n => d (A n) n
  have hA : ∀ n, zs n ≤ A (n + 1) := fun n => h1 (A n) n
  have h61 : ∀ n, ∀ h ∈ EndsIn κ B (A (n + 1)).1 (D (n + 1)), ∀ x ∈ h, D n < x :=
    fun n h hh => h4 (A n) n h hh.2.1 hh.1 fun x hx => (hh.2.2 x hx).1
  choose F hFfin hFE hFcov using fun n =>
    hb.lemma_13 hκ (st := st) (fun l h h' => (hst l h h').1) (A n).1 (hb.zB (hd (A n) n))
  have : ∀ n, Finite (F n) := fun n => hFfin n
  have : ∀ n, Nonempty (F n) := fun n => by
    obtain ⟨e, he⟩ := h3 (A n) n
    obtain ⟨l, hl, -⟩ := hFcov n e he
    exact ⟨⟨l, hl⟩⟩
  obtain ⟨lam, hlam⟩ := konig (α := fun n => F n) (fun n l h => Arrow κ B l.1 h.1) fun n h => by
    have hh := hFE (n + 1) h.2
    obtain ⟨l, hl, h6⟩ := hb.lemma_14 hκ hst (hFE n) (hFcov n) (h5 (A n) n) hh.2.1 hh.1
      (h61 n _ hh)
    exact ⟨⟨l, hl⟩, h6⟩
  have hE : ∀ n, (lam n).1 ∈ EndsIn κ B (A n).1 (D n) := fun n => hFE n (lam n).2
  choose hlt T hT f hfT hf hfl using hlam
  -- the pieces
  let S : ℕ → Set P := fun n => T n ∩ (B ∩ Lo (lam (n + 1)).1 ∩ Up (lam n).1)
  have hS : ∀ n, Stable κ (B ∩ Lo (lam (n + 1)).1 ∩ Up (lam n).1) (S n) := fun n => by
    have := lemma_6_3 (hT n) (hf n) (hfT n)
    rwa [hfl n] at this
  have hfS : ∀ n, f n ⊆ S n := fun n x hx =>
    ⟨hfT n hx, (hT n).subset (hfT n hx), hfl n ▸ subset_Up _ hx⟩
  have hLo : ∀ {n m}, n ≤ m → Lo (lam n).1 ⊆ Lo (lam m).1 := fun {n m} h =>
    monotone_nat_of_le_succ (f := fun n => Lo (lam n).1) (fun n x hx y hy => by
      obtain ⟨t, ht⟩ := (hE n).1.1
      exact (hx t ht).trans (hlt n t ht y hy)) h
  have hUp : ∀ {n m}, n ≤ m → Up (lam m).1 ⊆ Up (lam n).1 := fun {n m} h =>
    antitone_nat_of_succ_le (f := fun n => Up (lam n).1) (fun n => Up_subset fun y hy => by
      obtain ⟨t, ht⟩ := (hE n).1.1
      exact ⟨t, ht, (hlt n t ht y hy).le⟩) h
  refine hb.no (lam 0).1 (hE 0).2.1 (hE 0).1 ⟨⋃ n, S n, ?_⟩
  have hSn : ∀ {n x}, x ∈ S n → x ∈ B ∧ x ∈ Lo (lam (n + 1)).1 ∧ x ∈ Up (lam n).1 :=
    fun h => ⟨h.2.1.1, h.2.1.2, h.2.2⟩
  have key : ∀ v ∈ B ∩ Up (lam 0).1, ((#(I v ∩ ⋃ n, S n : Set P) < κ) ↔ v ∈ ⋃ n, S n) := by
    rintro v ⟨hvB, hv0⟩
    have hex : ∃ n, v ∈ Lo (lam n).1 := by
      obtain ⟨n, hn⟩ := hcof v hvB
      exact ⟨n + 2, fun x hx => hn.trans_le ((hA n).trans ((h2 (A (n + 1)) (n + 1)).trans
        (h61 (n + 1) _ (hE (n + 2)) x hx).le))⟩
    classical
    obtain ⟨n, hn, hn'⟩ : ∃ n, v ∉ Lo (lam n).1 ∧ v ∈ Lo (lam (n + 1)).1 := by
      have h6 := Nat.find_spec hex
      rcases h7 : Nat.find hex with _ | n
      · rw [h7] at h6
        exact absurd hv0 (DEnd.Lo_disjoint_Up h6)
      · exact ⟨n, Nat.find_min hex (h7 ▸ n.lt_succ_self), h7 ▸ h6⟩
    have hlow : ∀ m < n, ∀ x ∈ S m, x ∈ Lo (lam n).1 := fun m hm x hx =>
      hLo (Nat.succ_le_of_lt hm) (hSn hx).2.1
    have hhigh : ∀ m, n < m → ∀ x ∈ S m, v < x := fun m hm x hx =>
      Lo_lt_Up (hLo (Nat.succ_le_of_lt hm) hn') (hSn hx).2.2
    by_cases hvU : v ∈ Up (lam n).1
    · have h6 : (I v ∩ ⋃ n, S n : Set P) = I v ∩ S n := by
        ext x
        refine ⟨fun ⟨hx, hx'⟩ => ⟨hx, ?_⟩, fun hx => ⟨hx.1, mem_iUnion.2 ⟨n, hx.2⟩⟩⟩
        obtain ⟨m, hm⟩ := mem_iUnion.1 hx'
        rcases lt_trichotomy m n with h | rfl | h
        · exact absurd (Lo_lt_Up (hlow m h x hm) hvU).le hx.2
        · exact hm
        · exact absurd (hhigh m h x hm).le hx.1
      have h7 : v ∈ ⋃ n, S n ↔ v ∈ S n := by
        refine ⟨fun hx' => ?_, fun hx => mem_iUnion.2 ⟨n, hx⟩⟩
        obtain ⟨m, hm⟩ := mem_iUnion.1 hx'
        rcases lt_trichotomy m n with h | rfl | h
        · exact absurd (hlow m h v hm) hn
        · exact hm
        · exact absurd (hhigh m h v hm) (lt_irrefl v)
      rw [h6, h7]
      refine ⟨fun h => ?_, (hS n).lt⟩
      by_contra h8
      exact absurd h (not_lt.2 ((hS n).le ⟨⟨hvB, hn'⟩, hvU⟩ h8))
    · have h6 : ParD v (f n) := ParD.congr (hfl n).symm ⟨hvU, hn⟩
      refine ⟨fun h => absurd h (not_lt.2 (h6.attack (hf n)
        ((hfS n).trans (subset_iUnion S n)))), fun hx' => ?_⟩
      obtain ⟨m, hm⟩ := mem_iUnion.1 hx'
      rcases lt_trichotomy m n with h | rfl | h
      · exact absurd (hlow m h v hm) hn
      · exact absurd (hSn hm).2.2 hvU
      · exact absurd (hhigh m h v hm) (lt_irrefl v)
  have hsub : (⋃ n, S n) ⊆ B ∩ Up (lam 0).1 := iUnion_subset fun n x hx =>
    ⟨(hSn hx).1, hUp (Nat.zero_le n) (hSn hx).2.2⟩
  exact stable_of hsub (fun x hx => (key x (hsub hx)).2 hx) fun x hx hx' => by
    by_contra h
    exact hx' ((key x hx).1 (not_le.1 h))

end Band

/-! ### Components of the incomparability graph -/

/-- The component of `x` in the graph on `U` in which incomparable elements are adjacent. -/
def comp (U : Set P) (x : P) : Set P :=
  {y | Relation.ReflTransGen (fun a b => b ∈ U ∧ b ∈ I a) x y}

lemma mem_comp_self (U : Set P) (x : P) : x ∈ comp U x := Relation.ReflTransGen.refl

lemma comp_subset_self {U : Set P} {x : P} (hx : x ∈ U) : comp U x ⊆ U := by
  intro y hy
  induction hy with
  | refl => exact hx
  | tail _ h _ => exact h.1

lemma comp_closed {U : Set P} {x y w : P} (hy : y ∈ comp U x) (hw : w ∈ U) (h : w ∈ I y) :
    w ∈ comp U x := Relation.ReflTransGen.tail hy ⟨hw, h⟩

/-- The component is connected: a nonempty part that is closed under adjacency is everything. -/
lemma comp_subset {U S : Set P} {x : P}
    (hS : ∀ a ∈ S, ∀ b ∈ comp U x, b ∈ I a → b ∈ S) (hne : ∃ s ∈ S, s ∈ comp U x) :
    comp U x ⊆ S := by
  have h1 : x ∈ S := by
    obtain ⟨s, hs, hs'⟩ := hne
    induction hs' with
    | refl => exact hs
    | tail h1 h2 ih => exact ih (hS _ hs _ h1 (I_symm h2.2))
  intro y hy
  have h2 : ∀ y, Relation.ReflTransGen (fun a b => b ∈ U ∧ b ∈ I a) x y → y ∈ S := by
    intro y hy
    induction hy with
    | refl => exact h1
    | tail h3 h4 ih => exact hS _ ih _ (Relation.ReflTransGen.tail h3 h4) h4.2
  exact h2 y hy

/-- (4.1) for a component. -/
lemma comp_conn {U : Set P} {x : P} (L R : Set P) (hU : L ∪ R = comp U x)
    (hL : L.Nonempty) (hR : R.Nonempty) : ∃ l ∈ L, ∃ r ∈ R, ¬ l < r := by
  by_contra hcon
  push Not at hcon
  obtain ⟨l, hl⟩ := hL
  obtain ⟨r, hr⟩ := hR
  have h1 : comp U x ⊆ L := comp_subset (fun a ha b hb hab => by
    rw [← hU] at hb
    exact hb.resolve_right fun h => hab.1 (hcon a ha b h).le) ⟨l, hl, hU ▸ Or.inl hl⟩
  exact lt_irrefl r (hcon r (h1 (hU ▸ Or.inr hr)) r hr)

/-! ### Theorem 2 -/

/-- A counterexample has no guarded `κ`-down-end. -/
lemma Bad.false_of_guarded [ChainCover P] (hκ : ℵ₀ ≤ κ) {U : Set P} (h : Bad κ U) {t : Set P}
    (ht : DEnd κ t) (htU : t ⊆ U) (hg : ∃ x ∈ U, ParD x t) : False := by
  obtain ⟨z, hz, hz', hmin⟩ := h.lemma_8 hκ ht htU hg
  have hUpU : ∀ {e : Set P}, e ⊆ U ∩ Up t ∩ Dn z → Up e ⊆ Up t := fun he =>
    Up_subset fun x hx => (he hx).1.2
  refine Band.false (κ := κ) (B := U ∩ Up t ∩ Dn z) (z := z) hκ
    ⟨fun x hx => ⟨hz hx, subset_Dn z hx⟩, hz', inter_subset_right, ?_, ?_, ?_⟩
  · intro y hy hy' b hb
    rw [hmin y (hy.trans inter_subset_left) hy' (hy.trans inter_subset_right)]
    exact hb.2
  · obtain ⟨y, hy⟩ := hz'.1
    obtain ⟨x, hx, hxy⟩ := (hz hy).2
    exact ⟨t ∩ Iic x, fun s hs => ⟨⟨htU hs.1, subset_Up t hs.1⟩, y, hy, le_trans hs.2 hxy⟩,
      (ht.tail hκ hx).1⟩
  · intro e he he' hst
    refine h.no_band hκ he' (fun x hx => (he hx).1.1) hz' (fun x hx => (hz hx).1) ?_ ?_
    · obtain ⟨x, hx⟩ := he'.1
      exact link_iff_dn.2 ⟨x, hx, (he hx).2⟩
    · have h1 : U ∩ Up e ∩ (U ∩ Dn z) = U ∩ Up t ∩ Dn z ∩ Up e := by
        ext x
        exact ⟨fun hx => ⟨⟨⟨hx.1.1, hUpU he hx.1.2⟩, hx.2.2⟩, hx.1.2⟩,
          fun hx => ⟨⟨hx.1.1.1, hx.2⟩, hx.1.1.1, hx.1.2⟩⟩
      rwa [h1]

/-- There is no counterexample. -/
lemma Bad.false [ChainCover P] (hκ : ℵ₀ ≤ κ) {U : Set P} (h : Bad κ U) : False := by
  obtain ⟨x, hx⟩ := h.ne
  have h1 : κ ≤ #(I x ∩ U : Set P) := by
    by_contra hlt
    exact h.no {x} (singleton_nonempty x) (admissible_singleton hκ hx (not_le.1 hlt))
  obtain ⟨e, he, he' | he'⟩ := exists_end hκ h1
  · obtain ⟨s, hs⟩ := he'.1
    exact h.false_of_guarded hκ he' (fun y hy => (he hy).2)
      ⟨x, hx, ParD.of_tail hκ he' hs fun y hy _ => (he hy).1⟩
  · obtain ⟨s, hs⟩ := he'.1
    exact Bad.false_of_guarded (P := Pᵒᵈ) hκ (U := U) (t := e) h.dual (dEnd_dual.2 he')
      (fun y hy => (he hy).2)
      ⟨x, hx, ParU.of_tail hκ he' hs fun y hy _ => (he hy).1⟩

/-- **Theorem 2** for subsets of `P`, by induction on the width. -/
theorem hasStable_of_width [ChainCover P] (hκ : ℵ₀ ≤ κ) (w : ℕ) (Q : Set P)
    (hw : ∀ s : Finset P, (s : Set P) ⊆ Q → IsAntichain (· ≤ ·) (s : Set P) → s.card ≤ w) :
    HasStable κ Q := by
  classical
  induction w generalizing Q with
  | zero =>
    have hQ : Q = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
      have := hw {x} (by simpa using hx) (by simp)
      simp at this
    subst hQ
    exact ⟨∅, stable_of le_rfl (by simp) (by simp)⟩
  | succ w ih =>
    refine lemma_3 hκ fun U hU ⟨x, hx⟩ => ?_
    by_contra hcon
    push Not at hcon
    have hsub := comp_subset_self hx
    refine Bad.false (κ := κ) (U := comp U x) hκ ⟨⟨x, mem_comp_self U x⟩, fun K hK hA => ?_,
      fun y hy Q' hQ' => ih Q' fun s hs hanti => ?_, comp_conn⟩
    · refine hcon K hK ?_
      have h1 : ∀ k ∈ K, k ∈ comp U x := fun k hk => (hA.1 hk).1
      refine ⟨fun k hk => ⟨hsub (h1 k hk), (hA.1 hk).2⟩, fun k hk => ⟨hsub (h1 k hk), ?_⟩⟩
      refine (mono_card ?_).trans_lt (hA.2 hk).2
      exact fun y hy => ⟨hy.1, comp_closed (h1 k hk) hy.2.1 hy.1, hy.2.2⟩
    · have hys : y ∉ s := fun h => notMem_I_self y (hQ' (hs h)).1
      have := hw (insert y s) (by
        rw [Finset.coe_insert]
        exact insert_subset (hU (hsub hy)) fun q hq => hU (hsub (hQ' (hs hq)).2)) (by
        rw [Finset.coe_insert]
        exact hanti.insert (fun q hq _ => (hQ' (hs hq)).1.2) fun q hq _ => (hQ' (hs hq)).1.1)
      rw [Finset.card_insert_of_notMem hys] at this
      omega

/-- **Theorem 2.** Every subset of a poset of finite width has a `κ`-stable subset, for every
infinite cardinal `κ`. -/
theorem theorem_2 [h : ChainCover P] (hκ : ℵ₀ ≤ κ) (Q : Set P) : HasStable κ Q := by
  obtain ⟨n, c, hc⟩ := h.cover
  refine hasStable_of_width hκ n Q fun s _ hs => ?_
  have h1 : Set.InjOn c (s : Set P) := fun x hx y hy hxy => by
    by_contra hne
    rcases hc x y hxy with h | h
    · exact hs hx hy hne h
    · exact hs hy hx (Ne.symm hne) h
  simpa using Finset.card_le_card_of_injOn c (fun x _ => Finset.mem_univ (c x)) h1

end AharoniKormanFishBone
