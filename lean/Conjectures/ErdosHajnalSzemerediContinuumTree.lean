import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.PiLex

/-!
# The continuum tree graph of the Erdős–Hajnal–Szemerédi independence-ratio question

Formalization of `results/erdos-hajnal-szemeredi-independence/continuum-tree.md`.
There is a graph on continuum many vertices whose chromatic number is exactly `ℵ₁`
and in which every nonempty finite set of `n` vertices contains an independent set
of size at least `(n + 1) / 3`.  Under the continuum hypothesis, taken as an explicit
hypothesis, the graph has `ℵ₁` vertices, which is the affirmative answer to
Erdős–Hajnal–Szemerédi, Problem 2, in that case.  The consistency of the negative
answer (forcing) is not formalized here.

The nodes of the tree are the sequences of elements of `I` (a well-ordered set of
cardinality continuum, with least element `⊥` playing the role of the ordinal `0`)
whose length is an element of `W` (the well-order of type `ω₁`, so that lengths are
exactly the countable ordinals).  A sequence is stored as a total function `W → I`
that equals `⊥` from the length on.  Instead of one injection `j_t` for each node
`t`, a single injection `j` of all nodes into the non-`⊥` elements is used.
-/

namespace ErdosHajnalSzemerediContinuumTree

open Cardinal Set Order

/-- The countable ordinals: the well-order of type `ω₁`. -/
abbrev W : Type := (ℵ_ 1 : Cardinal.{0}).ord.ToType

/-- The entries of the sequences: the well-order of type `𝔠.ord`. -/
abbrev I : Type := (𝔠 : Cardinal.{0}).ord.ToType

noncomputable instance : Nonempty W :=
  mk_ne_zero_iff.1 (by rw [mk_ord_toType]; exact (aleph_pos 1).ne')

instance : Nonempty I :=
  mk_ne_zero_iff.1 (by rw [mk_ord_toType]; exact continuum_ne_zero)

noncomputable instance : OrderBot W := WellFoundedLT.toOrderBot _

noncomputable instance : OrderBot I := WellFoundedLT.toOrderBot _

instance : NoMaxOrder W := Cardinal.noMaxOrder (aleph0_le_aleph 1)

instance : NoMaxOrder I := Cardinal.noMaxOrder aleph0_le_continuum

theorem mk_W : #W = ℵ_ 1 := mk_ord_toType _

theorem mk_I : #I = 𝔠 := mk_ord_toType _

theorem countable_Iio (a : W) : (Iio a).Countable :=
  le_aleph0_iff_set_countable.1 (lt_aleph_one_iff.1 ((mk_Iio_lt a
    (by rw [mk_W]; exact (Ordinal.type_toType _).symm)).trans_eq mk_W))

/-- Every countable set of countable ordinals has an upper bound below `ω₁`. -/
theorem exists_bound {s : Set W} (hs : s.Countable) : ∃ b, ∀ a ∈ s, a ≤ b := by
  by_contra h
  push Not at h
  have hcov : (univ : Set W) ⊆ ⋃ a ∈ s, Iio a := fun b _ => by
    obtain ⟨a, ha, hab⟩ := h b
    exact mem_biUnion ha hab
  have huniv : (univ : Set W).Countable :=
    (hs.biUnion fun a _ => countable_Iio a).mono hcov
  have := le_aleph0_iff_set_countable.2 huniv
  rw [mk_univ, mk_W] at this
  exact absurd this (not_le.2 aleph0_lt_aleph_one)

/-! ### The tree -/

/-- A node: a sequence of elements of `I` of countable ordinal length `len`. -/
@[ext]
structure Node where
  len : W
  val : W → I
  tail : ∀ a, len ≤ a → val a = ⊥

/-- `t ≤ q` means that the sequence `q` extends the sequence `t`. -/
instance : PartialOrder Node where
  le t q := t.len ≤ q.len ∧ ∀ a < t.len, t.val a = q.val a
  le_refl t := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans t q r h h' :=
    ⟨h.1.trans h'.1, fun a ha => (h.2 a ha).trans (h'.2 a (ha.trans_le h.1))⟩
  le_antisymm t q h h' := by
    have hl : t.len = q.len := le_antisymm h.1 h'.1
    refine Node.ext hl (funext fun a => ?_)
    rcases lt_or_ge a t.len with ha | ha
    · exact h.2 a ha
    · rw [t.tail a ha, q.tail a (hl ▸ ha)]

/-- The initial segments below a node form a chain. -/
theorem total_below {x y q : Node} (hx : x ≤ q) (hy : y ≤ q) : x ≤ y ∨ y ≤ x := by
  rcases le_total x.len y.len with h | h
  · exact Or.inl ⟨h, fun a ha => (hx.2 a ha).trans (hy.2 a (ha.trans_le h)).symm⟩
  · exact Or.inr ⟨h, fun a ha => (hy.2 a ha).trans (hx.2 a (ha.trans_le h)).symm⟩

/-- The child `t i` of `t`. -/
noncomputable def child (t : Node) (i : I) : Node where
  len := succ t.len
  val := Function.update t.val t.len i
  tail a ha := by
    have h : t.len < a := (lt_succ t.len).trans_le ha
    rw [Function.update_of_ne h.ne', t.tail a h.le]

theorem child_val_self (t : Node) (i : I) : (child t i).val t.len = i :=
  Function.update_self ..

theorem child_val_of_lt {t : Node} {i : I} {a : W} (h : a < t.len) :
    (child t i).val a = t.val a :=
  Function.update_of_ne h.ne ..

theorem le_child (t : Node) (i : I) : t ≤ child t i :=
  ⟨(lt_succ t.len).le, fun _ ha => (child_val_of_lt ha).symm⟩

/-- The empty sequence. -/
noncomputable def root : Node := ⟨⊥, fun _ => ⊥, fun _ _ => rfl⟩

/-- A countable chain of nodes has an upper bound: its union, padded by zeros up to a
countable length. -/
theorem exists_upper {s : Set Node} (hs : s.Countable)
    (hc : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) : ∃ u, ∀ x ∈ s, x ≤ u := by
  classical
  obtain ⟨b, hb⟩ := exists_bound (hs.image Node.len)
  let v : W → I := fun a =>
    if h : ∃ x ∈ s, a < x.len then h.choose.val a else ⊥
  have hv : ∀ a, b ≤ a → v a = ⊥ := by
    intro a ha
    refine dite_eq_right ?_
    rintro ⟨x, hx, hax⟩
    exact absurd (hax.trans_le (hb _ (mem_image_of_mem _ hx))) (not_lt.2 ha)
  refine ⟨⟨b, v, hv⟩, fun x hx => ⟨hb _ (mem_image_of_mem _ hx), fun a ha => ?_⟩⟩
  have h : ∃ x ∈ s, a < x.len := ⟨x, hx, ha⟩
  change x.val a = v a
  simp only [v, dite_eq_left h]
  obtain ⟨hys, hay⟩ := h.choose_spec
  rcases hc x hx _ hys with hxy | hyx
  · exact hxy.2 a ha
  · exact (hyx.2 a hay).symm

/-! ### The number of nodes -/

theorem mk_Node : #Node = 𝔠 := by
  apply le_antisymm
  · let f : Node → Σ a : W, (Iio a → I) := fun t => ⟨t.len, fun b => t.val b⟩
    have hf : Function.Injective f := by
      rintro ⟨l, v, hv⟩ ⟨l', v', hv'⟩ h
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
      have h3 := eq_of_heq h2
      refine Node.ext rfl (funext fun a => ?_)
      rcases lt_or_ge a l with ha | ha
      · exact congrFun h3 ⟨a, ha⟩
      · exact (hv a ha).trans (hv' a ha).symm
    refine (mk_le_of_injective hf).trans ?_
    rw [mk_sigma]
    have hterm : ∀ a : W, #(Iio a → I) ≤ 𝔠 := fun a => by
      rw [mk_arrow, lift_id, lift_id, mk_I]
      calc (𝔠 : Cardinal.{0}) ^ #(Iio a)
          ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero
            (le_aleph0_iff_set_countable.2 (countable_Iio a))
        _ = 𝔠 := continuum_power_aleph0
    refine (sum_le_sum _ (fun _ => 𝔠) hterm).trans ?_
    rw [sum_const', mk_W]
    exact (mul_le_mul' aleph_one_le_continuum le_rfl).trans continuum_mul_self.le
  · have hf : Function.Injective (child root) := by
      intro i i' h
      have h' := congrArg (fun t : Node => t.val root.len) h
      simpa only [child_val_self] using h'
    exact mk_I ▸ mk_le_of_injective hf

theorem exists_j : ∃ j : Node → I, Function.Injective j ∧ ∀ q, j q ≠ ⊥ := by
  have h : #Node ≤ #I := by rw [mk_Node, mk_I]
  obtain ⟨e⟩ := h
  exact ⟨fun q => succ (e q), fun a b hab => e.injective (succ_injective hab),
    fun q => ((bot_le.trans_lt (lt_succ (e q))).ne')⟩

/-- The injection of the nodes into the nonzero indices. -/
noncomputable def j : Node → I := exists_j.choose

theorem j_injective : Function.Injective j := exists_j.choose_spec.1

theorem j_ne_bot (q : Node) : j q ≠ ⊥ := exists_j.choose_spec.2 q

/-! ### The graph -/

/-- There is an arc from the child `t (j q)` to every node of the interval `[t0, q]`. -/
def Arc (a x : Node) : Prop :=
  ∃ t q : Node, a = child t (j q) ∧ child t ⊥ ≤ x ∧ x ≤ q

/-- The underlying simple graph. -/
def G : SimpleGraph Node := SimpleGraph.fromRel Arc

/-- Unfolding of an arc: where source and target first differ. -/
theorem Arc.spec {a x : Node} (h : Arc a x) :
    ∃ t : Node, t ≤ a ∧ t ≤ x ∧ a.len = succ t.len ∧ child t ⊥ ≤ x ∧
      a.val t.len ≠ ⊥ ∧ x.val t.len = ⊥ := by
  obtain ⟨t, q, rfl, h0, -⟩ := h
  refine ⟨t, le_child _ _, (le_child _ _).trans h0, rfl, h0, ?_, ?_⟩
  · rw [child_val_self]; exact j_ne_bot q
  · rw [← h0.2 t.len (lt_succ t.len), child_val_self]

theorem Arc.ne {a x : Node} (h : Arc a x) : a ≠ x := by
  obtain ⟨t, -, -, -, -, h1, h2⟩ := h.spec
  rintro rfl
  exact h1 h2

/-- The sequence of a node, in the lexicographic order. -/
def key (t : Node) : Lex (W → I) := toLex t.val

/-- All arcs decrease the lexicographic order. -/
theorem Arc.key_lt {a x : Node} (h : Arc a x) : key x < key a := by
  obtain ⟨t, hta, htx, -, -, h1, h2⟩ := h.spec
  refine ⟨t.len, fun b hb => ?_, ?_⟩
  · exact (htx.2 b hb).symm.trans (hta.2 b hb)
  · change x.val t.len < a.val t.len
    rw [h2]
    exact bot_lt_iff_ne_bot.2 h1

/-- The targets of one source form a chain. -/
theorem Arc.chain {a x y : Node} (hx : Arc a x) (hy : Arc a y) : x ≤ y ∨ y ≤ x := by
  obtain ⟨t, q, ha, -, hxq⟩ := hx
  obtain ⟨t', q', ha', -, hyq⟩ := hy
  have h := ha.symm.trans ha'
  have hl : t.len = t'.len := succ_injective (congrArg Node.len h)
  have hj : j q = j q' := by
    have h' := congrArg (fun n : Node => n.val t.len) h
    simp only [child_val_self] at h'
    rwa [hl, child_val_self] at h'
  obtain rfl := j_injective hj
  exact total_below hxq hyq

/-! ### No colouring by the natural numbers -/

/-- Every node has an extension whose cone misses a colour of the cone of the node. -/
theorem exists_drop (f : G.Coloring ℕ) (t : Node) :
    ∃ r, t ≤ r ∧ ∃ c, (∃ y, t ≤ y ∧ f y = c) ∧ ∀ y, r ≤ y → f y ≠ c := by
  classical
  let next : ℕ → Node → Node := fun m u =>
    if h : ∃ q, u ≤ q ∧ f q = m then h.choose else u
  have le_next : ∀ m u, u ≤ next m u := fun m u => by
    simp only [next]
    split
    · next h => exact h.choose_spec.1
    · exact le_rfl
  let u : ℕ → Node := fun n => Nat.rec (child t ⊥) (fun m um => next m um) n
  have humono : Monotone u := monotone_nat_of_le_succ fun n => le_next n (u n)
  obtain ⟨r, hr⟩ := exists_upper (countable_range u) (by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases le_total m n with h | h
    · exact Or.inl (humono h)
    · exact Or.inr (humono h))
  have h0 : child t ⊥ ≤ r := hr _ ⟨0, rfl⟩
  have htr : t ≤ r := (le_child _ _).trans h0
  let s := child t (j r)
  refine ⟨r, htr, f s, ⟨s, le_child _ _, rfl⟩, fun y hry hys => ?_⟩
  have hex : ∃ q, u (f s) ≤ q ∧ f q = f s :=
    ⟨y, (hr _ ⟨_, rfl⟩).trans hry, hys⟩
  have hstep : u (f s + 1) = hex.choose := dite_eq_left hex
  have hx0 : child t ⊥ ≤ hex.choose :=
    (humono (Nat.zero_le _)).trans hex.choose_spec.1
  have hxr : hex.choose ≤ r := hstep ▸ hr (u (f s + 1)) ⟨f s + 1, rfl⟩
  have harc : Arc s hex.choose := ⟨t, r, rfl, hx0, hxr⟩
  exact f.valid (show G.Adj s hex.choose from ⟨harc.ne, Or.inl harc⟩)
    hex.choose_spec.2.symm

/-- The graph has no proper colouring by the natural numbers. -/
theorem not_colorable_nat : IsEmpty (G.Coloring ℕ) := by
  classical
  constructor
  intro f
  choose r hr c hc hmiss using exists_drop f
  -- a strictly "palette-decreasing" sequence of length `ω₁`
  let ub : (a : W) → (Iio a → Node) → Node := fun _ g =>
    if h : ∃ u, ∀ b, g b ≤ u then h.choose else root
  let g : W → Node := wellFounded_lt.fix fun a ih => r (ub a fun b => ih b.1 b.2)
  let u : W → Node := fun a => ub a fun b => g b.1
  have hg : ∀ a, g a = r (u a) := fun a => wellFounded_lt.fix_eq _ a
  have hu : ∀ a, ∀ b < a, g b ≤ u a := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro b hb
      have hch : ∀ b < a, ∀ b' < b, g b' ≤ g b := fun b hb b' hb' => by
        rw [hg b]
        exact (ih b hb b' hb').trans (hr _)
      have hex : ∃ v, ∀ b : Iio a, g b.1 ≤ v := by
        have : Countable (Iio a) := (countable_Iio a).to_subtype
        obtain ⟨v, hv⟩ := exists_upper (countable_range fun b : Iio a => g b.1) (by
          rintro _ ⟨⟨x, hx⟩, rfl⟩ _ ⟨⟨y, hy⟩, rfl⟩
          rcases lt_trichotomy x y with h | rfl | h
          · exact Or.inl (hch y hy x h)
          · exact Or.inl le_rfl
          · exact Or.inr (hch x hx y h))
        exact ⟨v, fun b => hv _ ⟨b, rfl⟩⟩
      have : u a = hex.choose := dite_eq_left hex
      rw [this]
      exact hex.choose_spec ⟨b, hb⟩
  have hinj : Function.Injective fun a => c (u a) := by
    have key : ∀ a b, b < a → c (u b) ≠ c (u a) := by
      intro a b hb h
      obtain ⟨y, hy, hfy⟩ := hc (u a)
      exact hmiss (u b) y (hg b ▸ (hu a b hb).trans hy) (hfy.trans h.symm)
    intro a b h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd h (key b a hab)
    · exact hab
    · exact absurd h.symm (key a b hab)
  have := mk_le_of_injective hinj
  rw [mk_W, mk_nat] at this
  exact absurd this (not_le.2 aleph0_lt_aleph_one)

/-! ### A colouring by `ℵ₁` colours -/

/-- The last entry of the node exists and is zero. -/
def LastZero (a : Node) : Prop := ∃ p, succ p = a.len ∧ a.val p = ⊥

theorem Arc.colour_ne {a x : Node} (h : Arc a x) (hl : a.len = x.len) :
    ¬ (LastZero a ↔ LastZero x) := by
  obtain ⟨t, -, -, hal, h0, h1, h2⟩ := h.spec
  have hxl : x.len = succ t.len := hl.symm.trans hal
  have hx : LastZero x := ⟨t.len, hxl.symm, h2⟩
  have ha : ¬ LastZero a := by
    rintro ⟨p, hp, hp0⟩
    obtain rfl : p = t.len := succ_injective (hp.trans hal)
    exact h1 hp0
  exact fun hiff => ha (hiff.2 hx)

/-- The colouring by the length and by whether the last entry is zero. -/
noncomputable def lenColoring : G.Coloring (W × Prop) :=
  SimpleGraph.Coloring.mk (fun a => (a.len, LastZero a)) <| by
    intro a b hab h
    obtain ⟨hl, hz⟩ := Prod.mk_inj.1 h
    rcases hab.2 with harc | harc
    · exact harc.colour_ne hl (Iff.of_eq hz)
    · exact harc.colour_ne hl.symm (Iff.of_eq hz.symm)

theorem mk_colours : #(W × Prop) = ℵ_ 1 := by
  rw [mk_prod, lift_id, lift_id, mk_W, mk_Prop]
  exact mul_eq_left (aleph0_le_aleph 1)
    ((ofNat_lt_aleph0 (n := 2)).le.trans (aleph0_le_aleph 1))
    two_ne_zero

/-! ### The finite independence bound -/

/-- At most `L - 1` vertices of `S` send an arc into `S`, where `L` is the number of
maximal elements of `S`. -/
theorem card_sources_lt (S M : Finset Node) [DecidablePred fun a => ∃ x ∈ S, Arc a x]
    (hMS : M ⊆ S) (hM : ∀ x ∈ M, ∀ y ∈ S, x ≤ y → x = y)
    (hcof : ∀ x ∈ S, ∃ m ∈ M, x ≤ m) (hne : M.Nonempty) :
    (S.filter fun a => ∃ x ∈ S, Arc a x).card < M.card := by
  classical
  have key_inj : ∀ m ∈ M, ∀ m' ∈ M, key m = key m' → m = m' := by
    intro m hm m' hm' h
    have hv : m.val = m'.val := toLex.injective h
    rcases le_total m.len m'.len with hl | hl
    · exact hM m hm m' (hMS hm') ⟨hl, fun a _ => congrFun hv a⟩
    · exact (hM m' hm' m (hMS hm) ⟨hl, fun a _ => (congrFun hv a).symm⟩).symm
  -- the lexicographically least maximal element above `a`
  have hleast : ∀ a ∈ S, ∃ m ∈ M, a ≤ m ∧ ∀ m' ∈ M, a ≤ m' → key m ≤ key m' := by
    intro a ha
    obtain ⟨m, hm, ham⟩ := hcof a ha
    obtain ⟨m₁, hm₁, hmin⟩ := (M.filter (a ≤ ·)).exists_min_image key
      ⟨m, Finset.mem_filter.2 ⟨hm, ham⟩⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm₁
    exact ⟨m₁, h1, h2, fun m' hm' h => hmin m' (Finset.mem_filter.2 ⟨hm', h⟩)⟩
  choose φ hφM haφ hφmin using hleast
  obtain ⟨m₀, hm₀, hm₀min⟩ := M.exists_min_image key hne
  -- a maximal element through the zero child is lexicographically smaller
  have below : ∀ a x, a ∈ S → x ∈ S → Arc a x → ∀ m ∈ M, a ≤ m →
      ∃ m' ∈ M, key m' < key m ∧ ∀ b, b ≤ a → b ≠ a → b ≤ m' := by
    intro a x ha hx hax m hm ham
    obtain ⟨t, hta, -, hal, h0, h1, -⟩ := hax.spec
    obtain ⟨m', hm', hxm'⟩ := hcof x hx
    have h0m' := h0.trans hxm'
    have htm' : t ≤ m' := (le_child _ _).trans h0m'
    have htm : t ≤ m := hta.trans ham
    have htlen : t.len < a.len := hal ▸ lt_succ t.len
    refine ⟨m', hm', ⟨t.len, fun b hb => ?_, ?_⟩, fun b hb hne' => ?_⟩
    · exact (htm'.2 b hb).symm.trans (htm.2 b hb)
    · change m'.val t.len < m.val t.len
      rw [← h0m'.2 t.len (lt_succ t.len), child_val_self, ← ham.2 t.len htlen]
      exact bot_lt_iff_ne_bot.2 h1
    · have hblen : b.len ≤ t.len := by
        refine le_of_lt_succ (hal ▸ lt_of_le_of_ne hb.1 fun h => hne' ?_)
        refine le_antisymm hb ⟨h.ge, fun c hc => (hb.2 c (h ▸ hc)).symm⟩
      have hbt : b ≤ t :=
        ⟨hblen, fun c hc => (hb.2 c hc).trans (hta.2 c (hc.trans_le hblen)).symm⟩
      exact hbt.trans htm'
  set Src := S.filter fun a => ∃ x ∈ S, Arc a x with hSrc
  have hS : ∀ a ∈ Src, a ∈ S := fun a ha => (Finset.mem_filter.1 ha).1
  let ψ : Src → Node := fun a => φ a.1 (hS a.1 a.2)
  have hψ : ∀ a : Src, ψ a ∈ M.erase m₀ := by
    rintro ⟨a, ha⟩
    have haS := hS a ha
    obtain ⟨x, hx, hax⟩ := (Finset.mem_filter.1 ha).2
    refine Finset.mem_erase.2 ⟨fun h => ?_, hφM a haS⟩
    change φ a haS = m₀ at h
    obtain ⟨m', hm', hlt, -⟩ := below a x haS hx hax m₀ hm₀ (h ▸ haφ a haS)
    exact absurd (hm₀min m' hm') (not_le.2 hlt)
  have hψinj : Function.Injective ψ := by
    rintro ⟨a, ha⟩ ⟨a', ha'⟩ h
    have haS := hS a ha
    have haS' := hS a' ha'
    change φ a haS = φ a' haS' at h
    refine Subtype.ext ?_
    have main : ∀ b b' (hb : b ∈ S) (hb' : b' ∈ S), φ b hb = φ b' hb' → b ≤ b' →
        (∃ x ∈ S, Arc b' x) → b = b' := by
      intro b b' hb hb' he hle ⟨x, hx, hbx⟩
      by_contra hne'
      obtain ⟨m', hm', hlt, hbel⟩ :=
        below b' x hb' hx hbx (φ b' hb') (hφM b' hb') (haφ b' hb')
      have := hφmin b hb m' hm' (hbel b hle hne')
      rw [he] at this
      exact absurd this (not_le.2 hlt)
    rcases total_below (haφ a haS) (h ▸ haφ a' haS') with hle | hle
    · exact main a a' haS haS' h hle (Finset.mem_filter.1 ha').2
    · exact (main a' a haS' haS h.symm hle (Finset.mem_filter.1 ha).2).symm
  have hcard : Src.card ≤ (M.erase m₀).card := by
    have := Finset.card_le_card_of_injOn (s := Src.attach) (t := M.erase m₀) ψ
      (fun a _ => hψ a) hψinj.injOn
    rwa [Finset.card_attach] at this
  exact hcard.trans_lt (Finset.card_erase_lt_of_mem hm₀)

/-- The maximal elements carry a proper two-colouring: out-degrees are at most one
and arcs decrease the lexicographic order. -/
theorem exists_two_colouring (M : Finset Node)
    (hM : ∀ x ∈ M, ∀ y ∈ M, x ≤ y → x = y) :
    ∃ col : Node → Bool, ∀ a ∈ M, ∀ x ∈ M, Arc a x → col a ≠ col x := by
  classical
  induction M using Finset.induction_on_max_value key with
  | empty => exact ⟨fun _ => true, by simp⟩
  | insert m s hms hmax ih =>
    obtain ⟨col, hcol⟩ := ih fun x hx y hy =>
      hM x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    let new : Bool := if h : ∃ y ∈ s, Arc m y then !col h.choose else true
    refine ⟨Function.update col m new, fun a ha x hx hax => ?_⟩
    have hxm : x ≠ m := by
      rintro rfl
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hax.ne rfl
      · exact absurd (hmax a ha) (not_le.2 hax.key_lt)
    have hxs : x ∈ s := (Finset.mem_insert.1 hx).resolve_left hxm
    rw [Function.update_of_ne hxm]
    by_cases ham : a = m
    · subst ham
      rw [Function.update_self]
      have h : ∃ y ∈ s, Arc a y := ⟨x, hxs, hax⟩
      have : h.choose = x := by
        obtain ⟨hy, hay⟩ := h.choose_spec
        rcases hax.chain hay with hle | hle
        · exact (hM x hx _ (Finset.mem_insert_of_mem hy) hle).symm
        · exact hM _ (Finset.mem_insert_of_mem hy) x hx hle
      simp only [new, dite_eq_left h, this]
      cases col x <;> decide
    · rw [Function.update_of_ne ham]
      exact hcol a ((Finset.mem_insert.1 ha).resolve_left ham) x hxs hax

/-- Every nonempty finite set of `n` nodes contains an independent set of size at
least `(n + 1) / 3`. -/
theorem exists_indep (S : Finset Node) (hS : S.Nonempty) :
    ∃ T ⊆ S, G.IsIndepSet (T : Set Node) ∧ S.card + 1 ≤ 3 * T.card := by
  classical
  let M := S.filter fun x => ∀ y ∈ S, x ≤ y → x = y
  have hMS : M ⊆ S := Finset.filter_subset _ _
  have hM : ∀ x ∈ M, ∀ y ∈ S, x ≤ y → x = y := fun x hx => (Finset.mem_filter.1 hx).2
  have hcof : ∀ x ∈ S, ∃ m ∈ M, x ≤ m := by
    intro x hx
    obtain ⟨m, hxm, hm⟩ := S.exists_le_maximal hx
    exact ⟨m, Finset.mem_filter.2 ⟨hm.1, fun y hy h => le_antisymm h (hm.2 hy h)⟩, hxm⟩
  have hMne : M.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    obtain ⟨m, hm, -⟩ := hcof x hx
    exact ⟨m, hm⟩
  have indep : ∀ T : Finset Node, (∀ a ∈ T, ∀ x ∈ T, ¬ Arc a x) →
      G.IsIndepSet (T : Set Node) := by
    intro T h a ha x hx _ hadj
    rcases hadj.2 with h' | h'
    · exact h a ha x hx h'
    · exact h x hx a ha h'
  -- first independent set: the vertices sending no arc into `S`
  have h1 := card_sources_lt S M hMS hM hcof hMne
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun a => ∃ x ∈ S, Arc a x)
  -- second independent set: the larger colour class of the maximal elements
  obtain ⟨col, hcol⟩ := exists_two_colouring M fun x hx y hy => hM x hx y (hMS hy)
  have hclass : ∀ b : Bool, G.IsIndepSet (M.filter (col · = b) : Set Node) := by
    intro b
    refine indep _ fun a ha x hx h => ?_
    obtain ⟨haM, hab⟩ := Finset.mem_filter.1 ha
    obtain ⟨hxM, hxb⟩ := Finset.mem_filter.1 hx
    exact hcol a haM x hxM h (hab.trans hxb.symm)
  have hsplitM := Finset.card_filter_add_card_filter_not (s := M) (col · = true)
  have hfalse : M.filter (fun a => ¬ col a = true) = M.filter (col · = false) :=
    Finset.filter_congr fun a _ => by simp
  rw [hfalse] at hsplitM
  by_cases hbig : S.card + 1 ≤ 3 * (S.filter fun a => ¬ ∃ x ∈ S, Arc a x).card
  · refine ⟨_, Finset.filter_subset _ _, indep _ fun a ha x hx h => ?_, hbig⟩
    exact (Finset.mem_filter.1 ha).2 ⟨x, (Finset.mem_filter.1 hx).1, h⟩
  · have hcl : ∀ b, M.filter (col · = b) ⊆ S := fun b =>
      (Finset.filter_subset _ _).trans hMS
    rcases le_total (M.filter (col · = true)).card (M.filter (col · = false)).card
      with h | h
    · exact ⟨_, hcl false, hclass false, by omega⟩
    · exact ⟨_, hcl true, hclass true, by omega⟩

/-! ### The theorems -/

/-- There is a graph on continuum many vertices with chromatic number exactly `ℵ₁`
(there is a proper colouring with `ℵ₁` colours, and every proper colouring uses a set
of colours of cardinality at least `ℵ₁`) in which every nonempty finite set of `n`
vertices contains an independent set of size at least `(n + 1) / 3`. -/
theorem exists_continuum_graph :
    ∃ (V : Type) (G : SimpleGraph V), #V = 𝔠 ∧
      (∃ C : Type, #C = ℵ_ 1 ∧ Nonempty (G.Coloring C)) ∧
      (∀ C : Type, Nonempty (G.Coloring C) → ℵ_ 1 ≤ #C) ∧
      ∀ S : Finset V, S.Nonempty →
        ∃ T ⊆ S, G.IsIndepSet (T : Set V) ∧ S.card + 1 ≤ 3 * T.card := by
  refine ⟨Node, G, mk_Node, ⟨_, mk_colours, ⟨lenColoring⟩⟩, ?_, exists_indep⟩
  rintro C ⟨f⟩
  by_contra h
  have hC : #C ≤ ℵ₀ := lt_aleph_one_iff.1 (not_le.1 h)
  have : Countable C := mk_le_aleph0_iff.1 hC
  obtain ⟨e, he⟩ := exists_injective_nat C
  exact not_colorable_nat.false
    (SimpleGraph.Coloring.mk (fun v => e (f v)) fun hab h => f.valid hab (he h))

/-- **Under the continuum hypothesis** (an explicit hypothesis) there is a graph on
`ℵ₁` vertices with chromatic number exactly `ℵ₁` and a constant `c > 0` such that
every finite set of `n` vertices contains an independent set of size at least `c n`. -/
theorem problem2_of_continuum_hypothesis (CH : (𝔠 : Cardinal.{0}) = ℵ_ 1) :
    ∃ (V : Type) (G : SimpleGraph V), #V = ℵ_ 1 ∧
      (∃ C : Type, #C = ℵ_ 1 ∧ Nonempty (G.Coloring C)) ∧
      (∀ C : Type, Nonempty (G.Coloring C) → ℵ_ 1 ≤ #C) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ S : Finset V,
        ∃ T ⊆ S, G.IsIndepSet (T : Set V) ∧ c * S.card ≤ T.card := by
  obtain ⟨V, H, hV, hcol, hmin, hind⟩ := exists_continuum_graph
  refine ⟨V, H, hV.trans CH, hcol, hmin, 1 / 3, by norm_num, fun S => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨∅, Finset.Subset.refl _, by simp [SimpleGraph.IsIndepSet], by simp⟩
  · obtain ⟨T, hTS, hT, hcard⟩ := hind S hS
    refine ⟨T, hTS, hT, ?_⟩
    have : (S.card : ℝ) + 1 ≤ 3 * T.card := by exact_mod_cast hcard
    linarith

end ErdosHajnalSzemerediContinuumTree
