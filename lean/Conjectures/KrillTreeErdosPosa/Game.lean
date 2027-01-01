import Conjectures.KrillTreeErdosPosa.Forest
import Conjectures.KrillTreeErdosPosa.Shift
import Mathlib.SetTheory.Ordinal.Family

/-!
# Embeddings from shift-invariant sequences

Two players build a map from the branch at `a` to the branch at `b`. The first player names a vertex
whose parent already has an image, and the second player chooses its image, so that children go to
children and a fixed well-ordering of the vertices is respected among siblings. If the first player
cannot force a win, then there is a rooted embedding (`BLe.of_not_lost`). This is the combinatorial
content of Lemma 2.2 of the written proof.

Let the two branches be given by a shift-invariant sequence and its shift. Then the second player
can copy the moves of the first player in the next game, so the first player has no winning strategy
(`exists_family_bLe`). With indiscernible sequences this gives Lemma 2.3, a theorem of Shelah.
-/

universe u v

namespace KrillTreeErdosPosa

open Set Forest

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- The first player may name `v`: it has no image yet, and its parent has one. -/
def Mv (T : Forest V) (p : List (V × V)) (v : V) : Prop :=
  (∀ q ∈ p, q.1 ≠ v) ∧ T.lev v ≠ 0 ∧ ∃ q ∈ p, q.1 = T.par v

/-- The second player may answer `v` with `w`. -/
def Ok (T : Forest V) (p : List (V × V)) (v w : V) : Prop :=
  ∀ q ∈ p, (T.Child q.1 v → T.Child q.2 w) ∧
    (T.Child (T.par v) q.1 → (q.1 < v → q.2 < w) ∧ (v < q.1 → w < q.2))

/-- The first player wins from the position `p`, in a way that takes at most `o` moves. -/
inductive Lost (T : Forest V) : Ordinal.{u} → List (V × V) → Prop
  | mk (o : Ordinal.{u}) (p : List (V × V)) (v : V) (r : V → Ordinal.{u}) (hv : Mv T p v)
      (h1 : ∀ w, Ok T p v w → r w < o) (h2 : ∀ w, Ok T p v w → Lost T (r w) ((v, w) :: p)) :
      Lost T o p

omit [WellFoundedLT V] in
theorem lost_of_forall (T : Forest V) (p : List (V × V)) (v : V) (hv : Mv T p v)
    (h : ∀ w, Ok T p v w → ∃ o, Lost T o ((v, w) :: p)) : ∃ o, Lost T o p := by
  classical
  let r : V → Ordinal.{u} := fun w => if hw : Ok T p v w then (h w hw).choose else 0
  refine ⟨⨆ w, Order.succ (r w), Lost.mk _ p v r hv (fun w _ => ?_) fun w hw => ?_⟩
  · exact (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun w => Order.succ (r w)) w)
  · simp only [r, hw, ↓reduceDIte]
    exact (h w hw).choose_spec

/-- The positions that arise from the start `a ↦ b`. -/
inductive Reach (T : Forest V) (a b : V) : List (V × V) → Prop
  | start : Reach T a b [(a, b)]
  | step (p : List (V × V)) (v w : V) : Reach T a b p → Mv T p v → Ok T p v w →
      Reach T a b ((v, w) :: p)

namespace Reach

variable {T : Forest V} {a b : V} {p : List (V × V)}

omit [WellFoundedLT V] in
theorem siblings (h : Reach T a b p) {u v v' w w' : V} (h1 : (v, w) ∈ p) (h2 : (v', w') ∈ p)
    (hv : T.Child u v) (hv' : T.Child u v') (ha : ¬ T.Child u a) (hlt : v < v') : w < w' := by
  induction h with
  | start =>
    simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2
    exact absurd (h1.1 ▸ hv) ha
  | step p x y _ hm ho ih =>
    rcases List.mem_cons.1 h1 with k1 | k1 <;> rcases List.mem_cons.1 h2 with k2 | k2
    · rw [(Prod.mk.inj k1).1, (Prod.mk.inj k2).1] at hlt
      exact absurd hlt (lt_irrefl _)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj k1
      rw [← hv.2] at hv'
      exact ((ho _ k2).2 hv').2 hlt
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj k2
      rw [← hv'.2] at hv
      exact ((ho _ k1).2 hv).1 hlt
    · exact ih k1 k2

omit [WellFoundedLT V] in
theorem parent (h : Reach T a b p) {u v w z : V} (h1 : (v, w) ∈ p) (h2 : (u, z) ∈ p)
    (hv : T.Child u v) (ha : v ≠ a) : T.Child z w := by
  induction h with
  | start =>
    simp only [List.mem_singleton, Prod.mk.injEq] at h1
    exact absurd h1.1 ha
  | step p x y hr hm ho ih =>
    rcases List.mem_cons.1 h1 with k1 | k1 <;> rcases List.mem_cons.1 h2 with k2 | k2
    · rw [(Prod.mk.inj k1).1, (Prod.mk.inj k2).1] at hv
      exact absurd rfl hv.ne
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj k1
      exact (ho _ k2).1 hv
    · -- the child was named before its parent
      exfalso
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj k2
      have : ∀ q, Reach T a b q → ∀ v w, (v, w) ∈ q → v ≠ a → ∃ r ∈ q, r.1 = T.par v := by
        intro q hq
        induction hq with
        | start =>
          intro v w h hne
          simp only [List.mem_singleton, Prod.mk.injEq] at h
          exact absurd h.1 hne
        | step q x y _ hm _ ih =>
          intro v w h hne
          rcases List.mem_cons.1 h with h | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            obtain ⟨r, hr, hr'⟩ := hm.2.2
            exact ⟨r, List.mem_cons_of_mem _ hr, hr'⟩
          · obtain ⟨r, hr, hr'⟩ := ih v w h hne
            exact ⟨r, List.mem_cons_of_mem _ hr, hr'⟩
      obtain ⟨r, hr', hr''⟩ := this p hr v w k1 ha
      exact hm.1 r hr' (hr''.trans hv.2)
    · exact ih k1 k2

end Reach

/-- If the first player cannot force a win, there is a rooted embedding. -/
theorem BLe.of_not_lost (T : Forest V) (a b : V) (h : ∀ o, ¬ Lost T o [(a, b)]) :
    BLe T a T b := by
  classical
  let Good : List (V × V) → Prop := fun p => Reach T a b p ∧ ∀ o, ¬ Lost T o p
  have hext : ∀ p, Good p → ∀ v, T.lev v ≠ 0 → (∃ q ∈ p, q.1 = T.par v) →
      ∃ q, Good q ∧ p ⊆ q ∧ ∃ w, (v, w) ∈ q := by
    intro p hp v hv hpv
    by_cases hd : ∃ q ∈ p, q.1 = v
    · obtain ⟨⟨_, w⟩, hq, rfl⟩ := hd
      exact ⟨p, hp, List.Subset.refl _, w, hq⟩
    have hm : Mv T p v := ⟨fun q hq h => hd ⟨q, hq, h⟩, hv, hpv⟩
    by_contra hcon
    obtain ⟨o, ho⟩ := lost_of_forall T p v hm fun w hw => by
      by_contra hl
      push Not at hl
      exact hcon ⟨(v, w) :: p, ⟨Reach.step p v w hp.1 hm hw, hl⟩,
        List.subset_cons_of_subset _ (List.Subset.refl _), w, List.mem_cons_self⟩
    exact hp.2 o ho
  let R : V → V → Prop := fun v w => ∃ p, Good p ∧ (v, w) ∈ p
  -- the least possible image of `c`, for the image `w` of its parent
  have hex : ∃ g : V → V → V, ∀ w c, ∀ d,
      T.Child w d → R c d → (∀ c', c' < c → T.Child (T.par c) c' → g w c' < d) →
      (T.Child w (g w c) ∧ R c (g w c) ∧ (∀ c', c' < c → T.Child (T.par c) c' → g w c' < g w c)) ∧
        g w c ≤ d := by
    let St : V → ∀ c, (∀ c', c' < c → V) → Set V := fun w c ih =>
      {d | T.Child w d ∧ R c d ∧ ∀ c', ∀ h : c' < c, T.Child (T.par c) c' → ih c' h < d}
    let g : V → V → V := fun w => (wellFounded_lt (α := V)).fix fun c ih =>
      if h : (St w c ih).Nonempty then (wellFounded_lt (α := V)).min _ h else c
    have hg : ∀ w c, g w c = if h : (St w c fun c' _ => g w c').Nonempty then
        (wellFounded_lt (α := V)).min _ h else c := fun w c => WellFounded.fix_eq _ _ _
    refine ⟨g, fun w c d h1 h2 h3 => ?_⟩
    have hne : (St w c fun c' _ => g w c').Nonempty := ⟨d, h1, h2, h3⟩
    have hm := (wellFounded_lt (α := V)).min_mem _ hne
    have hl := (wellFounded_lt (α := V)).not_lt_min _ (show d ∈ St w c fun c' _ => g w c' from
      ⟨h1, h2, h3⟩)
    have he := hg w c
    simp only [hne, ↓reduceDIte] at he
    rw [← he] at hm hl
    exact ⟨hm, not_lt.1 hl⟩
  obtain ⟨g, hg⟩ := hex
  have hnc : ∀ v, T.Desc a v → ¬ T.Child v a := fun v hv hc => by
    have := hv.lev_le
    have := hc.lev
    omega
  have hg' : ∀ v w, T.Desc a v → R v w → ∀ c, T.Child v c →
      T.Child w (g w c) ∧ R c (g w c) ∧ (∀ c', c' < c → T.Child v c' → g w c' < g w c) := by
    intro v w hav hvw
    have key : ∀ c, T.Child v c → ∀ p, Good p → (v, w) ∈ p → ∀ d, (c, d) ∈ p →
        (T.Child w (g w c) ∧ R c (g w c) ∧ (∀ c', c' < c → T.Child v c' → g w c' < g w c)) ∧
          g w c ≤ d := by
      intro c
      induction c using WellFoundedLT.induction with
      | _ c ih =>
      intro hc p hp hvp d hd
      have hca : c ≠ a := fun e => hnc v hav (e ▸ hc)
      have := hg w c d (hp.1.parent hd hvp hc hca) ⟨p, hp, hd⟩ fun c' hc' hcc' => by
        rw [hc.2] at hcc'
        obtain ⟨q, hq, hpq, d', hd'⟩ := hext p hp c' hcc'.1 ⟨_, hvp, hcc'.2.symm⟩
        exact (ih c' hc' hcc' q hq (hpq hvp) d' hd').2.trans_lt
          (hq.1.siblings hd' (hpq hd) hcc' hc (hnc v hav) hc')
      rwa [hc.2] at this
    intro c hc
    obtain ⟨p, hp, hvp⟩ := hvw
    obtain ⟨q, hq, hpq, d, hd⟩ := hext p hp c hc.1 ⟨_, hvp, hc.2.symm⟩
    exact (key c hc q hq (hpq hvp) d hd).1
  -- the embedding, by recursion on the level
  have hf : ∃ f : V → V, f a = b ∧ ∀ v, T.lev a < T.lev v → f v = g (f (T.par v)) v := by
    let F : ℕ → V → V := fun n => n.rec (fun _ => b) fun _ f v => g (f (T.par v)) v
    refine ⟨fun v => F (T.lev v - T.lev a) v, by simp [F], fun v hv => ?_⟩
    have h1 := T.lev_par v (by omega)
    have h2 : T.lev v - T.lev a = (T.lev (T.par v) - T.lev a) + 1 := by omega
    change F (T.lev v - T.lev a) v = g (F (T.lev (T.par v) - T.lev a) (T.par v)) v
    rw [h2]
  obtain ⟨f, hfa, hf⟩ := hf
  have hlt : ∀ x, T.Desc a x → x ≠ a → T.lev a < T.lev x := fun x hx hne => by
    have h1 := (hx.child hne).lev
    have h2 := (hx.of_ne hne).2.lev_le
    omega
  have hR : ∀ x, T.Desc a x → R x (f x) := by
    refine Desc.rec_child ?_ fun x hx hne ih => ?_
    · rw [hfa]
      exact ⟨_, ⟨Reach.start, h⟩, List.mem_singleton.2 rfl⟩
    · rw [hf x (hlt x hx hne)]
      exact (hg' _ _ (hx.of_ne hne).2 ih x (hx.child hne)).2.1
  refine ⟨f, IsBranchMap.of_siblings hfa (fun x hx hne => ?_) fun x y hx hne hy hne' hp hxy => ?_⟩
  · rw [hf x (hlt x hx hne)]
    exact (hg' _ _ (hx.of_ne hne).2 (hR _ (hx.of_ne hne).2) x (hx.child hne)).1
  · rw [hf x (hlt x hx hne), hf y (hlt y hy hne'), ← hp] at hxy
    have hk := hg' _ _ (hx.of_ne hne).2 (hR _ (hx.of_ne hne).2)
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd hxy ((hk y (hp ▸ hy.child hne')).2.2 x h1 (hx.child hne)).ne
    · exact h1
    · exact absurd hxy ((hk x (hx.child hne)).2.2 y h1 (hp ▸ hy.child hne')).ne'

section Copying

variable {α : Type v}

/-- The position after `k` moves of the first player, where the second player copies the moves of
the first player in the next game. -/
def pos (σ : List (V × V) → V) (r : (ℕ → α) → V) : ℕ → (ℕ → α) → List (V × V)
  | 0, x => [(r x, r (sh x 1))]
  | k + 1, x => (σ (pos σ r k x), σ (pos σ r k (sh x 1))) :: pos σ r k x

/-- The vertex named in the move with number `k`. -/
def mov (σ : List (V × V) → V) (r : (ℕ → α) → V) : ℕ → (ℕ → α) → V
  | 0, x => r x
  | k + 1, x => σ (pos σ r k x)

omit [LinearOrder V] [WellFoundedLT V] in
theorem finDep_pos (σ : List (V × V) → V) {r : (ℕ → α) → V} (hr : FinDep r) (k : ℕ) :
    FinDep (pos σ r k) := by
  induction k with
  | zero => exact hr.map₂ (hr.sh 1) fun a b => [(a, b)]
  | succ k ih =>
    exact (ih.map₂ (ih.sh 1) fun p q => (σ p, σ q)).map₂ ih fun a p => a :: p

omit [LinearOrder V] [WellFoundedLT V] in
theorem finDep_mov (σ : List (V × V) → V) {r : (ℕ → α) → V} (hr : FinDep r) :
    ∀ k, FinDep (mov σ r k)
  | 0 => hr
  | k + 1 => (finDep_pos σ hr k).comp σ

omit [LinearOrder V] [WellFoundedLT V] in
theorem mem_pos (σ : List (V × V) → V) (r : (ℕ → α) → V) (x : ℕ → α) :
    ∀ k, ∀ q ∈ pos σ r k x, ∃ i, q = (mov σ r i x, mov σ r i (sh x 1))
  | 0, q, hq => ⟨0, List.mem_singleton.1 hq⟩
  | k + 1, q, hq => by
    rcases List.mem_cons.1 hq with h | h
    · exact ⟨k + 1, h⟩
    · exact mem_pos σ r x k q h

/-- For a vertex `r x` that depends on finitely many terms of `x` there are countably many
properties such that the branch at `r x` embeds in the branch at the vertex for the shifted sequence
whenever `x` has them in a shift-invariant way. -/
theorem exists_family_bLe (T : Forest V) (r : (ℕ → α) → V) (hr : FinDep r) :
    ∃ P : (ℕ × ℕ × Bool) → (ℕ → α) → Prop, (∀ i, FinDep (P i)) ∧
      ∀ x, Inv P x → BLe T (r x) T (r (sh x 1)) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨fun _ _ => True, fun _ => finDep_const _, fun x => (hV.false (r x)).elim⟩
  have hσ : ∀ p : List (V × V), ∃ v, ∀ o, Lost T o p → (∀ o' < o, ¬ Lost T o' p) →
      Mv T p v ∧ ∀ w, Ok T p v w → ∃ o' < o, Lost T o' ((v, w) :: p) := by
    intro p
    by_cases h : ∃ o, Lost T o p
    · have hne : {o | Lost T o p}.Nonempty := h
      have hm : Lost T (sInf {o | Lost T o p}) p := csInf_mem hne
      have hmin : ∀ o, Lost T o p → sInf {o | Lost T o p} ≤ o := fun o ho => csInf_le' ho
      generalize sInf {o | Lost T o p} = o₀ at hm hmin
      cases hm with
      | mk _ _ v f hv h1 h2 =>
        exact ⟨v, fun o ho _ => ⟨hv, fun w hw => ⟨f w, (h1 w hw).trans_le (hmin o ho), h2 w hw⟩⟩⟩
    · exact ⟨v₀, fun o ho => absurd ⟨o, ho⟩ h⟩
  choose σ hσ using hσ
  refine ⟨fun i x => if i.2.2 then T.Child (mov σ r i.1 x) (mov σ r i.2.1 x) else
    mov σ r i.1 x < mov σ r i.2.1 x, fun i => ?_, fun x hx => ?_⟩
  · exact (finDep_mov σ hr i.1).map₂ (finDep_mov σ hr i.2.1)
      fun a b => if i.2.2 then T.Child a b else a < b
  have hc : ∀ i j, T.Child (mov σ r i x) (mov σ r j x) →
      T.Child (mov σ r i (sh x 1)) (mov σ r j (sh x 1)) := fun i j => by
    simpa using (hx (i, j, true) 1).2
  have hl : ∀ i j, mov σ r i x < mov σ r j x → mov σ r i (sh x 1) < mov σ r j (sh x 1) :=
    fun i j => by simpa using (hx (i, j, false) 1).2
  have hok : ∀ k, Ok T (pos σ r k x) (mov σ r (k + 1) x) (mov σ r (k + 1) (sh x 1)) := by
    intro k q hq
    obtain ⟨i, rfl⟩ := mem_pos σ r x k q hq
    exact ⟨hc _ _, fun _ => ⟨hl _ _, hl _ _⟩⟩
  have hno : ∀ o, ∀ k, ¬ Lost T o (pos σ r k x) := by
    intro o
    induction o using WellFoundedLT.induction with
    | _ o ih =>
      intro k hk
      obtain ⟨o', ho', h⟩ := (hσ _ o hk fun o' ho' => ih o' ho' k).2 _ (hok k)
      exact ih o' ho' (k + 1) h
  exact BLe.of_not_lost T _ _ fun o => hno o 0

end Copying

/-- **Lemma 2.3** (Shelah). Under the partition relation every family of branches has an infinite
subsequence in which each branch embeds in all later ones. -/
theorem exists_increasing_branches {V : Type u} {α : Type v} [LinearOrder α] [WellFoundedLT α]
    (hα : ErdosProp α) (T : Forest V) (r : α → V) :
    ∃ x : ℕ → α, StrictMono x ∧ ∀ m n, m < n → BLe T (r (x m)) T (r (x n)) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT V
  have hr : FinDep fun x : ℕ → α => r (x 0) := (finDep_eval 0).comp r
  obtain ⟨P, hP, h⟩ := exists_family_bLe T _ hr
  let Q : Option (ℕ × ℕ × Bool) → (ℕ → α) → Prop
    | none => fun x => BLe T (r (x 0)) T (r (x 1))
    | some i => P i
  have hQ : ∀ i, FinDep (Q i)
    | none => hr.map₂ (hr.sh 1) fun a b => BLe T a T b
    | some i => hP i
  obtain ⟨x, hx, hx'⟩ := exists_indiscernible hα Q hQ
  have h01 : BLe T (r (x 0)) T (r (x 1)) :=
    h x fun i n => hx' (some i) (fun k => n + k) fun a b hab => Nat.add_lt_add_left hab n
  refine ⟨x, hx, fun m n hmn => ?_⟩
  have := (hx' none (fun k => if k = 0 then m else n + k - 1) ?_).2 h01
  · simpa [Q] using this
  · intro a b hab
    dsimp only
    split_ifs <;> omega

end KrillTreeErdosPosa
