import GPPivotSplitDefs

/-! # Restoring a selected prefix of pivots

At each step the neighbours and non-neighbours of the pivot are anticomplete
on the vertices still present. An extra sink, when present, need not satisfy
this separation. Restore a pivot adjacent to it as a source and any other
pivot as a sink. Tracking a relation of permitted arcs allows the same
induction to handle an extra source by reversal.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U E A : Arcs V} {N T R W : Finset V}
  {p L : V → ℕ} {m : ℕ} {z w : V}

private theorem trans_rev (tr : TransitiveOn E R) : TransitiveOn (Bip.rev E) R :=
  fun x hx y hy z hz xy yz => tr z hz y hy x hx yz xy

variable [DecidableEq V]

/-- Insert a sink while respecting a prescribed relation of permitted arcs. -/
private theorem allowed_sink (sym : ∀ x y, U x y ↔ U y x)
    (o : Orients U E) (tr : TransitiveOn E R)
    (ok : ∀ x ∈ R, ∀ y ∈ R, E x y → A x y)
    (pred : ∀ x ∈ R, ∀ y ∈ R, E x y → U z y → U z x)
    (new : ∀ x ∈ R, U z x → A x z) :
    ∃ F, Orients U F ∧ TransitiveOn F (insert z R) ∧ Outside E F z ∧
      (∀ x, ¬ F z x) ∧ ∀ x ∈ insert z R, ∀ y ∈ insert z R, F x y → A x y := by
  have loopless (x : V) : ¬ U x x := by
    intro edge
    obtain ex | ex := (o x x).2.2 edge <;> exact (o x x).2.1 ex ex
  obtain ⟨F, of', tf, same, sink⟩ := insert_sink sym loopless o tr z
    (fun x hx _ y hy xy yz => (sym z x).mp (pred x hx y hy xy ((sym y z).mp yz)))
  refine ⟨F, of', tf, same, sink, ?_⟩
  intro x hx y hy xy
  have xz : x ≠ z := fun e => sink y (e ▸ xy)
  have xr := (mem_insert.mp hx).resolve_left xz
  by_cases yz : y = z
  · subst y
    exact new x xr ((sym x z).mp ((of' x z).1 xy))
  exact ok x xr y ((mem_insert.mp hy).resolve_left yz) ((same x y xz yz).mpr xy)

/-- The extra set W is empty or consists of a single sink. -/
private theorem restore_step (sym : ∀ x y, U x y ↔ U y x)
    (small : W.card ≤ 1) (out : ∀ a ∈ W, a ≠ z)
    (apart : ∀ x ∈ R, ∀ y ∈ R, U x y → (U z x ↔ U z y))
    (o : Orients U E) (tr : TransitiveOn E (W ∪ R))
    (sink : ∀ a ∈ W, ∀ x, ¬ E a x)
    (ok : ∀ x ∈ W ∪ R, ∀ y ∈ W ∪ R, E x y → A x y)
    (into : ∀ x ∈ R, U z x → A x z)
    (away : ∀ a ∈ W, U z a → ∀ x ∈ W ∪ R, U z x → A z x) :
    ∃ F, Orients U F ∧ TransitiveOn F (W ∪ insert z R) ∧
      (∀ a ∈ W, ∀ x, ¬ F a x) ∧
      ∀ x ∈ W ∪ insert z R, ∀ y ∈ W ∪ insert z R, F x y → A x y := by
  rw [union_insert]
  have old {x y : V} (hx : x ∈ W ∪ R) (xy : E x y) : x ∈ R :=
    (mem_union.mp hx).resolve_left fun xw => sink x xw y xy
  by_cases touch : ∃ a ∈ W, U z a
  · obtain ⟨a, ha, za⟩ := touch
    have pred : ∀ x ∈ W ∪ R, ∀ y ∈ W ∪ R, Bip.rev E x y → U z y → U z x := by
      intro x hx y hy yx zy
      rcases mem_union.mp hx with xw | xr
      · exact card_le_one_iff.mp small ha xw ▸ za
      exact (apart y (old hy yx) x xr ((o y x).1 yx)).mp zy
    obtain ⟨F, of', tf, same, end', good⟩ :=
      allowed_sink (A := Bip.rev A) sym (Bip.orients_rev sym o) (trans_rev tr)
        (fun x hx y hy yx => ok y hy x hx yx) pred (away a ha za)
    refine ⟨Bip.rev F, Bip.orients_rev sym of', trans_rev tf, ?_,
      fun x hx y hy xy => good y hy x hx xy⟩
    intro b hb x bx
    by_cases xz : x = z
    · subst x
      exact end' b bx
    exact sink b hb x ((same x b xz (out b hb)).mpr bx)
  have clear : ∀ x ∈ W ∪ R, U z x → x ∈ R :=
    fun x hx zx => (mem_union.mp hx).resolve_left fun xw => touch ⟨x, xw, zx⟩
  obtain ⟨F, of', tf, same, _, good⟩ := allowed_sink sym o tr ok
    (fun x hx y hy xy zy => (apart x (old hx xy) y (clear y hy zy) ((o x y).1 xy)).mpr zy)
    (fun x hx zx => into x (clear x hx zx) zx)
  refine ⟨F, of', tf, ?_, good⟩
  intro b hb x bx
  by_cases xz : x = z
  · subst x
    exact touch ⟨b, hb, (sym b z).mp ((of' b z).1 bx)⟩
  exact sink b hb x ((same b x (out b hb) xz).mpr bx)

/-- A rank can be unused. Otherwise it restores exactly one vertex. -/
private theorem next_rank (inj : Set.InjOn p ↑N)
    (sel : ∀ x, Past N p (m + 1) x → x ∈ T) :
    remaining N p m T = remaining N p (m + 1) T ∨
      ∃ z, Past N p (m + 1) z ∧ remaining N p m T = insert z (remaining N p (m + 1) T) := by
  have split {x : V} : x ∈ remaining N p m T ↔
      x ∈ N ∧ p x = m ∨ x ∈ remaining N p (m + 1) T := by
    simp only [mem_remaining, Past]
    constructor
    · rintro ⟨hx, no⟩
      by_cases h : x ∈ N ∧ p x < m + 1
      · exact .inl ⟨h.1, Nat.le_antisymm (Nat.le_of_lt_succ h.2)
          (Nat.le_of_not_gt fun lt => no ⟨h.1, lt⟩)⟩
      exact .inr ⟨hx, h⟩
    rintro (⟨hn, eq⟩ | ⟨hx, no⟩)
    · exact ⟨sel x ⟨hn, by omega⟩, fun h => eq.not_lt h.2⟩
    exact ⟨hx, fun h => no ⟨h.1, Nat.lt_succ_of_lt h.2⟩⟩
  by_cases hit : ∃ z ∈ N, p z = m
  · obtain ⟨z, hz, pz⟩ := hit
    refine .inr ⟨z, ⟨hz, by omega⟩, ?_⟩
    ext x
    rw [split, mem_insert]
    exact or_congr (⟨fun h => inj h.1 hz (h.2.trans pz.symm),
      fun eq => eq.symm ▸ (show z ∈ N ∧ p z = m from ⟨hz, pz⟩)⟩) Iff.rfl
  left
  ext x
  rw [split]
  exact or_iff_right (fun h => hit ⟨x, h⟩)

private theorem restore_prefix (sym : ∀ a b, U a b ↔ U b a) (inj : Set.InjOn p ↑N)
    (sel : ∀ z, Past N p m z → z ∈ T)
    (sep : ∀ j ≤ m, ∀ x ∈ remaining N p j T, ∀ y ∈ remaining N p j T,
      U x y → Agree U N p j x y)
    (small : W.card ≤ 1) (out : ∀ a ∈ W, a ∉ T)
    (o : Orients U E) (tr : TransitiveOn E (W ∪ remaining N p m T))
    (sink : ∀ a ∈ W, ∀ x, ¬ E a x)
    (ok : ∀ x ∈ W ∪ remaining N p m T, ∀ y ∈ W ∪ remaining N p m T, E x y → A x y)
    (into : ∀ z, Past N p m z → ∀ x ∈ T, U z x → A x z)
    (away : ∀ z, Past N p m z → ∀ a ∈ W, U z a → ∀ x ∈ W ∪ T, U z x → A z x) :
    ∃ F, Orients U F ∧ TransitiveOn F (W ∪ T) ∧
      ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, F x y → A x y := by
  induction m generalizing E with
  | zero =>
    have base : remaining N p 0 T = T := by ext x; simp [Past]
    rw [base] at tr ok
    exact ⟨E, o, tr, ok⟩
  | succ j ih =>
    have step : ∃ F, Orients U F ∧ TransitiveOn F (W ∪ remaining N p j T) ∧
        (∀ a ∈ W, ∀ x, ¬ F a x) ∧
        ∀ x ∈ W ∪ remaining N p j T, ∀ y ∈ W ∪ remaining N p j T, F x y → A x y := by
      rcases next_rank inj sel with same | ⟨z, hz, eq⟩
      · rw [same]
        exact ⟨E, o, tr, sink, ok⟩
      rw [eq]
      have sub : remaining N p (j+1) T ⊆ T := fun _ hx => (mem_remaining.mp hx).1
      exact restore_step sym small (fun a ha az => out a ha (az.symm ▸ sel z hz))
        (fun x hx y hy xy => sep _ le_rfl x hx y hy xy z hz) o tr sink ok
        (fun x hx => into z hz x (sub hx))
        (fun a ha za x hx => away z hz a ha za x (union_subset_union_right sub hx))
    obtain ⟨F, of', tf, sn, good⟩ := step
    have prev (z : V) (h : Past N p j z) : Past N p (j+1) z :=
      ⟨h.1, Nat.lt_succ_of_lt h.2⟩
    exact ih (fun z hz => sel z (prev z hz)) (fun k hk => sep k (Nat.le_succ_of_le hk))
      of' tf sn good (fun z hz => into z (prev z hz)) (fun z hz => away z (prev z hz))

/-- Restore every pivot as a sink when its label is minimal on its neighbourhood. -/
theorem restore_plain (sym : ∀ a b, U a b ↔ U b a) (inj : Set.InjOn p ↑N)
    (sel : ∀ z, Past N p m z → z ∈ T)
    (sep : ∀ j ≤ m, ∀ x ∈ remaining N p j T, ∀ y ∈ remaining N p j T,
      U x y → Agree U N p j x y)
    (o : Orients U E) (tr : TransitiveOn E (remaining N p m T))
    (mono : ∀ x ∈ remaining N p m T, ∀ y ∈ remaining N p m T, E x y → L y ≤ L x)
    (le : ∀ z, Past N p m z → ∀ y ∈ T, U z y → L z ≤ L y) :
    ∃ F, Orients U F ∧ TransitiveOn F T ∧ ∀ x ∈ T, ∀ y ∈ T, F x y → L y ≤ L x := by
  have step := restore_prefix (A := fun x y => L y ≤ L x) (W := ∅)
    sym inj sel sep (by simp) (by simp) o
  simp only [empty_union, notMem_empty, false_implies, implies_true, true_implies] at step
  exact step tr mono le

private theorem restore_one (sym : ∀ a b, U a b ↔ U b a) (inj : Set.InjOn p ↑N)
    (sel : ∀ z, Past N p m z → z ∈ T)
    (sep : ∀ j ≤ m, ∀ x ∈ remaining N p j T, ∀ y ∈ remaining N p j T,
      U x y → Agree U N p j x y)
    (out : w ∉ T) (o : Orients U E) (tr : TransitiveOn E (insert w (remaining N p m T)))
    (sink : ∀ x, ¬ E w x)
    (ok : ∀ x ∈ insert w (remaining N p m T), ∀ y ∈ insert w (remaining N p m T),
      E x y → A x y)
    (into : ∀ z, Past N p m z → ∀ x ∈ T, U z x → A x z)
    (away : ∀ z, Past N p m z → U z w → ∀ x ∈ insert w T, U z x → A z x) :
    ∃ F, Orients U F ∧ TransitiveOn F (insert w T) ∧
      ∀ x ∈ insert w T, ∀ y ∈ insert w T, F x y → A x y := by
  have step := restore_prefix (A := A) (W := {w}) sym inj sel sep (by simp) (by simpa) o
  simp only [singleton_union, mem_singleton, forall_eq] at step
  exact step tr sink ok into away

/-- An extra sink can see more than one part. Its neighbours among
the restored pivots are sources at the step when they are inserted. -/
theorem restore_sink (sym : ∀ a b, U a b ↔ U b a) (inj : Set.InjOn p ↑N)
    (sel : ∀ z, Past N p m z → z ∈ T)
    (sep : ∀ j ≤ m, ∀ x ∈ remaining N p j T, ∀ y ∈ remaining N p j T,
      U x y → Agree U N p j x y)
    (out : w ∉ T) (o : Orients U E) (tr : TransitiveOn E (insert w (remaining N p m T)))
    (sink : ∀ x, ¬ E w x)
    (mono : ∀ x ∈ insert w (remaining N p m T), ∀ y ∈ insert w (remaining N p m T),
      E x y → L y ≤ L x)
    (eq : ∀ z, Past N p m z → ∀ y ∈ insert w T, U z y → L z = L y) :
    ∃ F, Orients U F ∧ TransitiveOn F (insert w T) ∧
      ∀ x ∈ insert w T, ∀ y ∈ insert w T, F x y → L y ≤ L x :=
  restore_one (A := fun x y => L y ≤ L x) sym inj sel sep out o tr sink mono
    (fun z hz x hx zx => (eq z hz x (mem_insert_of_mem hx) zx).le)
    (fun z hz _ x hx zx => (eq z hz x hx zx).symm.le)

/-- Reverse the construction for an extra source. Its label need only
dominate those of its neighbours among the restored pivots. -/
theorem restore_source (sym : ∀ a b, U a b ↔ U b a) (inj : Set.InjOn p ↑N)
    (sel : ∀ z, Past N p m z → z ∈ T)
    (sep : ∀ j ≤ m, ∀ x ∈ remaining N p j T, ∀ y ∈ remaining N p j T,
      U x y → Agree U N p j x y)
    (out : w ∉ T) (o : Orients U E) (tr : TransitiveOn E (insert w (remaining N p m T)))
    (source : ∀ x, ¬ E x w)
    (mono : ∀ x ∈ insert w (remaining N p m T), ∀ y ∈ insert w (remaining N p m T),
      E x y → L y ≤ L x)
    (eq : ∀ z, Past N p m z → ∀ y ∈ T, U z y → L z = L y)
    (le : ∀ z, Past N p m z → U z w → L z ≤ L w) :
    ∃ F, Orients U F ∧ TransitiveOn F (insert w T) ∧
      ∀ x ∈ insert w T, ∀ y ∈ insert w T, F x y → L y ≤ L x := by
  have away (z : V) (hz : Past N p m z) (zw : U z w) (x : V)
      (hx : x ∈ insert w T) (zx : U z x) : L z ≤ L x := by
    rcases mem_insert.mp hx with rfl | hx
    · exact le z hz zw
    exact (eq z hz x hx zx).le
  obtain ⟨F, of', tf, good⟩ := restore_one (A := fun x y => L x ≤ L y)
    sym inj sel sep out (Bip.orients_rev sym o) (trans_rev tr) source
    (fun x hx y hy => mono y hy x hx) (fun z hz x hx zx => (eq z hz x hx zx).symm.le) away
  exact ⟨Bip.rev F, Bip.orients_rev sym of', trans_rev tf, fun x hx y hy => good y hy x hx⟩

end GPInterval.Rank.Pair.Top
