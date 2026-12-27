import GPTopBasic

/-!
# Geodesic obstruction and selected orders at a missing score

A sink move away from a directed geodesic keeps the geodesic, even
when the edges of its cut point both ways. On the smaller exterior
the prescribed source instead gives a uniform cut, so the earlier
order lemma applies while retaining the whole exterior orientation.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D E : Arcs V} {J B S : Finset V}
  {e : V} {r : V → ℕ} {t : ℕ}

/-- A walk ending away from the new sink already existed before the move. -/
private theorem sink_old {x y z : V} {n : ℕ} (same : Outside D E z)
    (sink : ∀ a, ¬ E z a) (yz : y ≠ z) (p : Walk E n x y) : Walk D n x y := by
  induction n generalizing y with
  | zero => exact p
  | succ n ih =>
    obtain ⟨w, first, last⟩ := Two.last_arc p
    have wz : w ≠ z := fun eq => sink y (eq ▸ last)
    exact Two.append (ih wz first)
      (show Walk D 1 w y from ⟨y, (same w y wz yz).mpr last, rfl⟩)

private theorem follow (ord : PathOrder U B r)
    (step : ∀ x ∈ B, ∀ y ∈ B, r x + 1 = r y → D x y) {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) (le : r x ≤ r y) : Walk D (r y - r x) x y := by
  induction eq : r y - r x generalizing x with
  | zero => exact ord.inj x hx y hy (by omega)
  | succ n ih =>
    have := ord.lt y hy
    obtain ⟨w, hw, rw⟩ := ord.onto (r x + 1) (by omega)
    exact ⟨w, step x hx w hw rw.symm, ih hw (by omega) (by omega)⟩

variable [Fintype V] [DecidableEq V]

private theorem selected_sink (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D)
    (g : General D S) (big : t < S.card) {x : V} (hx : x ∈ S) :
    ∃ E, Orients U E ∧ t ≤ score E ∧ Outside D E x ∧ ∀ y, ¬ E x y := by
  obtain ⟨F, of', out, src, left⟩ := Track.make_source U (Bip.rev D) sym
    (Bip.orients_rev sym o) x S (Bip.general_rev g) hx
  refine ⟨Bip.rev F, Bip.orients_rev sym of', ?_, fun a b ha hb => out b a hb ha, src⟩
  have := score_bound (Bip.rev F) _ (Bip.general_rev left)
  have := card_erase_add_one hx
  omega

omit [Fintype V] in
private theorem two_on_path (g : General D S) (ord : PathOrder U B r)
    (along : ∀ a ∈ B, ∀ b ∈ B, r a + 1 = r b → D a b)
    (geo : ∀ x ∈ B, ∀ y ∈ B, ∀ k, Walk D k x y → r y ≤ r x + k) :
    (S ∩ B).card ≤ 2 := by
  have gen : General D (S ∩ B) := fun u hu v hv w hw =>
    g u (inter_subset_left hu) v (inter_subset_left hv) w (inter_subset_left hw)
  refine rank_count D (S ∩ B) r 1 gen ?_ ?_
  · intro u hu v hv w hw uv vw
    have ub := inter_subset_right hu
    have vb := inter_subset_right hv
    have wb := inter_subset_right hw
    refine ⟨_, _, follow ord along ub vb uv.le, follow ord along vb wb vw.le, ?_⟩
    intro k lt walk
    have := geo u ub w wb k walk
    omega
  intro i
  apply card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨hx, xi⟩ := mem_filter.mp hx
  obtain ⟨hy, yi⟩ := mem_filter.mp hy
  exact ord.inj _ (inter_subset_right hx) _ (inter_subset_right hy) (xi.trans yi.symm)

/-- The selected vertices of J can be ordered while keeping the spanning
path on B geodesic. An excluding order then costs one too many vertices. -/
theorem impossible (ctx : Exterior U t J B) (ord : PathOrder U B r) (o : Orients U D)
    (hi : t ≤ score D) (along : ∀ a ∈ B, ∀ b ∈ B, r a + 1 = r b → D a b)
    (geo : ∀ x ∈ B, ∀ y ∈ B, ∀ k, Walk D k x y → r y ≤ r x + k) : False := by
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := ctx.p3
  obtain ⟨k, inj, bound⟩ :=
    excluding_order U ctx.sym ctx.loopless J ha hb hc ab bc ac no
  let P (E : Arcs V) := Orients U E ∧ t ≤ score E ∧
    (∀ a ∈ B, ∀ b ∈ B, r a + 1 = r b → E a b) ∧
    (∀ x ∈ B, ∀ y ∈ B, ∀ n, Walk E n x y → r y ≤ r x + n)
  obtain ⟨E, ⟨oe, high, step, short⟩, best⟩ :=
    extremal U ctx.sym J k inj P ⟨D, o, hi, along, geo⟩ (fun _ h => h.1)
  obtain ⟨S, gen, size⟩ := score_max E
  have big : t < S.card := size.symm ▸ lt_of_le_of_ne high (ctx.miss E oe).symm
  have tr := general_transitive oe gen
  have strict := bound (S ∩ J) inter_subset_right E oe
    (fun x hx y hy z hz => tr x (inter_subset_left hx) y (inter_subset_left hy)
      z (inter_subset_left hz)) (by
      intro x hx y hy
      obtain ⟨xs, xj⟩ := mem_inter.mp hx
      obtain ⟨F, of', ge, same, sink⟩ := selected_sink ctx.sym oe gen big xs
      have ne (u : V) (hu : u ∈ B) : u ≠ x := fun eq =>
        (ctx.mem_compl u).mp hu (eq.symm ▸ xj)
      have fixed : P F := ⟨of', ge,
        fun u hu v hv h => (same u v (ne _ hu) (ne _ hv)).mp (step u hu v hv h),
        fun u hu v hv n w => short u hu v hv n (sink_old same sink (ne _ hv) w)⟩
      exact best x xj F fixed same (fun u edge => ((of' u x).2.2 edge).resolve_right (sink _))
        y (inter_subset_right hy))
  have few := two_on_path gen ord step short
  have cover : S ∩ B = S \ J := by ext; simp [ctx.cover]
  rw [cover] at few
  have := ctx.cap_eq
  have := card_inter_add_card_sdiff S J
  omega

/-- Nothing in J points back into the exterior. -/
theorem Initial.closed (d : Initial U t J B e r D) (ctx : Exterior U t J B)
    (x y : V) (hy : y ∈ B) (xy : D x y) : x ∈ B := by
  apply (ctx.mem_compl x).mpr
  intro hx
  exact (d.o x y).2.1 xy (d.into y hy x hx ((ctx.sym x y).mp ((d.o x y).1 xy)))

/-- Arcs whose head lies on B determine all the prescribed directions. -/
theorem Initial.preserve (d : Initial U t J B e r D) (he : e ∈ B)
    (o : Orients U E) (hi : t ≤ score E)
    (same : ∀ x y, y ∈ B → (E x y ↔ D x y)) : Initial U t J B e r E := by
  refine ⟨o, hi, ?_, fun x hx edge => (same x e he).mpr (d.at_e x hx edge),
    fun x hx y hy h => (same x y (mem_of_mem_erase hy)).mpr (d.along x hx y hy h),
    fun x hx y hy edge => d.step x hx y hy ((same x y (mem_of_mem_erase hy)).mp edge)⟩
  intro x hx y hy edge
  exact ((o x y).2.2 edge).resolve_right
    (fun back => (d.o x y).2.1 (d.into x hx y hy edge) ((same y x hx).mp back))

/-- A selected vertex of J may become a sink while the exterior
and prescribed source e stay fixed. -/
theorem Initial.sink (d : Initial U t J B e r D) (ctx : Exterior U t J B)
    (he : e ∈ B) (g : General D S) (big : t < S.card) {w : V} (hw : w ∈ S ∩ J) :
    ∃ E, Initial U t J B e r E ∧ Outside D E w ∧ ∀ z, ¬ E w z := by
  obtain ⟨ws, wj⟩ := mem_inter.mp hw
  obtain ⟨E, o, hi, same, sink⟩ := selected_sink ctx.sym d.o g big ws
  refine ⟨E, d.preserve he o hi ?_, same, sink⟩
  intro x y hy
  by_cases xw : x = w
  · subst x
    exact iff_of_false (sink _) (fun edge => (ctx.mem_compl w).mp (d.closed ctx w y hy edge) wj)
  exact (same x y xw (fun eq => (ctx.mem_compl y).mp hy (eq.symm ▸ wj))).symm

omit [Fintype V] in
private theorem positive (ord : PathOrder U B r) (he : e ∈ B) (first : r e = 0)
    {x : V} (hx : x ∈ B.erase e) : 0 < r x :=
  Nat.pos_of_ne_zero (fun h => ne_of_mem_erase hx
    (ord.inj _ (mem_of_mem_erase hx) _ he (h.trans first.symm)))

/-- The path after e remains a directed geodesic. -/
theorem Initial.small (d : Initial U t J B e r D) (ctx : Exterior U t J B)
    (ord : PathOrder U B r) (he : e ∈ B) (first : r e = 0) (g : General D S) :
    (S ∩ B.erase e).card ≤ 2 := by
  have order := drop_start ord he first
  have rank : Ranked D (B.erase e) (fun x => r x - 1) (B.erase e).card := by
    refine ⟨order.lt, order.onto, ?_, ?_⟩
    · intro x hx y hy eq
      have := positive ord he first hx
      have := positive ord he first hy
      exact d.along x hx y hy (by omega)
    intro x y hy xy
    have xb := d.closed ctx x y (mem_of_mem_erase hy) xy
    have hx : x ∈ B.erase e := by
      refine mem_erase.mpr ⟨?_, xb⟩
      rintro rfl
      exact (d.o x y).2.1 xy (d.at_e y hy ((ctx.sym x y).mp ((d.o x y).1 xy)))
    have := d.step x hx y hy xy
    exact ⟨hx, by omega⟩
  rw [ctx.tail e] at order rank ⊢
  have cut : Bip.State U (insert e J) D := ⟨d.o, _, order, rank⟩
  rw [show S ∩ (univ \ insert e J) = S \ insert e J by ext; simp]
  exact cut.path_count g

/-- Force e to be a source within J + e without changing any arc
touching the geodesic on the remaining exterior. -/
theorem initial (ctx : Exterior U t J B) (ord : PathOrder U B r) (he : e ∈ B)
    (first : r e = 0) (tight : cap U (insert e J) = t) : ∃ D, Initial U t J B e r D := by
  have path := drop_start ord he first
  rw [ctx.tail e] at path
  obtain ⟨D, T, cut, rank, _, size, gen⟩ :=
    Rank.initial U ctx.sym ctx.loopless (insert e J) path
  have high : t ≤ score D := (size.trans tight).symm.trans_le (score_bound D T gen)
  obtain ⟨E, newCut, fixed, big, src⟩ :=
    source_state ctx.sym ctx.miss cut high (mem_insert_self e J)
  have tail (x : V) (hx : x ∈ B.erase e) : x ∈ univ \ insert e J := ctx.tail e ▸ hx
  have out (x : V) (hx : x ∈ B.erase e) : x ∉ insert e J := (mem_sdiff.mp (tail x hx)).2
  refine ⟨E, newCut.o, big, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy edge
    by_cases eq : x = e
    · subst x
      exact src y (mem_insert_of_mem hy) edge
    exact newCut.into (out x (mem_erase.mpr ⟨eq, hx⟩)) (mem_insert_of_mem hy) edge
  · intro x hx
    exact newCut.into (out x hx) (mem_insert_self e J)
  · intro x hx y hy eq
    have := positive ord he first hx
    exact (fixed x y (.inl (out _ hx))).mpr
      (rank.next x (tail _ hx) y (tail _ hy) (by omega))
  intro x hx y hy edge
  have := positive ord he first hx
  have := (rank.step x y (tail _ hy) ((fixed x y (.inr (out _ hy))).mp edge)).2
  omega

end GPInterval.Rank.Pair.Top
