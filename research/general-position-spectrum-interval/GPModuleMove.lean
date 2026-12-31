import GPModuleMoveBase
import GPModuleRoutes

/-! # Selections with two vertices of the module

Forward shortest paths in either remaining order and the two families
of shortest paths across the cut avoid both endpoints when the endpoints
are absent from the witness. If two vertices of B are selected, the first
endpoint move uses a route to the new sink. In the other case an old
collinear triple survives the move.
-/

namespace GPInterval.Rank.Pair.Top.ModuleArc
open Finset Two

variable {V : Type*} [Fintype V] [DecidableEq V] {U D E : Arcs V} {A B S : Finset V}
    {r s : V → ℕ} {L R w f h a b c v : V} {n : ℕ}
    (d : ModuleArc U D A B r s L R w f h)

include d

private theorem ends (ev : v = L ∨ v = R) :
    v ∈ A ∧ w ≠ v ∧ (∀ b ∈ B, b ≠ v) ∧ ∀ b ∈ B, ¬ U v b := by
  have mid := d.mid
  have va : v ∈ A := ev.elim (fun eq => eq.symm ▸ d.hL) (fun eq => eq.symm ▸ d.hR)
  refine ⟨va, ?_, fun b hb eq => disjoint_left.mp d.dis va (eq ▸ hb), ?_⟩
  · rcases ev with rfl | rfl <;> intro eq <;> have := congrArg r eq <;> omega
  rcases ev with rfl | rfl
  · exact d.missL
  exact d.missR

private theorem interior (ha : a ∈ A) (na : a ≠ L) : r L < r a :=
  (show r L ≤ r a by rw [d.rL]; exact Nat.zero_le _).lt_of_ne
    fun eq => na (d.left.inj _ ha _ d.hL eq.symm)

private theorem before_last (ha : a ∈ A) (na : a ≠ R) : r a < r R := by
  have := d.left.lt _ ha
  have := d.rR
  exact (show r a ≤ r R by omega).lt_of_ne fun eq => na (d.left.inj _ ha _ d.hR eq)

private theorem miss_two (ev : v = L ∨ v = R) (hb : b ∈ B) (walk : Walk D n v b) :
    2 ≤ n := by
  obtain ⟨_, _, away, miss⟩ := d.ends ev
  cases n with
  | zero => exact (away _ hb (show v = b from walk).symm).elim
  | succ n =>
    cases n with
    | zero =>
      have vb : D v b := by simpa [Walk] using walk
      exact (miss _ hb ((d.o _ _).1 vb)).elim
    | succ n => omega

private theorem no_AA (ev : v = L ∨ v = R) (ha : a ∈ A) (hc : c ∈ A)
    (na : a ≠ v) (nc : c ≠ v) (ac : r a ≤ r c) : ¬ Between D a v c := by
  intro bt
  obtain ⟨i, j, left, right, all⟩ := geo_between bt
  have := geo_unique all (d.geoA ha hc ac)
  rcases ev with rfl | rfl
  · have lo := d.interior ha na
    have := geo_unique right (d.geoA d.hL hc (by omega))
    omega
  have hi := d.before_last hc nc
  have := geo_unique left (d.geoA ha d.hR (by omega))
  omega

/-- A detour through an endpoint costs at least three steps from w
back into B, although every target in B is within two steps of w. -/
private theorem no_BB (ev : v = L ∨ v = R) (hb : b ∈ B) (hc : c ∈ B) :
    ¬ Between D b v c := by
  intro bt
  obtain ⟨va, wv, _, _⟩ := d.ends ev
  obtain ⟨i, j, left, right, all⟩ := geo_between bt
  obtain ⟨k, g, len⟩ := d.geoBA_split hb va left
  have := geo_pos g wv
  have := d.miss_two ev hc right.1
  have short := Two.append (d.geoBA hb d.hw le_rfl).1 (d.geoAB d.hw hc le_rfl).1
  exact all.2 _ (by split_ifs <;> omega) short

private theorem no_AB (ev : v = L ∨ v = R) (ha : a ∈ A) (hb : b ∈ B)
    (na : a ≠ v) (aw : r a ≤ r w) : ¬ Between D a v b := by
  intro bt
  obtain ⟨i, j, left, right, all⟩ := geo_between bt
  have := geo_unique all (d.geoAB ha hb aw)
  have := d.miss_two ev hb right.1
  rcases ev with rfl | rfl
  · have := d.interior ha na
    have := geo_unique right (d.geoAB d.hL hb d.mid.1.le)
    omega
  have := d.mid.2
  have := geo_unique left (d.geoA ha d.hR (by omega))
  split_ifs at * <;> omega

private theorem no_BA (ev : v = L ∨ v = R) (hb : b ∈ B) (ha : a ∈ A)
    (na : a ≠ v) (wa : r w ≤ r a) : ¬ Between D b v a := by
  intro bt
  obtain ⟨i, j, left, right, all⟩ := geo_between bt
  have := geo_unique all (d.geoBA hb ha wa)
  rcases ev with rfl | rfl
  · have := d.mid.1
    obtain ⟨k, _, len⟩ := d.geoBA_split hb d.hL left
    have := geo_unique right (d.geoA d.hL ha (by omega))
    omega
  have := d.before_last ha na
  have := geo_unique left (d.geoBA hb d.hR d.mid.2.le)
  omega

/-- From B every route to the new sink passes through h and w. Thus
the route from an earlier copy can pass through any later one. -/
private theorem sink_pair (mv : ModuleMove U D E L) (sink : ∀ x, ¬ E L x)
    (first : Between D w R L) (gen : General E S) (sel : L ∈ S)
    (bb : ∀ x ∈ B, ∀ y ∈ B, s x ≤ s y → Geo E x y (s y - s x)) :
    (S ∩ B).card ≤ 1 := by
  classical
  obtain ⟨_, nw, away, miss⟩ := d.ends (v := L) (.inl rfl)
  have only (u) (hu : u ∈ B) (x) (hx : x ∈ A) (e : E u x) : u = h ∧ x = w := by
    have nx : x ≠ L := fun eq =>
      miss _ hu (eq ▸ (d.sym u x).mp ((mv.o u x).1 e))
    exact d.only u hu x hx ((mv.same _ _ (away u hu) nx).mpr e)
  obtain ⟨i, j, _, _, route⟩ := geo_between first
  have reach : ∃ n, Walk E n w L := ⟨i+j, mv.sink_walk d.o sink route⟩
  let n := Nat.find reach
  have best : Geo E w L n := ⟨Nat.find_spec reach, fun k lt => Nat.find_min reach lt⟩
  have hw : Walk E 1 h w := ⟨w, (mv.same _ _ (away h d.hh) nw).mp d.back, rfl⟩
  have dist (x) (hx : x ∈ B) : Geo E x L (s h - s x + 1 + n) := by
    have := d.right.lt _ hx
    have := d.sh
    have head := bb x hx h d.hh (by omega)
    refine ⟨Two.append (Two.append head.1 hw) best.1, ?_⟩
    intro k lt walk
    obtain ⟨u, v, pre, tail, len⟩ := d.crossBA_of only hx d.hL walk
    have : s h - s x ≤ u := le_of_not_gt fun small => head.2 u small pre
    have : n ≤ v := le_of_not_gt fun small => best.2 v small tail
    omega
  have no (x) (hx : x ∈ S ∩ B) (y) (hy : y ∈ S ∩ B) (xy : s x < s y) : False := by
    obtain ⟨xs, xb⟩ := mem_inter.mp hx
    obtain ⟨ys, yb⟩ := mem_inter.mp hy
    have := d.right.lt y yb
    have := d.sh
    exact gen x xs y ys L sel (ne_of_apply_ne s xy.ne) (away y yb) (away x xb)
      (joined (bb x xb y yb xy.le) (dist y yb) (dist x xb) (by omega))
  apply card_le_one.mpr
  intro x hx y hy
  exact d.right.inj _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2
    (le_antisymm (le_of_not_gt (no y hy x hx)) (le_of_not_gt (no x hx y hy)))

/-- For a vertex strictly before the first contact, none of the six
possible witnesses with two members of B needs to pass through R. -/
private theorem source_pair (small : score D ≤ 2) (mv : ModuleMove U D E R)
    (stop : ∀ x ∈ A, ∀ y ∈ B, x ≠ R → ¬ Between D y R x)
    (gen : General E S) (sel : a ∈ S) (ha : a ∈ A) (na : a ≠ R) (aw : r a ≤ r w) :
    (S ∩ B).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb c hc
  by_contra diff
  have bc : b ≠ c := diff
  obtain ⟨bs, bb⟩ := mem_inter.mp hb
  obtain ⟨cs, cb⟩ := mem_inter.mp hc
  have ab : a ≠ b := fun eq => disjoint_left.mp d.dis ha (eq.symm ▸ bb)
  have ac : a ≠ c := fun eq => disjoint_left.mp d.dis ha (eq.symm ▸ cb)
  have col := score_triples D univ small a (mem_univ _) b (mem_univ _) c (mem_univ _) ab ac bc
  have ex {x y z} (xs : x ∈ S) (ys : y ∈ S) (zs : z ∈ S)
      (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) (nx : x ≠ R) (ny : y ≠ R) (nz : z ≠ R)
      (no : ¬ Between D x R z) (bt : Between D x y z) : False :=
    gen x xs y ys z zs xy yz xz ((mv.transfer nx ny nz bt).resolve_right no)
  have endR : R = L ∨ R = R := .inr rfl
  have nb := (d.ends endR).2.2.1 b bb
  have nc := (d.ends endR).2.2.1 c cb
  rcases col with bt | bt | bt | bt | bt | bt
  · exact ex sel bs cs ab bc ac na nb nc (d.no_AB endR ha cb na aw) bt
  · exact ex sel cs bs ac bc.symm ab na nc nb (d.no_AB endR ha bb na aw) bt
  · exact ex bs sel cs ab.symm ac bc nb na nc (d.no_BB endR bb cb) bt
  · exact ex bs cs sel bc ac.symm ab.symm nb nc na (stop _ ha _ bb na) bt
  · exact ex cs sel bs ac.symm ab bc.symm nc na nb (d.no_BB endR cb bb) bt
  exact ex cs bs sel bc.symm ab.symm ac.symm nc nb na (stop _ ha _ cb na) bt

/-- Selection constraints after the endpoint move. Two selected
vertices of B are incompatible with selecting the endpoint and
another vertex of A. -/
theorem move_pairs (small : score D ≤ 2) (mv : ModuleMove U D E v)
    (cases : (v = L ∧ (∀ x, ¬ E L x) ∧ Between D w R L) ∨
      (v = R ∧ ∀ a ∈ A, ∀ b ∈ B, a ≠ R → ¬ Between D b R a))
    (gen : General E S) :
    (S ∩ A.erase v).card ≤ 2 ∧ (S ∩ B).card ≤ 2 ∧
    (∀ a ∈ S ∩ A.erase v, ∀ c ∈ S ∩ A.erase v, ∀ b ∈ S ∩ B,
      r a < r c → r a < r w ∧ r w < r c) ∧
    (∀ c ∈ S ∩ A.erase v, r w ≤ r c → (S ∩ B).card ≤ 1) ∧
    (v ∈ S → (S ∩ A.erase v).Nonempty → (S ∩ B).card ≤ 1) := by
  have ev := cases.imp And.left And.left
  have away := (d.ends ev).2.2.1
  have bb (x) (hx : x ∈ B) (y) (hy : y ∈ B) (le : s x ≤ s y) :
      Geo E x y (s y - s x) :=
    mv.geo (away _ hx) (away _ hy) (d.geoB hx hy le) (d.no_BB ev hx hy)
  have bounds := d.pair_bounds (erase_subset v A) gen (by
    intro x hx y hy le
    obtain ⟨nx, xa⟩ := mem_erase.mp hx
    obtain ⟨ny, ya⟩ := mem_erase.mp hy
    exact mv.geo nx ny (d.geoA xa ya le) (d.no_AA ev xa ya nx ny le)) bb (by
    intro x hx y hy xw
    obtain ⟨nx, xa⟩ := mem_erase.mp hx
    exact mv.geo nx (away _ hy) (d.geoAB xa hy xw) (d.no_AB ev xa hy nx xw)) (by
    intro x hx y hy wy
    obtain ⟨ny, ya⟩ := mem_erase.mp hy
    exact mv.geo (away _ hx) ny (d.geoBA hx ya wy) (d.no_BA ev hx ya ny wy))
  obtain ⟨left, right, span, high⟩ := bounds
  refine ⟨left, right, span, high, ?_⟩
  rintro sel ⟨x, hx⟩
  rcases cases with ⟨rfl, sink, first⟩ | ⟨rfl, stop⟩
  · exact d.sink_pair mv sink first gen sel bb
  rcases le_total (r w) (r x) with wx | xw
  · exact high x hx wx
  obtain ⟨xs, xa⟩ := mem_inter.mp hx
  obtain ⟨nx, xa⟩ := mem_erase.mp xa
  exact d.source_pair small mv stop gen xs xa nx xw

end GPInterval.Rank.Pair.Top.ModuleArc
