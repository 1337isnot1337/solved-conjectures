import WildExchangeCore
import WildExchangeProduct
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Short cycles inside the eligible layouts

An integer form of the non-returning walk argument of Alon, Hoory
and Linial. Multiply path counts over directed edges. At each step
the growth is bounded below using the vertex degrees. If there is no
short cycle, each endpoint determines at most one path.
-/

namespace WildExchange
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {A : V → Finset V} {G : SimpleGraph V}
  {S : Finset V} {x y : V} {L : ℕ}

/-- The vertices of a simple cycle of length at most L. -/
def Short (G : SimpleGraph V) (L : ℕ) (T : Finset V) : Prop :=
  ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length ≤ L ∧ p.support.toFinset = T

private def withinSet (S : Finset V) (p : G.Walk x y) :=
  ∀ z ∈ p.support, z ∈ S

private theorem path_unique (none : ∀ T ⊆ S, ¬ Short G L T)
    {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (sp : withinSet S p) (sq : withinSet S q) (len : p.length + q.length ≤ L) :
    p = q := by
  by_contra ne
  obtain ⟨w,_,_,c,cyc,sub⟩ := hp.exists_isCycle_sublist_of_ne hq ne
  have size : c.length ≤ L := by
    have bound := sub.length_le
    rw [List.length_append, List.length_tail, List.length_reverse,
      Walk.length_support, Walk.length_support, Walk.length_support] at bound
    omega
  apply none c.support.toFinset _ ⟨w,c,cyc,size,rfl⟩
  intro z hz
  rcases List.mem_append.mp (sub.subset (List.mem_toFinset.mp hz)) with a | b
  · exact sp z a
  · exact sq z (List.mem_reverse.mp (List.mem_of_mem_tail b))

private theorem extend (none : ∀ T ⊆ S, ¬ Short G L T) {z : V}
    {p : G.Walk y x} (hp : p.IsPath) (sp : withinSet S p) (len : p.length + 1 ≤ L)
    (ne : z ≠ p.getVert 1) (a : G.Adj z y) : z ∉ p.support := by
  intro hz
  have short : (p.takeUntil z hz).length ≤ p.length := p.length_takeUntil_le_length hz
  have inside : withinSet S a.symm.toWalk := by
    intro w hw
    rw [Adj.support_toWalk, List.mem_cons, List.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact sp _ p.start_mem_support
    · exact sp _ hz
  have same := path_unique none (hp.takeUntil hz) a.symm.isPath_toWalk
    (fun _ h => sp _ (p.support_takeUntil_subset_support hz h)) inside
    (by rw [Adj.length_toWalk]; omega)
  have atOne : p.support.idxOf z = 1 := by
    rw [← p.length_takeUntil hz, same, Adj.length_toWalk]
  apply ne
  rw [← atOne, p.getVert_support_idxOf hz]

private def ways (A : V → Finset V) (S : Finset V) : ℕ → V → V → ℕ
  | 0, _, _ => 1
  | n+1, u, v => ∑ w ∈ (near A S v).erase u, ways A S n v w

private theorem endpoints (adj : ∀ u v, v ∈ A u ↔ G.Adj u v)
    (none : ∀ T ⊆ S, ¬ Short G L T) (base : x ∈ S) (edge : y ∈ near A S x)
    (n : ℕ) (length : 2*(n+1) ≤ L) :
    ∃ Y ⊆ S, ways A S n x y ≤ Y.card ∧ ∀ v ∈ Y,
      ∃ p : G.Walk x v, p.IsPath ∧ withinSet S p ∧ p.length = n+1 ∧ p.getVert 1 = y := by
  classical
  induction n generalizing x y with
  | zero =>
    obtain ⟨sy,hy⟩ := mem_filter.mp edge
    have e := (adj x y).mp hy
    refine ⟨{y},singleton_subset_iff.mpr sy,by simp [ways],?_⟩
    intro v hv
    rw [mem_singleton.mp hv]
    refine ⟨e.toWalk,e.isPath_toWalk,?_,e.length_toWalk,?_⟩
    · intro z hz
      rw [Adj.support_toWalk,List.mem_cons,List.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact base
      · exact sy
    · simp [Adj.toWalk]
  | succ n ih =>
    obtain ⟨ys,xy⟩ := mem_filter.mp edge
    let Z := (near A S y).erase x
    have reach (z : V) : ∃ T : Finset V, z ∈ Z →
        T ⊆ S ∧ ways A S n y z ≤ T.card ∧ ∀ v ∈ T,
          ∃ p : G.Walk y v, p.IsPath ∧ withinSet S p ∧ p.length = n+1 ∧ p.getVert 1 = z := by
      by_cases hz : z ∈ Z
      · obtain ⟨T,r⟩ := ih ys (mem_erase.mp hz).2 (by omega)
        exact ⟨T,fun _ => r⟩
      · exact ⟨∅,fun e => (hz e).elim⟩
    choose T h using reach
    have dis : (Z : Set V).PairwiseDisjoint T := by
      intro u hu v hv diff
      apply Finset.disjoint_left.mpr
      intro z zu zv
      obtain ⟨p,hp,sp,lp,ep⟩ := (h u hu).2.2 z zu
      obtain ⟨q,hq,sq,lq,eq⟩ := (h v hv).2.2 z zv
      have e := path_unique none hp hq sp sq (by omega)
      exact diff (ep.symm.trans ((congrArg (fun t : G.Walk y z => t.getVert 1) e).trans eq))
    refine ⟨Z.biUnion T,?_,?_,?_⟩
    · intro v hv
      obtain ⟨z,hz,t⟩ := mem_biUnion.mp hv
      exact (h z hz).1 t
    · rw [card_biUnion dis, ways]
      exact sum_le_sum fun z hz => (h z hz).2.1
    intro v hv
    obtain ⟨z,hz,t⟩ := mem_biUnion.mp hv
    obtain ⟨p,hp,sp,lp,ep⟩ := (h z hz).2.2 v t
    have e := (adj x y).mp xy
    have fresh := extend none hp sp (by omega)
      (show x ≠ p.getVert 1 by rw [ep]; exact (mem_erase.mp hz).1.symm) e
    refine ⟨p.cons e,hp.cons fresh,?_,by rw [Walk.length_cons,lp],by simp⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | a
    · exact base
    · exact sp w a


private def arcs (A : V → Finset V) (S : Finset V) (f : V → V → ℕ) :=
  ∏ v ∈ S, ∏ u ∈ near A S v, f v u

private theorem reverse_arcs (sym : ∀ u v, v ∈ A u ↔ u ∈ A v)
    (f : V → V → ℕ) : arcs A S f = arcs A S (fun v u => f u v) := by
  simp only [arcs,near,prod_filter]
  rw [prod_comm]
  refine prod_congr rfl fun u _ => prod_congr rfl fun v _ => ?_
  by_cases h : u ∈ A v
  · rw [ite_eq_left h,ite_eq_left ((sym v u).mp h)]
  rw [ite_eq_right h,ite_eq_right (mt (sym v u).mpr h)]

private theorem step (sym : ∀ u v, v ∈ A u ↔ u ∈ A v)
    (lo : ∀ v ∈ S, 2 ≤ (near A S v).card) (n : ℕ) :
    growth S (fun v => (near A S v).card) * arcs A S (ways A S n) ≤
      arcs A S (ways A S (n+1)) := by
  rw [reverse_arcs sym (ways A S (n+1))]
  unfold growth arcs
  rw [← prod_mul_distrib]
  apply prod_le_prod
  intro v hv
  simpa only [ways] using product_forward (near A S v) (lo v hv) (ways A S n v)

private theorem path_product (adj : ∀ u v, v ∈ A u ↔ G.Adj u v)
    (none : ∀ T ⊆ S, ¬ Short G L T)
    (lo : ∀ v ∈ S, 2 ≤ (near A S v).card) (n : ℕ) (length : 2*(n+1) ≤ L) :
    (growth S (fun v => (near A S v).card))^n ≤ S.card^(degrees A S) := by
  have sym : ∀ u v, v ∈ A u ↔ u ∈ A v := by
    intro u v
    rw [adj,adj,adj_comm]
  have lower (k : ℕ) : (growth S (fun v => (near A S v).card))^k ≤
      arcs A S (ways A S k) := by
    induction k with
    | zero => simp [arcs,ways]
    | succ k ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ ih).trans (step sym lo k)
  apply (lower n).trans
  unfold arcs degrees
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro v hv
  apply prod_le_pow_card
  intro u hu
  obtain ⟨Y,sub,bound,_⟩ := endpoints adj none hv hu n length
  exact bound.trans (card_le_card sub)

private theorem force (adj : ∀ u v, v ∈ A u ↔ G.Adj u v)
    (size : S.card ≤ 599606337852121600000)
    (lo : ∀ v ∈ S, 2 ≤ (near A S v).card) (pos : 0 < degrees A S)
    (r p n : ℕ) (length : 2*(n+1) ≤ L)
    (excess : 599606337852121600000^p < r^n)
    (grow : r^(degrees A S) ≤ (growth S (fun v => (near A S v).card))^p) :
    ∃ T ⊆ S, Short G L T := by
  by_contra! none
  have upper := path_product adj none lo n length
  have lim := (Nat.pow_le_pow_left size p).trans_lt excess
  apply lim.not_ge
  apply (Nat.pow_le_pow_iff_left pos.ne').mp
  have swap (x u v : ℕ) : (x^u)^v = (x^v)^u := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm u v]
  rw [swap r,swap S.card]
  apply (Nat.pow_le_pow_left grow n).trans
  rw [swap _ p n]
  exact Nat.pow_le_pow_left upper p


private theorem prune (sym : ∀ u v, v ∈ A u ↔ u ∈ A v)
    {a b : ℕ} (slope : 2*b ≤ a) (high : a*S.card < b*degrees A S) :
    ∃ U ⊆ S, a*U.card < b*degrees A U ∧ ∀ v ∈ U, 2 ≤ (near A U v).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ok : ∀ v ∈ S, 2 ≤ (near A S v).card
    · exact ⟨S,Subset.rfl,high,ok⟩
    push Not at ok
    obtain ⟨v,hv,low⟩ := ok
    have cut : degrees A S ≤ degrees A (S.erase v) + 2 := by
      have := delete_bound sym hv
      omega
    have loss := Nat.mul_le_mul_left b cut
    rw [Nat.mul_add,Nat.mul_comm b 2] at loss
    rw [← card_erase_add_one hv,Nat.mul_succ] at high
    obtain ⟨U,sub,h⟩ := ih (S.erase v) (erase_ssubset hv) (by omega)
    exact ⟨U,sub.trans (erase_subset v S),h⟩

private theorem find_short (adj : ∀ u v, v ∈ A u ↔ G.Adj u v)
    (size : S.card ≤ 599606337852121600000)
    {a b : ℕ} (row : (a = 6 ∧ b = 1 ∧ L = 62) ∨ (a = 8 ∧ b = 3 ∧ L = 188))
    (high : a*S.card < b*degrees A S) : ∃ T ⊆ S, Short G L T := by
  have sym : ∀ u v, v ∈ A u ↔ u ∈ A v := by
    intro u v
    rw [adj, adj, adj_comm]
  obtain ⟨U,sub,large,lo⟩ := prune sym (a := a) (b := b) (by omega) high
  have sz := (card_le_card sub).trans size
  suffices ∃ T ⊆ U, Short G L T by
    obtain ⟨T,t,h⟩ := this
    exact ⟨T,t.trans sub,h⟩
  rcases row with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · apply force adj sz lo (by omega) 5 1 30 le_rfl (by decide +kernel)
    rw [pow_one]
    exact six_growth U _ lo (show 6 * U.card ≤ degrees A U by omega)
  · exact force adj sz lo (by omega) 8 4 93 le_rfl (by decide +kernel)
      (low_growth U _ lo (show 8 * U.card ≤ 3 * degrees A U by omega))

private theorem size_short {T : Finset V} (h : Short G L T) :
    T.Nonempty ∧ T.card ≤ L := by
  obtain ⟨v,p,cycle,bound,rfl⟩ := h
  refine ⟨⟨v, List.mem_toFinset.mpr p.start_mem_support⟩,?_⟩
  have sub : p.support.toFinset ⊆ p.support.tail.toFinset := by
    intro w hw
    apply List.mem_toFinset.mpr
    by_cases eq : w = v
    · rw [eq]
      exact p.end_mem_tail_support cycle.not_nil
    have hz := List.mem_toFinset.mp hw
    have hx : p.support = v :: p.support.tail := by cases p <;> rfl
    rw [hx, List.mem_cons] at hz
    exact hz.resolve_left eq
  apply (card_le_card sub).trans
  exact (List.toFinset_card_le p.support.tail).trans (by rw [List.length_tail, Walk.length_support]; omega)

/-- Each deleted vertex costs at most 540 in the sum of degrees.
For K = 10^14 use the budget checked by test 4. -/
theorem disjoint_cycles (adj : ∀ u v, v ∈ A u ↔ G.Adj u v)
    (size : S.card ≤ 599606337852121600000)
    (bounded : ∀ v ∈ S, (near A S v).card ≤ 270) (K : ℕ)
    {a b L : ℕ} (row : (a = 6 ∧ b = 1 ∧ L = 62) ∨ (a = 8 ∧ b = 3 ∧ L = 188))
    (large : a*S.card + b*540*L*K < b*degrees A S) :
    ∃ F : Finset (Finset V), F.card = K ∧
      (∀ T ∈ F, T ⊆ S ∧ Short G L T) ∧ (F : Set (Finset V)).PairwiseDisjoint id := by
  have sym : ∀ u v, v ∈ A u ↔ u ∈ A v := by
    intro u v
    rw [adj, adj, adj_comm]
  induction K generalizing S with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ K ih =>
    have high : a*S.card < b*degrees A S := by omega
    obtain ⟨T,tu,short⟩ := find_short adj size row high
    obtain ⟨tp,ts⟩ := size_short short
    have low := remove_vertices sym T bounded
    have rem : S \ T ⊆ S := sdiff_subset
    obtain ⟨F,count,ok,dis⟩ := ih ((card_le_card rem).trans size)
      (fun v hv => (card_le_card (filter_subset_filter _ rem)).trans (bounded v (rem hv)))
      (by
        have := card_le_card rem
        rcases row with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega)
    have separate (B) (hb : B ∈ F) : Disjoint T B :=
      disjoint_left.mpr fun _ ht hh => (mem_sdiff.mp ((ok B hb).1 hh)).2 ht
    have fresh : T ∉ F := by
      intro ht
      obtain ⟨v,hv⟩ := tp
      exact disjoint_left.mp (separate _ ht) hv hv
    refine ⟨insert T F, by rw [card_insert_of_notMem fresh, count], ?_, ?_⟩
    · intro B hb
      rcases mem_insert.mp hb with rfl | h
      · exact ⟨tu,short⟩
      · exact ⟨(ok B h).1.trans rem, (ok B h).2⟩
    · rw [coe_insert]
      exact dis.insert_of_notMem fresh separate


/-- From the normalized degree surplus checked in test 4, either find
many centres giving distinct colours or pack short cycles. The two rows
correspond to two and three different neighbours' labels respectively. -/
theorem isolate_or_pack (adj : ∀ u v, v ∈ A u ↔ G.Adj u v)
    (size : S.card ≤ 599606337852121600000)
    (bounded : ∀ v ∈ S, (near A S v).card ≤ 270)
    (j : V → ℕ) (cap : ∀ v ∈ S, j v ≤ 32)
    {a b L t g p : ℕ}
    (row : (a = 6 ∧ b = 1 ∧ L = 62 ∧ t = 1 ∧ g = 64068 ∧ p = 471) ∨
           (a = 8 ∧ b = 3 ∧ L = 188 ∧ t = 2 ∧ g = 45687 ∧ p = 239))
    (surplus : 10^6 * (a*S.card) + b*g*599606337852121600000 ≤
      10^6 * (b*(degrees A S + 4 * ∑ v ∈ S, (j v - t)))) :
    p*599606337852121600000 ≤ 10^6 * (S.filter fun v => t < j v).card ∨
      ∃ F : Finset (Finset V), F.card = 10^14 ∧
        (∀ T ∈ F, T ⊆ S ∧ Short G L T) ∧ (F : Set (Finset V)).PairwiseDisjoint id := by
  by_cases h : p*599606337852121600000 ≤ 10^6 * (S.filter fun v => t < j v).card
  · exact Or.inl h
  right
  have step : ∑ v ∈ S, (j v - t) ≤ ∑ v ∈ S, if t < j v then 32 - t else 0 := by
    refine sum_le_sum fun v hv => ?_
    have := cap v hv
    split <;> omega
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul] at step
  apply disjoint_cycles adj size bounded (10^14) (a := a) (b := b) (by omega)
  rcases row with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    simp only [Nat.reduceSub] at step <;> omega


end WildExchange
