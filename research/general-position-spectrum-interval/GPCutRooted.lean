import GPCutRoutes

/-!
# The side whose orientation is retained

Score two on the original graph forces every pair of vertices on B
onto a shortest path starting or ending at z. These constraints persist
under arbitrary changes on A that leave B unchanged.
-/

namespace GPInterval.Rank.Joint
open Finset Two

variable {V : Type*} {U D E : Arcs V} {A B S T : Finset V}
  {z a b c : V} {r : V → ℕ} {i k l : ℕ}

/-- Two points collinear with any vertex from the opposite side must
occur together on a geodesic starting or ending at the cut vertex. -/
theorem rooted_pair [Fintype V] (j : Joint U A B z) (o : Orients U D)
    (small : score D ≤ 2) (hb : b ∈ B) (hc : c ∈ B) (ne : b ≠ c) :
    Between D z b c ∨ Between D z c b ∨ Between D b c z ∨ Between D c b z := by
  obtain ⟨a,ha,na⟩ := j.left
  have ab := (ne_of_mem_of_not_mem hb (j.out ha na)).symm
  have ac := (ne_of_mem_of_not_mem hc (j.out ha na)).symm
  rcases score_triples D univ small a (mem_univ _) b (mem_univ _) c (mem_univ _)
      ab ac ne with h | h | h | h | h | h
  · exact .inl (j.from_z o ha hb h)
  · exact .inr (.inl (j.from_z o ha hc h))
  · exact (j.no_middle o ha na hb hc h).elim
  · exact .inr (.inr (.inl (j.to_z o ha hc h)))
  · exact (j.no_middle o ha na hc hb h).elim
  exact .inr (.inr (.inr (j.to_z o ha hb h)))

structure Rooted (D : Arcs V) (B : Finset V) (z : V) : Prop where
  two : ∀ S ⊆ B, General D S → S.card ≤ 2
  reach : ∀ b ∈ B, Reach D z b ∧ Reach D b z
  pair : ∀ b ∈ B, ∀ c ∈ B, b ≠ c →
    Between D z b c ∨ Between D z c b ∨ Between D b c z ∨ Between D c b z

theorem retained (j : Joint U A B z) (o : Orients U D) (e : Orients U E)
    (same : ∀ x ∈ B, ∀ y ∈ B, D x y ↔ E x y) (h : Rooted D B z) :
    Rooted E B z := by
  have keep {x y : V} (hx : x ∈ B) (hy : y ∈ B) (p : Reach D x y) : Reach E x y := by
    obtain ⟨n,g⟩ := shortest p
    exact ⟨n,j.keep o same hx hy g⟩
  constructor
  · intro S sub g
    apply h.two S sub
    intro x hx y hy w hw xy yw xw bt
    exact g x hx y hy w hw xy yw xw (j.side_between o e same (sub hx) (sub hy) (sub hw) bt)
  · intro b hb
    exact ⟨keep j.zb hb (h.reach b hb).1, keep hb j.zb (h.reach b hb).2⟩
  intro b hb c hc ne
  rcases h.pair b hb c hc ne with bt | bt | bt | bt
  · exact .inl (j.side_between o e same j.zb hb hc bt)
  · exact .inr (.inl (j.side_between o e same j.zb hc hb bt))
  · exact .inr (.inr (.inl (j.side_between o e same hb hc j.zb bt)))
  exact .inr (.inr (.inr (j.side_between o e same hc hb j.zb bt)))

theorem rooted [Fintype V] (j : Joint U A B z) (o : Orients U D)
    (small : score D ≤ 2) (strong : ∀ x y, Reach D x y) : Rooted D B z :=
  ⟨fun S _ g => (score_bound D S g).trans small, fun _ _ => ⟨strong _ _,strong _ _⟩,
    fun _ hb _ hc => j.rooted_pair o small hb hc⟩

/-- A selected vertex of A away from the cut point excludes either
kind of rooted pair, provided it has the required reachability. -/
theorem block_start (j : Joint U A B z) (o : Orients U D) (g : General D S)
    (ha : a ∈ A) (na : a ≠ z) (sa : a ∈ S)
    (hb : b ∈ B) (sb : b ∈ S) (hc : c ∈ B) (sc : c ∈ S) (ne : b ≠ c)
    (reach : Reach D a z) (bt : Between D z b c) : False := by
  have ab := (ne_of_mem_of_not_mem hb (j.out ha na)).symm
  have ac := (ne_of_mem_of_not_mem hc (j.out ha na)).symm
  exact g a sa b sb c sc ab ne ac (j.prepend o ha hc reach bt)

theorem block_end (j : Joint U A B z) (o : Orients U D) (g : General D S)
    (ha : a ∈ A) (na : a ≠ z) (sa : a ∈ S)
    (hb : b ∈ B) (sb : b ∈ S) (hc : c ∈ B) (sc : c ∈ S) (ne : b ≠ c)
    (reach : Reach D z a) (bt : Between D b c z) : False := by
  have ba := ne_of_mem_of_not_mem hb (j.out ha na)
  have ca := ne_of_mem_of_not_mem hc (j.out ha na)
  exact g b sb c sc a sa ne ca ba (j.extend o ha hb bt reach)

theorem sub_general (g : General D S) (sub : T ⊆ S) : General D T :=
  fun _ hx _ hy _ hw => g _ (sub hx) _ (sub hy) _ (sub hw)

theorem joined (p : Geo D a b i) (q : Geo D b c k) (h : Geo D a c l)
    (len : i+k = l) : Between D a b c :=
  ⟨i,k,p.1,q.1,fun _ lt => h.2 _ (lt.trans_eq len)⟩

/-- A geodesic order meets a general position set in at most two vertices. -/
theorem line_bound (g : General D S) (sub : T ⊆ S)
    (inj : ∀ x ∈ T, ∀ y ∈ T, r x = r y → x = y)
    (geo : ∀ x ∈ T, ∀ y ∈ T, r x ≤ r y → Geo D x y (r y - r x)) : T.card ≤ 2 := by
  apply rank_count D T r 1 (sub_general g sub)
  · intro u hu v hv w hw uv vw
    exact joined (geo _ hu _ hv uv.le) (geo _ hv _ hw vw.le)
      (geo _ hu _ hw (uv.trans vw).le) (by omega)
  intro n
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu,eu⟩ := mem_filter.mp hu
  obtain ⟨hv,ev⟩ := mem_filter.mp hv
  exact inj _ hu _ hv (eu.trans ev.symm)

end GPInterval.Rank.Joint
