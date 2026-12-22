import Conjectures.KitaevExposure
import Conjectures.KitaevCrossMatching

/-!
# The reversed tree in a three-unit reduction

The four letters have total tour cost two. Optimize the entry and exit
of a tree path separately at each letter. A neighbor bounds their sum
by one. Integrality then gives a step where the optimal path can be
inserted at no extra cost beyond the number of labels on the path.
-/

namespace KitaevTours.Surplus.Exposure
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : SemiTransitive G}
    {K X S U B : Finset V} {a b c d x y r : V}

private theorem path_cost (F : Costs V) (x a b c d : V) (xs : List V) :
    F.cost x a (xs ++ [b,c,d]) =
      F.cost x b xs + F.c c b + F.c d c + F.c a d := by
  induction xs generalizing x with
  | nil => simp [Costs.cost,add_assoc]
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

variable [DecidableEq V]

/-- The removed vertices admit a good tour and a matching of the rest. -/
def Covered (G : SimpleGraph V) (F : Costs V) (Z : Finset V) : Prop :=
  ∃ (T : Tour V) (k : ℕ), Tour.Good F T k ∧ T.nodes.toFinset ⊆ Z ∧
    ∃ f, MatchingOn G (Z \ T.nodes.toFinset) f

theorem Covered.mono {H : SimpleGraph V} {F : Costs V} {Z : Finset V}
    (h : Covered G F Z) (sub : G ≤ H) : Covered H F Z := by
  obtain ⟨T,k,good,inside,m,paired⟩ := h
  exact ⟨T,k,good,inside,m,matching_mono sub paired⟩

private theorem insert_path {F : Costs V} {g : V → ℤ}
    (unique : [a,b,c,d].Nodup) (key : [a,b,c,d].toFinset = K)
    (hd : Disjoint K B) (sum : F.c b a + F.c c b + F.c d c + F.c a d = 2)
    (path : CrossRoute G F B x y (g x - g y))
    (low : (F.c x a : ℤ) + g x + ((F.c b y : ℤ) - g y) ≤ F.c b a) :
    Covered G F (K ∪ B) := by
  obtain ⟨xs,k,hn,sub,_,_,len,price,rest⟩ := path
  let T : Tour V := ⟨a,x :: (xs ++ [b,c,d])⟩
  have perm : T.nodes.Perm ([a,b,c,d] ++ (x :: xs)) :=
    (List.perm_append_comm (l₁ := x :: xs) (l₂ := [b,c,d])).cons a
  have distinct : T.nodes.Nodup := by
    apply perm.nodup_iff.mpr
    refine List.nodup_append'.mpr ⟨unique,hn,?_⟩
    intro v hv h
    have hk : v ∈ K := by rw [← key]; exact List.mem_toFinset.mpr hv
    exact disjoint_left.mp hd hk (sub (List.mem_toFinset.mpr h))
  have size : T.nodes.length = 2*(k+2)+1 := by
    rw [perm.length_eq,List.length_append]
    simp only [List.length_cons,List.length_nil,len]
    omega
  have cheap : T.price F ≤ k+2 := by
    change F.c x a + F.cost x a (xs ++ [b,c,d]) ≤ k+2
    rw [path_cost]
    have p := price b
    omega
  have eq : T.nodes.toFinset = K ∪ (x :: xs).toFinset := by
    rw [List.toFinset_eq_of_perm _ _ perm,List.toFinset_append,key]
  refine ⟨T,k+2,⟨distinct,size,by omega,cheap⟩,?_,?_⟩
  · rw [eq]
    exact union_subset_union (Subset.rfl) sub
  have rem : (K ∪ B) \ T.nodes.toFinset = B \ (x :: xs).toFinset := by
    rw [eq]
    ext v
    have h : v ∈ B → v ∉ K := fun he => disjoint_right.mp hd he
    simp only [mem_sdiff,mem_union]
    tauto
  rwa [rem]

private theorem from_routes {H : SimpleGraph V} (D : SemiTransitive G)
    (routes : ∃ g : V → ℤ, ∀ x ∈ U, ∀ y ∈ U,
      CrossRoute H D.costs (U ∪ B) x y (g x - g y))
    (hd : Disjoint K (U ∪ B))
    (unique : [a,b,c,d].Nodup) (key : [a,b,c,d].toFinset = K)
    (sum : D.costs.c b a + D.costs.c c b + D.costs.c d c + D.costs.c a d = 2)
    (touch : ∀ i ∈ K, ∃ v ∈ U, G.Adj i v) :
    Covered H D.costs (K ∪ (U ∪ B)) := by
  obtain ⟨g,paths⟩ := routes
  have ne : U.Nonempty := by
    obtain ⟨v,hv,_⟩ := touch a (by rw [← key]; simp)
    exact ⟨v,hv⟩
  choose p hp first using fun i =>
    U.exists_min_image (fun v => (D.costs.c v i : ℤ) + g v) ne
  choose q hq last using fun i =>
    U.exists_min_image (fun v => (D.costs.c i v : ℤ) - g v) ne
  let L (i) := (D.costs.c (p i) i : ℤ) + g (p i)
  let R (i) := (D.costs.c i (q i) : ℤ) - g (q i)
  have bound (i) (hi : i ∈ K) : L i + R i ≤ 1 := by
    obtain ⟨v,hv,e⟩ := touch i hi
    have left : L i ≤ (D.costs.c v i : ℤ) + g v := first i v hv
    have right : R i ≤ (D.costs.c i v : ℤ) - g v := last i v hv
    have := (D.pair_iff i v e.ne).mpr e
    omega
  have pick (i j l m : V) (perm : [i,j,l,m].Perm [a,b,c,d])
      (total : D.costs.c j i + D.costs.c l j + D.costs.c m l + D.costs.c i m = 2)
      (le : L i + R j ≤ D.costs.c j i) : Covered H D.costs (K ∪ (U ∪ B)) :=
    insert_path (g := g) (perm.nodup_iff.mpr unique)
      ((List.toFinset_eq_of_perm _ _ perm).trans key) hd total
      (paths _ (hp i) _ (hq j)) le
  by_cases ab : L a + R b ≤ D.costs.c b a
  · exact pick a b c d (List.Perm.refl _) sum ab
  by_cases bc : L b + R c ≤ D.costs.c c b
  · exact pick b c d a (List.perm_append_comm (l₁ := [b,c,d]) (l₂ := [a])) (by omega) bc
  by_cases cd : L c + R d ≤ D.costs.c d c
  · exact pick c d a b (List.perm_append_comm (l₁ := [c,d]) (l₂ := [a,b])) (by omega) cd
  apply pick d a b c (List.perm_append_comm (l₁ := [d]) (l₂ := [a,b,c])) (by omega)
  have := bound a (by rw [← key]; simp)
  have := bound b (by rw [← key]; simp)
  have := bound c (by rw [← key]; simp)
  have := bound d (by rw [← key]; simp)
  omega

/-- Insert a path from a reversed tree. Its tree vertices need not
form an independent set. -/
theorem reversed (D : SemiTransitive G) (tree : Grown G {r} U B)
    (apart : Disjoint U B) (hd : Disjoint K (U ∪ B))
    (unique : [a,b,c,d].Nodup) (key : [a,b,c,d].toFinset = K)
    (sum : D.costs.c b a + D.costs.c c b + D.costs.c d c + D.costs.c a d = 2)
    (touch : ∀ i ∈ K, ∃ v ∈ U, G.Adj i v) :
    Covered G D.costs (K ∪ (U ∪ B)) := by
  obtain ⟨g,paths⟩ := tree.routes D apart
  exact from_routes D ⟨g,fun x hx y hy => (paths x hx y hy).forget_chain⟩
    hd unique key sum touch

/-- The full three-unit drop, including coverage of every removed
vertex and a matching on the retained side. -/
theorem three_drop (D : SemiTransitive G) (apart : Disjoint X S)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (sub : K ⊆ X) (unique : [a,b,c,d].Nodup) (key : [a,b,c,d].toFinset = K)
    (sum : D.costs.c b a + D.costs.c c b + D.costs.c d c + D.costs.c a d = 2)
    (every : ∀ J ⊆ K, J.card = 3 → Exposes G X S J)
    (no : ¬Exposes G X S K) :
    ∃ Y U : Finset V, K ⊆ Y ∧ Removal G X S Y U ∧
      Y.card = U.card + 3 ∧ Covered (crossing G Y) D.costs (Y ∪ U) := by
  have size : K.card = 4 := by rw [← key,List.toFinset_card_of_nodup unique]; rfl
  obtain ⟨Y,U,ky,eq,rem,card,r,tree⟩ := three sub size every no
  have hd : Disjoint U Y := apart.symm.mono rem.labels rem.letters
  have sep : Disjoint K (U ∪ (Y \ K)) :=
    disjoint_union_right.mpr ⟨hd.symm.mono_left ky,
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h⟩
  have touch (i) (hi : i ∈ K) : ∃ v ∈ U, G.Adj i v := by
    have hy := ky hi
    rw [eq] at hy
    obtain ⟨_,v,hv,e⟩ := mem_within.mp hy
    exact ⟨v,hv,e.symm⟩
  have routes := tree.cross_routes (X := Y) D (hd.mono_right sdiff_subset)
    (fun x hx y hy => ind x (rem.letters hx) y (rem.letters hy)) (.inr sdiff_subset)
  have cover := from_routes D routes sep unique key sum touch
  have union : K ∪ (U ∪ (Y \ K)) = Y ∪ U := by
    rw [union_comm U,← union_assoc,union_sdiff_of_subset ky]
  rw [union] at cover
  exact ⟨Y,U,ky,rem,card,cover⟩

end
end KitaevTours.Surplus.Exposure
