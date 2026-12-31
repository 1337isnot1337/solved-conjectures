import WildColumnTable
import WildColumnFlip

/-! # At least 1188 surviving choices -/

namespace WildExchange.Pairs
open Finset Cyclic WildFour

def inClass (m : Point → Point) := ∃ r j t, m = partner r j t

def losses (m : Point → Point) :=
  univ.filter fun x : Choice =>
    mapTest template (fun p => (transform x).symm (m (transform x p)))

private def banned (r : Kind) (j : Layer) (t : Trial) (b : Bool) (h : Layer) :=
  univ.filter fun g => miss (asKind b r) (home b r j-h)
    (code h (rotate b t).2 t.1 g)

private theorem charge (a : Rates) (r : Kind) (j : Layer) (t : Trial) (b : Bool) (h : Layer) :
    (banned r j t b h).card ≤ rate (asKind b r) (home b r j-h)*2 := by
  let E := (univ : Finset Bool) ×ˢ errors (asKind b r) (home b r j-h)
  have upper : E.card ≤ rate (asKind b r) (home b r j-h)*2 := by
    rw [mul_comm]
    simpa only [E,card_product,card_univ,Fintype.card_bool] using
      Nat.mul_le_mul_left 2 (a (asKind b r) (home b r j-h))
  refine le_trans ?_ upper
  apply card_le_card_of_injOn (signedCode h (rotate b t).2 t.1)
  · exact fun x hx => mem_product.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hx).2⟩⟩
  exact (injective h _ _).injOn

private theorem price (r : Kind) (j : Layer) :
    ∑ b : Bool, ∑ h : Layer, rate (asKind b r) (home b r j-h)*2 ≤ 2384 := by
  simp only [Fintype.sum_bool,Fin.sum_univ_three]
  revert j
  cases r <;> decide +kernel

private theorem limit (a : Rates) {m} (hm : inClass m) :
    (losses m).card ≤ 2384 := by
  obtain ⟨r,j,t,rfl⟩ := hm
  let Q (b : Bool) (h : Layer) :=
    (banned r j t b h).image fun g => (b,h,g)
  have cap (b h) : (Q b h).card ≤ rate (asKind b r) (home b r j-h)*2 :=
    card_image_le.trans (charge a r j t b h)
  have subset : losses (partner r j t) ⊆ univ.biUnion (fun b => univ.biUnion (Q b)) := by
    rintro ⟨b,h,g⟩ hg
    have badMap := (mem_filter.mp hg).2
    refine mem_biUnion.mpr ⟨b,mem_univ _,mem_biUnion.mpr ⟨h,mem_univ _,?_⟩⟩
    refine mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    let N := fun p => (face b).symm (partner r j t (face b p))
    change mapTest template (fun p => (rename h g).symm (N (rename h g p))) = true at badMap
    unfold N at badMap
    have eq : (fun p => (rename h g).symm
        ((face b).symm (partner r j t (face b (rename h g p))))) =
        partner (asKind b r) (home b r j-h) (code h (rotate b t).2 t.1 g) := by
      have mid := flip_partner b r j t
      exact (congrArg (fun n : Point → Point => fun p =>
        (rename h g).symm (n (rename h g p))) mid).trans (partner_pull _ _ _ _ _)
    rw [eq] at badMap
    exact badMap
  exact (card_le_card subset).trans (card_biUnion_le.trans ((sum_le_sum fun b _ =>
    card_biUnion_le.trans (sum_le_sum fun h _ => cap b h)).trans (price r j)))

variable {C : Type*} [Fintype C] (F : Factorization Point C)

def covered := ∀ c, inClass (F.mate c)
def available : Finset Choice := univ \ univ.biUnion fun c => losses (F.mate c)

theorem supply (a : Rates) (nc : Fintype.card C = 33) (ok : covered F) :
    1188 ≤ (available F).card := by
  have c : (univ.biUnion fun x => losses (F.mate x)).card ≤ 78672 := calc
    _ ≤ ∑ _x : C, 2384 := card_biUnion_le.trans (sum_le_sum fun i _ => limit a (ok i))
    _ = 78672 := by simp [nc]
  have eq := card_sdiff_add_card_eq_card
    (subset_univ (univ.biUnion fun x => losses (F.mate x)))
  have size : (univ : Finset Choice).card = 79860 := by
    simp [Choice,Change,Vector3,Layer,Block]
  unfold available
  omega

theorem win {x} (chosen : x ∈ available F) : bad F (applyAt x) = ∅ := by
  refine eq_empty_of_forall_notMem fun c fail => ?_
  have badMap := (mapTest_iff F c template (transform x)).mpr ((mem_bad _ _ _).mp fail)
  exact (mem_sdiff.mp chosen).2 (mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr
    ⟨mem_univ _,badMap⟩⟩)

end WildExchange.Pairs
