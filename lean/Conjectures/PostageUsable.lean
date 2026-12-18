import Conjectures.PostageMarks
import Conjectures.PostageTensor

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

open scoped Classical in
def usable (T : Type) [Fintype T] [DecidableEq T] (h n : ℕ) := univ.filter (Good (T:=T) (h:=h) (n:=n))

theorem good_iff : x ∈ usable T h n ↔ Good x := by simp [usable]

theorem tail_size :
    Fintype.card (Digit T n) = n * Fintype.card (Tail T n) := by
  rw [← Fintype.card_congr (join T n),Fintype.card_prod,Fintype.card_fin]

theorem usable_bound :
    Fintype.card (Digit T n)^h ≤ (usable T h n).card +
      h^2 * n^(h-1) * Fintype.card (Tail T n)^h := by
  classical
  let bad := univ.filter (fun x : Word h T n => ¬Good x)
  let s := univ.filter (fun x : Fin h → Fin n => ¬Function.Injective x)
  let d (x : Word h T n) : (Fin h → Fin n) × (Fin h → Tail T n) :=
    (fun i => x i none,fun i t => x i (some t))
  have hi : Function.Injective d := by
    intro f g hfg
    funext i t
    obtain ⟨h0,h1⟩ := Prod.mk.inj hfg
    cases t with
    | none => exact congrFun h0 i
    | some t => exact congrFun (congrFun h1 i) t
  have hs : bad.image d ⊆ s ×ˢ univ := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩,mem_univ _⟩
  have hh := card_le_card hs
  rw [card_image_of_injective _ hi,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] at hh
  have hc : (usable T h n).card + bad.card = Fintype.card (Digit T n)^h := by
    unfold usable bad
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fun,Fintype.card_fin]
  refine hc.symm.le.trans (Nat.add_le_add_left (hh.trans (Nat.mul_le_mul_right _ ?_)) _)
  simpa only [Fintype.card_fin] using collision_bound h (Fin n)

theorem plenty {Q : ℕ} (hh : 0 < h) (hn : (Q+1)*h^2 ≤ n) :
    Q*Fintype.card (Digit T n)^h ≤ (Q+1)*(usable T h n).card := by
  have hm := usable_bound (T:=T) (n:=n) (h:=h)
  have hu := Nat.mul_le_mul_left (Q+1) hm
  have hs : (Q+1)*(h^2*n^(h-1)*Fintype.card (Tail T n)^h) ≤ Fintype.card (Digit T n)^h := by
    rw [tail_size,mul_pow,← mul_assoc,← mul_assoc]
    have hb : n^h = n*n^(h-1) := by rw [← pow_succ',Nat.sub_add_cancel hh]
    rw [hb]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
  rw [Nat.add_mul,one_mul] at hu
  nlinarith

end
end Postage.Signed
