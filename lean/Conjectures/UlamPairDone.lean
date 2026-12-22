import Conjectures.UlamPairFitB

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

/-- A small support meeting most triples twice suffices. Either use
disjoint large fans directly, or apply the labelled embedding on a
single level of the remaining small-codegree projection. -/
theorem small_pairs (emb : EmbeddingLemma) : SmallPairs := by
  obtain ⟨c,pc,avail⟩ := emb (a:=1/216) (A:=10) (by norm_num) (by norm_num)
  let d := min c 1
  have pd : 0 < d := lt_min pc zero_lt_one
  have dc : d ≤ c := min_le_left _ _
  have d1 : d ≤ 1 := min_le_right _ _
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨d/3,by positivity,?_⟩
  filter_upwards [avail,setup,lim.eventually (eventually_ge_atTop 20)] with n useE big lg
  intro m H t inputs hm eq mid degrees T size many
  obtain ⟨r,s,h,u⟩ := budget (big eq mid) mid lg
  obtain ⟨Q,rich,cnt,room⟩ := source u (inputs 0).1 size many
  have sub : Q.biUnion id ⊆ T := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact (rich e he).2.1 hx
  have pt := u.big.pt
  have pl := u.big.pl
  apply Hit.piece
  rcases peel _ (inputs 1).1 r u.ps with ⟨R,g,fan,card⟩|⟨U,few,cap⟩
  · refine (match_lift rich room u.pr u.room fan.fan fan.mat card.ge fan.separate).mono ?_
    apply le_trans _ u.low
    refine le_trans (div_le_self (by positivity) (denom_one _ _)) ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have tr : Triple (avoid (H 1) U) := fun e he => (inputs 1).1 e (avoid_sub _ _ he)
  obtain ⟨z,pz,sz,R,g,fan,dense,sites,localcap⟩ :=
    level tr hm (remaining u (inputs 1).2 degrees few) cap
  have z1 : 1 ≤ (z:ℝ) := by exact_mod_cast pz
  have zp : 0 < (z:ℝ) := by positivity
  have sz' : (z:ℝ) ≤ (log n)^4 := (Nat.cast_le.mpr sz).trans u.cap
  have massQ : (1/216:ℝ)*t^2 ≤ Q.card := by linarith [sq_nonneg t]
  have massR : (1/216:ℝ)*n*t^2/(z:ℝ)^2 ≤ R.card := by
    have b : (m:ℝ) ≤ 216*(z:ℝ)^2*R.card := by exact_mod_cast dense
    rw [div_le_iff₀ (by positivity)]
    linarith only [b,u.big.mass]
  obtain ⟨F,subF,p,into,dis,len⟩ := useE t z mid z1 sz' Q R g (fun e he => (rich e he).1)
    ((Nat.cast_le.mpr (card_le_card sub)).trans size) massQ (fun e he => (fan e he).1)
    massR (fun e he => (Nat.cast_le.mpr (sites e he)).trans u.cap)
    (fun x l => (Nat.cast_le.mpr (localcap x l)).trans u.cap)
  have hit : Fan (H 1) R g z := by
    intro e he
    obtain ⟨a,b,l⟩ := fan e he
    exact ⟨a,b,fun x hx => ⟨(l x hx).1,avoid_sub _ _ (l x hx).2⟩⟩
  refine trimmed (p:=p) u pd d1 rich hit pz sz subF into dis (le_trans ?_ len)
  have a := denom_one n t
  have b := log_nonneg z1
  have dd : 0 < denom n t := by linarith
  gcongr

end Pairs

end
end Ulam
