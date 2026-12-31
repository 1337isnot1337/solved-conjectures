#!/usr/bin/env bash
# From lean/ run lake env bash ../research/bks-tableau-unimodality/verify_hook_audit.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(HookAudit HookWords HookFamilies HookSporadic
         HookRectangles HookRows HookCells HookLimits
         HookDeterminant HookRecurrence HookProduct HookSign
         HookSeries HookRays HookTails HookThin
         HookCubic HookEstimate HookFiveSign HookFive
         HookQuartic HookBounds HookSixSign HookSix)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import HookWords
import HookFamilies
import HookSporadic
import HookRectangles
import HookRows
import HookCells
import HookLimits
import HookSign
import HookSix
open HookAudit Finset

example {ns ds : List ℕ} {D : ℕ} {B : ℤ} {a b f : ℕ → ℤ}
    (run : Passes (2 * B) (D / 2) ns ds a b)
    (eqn : factors ds (diff 1 f) = factors ns a)
    (sym : ∀ k ≤ D, f k = f (D - k)) (nonneg : ∀ k ≤ D, 0 ≤ f k)
    (bound : ∑ k ∈ range (D + 1), f k < B) :
    (∃ t ≤ D, (∀ k, 1 ≤ k → k ≤ t → f (k - 1) ≤ f k) ∧
      ∀ k, t < k → k ≤ D → f k ≤ f (k - 1)) ↔
      ∀ k, 1 ≤ k → k ≤ D / 2 → ¬B ≤ b k % (2 * B) :=
  sign_test run eqn sym nonneg bound

example (s : List Step) {D : ℕ} {B : ℤ} {f : Seq} {N H : List ℕ}
    (formula : factors H f = factors N start)
    (pos : ∀ i ∈ H, 0 < i) (book : Matches (D/2) N H s)
    (sym : ∀ k ≤ D, f k = f (D - k)) (nonneg : ∀ k ≤ D, 0 ≤ f k)
    (bound : ∑ k ∈ range (D + 1), f k < B) :
    Unimodal D f ↔ dips B D s = [] :=
  dips_empty s formula pos book sym nonneg bound

example (ps : List (ℤ × ℤ)) (h : legal ps) :
    (words true ps 0).1 ≡ pack Prod.fst ps - pack Prod.snd ps [ZMOD base ^ ps.length] := by
  simpa [signed, sub_eq_add_neg] using words_mod true ps h

open HookAudit.Families in
example (t : ℕ) (f : Seq)
    (eqn : factors [1,4,3,2] f = factors [2*t+3,2*t+8,2*t+9,2*t+10] start)
    (fin : HookAudit.Families.Polynomial f) :
    diff 1 f (4*t+9) = -1 ∧ ¬ Unimodal (8*t+20) f :=
  four t f eqn fin

open HookAudit.Rows HookAudit.Sporadic in
example (t : ℕ) (a : List ℕ)
    (h : a ∈ [[2*t+4,2,0,0], [2*t+6,4,0,0], [2*t+2,2,1,1], [t+6,2,2,0]]) :
    ¬Unimodal (limit a) (coefficients a) ∧ ¬Unimodal (limit a) (columnCoefficients a) :=
  listed.2.1 t a h

example {h w : ℕ} (h₂ : 2 ≤ h) (w₂ : 2 ≤ w) :
    ¬Unimodal (∑ j : Fin (h*w), j.val) (Rect.distribution h w) :=
  Rows.listed.1 h w h₂ w₂

open HookAudit.Sporadic in
example (a : List ℕ) (h : a ∈ orientations) :
    ¬Unimodal (a.sum * (a.sum - 1) / 2)
      (fun i => (((tableaux a.sum a).map (maj 0)).count i : ℤ)) :=
  nonunimodal a h

open HookAudit.Sporadic HookAudit.Cells in
example {b : List ℕ} (h : b ∈ orientations) :
    ¬Unimodal (limit b) (distribution (diagram b)) :=
  exceptions.2.2 b h

open HookAudit.Sporadic HookAudit.Cells in
example (t : ℕ) (b : List ℕ)
    (h : b ∈ [[2*t+4,2,0,0], [2*t+6,4,0,0], [2*t+2,2,1,1], [t+6,2,2,0]]) :
    ¬Unimodal (limit b) (distribution (diagram b)) ∧
    ¬Unimodal (limit b) (distribution (transposed (diagram b))) :=
  exceptions.2.1 t b h

open HookAudit.Rows HookAudit.Limits in
example {a : List ℕ} {e : ℕ} (p : a.Pairwise (· ≥ ·)) (kind : Limits.Range a e)
    (H N : List ℕ) (D s : ℕ)
    (formula : factors H (shifted a s) = factors N start)
    (hn : ∀ i ∈ N, 0 < i) (hh : ∀ i ∈ H, 0 < i)
    (len : H.length = N.length) (deg : N.sum = D + H.sum) :
    Unimodal D (fun i => HookAudit.Sporadic.coefficients a (i+s)) ↔
      dips (2^e) D (schedule N H (D/2)) = [] :=
  Limits.audit p kind H N D s formula hn hh len deg

open HookAudit.Limits HookAudit.Sporadic in
example (a : Shape) (p : a.Pairwise (· ≥ ·)) (h : a.sum ≤ 80) :
    (tableaux a.sum a).length < 2^255 := size_bound p (.small h)

open HookAudit.Limits HookAudit.Sporadic in
example (a : Shape) (p : a.Pairwise (· ≥ ·)) (h : a.sum ≤ 599) (l : (a.drop 1).sum ≤ 26) :
    (tableaux a.sum a).length < 2^255 := size_bound p (.longRow h l)

open HookAudit.Limits HookAudit.Sporadic in
example (a : Shape) (p : a.Pairwise (· ≥ ·)) (h : a.sum ≤ 339) (l : (a.drop 2).sum ≤ 4) :
    (tableaux a.sum a).length < 2^383 := size_bound p (.twoRows h l)

open HookAudit.Formula HookAudit.Cells in
example {a : List ℕ} (p : a.Pairwise (· ≥ ·)) :
    (∀ i < shift a, distribution (diagram a) i = 0) ∧
    factors (hooks a) (fun i => distribution (diagram a) (i+shift a)) =
      factors (numbers a.sum) start := by
  rw [original p]
  exact normalized (decreasing p)

open HookAudit.Formula HookAudit.Cells HookAudit.Sporadic in
example {a : List ℕ} {e : ℕ} (p : a.Pairwise (· ≥ ·)) (kind : Limits.Range a e) :
    Unimodal (limit a) (distribution (diagram a)) ↔
      dips (2^e) ((numbers a.sum).sum - (hooks a).sum)
        (Limits.schedule (numbers a.sum) (hooks a)
          (((numbers a.sum).sum - (hooks a).sum) / 2)) = [] :=
  Formula.check p kind

def isExceptional (L : ℕ) (t : List ℕ) :=
  (((L = 3 ∧ t = [3]) ∨ (t = [2,2] ∧ L ≠ 3 ∧ L ≠ 5) ∨
    (L%2 = 0 ∧ (t = [2] ∨ t = [4] ∨ t = [2,1,1]))) ∨
    ((t = [5] ∧ L ∈ [5,7,11,15]) ∨ (L = 3 ∧ (t = [3,2] ∨ t = [3,1,1])))) ∨
  ((t = [6] ∧ L ∈ [6,8,10,12,14,16,18,20,22]) ∨
  (t = [4,2] ∧ L ∈ [4]) ∨
  (t = [4,1,1] ∧ L ∈ [4]) ∨
  (t = [3,3] ∧ L ∈ [3,5,7]) ∨
  (t = [2,2,2] ∧ L ∈ [2,4]) ∨
  (t = [2,1,1,1,1] ∧ L ∈ [2,4,6]))

open HookAudit.Cells HookAudit.Sporadic in
example (L : ℕ) (lo : 1 ≤ L) (t : List ℕ) (small : t.sum ≤ 6) (pos : ∀ i ∈ t, 0 < i)
    (shape : (L::t).Pairwise (· ≥ ·)) :
    (Unimodal (limit (L :: t)) (distribution (diagram (L :: t))) ↔ ¬isExceptional L t) ∧
    (Unimodal (limit (L :: t)) (distribution (transposed (diagram (L :: t)))) ↔
      ¬isExceptional L t) :=
  Six.classification L lo t small pos shape
LEAN

awk '/^theorem / {print "#print axioms HookAudit." $2}' HookAudit.lean HookWords.lean >> Audit.lean
awk '/^theorem / {print "#print axioms HookAudit.Sporadic." $2}' HookSporadic.lean >> Audit.lean
awk '/^theorem / {print "#print axioms HookAudit.Families." $2}' HookFamilies.lean >> Audit.lean
awk '/^theorem / {print "#print axioms HookAudit.Rect." $2}' HookRectangles.lean >> Audit.lean
awk '/^theorem / {print "#print axioms HookAudit.Rows." $2}' HookRows.lean >> Audit.lean
awk '/^theorem / {print "#print axioms HookAudit.Cells." $2}' HookCells.lean >> Audit.lean
awk '/^theorem / {print "#print axioms HookAudit.Limits." $2}' HookLimits.lean >> Audit.lean
awk '/^theorem / {print "#print axioms HookAudit.Formula." $2}' HookDeterminant.lean HookRecurrence.lean HookProduct.lean HookSign.lean >> Audit.lean
awk '/^theorem / {print "#print axioms HookAudit.Thin." $2}' HookSeries.lean HookRays.lean HookTails.lean HookThin.lean >> Audit.lean
awk '/^theorem / {print "#print axioms HookAudit.Five." $2}' HookCubic.lean HookEstimate.lean HookFiveSign.lean HookFive.lean >> Audit.lean
awk '/^theorem / {print "#print axioms HookAudit.Six." $2}' HookQuartic.lean HookBounds.lean HookSixSign.lean HookSix.lean >> Audit.lean
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 156
lean -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
