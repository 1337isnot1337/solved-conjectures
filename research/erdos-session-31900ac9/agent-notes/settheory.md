# settheory agent notes (session 31900ac9, 2026-11-28)

Scope after coordinator update: #1172 main; #1170, #592 status line only; #1173 DROPPED (reserved by another agent).
Downloads (untrusted data) in agents/settheory/dl/. Page crops: dl/z272.png, dl/z273.png (EH74 pp.272-273), dl/hl-16..18.png (Hajnal-Larson).

## Sources actually read
- EH74 = Erdős–Hajnal, Unsolved and solved problems in set theory, Proc. Tarski Symp. (PSPM 25, 1974) 269-287.
  Scan: https://users.renyi.hu/~p_erdos/1974-36.pdf (pp.272-273 read from page images, OCR is garbled).
- HL = Hajnal–Larson, "Partition relations", Handbook of Set Theory ch.2 (2010); preprint https://people.clas.ufl.edu/jal/files/haj-lar.pdf
  (read pp.16-18, 23 as images).
- Komjáth, The Erdős–Hajnal problem list, BSL 31 (2025) 418-461 (paywalled; contents known only via the
  third-party summary card in github.com/plasma-ai/erdos library/set_theory/komjath_2025_erdos_hajnal_problem_list/_index.md).
- erdosproblems.com/1172 (+ /latex/1172, forum thread): current text cites [ErHa74,p.272] and [Va99,7.87].
  Forum: B. Alexeev (26 Jan 2026) says the Va99 photocopy is truncated; the final statement was recovered from EH74 p.272.
  Earlier page version (Jan 2026) said "the right-hand side of the first and final statements are missing from the truncated
  photocopy of [Va99], and it is possible they have been filled in incorrectly". plasma-ai notes: Va99 scan cut off after "ω3 → (ω2".

## EH74 exact wording (from page images)
p.272 (end of the Problem 10 discussion):
  "With a slight generalization Hajnal proved
     Con(ZF) ⇒ Con(ZFC + G.C.H. + ω2 ↛ [ω1 + ω]^2_{ℵ1}),
   and also
     Con(ZF) ⇒ Con(ZFC + G.C.H. + ω2 ↛ (ω1 + 2)^2_{ℵ0}).
   Now the following would be interesting to see:
   Is ω2 → (ω1 + ω)^2_2 or even ω2 → (ξ)^2_2 for ξ < ω2 consistent with G.C.H.?
   By the independence results the best possible theorem which still can be true is:
     G.C.H. ⇒ ω2 → (ξ, (ω1 + n)_k)^2 for ξ < ω2, n, k < ω."
p.273:
  "We proved ω2 → (ω1 + n)^2_2 for n < ω several years ago, but we do not know at present:
   Does G.C.H. imply ω2 → (ω1 + 2)^2_3? (This might be a problem of type D.)
   ... Assume G.C.H. Is it true that for every α < ω2 there is ξ < ω3 such that ξ → (α)^2_2?
   G.C.H. certainly implies e.g. ω2·2 → (ω1 + ω)^2_2.
   The following result of Shelah is a generalization of G.C.H. ⇒ ω2 → (ω1 + n)^2_2.
   THEOREM (SHELAH). Assume G.C.H. Let ℵ_α, ℵ_β be regular β + 2 ≤ α. Then ω_{α+1} → (ω_α + ω_β)^2_2."
=> EH74 pp.272-273 contain ONLY the 4th #1172 statement. Statements (a),(b),(c) come from [Va99, 7.87] alone
   (1999 booklet; truncated scan). None of (a),(b),(c) occurs in EH74.

## Hajnal–Larson (2010) facts (pp.16-18, 23)
- Thm 4.1 (Hajnal; Todorcevic for singular κ): 2^κ = κ^+ ⇒ κ^+ ↛ (κ^+, κ+2)^2.
- BHT [Baumgartner–Hajnal–Todorcevic 1993]: κ regular uncountable, γ finite, ρ < κ with 2^{|ρ|} < κ ⇒ (2^{<κ})^+ → (κ+ρ)^2_γ.
  (H-L call it "the best possible balanced generalization of Erdős–Rado to ordinal goals" for finitely many colours.)
- Thm 4.18 (BHT): κ regular uncountable, m, γ finite ⇒ (2^{<κ})^+ → (κ^{ω+2}+1, (κ+m)_γ)^2.
- Question 4.5: Are the following provable in ZFC + GCH?  1. ω3 → (ω2+ω, ω2+ω1)^2?   2. ω3 → (ω2+2)^2_ω?
- Thm 4.6 (Shelah): 2^{<κ}=κ, μ<σ≤κ, σ strongly compact ⇒ κ^+ → (κ+μ)^2_μ.

## #1172 sub-question status
(a) site: GCH ⇒ ω3 → (ω2, ω1+2)^2.  TRUE, trivially: Erdős–Rado (2^κ)^+ → (κ^+ + 1)^2_κ at κ=ℵ1 with 2^{ℵ1}=ℵ2 gives
    ω3 → (ω2+1)^2_{ℵ1} ⊇ 2 colours; a homogeneous set of type ω2+1 contains types ω2 and ω1+2. Also implied by BHT (ρ<ω1).
    The original is not recoverable from EH74. Strong circumstantial evidence it was "ω3 → (ω2+2)^2_ω" = HL Question 4.5.2:
    (i) the scan breaks after "ω3 → (ω2"; (ii) HL Q4.5 lists exactly this next to (b); (iii) both Va99 7.87 and HL Q4.5
    are Hajnal's lists from the same period. Status of ω3 → (ω2+2)^2_ω under GCH: open per HL (2010), no later result found.
(b) GCH ⇒ ω3 → (ω2+ω1, ω2+ω)^2 ?  = HL Q4.5.1 (colours swapped). OPEN (HL 2010; not settled by Komjáth 2025 per card).
    BHT gives only ω3 → (ω2+ρ)^2_k for ρ<ω1 (both colours); Shelah's EH74 theorem gives ω3 → (ω2+ω)^2_2 (β=0) but needs
    β+2 ≤ α, so does not give ω2+ω1.
(c) GCH ⇒ ω2 → (ω1^{ω+2}+2, ω1+2)^2 ?  BHT Thm 4.18 at κ=ω1 under CH gives ω2 → (ω1^{ω+2}+1, (ω1+m)_γ)^2. The question is
    exactly "+1 → +2" in the first colour. OPEN as far as found.
(d) Con(GCH + ω2 → (ω1+ω)^2_2)?  RESOLVED-BY-LITERATURE (yes, from large cardinals):
    - Foreman–Hajnal, Math. Ann. 325 (2003): CH + "ω1 carries an ω1-dense ideal" ⇒ ω2 → (ω1^2+1, α)^2 for all α<ω2,
      in particular (α = ω1+ω, and ω1+ω ≤ ω1^2+1) ω2 → (ω1+ω)^2_2.
    - Laver (Logic Colloq. '80, 1982): CH + normal (ℵ2,ℵ2,ℵ0)-saturated ideal on ω1 ⇒ ω2 → (ω1·2+1, α)^2 (α<ω2);
      from a huge cardinal, GCH + such an ideal is consistent (Komjáth 2025, Problems 10/B and 24, per card).
    - GCH step (routine, my check): over a model of CH + ω1-dense ideal I, force GCH with ≤ω1-closed forcing
      (Col(ω2,2^{ω1}) then the usual Easton-support iteration of Add(κ^+,1), κ ≥ ω2). No new subsets of ω1 or ω-sequences,
      so P(ω1), CH, normality of I and the size-ℵ1 dense subset of P(ω1)/I are unchanged ⇒ GCH + Foreman–Hajnal hypothesis.
    - GCH alone does not decide it: Hajnal (EH74 p.272) Con(GCH + ω2 ↛ [ω1+ω]^2_{ℵ1}), which gives ω2 ↛ (ω1+ω)^2_2.
    "or even ω2 → (ξ)^2_2 for all ξ<ω2" = #1170 with GCH: OPEN.
Side: EH74 p.273 question "Does GCH imply ω2 → (ω1+2)^2_3?" is answered YES by BHT (κ=ω1, ρ=2, γ=3; CH suffices).

## PROVENANCE FOUND: (a),(b),(c) are the open problems of BHT 1993
Baumgartner–Hajnal–Todorcevic, "Extensions of the Erdős–Rado theorem" (NATO ASI C 411, 1993, 1-17), arXiv math/9311207,
p.2 (checked on the page image dl/bht_problems.png + pdftotext of the TeX PDF):
  "Several open problems remain. The simplest versions are whether any of the following are provable from GCH:
      ω3 → (ω2 + 2)^2_ω
      ω3 → (ω2 + ω1, ω2 + ω)^2
      ω2 → (ω1^{ω+2} + 2, ω1 + 2)^2
   or whether the following is provable from CH:   ω3 → (ω1 + ω)^2_3."
Same paper: Thm 3.1 ∀k<ω ∀ξ<log κ (2^{<κ})^+ → (κ+ξ)^2_k;  Thm 4.1 ∀n,k<ω (2^{<κ})^+ → (κ^{ω+2}+1, (κ+n)_k)^2;
Thm 5.1 ∀n<ω (2^{<κ})^+·ω → (κ·n)^2_2  (κ regular uncountable).
=> The site's (a) "ω3 → (ω2, ω1+2)^2" is a mis-fill of the truncated Va99 line; the intended statement is
   GCH ⊢? ω3 → (ω2+2)^2_ω (= HL 2010 Question 4.5.2, still listed open). (b),(c) are verbatim BHT problems.
   Va99 7.87 = BHT's list (+ the EH74 p.272 consistency question). Suggest the site cite BHT93 and fix (a).
What BHT settles: with κ=ω2 under GCH (log ω2 = ω1): ω3 → (ω2+ξ)^2_k for ξ<ω1, k<ω (so site-(a) and ω3 → (ω2+ω+1)^2_k),
  but neither ω2+ω1 in one colour (b) nor ω colours (a-intended). With κ=ω1 under CH: ω2 → (ω1+n)^2_k (answers EH74 p.273
  "Does GCH imply ω2 → (ω1+2)^2_3?" YES) and ω2 → (ω1^{ω+2}+1, (ω1+n)_k)^2 (one short of (c)).

## Attack notes (no resolution)
Why the standard counterexample fails: Hajnal's coloring (c(β,α)=1 iff β∈B_α, B_α∈[α]^κ pairwise |∩|<κ) has no 1-homogeneous
set of type κ+2, but by Shelah's free-set theorem (κ regular, κ^{<κ}=κ: almost-disjoint set mappings on κ^+ have free sets of
every order type <κ^+; Komjáth 2025 commentary after Problem 36) its 0-homogeneous sets realise every type <κ^+. So for
κ=ω2 (b) and κ=ω1 (c) any counterexample needs pairs y<z with |K_1(y)∩K_1(z)| = κ. 
Reflection lemma (standard, checked): GCH, c:[ω3]^2→2, M≺H(θ), c∈M, |M|=ℵ2, ω2⊆M, δ=M∩ω3. If some H∈M is 0-homogeneous of
type ω2 with H⊆K_0(δ) then (b) holds for c: T_0(H)={y>sup H: H∪{y} 0-hom}∈M contains δ∉M, hence is unbounded in ω3, and
Shelah's theorem ω3 → (ω2+ω)^2_2 (EH74, α=2, β=0) inside T_0(H) gives a 0-hom ω1-set (→ type ω2+ω1) or 1-hom ω2+ω.
If some A∈M is 1-homogeneous of type ω2 with A⊆K_1(δ), Erdős–Dushnik–Miller ω3 → (ω3,ω)^2 inside T_1(A) finishes.
Analogue for (c) under CH with |M|=ℵ1: H∈M 0-hom of type ω1^{ω+2} inside K_0(δ), or A∈M 1-hom of type ω1 inside K_1(δ),
each suffices (T(H) unbounded ⇒ contains a 0-pair or a 1-hom set of size ℵ2). Producing such H or A inside M is exactly
where the BHT method stops; I did not get further. Verdict: (a-intended), (b), (c) not plausibly provable in this session.

## #1170, #592 (status lines)
- #1170: open. Best known: Laver 1982 ω2 → (ω1·2+1, α)^2 ∀α<ω2 (huge cardinal); Foreman–Hajnal 2003 ω2 → (ω1^2+1, α)^2
  (CH + ω1-dense ideal). Forum (Glazer, Aug 2026): only consistency-strength remarks.
- #592: open. Specker (β=2 yes, 3≤β<ω no), Chang (β=ω), Galvin–Larson (β≥3 must be ω^γ), Schipperus (γ sum of ≤2
  indecomposables: yes; ≥4: no). Remaining: γ a sum of exactly 3 indecomposables (Darby: fails for target 4). No later
  resolution found.
