# Erdős #1218: literature notes (2026-11-28)

Tags used below: **[read]** means I read the primary text myself (page images of the scan, not only the OCR layer). **[inferred]** means it is my reading or reconstruction and is not stated in a source.

Public scans used (journal page n of EHR 1965 is PDF page n−92):
- EHR 1965: https://users.renyi.hu/~p_erdos/1965-14.pdf
- Erdős–Hajnal 1971: https://users.renyi.hu/~p_erdos/1971-28.pdf
- Erdős–Hajnal 1974: https://users.renyi.hu/~p_erdos/1974-36.pdf
- Hajnal–Larson, Handbook of Set Theory chapter: https://people.clas.ufl.edu/jal/files/haj-lar.pdf
- Forum pages: https://www.erdosproblems.com/forum/thread/1218 and https://www.erdosproblems.com/forum/thread/1218/proof-claims

The OCR text layers garble all mathematics. Every formula below was read from page images.

## 1. erdosproblems.com [read]

- **Page** https://www.erdosproblems.com/1218 (last edited 07 Sep 2026). It states: assume GCH and let β=ω_{ω+1}. Is ℵ_{β+1} ↛ (ℵ_β,4,…,4)^3, with countably many 4s? Sources given: [EHR65 p.131], [ErHa71 p.20], [Ko25b p.2]. It quotes the EHR conjecture ℵ_{β+1} ↛ (ℵ_β,(4)_{ℵ_cr(β)})^3 whenever β>cf(β)>cf(β)∸1>cr(β). Status in the teorth yaml: open (2026-09-12). "Additional thanks to: Eric Li."
- **History** https://www.erdosproblems.com/history/1218. The old version was λ ↛ (λ,4,…,4)^3, with λ=ℵ_{ω_{ω+1}+1} in both places. It was corrected on 2026-09-07.
- **Forum** https://www.erdosproblems.com/forum/thread/1218. It holds one comment, by Eric Li, 03:01 on 03 Sep 2026, summarised:
  - The page had a transcription error.
  - EH71 p.20 Problem 1 reads ℵ_{ω_{ω+1}+1} ↛ (ℵ_{ω_{ω+1}},(4)_{ℵ0})^3, which is EHR65 p.131 Problem 2.
  - With λ in both places the statement is EHR65 Cor. 13 (p.138), proved by the Sierpiński/lexicographic colouring (colour 1 when the ≺-middle point is lex-above both others).
  - That colouring has colour-0 sets of size κ, by κ→(κ,ω)^2.
  - The existing claim proves only the typo version.
  - The site notes: "(The site has been updated to address this comment.)" Posting is suspended.
- **Proof claims** https://www.erdosproblems.com/forum/thread/1218/proof-claims. There is one claim, by Yanyang Li ("using GPT 5.6 Sol"), submitted 2026-09-02 (Google Drive PDF). It proves λ ↛ (λ,4,4)^3 by the lexicographic/well-order colouring.
  - The claim's only comment (https://www.erdosproblems.com/forum/proof-claims/238/comments) is by Thomas Bloom, 08 Sep 2026: "This claims a proof to the earlier version of the problem, which contained a typo, and which already follows from the 1965 work of Erdős, Hajnal, and Rado … I have updated the problem statement to the correct (harder) version."

## 2. EHR65 notation [read]

Source: Erdős–Hajnal–Rado, Acta Math. Acad. Sci. Hungar. 16 (1965) 93–196, https://users.renyi.hu/~p_erdos/1965-14.pdf. Results marked (∗) use GCH.

- **Cofinality and predecessor.** a′ = cf(a), defined only for infinite a (p.96). If a=ℵ_α then a′=ℵ_{cf(α)}, using Tarski's cf on indices; a^- is the cardinal predecessor (α∸1). So "b=b′" means "b is infinite regular".
- **Critical number** (p.130, §15.1): cr(β)=cf(cf(β)∸1), i.e. ℵ_{cr(β)} = b′^{-′} for b=ℵ_β.
  - For β=ω_{ω+1}: cf(β)=ω+1, cf(β)∸1=ω, cr(β)=0.
  - The condition (6) β>cf(β)>cf(β)∸1>cr(β) means: ℵ_β is singular and cf ℵ_β is the successor of a singular cardinal.
- **Homogeneous sizes.** [I]_r is the set of cardinals |X| with [X]^r ⊆ I. So "b ∉ [I]_r" means I has no homogeneous set of size b.
- **The vector space V(α)** (§11, p.115): V(α) = ^{ω_α}2, with lexicographic order < and a well-order ≺.
  - xy = δ(x,y) = min{ν : x_ν≠y_ν}.
  - δ′(x_0,…,x_{r−1}) = {x_ϱx_{ϱ+1} : ϱ<r−1} is the set of consecutive splitting points; δ(x_0,…) is the same as a vector.
  - 11.5(i): a lex-well-ordered or lex-conversely-well-ordered subset of V(α) has size ≤ℵ_α.
- **The product space V′(α)** (§11.3) is defined for singular ℵ_α: V′(α) = {x : x_ν<ω_{α_ν} for ν<ω_{cf α}}. Under GCH |V′(α)| = ℵ_{α+1}.
- **Shapes K** (§13.2, p.118): η(x,y)=0 if x<y (lex agrees with ≺), else 1.
  - K_{k_0…k_{s−1}} is the set of r-sets whose η-vector contains the block (k_0…).
  - K = K_{0…0}+K_{1…1} is the set of lex-monotone r-sets.
  - For r=3, K_{01} means x_0<x_1>x_2 (lex), and K_{10} means x_0>x_1<x_2.
- **Shapes P** (§13.4, p.119): ξ(δ_0,δ_1)=0 if δ_0<δ_1, else 1.
  - P_{k…} is the set of sets in K whose ξ-vector of splitting points contains the block.
  - P = P_{0…0}+P_{1…1}: monotone, with monotone splitting points.
- **13.5(a),(b):** a set X with [X]^r⊆K_{01}, or with [X]^r⊆K_{10}, has |X|<r+1. So K_{01} and K_{10} have no homogeneous (r+1)-sets.

## 3. Negative stepping-up lemmas, §14 (pp.124–128) [read]

Common setup ("define α,n,S,I*_ν as in the proof of Lemma 5A"):
- a=ℵ_α, n=ω_α, S=[0,n).
- [S]^{r−1}=Σ′(ν<m) I*_ν with b_ν ∉ [I*_ν]_{r−1}. This is the hypothesis a ↛ (b_ν)^{r−1}_{ν<m}.
- Î_ν = P_{0…0}{{x_0…x_{r−1}}_≺ : δ′(x_0…x_{r−1}) ∈ I*_ν}.

In EHR's notation b_0,…,b̂_m means (b_ν)_{ν<m}.

**Lemma 5A.** Let a≥ℵ0, and let b_0,…,b̂_m be cardinals such that
(A) r≥3; there are μ<ν<m such that b_μ, b_ν≥ℵ0, and at least one of b_μ, b_ν is regular.
Let a ↛ (b_ν)^{r−1}_{ν<m}. Then 2^a ↛ (b_ν+1)^r_{ν<m}.

Proof of Lemma 5A:
- WLOG b_0=b′_0 (regular infinite) and b_1≥ℵ0.
- Colouring: [V]^r=Σ′I_ν with I_1=K_{01}+Î_1 and I_ν=Î_ν for 2≤ν<m. Everything else (Î_0, K_{10}, monotone sets with non-increasing splitting points) is in I_0.
- I_0-homogeneous X of size b_0: X misses K_{01}. By 13.7(a) a same-size X′ is K_{t,t}. By 13.8 and **b_0=b′_0** a same-size X″ is P_{0…0}, so it lies in P_{0…0}I_0.
- I_1-homogeneous Y of size b_1: Y misses K_{10}. By 13.7(b) (b_1 infinite) a same-size Y′⊆K, so it lies in P_{0…0}I_1.
- (5) If [X]^r⊆P_{0…0}I_ν then |X|<b_ν+1. Write X={x_0…x̂_k}_≺ and D={x_κx_{κ+1}}. Then D is increasing and |D|=|k∸1|. Every (r−1)-subset E of D equals δ′ of an r-subset of X (13.14), so E∈I*_ν. Hence |k∸1|=|D|<b_ν and |X|<b_ν+1.

**Lemma 5B.** a≥ℵ0, m≥2. (B) r≥4; there is ν<m with b_ν=b′_ν. Same conclusion. (Colour change: I_1=K_{010}+Î_1.) Remark: for r≥4, 5A follows from 5B.

**Lemma 5C.** a≥ℵ0, m≥2. (C) r≥5; there is ν<m with b_ν≥ℵ0. Same conclusion. (I_1=K_{010}+P_{010}+Î_1.)

**Lemma 5D.** r≥4, a≥ℵ0, c_r=2^{r−1}+2^{r−2}−4. a ↛ (b_ν)^{r−1}_{ν<m} implies 2^a ↛ ((r+1)_{c_r},(b_ν+1)_{ν<m})^r. The c_r extra colours take all non-K shapes and K−P shapes; 13.6(b) is needed.

**Lemma 5D′ / Corollary.** If r≥4, m≥2 and a,b_ν≥ℵ0, then a ↛ (b_ν)^{r−1} implies 2^a ↛ (b_ν)^r.

**Lemma 5E.** a≥ℵ0, m≥1, b_ν=b′_ν for at least one ν. a ↛ (b_ν)^2_{ν<m} implies 2^a ↛ (4,(b_ν+1)_{ν<m})^3.
- Colouring: I=K_{01} (no 4-set by 13.5(a)); I_ν=Î_ν for 1≤ν<m; I_0 is the rest, including K_{10}. Here b_0 is regular, as in 5A.

**Lemma 5F.** a≥ℵ0 and a ↛ (b_ν)^2_{ν<m}. Then 2^a ↛ (4,4,(b_ν+1)_{ν<m2})^3, where the subscript is the ordinal m·2: every b_ν+1 appears twice.
- Colouring: I_t=K_{t,1−t} for t<2, and I_{tν}=P_t{{x,y,z}_≺ : δ′(x,y,z)∈I*_ν}. Here [V]^3=K_{01}+′K_{10}+′K=P_0+′P_1.
- Remark (p.128, verbatim): "This result is an analogue of Lemma 5D for the case r=3, where c_r=2. In this case, however, we cannot prove the stronger statement 2^a ↛ (4,4,(b_ν+1)_{ν<m})^3, which would formally be the case r=3 of Lemma 5D, since we needed 13.6(b), and this latter proposition is false for r=3."

**Theorems 11 and 12, Corollary 5, Corollary 13.**
- Th.11: 2^a ↛ (a^+,r+1)^r for a≥ℵ0, r≥3, with I_1=K_{01}. This is the Sierpiński/lex colouring.
- Th.12: a ↛ (a,r+1)^r if a>a′ and r≥3.
- (∗)Cor.5: a ↛ (a,r+1)^r if a is not inaccessible.
- (∗)Cor.13 (p.138): if r≥3 and ℵ_δ is not inaccessible, then ℵ_{δ+(r−3)} ↛ (ℵ_δ,r+1)^r. For r=3 this follows from Cor.5. This is the old typo version of #1218.

**(∗) Theorem 13** (p.128): a>a′ implies a^+ ↛ (a,5)^4.

**(∗) Theorem 14** (p.129): let a>a′ and c=a′^−. Then a^+ ↛ (a,(4)_c)^3.
- Setup: l=ω(a′) and a_0<…<a_λ<… (λ<l) is cofinal in a. The level is λ(ν)=min{λ : a_λ>|ν|}, and λ_ν(A)=λ(x_νx_{ν+1}).
- Th.8 gives 2^c ↛ (3)^2_c, and 2^c=a′ under GCH. So there is [[0,l)]^2=Σ′(ν<ω(c))I*_ν with 3∉[I*_ν]_2.
- Colouring (19): I_0=K_{01}+K{A : λ_0(A)=λ_1(A)}; I_1=K_{10}; I_{νt}=P_t{A : {λ_0(A),λ_1(A)}∈I*_ν}.
- Colour 0 has no set of size a: a monotone 0-set has all splitting points in one level ϱ, so it injects into ^{a_ϱ}2 and |Y|≤2^{a_ϱ}<a.
- For β=ω_{ω+1} this gives **ℵ_{β+1} ↛ (ℵ_β,(4)_{ℵ_ω})^3**.

## 4. Theorem 10, the #1168 pair relation (p.117) [read]

"(∗) THEOREM 10. Let a>a′>ℵ0. Then a^+ ↛ (a^+,(3)_{a′})^2."
- The second inequality sign is hard to read in the scan.
- EHR apply the theorem with a=ℵ_ω (Cor. 7, case 1b, p.133), and EH71 p.21 cites it for ℵ_{ω+1} ↛ (ℵ_{ω+1},(3)_{ℵ0})^2.
- The proof does not use uncountable cofinality [inferred].
- GHS (arXiv 2502.16625) phrase it as: λ singular and 2^λ=λ^+ imply λ^+ ↛ (λ^+,(3)_{cf λ})^2, citing EHMR84 (stronger form EHMR Th.20.2).

Proof, by the Erdős–Fodor free-set theorem:
- Erdős–Fodor: if ℵ0≤b+c<a, |S|=a, x∉f(x), |f(x)|<b, and S_μ∈[S]^a for μ<ω(c), then there is a free S′ with |S′∩S_μ|=a for every μ.
- Setup: l=ω(a′), m=ω(a), n=ω(a^+), S=[0,n). Enumerate [S]^a={A_ν:ν<n}; this uses a^a=a^+, i.e. 2^a=a^+.
- Let K_ϱ={A_ν : ν<ϱ, A_ν⊆[0,ϱ)}. Then |K_ϱ|≤a, and K_ϱ=⋃_{λ<l}K_{ϱλ} with |K_{ϱλ}|≤a_λ.
- For each λ<l define set maps f_λ by recursion on σ∈[m,n). Apply Erdős–Fodor on [0,σ) to get F_{σλ} with |F_{σλ}|≤a_λ, F_{σλ} free for f_λ, and F_{σλ} meeting every A∈K_{σλ}. Put f_λ(σ)=F_{σλ}.
- Colour {ϱ<σ} with colour λ if ϱ∈f_λ(σ), and colour 0 ("I") otherwise. This uses a′ colours.
- No colour-λ triangle: ϱ″,ϱ′∈F_{ϱλ} and ϱ″∈f_λ(ϱ′) contradict freeness.
- No 0-set of size a^+: such a set S′ contains some A_ϱ, which lies in some K_{σλ} with σ∈S′, and f_λ(σ) meets A_ϱ.

## 5. Main Theorem I and Problem 2 (pp.130–134) [read]

**(∗) Theorem I.** Let n≥2 and 2≤r<b_0,…,b̂_n≤ℵ_β. The relation is (R) ℵ_{β+(r−2)} → (b_0,…,b̂_n)^r. The conditions are (IA) b_0=ℵ_β and (CA) b_1⋯b̂_n ≤ ℵ_{cr(β)} (a cardinal product).
- (i) If (IA) holds, then (CA) is necessary for (R), except possibly when (1): r≥3; β>cf(β)>cf(β)∸1>cr(β); b_1,…,b̂_n<ℵ0.
- (iii) Under (IA), (CA) is sufficient for (R), except possibly when ℵ′_β is inaccessible and >ℵ0.
- The finite-n consequences (p.131):
  - (2) ℵ_{β+(r−2)} ↛ (ℵ_β,ℵ^+_{cr(β)})^r.
  - (3) ℵ_{β+(r−2)} → (ℵ_β,(ℵ_{cr(β)})_{n−1})^r, except possibly when cf(β)=cf(β)∸1>0.
  - (4) the corresponding positive relation for b<ℵ_{cr(β)}.
- For β=ω_{ω+1}: **ℵ_{β+1} → (ℵ_β,(ℵ0)_k)^3 for every finite k**. So finitely many 4-colours cannot work, and a negative colouring needs infinitely many colours. Also ℵ_{β+1} ↛ (ℵ_β,ℵ_1)^3.

**p.131, verbatim:**
> "Theorem I leaves some questions on I-relations unanswered, such as that of the truth of (5) ℵ_{β+1} → (ℵ_β,(4)_{ℵ_cr(β)})^3 when (6) β>cf(β)>cf(β)∸1>cr(β). We conjecture that (5) is false when (6) holds. It seems that to prove this only a slight refinement of the methods used in section 14 would be sufficient; however we have not been able to settle this question. Here the simplest unsolved problem is (∗) PROBLEM 2. ? ℵ_{ω_{ω+1}+1} → (ℵ_{ω_{ω+1}},(4)_{ℵ0})^3. This corresponds to the smallest β which satisfies (6)."

**Where the proof stops (pp.132–134).** Part (i) is reduced to three corollaries.
- (∗) Cor.6: ℵ_{β+(r−2)} ↛ (ℵ_β,ℵ^+_{cr(β)})^r for r≥2. Proved by induction using Lemma 5A.
- (∗) Cor.7: ℵ_{β+(r−2)} ↛ (ℵ_β,(r+1)_{ℵ_cr(β)})^r for r≥2, "except possibly when (7) r≥3; β>cf(β)>cf(β)∸1>cr(β)".
  - r=2 is done via Th.8, Th.10 and Lemma 4.
  - For r=3 there are three cases. If β=cf(β), use Lemma 5E. If β>cf(β), use Th.14, which gives only (4)_{ℵ_{cf(β)∸1}}.
  - In case 2a, cf(β)=γ+1. If γ>cf(γ) then (7) holds, "contrary to the hypothesis". So Th.14 suffices exactly when γ is regular.
  - For r≥4, use Lemma 5D.
- (∗) Cor.8: ℵ_{β+(r−2)} ↛ (ℵ_β,ℵ0,(r+1)_{ℵ_cr(β)})^r for r≥2. Proved via Lemma 5A from the r=2 case.
  - This has **no exception**. So under GCH **ℵ_{β+1} ↛ (ℵ_β,ℵ0,(4)_{ℵ0})^3 for β=ω_{ω+1}**: the problem is solved if one extra colour, with only finite homogeneous sets, is allowed [the consequence for β=ω_{ω+1} is inferred by instantiation; the corollary itself is read].

**(∗) Theorem II** (p.138) covers ℵ_α → (b_0,…)^r with b_0>ℵ_{α∸(r−2)}. Part (ii) is false; this is the context of Cor. 13.

## 6. Erdős–Hajnal 1971 and 1974 [read]

**EH71**, https://users.renyi.hu/~p_erdos/1971-28.pdf, p.20:
- "The only unsolved problem not involving strongly inaccessible cardinals is highly technical. Problem 1. Assume G.C.H. ℵ_{ω_{ω+1}+1} ↛ (ℵ_{ω_{ω+1}},(4)_{ℵ0})^3? (See [13, Problem 2].)" Note that EH71 writes ↛ while EHR65 writes →; both conjecture the negative.
- "In [13] for obtaining negative partition relations our major tool was the negative stepping up lemma. Problem 2 (Erdős, Hajnal, Rado). Assume 2≤r<ℵ0, a≥ℵ0, b_ν (ν<Ω(c)) are cardinals and a ↛ (b_ν)^r_c holds. Does then 2^a ↛ (b_ν+1)^{r+1}_c hold?"
- "Lemmas 5A, 5F of [13] give this result under different additional assumptions, e.g. if two of the b_ν's are infinite and one is regular. One might guess that this is a problem of type (C) and the answer is affirmative. The most difficult case is when r=2, one b_ν is singular and the others are finite. In this case, we cannot prove the statement even assuming G.C.H. (see Problem 1)."
- p.21: Problem 5 asks for ℵ_{ω+1} ↛ (ℵ_{ω+1},(3)_{ℵ0})^2 without GCH (#1168).

**EH74**, "Unsolved and solved problems in set theory", Proc. Symp. Pure Math. 25 (1974) 269–287, https://users.renyi.hu/~p_erdos/1974-36.pdf, p.269: "The status of Problems 1-5 concerning the ordinary partition symbol for cardinals did not change."

## 7. Later sources

**Hajnal–Larson** [read], "Partition relations", Handbook of Set Theory (2010), ch. I. Preprint: https://people.clas.ufl.edu/jal/files/haj-lar.pdf, §2.3, p.12.
- Theorem 2.11 (Negative Stepping Up Lemma): κ>0, 2≤r<ω, 1≤γ, κ ↛ (λ_ξ)^r_γ with each λ_ξ>0. Then 2^κ ↛ (1+λ_ξ)^{r+1}_γ provided at least one of the following holds:
  1. γ≥2, κ,λ_0,λ_1≥ω and λ_0 is regular;
  2. γ≥2, κ,λ_0≥ω, λ_0 regular, and r≥4;
  3. γ≥2, κ,λ_0,λ_1≥ω, and r≥4;
  4. κ≥ω and λ_ξ<ω for all ξ<γ.
- The proof is deferred to EHMR. Case 4 (all targets finite, any number of colours) is stronger than EHR 5F; it presumably comes from EHMR [inferred].
- The #1218 case (r=2, λ_0=κ singular, the other λ_ξ=3) is covered by none of 1–4.
- "2.12 Question (Problem 25.8 in [14]=EHMR). Assume GCH. Does ℵ_{ω_{ω+1}+1} ↛ (ℵ_{ω_{ω+1}+1},(4)_ω)^3?" As printed, the first slot is ℵ_{ω_{ω+1}+1}, the same typo the site had; that version is Cor. 13.
- The context given is "2.13 Theorem. Assume GCH. Then 1. ℵ_{ω+1} ↛ (ℵ_{ω+1},(3)_ω)^2 and 2. ℵ_{ω_{ω+1}} ↛ (ℵ_{ω_{ω+1}},(3)_ω)^2."
- Part 2 of 2.13 is the pair relation at κ, and stepping it up would give exactly #1218. So **EHMR (1984) lists it as Problem 25.8 and it was still open in 2010** [the EHMR text itself was not read].

**Komjáth** (not read), "The Erdős–Hajnal problem list", Bull. Symb. Logic 31 (2025) 418–461, doi:10.1017/bsl.2025.1, https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/erdoshajnal-problem-list/9FBE6099BE9441516445D0B95F4B1208.
- This is Ko25b. It is closed access (OpenAlex: closed; the philarchive copy returned 403) and has no arXiv version (I checked Komjáth's arXiv listing).
- erdosproblems cites it at p.2 and still marks the problem open as of 2026-09-12. So it presumably reports no solution [inferred].
- Its visible reference list shows no paper on this problem.

**Garti–Hayut–Shelah** [abstract and intro read via WebFetch], "On a problem of Erdős and Hajnal", arXiv:2502.16625 (v1 23 Feb 2025, v2 25 Jun 2026).
- Main result: consistently λ^+ ↛ (λ^+,(3)_{cf λ})^2 with λ a strong limit and 2^λ>λ^+, which can be pushed down to ℵ_ω. This is the #1168 direction.
- It does not mention exponent 3, stepping up or EHMR 25.8.

**Searches with no relevant hits:**
- DataCite queries: "Erdos 1218", "erdosproblems 1218", "negative stepping up", "stepping-up" with singular, "partition relation singular cardinal".
- arXiv API: abs "stepping up" AND singular.
- GitHub: no formal-conjectures file 1218.lean; the only issue hit is the repo's own #1153.
- Web search: "negative stepping-up lemma" singular gives only Eisworth/Shelah square-bracket work at successors of singulars (e.g. arXiv 0912.5366, 0806.0031). That work is about μ^+ ↛ [μ^+]^2_θ and not this ordinary 3-dimensional relation.

## 8. Verdict

The problem is **open**.

Chain of evidence:
- EHR65 Problem 2.
- EH71 Problem 1.
- EH74: "status … did not change".
- EHMR84 Problem 25.8, quoted as open by Hajnal–Larson 2010 (with a first-slot typo).
- erdosproblems: open, corrected statement 2026-09-07; the only claim is for the typo version, as both Bloom and Li say.

No later paper was found.

## 9. Why the singular case resists [partly read, partly inferred]

**Read:**
- EHR's own words: "only a slight refinement of the methods used in section 14 would be sufficient; however we have not been able to settle this question".
- EH71: in the hardest case of the negative stepping-up question (r=2, one singular b_ν, the others finite) "we cannot prove the statement even assuming G.C.H.".
- Lemma 5F remark: one cannot merge the P_0 and P_1 copies for r=3 because 13.6(b) fails for r=3.

**Inferred, from reading the proofs:**
- The stepping-up colouring gives each lex-monotone triple with monotone splitting points (P_t) the pair colour of its splitting-point pair.
- The "+1" comes from the fact that a P_t-homogeneous ≺-sequence of length k has k−1 consecutive splitting points, and every pair of them is δ′ of a triple (13.14). So a homogeneous set of triples yields a homogeneous set of pairs one element smaller.
- The leftover shapes need a home. K_{01} and K_{10} have no 4-sets, so they go to 4-colours (5E, 5F). The remaining "junk" consists of monotone triples with non-monotone splitting points, and the mixing of P_0 and P_1 inside one monotone set.
- In 5A/5E the junk is sent to a colour whose target b_0 is infinite regular. 13.8 needs b_0=b′_0 to thin a monotone b_0-set to a P_{0…0} set of the same size.
- With target ℵ_β singular (cf=ℵ_{ω+1}), this thinning to full size is unavailable. Th.14 instead puts "both splitting points in the same level" into colour 0, which forces the level-pair colouring on ω_{ω+1} to be triangle-free in every non-zero colour.
- Under GCH that needs ℵ_ω colours: ℵ_{ω+1} → (3)^2_{ℵ0}, and in fact (2^{ℵ0})^+ → (ℵ_1)^2_{ℵ0}.
- The natural fix is to use the Th.10 colouring on levels: ℵ0 colours, triangle-free non-zero classes, and a 0-class with no ℵ_{ω+1}-set. But then colour 0 of the triples also contains P_t-triples whose level-pair has colour 0. One must show that no ℵ_β-sized monotone set has all its triples of colour 0, including sets whose splitting levels repeat or are not monotone. EHR do not do this.
- Cor. 8 shows that this works once one extra colour with target ℵ0 (only finite homogeneous sets) is allowed: ℵ_{β+1} ↛ (ℵ_β,ℵ0,(4)_{ℵ0})^3. So #1218 is exactly the problem of removing that one ℵ0-target junk colour.

## 10. Two quick observations [inferred, checked against the proofs]

**(a) Lemma 5F applies verbatim to the #1218 input.**
- Its only hypothesis is a ↛ (b_ν)^2. Take a=ℵ_β, b_0=ℵ_β and b_ν=3 for 1≤ν<ω. This is Cor. 7 at r=2, i.e. Th.10 plus Lemma 4.
- Conclusion: ℵ_{β+1} ↛ (4,4,ℵ_β,ℵ_β,(4)_{ℵ0},(4)_{ℵ0})^3, which is ↛ (ℵ_β,ℵ_β,(4)_{ℵ0})^3.
- The second ℵ_β-colour is I_{10}=P_1∩{δ′∈I*_0}. A P_1-homogeneous set is **finite**: its consecutive splitting points strictly decrease along a well-order. So this is again ↛ (ℵ_β,ℵ0,(4)_{ℵ0})^3, the same as Cor. 8.
- #1218 is therefore equivalent, within this method, to merging the two copies I_{00} (P_0) and I_{10} (P_1) of the singular colour. EHR say this merge is impossible for r=3 in general, because 13.6(b) fails.

**(b) 13.8 really needs regularity.**
- Sketch: take a lex-increasing ≺=lex sequence made of blocks B_i (i<ω_{ω+1}) with |B_i|=ℵ_{β_i}↑ℵ_β.
  - Splitting points inside B_i are increasing and lie above e_i.
  - The inter-block splits e_0<e_1<… are increasing.
- A P_0 subset then has at most one element per earlier block plus a tail inside one block, so its size is <ℵ_β. A P_1 subset is finite.
- So an ℵ_β-sized monotone set need not have an ℵ_β-sized P-subset. This is the configuration a #1218 colouring must handle in colour 0.
