# Rank-four interlacing for special classes of matroids

This supplements the [exact rank threshold](RANKS.md). The dual Chow polynomial does not interlace the dual right augmented Chow polynomial for every rank-four matroid, by a [later counterexample](RANKS.md#rank-four-interlacing-counterexample). This supplement proves strict interlacing for four classes of rank-four matroids. It is not a separate resolution of [Caiolo–Ferroni–Hoster Conjecture 7.3](https://arxiv.org/html/2605.28474v1#S7.SS2) and does not change the entry's count or attribution.

**Credit.** The theorems and arguments below are by Sri Nesan ([@snesan821](https://github.com/snesan821)), who developed them with OpenAI ChatGPT (Atlas) and posted them in [issue #675](https://github.com/1337isnot1337/solved-conjectures/issues/675) on 25–27 November 2026. The rank-five counterexample is Cinna Davis's and the rank threshold is Keith Adler's. The gamma expansion is Theorem 4.9 of Caiolo–Ferroni–Hoster.

**Review status.** Reviewed by a repository agent (Claude Opus 5.5) on 14 December 2026; no independent human review. Promotion uses the owner's temporary waiver in [issue #156](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). The result is unrefereed, has no Lean verification, and no priority is claimed.

## Theorem

Let $`M`$ be a finite simple matroid of rank four. Call a line (rank-two flat) *long* if it has at least three points. Suppose at least one of the following holds.

1. Some line $`K`$ has the property that every plane $`Q`$ not containing $`K`$ satisfies $`\sum_{L\subseteq Q}(\lvert L\rvert-2)\le\lvert Q\rvert-2`$. This holds in particular when the long lines are pairwise disjoint, when they all pass through one point, when they all lie in one plane, or when there are at most two long lines.
2. Every plane (rank-three flat) has at most 11 points. This includes every binary matroid, hence every graphic matroid, and every matroid on at most 12 points.
3. $`M`$ is representable over $`\mathbb F_3`$.
4. Some hyperplane of $`M`$ misses exactly two points.

Then the dual right augmented Chow polynomial $`F^*_M`$ has four simple negative roots, the dual Chow polynomial $`H^*_M`$ has three simple negative roots, and the roots alternate strictly, $`y_1\lt x_1\lt y_2\lt x_2\lt y_3\lt x_3\lt y_4\lt 0`$ with $`x_2=-1`$.

Interlacing fails in general rank four. silverdolphin863's counterexample ([Zenodo 10.5281/zenodo.24934444](https://doi.org/10.5281/zenodo.24934444), 7 December 2026), checked by a repository agent with no independent human review, is described in [RANKS.md](RANKS.md#rank-four-interlacing-counterexample). It has 66,437,973,073,711 points and satisfies none of the four hypotheses above. The issue thread contains further claims that were not reviewed; see [Scope](#scope).

## The rank-four criterion

Write $`f_S`$ for the number of chains of flats whose ranks are exactly $`S\subseteq\{1,2,3\}`$, $`N=f_1`$, and $`\beta`$ for the flag $`h`$-numbers. Put

```math
\begin{aligned}
A&=\beta(123)=f_{123}-f_{12}-f_{13}-f_{23}+f_1+f_2+f_3-1,
\\ B&=\beta(13)+\beta(23)=f_{13}+f_{23}-f_1-f_2-2f_3+2,
\\ E&=\beta(12)=f_{12}-f_1-f_2+1,\qquad D=\beta(2)=f_2-1.
\end{aligned}
```

In rank four, CFH Theorem 4.9 (in the form used in [PROOF.md](PROOF.md#dual-gamma-polynomial-certificate)) gives, with $`v=x/(1+x)^2`$,

```math
H^*_M(x)=(1+x)^3(A+Bv),\qquad F^*_M(x)=(1+x)^4(A+(B+E)v+Dv^2).
```

**Lemma 1.** If $`A,D,E\gt 0`$ and $`BE\gt AD`$, the conclusion of the theorem holds.

*Proof.* Then $`B\gt 0`$. Let $`g(v)=A+(B+E)v+Dv^2`$ and $`v_0=-A/B`$. Since $`g(v_0)=A(AD-BE)/B^2\lt 0`$, $`g(0)=A\gt 0`$ and $`D\gt 0`$, $`g`$ has roots $`v_1\lt v_0\lt v_2\lt 0`$. For $`v\lt 0`$ the equation $`x=v(1+x)^2`$ has two distinct negative solutions $`x`$ and $`1/x`$, one in $`(-1,0)`$ and one in $`(-\infty,-1)`$. The map $`x\mapsto x/(1+x)^2`$ increases on $`(-1,0)`$ and decreases on $`(-\infty,-1)`$. So the roots of $`F^*_M`$ are the preimages of $`v_1,v_2`$, those of $`H^*_M`$ are $`-1`$ and the preimages of $`v_0`$, and they alternate strictly as stated. ∎

Here $`A=\lvert\mu(\hat0,\hat1)\rvert\gt 0`$ by Rota's sign theorem and $`D\gt 0`$ because a rank-four matroid has more than one line. Fixing a point $`p`$, the lines through $`p`$ contribute $`N-1`$ to $`\sum_L(\lvert L\rvert-1)=E+N-1`$, so $`E`$ is the sum of $`\lvert L\rvert-1`$ over the lines missing $`p`$, which is positive. It remains to prove $`BE\gt AD`$ in each case. The criterion is the strict form of the inequality recorded in [RANKS.md](RANKS.md#not-settled).

## Plane-local form and the fixed-line identity

For a plane $`Q`$ let $`s_Q=\lvert Q\rvert`$, $`l_Q`$ its number of lines, $`W_Q=\sum_{L\subseteq Q}(\lvert L\rvert-2)`$ and $`e_Q=\sum_{L\subseteq Q}(\lvert L\rvert-1)-s_Q+1`$, the value of $`E`$ for the rank-three lattice of $`Q`$. Let $`W=\sum_L(\lvert L\rvert-2)`$ and $`Z=\sum_L\binom{\lvert L\rvert-1}{2}`$ over all lines, and $`z_Q`$ the same sum over the lines in $`Q`$. Put $`h=D/E`$, $`\tau=h-1`$ and $`\omega_L=h(\lvert L\rvert-1)-1`$.

Grouping the flags by their plane gives $`A=\sum_Q e_Q-E`$ and $`B=\sum_Q(s_Q+l_Q-2)-N-f_2+2`$. Substituting $`l_Q=e_Q-W_Q+s_Q-1`$,

```math
\frac{BE-AD}{E}=\sum_Q u_Q-(N-1),\qquad u_Q=2s_Q-3-W_Q-\tau e_Q=(1+h)(s_Q-1)-1-\sum_{L\subseteq Q}\omega_L.
```

Counting each pair of points on its line gives $`E=\binom{N-1}{2}-Z`$ and $`D-E=N-2-W`$; the same count in a plane gives $`e_Q=\binom{s_Q-1}{2}-z_Q`$.

**Lemma 2 (fixed-line identity).** Let $`K`$ be a line with $`k`$ points, contained in $`r\ge2`$ planes. Call a line skew to $`K`$ if no plane contains both. Then

```math
\frac{BE-AD}{E}=(r-1)(k-1)+\sum_{L\ \mathrm{skew}}\omega_L+\sum_{Q\not\supseteq K}u_Q.
```

*Proof.* The $`r`$ planes through $`K`$ partition the $`N-k`$ points off $`K`$, so $`\sum_{Q\supseteq K}(s_Q-1)=N-k+r(k-1)`$. Every line other than $`K`$ lies in at most one of these planes and lies in none exactly when it is skew. Hence

```math
\sum_{Q\supseteq K}e_Q=E-\sum_{L\ \mathrm{skew}}(\lvert L\rvert-1),\qquad
\sum_{Q\supseteq K}(s_Q-2-W_Q)=D-E+\sum_{L\ \mathrm{skew}}(\lvert L\rvert-2).
```

With $`\tau E=D-E`$ this gives $`\sum_{Q\supseteq K}u_Q=N-k+r(k-1)+\sum_{L\ \mathrm{skew}}\omega_L`$. Subtract $`N-1`$. ∎

**Lemma 3.** If $`\tau\ge0`$ then $`W\le N-2`$ and $`\tau\le 2/(N-1)`$. If every line has at most $`m+1`$ points and $`\tau\ge0`$, then with $`c=N-2`$, $`\tau\le 2(c-W)/(c(c+1)-mW)`$ whenever the denominator is positive.

*Proof.* $`2Z=\sum_L(\lvert L\rvert-1)(\lvert L\rvert-2)\le (N-1)W`$ and, under the line bound, $`2Z\le mW`$. Insert these in $`\tau=(c-W)/(\binom{c+1}{2}-Z)`$. ∎

## Proof of case 1

Take $`K`$ as in case 1, and suppose $`W_Q\le s_Q-2`$ for every plane $`Q\not\supseteq K`$.

If $`\tau\ge0`$, every skew term is $`\omega_L\ge\lvert L\rvert-2\ge0`$. For an off-pencil plane, $`e_Q\le\binom{s_Q-1}{2}`$, $`s_Q\le N-1`$ and Lemma 3 give $`\tau e_Q\le s_Q-2`$, so $`u_Q\ge s_Q-1-(s_Q-2)=1`$.

If $`\tau\lt 0`$, put $`b=-\tau\in(0,1)`$. Each skew term is at least $`-b(\lvert L\rvert-1)`$. An off-pencil plane has $`u_Q\ge s_Q-1+b\,e_Q\ge b\sum_{L\subseteq Q}(\lvert L\rvert-1)`$. Every skew line lies in some plane, and that plane is off the pencil, so the off-pencil sum covers the negative skew terms.

In both cases Lemma 2 gives $`(BE-AD)/E\ge(r-1)(k-1)\ge1`$.

For the listed examples choose $`K`$ as follows. If the long lines are pairwise disjoint, any line works: the long lines in a plane $`Q`$ are disjoint, so $`W_Q\le s_Q-2`$. If they pass through one point $`x`$, any line works: the long lines in $`Q`$ meet only at $`x`$, so $`\sum_{L\subseteq Q}(\lvert L\rvert-1)\le s_Q-1`$ over them and again $`W_Q\le s_Q-2`$. If they lie in one plane $`P`$, take $`K\subseteq P`$; a plane $`Q\ne P`$ meets $`P`$ in at most a line, so it contains at most one long line, which is a proper subset of $`Q`$. Long lines that pairwise meet either pass through one point or lie in one plane: if $`L_1,L_2`$ meet at $`x`$ and $`L_3`$ misses $`x`$, then $`L_3`$ meets $`L_1\cup L_2`$ in two points and lies in their plane $`P`$, and a long line outside $`P`$ would meet $`P`$ in a single point common to $`L_1,L_2,L_3`$, which does not exist. Two long lines either meet or are disjoint.

## The payment lemma

**Lemma 4.** Suppose $`h\le1`$ and some line $`K`$ has the property that every plane $`Q\not\supseteq K`$ satisfies

```math
\sum_{L\subseteq Q}(\omega_L)_+\le(1+h)(s_Q-1)-1.
```

Call this inequality (P). Then $`BE\gt AD`$.

*Proof.* By the second formula for $`u_Q`$, (P) gives $`u_Q\ge\sum_{L\subseteq Q}(-\omega_L)_+`$ for off-pencil planes. Every skew line lies in an off-pencil plane, so these terms cover the negative skew terms, and Lemma 2 gives $`(BE-AD)/E\ge(r-1)(k-1)\gt 0`$. ∎

Both sides of (P) are functions of $`h`$; the left side is convex and the right side is affine. At $`h=0`$ (P) reads $`0\le s_Q-2`$. Hence if (P) holds at some $`h_1\gt 0`$, it holds on $`[0,h_1]`$. At $`h=1`$ (P) reads $`W_Q\le 2s_Q-3`$. Since $`j-2\le\binom j2/3`$ for every integer $`j\ge2`$ (equivalently $`(j-3)(j-4)\ge0`$), every plane satisfies $`W_Q\le\binom{s_Q}{2}/3`$, and $`s(s-1)/6\le 2s-3`$ for $`3\le s\le 11`$. So **(P) holds for every $`h\le1`$ on every plane with at most 11 points.**

## Proof of case 2

Assume every plane has at most 11 points. If $`h\le1`$, Lemma 4 applies with any line $`K`$.

Let $`h\ge1`$. Skew terms are nonnegative, so by Lemma 2 it suffices that $`u_Q\gt0`$ for every plane. Adding a point off a line gives a plane, so every line has at most 10 points. Fix a plane with $`s=s_Q`$ and $`w=W_Q\le\lfloor s(s-1)/6\rfloor`$, and use $`e_Q\le\binom{s-1}{2}-w`$ (since $`z_Q\ge W_Q`$).

- If $`w\le10`$, then $`w\le s+1`$ for $`3\le s\le 11`$, and $`\tau\le2/s`$ by Lemma 3. Thus $`u_Q\ge s-2/s-w(1-2/s)\ge1`$.
- If $`w\ge11`$, then $`s\in\{9,10,11\}`$ and $`W\ge w`$. Lemma 3 with $`m=9`$ gives $`\tau\le 2(c-W)/(c(c+1)-9W)\le 1/(2W-5)\le1/(2w-5)`$, because $`c(c+1)-9W-2(c-W)(2W-5)=(c-2W)^2+11(c-2W)+3W\ge 3W-121/4\gt0`$. Then $`u_Q\ge 2s-3-w-(\binom{s-1}{2}-w)/(2w-5)`$. The subtracted amount is convex in $`w`$, so check $`w=11`$ and $`w=\lfloor s(s-1)/6\rfloor`$. After multiplying by $`2w-5`$ the margins are 51 and 41 for $`s=9`$, 77 and 29 for $`s=10`$, and 102 and 4 for $`s=11`$.

A binary simple matroid of rank four is a restriction of $`\mathrm{PG}(3,2)`$, so its planes have at most 7 points. The thread also gives a direct binary argument. A matroid on at most 12 points has planes of at most 11 points.

## Proof of case 3

A simple ternary rank-four matroid is a restriction of $`\mathrm{PG}(3,3)`$, so lines have at most 4 points and planes at most 13. Planes with at most 11 points satisfy (P) for all $`h\le1`$.

*Twelve- or thirteen-point planes force $`h\lt1`$ and satisfy (P).* Let a plane $`P`$ be all of $`\mathrm{PG}(2,3)`$ and let $`m`$ points lie off it, $`p=\binom m2`$. Its 13 four-point lines contribute 26 to $`W`$ and 39 to $`Z`$. Every other line meets $`P`$ in one retained point and contains $`a\le3`$ outside points, contributing $`\binom a2`$ to $`Z`$ and $`a-1\ge\frac23\binom a2`$ to $`W`$. Hence $`Z=39+p`$, $`W\ge26+2p/3`$, $`E=12m+27`$ and

```math
E-D-\tfrac19E=W-N+2-\tfrac19E\ge\tfrac13((m-4)^2+20)\gt0,
```

so $`h\lt8/9`$. For this plane (P) is an equality at $`h=8/9`$: $`13(3h-1)=11+12h`$.

If $`P`$ is $`\mathrm{PG}(2,3)`$ minus one point $`x_0`$, it has nine four-point and four three-point lines, contributing 22 to $`W`$ and 31 to $`Z`$. The outside points fall into blocks of at most three on the lines through $`x_0`$, which contain at most $`m`$ outside pairs. The other $`p-m`$ or more outside pairs lie on lines through a retained point of $`P`$. Hence $`Z\ge31+p-m`$, $`W\ge22+\frac23(p-m)`$, $`E\le12m+24`$ and $`E-D-\frac1{24}E\ge 11-\frac52m+\frac13m^2\ge\frac{101}{16}`$, so $`h\lt23/24`$. For this plane (P) is an equality at $`h=23/24`$: $`9(3h-1)+4(2h-1)=10+11h`$.

So if some plane has 12 or 13 points then $`h\lt1`$ and every plane satisfies (P) at the actual $`h`$; Lemma 4 applies. Otherwise every plane has at most 11 points. For $`h\le1`$ use Lemma 4. For $`h\ge1`$ it suffices that $`u_Q\gt0`$ for each plane. If $`w\le2`$, $`u_Q\ge s-2-2/s\gt0`$. If $`w\ge3`$, Lemma 3 with $`m=3`$ gives $`\tau\le1/(2W-1)\le 1/(2w-1)`$, because $`c(c+1)-3W-2(c-W)(2W-1)=(c-2W)^2+3(c-2W)+W\ge W-9/4\gt0`$. Then $`u_Q\ge2s-3-w-(\binom{s-1}{2}-w)/(2w-1)`$, convex in $`w`$, with $`3\le w\le\lfloor s(s-1)/6\rfloor`$ (so $`s\ge5`$). Multiplied by $`2w-1`$, the margins at $`w=3`$ for $`s=5,\dots,11`$ are $`17,23,28,32,35,37,38`$, and at the upper endpoint $`17,31,44,56,53,37,8`$.

## Proof of case 4

Let $`H`$ be a hyperplane with complement $`\{x,y\}`$. Let $`n,l,u`$ be the numbers of points, lines and point–line incidences of $`H`$, and $`e=u-n-l+1`$. The line through $`x,y`$ contains at most one point of $`H`$, since two would put $`x`$ in $`H`$; let $`r\in\{0,1\}`$ count it, and call it $`z`$ if present. Call a line $`L\subseteq H`$ *shared* if the plane spanned by $`L`$ and $`x`$ contains $`y`$. Let $`t`$ be the number of shared lines and $`k`$ the sum of their sizes.

If $`r=1`$, the shared lines are exactly the lines of $`H`$ through $`z`$, so $`k=n+t-1`$; put $`j=0`$. If $`r=0`$, two shared lines through a common point $`p`$ would both be traces of the plane spanned by $`x,y,p`$, so the shared lines are disjoint; put $`j=n-k\ge0`$.

*Lines.* They are the $`l`$ lines of $`H`$, the secant $`xy`$ with $`2+r`$ points, and the $`2(n-r)`$ two-point lines joining $`x`$ or $`y`$ to a point of $`H`$ off the secant. A line through $`x`$ and a point of $`H`$ contains no other point of $`H`$, since otherwise $`x\in H`$.

*Planes.* They are $`H`$; for each line $`L`$ of $`H`$ the planes spanned by $`L\cup\{x\}`$ and by $`L\cup\{y\}`$, which coincide exactly when $`L`$ is shared; and, if $`r=0`$, the $`j`$ planes spanned by $`x,y`$ and a point of $`H`$ on no shared line. A plane other than $`H`$ meets $`H`$ in a line or in a point. In the second case it contains $`x`$, $`y`$ and a point $`p`$ off the secant, and $`p`$ lies on no shared line $`L`$, since otherwise the plane would be spanned by $`L`$ and $`x`$. An unshared plane over a line of size $`a`$ has $`a+1`$ points, $`a+1`$ lines and $`3a`$ incidences. A shared one has $`a+2`$ points, $`2+2a-2r`$ lines and $`5a+2-3r`$ incidences. An exceptional plane has 3 points, 3 lines and 6 incidences. Summing,

```math
\begin{aligned}
f_2&=l+2n+1-2r, & f_3&=1+2l-t+j, & f_{12}&=u+4n+2-3r,
\\ f_{13}&=n+2u+2l-k+3j, & f_{23}&=3l+2u-2rt+3j, & f_{123}&=7u+(2-3r)t-k+6j,
\end{aligned}
```

and therefore

```math
\begin{aligned}
A&=2e-1+r+(1-r)t+j, & B&=4u-2n-3+2r-k+(2-2r)t+4j,
\\ E&=e+2n-r-1, & D&=l+2n-2r.
\end{aligned}
```

*Inequalities for the rank-three geometry $`H`$.* $`l\ge n`$ (de Bruijn–Erdős), $`u\ge2n`$ and $`u\ge2l`$, and $`e\le\binom n2-n+1`$. Also $`e\ge n-2`$: fix $`p\in H`$; the lines through $`p`$ split $`H\setminus\{p\}`$ into classes and $`e`$ is the sum of $`\lvert L\rvert-1`$ over lines missing $`p`$. Take $`a`$ in a class of size $`\sigma`$ and $`b`$ in another class. The lines joining $`a`$ to the other classes contribute $`n-1-\sigma`$. The $`\sigma-1`$ lines joining $`b`$ to the rest of the class of $`a`$ are distinct, and distinct from those, and contribute at least $`\sigma-1`$.

*Determinant.* In both cases $`A\le2e+n-1\lt2E`$ and $`A,E,D\gt0`$. If $`r=0`$, $`k\le n`$ gives $`B\ge4u-3n-3=n+4l+4e-7`$, so $`B-2D\ge 4e+2l-3n-7\ge3n-15\ge0`$ for $`n\ge5`$. If $`r=1`$, $`t\le l`$ gives $`B\ge4u-3n-l`$ and $`B-2D\ge4e+l-3n\ge2n-8\ge0`$ for $`n\ge4`$. In these cases $`BE-AD\ge D(2E-A)\gt0`$. In the remaining cases ($`n\le4`$ when $`r=0`$, and $`n=3`$ when $`r=1`$) the same bounds give $`B\ge2u`$ and $`D\le\frac32u`$, so $`B/D\ge\frac43`$, while $`2e\lt5n-5`$ gives $`A/E\le(2e+n-1)/(e+2n-2)\lt\frac43`$.

## Exact checks

[`verify_rank_four.py`](verify_rank_four.py) uses only the Python standard library and runs in under a minute.

- It enumerates all $`2^{15}`$ subsets of $`\mathrm{PG}(3,2)`$. The 31,232 spanning ones are exactly the simple binary rank-four matroids. All have $`A,B,E,D\gt0`$ and $`BE-AD\gt0`$, with minimum 19. The fixed-line identity holds for each of their 567,000 (matroid, line) pairs. The flag formulas of case 4 match direct counts for all 38,640 binary hyperplanes with a two-point complement.
- On 1,893 seeded restrictions of $`\mathrm{PG}(3,3)`$ and $`\mathrm{PG}(3,5)`$ it checks the same identity, positivity, and case-4 formulas.
- It proves the case-4 coefficient formulas from the seven flag formulas by affine evaluation, and checks every numerical margin and polynomial identity used in cases 2 and 3.

During review a separate script on homelab also found $`BE-AD\gt0`$ for full $`\mathrm{PG}(3,q)`$ with $`q\le5`$ and for seeded restrictions of $`\mathrm{PG}(3,q)`$, $`q\in\{3,4,5,7\}`$, and of the rank-four truncation of $`\mathrm{PG}(4,2)`$: 14,494 matroids on up to 69 points. These are tests, not part of the proof.

## Scope

The issue thread makes further claims that this review did not check and that are not published here:

- hyperplane complements of three or four points, collinear complements, general-position complements and exterior sets without collinear triples;
- common line size, which was proved earlier by others (below);
- every simple rank-four matroid on at most 16, 25, 31, 33, 34, 45, 52, 63, 65, 66, 67, 68 and 69 points, and the low-ratio branch through 100 points.

The point-count claims rest on the three- and four-point complement theorems and on long chains of computer-assisted case reductions. Twenty of the thread's 22 JavaScript certificates were run on homelab and completed without error, including the 67- and 68-point high-ratio checks. The main 68- and 69-point certificates were not run because of load limits there. A completed run checks only the arithmetic. The 31-point section refers to a 29-point proof that does not appear in the thread. The thread also reports Lean checks for several cases, but no Lean source was submitted, so none is included here.

## Prior and related work

A bounded search on 14 December 2026 covered arXiv and web search for rank-four dual Chow interlacing, DataCite (`"dual Chow"`, `"dual right augmented"`, `Caiolo Ferroni Hoster`), the Omega Institute tracker, GitHub repository search, GitHub code search of `google-deepmind/formal-conjectures` and Principia Math, and this repository's branches and issues. It found no earlier proof of cases 1–4 beyond the overlaps listed below.

- Paving matroids are a special case of case 1. They were already covered in all ranks by Cinna Davis's note on the `research` branch (24 November 2026, `research/caiolo-ferroni-hoster-paving/PAVING.md`) and by [Liu–Wang–Xiao, arXiv:2611.40956](https://arxiv.org/abs/2611.40956) (30 November 2026).
- Rank-four matroids with all lines of one size were treated earlier by [Stefanowicz](https://github.com/p1337/lieb-stefanowicz-dual-chow/blob/main/notes/RANK-FOUR.md) (26 November) and [Yenalda](https://github.com/Yenalda/rank4-dual-chow) (27 November). That case is not claimed here.
- [silverdolphin863's dense finite-field theorem](https://github.com/silverdolphin863/rank4-dual-chow-finite-fields) (29 November) covers $`\mathbb F_q`$-representable rank-four matroids with at least $`q^2+q+1`$ points. It overlaps cases 2 and 3 for $`q=2,3`$ and was posted after them.
- A later preprint by silverdolphin863, [Zenodo 10.5281/zenodo.24934444](https://doi.org/10.5281/zenodo.24934444) (7 December 2026), gives rank-four matroids where interlacing fails. Its explicit example was checked by a repository agent and is described in [RANKS.md](RANKS.md#rank-four-interlacing-counterexample). By its own account all of its examples have far more than 69 points, and it cites issue #675 for the 69-point claim.

Source: G. Caiolo, L. Ferroni and E. Hoster, *Dual Chow polynomials of matroids and posets*, [arXiv:2605.28474v1](https://arxiv.org/abs/2605.28474), Conjecture 7.3, the remark following it, and [Theorem 4.9](https://arxiv.org/html/2605.28474v1#Thmtheorem4.9).
