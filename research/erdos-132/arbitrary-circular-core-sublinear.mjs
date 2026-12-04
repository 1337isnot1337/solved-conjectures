/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM, 2026-12-03
A sublinear arbitrary circular core forces many rare distances.

Full source problem (not resolved): among n>=5 distinct planar
points, a positive distance smaller than the diameter should
occur at most n times.
Erdős–Fishburn, Conjecture 4:
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
Clemen–Dumitrescu–Liu, convex and near-convex partial results:
https://link.springer.com/article/10.1007/s10474-025-01562-y
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

THEOREM. There is an absolute c>0 such that, for all sufficiently
large n, if m of the points lie on any one circle and
  m >= n * exp(-c * (log(n)/log(log(n)))^(1/6)),
then at least m/4 distinct positive subdiameter distances occur
at most n times. No angular-group hypothesis is imposed, and
the other sites are completely arbitrary. In particular every
fixed positive circular density works eventually. This supersedes
the n/2+1024*sqrt(n) asymptotic threshold of 92c7267.
It does not prove the full existence or divergence question.

1. Distance labels imply small angular difference set.
If there are more than n positive labels, fewer than n/2 can
have multiplicity >n, by the unordered pair budget, and there
are already at least m/4 rare positive subdiameter labels.
Otherwise normalize the reference circle to radius 1 about O,
and identify the m sites with A in the additive group R/Z.
Each nonzero angular difference yields a positive squared
chord label 2-2*cos(2*pi*d), with at most two differences per
label (namely d and -d); hence |S|<=2n+1 for S=A-A. Write
K=(2n+1)/m, so |S|<=Km, and K>=2.

2. A large bounded-rank subcore, with quantitative rank.
Use Sanders, On the Bogolyubov–Ruzsa lemma, Theorem 1.1
(Analysis & PDE 5 (2012), 627–655):
https://arxiv.org/abs/1011.0107
https://msp.org/apde/2012/5-3/apde-v5-n3-p05-p.pdf
Apply it with inputs A and -A to obtain a coset progression
P in 2S of dimension d=O(log(2K)^6) and size
  |P| >= m * exp(-O(log(2K)^6 * log(2*log(2K)))).
Indeed the size guarantee is relative to |S|>=m, and the
ambient group is used as a discrete abelian group.

Plünnecke–Ruzsa (e.g. Petridis, Theorem 1.2,
https://arxiv.org/abs/1101.3507), using |A+(-A)|<=K*m,
gives |3A-3A|<=K^6*m. Since A+P is contained in a translate
of 3S, the m*|P| ordered pairs (a,p) have at most K^6*m
distinct sums. At least |P|/K^6 pairs therefore have the same
sum t, so A has a subset A0 of size m0>=|P|/K^6 in t-P.
The latter lies in one coset of a subgroup of R/Z generated
by the progression steps together with its finite subgroup.
Its torsion-free rank is at most d. Transfer that structure to
directions in S^1 by x -> exp(2*pi*i*x). No claim that all A
was initially in such a coset.

3. Quantitative cosine overlap and covering.
Use the overlap lemma and pin selection in commit 5060047:
https://github.com/1337isnot1337/solved-conjectures/commit/5060047b4d709cb748108715d12350e33bd87f26
For two cosine families with unequal (shift, positive amplitude)
pairs and phases in (possibly different) cosets of the same
rank-d group, the overlap is bounded by L=exp(O(d+1)).
For explicit dependence, its proof partitions at most five
terms into minimal vanishing blocks and applies Evertse–
Schlickewei–Schmidt, Theorem 1.1, to at most four ratios
on a group of rank <=2d; its bound in fixed dimension is
exp(O(d+1)). There are absolutely many partitions and blocks,
and each ratio tuple gives at most 16 possible angle pairs.
Primary theorem: https://annals.math.princeton.edu/2002/155-3/p04

Set x=log(n), W=(x/log(x))^(1/6). The hypothesis implies
log(2K)<=c*W+log(6). For fixed c>0 and sufficiently large n
this is <=2cW. Moreover log(2*log(2K))<=log(x) eventually.
Thus, by making one absolute c sufficiently small, we have
simultaneously m>=n^(15/16), m0>=n^(7/8), and L<=n^(1/16).
Specifically m>=n^(15/16) uses cW=o(x); choose c so the
loss exponent 6log(K)+O(log(2K)^6*log(2*log(2K))) is
<=x/16 and so O(1+log(2K)^6)<=x/16. In particular
m0^2>=1024*n*L for sufficiently large n. Apply the pin cover
with core A0, not A. When there are <=n squared labels it
covers ALL noncenter sites by B<=10n/m0 sets, each on a
single positive radius and with directions in a coset of
that same rank-d group. In brief, choose a maximal set of
pins with disjoint labels within each radius. Each sees at
least (m0-1)/2 positive labels to A0; distinct radii have
overlap <=L. Inclusion–exclusion rules out ceil(4n/m0)
pins. Sharing a same-radius label gives one of two angular
cosets per selected pin by equality of the two cosines.

4. Recover m/4 distances relative to the whole core.
A fixed pin in A sees >=(m-1)/2 positive chord labels to A.
Each of these labels belongs to a union of <=B cosine
families with parameters (2,2), because all A is now covered,
though not necessarily by a single coset. Drop the global
diameter and the <=B labels incident to O if O is present.
Let M be the number of all sites on the reference circle.
Each remaining label occurs in <=M within-circle pairs.
If M=n, nothing else needs counting. Otherwise an
overfull label requires more than n-M pairs with an
off-circle endpoint. Each noncenter off-circle vertex sees
at most B^2*L candidate labels: compare its families to the
B coset sets with the <=B reference families. Parameters
differ because r^2+s^2=2 and 2rs=2 imply r=s=1. Moreover,
for each comparison and candidate label there are at most
two partners within that coset set. Therefore the total
number of pairs needing charge, over all candidates, is
at most 2*B^2*L*(n-M). Even counting a pair twice is fine.
At most 2*B^2*L candidates are overfull. Since B<=10n^(1/8),
the number retained is at least
  (m-1)/2 - 1 - 10n^(1/8) - 200n^(5/16) >= m/4
eventually, using m>=n^(15/16).

LIMITS AND OTHER ROUTES. The n/2-scale approach based on
critical pairs (Kneser, then Kemperman) does not apply at
this sublinear density. We instead used a large subset in
a translate of the progression, not an unjustified claim
that A lies in that progression. Green–Ruzsa's full-set
containment is sufficient at fixed density but with a weaker
quantitative rank (https://arxiv.org/abs/math/0505198).
No lower bound on the size of a circular subset in a general
putative counterexample is shown. Hence the remaining issue
is existence of such a core, or a route for diffuse point
sets. The finite checks below are exact checks of the
averaging, asymptotic budget reductions and pair counting;
they do not reprove the imported theorems. No reservation or
publication. Checked the live entry, discussion route, source
and recent papers; no change in general status found.
*/
import assert from "node:assert/strict";
let averages=0;
for(let N=1;N<=7;N++) for(let a=1;a<1<<N;a++) for(let p=1;p<1<<N;p++){
  const counts=Array(N).fill(0),A=[],P=[];
  for(let i=0;i<N;i++){if(a>>i&1)A.push(i);if(p>>i&1)P.push(i);}
  for(const i of A)for(const j of P)counts[(i+j)%N]++;
  const t=counts.indexOf(Math.max(...counts));
  const lift=A.filter(i=>P.includes((t-i+N)%N));
  assert(lift.length===counts[t]);
  assert(lift.length*counts.filter(Boolean).length>=A.length*P.length);
  ++averages;
}
let budgets=0;
for(let t=3n;t<=600n;t++){
  const n=t**16n,m=t**15n,m0=t**14n,L=t,B=10n*t*t;
  assert(m0*m0>=1024n*n*L);
  assert(m>=6n+4n*B+8n*B*B*L);
  ++budgets;
}
let labelCounts=0;
for(let n=5;n<=5000;n++) {
  const heavy=Math.floor((n*(n-1)/2)/(n+1));
  assert(n+1-heavy-1>=Math.ceil(n/4));
  labelCounts++;
}
console.log({averages,budgets,labelCounts});
