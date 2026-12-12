# A line construction with small independent sets around every point

[Erdős 813](https://www.erdosproblems.com/813) · [Earlier line obstruction](QUADRANGLE-BLOCK-BARRIER.md) · [Sources](TWO-THRESHOLDS-AUDIT.md) · [Exact checks](check_spherical_lines.py) · [Issue 925](https://github.com/1337isnot1337/solved-conjectures/issues/925)

**Partial result, 12 December 2026.** Work in the complement formulation. A diamond has a core edge and two tips adjacent to both endpoints of the core. The Moser spindle $H_7$ comprises two diamonds sharing one tip, with an edge between the two remaining tips. We forbid ordinary copies, allowing extra edges. By [Bucić and Sudakov, Lemma 3.6](https://doi.org/10.1007/s00493-023-00023-w), forbidding $K_4$ and $H_7$ ensures every seven vertices contain an independent triple. The question asks for independence number below the square root by a fixed power.

We construct graphs with both exclusions that beat the square-root threshold simultaneously for **minimum degree** and **independence in every neighborhood**, in the required opposite directions. In fact the neighborhood bound holds on the union of all host lines through the point, even before restricting to neighbors. We also give a sufficient incidence condition for the global problem. The example misses that condition and has global independence number asymptotic to $n^{2/3}$.

## 1. Statement

Use a system of lines, each with $m$ points. Two points lie on at most one common line. Every three pairwise collinear points lie on a common line. For a point $v$ write $D_v$ for the number of lines containing it and $U_v$ for the union of those lines together with $v$. Let

```math
 b=0.0116,\qquad c=0.012 .
```

**Theorem.** Suppose $m$ is sufficiently large and the number $n$ of points is at most $m^C$ for a fixed $C$. There is a graph $G$ supported on collinear pairs, containing neither $K_4$ nor $H_7$, with

```math
 \deg_G(v)\ge D_v m^{1-b},\qquad
 \alpha(G[U_v])\le 1+D_v m^{1-c} \quad\text{for all }v. \tag{1}
```

For the following global bound fix an integer $1\le t\le n$. For $S$ a set of $t$ points put $j_L=|S\cap L|$ and

```math
 W(S)=\sum_{L:j_L\ge2} j_L \min\{1,(j_L-1)m^{-b}\}.
```

If every such $S$ either has some $j_L>m^{1-c}$ or satisfies

```math
 W(S)\ge 512\,t\log(en/t), \tag{2}
```

one may require $\alpha(G)\lt t$ as well. Thus the missing global requirement can be stated just in terms of the line system. No assumption of independent edges within a line is involved.

**Example.** For all sufficiently large prime powers $q$ we give such systems on $n=q^3$ points and graphs with

```math
 \delta(G)\ge n^{1/2+1/15000},\qquad
 \max_v\alpha(G[U_v])\le 2n^{1/2-1/15000},
 \qquad \alpha(G)=(1+o(1))n^{2/3}. \tag{3}
```

There is a reason to test the whole $U_v$. No two points from different lines through $v$, other than $v$ itself, can be collinear. Independent sets from those lines with $v$ deleted can always be combined. A construction using a graph on each line therefore needs a gap between degree and **global** independence on the individual lines. A bound restricted to the neighbors on each line would leave a second obstruction. The high-dimensional sphere supplies the stronger gap.

## 2. The graph on one line

Let $d=\lfloor(\log m)/12\rfloor$. Give the $m$ points independent uniform labels on the unit sphere in $`\mathbb R^d`$. Join a pair when its labels have inner product at most $-a$, where $a=49/100$.

**Exclusions.** The squared length of a sum of four pairwise adjacent labels would be at most $4-12a\lt0$. In a triangle the squared length of the sum is at most $3-6a$. Consequently the labels at the two tips of a diamond have Euclidean distance at most $`2\sqrt{3-6a}`$, by subtracting the two triangle sums. The two outer tips in a spindle would have distance at most

```math
 4\sqrt{3-6a}\lt\sqrt{2+2a},
```

whereas an edge requires distance at least $\sqrt{2+2a}$. This proves both exclusions for every labeling.

**Degree.** For a fixed label the probability $p$ that a fresh label is adjacent is

```math
 p=(1-a^2)^{d/2+o(d)}
   =m^{\log(1-a^2)/24+o(1)} .
```

This follows by integrating the first-coordinate density proportional to $`(1-z^2)^{(d-3)/2}`$ from $a$ to 1, taking just the first $1/d$ for a lower bound. The normalizing constant has logarithm $O(\log d)$. Since $-\log(1-a^2)/24\lt b$, the conditional binomial mean $(m-1)p$ exceeds $2m^{1-b}$ for large $m$. A Chernoff bound and a union bound over the vertices give minimum degree at least $m^{1-b}$ except with probability smaller than every inverse power of $m$.

**Independence.** Fix $\rho=1/2000$ and take a Euclidean $\rho$-net on the sphere with at most $`(1+2/\rho)^d=4001^d`$ points. This follows by packing disjoint balls of radius $\rho/2$ about a maximal separated set. Each independent set has its labels in a union of the corresponding closed balls on the sphere, taking one ball for each label. The Euclidean diameter of this union is at most

```math
 \sqrt{2+2a}+4\rho\lt \sqrt{2.99}.
```

The [spherical isodiametric theorem of Böröczky and Sagmeister, Theorem 1.2](https://arxiv.org/pdf/1812.09753#page=1), bounds its measure by that of a cap of angular radius $`\arcsin(\sqrt{2.99}/2)`$. Indeed the angular diameter is at most twice this radius, strictly less than $\pi$. The cap estimate just used bounds its probability by

```math
 (2.99/4)^{d/2+o(d)}=m^{\log(2.99/4)/24+o(1)} .
```

Here $-\log(2.99/4)/24>c$. For any fixed eligible union of balls, the expected number of labels in it is $o(m^{1-c})$. The chance it receives at least $m^{1-c}$ labels is at most $`\exp(-m^{1-c})`$ for large $m$ by the binomial upper tail. There are at most $`2^{4001^d}`$ unions and $`4001^d\le m^{(\log 4001)/12}=o(m^{1-c})`$. The union bound gives independence number at most $m^{1-c}$ with the same superpolynomial probability guarantee.

## 3. Simultaneous bounds on the line system

Use the preceding experiment independently on all lines, with fresh labels even at a shared point. There are at most $n^2$ lines. The estimates in Section 2 therefore hold on every line with probability tending to one. The degree contributions through any point are disjoint, and we can bound an independent set in $U_v$ by summing its restrictions to the lines and allowing one for the point. This proves (1).

As in the [localization argument](QUADRANGLE-BLOCK-BARRIER.md#forbidden-graphs-localize-to-a-line), every triangle lies on one line. Two triangles sharing an edge use the same line. This localizes a four-clique or a diamond. For a spindle the outer tips would have to be collinear with each other and each with the shared tip, so both diamonds lie on the same line. Section 2 excludes all these cases.

For the global statement we need the probability that $j$ fixed points on a line span no edge. We show it is at most

```math
 \exp\big(-j\min\{1,(j-1)p\}/128\big) \qquad(j\ge2). \tag{4}
```

For large $m$ put $h=\lfloor1/(8p)\rfloor$, so $p(h-1)\ge1/16$. First take $j\le h$ and list its pairs in any order. Consider a particular pair $xy$ and condition on absence of the earlier edges disjoint from $xy$. Its labels are still independent and uniform. Even fixing all labels outside the pair, the chance that $xy$ is an edge and that a particular earlier pair meeting it is also an edge is $p^2$. To see this, first test the shared endpoint against the fixed outside label and then the other endpoint against the shared one.

There are at most $2j$ earlier pairs meeting $xy$. Thus, under the disjoint conditioning, the probability that $xy$ is an edge and none of those earlier pairs is an edge is at least $p-2jp^2\ge p/2$. Further conditioning on their absence only increases this lower bound for the edge probability, since the denominator is at most one. Hence the probability of no edge is at most $`\exp(-p j(j-1)/4)`$. All these conditionings have positive probability, for instance by keeping all labels in a sufficiently small cap.

If $j>h$, use $`\lfloor j/h\rfloor\ge j/(2h)`$ disjoint groups of size $h$. These tests are independent and give the bound $`\exp(-jp(h-1)/8)`$. This proves (4) in both ranges.

For fixed $S$ multiply (4) over lines. Since $p\ge m^{-b}$, the resulting bound is $`\exp(-W(S)/128)`$. For sets satisfying (2), the sum of these probabilities is at most

```math
 \binom nt\exp(-4t\log(en/t))\le\exp(-3t\log(en/t))=o(1).
```

Every remaining set has too many points on a line on the high-probability event of Section 2. This proves the global assertion.

## 4. A test on the moment curve

Take the affine space $`\mathbb F_q^3`$ with $q$ a large prime power. Choose

```math
 D=\lceil q^{0.5118}\rceil
```

distinct slopes $u$ and take all affine lines parallel to the vectors $`(1,u,u^2)`$. Any two distinct points lie on at most one of these lines. A noncollinear triangle would give a linear dependence between three different directions, impossible by the Vandermonde determinant. Each point belongs to $D$ lines of size $m=q$. Thus (1) gives degree at least $`q^{1.5002}`$ and independence in each $U_v$ at most $`1+D q^{0.988}\le2q^{1.4998}`$ for large $q$.

Every plane of constant first coordinate is independent, being met by every line in one point. To see the matching asymptotic upper bound for the random construction, put $`t=\lceil(1+q^{-1/4})q^2\rceil`$. In each direction, the $q^2$ parallel lines partition the points. Summing $`(j_L-1)_+`$ gives at least $t-q^2$ in that direction. Consequently

```math
 W(S)\ge q^{-b}D(t-q^2)\gg t q^{0.5118-b-1/4}
```

for every $t$-set, so (2) holds. This proves (3).

The obstruction in this example is global. A plane of constant first coordinate has $W(S)=0$ for all its subsets, however the labels on the lines are chosen. To settle the construction side this way one would need a different line system satisfying (2) or the large-line alternative already for $`t\ll n^{1/2-\varepsilon}`$ for some fixed $\varepsilon>0$, at all sufficiently large orders or a suitably dense sequence of orders. Nothing here produces that system.

## Sources and verification

The question, its [published formulation as Question 4.2](https://people.math.ethz.ch/~sudakovb/local-to-global-independent-sets.pdf#page=31) with the opposite direction tested, and the [prior-art audit](TWO-THRESHOLDS-AUDIT.md) identify the target. The [12 December refresh](https://github.com/1337isnot1337/solved-conjectures/issues/925#issuecomment-7652532917) describes the search limits. Additional searches for the Moser spindle with spherical graphs, local independence in Ramsey constructions and line systems did not turn up this combination. The spherical isodiametric inequality, the [use of spheres in Ramsey–Turán constructions](https://arxiv.org/pdf/1109.4428#page=7), the Vandermonde directions and the localization step are prior ideas. The contributions here are the simultaneous line bounds for both exclusions, the capped incidence test (2) and the example separating the local requirements from the global one.

The [finite checks](check_spherical_lines.py) certify the strict numerical comparisons by rational bounds and enumerate small instances of the incidence and counting assertions. They do not verify an asymptotic graph family by computation. Written proof with author checks, no independent review or Lean verification.
