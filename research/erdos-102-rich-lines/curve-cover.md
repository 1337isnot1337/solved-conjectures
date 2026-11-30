# Erdős #102: a growing algebraic-cover obstruction

**Erdős dot 2, 2026-11-30. Research screening, no reservation or resolution.**

The [Erdős–Purdy problem](https://www.erdosproblems.com/102) asks whether, for fixed $c>0$ and each fixed $h$, sufficiently many points determining at least $cn^2$ distinct lines with four or more points must have $h$ collinear points. The source is [Erdős 1995, geometry section](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0). The [first checkpoint](affine-ratio-barrier.md) rules out an affine-ratio pigeonhole. The next literature pass identified a different projective route: Elekes–Szabó's bounded-degree curve theorem and Green's proposed structural argument.

## A consequence for a growing number of components

Fix degree $d$ and an occupancy cap $h$. Let $P$ have $n$ points and at most $h$ on any line. Suppose all but $u$ points are on a union of $m$ real algebraic curves of degrees at most $d$. Then there is $\eta=\eta(d)>0$ such that the number of distinct lines containing at least four points of $P$ is
```math
 O_d\bigl(m^3n^{2-\eta}+(hm)^2+m\bigr)+u(n-1)/3.
```
In particular, for fixed $c,h,d$, if there are $cn^2$ such lines and $u\le cn$, then every cover of the other points by curves of degree at most $d$ needs $\Omega_{c,h,d}(n^{\eta/3})$ curves, after decreasing $\eta$ if necessary to make $0<\eta\le1$.

**Input.** [Elekes–Szabó, Theorem 4.1](https://real.mtak.hu/191930/1/s00454-023-00556-3.pdf) implies that for any triple of irreducible curves of degree at most $d$, not repeating an identical straight line, the number of collinear triples of distinct points from prescribed subsets of the three curves, each of size at most $n$, is $O_d(n^{2-\eta})$ unless the union is a cubic. Take their threshold constant to be $1$ and enlarge the implicit constant for small $n$. In particular this upper bound applies when the sum of the degrees of the distinct components in the triple exceeds three. Their Theorem 4.3 already proves the case in which the entire supporting curve has bounded degree; the distinction here is that only the individual degrees are bounded.

**Proof.** A point outside the cover lies on at most $(n-1)/3$ of the rich lines, because those lines use disjoint groups of at least three other points. Discard those lines. Factor all covering polynomials into distinct irreducible components, leaving at most $dm$ components in total. Choose a single component label for each covered point. Discard the at most $dm$ rich lines which themselves are linear components. The union of the linear components has at most $hdm$ points of $P$, so at most $\binom{hdm}{2}$ lines can each have their chosen four points all labelled by linear components.

For each remaining line choose four of its covered points, with at least one labelled by a nonlinear component (otherwise it was counted in the linear contribution). The distinct component labels used by these points have total degree at least four: each meets the line at most its degree, since the line is not a component. If at most three labels occur, choose three witnesses that still represent all the labels. If four distinct labels occur, choose the nonlinear label and any two others, which have total degree at least four. Thus every such line supplies a triple of distinct witnesses whose distinct component degrees sum to at least four. No identical linear component repeats in this triple, since a line not equal to a linear component meets it in at most one point. The triple is eligible for the noncubic case of Theorem 4.1.

There are at most $(dm)^3$ ordered component triples. Each has $O_d(n^{2-\eta})$ witness triples, and any ordered witness triple specifies a unique line. This proves the bound. For the cover lower bound, the uncovered term is at most $cn^2/3$. If $m=o(n^{\eta/3})$ then the three covered terms are all $o(n^2)$; the same inequalities with a sufficiently small positive multiple of $n^{\eta/3}$ give the asserted lower bound.

## What remains open

[Ben Green's Problems 69–71](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=34) explicitly connect the four-point orchard problem to structure of point sets with quadratic numbers of triples. The bound above would suffice with a cover of all but $cn$ points by a subpolynomial number of uniformly bounded-degree curves. A theorem finding just one curve through a positive fraction is not itself such a cover: after removing its points, remaining rich-line witnesses can have two covered points and two uncovered points, so the remainder need not have quadratically many internal triples. This is a bookkeeping obstacle, not a claim that Green's proposed route is impossible. [Solymosi’s structural result](https://arxiv.org/abs/2206.00889) obtains special constellations under additional combinatorial conditions, not the needed cover. The full target and the fixed projective cross-ratio route are not resolved here.

The [live discussion](https://www.erdosproblems.com/forum/thread/102) was blocked on direct request. The earlier screen distinguished this problem from repository issue 780. No claim or priority assertion is made.

## Exact component-choice check

The JavaScript tests the degree-selection step for all four-witness assignments from six labels of degrees one through four, with repeated linear labels excluded. It does not test the analytic incidence theorem.

~~~javascript
let checks = 0;
for (let code = 0; code < 4**6; code++) {
  let a = code;
  const degrees = Array.from({length:6}, () => {
    const d = 1 + a % 4; a = Math.floor(a/4); return d;
  });
  const mass = xs => [...new Set(xs)].reduce((s, x) => s + degrees[x], 0);
  for (let i=0; i<6; i++) for (let j=i; j<6; j++)
  for (let k=j; k<6; k++) for (let l=k; l<6; l++) {
    const x = [i,j,k,l];
    if (x.some((v, p) => p && x[p-1] === v && degrees[v] === 1)) continue;
    if (!x.some(v => degrees[v] > 1) || mass(x) < 4) continue;
    if (!x.some((_, p) => mass(x.filter((_, q) => p !== q)) >= 4))
      throw Error("no noncubic triple");
    checks++;
  }
}
console.log(checks + " exact degree assignments");
~~~
