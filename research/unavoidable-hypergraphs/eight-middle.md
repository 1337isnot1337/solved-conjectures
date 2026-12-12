# Candidate middle interval for eight-uniform unavoidable hypergraphs

**Unreviewed handoff for [#1815](https://github.com/1337isnot1337/solved-conjectures/issues/1815).** This is a draft, with two computer-assisted selection arguments. It remains to audit the passage to clauses, confirm the host bounds with constants, check the joins and repeat the prior-resolution check before any promotion. The general [Chung–Erdős problem, BDST Question 6.1](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28) remains open.

Let $`\mathrm{un}_8(n,e)`$ be the maximum number of edges in a fixed eight-uniform hypergraph contained in every n-vertex eight-uniform hypergraph of e edges. For $`n^5\le e\le n^6`$ write
```math
 N=n^8/e,\quad H=\log_N n,\quad d=H-1/3,\quad
 K_j=(e/n^j)^{1/(8-j)},\quad X=K_5,\quad B=H-1/4.
```
The proposed order is
```math
 \mathrm{un}_8(n,e)\asymp
 \max\{\min\{K_4\sqrt X,K_3\},X K_4^{2/3}\}.
```
The respective powers of N are $`B+d/2`$ through $`d=1/10`$, $`H-1/5`$ through $`d=7/60`$, and $`d+2B/3`$ through $`d=1/6`$. In e the two internal transitions are $`n^{74/13}`$ and $`n^{52/9}`$. See [adaptive tests](adaptive.md) for the proposed upper bound, improving on [the fixed tests](eight-upper.md).

At the two ends these expressions give $`K_4`$ and $`K_2`$ respectively. The [first interval](first.md) ends at the lower endpoint and the [next interval](interval.md) starts at the upper endpoint. Together with the [dense theorem](README.md) and the dense-to-complete argument in [uniformity seven](uniform-seven.md) with uniformity replaced by eight, this would give the order throughout uniformity eight. No claim is made here for the remaining intermediate intervals of higher uniformities.

## Lower-bound criterion

Use the [tree embedding proof](embedding.md) with branching sizes comparable to $`N^{b_i}`$ at the eight levels. We want one order of the eight coordinates per good outcome, with the rates fixed independently of that outcome. For every monotone supermodular w on the eight coordinates V with $`w(\varnothing)=0`$ and $`w(V)\le1`$, ask for an order with
```math
 w(y_j\mid S_i)\le H-\sum_{h=i+1}^j b_h
 \quad\text{if the sum is positive},\qquad S_i=\{y_1,\ldots,y_i\}.
```
Here $`w(y\mid A)=w(A+y)-w(A)`$. Only prefixes just before a positive level need checking, by increasing increments. Indeed a prefix may be enlarged up to just before the first positive level of the sum without changing that sum.

For clarity, take $`w=F/F(V)`$ with $`F(S)=D(S)+C|S|^2`$ from the embedding proof. Now $`F(V)=\log N+O(1)`$. For a positive sum the conditional point probability is at most a constant times $`N^{-\sum b_h}`$ over that interval. For a zero sum use the trivial bound one instead. Thus the good outcomes supply the same probability bounds as in the tree argument, with no need for a cap on the increments of the normalized function. Choose an order covering a constant fraction of outcomes, prune and draw the small branching tree as there. This gives $`\gg N^{\sum b_i}`$ edges. Floors and fixed rescaling cost constant factors, also at zero rates.

## First two pieces

For $`0\le d\le7/60`$, set
```math
 t=\max\{1/5,1/4-d/2\},\quad p=1/2-t,\quad D=1/3,
 \qquad b=(0,0,0,1/3-t,0,d,0,0).
```
These rates sum to $`H-t`$. It suffices to find disjoint triples Z and Y as the first three and last three positions with
```math
 w(x\mid Z)\le p\quad(x\notin Z),\qquad
 w(y\mid Z)\le t,\quad w(y\mid V\setminus Y)\le D\quad(y\in Y).
```
Indeed $`H-(1/3-t)=d+t\ge p`$ and $`H-d=D`$. If some Z has no increment strictly above t, the [two-position lemma](interval-select.md) with threshold D on the five remaining points gives Y, since $`3D=1`$. Thus a failure must have at least one such strict violation for each Z.

The program [skfree.py](skfree.py) with argument `free` encodes a failure. A variable `at(A,x,c)` means the increment at x over A is strictly above threshold c, indexed in order t, p, D. Omit D for sets of size below five. The predicates are nested and persist on enlargement of A avoiding x. For every one of the 560 ordered disjoint triple pairs at least one required inequality must fail. We add the preceding necessary condition for each Z.

Start a chain at any triple, then add points one at a time. On a step one may skip the charge or take one threshold strictly exceeded there. The rank records the number charged, the number charged at least p capped at two, and the number charged D capped at three. Every reachable rank on a set forces the next rank when the selected violation holds. Forbid five charges, four with at least two at least p, or three D charges. Each would cost strictly more than one by telescoping and monotonicity, since $`5t\ge1`$, $`2t+2p=1`$ and $`3D=1`$. In particular a genuine counterexample induces an assignment by marking exactly the reachable ranks. The `free` run imposes no additional configurations.

## Last piece

For $`7/60\le d\le1/6`$ put
```math
 x=2d/3-1/36,\quad z=B-x,\qquad b=(0,0,x,0,z,x,0,0).
```
The sum is $`B+x=d+2B/3`$. Define
```math
 t=H-B-x=5/18-2d/3,\quad Q=1/4,\quad
 S=H-z=1/2-t,\quad P=H-x=(1-t)/2.
```
We need a pair Z in a four-set F and a triple Y disjoint from F. Use Z first, then the rest of F, then the one point outside both F and Y, then Y. The required bounds are
```math
 \begin{aligned}
 w(u\mid Z)&\le P &&(u\in F\setminus Z),
 \\ w(u\mid Z)&\le Q &&(u\notin F),
 \\ w(u\mid F)&\le S &&(u\notin F),
 \\ w(y\mid Z)&\le t,\qquad w(y\mid F)\le Q,\qquad
 w(y\mid V\setminus Y)\le P &&(y\in Y).
 \end{aligned}
```
Here $`H-x-z=Q`$. The program [eqvalid.py](eqvalid.py) with argument `both` imposes a failure for each of the $`28\cdot15\cdot4=1680`$ choices. As before, all strict hits are nested and monotone. Omit S over sets of size two or three. Starting from every pair, add either zero or a hit on each step. Record the two endpoint sums scaled by 240. For t, Q, S, P the increments are respectively
```math
 (48,40),\quad(60,60),\quad(72,80),\quad(96,100).
```
If both sums reach 240 the true cost exceeds one everywhere on this interval by affine interpolation and strictness. Forbid these ranks. It is enough to forbid a subset of the impossible paths.

### Symmetry used only in the last piece

Represent sets by bit masks, numbering points 1 through 8. If any pair has a t hit, label a pair and an outside point maximizing the real increment globally at size two as the first pair and third point. Otherwise, if any four-set has a t hit, use a global maximizer at size four as the first four and fifth. Otherwise, if any five-set has a P hit, use a global maximizer at size five as the first five and sixth. These are the three guarded implications in the program.

Exchange the first two labels if necessary so $`w(2\mid\{1,3\})\ge w(1\mid\{2,3\})`$. At prefix sizes four through seven choose the next point maximizing the remaining increments. A previously fixed fifth or sixth at its own maximizing prefix already works. If the first five were reserved as a set in the size-five case, every size-four increment is at most t, so all the size-four hit comparisons hold automatically. The exchange preserves all fixed sets of size at least two. Thus the extra comparisons can be realized by relabeling any true failure.

## Reproduction and limits

From this directory with `python-sat==1.9.dev27` and `z3-solver` installed, run

```sh
python3 skfree.py free
python3 eqvalid.py both
python3 adaptive.py
```

CaDiCaL 1.9.5 returned `False` for both failure formulas, with 2,981 and 6,583 variables respectively. The files [free1](../c2-03-archive/mult/mid8/free1) and [eqv](../c2-03-archive/mult/mid8/eqv) record the original outputs. Z3 reported three unsatisfiable systems for the exponent checks, which ignore multiplicative constants. No checked SAT proof certificate, independent mathematical review or Lean verification is claimed. The current scripts are experimental. Use exactly the stated arguments.
