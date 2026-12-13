# Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

The coefficient factors in terms of open and closed wedges. Let # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

W_H=\sum_x\binom{d_H(x)}2`$ and # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

T_H=3\cdot\#\{\text{triangles of }H\}`$, and define # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

W_F,T_F`$ likewise. Since each triangle contributes an edge in the neighborhood of each of its three vertices,
# Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

\sum_{x,u}C_{xu}=2(W_H W_F-T_H T_F).`$
For example, suppose the mean degrees are at least # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

\alpha a`$ and # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

\beta b`$, with # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

\alpha a,\beta b\ge2`$, and # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

ab\ge\lambda n`$. If # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

T_HT_F\le(1-\delta)W_HW_F`$, convexity of # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

d(d-1)/2`$ gives # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

W_H\ge n\alpha^2a^2/4`$ and # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

W_F\ge n\beta^2b^2/4`$. The preceding aggregate condition holds with # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

\nu=\delta\alpha^2\beta^2\lambda^2/8`$. In particular one triangle-free input suffices for the wedge-deficit hypothesis with # Compatible-pair overlap reserve after a BEC fixing round

**Status:** Partial toward the large-degree BEC packing argument of Kim and Liu. The theorem gives an expectation and positive-probability overlap reserve, not residual minimum degree or a packing. Direct written self-audit; no independent review, Lean certification, or priority claim.

Let H and F be simple n-vertex graphs with respective maximum degrees $`a,b\ge8`$ and $`(a+1)(b+1)\le n+1`$. Use [Kim–Liu's random tentative bijection and clean thinning](https://arxiv.org/html/2612.10346v1), initially with no previously fixed vertices. For a uniform bijection $`\phi`$, a vertex y is clean if no neighbor is mapped to a neighbor of $`\phi(y)`$. If $`q(y,v)`$ denotes the conditional probability that y is clean given $`\phi(y)=v`$, fix each clean y with conditional probability $`\gamma/q(y,\phi(y))`$, using independent uniform marks. Here take $`0<\gamma\le \mathrm e^{-9}/6`$. Write A for the set fixed, and note that every conflict has both endpoints outside A.

For a row x and a target u let $`Z_{xu}`$ be the number of y in $`A\cap N_H(x)`$ with $`\phi(y)\in N_F(u)`$. This is the multiplicity with which fixed neighbors forbid the pair xu. Write $`E_{xu}`$ for the event that x remains unfixed and u is not the image of a fixed vertex. Set
$`C_{xu}
=\binom{d_H(x)}{2}d_F(u)(d_F(u)-1)
 -2e(H[N_H(x)])e(F[N_F(u)]).`$
Then
$`\mathbb E\big[(Z_{xu}-1)_+\mathbf 1_{E_{xu}}\big]
\ge
\frac{\mathrm e^{-8}\gamma^2}{2n(n-1)}C_{xu}.`$
In particular, an edge count within one neighborhood penalizes the lower bound only when the other neighborhood also has edges. If either graph is triangle-free, the subtraction vanishes for all entries. If both neighborhoods are cliques, the compatible-pair count is zero. More generally, a zero count means overlap is impossible for every conflict-free partial fixing, since any two contributors produce a compatible pair. Conversely, a positive count gives positive probability of two contributors even with both endpoints of the tested entry still unfixed.

## Single and joint clean probabilities

The one-vertex conditional probability satisfies $`q(y,v)\ge\mathrm e^{-1}`$. Indeed, condition on the pair $`y\mapsto v`$. The images of its neighbors form a uniform subset in the remaining $`n-1`$ positions, and $`N_F(v)`$ does not contain v. In the product for avoiding that set, all denominators are at least $`n-a\ge(a+1)b`$ by the exact BEC inequality. Each factor is at least $`a/(a+1)`$ and there are at most a factors. Thus a clean vertex is fixed whenever its uniform mark is at most $`\gamma`$, and no vertex is fixed if its mark is above $`\mathrm e\gamma`$. The unconditional probability of fixing any prescribed pair $`y\mapsto v`$ is $`\gamma/n`$.

Now fix distinct vertices y,z of H and distinct images v,w of F, and condition on those two placements. Call the pair compatible when it is not the case that both yz and vw are edges. This compatibility is precisely the requirement for no conflict between the two already placed vertices. To make both y and z clean, expose images of the remaining vertices in $`(N_H(y)\cup N_H(z))\setminus\{y,z\}`$, in any order. At each exposure at most $`2b`$ images are forbidden; the number available is at least $`n-2a-1\ge 3n/4`$, using $`b\ge8`$ and $`n\ge ab+a+b`$. The conditional rejection probability is therefore at most $`8b/(3n)\le 8/27<1/3`$, using $`a\ge8`$. The log of each acceptance probability is at least minus three halves its rejection bound, by integrating $`1/(1-t)`$ to that bound. With at most $`2a`$ exposures the probability of joint cleanliness is at least $`\exp(-8ab/n)\ge\mathrm e^{-8}`$. Write $`c=\mathrm e^{-8}`$.

## Counting disjoint events with exactly two hits

For fixed x and u, select an unordered pair of distinct neighbors y,z of x, and a compatible ordered assignment of those two to distinct v,w in $`N_F(u)`$. The ordering of y,z can be fixed once by an arbitrary vertex ordering. Such choices are counted exactly by $`C_{xu}`$. Under these two prescribed placements, the expected number of other x-neighbors having images in $`N_F(u)`$ is
$`\frac{(d_H(x)-2)(d_F(u)-2)}{n-2}\le1.`$
The inequality follows from $`ab+a+b\le n`$; the formula is used only when both local degrees are at least two.

Require both selected vertices to have marks at most $`\gamma`$. Forbid marks at most $`\mathrm e\gamma`$ on any other x-neighbor mapped into $`N_F(u)`$, and also on x and on $`\phi^{-1}(u)`$. The latter two need only be counted once if equal. Neither is y or z: the graph H has no loop at x and the graph F has no loop at u. Conditional on the prescribed placements, the expected size of the set of vertices on which these low marks are forbidden is at most three. By the union bound, the probability of any such low mark is at most $`3\mathrm e\gamma\le c/2`$. This estimate applies even conditioned on the selected pair having low marks, since the sets exclude y and z and the selected marks are independent of the tentative permutation. Joint cleanliness then holds together with the mark exclusions with probability at least $`c/2`$ in the remaining randomness.

This guarantees $`Z_{xu}=2`$ and $`E_{xu}`$. A prescribed pair of distinct placements has probability $`1/[n(n-1)]`$, and the two selected low marks have probability $`\gamma^2`$. Events for different compatible pair assignments are disjoint: the two actual fixed contributors and their images identify the pair assignment. Summing proves the estimate.

## Aggregate consequence and limitations

Let $`S=\sum_{x,u}(Z_{xu}-1)_+\mathbf 1_{E_{xu}}`$. Deterministically,
$`S\le\sum_{x,u}Z_{xu}=\sum_{y\in A}d_H(y)d_F(\phi(y))\le nab\le n^2.`$
If $`\sum_{x,u}C_{xu}/[n(n-1)]\ge\nu n^2`$, set $`\kappa=c\gamma^2\nu/2`$. The expectation bound gives $`\mathbb E S\ge\kappa n^2`$, so $`S\ge\kappa n^2/2`$ with probability at least $`\kappa/2`$. Thus there is a constant-scale aggregate reserve where the compatible-pair mass is macroscopic. The estimate does not distribute the reserve uniformly by row or over arbitrary large cuts. Nor does it control the interaction between the reserve and residual degree caps tightly enough for the rotation lemma. Those are separate requirements for a packing.

\delta=1`$. This entails a macroscopic aggregate reserve in this range, not any uniformity across cuts or vertices.

## Audit and attribution

The fixing rule is the uniform-marginal thinning in [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1). Their paper identifies the exact-threshold all-bijections gap and gives fixed-slack and exact bounded-degree packing results; [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) also treat exact large-order packing with one bounded degree. [Allen–Böttcher–Skokan–Sudakov](https://arxiv.org/abs/2607.17808v2) concern packing for bipartite source graphs in their stated degree range, not this overlap reserve. The audit checked conditioning on two placements, differences between the two mark cutoffs, the exclusion of both endpoints from the fixed matching, disjointness of the two-hit events, and the aggregate normalization. A bounded search did not verify a prior statement of this particular reserve. No priority or unrestricted BEC claim is made.
