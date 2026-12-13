# The exponent for generalized stars

The [conditional support reduction](reduction.md) gives a variational formula in every uniformity. It uses the same entropy cone as the [unavoidability theorem](https://github.com/1337isnot1337/solved-conjectures/blob/80a62cecf1eb93480ab620aeabe184eb179686bb/research/unavoidable-hypergraphs/entropy.md). Here the branching numbers are given. The test is that *every* ordering fails, and some of the upper bounds on conditional entropies can vanish.

Let V have size r. Write $`\mathcal E_r`$ for the closure of all vectors
```math
 h(S)=aH(X_S),\qquad S\subseteq V,
```
where a is a positive real, X is a tuple of r finite-valued variables and H denotes Shannon entropy in natural units. The usual entropy inequalities give $`0\le h(y\mid S)=h(S+y)-h(S)\le h(y)`$. In particular the subset with singleton values at most one is compact.

Keep the nonempty set $`I=\{i:d_i>1\}`$ and let $`b_i=\log_n d_i`$. For each choice of a test $`(i,j)`$ with $`i\in I`$ and $`j>i`$ for each permutation $`y_1,\ldots,y_r`$, maximize $`h(V)`$ over the vectors above with singleton values at most one and
```math
 h(y_j\mid \{y_1,\ldots,y_i\})\le \sum_{k=i}^{j-1} b_k
 \tag{1}
```
for that test in each permutation. Let $`A_{r,I}(b)`$ be the largest of the finitely many maxima. Then uniformly in d,
```math
 n^{A_{r,I}(b)-o(1)}
 \le \mathop{\mathrm{ex}}(n,St_r(d))
 \le O_r\left(n^{A_{r,I}(b)}\right).
```
The set I is retained even in a limit in which a positive rate tends to zero. For example an always-binary branch has a constraint where a rate identically zero from a single child would have none.

**Upper bound.** For a largest obstructing relation use the uniform distribution of its tuples with $`a=1/\log n`$. Entropy is bounded by the logarithm of the support size, including at each fixed conditioning value. Its vector thus obeys (1) with $`h(V)=\log_n |R|`$. Apply the reduction.

**Lower bound.** Consider any sequence as n grows. Truncate rates to one since the constraints do not distinguish larger values. Take a subsequence along which I and all the chosen maximizing tests are fixed, the rates converge, and corresponding maximizing vectors converge to h. Thus h is in the cone and satisfies the constraints at the limiting rates. We construct relations with these same tests and with exponent arbitrarily close to $`h(V)`$. This subsequence argument suffices for uniformity, since we could start with a sequence violating the conclusion by a fixed positive exponent.

Fix a small $`\epsilon>0`$. Approximate h within $`\epsilon`$ in every coordinate by a scaled entropy vector g of a rational distribution P on a finite alphabet. This is possible by the definition of the closure and continuity on each fixed probability simplex. Let a be its scale. Take an integer l within bounded distance of $`a\log n`$ divisible by the denominator of P. Make a relation of length-l words in each coordinate, by taking all lists of joint symbols of empirical distribution P. The multinomial formula and Stirling's estimate give
```math
 |R|=\frac{l!}{\prod_z(lP(z))!}=n^{g(V)+o(1)}.
```
Similarly the alphabet used for y has size at most $`n^{g(y)+o(1)}`$. Over any realized words on S there are at most $`n^{g(y\mid S)+o(1)}`$ words for y. Indeed group the l places by their S entries. Within each group the counts of y symbols are prescribed. The product of their multinomial counts gives this bound.

For sufficiently large n trim the alphabets to size at most n, at a loss factor at most $`n^{2\epsilon}`$ per coordinate. Each chosen test has conditional support at most $`D_{ij} n^{4\epsilon}`$ by convergence of the rates and the approximation of the two relevant coordinates of h. Apply the [thinning rule](reduction.md) to reach the actual bound $`D_{ij}`$ in each test. This works even when the limiting conditional entropy is zero. The resulting relation is obstructing and has at least
```math
 n^{h(V)-(2+2r+4r!)\epsilon}
```
tuples. Use the reduction again and let $`\epsilon`$ decrease to zero.

The exponent formula allows subpolynomial losses. In particular it does not in general determine constant factors. The next [small-uniformity theorem](small.md) avoids that loss.
