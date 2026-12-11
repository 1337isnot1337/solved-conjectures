# Additive energy of possible counterexamples to Erdős 963

The [explicit uniform estimate](PROOF.md) leaves a gap of six elements in [Erdős 963(ii)](https://www.erdosproblems.com/963). Here we show that every possible counterexample must also have many equal pair sums. The [scope and review record](REVIEW.md) applies to both proofs.

Let $A$ be a set of $n\ge1$ real numbers. Let $d(A)$ be the maximum size of a subset whose subset sums are all distinct. Write
```math
 E_t(A)=\#\{(a_1,\ldots,a_{2t})\in A^{2t}: a_1+\cdots+a_t=a_{t+1}+\cdots+a_{2t}\}.
```
Repetitions are allowed. Put $\eta=E_2(A)/n^3$. All logarithms are to base two.

**Theorem.** With an absolute implicit constant,
```math
 d(A)\ge\log n+\frac{19}{100}\log(1/\eta)-O(1).
```

In particular, for each fixed $C$ there is a $c(C)\gt0$ such that $d(A)\le\log n+C$ implies $E_2(A)\ge c(C)n^3$. This applies to every possible counterexample, and with a changed constant to every subset of such a set whose relative size is bounded below. The constant obtained here is very small. The [explicit guarantee](PROOF.md) is more useful when $\eta$ is bounded away from zero.

## Setting the parameters

It is enough to treat positive integers. For real inputs first take a rational linear map of their rational span into $\mathbb Q$ preserving distinctness and all pair-sum inequalities, and clear denominators. This is possible by avoiding finitely many proper hyperplanes. It preserves all real ternary relations, so dissociated subsets in the image lift to the original inputs. Take the larger of the positive and negative parts and reverse the sign in the latter case. For $n\ge2$ this keeps at least $n/3$ entries and increases normalized energy by a factor of at most 27.

For the rest of the proof $A$ is a positive integer set. We have $1/n\le\eta\le1$. By the uniform bound it suffices to work as $\eta\to0$. All estimates below have absolute constants. Set
```math
 D=33,\qquad S=\eta^{-1/15},\qquad
 k=\lfloor\log(n/S)\rfloor,\qquad
 y=\frac1{4\log S},\qquad T=n2^{-k}y^D .
```
Thus $S\le n^{1/15}$, $S y^D\le T\lt2S y^D$, $T\to\infty$ and $T^{15}\eta\le1$ for sufficiently large $S$.

## A random box and its lower levels

Start with $D$ zero counters. At step $j=1,\ldots,k$ increase counter $i(j)=1+((j-1)\bmod D)$ by one. Let $m_i(j)$ be the counters after step $j$, and put $m_i=m_i(k)$. The counters differ by at most one at every stage.

Choose independent uniform $\alpha_i\in[0,1)$. Write
```math
 F_i(a)=\lfloor 2^{m_i}a\alpha_i+1/2\rfloor,\qquad
 e(a)=2\max_i |2^{m_i}a\alpha_i-F_i(a)|.
```
For step $j$ demand that every $F_i(a)$ be zero modulo $2^{m_i(j)}$, except that $F_{i(j)}(a)$ must be half its modulus modulo that modulus. Also demand $e(a)\lt x_j$ where
```math
 x_j=(1-2^{-1/(2D)})\,2^{-(k-j)/(2D)}.
```
These steps require disjoint classes of elements and $\sum_j x_j\le1$. Finally let $Y$ consist of all $a\in A$ with every $F_i(a)$ zero modulo $2^{m_i}$ and $e(a)\lt y$. It is disjoint from the step classes.

If all steps are occupied, we may take one element per step and adjoin **any** dissociated subset of $Y$ of size at most $4\log S$. Indeed, the sum of the $e$ values is less than 2. A ternary zero sum therefore induces an exact zero sum of the integer labels in each coordinate, since the integer error has absolute value below 1. The first step used would be the sole nonzero contributor modulo its increased modulus. A relation using only $Y$ is excluded by the choice there.

### Probability of filling the steps

For a step $j$ with error threshold $x$, each coordinate specifies a circle interval of length $w_i=x2^{-m_i(j)}$ for $`a\,2^{m_i-m_i(j)}\alpha_i`$ modulo one. Its center is either zero or one half. The same description works with $j=k$, all centers zero and $x=y$ for $Y$. The expected count in either case is $\mu=n x^D2^{-j}$.

For distinct $a,b$, put $M=\max(a,b)/\gcd(a,b)$. In a given coordinate the probability of both hits is at most $w_i(w_i+1/M)$. After dividing out the gcd the multiplier is still uniform on the circle. Conditional on the larger reduced product modulo one, the smaller product is uniform on a translate of the grid of mesh $1/M$, by coprimality.

Let $Z$ denote the count in question. The probability of a pair of hits divided by the squared single probability is at most $(1+u/M)^D$ with $u=2\cdot 2^{j/D}/x$. There are at most $2nM$ ordered pairs at each $M$. Averaging $1/M$ over all pairs with denominator $n^2$ gives $O(n^{-1/2})$ by splitting at $\sqrt n$. For $1/M^2$ this gives $O((1+\log n)/n)$ by splitting at $n$, and for each power at least three it gives $O(1/n)$. Hence
```math
 \frac{\mathop{\mathrm{Var}} Z}{\mu^2}
 \ll \frac{u}{\sqrt n}+\frac{u^2(1+\log n)}n+\frac1\mu.
```
Here $u^D/n=2^D/\mu$ also covers the higher powers.

For the steps, $u\ll n^{1/D}$ and $`\mu\gg S\,2^{(k-j)/2}`$. The sum of the variance bounds over the steps is $o(1)$ as $S\to\infty$. For $Y$ we have $\mu=T$ and $u=2(n/T)^{1/D}$, so its bound is also $o(1)$. Chebyshev's inequality and a union bound show that with probability tending to one every step is occupied and $|Y|\ge T/2$.

## Bounding the sixteenth energy of the box

We claim
```math
 \mathbb E E_{16}(Y)\ll T^{16}. \tag{1}
```
This is the main point of the proof. The estimate includes all repeated coordinates and all proportionalities among the entries.

Fix a tuple $\mathbf a\in A^{32}$ counted by $E_{16}(A)$. Write $w=\max_i y2^{-m_i}$ and $L=\lfloor1/(2w)\rfloor$. We have $L^{-D}\asymp T/n$ by the balance of the counters. Let
```math
 \Lambda=\{\mathbf v\in\mathbb Z^{32}:\mathbf v\cdot\mathbf a=0\}.
```
In one coordinate, membership of every entry requires $`\|\alpha_i a_j\|_{\mathbb R/\mathbb Z}\lt w/2`$ for all $j$. The Fejér kernel
```math
 K_L(z)=L^{-1}\left|\sum_{b=0}^{L-1}e^{2\pi i b z}\right|^2
```
is at least $4L/\pi^2$ in that interval by the elementary sine bounds. Its Fourier coefficients are in $[0,1]$ and vanish at frequencies of magnitude at least $L$. Integrating the product of the 32 kernels therefore bounds the one-coordinate probability by
```math
 O\big(L^{-32}\,|\Lambda\cap[-L,L]^{32}|\big).
```

Greedily choose independent vectors $\mathbf v_1,\ldots,\mathbf v_h$ of smallest successive sup norms $\lambda_i$ in $\Lambda$ up to norm $2L$. At each step choose a shortest vector outside the span of the previous choices. Put $r=32-h$. We have $1\le r\le31$ because the tuple is nonzero and its defining signed sum gives a relation of norm one. Then
```math
 |\Lambda\cap[-L,L]^{32}|\le\prod_{i=1}^h (4L/\lambda_i).
```
To see this, refine the points by residue classes modulo $2^b$ for $b=0,1,\ldots$. Within one class subtract a representative and divide by $2^b$. The differences lie in $\Lambda$ with norm at most $2L/2^b$. Their rational rank is at most the number of $\lambda_i\le 2L/2^b$ by the greedy choice. Their rank modulo two is no larger, by the minor criterion. Thus the number of children of that class is at most two raised to this number. Multiply over all refinements until the points are separated. Each $\lambda_i$ contributes a factor at most $4L/\lambda_i$.

By independence the probability of the tuple lying in $Y^{32}$ is at most
```math
 O\left((T/n)^r\prod_{i=1}^h\lambda_i^{-D}\right).
```
For any fixed list of independent relation vectors so obtained, bound the number of possible tuples by counting **all** solutions of those linear equations in $A^{32}$. There are $r$ free coordinates and the rest are rational linear forms in them. The original signed relation belongs to the span of the equations, since its norm is one. Every free variable must therefore occur in a dependent coordinate, as its coefficient in the original signed relation is nonzero.

* If $r\le16$ the trivial bound $n^r$ suffices.
* If $17\le r\le21$ some dependent coordinate involves at least two free variables, since $32-r\lt r$. Fix the other free variables. For nonzero rational $u,v$ and fixed $c$, the number of $x,z\in A$ with $ux+vz+c\in A$ is at most $\sqrt{n E_2(A)}$. Indeed the squared multiplicities of $ux+vz$ sum to at most $E_2(A)$ by Cauchy–Schwarz on the two difference-count functions of $uA$ and $vA$. Apply Cauchy–Schwarz once more on $A-c$. This gives at most $`\sqrt\eta\,n^r`$ tuples.
* If $22\le r\le31$, some dependent coordinate involves at least three free variables because $2(32-r)\lt r$. Fix all but three. The number of choices for those three is at most $E_2(A)$ by applying Cauchy–Schwarz to the two pair-sum multiplicities in the resulting four-variable equation. Both squared norms are bounded by $E_2(A)$ as above. Thus the tuple count is at most $\eta n^r$.

Multiplying these counts by $(T/n)^r$ gives $O(T^{16})$ in all three cases, since $\eta T^{15}\le1$. Summing the vector weights costs only an absolute factor. Indeed
```math
 \sum_{\mathbf v\in\mathbb Z^{32}\setminus\{0\}}\|\mathbf v\|_\infty^{-33}\lt\infty
```
by counting shells, and the list length is bounded by 31. This proves (1).

## Extracting the remaining elements

By (1) and Markov's inequality there is a choice with every step occupied, $|Y|\ge T/2$ and $E_{16}(Y)\ll T^{16}$. Choose a maximum dissociated subset $B$ of $Y$ and write $b=|B|$. Each element of $Y$ is a signed sum on $B$ with coefficients in $`\{-1,0,1\}`$, by maximality. Fix one such representation per element.

Take 16 independent uniform elements of $Y$ and let $W$ be their sum. Its collision probability is $E_{16}(Y)/|Y|^{32}\ll T^{-16}$. Thus its Shannon entropy in bits satisfies $H(W)\ge16\log T-O(1)$ by Jensen's inequality. It is determined by the $b$ summed coefficients. Each coefficient is an integer of variance at most 16, by independence. Its entropy is at most
```math
 \tfrac12\log\big(2\pi e(16+1/12)\big)\lt \log 17 .
```
Indeed adding an independent uniform variable on a unit interval converts the discrete entropy into differential entropy and adds $1/12$ to the variance. The Gaussian upper bound follows by nonnegativity of relative entropy with respect to the Gaussian of the same mean and variance.

Subadditivity gives $b\log 17\ge16\log T-O(1)$. Since $17^{39}\lt2^{160}$, for large $T$ we may take $\lfloor(39/10)\log T\rfloor$ dissociated elements of $Y$. This is less than $4\log S$. Adjoining the $k$ steps gives
```math
 \begin{aligned}
 d(A)&\ge\log n+\tfrac{29}{10}\log S-O(\log\log S)
 \\ &\ge\log n+\tfrac{19}{100}\log(1/\eta)-O(1),
 \end{aligned}
```
because $29/150\gt19/100$. This completes the proof.

## Context

The [earlier screening](https://github.com/1337isnot1337/solved-conjectures/blob/61126fe69e7ab8d6c7396baba3c493f9fd560ec7/research/erdos-dissociated-subsets/screening.md) covers the main problem. [Plasma AI's observations](https://erdosproblems.ai/wiki/research/erdos_963/algebraic_observations) use short relations to constrain a counterexample. Here the count concerns all additive quadruples with their multiplicities. The entropy argument is applied only after a random restriction with control of high moments. Searches for energy, dimension, dissociation and the numbered problem also led to [Schoen and Shkredov on additive dimension and Sanders's theorem](https://doi.org/10.1017/S1446788715000324), whose structured-subset results have different hypotheses and conclusions. No priority claim is intended.

The [arithmetic checks](lattice-checks.py) include the entropy comparison, all rank ranges and small examples of the lattice estimate. They are independent of the logical argument.
