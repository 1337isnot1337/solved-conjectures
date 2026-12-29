# An unbounded additive gain for dissociated subsets

**Small sets.** [Alper Ferudun, 15 October, Theorem 1.2](https://zenodo.org/records/23396928/files/EP-963-paper.pdf#page=2) reports a computer-assisted proof that seven positive reals suffice for four dissociated elements, with six insufficient. He also gives the sharp obstruction size thirteen for arbitrary reals. These are exact thresholds for finding four elements. The growth estimate here concerns a subset size tending to infinity.

**Research manuscript, 11 December 2026.** The question is [Erdős 963(ii)](https://www.erdosproblems.com/963), discussed in [issue 1101](https://github.com/1337isnot1337/solved-conjectures/issues/1101). This is a written argument with no independent review or formal verification.

Let $d(A)$ denote the maximum size of a subset of $A$ whose subset sums are all distinct. Equivalently the subset has no nonzero ternary relation, a zero sum with coefficients in $`\{-1,0,1\}`$. Write $f(n)$ for the minimum of $d(A)$ over $n$-element sets of real numbers. All logarithms below are to base two.

**Theorem.** We have
```math
 \lim_{n\to\infty}\big(f(n)-\log n\big)=+\infty.
```

In particular the proposed floor bound holds for all sufficiently large $n$. This leaves the question for every $n$ open. The argument gives no practical threshold. See the [source record](screening.md), the [explicit bound for every size](two-place.md) and the [energy estimate](energy.md).

## Outline

A sequence violating the theorem would have large additive energy. Standard inverse theorems put a positive fraction of each set densely inside a generalized progression. In a box of coefficients for this progression, we work relative to a point $b$.

The key input is a modular construction from the solution of [Erdős Problem 1](https://www.erdosproblems.com/1). It supplies a finite set of positive offsets with distinct sums **at each fixed cardinality** and with total sum arbitrarily small compared with two to the power of the set size. We insert this set along one coordinate line using Szemerédi's theorem. Its step might be very large. We recover the logarithm of the step with a dissociated set of residues. For the remaining elements we use vectors very close to $b$, with first offset divisible by a suitable modulus. A bound on the sum of all absolute displacements forces every potential zero relation to be balanced. Congruences then separate the three parts.

The [exact small checks](template-checks.py) exercise the combined construction and the short-frequency count. They are not used as premises.

All constants in the logarithmic losses will be independent of the finite offset construction. This independence is essential.

## 1. A finite set of offsets

Call a finite set *affinely dissociated* if a ternary zero relation with coefficient sum zero must be trivial. For arbitrarily large $J$ there is an integer $B\ge2$ and an affinely dissociated set $P$ of positive integers with
```math
 \sum_{a\in P} a\lt B,\qquad |P|-\log B\ge J. \tag{1}
```

We use Lemma 2.3 and equation (4.1) of [*Reflected layers and a cube-root saving for distinct subset sums*](https://github.com/plby/lean-proofs/blob/674c061a3a53db31b0ae7edd734e2d2420175227/pdf/Erdos1b.pdf), in Boris Alexeev's repository. The [problem record](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0001/claims/2026_09_15_alexeev) credits this construction to GPT-6 Astra. For arbitrarily large $r$ these results give $r$ distinct integers $c_i\in[0,q)$ with equal-cardinality subset sums distinct modulo $q$, where $q\ll2^r/r^{1/3}$. Indeed the paper takes $r=2\lceil K^2/3\rceil(K-1)+1$ and $q/2^r\lt3/(2K)$.

Set $t=\lceil\log r\rceil$, $m=t+1$ and $Q=mq$. Take
```math
 P=\{mc_i+1:1\le i\le r\}\ \cup\ \{Q2^j:0\le j\lt t\},
 \qquad B=2^{t+1}Q .
```
The first group lies strictly between 0 and $Q$. In a balanced relation, reduction modulo $m$ shows that the coefficient sum on the first group is divisible by $m$. Its absolute value is at most $t$, because it is the negative of the sum on the second group. Hence it vanishes. Reducing modulo $Q$ and dividing by $m$ now gives a balanced relation on the $c_i$ modulo $q$, so all first-group coefficients vanish. The powers of two take care of the rest. The sum of the offsets is less than $(r+2^t)Q\le B$ and
```math
 |P|-\log B=r-\log q-\log(t+1)-1\longrightarrow+\infty .
```
This proves (1).

## 2. Filling logarithmically many positions

We need two elementary extraction facts. The constants below may depend on $c\gt0$ only.

* **Cyclic case.** If $Z$ has at least $cX$ residues modulo an integer $X$, it contains a dissociated subset modulo $X$ of size at least $\log X-O_c(1)$.
* **Vector case.** Put $D=32$. There is a positive constant $C=C(c)$ such that, for sufficiently large $X$, setting $h=\lfloor(\log X-C)/D\rfloor$, the following holds. Suppose $Z_l$ for $0\le l\lt h$ are finite sets of nonzero integer vectors of the same dimension, with $|Z_l|\ge c X 2^{-l}$. We can choose $D$ vectors from each $Z_l$ so that all $Dh$ chosen vectors are distinct and dissociated. The sets $Z_l$ may overlap.

Here dissociation in an abelian group uses equality in that group. We prove the facts together. In the cyclic case discard elements of order at most $X^{1/3}$, at most $\sum_{a\le X^{1/3}}a=O(X^{2/3})$ residues. Use the remainder for every $Z_l$, allowing $c$ to decrease by a factor of two. Small $X$ can be absorbed in the constant.

Choose $D$ independent random homomorphisms $\chi_i$ to the circle $\mathbb R/\mathbb Z$. For vectors take the scalar product with independent uniform circle coordinates. For the cyclic group take $\chi_i(a)=a u_i/X$ modulo one with $u_i$ uniform modulo $X$. Give each element $a$ the $D$ integer labels nearest to $2^h\chi_i(a)$, read modulo $2^h$.

For each $0\le l\lt h$ and $1\le j\le D$, we want an element of $Z_l$ satisfying
```math
 \left\|2^l\chi_i(a)-\tfrac12\mathbf1_{i=j}\right\|_{\mathbb R/\mathbb Z}\lt w/2
 \quad (1\le i\le D),\quad
 x_l=\frac{2^{-l/2}}{4D},\qquad w=x_l\,2^{-(h-l)}. \tag{2}
```
The labels then reduce modulo $2^{h-l}$ to the vector with $2^{h-l-1}$ at $j$ and zeros elsewhere. All rounding errors are below $x_l/2$. These requirements for different $(l,j)$ are disjoint. The sum of the absolute rounding errors in any coordinate across all choices is at most $\sum_l D x_l/2\lt1$. Thus a ternary relation implies the corresponding relation on the labels modulo $2^h$. Reduce this relation modulo $2^{h-l}$ for the **largest** $l$ used. The coordinate of any term from this level gives a contradiction.

### Probability of a missed position

We supply details to allow arbitrary cyclic moduli and atoms of high multiplicity under multiplication by two. Fix $l,j$, set $N=|Z_l|$ and write $H=\lfloor X^{1/8}\rfloor$. Weight each requirement in (2) by the triangle
```math
 p(z)=\max(0,1-2\|z\|_{\mathbb R/\mathbb Z}/w)
```
applied to the indicated difference. Let $W$ be the sum over $Z_l$ of the products of the $D$ weights. Then $W\gt0$ supplies a choice. By convolving an interval with itself, the Fourier coefficients of $p$ are nonnegative, sum to 1, and satisfy
```math
 \widehat p(0)=w/2,\qquad
 |\widehat p(s)|\ll w\min(1,(w|s|)^{-2})\quad(s\ne0).
```
Translations preserve their absolute values. The absolute tail beyond $H$ is $O(1/(wH))$, also for a product of two triangles if either frequency exceeds $H$. Since $w\ge X^{-1/32}/(4D)$ this is $O(w^2 X^{-1/32})$.

The expectation of a circle character on the random homomorphism evaluated at $a$ vanishes unless the corresponding multiple of $a$ is zero in the group. Every $2^l a$ has infinite order in the vector case and order greater than $X^{1/3}/2^l\gt 2H^2$ for large $X$ in the cyclic case. Hence the single-coordinate mean is $w/2+O(w^2 X^{-1/32})$. In particular
```math
 \mathbb E W=N(w/2)^D(1+O(X^{-1/32})).
```

For any ordered pair $a,b$, including $a=b$, the only contributing frequencies up to $H$ satisfy $2^l(sa+tb)=0$. All such pairs of frequencies are collinear. Two independent ones would give a nonzero determinant of absolute value at most $2H^2$ annihilating $2^l a$. Let $\lambda$ be the least positive sup norm of a nonzero such frequency pair, or infinity if absent. On this line the contributing pairs are spaced by at least $\lambda$ in sup norm. Their nonconstant Fourier contribution is bounded in absolute value by
```math
 O\left(w^2\sum_{i\ge1}\min(1,(w i\lambda)^{-2})\right)
 =O\left(\frac{w^2}{w\lambda}\right).
```
Consequently the pair expectation for one coordinate is at most
```math
 (w/2)^2\big(1+O(X^{-1/32})+O(1/(w\lambda))\big).
```

For $1\le U\le H$ the number of pairs with $\lambda\le U$ is $`O(N\,2^l U^3)`$. Choose $a$ and one of $O(U^2)$ frequency pairs. Both frequencies must be nonzero. There are at most $2^l|t|$ possibilities for $b$ in the cyclic case and at most one in the vector case. Thus, summing over the finite values of $\lambda$,
```math
 \sum_{a,b}\lambda^{-1}\ll N 2^l H^3,\qquad
 \sum_{a,b}\lambda^{-D}\ll N 2^l .
```
The second follows by dyadic summation. Raise the pair estimate to the power $D$ and bound the nonconstant terms by a constant times $X^{-1/32}+(w\lambda)^{-1}+(w\lambda)^{-D}$. Comparing with the squared mean gives
```math
 \frac{\mathop{\mathrm{Var}} W}{(\mathbb E W)^2}
 \ll X^{-1/32}+\frac{2^l H^3}{N w}+\frac{2^l}{N w^D}
 \ll_c X^{-1/32}+2^{-C-14l}.
```
For the last inequality use $N\ge c X 2^{-l}$, $2^l\le X^{1/32}$ and $w^{-D}=(4D)^D2^{Dh-16l}$. Summing over the $Dh$ positions, Chebyshev's inequality makes the probability of any failure less than one for fixed sufficiently large $C(c)$ and then sufficiently large $X$. This proves both facts.

## 3. A pivot in a dense box

Let $`\mathcal B=\prod_{i=1}^s\{0,\ldots,N_i-1\}`$, $V=\prod_i N_i$, and let $A_0\subseteq\mathcal B$ have size at least $\delta V$ with $\delta\gt0$. We take $s,\delta$ fixed and all $N_i\to\infty$. Fix a small $\rho\gt0$. For any fixed integer $B\ge2$, we will find $b\in A_0$ and $M\ge1$ such that

1. $b+jM e_1\in A_0$ for $0\le j\le B$, with $e_1$ the first coordinate vector.
2. For every integer $l\ge0$ there are at least $c(V/(MB))2^{-l}$ points $a\in A_0$ satisfying
```math
 a_1\equiv b_1\pmod{MB},\qquad |a_i-b_i|\le \rho\,2^{-l/(2s)}N_i\quad(1\le i\le s). \tag{3}
```
3. A set of at least $cM$ different residues $a_1-b_1$ modulo $M$ is realized by points of $A_0$ with
```math
 |a_i-b_i|\le\frac{\rho N_i}{1+\log M}\quad(1\le i\le s). \tag{4}
```

The positive $c$ depends only on $s,\delta,\rho$. The upper bound on $M$ and the required side lengths may also depend on $B$.

**Proof.** By [Szemerédi's theorem](https://www.scholarpedia.org/article/Szemer%C3%A9di%27s_Theorem) take $G$ such that a subset of an interval of length $G$ of density at least $\delta/4$ contains a progression of length $B+1$. We will find a bounded integer $m_0$ and at least $\delta V/2$ eligible points, good simultaneously for $M=m_0g$ with every $1\le g\le G$. The precise meaning is that (3) and (4) hold for all those steps.

Use uniform probability on $\mathcal B$. Partition the normalized coordinates $a_i/N_i$ into half-open dyadic intervals of length $2^{-s_l}$, $s_l=R+\lceil l/(2s)\rceil$, choosing $R\ge1$ with $2^{-R}\le\rho$. Further partition by the first coordinate modulo $m$. Let $p_{l,m}$ be the fraction of $A_0$ in the cell containing the point, that is, its conditional density there. Set $\tau_l=\epsilon 2^{-l/2}$, choosing $\epsilon\gt0$ with $\sum_l 2\tau_l\lt\delta/8$. For every $l,m$,
```math
 \Pr(a\in A_0,\ p_{l,m}(a)\lt u)\le u, \tag{5}
```
by summing over cells.

Choose an integer $L\ge1$ with $G\sum_{l\ge L}\tau_l\lt\delta/8$. Put $F=(BG)!$. Among $m_0=F^i$, $0\le i<I$, we can choose one with
```math
 \sum_{l\lt L}\|p_{l,m_0 F}-p_{l,m_0}\|_2^2\le L/I .
```
Indeed each summand telescopes as a difference of squared norms under refinement. For each $g\le G$ the partition for $m_0 Bg$ is intermediate, so its change from $m_0$ in squared distance is no larger. By Chebyshev and a union bound over $g$ and $l\lt L$, the fraction of points at which any change from $p_{l,m_0}$ to $p_{l,m_0 Bg}$ exceeds $\tau_l$ is at most $G L/(I\tau_{L-1}^2)$. Take $I$ sufficiently large to make this less than $\delta/8$.

By (5) the proportion of points of the box that lie in $A_0$ but have $p_{l,m_0}\lt2\tau_l$ at some $l\lt L$ is below $\delta/8$. Applying (5) directly at all $m_0 Bg$ for $l\ge L$ costs at most a further $\delta/8$. Thus, at points of $A_0$ outside these exceptional sets, $p_{l,m_0 Bg}\ge\tau_l$ for every $l,g$. A cell containing a point has at least
```math
 2^{-s}2^{-s s_l}V/(m_0 Bg)
```
ambient points. In each coordinate the grid count is at least half its expected length in grid units, even for length less than one since the cell is occupied. This proves (3) with a constant independent of $B$.

For (4) partition the normalized box once more, without congruences, at a fixed mesh at most $\rho/(1+\log(m_0G))$. By (5) discard less than or equal to $\delta/8$ of the whole box so every remaining point of $A_0$ has density at least $\delta/8$ in its cell. Take a dyadic mesh, independent of the side lengths once $m_0$ is chosen. For sufficiently long first sides, every first-coordinate residue modulo any $M=m_0g$ occupies at most $2/M$ of such a cell. Thus at least $\delta M/16$ residues occur, proving (4).

At least $\delta V/2$ points of $A_0$ remain. Split each line parallel to $e_1$ into classes modulo $m_0$ and then consecutive blocks of length $G$ within each class. The incomplete end blocks account for at most $m_0G V/N_1$ points. Some complete block has density at least $\delta/4$ of remaining points. Apply the choice of $G$ in it. The first term $b$ of the resulting progression works with the actual step $M=m_0g$. This proves the pivot assertion.

## 4. Extraction from a dense generalized progression

Suppose the box is mapped into the integers by
```math
 \phi(a)=u+\sum_{i=1}^s v_i a_i .
```
Assume that on a subset of density at least $\delta$ this map takes distinct positive values, with each $v_i\ne0$. Write $U=\max_i |v_i|N_i$. Keep only points where $\phi(a)\ge\delta U/4$. This leaves a set $A_0$ of density at least $\delta/2$ for large side lengths, by counting on lines in a coordinate attaining the maximum. At most $(\delta/4+1/N_i)V$ positive values lie below the cutoff.

There is no nonzero integer vector $z$ with $\sum_i v_i z_i=0$ and $|z_i|\le\delta N_i/(2s)$ for every $i$. Otherwise at most
```math
 V-\prod_i(N_i-|z_i|)\le \delta V/2
```
different images occur in the whole box. Indeed one can move backwards by $z$ to the beginning of each chain and count these beginnings. This contradicts injectivity on the original $\delta$ fraction.

Choose $\rho$ so small, in terms of $\delta,s$ only, that
```math
 \rho\left(2+D\sum_{l\ge0}2^{-l/(2s)}\right)\lt\frac{\delta}{8s}.
```
Take $P,B$ from (1) and apply the pivot assertion to $A_0$. We select three groups of points, writing the offsets as vectors relative to $b$.

* **Residues.** From (4) and the cyclic case of Section 2 take representatives giving a dissociated set of first offsets modulo $M$, of size at least $\log M-O_{\delta,s}(1)$. Its size is at most $\log M$ by counting subset sums. When $M=1$ take none.
* **Template.** Take offsets $M a e_1$ for $a\in P$. These are available by the progression through $b$. The sum of their first coordinates is strictly below $MB$, which is at most $\rho N_1$ for all sufficiently long sides since $M$ is bounded independently of the side lengths.
* **Remaining vectors.** Put $X=V/(MB)$. In (3) discard $b$ and subtract $b$ from every other point. For each $0\le l\lt h$ at least $(c/2)X2^{-l}$ vectors remain for large $X$, since $h\le(\log X)/D$. Apply the vector case of Section 2. This gives at least $\log X-O_{\delta,s}(1)$ dissociated vectors with first coordinate divisible by $MB$ and $D$ chosen at each level.

These groups are disjoint by their first-coordinate congruences. The sum of the absolute offsets in coordinate $i$ across all groups is less than $\delta N_i/(8s)$ by the choice of $\rho$. In a ternary zero relation on the image points, the signed contribution from these offsets therefore has absolute value less than $\delta U/8$. As $\phi(b)\ge\delta U/4$, the coefficient sum must be zero. The resulting vector sum of the offsets must vanish by the small-vector exclusion above.

Now reduce its first coordinate modulo $M$ to eliminate all residue representatives. Reduce modulo $MB$ to see that the first-coordinate sum of the template is divisible by $MB$, so it is exactly zero by the strict bound on the total. The template offsets have all other coordinates zero. Therefore the remaining vectors sum to zero with their ternary coefficients and dissociation eliminates them. The relation on the template is balanced, so (1) eliminates it as well.

The resulting dissociated set has size at least
```math
 \log M+|P|+\log(V/(MB))-O_{\delta,s}(1)
 \ \ge\ \log V+J-O_{\delta,s}(1). \tag{6}
```
Every loss in (6) is independent of $J,B$. We may fix $J$ as large as desired before taking the side lengths to infinity.

## 5. The general case

If the theorem failed, there would be sets of real numbers of unbounded size $n$ with $d(A)\le\log n+C_0$ for a fixed $C_0$. Project to distinct integers preserving ternary relations as in the [uniform proof](two-place.md). Keep a single sign of nonzero integers and reverse signs if needed, retaining at least $n/3$ distinct positive integers. Call this set $A'$. Then $d(A')\le\log |A'|+C_0+\log 3$.

The [energy theorem](energy.md) implies $E_2(A')\gg_{C_0}|A'|^3$. By the [Balog–Szemerédi–Gowers theorem](https://people.maths.ox.ac.uk/greenbj/papers/additive-combinatorics.pdf#page=53) a subset of size comparable to $n$ has bounded doubling. By [Freiman's theorem for integers](https://people.maths.ox.ac.uk/greenbj/papers/additive-combinatorics.pdf#page=40) this subset lies in a generalized arithmetic progression of bounded dimension and volume $V=O_{C_0}(n)$. Here volume is the product of the side lengths. We use Theorems 6.2.1(ii) and 5.1.1 of Ben Green's notes.

Choose one coefficient vector for each element of the subset. These vectors occupy a fixed positive fraction of the box and have distinct positive images. Pass to a subsequence with fixed dimension and with each side length either constant or tending to infinity. Fix all constant coordinates by taking a densest slice. The remaining volume is still comparable to $n$, and density does not decrease. There is at least one growing side, and no growing coordinate has zero coefficient by the density and injectivity. Apply (6) along this subsequence. Since $J$ can be arbitrarily large and $\log V=\log n+O(1)$, this contradicts $d(A')\le\log n+C_0$. This proves the theorem.
