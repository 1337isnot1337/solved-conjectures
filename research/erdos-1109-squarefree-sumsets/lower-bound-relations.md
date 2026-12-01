# Additively unstructured examples at Konyagin's lower-bound scale

This is a consequence of the slack in Konyagin's proof of Theorem 3. It tests a proposed approach to #1109 that tries to force additive relations from the squarefree-sum condition. The size scale and the sieve are Konyagin's. [Konyagin, §§6–7, especially the final estimate on p. 519](https://doi.org/10.1070/IM2004v068n03ABEH000486)

Fix $0<\theta<1/2$ and $\xi>0$. For all sufficiently large $N$ there is an integer $m\asymp_{\theta,\xi}(\log N)^2\log\log N$ such that at least $N^{(1-\xi)m}$ different $m$-element subsets $A$ of $[1,N]$ satisfy both of the following.

* Every element of $A+A$, including each double, is squarefree.
* For $h=\lfloor\theta\log N/\log\log N\rfloor$, all sums of $h$ elements of $A$ are distinct up to permutation, with repetitions of elements allowed.

In particular these are Sidon sets and $E(A)=2m^2-m$. The conclusion also prevents all nontrivial equal-length relations up to order $h$, by padding any shorter relation with the same repeated term on both sides.

## The available choices

Use the construction in §7 of Konyagin with $\delta_4>0$ sufficiently small that $\delta_5=(\log 2)\delta_4<\min(1-2\theta,\xi)/4$. The free parameters allow this choice: one can first fix $\alpha_2=\alpha_3=1/8$, then choose $0<\delta_4=\delta_2<\alpha_2$ small enough, then choose $\alpha_1$ and $\delta_1$ small as prescribed there. The integer $m$ is Konyagin's $\rho$, of the indicated order with a parameter-dependent positive coefficient. In his fixed set $S_2\subseteq[1,N]$, each valid prefix of fewer than $m$ distinct marks has at least $N^{1-\delta_5-o(1)}$ candidate extensions satisfying all squarefree conditions. The estimates of his Lemma 7 and the residue-class discrepancy of Lemma 12 are uniform for the residue sets used in §7. The selected elements are in one odd residue class modulo four. The prime-square exclusions therefore include the diagonal. Remove any already selected marks from the candidate pool.

## Excluding short relations while choosing marks

Suppose the prefix has $s$ marks and has the stated uniqueness for sums of $h$ terms. If the first collision appears after adjoining $x$, the two sides use $x$ with different multiplicities. Equal multiplicities would cancel and give a forbidden shorter relation in the old marks. Consequently some nonzero integer $t$ with $|t|\le h$ satisfies
```math
 t x=u-v ,
```
where each of $u,v$ is a sum of at most $h$ old marks. The empty sum is allowed. For $s=0$ there are no collisions after adjoining the first mark. There are at most $\binom{s+h}{h}$ choices of a multiset of at most $h$ old marks. Each choice of $t,u,v$ excludes at most one integer $x$. Thus at most $2h\binom{m+h}{h}^2$ choices are lost at any step.

To compare this with the sieve pool, put $w=\log N$ and $v=\log w$. Then $h\sim\theta w/v$, $m\asymp w^2v$, and $\log((m+h)/h)=v+O(\log v)$. The elementary estimate $\binom{m+h}{h}\le(e(m+h)/h)^h$ shows that the number lost is at most $N^{2\theta+o(1)}$. Since $2\theta<1-\delta_5$, the number of choices after all exclusions is at least $N^{1-2\delta_5}$ at every stage for sufficiently large $N$. Multiplication over the $m$ stages counts ordered sequences. Dividing by $m!\le m^m=N^{o(m)}$ gives the claimed number of distinct sets.

For comparison, any $m$-element set with this uniqueness property has $\binom{m+h-1}{h}\le hN$, simply by counting its integer sums. At the present $m$, taking $h\sim\theta\log N/\log\log N$ gives a left side $N^{\theta+o(1)}$. Thus the order of $h$ here is as large as counting permits, up to its constant. If uniqueness held for larger $h$ it would hold at every smaller order as well.

This places fully squarefree examples, with essentially no short additive relations, at the established unrestricted lower-bound scale. A proof relying on unavoidable short additive relations near that scale has to account for these examples. The unrestricted upper-bound questions are still open.
