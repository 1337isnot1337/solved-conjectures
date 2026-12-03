# Growth of the bounded-gap threshold for restricted sums

For a set $A$ of positive integers, let $hA$ be the set of sums of exactly $h$ elements of $A$ with repetition allowed. A set has bounded gaps if some fixed length interval starting at any sufficiently large integer meets it. Hegyvári, Hennecart and Plagne (2007, Conjecture 2 and the question immediately below it) define $k(h)$ as the maximum over sets $A$ for which $hA$ is cofinite, of the least $k$ for which exact $k$-fold distinct sums have bounded gaps. Then

```math
\log\log k(h)=h\log 2+O(\log(2h)).
```

In particular $k(h)$ exists. The original, stronger Burr–Erdős bound $k(h)\le h$ was already disproved in the same 2007 paper. The two functions $k(h)$ and maximum finite restricted order $F(h)$ have different definitions.

**Upper bound.** Hegyvári–Hennecart–Plagne's 2003 density theorem gives $\underline d(R_h(A))\ge h^{-h}\exp(-\pi\sqrt{2h/3})$ when $hA$ is cofinite, where $R_h$ allows at most $h$ distinct terms. Gao's quantitative robust progression theorem (sharp-boundedness.tex, 27 November 2026) applied with half this density gives integers $a,g,K$ for which $R_K(A)$ contains the tail of a progression $a+g\mathbb Z$ and $\log(K+g)\ll 2^h h\log(2h)$. To make the number of terms exactly $K$, take any fixed $2K$ elements of $A$, with total $B$. Pad each representation of each sufficiently large $n\equiv a\pmod g$ by unused members of this fixed set. At least $K$ remain and the resulting exact $K$-sum belongs to $[n,n+B]$. Every sufficiently late interval of length $B+g$ therefore contains a $K$-sum. Thus $k(h)\le\exp(O(2^h h\log(2h)))$. The assertion $k(h)<\infty$ follows independently of Gao’s bound from Chen–Yang–Zhao Lemma 4, whose formula (2) bounds $K$ using only the lower density and $h$ when $b=0$.

**Lower bound.** Fix $h\ge5$, put $d=h-4$, $P_0=1$, $P_i=2^{2^{i-1}+i}$ for $1\le i\le d$, $P=P_d$, $u_i=P_i/P_{i-1}$ and $w_i=P/P_i$. Use Gao's finite denomination set

```math
C=\{P\}\cup\bigcup_{i=1}^d\{w_i,2w_i,\ldots,(u_i-1)w_i\}.
```

By mixed-radix expansion every $t\in[0,4P)$ is an ordinary sum of at most $d+3=h-1$ elements of $C$: at most three copies of $P$ and one digit at each place. Write $S=\sum_{c\in C}c$. Then $S/P=1+\frac12\sum_i(u_i-1)/P_{i-1}<7/2$ because $u_1=4$ and $u_i/P_{i-1}=2^{2-i}$ for $i\ge2$. The place sets are disjoint since their ranges are nested between consecutive place weights.

Use this digit system anew at each Hegyvári–Hennecart–Plagne scale. Choose $x_0=h$, $X_n=x_n^2$, $x_{n+1}=4PX_n+hx_n$. Let

```math
A=\{0\}\cup\bigcup_{n\ge0}\left(x_n+\big([0,X_n)\cap\mathbb Z\;\cup\;X_n C\big)\right).
```

Every $u\in[hx_n,x_{n+1})$ has $u=hx_n+tX_n+s$ with $0\le t<4P$ and $0\le s<X_n$. Take at most $h-1$ digit terms for $t$, one interval term for $s$ and enough zero digits in the same block to make exactly $h$ terms. Every $u\in[x_n,hx_n)$ is already in $A$ and can be padded by zero. Hence $hA$ is cofinite. Translating $A$ by one gives a set of positive integers if desired, preserving all gap and exact-sum claims.

Set $k=P/2$. Before $x_{n+1}$ every available element is either a current singleton $x_n+cX_n$ or is at most $x_n+X_n$. A distinct representation with at most $k$ terms therefore has total at most

```math
 kx_n+(S+k)X_n.
```

Here singletons contribute their offsets at most once and all earlier blocks end below $x_n$. Since $S+k<4P$, the unreached interval before $x_{n+1}$ has length at least $(4P-S-k)X_n-(k-h)x_n-1\to\infty$. This works simultaneously for every arity through $k$, proving $k(h)\ge P/2+1$. Its double logarithm is $h\log2+O(1)$, establishing the stated asymptotic together with the upper estimate.

**Ordinary order, optionally exact.** The least ordinary cost of $4P-1$ in $C$ is $d+3=h-1$. To normalize a representation, process each place from lowest upward. If $b$ digits at a place sum to $qu+v$ in a radix $u$, the normalized digit of value $v$ costs at most one coin and $q\le b-1$ carries pass upward. The count does not increase. The final expansion has three $P$ coins and all $d$ nonzero digits. No sum of at most $h-1$ members of $A$ lies in $((4P-1)X_n+(h-1)x_n,4PX_n)$. Indeed write the large current singleton coefficients ($c>1$) as $z$ using $m$ coins and use $b\le h-1-m$ small terms. Then $z\le4P-1$ and the upper estimate on each small term forces $z+b\ge4P$. Represent $4P-1$ by those $m$ coins and $4P-1-z\le b-1$ copies of $1\in C$, contradicting minimality. This also proves the construction has ordinary order exactly $h$.

## Sources, priority and verification

- Hegyvári, Hennecart and Plagne, *Answer to a question by Burr and Erdős on restricted addition, and related results*, Combinatorics, Probability and Computing **16** (2007), Conjecture 2, the growth question following it, and Theorem 3. Their lower bound is $2^{h-2}+h-1$. The Burr–Erdős question dealt with arity $h$ itself. [Author PDF](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf) and [journal record](https://doi.org/10.1017/S0963548306008224).
- Hegyvári, Hennecart and Plagne, *A proof of two Erdős conjectures on restricted addition and further results* (2003). The quantitative lower-density inequality is reproduced in Hegyvári's dissertation, Theorem 4.8, p. 63. [Journal record](https://doi.org/10.1515/crll.2003.055) and [dissertation](https://real-d.mtak.hu/1038/7/dc_1260_16_doktori_mu.pdf#page=64).
- Chen, Yang and Zhao, *On a problem of Erdős and Graham related to restricted order* (15 November 2026), Lemma 4, especially equation (2) and the expression for $K$ immediately below it. Its progression theorem and the density estimate already imply finiteness of $k(h)$ by padding. [Preprint](https://arxiv.org/abs/2611.33191).
- Leo Gao, *Sharp double-logarithmic growth of finite restricted orders* (27 November 2026), first theorem and mixed-radix construction. We use the written quantitative progression theorem as a mathematical input. In Gao's lower example the basis already contains the progression of all positive multiples of its fixed modulus, so it has bounded gaps at arity one. Repeating the denominations in scale blocks supplies the lower bound for the different function studied here. [Pinned source](https://github.com/Leo66Gao/solved-conjectures/blob/359bf5bf4e310a2fd4de54850ec3e604e6974ee0/erdos-338/sharp-boundedness.tex).
- Chen and Fang, *All sums of h distinct terms of a sequence* (2014), discuss the 2007 conjecture. Their counterexample allows arbitrarily negative summands. Its ambient set differs from the positive integers in the present theorem. [Journal paper](https://doi.org/10.1016/j.ejc.2014.05.002).

The 2 December 2026 prior-work screen covered the source paper and its cited and citing records, Crossref, OpenAlex, DataCite, web searches for the authors and bounded-gap threshold, both repository catalogues, and Gao’s current project. Among the materials checked, the exact growth estimate for the Hegyvári–Hennecart–Plagne threshold appeared only in the present argument. This is a bounded search. Erdős–Graham problem 338 concerns the restricted order and is tracked separately. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1256).

The independent mathematical reviewer in the collaborating Codex team checked the quantitative progression input, the exact-arity padding, the endpoint and scale estimates, and the minimum denomination count proving exact ordinary order. Finite arithmetic checks gave total denomination weights $10,46,396,13168$ at $h=5,6,7,8$ respectively and independently computed the minimum ordinary cost for every value below $4P$ at these ranks. Exhaustive bit-set sums checked the first-block coverage and ordinary-order holes at $h=5,6,7$. Verification is a written proof with arithmetic spot checks. External refereeing and Lean formalization are pending.
