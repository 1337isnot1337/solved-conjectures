# Metrizable Higson coronas of cellular coarse structures on ω

This note answers Problem 3.3 of T. Banakh and I. Protasov, [*Set-Theoretical Problems in Asymptology*](https://arxiv.org/pdf/2004.01979v5#page=8). It uses the construction in [*Cellular coarse structures on the natural numbers*](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cellular-coarse-structures/PROOF.md), cited below as [C], with a smaller set of links. Definitions of coarse structures are as in [C, Section 1].

## 1. Statement

Let $`\mathcal E`$ be a coarse structure on $`\omega`$ whose bounded sets are the finite sets. A bounded function $`f:\omega\to\mathbb C`$ is *slowly oscillating* if for all $`\varepsilon\gt0`$ and $`E\in\mathcal E`$ there is a finite set $`B`$ with $`\mathrm{diam}\,f[E(x)]\lt\varepsilon`$ for all $`x\in\omega\setminus B`$. Let $`\mathrm{so}(\mathcal E)`$ be the set of these functions and $`\delta:\omega\to\mathbb C^{\mathrm{so}(\mathcal E)}`$, $`\delta(x)=(f(x))_f`$. The closure $`h(\mathcal E)`$ of $`\delta[\omega]`$ is the *Higson compactification*, and $`h(\mathcal E)\setminus\delta[\omega]`$ is the *Higson corona*.

Problem 3.3 asks: *Is each compact metrizable space homeomorphic to the Higson corona of some cellular finitary coarse structure on $`\omega`$?* We assume that the space is not empty, because the Higson corona is never empty here.

A *compactification* of $`\omega`$ is a compact Hausdorff space $`\gamma\omega`$ that contains the discrete space $`\omega`$ as a dense subspace. Then $`\omega`$ is open in $`\gamma\omega`$, and $`\gamma\omega\setminus\omega`$ is called the remainder. An infinite set $`X\subseteq\omega`$ *converges* to $`z`$ if $`X\setminus U`$ is finite for every neighbourhood $`U`$ of $`z`$. We use this condition on $`\gamma\omega`$.

* **(S)** If $`A\subseteq\omega`$ and $`z\in\overline A\setminus\omega`$, then some infinite $`X\subseteq A`$ converges to $`z`$.

**Theorem 1.** Let $`\gamma\omega`$ be a compactification of $`\omega`$ with (S). There is a cellular finitary coarse structure $`\mathcal E`$ on $`\omega`$ such that $`\mathrm{so}(\mathcal E)`$ is the set of restrictions to $`\omega`$ of the continuous functions $`\gamma\omega\to\mathbb C`$. The identity of $`\omega`$ extends to a homeomorphism from $`\gamma\omega`$ to $`h(\mathcal E)`$. So the Higson corona of $`\mathcal E`$ is homeomorphic to $`\gamma\omega\setminus\omega`$.

**Corollary 2.** Every nonempty compact metrizable space is homeomorphic to the Higson corona of a cellular finitary coarse structure on $`\omega`$. So the answer to Problem 3.3 is yes, in ZFC.

**Corollary 3.** The same is true for every nonempty perfectly normal compact Hausdorff space. More generally, it is true for every compact Hausdorff space $`K`$ that is a continuous image of $`\beta\omega\setminus\omega`$ and in which every point has a neighbourhood base of size less than $`\mathfrak p`$.

Banakh and Protasov proved the first part of Corollary 3 under the hypothesis $`\Delta^\circ_{<\omega}=\mathfrak c`$, and in ZFC without the word "cellular" ([*Constructing a coarse space with a given Higson or binary corona*](https://arxiv.org/abs/2002.00409), quoted as Theorem 3.1 in the problem paper). If $`K`$ is one point, Corollary 2 gives a cellular finitary structure with a one-point corona. The inseparated structure in [C, Theorem 1(1)] has this property as well.

## 2. The coarse structure

Fix $`\gamma\omega`$ with (S). Let $`\mathcal C`$ be the set of pairs $`(X,Y)`$ of infinite subsets of $`\omega`$ such that $`X`$ and $`Y`$ converge to the same point of $`\gamma\omega\setminus\omega`$. If $`(X,Y)\in\mathcal C`$ and $`P\subseteq X`$, $`Q\subseteq Y`$ are infinite, then $`(P,Q)\in\mathcal C`$.

We repeat the recursion in [C, Sections 5.1–5.3] with one change. At step $`\alpha`$, a link $`(P_{XY},Q_{XY},f_{XY})`$ is chosen only for the pairs $`(X,Y)\in(\mathcal X_\alpha\times\mathcal X_\alpha)\cap\mathcal C`$, not for all pairs in $`\mathcal X_\alpha\times\mathcal X_\alpha`$.

The recursion still works. The number of pairs is again at most $`\mathfrak c`$, so the choice of different components is possible. If there is no pair, then $`\mathcal L_\alpha=\varnothing`$. The proof of (a)–(e) at level $`\alpha`$ uses that the ends of the links in $`\mathcal L_\alpha`$ are in $`T_\alpha`$ and lie on branches from different components. It does not use that every pair has a link. Lemma 5.1, statement (5.2) and Lemma 5.4 of [C] only use (a)–(e). So they hold for the new set $`\mathcal L=\bigcup_{\alpha<\mathfrak h}\mathcal L_\alpha`$.

**Lemma 4.**

1. If $`(P,Q,f)\in\mathcal L`$, then $`P`$ and $`Q`$ converge to the same point.
2. If $`(X,Y)\in\mathcal C`$, then there is a link $`(P,Q,f)\in\mathcal L`$ with $`P\subseteq X`$ and $`Q\subseteq Y`$.

*Proof.* 1. We have $`P\subseteq X`$ and $`Q\subseteq Y`$ for a pair $`(X,Y)\in\mathcal C`$.

2. The proof of [C, Lemma 5.3] gives ordinals $`\alpha_X,\alpha_Y\lt\mathfrak h`$ such that $`X\in\mathcal X_\alpha`$ for $`\alpha_X\le\alpha\lt\mathfrak h`$ and $`Y\in\mathcal X_\alpha`$ for $`\alpha_Y\le\alpha\lt\mathfrak h`$. This part uses only (a), (b) and the families $`\mathcal O_\alpha`$. At level $`\alpha=\max(\alpha_X,\alpha_Y)`$ a link was chosen for $`(X,Y)`$. ∎

For finite $`\Phi\subset\mathcal L`$ and $`n\in\omega`$ let $`E_\Phi`$ be the smallest equivalence relation on $`\omega`$ that contains the graphs of all $`\hat\ell`$ with $`\ell\in\Phi`$, and let $`E_{\Phi,n}`$ be the smallest one that contains $`E_\Phi`$ and $`n\times n`$. As in the proof of [C, Theorem 1(1)], the relations $`E_{\Phi,n}`$ are a base of a cellular finitary coarse structure $`\mathcal E`$ on $`\omega`$. Its bounded sets are the finite sets.

## 3. Slowly oscillating functions

*Proof of Theorem 1.* **Continuous functions are slowly oscillating.** Let $`F:\gamma\omega\to\mathbb C`$ be continuous and $`f=F\restriction\omega`$. Let $`\varepsilon\gt0`$ and let $`E\in\mathcal E`$. Then $`E\subseteq E_{\Phi,n}`$ for some $`\Phi`$ and $`n`$. By [C, Lemma 5.4] there is an integer $`M\ge1`$ such that all but finitely many classes of $`E_\Phi`$ have at most $`M`$ elements, and all classes are finite. Let $`\ell=(P,Q,g)\in\Phi`$. By Lemma 4 the sets $`P`$ and $`Q`$ converge to one point $`z`$, so $`f(x)\to F(z)`$ as $`x\to\infty`$ in $`P\cup Q`$. Since $`\hat\ell`$ is a bijection of $`P\cup Q`$ onto itself, $`|f(x)-f(\hat\ell(x))|\lt\varepsilon/M`$ for all but finitely many $`x\in P\cup Q`$.

Let $`B_0`$ be the finite set that consists of the numbers less than $`n`$, the points in classes of $`E_\Phi`$ with more than $`M`$ elements, and the exceptions $`x`$ for all $`\ell\in\Phi`$. Let $`B`$ be the union of the classes of $`E_{\Phi,n}`$ that meet $`B_0`$. It is finite. Let $`x\in\omega\setminus B`$. The $`E_{\Phi,n}`$-class of $`x`$ contains no number less than $`n`$, so it is a class of $`E_\Phi`$. It has at most $`M`$ elements, and any two of them are joined by a chain of at most $`M-1`$ steps from a point $`y`$ to a point $`\hat\ell(y)`$ with $`\ell\in\Phi`$. No point of the chain is an exception. So the diameter of $`f[E(x)]`$ is at most $`(M-1)\varepsilon/M\lt\varepsilon`$.

**Slowly oscillating functions are continuous.** Let $`f\in\mathrm{so}(\mathcal E)`$ and $`z\in\gamma\omega\setminus\omega`$. We show that $`f(x)`$ has a limit as $`x\to z`$ in $`\omega`$. Since $`f`$ is bounded, it has a cluster value at $`z`$. Suppose that it has two, $`u\ne v`$, and let $`\eta=|u-v|/4`$. Then $`z`$ is in the closures of $`A=\{x:|f(x)-u|\lt\eta\}`$ and of $`A'=\{x:|f(x)-v|\lt\eta\}`$. By (S) there are infinite sets $`X\subseteq A`$ and $`Y\subseteq A'`$ that converge to $`z`$. Let $`\ell=(P,Q,g)\in\mathcal L`$ be a link with $`P\subseteq X`$ and $`Q\subseteq Y`$. For every $`x\in P`$ the points $`x`$ and $`g(x)`$ are in one class of $`E_{\{\ell\}}\in\mathcal E`$, and $`|f(x)-f(g(x))|\ge2\eta`$. As $`P`$ is infinite, $`f`$ is not slowly oscillating, a contradiction.

So $`f`$ has exactly one cluster value $`F(z)`$ at every $`z\in\gamma\omega\setminus\omega`$. As $`f`$ is bounded, $`f(x)\to F(z)`$ as $`x\to z`$. Put $`F(x)=f(x)`$ for $`x\in\omega`$. An extension by limits from a dense subspace to a regular space of values is continuous, so $`F`$ is continuous on $`\gamma\omega`$.

**The compactification.** For $`f\in\mathrm{so}(\mathcal E)`$ let $`\bar f`$ be its continuous extension to $`\gamma\omega`$. The functions $`\bar f`$ are all continuous functions $`\gamma\omega\to\mathbb C`$, and they separate the points. So $`p\mapsto(\bar f(p))_f`$ is a homeomorphism of $`\gamma\omega`$ onto a compact subset of $`\mathbb C^{\mathrm{so}(\mathcal E)}`$. It extends $`\delta`$, and $`\delta[\omega]`$ is dense in its image. So the image is $`h(\mathcal E)`$, and the remainder goes to the Higson corona. ∎

## 4. The corollaries

*Proof of Corollary 2.* Let $`K`$ be a nonempty compact metrizable space with metric $`d`$. Choose a sequence $`(q_n)`$ in $`K`$ such that every nonempty open subset of $`K`$ contains $`q_n`$ for infinitely many $`n`$. In $`K\times[0,1]`$ let $`\gamma\omega=(K\times\{0\})\cup\{(q_n,\tfrac1{n+1}):n\in\omega\}`$ and identify $`n`$ with $`(q_n,\tfrac1{n+1})`$. This set is closed, its points outside $`K\times\{0\}`$ are isolated, and they are dense. So it is a metrizable compactification of $`\omega`$ with remainder homeomorphic to $`K`$. Metrizable spaces satisfy (S). Theorem 1 applies. ∎

*Proof of Corollary 3.* Let $`g:\beta\omega\setminus\omega\to K`$ be continuous and onto. The quotient of $`\beta\omega`$ in which two points of $`\beta\omega\setminus\omega`$ are identified if they have the same image under $`g`$ is a compactification $`\gamma\omega`$ of $`\omega`$ with remainder homeomorphic to $`K`$.

Let $`z\in K`$ have a neighbourhood base in $`K`$ of size $`\kappa\lt\mathfrak p`$. In $`\gamma\omega`$ the remainder is the intersection of the open sets $`\gamma\omega\setminus n`$, $`n\in\omega`$. So $`\{z\}`$ is the intersection of at most $`\kappa+\aleph_0`$ open subsets of $`\gamma\omega`$. In a compact Hausdorff space such a point has a neighbourhood base $`\mathcal U`$ of size at most $`\kappa+\aleph_0\lt\mathfrak p`$. We may assume that $`\mathcal U`$ is closed under finite intersections. Let $`A\subseteq\omega`$ and $`z\in\overline A`$. Every $`A\cap U`$ with $`U\in\mathcal U`$ is infinite, because $`z\notin\omega`$ and the points of $`\omega`$ are isolated. By the definition of $`\mathfrak p`$ there is an infinite $`X\subseteq A`$ with $`X\subseteq^*U`$ for all $`U\in\mathcal U`$. It converges to $`z`$. So (S) holds, and Theorem 1 applies.

Let $`K`$ be a nonempty perfectly normal compact Hausdorff space. By a theorem of T. Przymusiński, [*Perfectly normal compact spaces are continuous images of* $`\beta\mathbb N\setminus\mathbb N`$ (1982)](https://doi.org/10.1090/S0002-9939-1982-0671232-1), $`K`$ is a continuous image of $`\beta\omega\setminus\omega`$. Its points are $`G_\delta`$ sets, so they have countable neighbourhood bases. ∎

**Remark.** By Parovichenko's theorem every compact Hausdorff space of weight at most $`\omega_1`$ is a continuous image of $`\beta\omega\setminus\omega`$. So if $`\mathfrak p\gt\omega_1`$, every nonempty such space is the Higson corona of a cellular finitary coarse structure on $`\omega`$. Banakh and Protasov proved this under $`\omega_1=\mathfrak c`$. Problem 3.2 of the problem paper asks whether it holds in ZFC, for finitary structures that need not be cellular. This note does not decide that.
