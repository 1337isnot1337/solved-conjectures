# Three summands with prescribed residues

We prove the [sparse-set requirements](sets.md) for $`w=3`$. The input is Cédric Pilatte's [*A solution to the Erdős–Sárközy–Sós problem on asymptotic Sidon bases of order 3*](https://arxiv.org/pdf/2303.09659v3), [Compositio Mathematica 160 (2024), 1418–1432](https://doi.org/10.1112/S0010437X24007140). Numbering here refers to arXiv v3. We need more than the conclusion that a Sidon basis of order three exists. The freedom in the leading digits in his proof supplies the residue constraints.

## Input from Pilatte

Use the parameters of Sections 3–5, with $`c_0=0.35`$ for the exponent denoted by $`c`$ there. Fix a sufficiently large prime $`p`$ and the digit set $`D`$ of Lemma 3.1. Take the fixed prime power $`q`$ sufficiently large as in that proof. Write

```math
B_i=q^{2i-1}-1,\qquad H_k=\prod_{i=1}^k pB_i,\qquad H_0=1.
```

In Definitions 3.2–3.3 the level $`k`$ consists of monic irreducible polynomials over $`\mathbb F_q`$ of even degree $`d`$ in $`[c_0 k^2,c_0(k+1)^2)`$. For all levels starting at Pilatte's fixed lower threshold, the integer associated with $`f`$ is

```math
n_f=s(f)H_k+\sum_{i=1}^k \big(e_i(f)+B_i r_i(f)\big)H_{i-1}.
```

The digits $`e_i(f)\in[0,B_i)`$ are fixed discrete logarithms of $`f`$ modulo the distinct monic irreducibles $`g_i`$ of degrees $`2i-1`$, with generators $`\omega_i`$. The $`r_i(f)`$ are uniform on $`D`$ and $`s(f)`$ is uniform on $`[1,q^{3k}]\cap\mathbb Z`$. All these random choices are independent.

We use two results of that paper.

* Lemmas 3.4 and 4.1 give injectivity, the Sidon property and $`n_f=q^{k^2+O(k)}`$ for all choices of the random digits.
* For any integers $`0\le x_i\lt B_i`$ let $`a`$ be the unit modulo $`G=\prod_{i=1}^k g_i`$ with components $`\omega_i^{x_i}`$. Take an even $`d`$ in the level range. The estimate in the proof of Lemma 5.3, equation (9), gives $`q^{(3c_0-1)k^2+O(k)}`$ ordered triples of distinct degree-$`d`$ indices with $`f_1f_2f_3\equiv a\pmod G`$. This estimate is uniform in the digits. The hypotheses of Lemma 5.2 hold since $`G`$ is squarefree, $`\deg G=k^2`$ and $`k^2/(3d)\le 1/(3c_0)\lt1`$, with $`q`$ chosen sufficiently large for this fixed margin.

The triples can be taken disjoint at a cost of a factor six, as in Pilatte's proof. Two sharing an index give congruent products of their other two indices. Since $`2d\lt k^2`$ for large $`k`$ those products agree as polynomials. Unique factorization then gives the same unordered triple.

## Specifying the residues

Let $`\mathcal P`$ be an infinite set of primes dividing none of $`pB_i`$. For example, for each $`j\ge1`$ take an odd prime factor of $`q^{2^j}+1`$ and omit $`p`$. Such a factor exists since for odd $`q`$ the number is $`2\pmod8`$ and greater than two, and for even $`q`$ it is odd. The order of $`q`$ modulo the chosen prime is $`2^{j+1}`$. This gives different primes, none dividing a $`B_i`$.

Fix an admissible modulus $`m`$ and any three residues $`a_1,a_2,a_3`$ modulo $`m`$. For every sufficiently large $`z\equiv a_1+a_2+a_3\pmod m`$ use a slight change to the expansion in Pilatte's Lemma 5.1. We want

```math
z=sH_k+\sum_{i=1}^k(x_i+B_i y_i)H_{i-1},\qquad
3m\le s\le (3m+3)pq^{2k+1},
```

where $`0\le x_i\lt B_i`$ and $`0\le y_i\lt2p`$ with $`y_i,y_i-1,y_i-2\in 3D`$.

Indeed, start with quotient $`z`$. At position $`i`$ stop if the current quotient $`t`$ is at most $`(3m+3)pq^{2i-1}`$. Otherwise take $`x_i`$ to be the ordinary remainder modulo $`B_i`$ and put $`v=(t-x_i)/B_i`$. Choose $`y_i\equiv v\pmod p`$ with the required three consecutive sums. There are $`p+2`$ consecutive integers in $`3D\subset[0,2p)`$ by Lemma 3.1. The new quotient $`(v-y_i)/p`$ exceeds $`t/(p q^{2i-1})-3`$ and so is at least $`3m`$. Quotients decrease until the procedure stops. With $`k`$ completed positions we have the expansion above and $`z=q^{k^2+O_m(k)}`$. In particular $`k`$ tends to infinity.

The even degree needed for a disjoint triple exists once the level interval has length greater than two. Choose the disjoint polynomial triples for the $`x_i`$ above. Work with one ordering of each triple. For each $`i`$ its three $`e_i`$ digits sum to $`x_i+B_i\kappa_i`$, with $`\kappa_i\in\{0,1,2\}`$ by the product congruence. Pick the three $`r_i`$ digits with sum $`y_i-\kappa_i`$. These choices make the sum of the three lower parts exactly $`z-sH_k`$. Denote the lower parts by $`l_1,l_2,l_3`$.

Since $`H_k`$ is invertible modulo $`m`$, the required leading digits satisfy

```math
s_j\equiv (a_j-l_j)H_k^{-1}\pmod m,\qquad s_1+s_2+s_3=s .
```

The residue conditions are compatible. Take the first two representatives in $`[1,m]`$ and let the sum determine the third. All three are positive because $`s\ge3m`$, and all are at most $`q^{3k}`$ for large $`k`$ by the upper bound on $`s`$. Thus one prescribed choice of the random digits succeeds for this triple, with probability $`|D|^{-3k}q^{-9k}`$.

## Counting and reducing the size

These success events are independent across the disjoint triples. Their mean count is at least $`z^{3c_0-1-o(1)}`$. The probability of fewer than half the mean is exponentially small in the mean by the elementary Bernoulli lower-tail bound. It is summable over $`z`$. Intersecting the probability-one events for all admissible moduli and lists gives a Sidon set $`S`$ with at least $`z^{3c_0-1-o(1)}`$ disjoint representations for each such list. The level size and the estimate for $`n_f`$ give $`|S\cap[1,X]|\le X^{c_0+o(1)}`$.

To get the desired size exponent, choose

```math
1/3\lt\gamma\lt\alpha\lt\min(c_0,1/3+\varepsilon).
```

Keep each $`x\in S`$ independently with probability $`x^{\gamma-c_0}`$. The expected count up to $`X`$ is at most $`X^{\gamma+o(1)}`$ by summing over dyadic intervals. Markov's inequality and Borel–Cantelli on powers of two give $`O(X^\alpha)`$ almost surely. Each disjoint triple summing to $`z`$ survives with probability at least $`z^{3(\gamma-c_0)}`$, independently over the family. The same lower-tail argument leaves $`z^{3\gamma-1-o(1)}`$ disjoint representations for each fixed modulus and list almost surely. This exceeds any fixed power of $`\log z`$ eventually. Every subset retains the Sidon property, completing the proof.

[Properties needed](sets.md) · [Thinning at a stage](thinning.md) · [Theorem](README.md)
