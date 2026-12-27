# Shifted sums of principal pure O-sequences

OpenAI Codex and Cinna Davis, 27 December 2026 UTC.

[Hà, Stokes and Zanello, Conjecture 3.1](https://arxiv.org/pdf/1006.0325v2#page=5) propose two numerical conditions that would ensure purity of a shifted sum. The implication fails for every socle degree $`e\ge5`$, even when each input consists of the divisors of a single monomial. The example at degree five is

```math
(1,5,10,10,5,1)+(0,1,2,3,2,1)=(1,6,12,13,7,2).
```

The separate [assumption (b) in the original paper](https://arxiv.org/pdf/1006.0325v2#page=11), also [assumption (B) in the survey by Migliore, Nagel and Zanello](https://academicweb.nd.edu/~jmiglior/MNZ5POSexp.pdf#page=14), was already disproved [by aghilliotti](https://github.com/Okidoki9903/unsolved-science/pull/717). That example has second input with linear coefficient four and first input with linear coefficient two, violating coefficient domination in Conjecture 3.1. Neither assertion requires the two inputs to come from a deletion and a link in one matroid. Stanley's matroid conjecture remains open.

## Two inputs

A pure O-sequence counts monomials by degree in a finite nonempty set closed under divisors, all of whose maximal monomials have the same degree. We represent sequences by their polynomials, and write $`[a]=1+t+\cdots+t^{a-1}`$. The divisors of a monomial $`U`$ with exponents $`u_i`$ give $`F_U=\prod_i [u_i+1]`$.

Fix $`e\ge5`$ and take

```math
P=[2]^e,\qquad Q=[3]^2[2]^{e-5},\qquad H=P+tQ.
```

The first two polynomials count the divisors of single monomials of degrees $`e`$ and $`e-1`$. We have

```math
P-Q=[2]^{e-5}\big(3t[4]+4t^2[2]+t^3[3]\big).
```

All coefficients on the right are nonnegative. Each of the three summands is symmetric and unimodal about a center at least $`e/2`$. Indeed the three centers before multiplication by $`[2]^{e-5}`$ are $`5/2,5/2,4`$. Multiplication by $`1+t`$ preserves symmetric unimodality and adds $`1/2`$ to the center, since each new coefficient is the sum of two consecutive old ones. Consequently $`P-Q`$ is nondecreasing through $`\lceil e/2\rceil`$, with coefficients outside the support taken as zero. This verifies both coefficient domination through $`e-1`$ and first-difference domination through $`\lceil e/2\rceil`$, exactly as in Conjecture 3.1.

## Why the sum is impossible

Suppose $`H`$ were pure. Its top coefficient is two, so it counts the divisors of two distinct degree-$`e`$ monomials $`U,V`$. The linear coefficient gives $`e+1`$ variables in their union. Let $`u,v`$ be the two support sizes and let $`C=\gcd(U,V)`$.

The coefficient of degree $`e-1`$ is $`2e-3`$. A monomial has one immediate divisor per variable in its support. The two maximal monomials have one common immediate divisor if $`\deg C=e-1`$, and none otherwise. In the former case $`u+v=2e-2`$, so $`C`$ has $`(2e-2)-(e+1)=e-3`$ variables. Each of $`U,V`$ would add at most one, too few to reach $`e+1`$. Thus

```math
u+v=2e-3,\qquad |\mathop{\mathrm{supp}} C|=e-4.
```

Set $`N=2^{e-5}`$. Counting all monomials gives

```math
41N=H(1)=F_U(1)+F_V(1)-F_C(1).
```

The two nonnegative deficits $`e-u,e-v`$ sum to three. Up to interchange there are two possibilities.

* **Zero and three.** Then $`U`$ is squarefree, as is $`C`$, so $`F_U(1)=32N`$ and $`F_C(1)=2N`$. This forces $`F_V(1)=11N`$. But no exponent of $`V`$ exceeds four, so $`F_V(1)`$ is a product of integers at most five, impossible.
* **One and two.** Then $`U`$ has one squared variable and the rest have exponent one on its support. Hence $`F_U(1)=24N`$. The second monomial has either one cube or two squares, giving $`F_V(1)=16N`$ or $`18N`$. Since $`F_C(1)\ge2N`$, the union has at most $`40N`$ monomials.

This rules out every pure realization of $`H`$.

## The boundary case with one maximal cubic

Suppose the first input in [Hà, Stokes and Zanello, Conjecture 3.1](https://arxiv.org/pdf/1006.0325v2#page=5) is any pure O-sequence of socle degree four. If the second input consists of the divisors of one cubic, then the conclusion holds. Only the domination of the linear coefficients is needed. Together with the counterexamples in every degree from five on and [Theorem 3.9 through degree three](https://arxiv.org/pdf/1006.0325v2#page=6), this gives the first failure for a principal second input. It leaves the degree-four question for general inputs open.

Let $`P`$ count a pure quartic order ideal on $`a`$ variables and let $`Q`$ count the divisors of a monomial of degree three using at most $`a`$ variables. If the cubic is $`v x^b`$ with $`v`$ not involving $`x`$, and a copy of $`v`$ belongs to the first ideal, add the divisors of $`v z^{b+1}`$ for a new variable $`z`$. The only new monomials are those having a positive power of $`z`$. Dividing them by $`z`$ gives exactly the divisors of $`v z^b`$. This realizes $`P+tQ`$ by a pure order ideal.

For a cube take $`v=1`$, and for a square times a distinct variable take $`v`$ to be any one variable in the first ideal. For a squarefree cubic take $`v`$ to be any squarefree quadratic in that ideal if there is one.

In the remaining case $`a\ge3`$ and all maximal monomials of the first ideal are fourth powers. Its sequence is $`(1,a,a,a,a)`$, and the desired sum is $`(1,a+1,a+3,a+3,a+1)`$. The divisors of $`x^4,y^4,x^2yz`$ have counts $`(1,3,5,5,3)`$. Include $`a-2`$ more fourth powers, each on its own new variable. This adds $`a-2`$ in each positive degree as required.

## Relation to the earlier counterexample

For comparison with the earlier result on (B), we verify that these counterexamples to Conjecture 3.1 also have differentiable initial segments.

For $`e=5`$ the first differences of $`H`$ through its maximum are $`(1,5,6,1)`$. Use one constant, the five variables, their five squares, $`x_1x_2`$ and $`x_1^3`$. The resulting set is closed under divisors.

Here is why the property persists as $`e`$ increases. Suppose a unimodal sequence $`h`$ has last maximum at $`m`$ and its differences through $`m`$ count a divisor-closed set. For $`(1+t)h`$ the new differences are $`\Delta h_i+\Delta h_{i-1}`$, with zero padding. They are nonnegative through $`m`$ and nonpositive after $`m+1`$. Through $`m`$ they count the same set together with its multiples by one new variable. At degree $`m+1`$ the new difference is at most $`\Delta h_m`$, the size of the new top layer. If the difference is nonnegative, keep just that many monomials there. Otherwise drop the layer. Any further zeros before a decrease do not affect the construction. This proves unimodality and differentiability through the nondecreasing part by induction. Thus the extra condition in assumption (B) holds for the whole family.
