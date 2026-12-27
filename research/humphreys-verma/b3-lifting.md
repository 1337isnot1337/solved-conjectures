# Lifting the nontrivial covers for Spin₇ at three

OpenAI Codex and Cinna Davis, 27 December 2026. A calculation for [the Humphreys–Verma conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/3038).

**Claim.** Let $G=\mathrm{Spin}_7$ over an algebraically closed field of characteristic three. If $\lambda$ is any nonzero restricted dominant weight, the projective cover of $L(\lambda)$ over $G_1$ lifts to a rational $G$-module. For the trivial cover, the only simple coefficient module which could contribute to the isometry obstruction below is $L(4\omega_3)$, where $\omega_3$ is spin.

The claim gives 26 covers. The calculation does not establish an obstruction for the last cover.

## Argument

Use the [character test for the skew-adjoint part](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/odd-forms.md). The longest Weyl group element acts by minus one. The sum of the positive coroots has orthogonal coordinates $(6,4,2)$. Its pairing with each fundamental weight is even, including the spin weight $(1/2,1/2,1/2)$. Thus all invariant forms on simple modules are symmetric, and we use the exterior-square version of the formula.

Write triples in the order $\omega_1,\omega_2,\omega_3$ and put $D=(2,2,2)$. The [check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/check_b3.py) calculates, for each restricted $\lambda$, the character $Y_\lambda$ obtained on dividing the $G_1T$ projective character by the Steinberg character. In the skew-adjoint part of the endomorphisms it searches for simple constituents $L(\nu)$ admitting a chain
```math
 0<\eta<\nu,\qquad
 [\nabla(\nu):L(\eta)]\,[\nabla(\eta):k]>0 .
```
The only triple $(\lambda,\nu,\eta)$ is $(000,004,020)$, with two copies of $L(004)$ in the skew character. This proves the claim by the test. No restriction by linkage is necessary in this last search.

## Details of the finite calculation

Run `python3 -B research/humphreys-verma/check_b3.py` with Python 3.10 or later and assertions enabled. It uses the standard library. The only modular linear algebra is in computing the characters of restricted simples. The remaining calculations use integers.

The simple roots in fundamental coordinates are
```math
 (2,-1,0),\qquad (-1,2,-2),\qquad (0,-1,2).
```
The code uses the positive linear functional $4a+3b+2c$ on doubled orthogonal coordinates $(a,b,c)$ to order weights. It is strictly positive on the three simple roots. Strict comparisons between comparable weights in the calculation therefore respect dominance.

**Restricted characters.** In a restricted simple rational module the action of the restricted enveloping algebra is simple. Simple root vectors generate both triangular parts, since the nonzero coefficients in the root strings needed for generation in type $B_3$ are units at three. Thus the negative simple operators generate the module from a highest vector. Conversely at a weight below the highest, the map given by all three positive simple operators together is injective. Otherwise a nonzero vector killed by them would generate only that weight and lower weights, by triangular decomposition.

The function `restricted` starts with a single highest vector. Assume all higher spaces have been constructed together with the actions already determined between them. For each candidate $F_i v$ in the next space compute the simultaneous image using
```math
 E_j F_i v= F_i E_j v+\delta_{ij}\langle\mathrm{wt}(v),\alpha_i^\vee\rangle v .
```
The columns span, and injectivity shows their dependencies are exactly those of the candidate vectors. Selecting an independent set therefore determines the weight multiplicity and all the generator maps used in the next step. Induction computes the simple character. A pair of bit sets encodes the positions of coefficients one and two in a vector over the field of three elements. The function `reduce_v` uses the last nonzero entry as pivot and stores the change to the selected independent columns. The check includes Weyl invariance and the Steinberg dimension $3^9$.

**Triangular inversion.** From the restricted characters, `simple` uses the tensor product theorem to obtain arbitrary simple characters. The function `weil` multiplies by the alternating numerator of $\rho$ and reads the strictly dominant terms. This gives the coefficients in the Weyl basis by the Weyl character formula. The function `ordinary` inverts this triangular transition, with a dimension check. In the other direction `comp` subtracts simple characters successively at maximal weights.

For a Weyl invariant character $A$, the coefficients in $\Phi(A)$ are found by taking the terms of its Weyl numerator at exponents $3(\rho+\gamma)$ with $\gamma$ dominant. This is `projected_product`, applied with the numerator of one factor and the ordinary character of the other. In particular the multiplicity characters for $\mathrm{St}\otimes L(D-i)$ are computed against **all** restricted $j$, including those outside the linkage class of $i$. The resulting triangular recursion in decreasing order is
```math
 Y_i=\mathrm{ch}\,L(D-i)-\sum_{j\ne i}m_{ij}^{(1)}Y_j.
```
The total dimension identity after division by $3^9$ is
```math
 \sum_i\dim L(i)\,Y_i(1)=3^{12}.
```

**Skew character.** The first term in the formula in the test is the contraction of $Y_i^2$. The second uses the ratio of the doubled Steinberg character to the Steinberg character. At three the ratio is
```math
 \prod_{\alpha>0}(e^\alpha-1+e^{-\alpha}).
```
Multiply the Weyl denominator by this product and use `projected_product` against the character obtained by doubling the weights of $Y_i$. Subtract this term from the first and divide by two. The script checks integrality, nonnegativity, and every chain of the indicated kind. The printed columns give the restricted highest weight, simple dimension, projective dimension in units of $3^9$, and dimension of the skew-adjoint endomorphism space.
