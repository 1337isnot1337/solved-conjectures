# Kelly–Ulam: recover missing-row walk measurements from proper counts

**2026-12-15.** Restricted continuation of [ambiguous cell markings](SWITCH-MARKING-PARITY.md). The main point here is the *proper-pattern truncation* and its application to linear and quadratic tests on unresolved switch markings, not a new version of the classical controllable-card theorem. Direct written audit; no independent review, formal verification or priority claim.

## Exact recovery to a finite depth

Let the parent G have n vertices, and a fixed card C have m=n−1 vertices, adjacency A, and missing binary row r. Suppose we know induced counts in G through order q, where 2≤q<n. In particular the ordinary deck supplies these counts for q=n−1. Optionally use colors, but only if the compatible coloring of each supplied proper piece and of C is actually known. For example, if all original degree values are separated by at least two, each ordinary card vertex's original degree is determined by its observed degree and the known parent degree values. The deck then provides ordinary induced motif counts with original degree colors by summing over those colored cards. Fix any rational weight f on the colors, with card vector f_C; the root weight f(v) is known in this example from its edge deficit.

From these data recover exactly, for every j≤q−2,

    rᵀ A^j r,    and    f_Cᵀ A^j r.

Use formal series in t and R=(I−tA)⁻¹. Put S=rᵀRr, D=(1−t²S)⁻¹, and W_f=f_CᵀRr. For a graph M define E_M(f,g)=f_Mᵀ(I−tA_M)⁻¹g_M. Block inversion gives

    E_G(f,g) − E_C(f,g) = D (f(v)+t W_f)(g(v)+t W_g).

The Schur determinant gives D=det(I−tA_C)/det(I−tA_G), hence the coefficient of t^i in log D is (tr A_G^i−tr A_C^i)/i for i≥1. Closed walks of length i≤q use at most i vertices, so all those traces are known from the proper induced counts. Open walks of length i≤q−1 use at most i+1 vertices, so all E_G(f,g) coefficients through t^(q−1) are known. In both cases one can group walks by their image set and sum the onto-image walk count inside its marked induced graph, including endpoint weights for the open walks; repeated vertices cause no difficulty.

Thus D is known through t^q and S=(1−D⁻¹)/t² through t^(q−2). With e the all-ones weight, the formal square root with constant 1 of (E_G(e,e)−E_C(e,e))/D equals 1+t W_e through t^(q−1). After obtaining W_e, divide E_G(f,e)−E_C(f,e) by D(1+t W_e), subtract f(v), and divide by t to recover W_f through degree q−2. The square root is over the rationals before reducing any integer coefficient modulo two. There is no use of a spanning walk, a candidate matching of other cards, or full characteristic-polynomial reconstruction in this finite-depth formula.

For comparison with the classical full generalized-spectrum method: [Wang, Wen and Guo (2025)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i4p33) recover the rooted spectral constraints in their overgraph characterization and credit Hong for reconstructibility from a controllable card. We make no new controllable-card claim. Here any certified weights can be used by counting proper colored motifs directly. If b≥2 linearly independent card weight vectors generate an m-dimensional span under A, their powers of degree ≤m−b already span: the successive spaces increase by at least one dimension until stable, and once a space is stable it is A-invariant. So the proper-count data with q≥m−b+2 suffice to pin down r by linear equations, conditional on access to the required colors.

## Binary filters for switch candidates

For a cell with size divisible by four and regular degree d, write r=K u over F2, where K=A+(d mod 2)I and u is a valid mark vector. The recovered mixed walk quantities for integer weights give ordinary-deck linear tests

    (A^j f_C)ᵀ K u = f_Cᵀ A^j r mod 2.

These rows can be appended to the [degree-class rank test](SWITCH-MARKING-PARITY.md). In the unweighted case the full binary walk space already appears in the proper-order truncation for q=n−1. Indeed for A symmetric with zero diagonal over F2, eᵀA^l e=0 for all l>0: the odd case is the alternating quadratic form, and for even l=2s the expression reduces to eᵀA^s e via xᵀx=eᵀx. Thus the Krylov vectors A^j e are mutually orthogonal except possibly e with itself. If m is even their span is totally isotropic and has dimension at most m/2. If m is odd, their positive powers lie in the nondegenerate space e^⊥ of dimension m−1 and form a totally isotropic subspace of dimension at most (m−1)/2. Including e gives the bound ceil(m/2), which is the familiar modulo-two walk-rank bound (see [Wang (2017)](https://doi.org/10.1016/j.jctb.2016.07.004)). The consecutive prefix through degree m−2 spans the cyclic space because this dimension is at most m−1 for m≥2. That is exactly the finite range above.

The recovered closed quantities add modulo-four tests. Let K̃ be the entrywise 0/1 integer lift of K. For a binary marking,

    r_i = sum_a K̃_ia u_a − 2 sum_(a<b) K̃_ia K̃_ib u_a u_b  mod 4,

because this is the XOR expansion with higher powers of 2 dropped. For B=A^j over the integers, use

    rᵀBr = sum_i B_ii r_i + 2 sum_(i<l) B_il r_i r_l  mod 4.

Substitute the XOR expansion into the diagonal terms and the linear modulo-two row formula into products. The result is an explicit quadratic congruence in the marks. Neither input spectral parity nor a linear mixed-walk test alone enforces this constraint. These are necessary equations and upper bounds on possible rows, not a claim that every modular solution is legal.

**Example where the quadratic test is strictly stronger.** Let C be a 12-cycle with labels 0 through 11 cyclically. Two possible marked triples for a size-four cell of regular degree one are {0,1,4} and {0,1,6}. Each induces an edge and an isolate, so the completion rule gives respectively neighbor sets {2,3,4,5,11} and {2,5,6,7,11}. Both parents have identical degree histograms: the card is 2-regular and five vertices are promoted. They also match *every* mixed walk measurement using the all-ones vector, since A^j e=2^j e. But their missing neighborhoods induce three versus two edges, so rᵀAr is six versus four, different modulo four. Proper triangle counts in the full deck reject the alternative. The example illustrates strictness of the filters, not a full-deck collision or an assertion that the two completions themselves are switching mates.

**Audit and next step.** The open-versus-closed length offset is essential and is accounted for before dividing by t or t². The signed series computations are over the rationals; the recovered coefficients are integers before congruences are imposed. The example checks every all-ones mixed moment, not just a finite prefix. Next: combine these tests with card automorphism orbits to produce examples where several genuine switch mates survive the linear tests but the quadratic congruences, possibly with reconstructible weights, isolate the actual row.
