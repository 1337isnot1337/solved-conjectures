# A p-adic contraction for finite libraries of width-four defect chains

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This gives a measure-zero obstruction for some fixed libraries of the [nested (1,2,4,8) templates](four-prime-single-quadratic-nested-chain.md). It does not exclude a particular integer orbit in a null set, arbitrary libraries, or infinitude of primary pseudoperfect numbers.

A template (d,h,c) with positive integer gaps and coprime adjacent gaps sends a seed t through

    D=t(t+d),   V=D(D+h)/d,   Z=V(V+c)/h,   W=Z(Z+1)/c.

Here W is the new seed, and the new candidate primes are t+d, (D+h)/d, (V+c)/h and (Z+1)/c. Fix an odd prime p and write E=v_p(dhc), and s for the number of d,h,c divisible by p. Consider regular permitted steps over Z_p: all intermediate values lie in Z_p, those four candidate quotients lie in Z_p, and the four derivatives

    2t+d,  2D+h,  2V+c,  2Z+1

are p-adic units. This regularity condition is explicit and is not presumed for arbitrary prime-producing steps.

Work backwards from a prescribed W. First solve Z(Z+1)=cW, then solve V(V+c)=hZ, then D(D+h)=dV, then t(t+d)=D. A quadratic over the residue field has at most two simple roots; a chosen simple root lifts uniquely for every target in that residue class. If p divides c, h or d, the corresponding permitted equation forces respectively Z≡−1, V≡−c or D≡−h (mod p), leaving at most one residue instead of two. The root choices are independent of W modulo p across each full branch: a stage with multiplier divisible by p has a constant right side modulo p; for a stage with unit multiplier following a variable output residue one may first restrict W to a single residue class. This gives at most 2^(4−s) regular inverse branches **on each W residue class**. The same bound applies after restricting to any measurable subset of output residues.

For a fixed W residue and fixed branch, subtraction of its two equations in each variable shows that input difference has p-adic absolute value p^(−E) times output difference: the other factor in the subtraction is a unit by regularity. On that residue class the inverse multiplies Haar measure by p^(−E), first on balls (it maps an output ball bijectively onto an input ball), then on all measurable sets. To see the ball assertion, an isometric embedding after rescaling induces injections between finite residue sets of the same size at every finer precision, hence bijections. Therefore a single backwards step gives a measure bound 2^(4−s) p^(−E).

For a finite library of templates at this same p, add their bounds over the library. If

    rho = sum over templates of 2^(4−s) p^(−E) < 1,

then the set of starts admitting k consecutive regular steps while changing templates arbitrarily has measure at most rho^k. This follows by induction on k, applying the backwards measure bound to the set of permissible starts for k−1 steps. In particular the infinite regular survivor set has Haar measure zero.

## A case where regularity is automatic

If p divides both d and c, then h is a unit since adjacent gaps are coprime. At a coprime prime specialization t is a unit: p dividing d and t would make the proposed prime t+d divide t. The backwards congruences give Z≡−1 and D≡−h, while V²≡−h and t²≡−h are unit residues. Thus all four derivatives are units. In fact if −h is a square unit modulo p, there are exactly four inverse branches for all W in Z_p: one Z residue, two V residues, one D residue, two t residues. They have disjoint images (different choices change an intermediate residue, determined by the exact input) and each multiplies measure by p^(−E). A single such template then has exactly (4/p^E)^k measure surviving k iterations of the local constraints. This is an exact computation for the relaxed local survivors, not a primality assertion.

As an exact test take p=3 and (d,h,c)=(3,53,1347), the template yielding (17,97,461,7901) at the illustrative non-PPN seed 14. Here E=2. For k=1 through 5 the counts of residue classes mod 9^k are 4,16,64,256,1024, obtained by direct modular iteration, preserving the forced residue Z≡−1 mod 3 and losing one ternary digit at each division by 3. This matches the formula. For any two templates with a common odd p dividing d,c in both, rho≤8/9; so these two-template libraries likewise cannot sustain a positive-measure set of starts. A null survivor set can still contain integers, and templates sharing no such regular prime are not addressed by this argument.
