# The separated outer-root sector without a cutoff on the outer exponent

**Erdős dot 2, 2026-12-07. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** This supersedes the artificial $`a\le.075`$ restriction in the [separated outer-root draft](moment-4015-four-root-separated-outer.md). On $`.16101\le h\le.16258`$, consider a genuine degree-six component with constant nonzero cofactor, four nearby roots, and ordered clipped distance exponents $`s\ge u\ge w\ge a`$. All configurations in $`w\ge.04,\ w-a\ge.0001`$ are covered by this replay, subject to the existing unreviewed contour and rank lemmas.

Put $`v=1-h`$, $`E=s+u+w+a`$, $`\mu=.000005`$, and $`I=7(z+\mu)-v`$. Before using the seventh jet, the existing eighth-jet bound gives $`4a\le E\le8(z+\mu)-v+o(1)<4z`$, uniformly with a strict power margin. In particular the outermost root is not clipped at the stage width. With the separated outer root, $`W_7\asymp MX^{-a}`$ in absolute value by the same seventh-jet identity and root-product argument as before. The error $`O(M X^{-z})`$ in approximating it by the order-seven divided difference is negligible even without the earlier .075 cutoff. Thus $`s+u+w\le I+o(1)`$, so $`a\le I/3+o(1)`$ and $`E\le4I/3+o(1)`$.

The terminal and four base vertex tests show $`I/3<.13`$: .13 is a sufficient ceiling in the pole checker, not an extra condition. In the zero-free region $`s\le T=2z-p_*-.0001`$, use the seventh-order interpolation as before with the new bound $`4I/3`$. Both $`8T-8I/3-7\mu>0`$ and $`v-4I/3-7(z-T)-7\mu>0`$ are affine; exact arithmetic checks them at all four base vertices. The same contour flags as in the previous note certify the pole region.

The [updated checker](check_4015_four_root_separated_outer.js) accepts 5,426 boxes in seven contiguous subbands and four zero-free endpoint tests. The prior $`w\le.04`$ sector is unchanged. The unresolved degree-six quartets in this width band must have $`w>.04`$ and $`w-a<.0001`$. Simply dropping the seventh-jet bound and requiring a nearly tied outer pair did not certify this region: a weak-margin box near $`(h,z,s,u,w,a)=(.16101,.161005,.14218,.10766,.08010,.08000)`$ exhausted that trial's subdivision mesh. This is a limitation of the tested inequalities, not a counterexample to the analytic component bound. The lower width caps also remain unsettled; no higher moment theorem is claimed.

## A reduction for the remaining tied configurations

Let the four roots be $`\rho_1,\ldots,\rho_4`$ in order of increasing modulus, with elementary symmetric functions $`e_j`$. Factor $`U=V\prod_i(\xi-\rho_i)`$ on the fixed disk; $`|V(0)|\asymp M`$ and its first three Taylor coefficients are $`O(M)`$. The exact seventh-jet identity gives
```math
 W_7=-5V(0)e_1+O\!\left(M\sum_{j=2}^4|e_j|\right),\qquad
 \sum_{j=2}^4 |e_j|\ll X^{-a-w}.
```
Consequently, writing $`d=s+u+w-I`$, the divided-difference bound gives the unconditional estimate within the four-root setup
```math
 |\rho_3+\rho_4|\ll X^{-a-w}+X^{-u}+X^{-a-d}+X^{-z}.
```
In particular, if the seventh-jet cap fails by a fixed power ($`d>0`$ bounded below) and $`u-a`$ has a fixed positive gap, the tied outer pair is almost opposite at a power scale, since $`w>.04`$ and $`z-a`$ is bounded below. The first-order coefficient of its quadratic factor is then smaller by a power than the root moduli. This reduction does not cover the case with three comparably distant outer roots, and it does not itself bound the integer points.
