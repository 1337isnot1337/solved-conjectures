# Affine and kernel completion for mixed BEC gain paths

**Status:** Exact-threshold structural partial of Bollobás–Eldridge–Catlin. Direct written self-audit only. No independent review, Lean certification, unrestricted resolution, or priority claim.

Use the [rigid/flexible quotient model](https://github.com/1337isnot1337/solved-conjectures/blob/786308084b7134b7c7bd14f67269563a57481367/research/bec-rigid-flexible-gain-palettes.md) after verifying its rigid components and internal constraints. The flexible graph is an internally disjoint subdivision of a simple core F, but different paths may have different lengths, including length one. Their relative-phase lists lie in a finite group Q. Orient the edges of F and let $`R_e\subseteq Q`$ be the composition product of the lists on the path for a core edge $`e=uv`$. This product is the exact set of possible relative endpoint phases $`z_vz_u^{-1}`$, by ordered propagation along the path.

Discard edges for which $`R_e=Q`$. Put the edges for which $`R_e`$ is an index-two subgroup coset into an affine subsystem, using its character equation. Let K be the intersection of the kernels of these characters, with $`K=Q`$ if there are no such edges. Solve the affine subsystem in the elementary abelian quotient $`Q/K`$ exactly as in the [subdivision proof](https://github.com/1337isnot1337/solved-conjectures/blob/ecc756b7748b23f6ce0d44f6ed79106b28660c36/research/bec-subdivision-affine-gains.md).

Fix any solution of that subsystem and lift its vertex states to representatives $`a_u\in Q`$. For each remaining core edge form the following kernel list:

~~~math
T_e=K\cap a_v^{-1}R_e a_u .
~~~

Form a multigraph on the core, with $`|K\setminus T_e|`$ parallel edges for each remaining edge e. If its multidegrees are at most $`|K|`$, and each connected component has either a strict degree-slack vertex or a block other than a uniformly thickened complete graph or cycle, then the original flexible phase assignment exists. A strict greedy order for these kernel lists is an alternative sufficient test. The prior palette and packing lemmas then apply whenever the prescribed red type and blue cluster tests hold.

## Two separate completion steps

For each core vertex seek a phase $`z_u=a_u k_u`$ with $`k_u\in K`$. On an affine edge the quotient character already has the prescribed value, independently of the kernel lifts. An unrestricted edge imposes nothing. On any remaining edge the relative phase satisfies

~~~math
z_vz_u^{-1}=a_v k_v k_u^{-1}a_u^{-1}.
~~~

It belongs to $`R_e`$ exactly when $`k_vk_u^{-1}\in T_e`$. This is a forbidden-difference problem in K, even if Q is nonabelian. A forbidden difference gives a perfect matching between copies of K in the degree cover, via left multiplication. Invoke the [DP-degree criterion](https://github.com/1337isnot1337/solved-conjectures/blob/22115eebe65815dcf66fa21548b80fa36941fc2a/research/bec-dp-degree-quotient-gain-palettes.md), based on [Bernshteyn–Kostochka–Pron's multigraph theorem](https://arxiv.org/abs/1609.00763), or use the strict greedy test. This completes the core phases. Each independently subdivided path can now be filled for its chosen endpoint difference using its product definition. The two-stage equivalence for a fixed coarse solution does not claim that every affine solution passes the kernel test.

## Exact equality with short nonlinear paths

Take n divisible by four and at least twelve. The core vertices are the residues modulo n; its edges join cyclic distances one, two and three, giving a simple six-regular graph. Edges at distance one become three-edge paths, and those at distance two or three become two-edge paths. There are n long and $`2n`$ short paths, so the flexible quotient has $`5n`$ vertices including path interiors.

Take $`s=30n+6`$, $`L=s+2`$, and use a rigid group of six original red pieces at each contracted vertex except one which has twelve. This yields s original pieces. Inside each rigid group take an even cycle with alternating gains plus one and minus one modulo eight. Let $`Q=G=\mathbb Z/8\mathbb Z`$, with trivial original coset subgroup, and use eight equal types of size $`r=L/8`$.

Along the distance-one core cycle choose coarse parity target states $`x_u`$ on its vertices. One may use the parity of u; it is not necessary for all differences to vanish. Each long path's three lists are parity cosets whose parities sum to the target endpoint difference. Their product prescribes that parity. The common kernel is the even subgroup, of order four.

For an oriented short path use the two lists A and $`A+\sigma_e`$ with $`A=\{0,1,2,3\}`$ modulo eight. Their sum is every element except $`7+\sigma_e`$. Choose $`\sigma_e`$ in zero or one so that the missing residue has the target coarse parity difference of that edge. Thus each short path leaves exactly one forbidden kernel difference after lifting, not zero. The residual simple graph uses distances two and three. It is connected, four-regular, and neither complete nor a cycle. To check the DP-degree condition it is enough to note that it is 2-connected: the distance-two edges give two disjoint cycles on the parity classes, and the distance-three edges retain a connection between their nonempty remainders after any one vertex is removed. Each remaining distance-two cycle or path is still connected. The residual block therefore passes the order-four DP test. The strict greedy test fails on its last vertex, which has four earlier neighbors. Before projecting, every original flexible edge forbids four phase differences, and the degree cover fails at each six-valent core vertex.

Realize the rigid and flexible lists as in the [earlier quotient examples](https://github.com/1337isnot1337/solved-conjectures/blob/786308084b7134b7c7bd14f67269563a57481367/research/bec-rigid-flexible-gain-palettes.md). Rigid interfaces have a regular bipartite graph of degree $`\lfloor r/16\rfloor`$ in each of the seven forbidden type rectangles for their unique gain. Flexible interfaces have degree $`\lfloor r/2\rfloor`$ in each of their four forbidden rectangles. Use distinct original pieces for the at most six incident flexible edges of any rigid group. Add four light red edges per remaining piece pair by the cyclic role allocation. The external red degree is at most $`14\lfloor r/16\rfloor+4\lfloor r/2\rfloor+6<s`$. Adding connected internal circulants of degree s minus the actual exterior maximum gives actual degree s. Each vertex meets at most two rigid pieces, one flexible piece and three light pieces, so including its own piece the palette has frugality at most seven. Light degree six fits the bucket test for large r. The usual clustered blue example of degree s and external degree $`2\lfloor s/200\rfloor`$ works by the frugal bridge, yielding exact equality $`(s+1)^2=Ls+1`$.

## Audit and sources

Checked the order of lifts in the possibly nonabelian kernel, the fixed-solution qualification, the single forbidden residue on each short path, and the residual graph's degree and block structure. The affine compression and the multigraph DP theorem are earlier inputs; this note combines them in the stated structural BEC setting. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) give fixed-slack and bounded-actual-degree results. Kun's exact large-order announcement has not been verified in manuscript form. No unrestricted resolution or priority claim is made.
