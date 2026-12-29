# Pinned interior rigidity and positive symmetric contact forces

**Related work.** [Mingyu Jeong, Lemma 5.2](https://hexagonmath.org/pdf/2612.00324v1#page=28) also gives positive equilibrium stresses and at least $`2|T|+1`$ incident unit edges for each nonempty set $`T`$ of non-extreme sites at finite multiplicity, for $`n\ge4`$. [Theorem 13](https://hexagonmath.org/pdf/2612.00324v1#page=29) uses this count for all such sites at once.

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. The first-order method is the standard strut-jamming linearization, as in [Donev et al.](https://pi.math.cornell.edu/~connelly/pdf/10.1016_j.jcp.2003.11.022.pdf); the application here pins only the boundary because all diametral pairs have both endpoints there.

Let $`X`$ be an exact minimizer, with $`h(n)<\infty`$. Let $`T`$ be any nonempty subset of its interior sites. Put $`u_x=0`$ outside $`T`$, and for every unit edge $`e=xy`$ with at least one endpoint in $`T`$, let $`a_e\in\mathbb R^{2|T|}`$ be the row
```math
 a_e\cdot u=(x-y)\cdot(u_x-u_y).
```
Then $`\{u:a_e\cdot u\ge0\text{ for all such }e\}=\{0\}`$. Otherwise translate the sites along the velocities $`t u_x`$: the squared unit distances satisfy
```math
 |x-y+t(u_x-u_y)|^2=1+2t\, a_e\cdot u+t^2|u_x-u_y|^2\ge1.
```
No pair meeting $`T`$ is diametral by strict convexity, so all affected upper bounds and initially strict lower bounds survive for small $`t>0`$. At least one moving site changes its distance to some pinned site; indeed any pair consisting of a moving and a pinned site has a squared-distance polynomial with strictly positive quadratic coefficient. This gives infinitely many exact optima, a contradiction.

The rows therefore positively span $`\mathbb R^{2|T|}`$, by separation of their finitely generated cone. In particular they have rank $`2|T|`$, and there exist strictly positive scalars $`\lambda_e`$ such that $`\sum_e\lambda_e a_e=0`$: for each $`e`$, express $`-a_e`$ as a nonnegative combination of rows and add these identities. The coefficients are symmetric on unoriented contacts and satisfy the equilibrium equation
```math
 \sum_{\substack{y\in X\\|y-x|=1}}\lambda_{xy}(x-y)=0 \qquad (x\in T).
```
There are at least $`2|T|+1`$ contacts incident to $`T`$, since the rows have full rank and a nontrivial linear dependence. Also removing any single row preserves rank (solve the strictly positive dependence for that row). This counts all contacts internal to $`T`$ only once. It is stronger than testing one site at a time: every coordinated first-order strut motion with the outside pinned is excluded.

## Nearby interior motion is controlled by boundary motion

Take $`T`$ to be the entire interior and $`B=X\setminus T`$ the fixed list of original hull labels. There is a constant $`C_X<\infty`$ such that, for any unit-separated labeled configuration sufficiently close to $`X`$, the Euclidean norm of the full displacement vector on $`T`$ is at most $`C_X`$ times its norm on $`B`$. No upper bound on the diameter of the nearby configuration is required here.

Indeed let $`u,v`$ be the displacement vectors on $`T,B`$ respectively. By compactness of the unit sphere and the zero-cone property, there is $`\eta>0`$ such that some incident contact row satisfies $`a_e\cdot u\le-\eta\|u\|`$ for each nonzero $`u`$. The first-order contribution $`b_e\cdot v`$ from its boundary coordinates is at most $`M\|v\|`$ with a constant $`M`$ independent of the chosen edge. Unit separation on this pair gives
```math
 \eta\|u\|\le M\|v\|+\tfrac12\bigl|u_x+v_x-u_y-v_y\bigr|^2
 \le M\|v\|+(\|u\|+\|v\|)^2,
```
where each displacement is extended by zero on the other set. If $`\|u\|+\|v\|\le\eta/2`$, absorb at most $`(\eta/2)\|u\|`$ to the left. Thus $`C_X=1+2M/\eta`$ suffices. If $`T`$ is empty the assertion is vacuous.

This reduction controls the interior for each particular hypothetical finite-multiplicity optimizer; it does not give uniform constants as $`n`$ grows or prove that the boundary admits a feasible nonrigid motion. Nor does it show that angular locking at an interior cut is impossible: all branch rotations considered there move some boundary points.
