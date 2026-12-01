# Column-specific linear measurements in Hamming neighborhoods

Let $n=2^m$ and use the [extended Hamming formulation](hamming-center-templates.md). Fix a space $V_0$ of at most $h$ shared linear measurements of a center $c$. For each column label $j$, fix a space $W_j$ of at most $b$ linear measurements. The rule for a pair $(i,j)$ can be an arbitrary Boolean function of the row bit $c_i$ and the evaluations of $V_0$ and $W_j$. In particular $W_j$ can contain $c_j$. The measurements can read all the bits of the center. The functions may vary between pairs, and all the choices may vary with $n$.

**For fixed $h,b$, density at least $1/2+\epsilon$ forces $\Omega(n^3|\mathcal C|)$ full squares.** The constant depends only on $h,b,\epsilon$. The result also gives an asymptotic upper bound of one half for square-free graphs approximated in edge density by these models.

The main step is to take two columns whose remaining measurement vectors are independent. On a fixed row of a common table, accepting more than half of a column's inputs ensures that some input and its translate under a square shift are both accepted.

## Extracting shared measurements

We maintain a shared measurement space $V\supseteq V_0$, a value $g$ of the measurements in $V$, and a relation of pairs of density at least $\rho>0$ whose retention probability, conditional on $g$, is at least $1/2+\eta$. Take $\eta=\epsilon/2$. Initially some value $g$ of $V_0$ has mean model density at least $1/2+\epsilon$. In that class, pairs of conditional mean at least $1/2+\eta$ have density bounded below in terms of $\epsilon$. Normalize the total count by $n^2$, treating diagonal pairs as zero.

At a step, discard columns incident to fewer than $\rho n/2$ pairs of the relation. This loses at most half the relation. Let $\overline W_j$ be the image of $W_j$ in the quotient of the dual of $\mathcal C$ by $V$. If a nonzero quotient vector occurs in at least $\mu n$ of the remaining $\overline W_j$, take a lift of that vector, append it to $V$, and keep only the columns in which it occurred. There are at least $\mu\rho n^2/2$ pairs left. The mean of each pair before conditioning on the new measurement is the average of its two conditional means, since the lift is independent of the old measurements. For each pair at least one of the two new values therefore preserves the bound $1/2+\eta$. Fix the value preserving it on more pairs, and keep just those pairs. Their density is at least $\mu\rho/4$.

In any such step the dimension of every surviving $\overline W_j$ decreases by one. There can be at most $b$ steps, and $\dim V\le h+b$. The choices of $\mu$ can be made at each step as functions of the current density lower bound, $b,h,\epsilon$. The final density lower bound stays positive independently of $n$.

## An additive rectangle with independent column states

Consider a step at which no quotient vector occurs in at least $\mu n$ of the remaining column spaces. For any column $j$, at most $(2^b-1)\mu n$ other columns have image space meeting $\overline W_j$ nontrivially. Summing over columns bounds the number of such ordered column pairs by $O_b(\mu n^2)$.

Choose an ordered basis of each column's quotient image and lift it to $W_j$. Given $g$, the basis evaluations are uniform, and determine all the column measurements. For each column $j$ and all but a bounded number of row labels $i$, the row bit is uniform and independent of these evaluations. Indeed, dependence means the coordinate functional $c_i$ lies in $V+W_j$, which has bounded dimension and hence only boundedly many distinct coordinate functionals. Discard these $O_{b,h}(n)$ pairs. The conditional acceptance probability now means the uniform average of the Boolean table on the row bit and its $d$ column bits, with $d\le b$.

Color each label by the evaluations of ambient extensions of a basis of $V$ on its unit vector. Restrict the relation to a single row color, column color, basis size and table, retaining positive density with a lower bound depending only on $\rho,b,h$. Denote the common table by $T$. There is a row value $s$ for which the accepting set $S$ of column states satisfies $|S|>2^{d-1}$, because the mean of $T$ is at least $1/2+\eta$. This includes $d=0$, when $S$ is the whole one-element space. The [additive grid count](hamming-center-templates.md#a-finite-template-list-forces-many-full-squares) supplies $\Omega(n^3)$ ordered rectangles $(i,k,j,l)$ in that relation.

At most $O_b(\mu n^3)$ ordered rectangles in the whole cube of labels have column spaces that intersect nontrivially modulo $V$: their column pair has only $O(n)$ possible placements of rows. We choose $\mu$ at this step small enough to keep a positive fraction of the rectangles from the grid count, using its lower bound in terms of $\rho,b,h$. This choice is valid before testing for a popular quotient vector. If such a vector occurs, the previous step instead passes to a denser conditional rule on a new relation of controlled positive density and the process continues.

We can also discard rectangles in which the two row bits are dependent modulo $V+W_j+W_l$. For each fixed column pair, any such dependence would put one of the three coordinate parities $c_i,c_k,c_i+c_k$ in the bounded-dimensional space $V+W_j+W_l$. Each nonzero element of that space has at most one representative on at most two coordinates, by the minimum weight of the dual code. Hence only boundedly many row pairs at the prescribed difference $j+l$ are bad for these columns. The total number of rectangles discarded in this step is $O_{b,h}(n^2)$.

## Completing each remaining rectangle

Fix a remaining rectangle and put $u=e_i+e_k+e_j+e_l$. It lies in the code and annihilates $V$, by the constant color on each side. At an actual center $c$ set $c_i=s$ and $c_k=1-s$, so the two tested rows at $c$ and $c+u$ both have row bit $s$.

For column $j$, write $t_j$ for the vector of evaluations of its lifted basis on $u$. We can choose its state $w_j$ at $c$ so that $w_j$ and $w_j+t_j$ both belong to $S$: two subsets of a finite state space each with more than half the elements have nonempty intersection. Choose the state of column $l$ the same way. Conditional on $g$, the two column states and the two row bits are jointly uniform, by the independence conditions on the rectangle. The probability of the chosen states is exactly $2^{-2-2d}$ in that class.

These choices retain both pairs of row $i$ at $c$ and both pairs of row $k$ at $c+u$. They give a full physical square for at least a fixed positive fraction of all centers, since $\dim V\le h+b$. Each physical square is counted by only a bounded number of ordered rectangles and centers. There were $\Omega(n^3)$ eligible rectangles, giving the claimed square count.

An arbitrary rule using its own separate measurements for each pair is outside this argument. In that setting the two rows may disagree on which states to accept within each column. Shared and column-specific measurements give a common column state space after conditioning, so the more-than-half argument applies to both rows.
